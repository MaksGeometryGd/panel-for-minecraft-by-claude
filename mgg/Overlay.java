package mgg;

import android.app.Activity;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Outline;
import android.graphics.Paint;
import android.graphics.drawable.GradientDrawable;
import android.net.Uri;
import android.os.Handler;
import android.os.Looper;
import android.util.DisplayMetrics;
import android.util.Log;
import android.util.TypedValue;
import android.view.Gravity;
import android.view.MotionEvent;
import android.view.View;
import android.view.ViewGroup;
import android.view.ViewOutlineProvider;
import android.webkit.JavascriptInterface;
import android.webkit.WebResourceRequest;
import android.webkit.WebResourceResponse;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.FrameLayout;
import android.widget.LinearLayout;
import android.widget.TextView;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.InetSocketAddress;
import java.net.Socket;

/**
 * MGG overlay: плавающая кнопка "MGG" поверх игры. По нажатию открывается окно с панелью.
 * Окно можно таскать за шапку, менять размер окна и текста, делать полупрозрачным.
 *
 * Запросы WebView не идут через сеть Android (там запрещён http): страница грузится с
 * вымышленного адреса https://mgg.local, а Java сама достаёт ответы у libmggpanel.so
 * по обычному сокету на 127.0.0.1.
 *
 * Подключение: в smali конструктора MainActivity (после вызова super-конструктора)
 *     invoke-static {v7}, Lmgg/Overlay;->start(Landroid/app/Activity;)V
 */
public final class Overlay {
    static final String TOKEN = "__MGG_TOKEN__";   // подставляется при сборке
    private static final int PORT = 8765;
    static final String HOST = "mgg.local";
    private static final String TAG = "MGG";
    private static final float[] ALPHAS = {1f, 0.8f, 0.6f, 0.4f};

    private static final Handler H = new Handler(Looper.getMainLooper());
    private static Activity cur;
    private static TextView button;
    private static LinearLayout panel;
    private static WebView web;
    private static View esp;

    // запомненные положения (px от левого верхнего угла) и настройки окна
    private static int bx = -1, by = -1, pnx = -1, pny = -1;
    private static float scale = 1f;
    private static int zoom = 75;
    private static final int PANEL_RADIUS_DP = 0;    // скругление всего окна панели (шапка + webview разом)
    private static int alphaIdx = 0;

    private Overlay() {}

    public static void start(final Activity a) {
        if (a == null) return;
        H.postDelayed(new Runnable() {
            public void run() {
                if (a.isFinishing() || a.isDestroyed()) return;
                try {
                    ensure(a);
                    FMenu.ensure(a);
                } catch (Throwable t) {
                    Log.e(TAG, "overlay: " + t);
                }
                H.postDelayed(this, 3000);   // если игра пересоздала окно, кнопка вернётся
            }
        }, 3000);
    }

    private static int dp(Activity a, int v) {
        return (int) (v * a.getResources().getDisplayMetrics().density + 0.5f);
    }

    private static void remove(View v) {
        if (v != null && v.getParent() instanceof ViewGroup) ((ViewGroup) v.getParent()).removeView(v);
    }

    private static void detach() {
        remove(panel);
        remove(button);
        if (esp instanceof EspView) ((EspView) esp).stop();
        remove(esp);
        esp = null;
        try {
            if (web != null) web.destroy();
        } catch (Throwable ignored) {
        }
        panel = null;
        button = null;
        web = null;
    }

    private static void ensure(Activity a) {
        if (cur != a) {
            detach();
            cur = a;
        }
        if (esp == null || !esp.isAttachedToWindow()) {
            if (esp instanceof EspView) ((EspView) esp).stop();
            remove(esp);
            esp = new EspView(a);
            a.addContentView(esp, new FrameLayout.LayoutParams(FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT));
            if (panel != null) panel.bringToFront();
            if (button != null) button.bringToFront();
        }
        if (button == null) button = makeButton(a);
        if (!button.isAttachedToWindow()) {
            remove(button);
            int sz = dp(a, 34);
            FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(sz, sz);
            lp.gravity = Gravity.TOP | Gravity.LEFT;
            lp.leftMargin = bx >= 0 ? bx : dp(a, 16);
            lp.topMargin = by >= 0 ? by : dp(a, 96);
            a.addContentView(button, lp);
        }
        if (panel != null && !panel.isAttachedToWindow()) {
            remove(panel);
            a.addContentView(panel, panel.getLayoutParams());
            button.bringToFront();
        }
    }

    private static TextView makeButton(Activity a) {
        TextView t = new TextView(a);
        t.setText("M");
        t.setTextColor(Color.WHITE);
        t.setTextSize(TypedValue.COMPLEX_UNIT_SP, 11);
        t.setGravity(Gravity.CENTER);
        GradientDrawable g = new GradientDrawable();
        g.setShape(GradientDrawable.RECTANGLE);
        g.setColor(0xCC3A3A3A);
        t.setBackground(g);
        t.setOnTouchListener(new Mover(a, t, new Runnable() {
            public void run() {
                toggle();
            }
        }));
        return t;
    }

    /** Перемещение view через margin (а не translation) с ограничением по границам экрана. */
    private static void place(View v, int l, int t) {
        if (!(v.getParent() instanceof ViewGroup)) return;
        ViewGroup parent = (ViewGroup) v.getParent();
        int maxL = Math.max(0, parent.getWidth() - v.getWidth());
        int maxT = Math.max(0, parent.getHeight() - v.getHeight());
        l = Math.max(0, Math.min(l, maxL));
        t = Math.max(0, Math.min(t, maxT));
        if (!(v.getLayoutParams() instanceof FrameLayout.LayoutParams)) return;
        FrameLayout.LayoutParams lp = (FrameLayout.LayoutParams) v.getLayoutParams();
        lp.gravity = Gravity.TOP | Gravity.LEFT;
        lp.leftMargin = l;
        lp.topMargin = t;
        v.setLayoutParams(lp);
        if (v == button) {
            bx = l;
            by = t;
        } else {
            pnx = l;
            pny = t;
        }
    }

    /** Тянет target за любой view-ручку; короткое касание без сдвига вызывает tap (если задан). */
    private static final class Mover implements View.OnTouchListener {
        private final View target;
        private final Runnable tap;
        private final int slop;
        private float sx, sy;
        private int startL, startT;
        private boolean moved;

        Mover(Activity a, View target, Runnable tap) {
            this.target = target;
            this.tap = tap;
            this.slop = dp(a, 8);
        }

        public boolean onTouch(View v, MotionEvent e) {
            switch (e.getActionMasked()) {
                case MotionEvent.ACTION_DOWN: {
                    sx = e.getRawX();
                    sy = e.getRawY();
                    moved = false;
                    if (target.getLayoutParams() instanceof FrameLayout.LayoutParams) {
                        FrameLayout.LayoutParams lp = (FrameLayout.LayoutParams) target.getLayoutParams();
                        startL = lp.leftMargin;
                        startT = lp.topMargin;
                    }
                    return true;
                }
                case MotionEvent.ACTION_MOVE: {
                    float dx = e.getRawX() - sx, dy = e.getRawY() - sy;
                    if (!moved && (Math.abs(dx) > slop || Math.abs(dy) > slop)) moved = true;
                    if (moved) place(target, startL + (int) dx, startT + (int) dy);
                    return true;
                }
                case MotionEvent.ACTION_UP:
                    if (!moved && tap != null) tap.run();
                    return true;
                case MotionEvent.ACTION_CANCEL:
                    return true;
                default:
                    return false;
            }
        }
    }

    private static void toggle() {
        Activity a = cur;
        if (a == null) return;
        if (panel == null) buildPanel(a);
        if (panel.getVisibility() != View.VISIBLE) {
            layoutPanel(a);
            panel.setVisibility(View.VISIBLE);
            if (web != null) web.requestFocus();
        } else {
            panel.setVisibility(View.GONE);
        }
        if (button != null) button.bringToFront();
    }

    private static void layoutPanel(Activity a) {
        if (panel == null) return;
        DisplayMetrics m = a.getResources().getDisplayMetrics();
        boolean land = m.widthPixels > m.heightPixels;
        int w = (int) (m.widthPixels * (land ? 0.5f : 0.95f) * scale);
        int h = (int) (m.heightPixels * (land ? 0.75f : 0.5f) * scale);
        w = Math.max(dp(a, 220), Math.min(w, m.widthPixels));
        h = Math.max(dp(a, 160), Math.min(h, m.heightPixels));
        int l = pnx >= 0 ? pnx : dp(a, 8);
        int t = pny >= 0 ? pny : dp(a, 8);
        l = Math.max(0, Math.min(l, m.widthPixels - w));
        t = Math.max(0, Math.min(t, m.heightPixels - h));
        FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(w, h);
        lp.gravity = Gravity.TOP | Gravity.LEFT;
        lp.leftMargin = l;
        lp.topMargin = t;
        panel.setLayoutParams(lp);
        panel.post(new Runnable() {         // ждём, пока новый размер реально применится, иначе скругление возьмёт старые w/h
            public void run() {
                panel.invalidateOutline();
            }
        });
    }

    private static TextView tb(Activity a, String s, View.OnClickListener l) {
        TextView t = new TextView(a);
        t.setText(s);
        t.setTextColor(Color.WHITE);
        t.setTextSize(TypedValue.COMPLEX_UNIT_SP, 13);
        t.setGravity(Gravity.CENTER);
        t.setOnClickListener(l);
        return t;
    }

    /** Надпись "MGG panel [beta]" из квадратиков. */
    private static final class PixelText extends View {
        private static final String TEXT = "MGG panel [beta]";
        private static final String KEYS = "MGpanel[bt]";
        // 7 строк на букву, 5 бит в строке (старший бит слева)
        private static final int[][] ROWS = {
            {17, 27, 21, 21, 17, 17, 17},   // M
            {14, 17, 16, 23, 17, 17, 14},   // G
            {0, 0, 30, 17, 30, 16, 16},     // p
            {0, 0, 14, 1, 15, 17, 15},      // a
            {0, 0, 22, 25, 17, 17, 17},     // n
            {0, 0, 14, 17, 31, 16, 15},     // e
            {12, 4, 4, 4, 4, 4, 6},         // l
            {14, 8, 8, 8, 8, 8, 14},        // [
            {16, 16, 30, 17, 17, 17, 30},   // b
            {8, 8, 28, 8, 8, 9, 6},         // t
            {14, 2, 2, 2, 2, 2, 14},        // ]
        };
        private final Paint paint = new Paint();

        PixelText(Context c) { super(c); }

        @Override
        protected void onDraw(Canvas cv) {
            float d = getResources().getDisplayMetrics().density;
            float px = Math.max(1f, Math.min((int) (1.5f * d), (int) (getWidth() / (TEXT.length() * 6f + 6))));
            float x0 = 8 * d, y0 = (getHeight() - 7 * px) / 2f;
            for (int pass = 0; pass < 2; pass++) {                    // тень, потом сами буквы
                paint.setColor(pass == 0 ? 0xFF000000 : 0xFFDDDDDD);
                float shift = pass == 0 ? px : 0, x = x0;
                for (int n = 0; n < TEXT.length(); n++, x += 6 * px) {
                    int g = KEYS.indexOf(TEXT.charAt(n));
                    if (g < 0) continue;
                    for (int r = 0; r < 7; r++)
                        for (int b = 0; b < 5; b++)
                            if ((ROWS[g][r] & (16 >> b)) != 0)
                                cv.drawRect(x + b * px + shift, y0 + r * px + shift, x + (b + 1) * px + shift, y0 + (r + 1) * px + shift, paint);
                }
            }
        }
    }

    private static void buildPanel(final Activity a) {
        final LinearLayout p = new LinearLayout(a);
        p.setOrientation(LinearLayout.VERTICAL);
        p.setBackgroundColor(0xF2101014);
        p.setClickable(true);                       // касания не проваливаются в игру

        final WebView w = new WebView(a);
        WebSettings s = w.getSettings();
        s.setJavaScriptEnabled(true);
        s.setAllowFileAccess(false);
        s.setAllowContentAccess(false);
        s.setTextZoom(zoom);
        w.setBackgroundColor(Color.BLACK);
        w.addJavascriptInterface(new Bridge(a), "MGGJ");
        w.setWebViewClient(new WebViewClient() {
            @Override
            public WebResourceResponse shouldInterceptRequest(WebView v, WebResourceRequest r) {
                return handle(r);
            }
        });

        // шапка: за название тянем окно, кнопки меняют размер/прозрачность/закрывают
        LinearLayout head = new LinearLayout(a);
        head.setOrientation(LinearLayout.HORIZONTAL);
        head.setBackgroundColor(0xFF262626);           // тот же тон, что и фон страницы (--card): шапка не выделяется отдельной плашкой
        PixelText title = new PixelText(a);           // за неё же тянем окно
        title.setOnTouchListener(new Mover(a, p, null));
        head.addView(title, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.MATCH_PARENT, 1f));

        int bw = dp(a, 30);
        int mp = ViewGroup.LayoutParams.MATCH_PARENT;
        head.addView(tb(a, "−", new View.OnClickListener() {
            public void onClick(View v) {
                scale = Math.max(0.5f, scale - 0.15f);
                layoutPanel(a);
            }
        }), new LinearLayout.LayoutParams(bw, mp));
        head.addView(tb(a, "+", new View.OnClickListener() {
            public void onClick(View v) {
                scale = Math.min(1.4f, scale + 0.15f);
                layoutPanel(a);
            }
        }), new LinearLayout.LayoutParams(bw, mp));
        head.addView(tb(a, "✕", new View.OnClickListener() {
            public void onClick(View v) {
                p.setVisibility(View.GONE);
            }
        }), new LinearLayout.LayoutParams(bw, mp));

        p.addView(head, new LinearLayout.LayoutParams(mp, dp(a, 26)));
        p.addView(w, new LinearLayout.LayoutParams(mp, 0, 1f));
        final float rad = dp(a, PANEL_RADIUS_DP);
        p.setOutlineProvider(new ViewOutlineProvider() {
            @Override
            public void getOutline(View view, Outline outline) {
                outline.setRoundRect(0, 0, view.getWidth(), view.getHeight(), rad);
            }
        });
        p.setClipToOutline(true);
        p.setAlpha(ALPHAS[alphaIdx]);
        p.setVisibility(View.GONE);
        panel = p;
        web = w;
        a.addContentView(p, new FrameLayout.LayoutParams(dp(a, 300), dp(a, 300)));
        w.loadUrl("https://" + HOST + "/?t=" + TOKEN);
        if (button != null) button.bringToFront();
    }


    /** Тестовый ESP: раз в ~70 мс берёт у панели координаты целей уже в пространстве камеры и рисует рамки поверх игры. */
    private static final class EspView extends View {
        private volatile String data = "E0";
        private final Paint pt = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint tx = new Paint(Paint.ANTI_ALIAS_FLAG);
        private volatile boolean run = true;

        EspView(Activity a) {
            super(a);
            setClickable(false);
            setFocusable(false);
            pt.setStyle(Paint.Style.STROKE);
            pt.setStrokeWidth(3f);
            pt.setColor(0xFF00FF66);
            tx.setColor(0xFFFFFFFF);
            tx.setTextSize(dp(a, 11));
            tx.setShadowLayer(3f, 0, 0, 0xFF000000);
            Thread th = new Thread(new Runnable() {
                public void run() {
                    while (run) {
                        String r = poll();
                        boolean on = r != null && (r.startsWith("E1") || r.startsWith("E2"));
                        boolean nat = r != null && r.startsWith("N");     // N1: ESP рисует сама игра (хук кадра), вью молчит
                        data = r == null || nat ? "E0" : r;
                        postInvalidate();
                        try {
                            Thread.sleep(on ? 33 : nat ? 500 : 1000);
                        } catch (InterruptedException e) {
                            return;
                        }
                    }
                }
            });
            th.setDaemon(true);
            th.start();
        }

        void stop() {
            run = false;
        }

        private String poll() {
            Socket s = new Socket();
            try {
                s.connect(new InetSocketAddress("127.0.0.1", PORT), 500);
                s.setSoTimeout(1500);
                OutputStream o = s.getOutputStream();
                o.write(("GET /api/esp?t=" + TOKEN + " HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n").getBytes("UTF-8"));
                o.flush();
                ByteArrayOutputStream bo = new ByteArrayOutputStream();
                byte[] buf = new byte[4096];
                InputStream in = s.getInputStream();
                int n;
                while ((n = in.read(buf)) > 0) bo.write(buf, 0, n);
                byte[] all = bo.toByteArray();
                int idx = indexOf(all, "\r\n\r\n");
                if (idx < 0) return null;
                return new String(all, idx + 4, all.length - idx - 4, "UTF-8");
            } catch (Exception e) {
                return null;
            } finally {
                try {
                    s.close();
                } catch (Exception ignored) {
                }
            }
        }

        @Override
        protected void onDraw(Canvas c) {
            String d = data;
            if (d != null && d.startsWith("E2")) {                 // E2: "x0 y0 x1 y1 дистанция n имя", координаты в NDC (+y вверх), камера из матриц GL
                String[] ms = d.split("\n");
                float w2 = getWidth(), h2 = getHeight();
                for (int i = 1; i < ms.length; i++) {
                    String[] f = ms[i].split(" ", 7);
                    if (f.length < 7) continue;
                    try {
                        float x0 = (Float.parseFloat(f[0]) * 0.5f + 0.5f) * w2, x1 = (Float.parseFloat(f[2]) * 0.5f + 0.5f) * w2;
                        float y0 = (1f - (Float.parseFloat(f[3]) * 0.5f + 0.5f)) * h2, y1 = (1f - (Float.parseFloat(f[1]) * 0.5f + 0.5f)) * h2;
                        c.drawRect(Math.min(x0, x1), Math.min(y0, y1), Math.max(x0, x1), Math.max(y0, y1), pt);
                        c.drawText(f[6] + " " + f[4] + "м" + (f[5].equals("1") ? "" : " x" + f[5]), Math.min(x0, x1), Math.min(y0, y1) - 6f, tx);
                    } catch (Exception ignored) {
                    }
                }
                return;
            }
            if (d == null || !d.startsWith("E1")) return;
            String[] ls = d.split("\n");
            float tv, nasp = 0f;
            try {
                String[] hp = ls[0].trim().split(" ");                  // "E1 tan(fov/2) [пропорции экрана игры]"
                tv = Float.parseFloat(hp[1]);
                if (hp.length > 2) nasp = Float.parseFloat(hp[2]);
            } catch (Exception e) {
                return;
            }
            float w = getWidth(), h = getHeight(), asp = nasp > 0.3f && nasp < 5f ? nasp : w / h;
            for (int i = 1; i < ls.length; i++) {
                String[] f = ls[i].split(" ", 6);
                if (f.length < 6) continue;
                try {
                    float u = Float.parseFloat(f[0]), v = Float.parseFloat(f[1]), z = Float.parseFloat(f[2]);
                    float sx = w / 2f * (1f + u / asp), sy = h / 2f * (1f - v);
                    float half = Math.max(8f, h / 2f / (z * tv) * 0.5f);
                    if (half > h) half = h;
                    c.drawRect(sx - half, sy - half, sx + half, sy + half, pt);
                    c.drawText(f[5] + " " + f[3] + "м" + (f[4].equals("1") ? "" : " x" + f[4]), sx - half, sy - half - 6f, tx);
                } catch (Exception ignored) {
                }
            }
        }
    }

    /** Мост для кнопки «Скопировать результат» (в WebView navigator.clipboard может не работать). */
    public static final class Bridge {
        private final Activity a;

        Bridge(Activity a) {
            this.a = a;
        }

        @JavascriptInterface
        public void openF() {
            FMenu.toggle();
        }

        @JavascriptInterface
        public void copy(final String text) {
            a.runOnUiThread(new Runnable() {
                public void run() {
                    try {
                        ClipboardManager c = (ClipboardManager) a.getSystemService(Context.CLIPBOARD_SERVICE);
                        c.setPrimaryClip(ClipData.newPlainText("mgg", text));
                    } catch (Throwable t) {
                        Log.e(TAG, "copy: " + t);
                    }
                }
            });
        }
    }

    // ------------------------------------------------------------ локальный "прокси" на сокете

    /** Текст ответа панели на путь вроде "/api/uimode?t=..." (для FMenu). Вызывать не из UI-потока. */
    static String getText(String pathAndQuery) {
        try {
            WebResourceResponse r = fetch(pathAndQuery);
            InputStream in = r.getData();
            ByteArrayOutputStream bo = new ByteArrayOutputStream();
            byte[] b = new byte[256];
            int n;
            while ((n = in.read(b)) > 0 && bo.size() < 4096) bo.write(b, 0, n);
            return bo.toString("UTF-8").trim();
        } catch (Throwable t) {
            return "";
        }
    }

    static WebResourceResponse handle(WebResourceRequest r) {
        Uri u = r.getUrl();
        if (u == null || !HOST.equals(u.getHost())) return reply("text/plain", "");
        String pq = u.getEncodedPath();
        if (pq == null || pq.length() == 0) pq = "/";
        String q = u.getEncodedQuery();
        if (q != null) pq += "?" + q;
        return fetch(pq);
    }

    private static WebResourceResponse reply(String mime, String body) {
        try {
            return new WebResourceResponse(mime, "utf-8", new ByteArrayInputStream(body.getBytes("UTF-8")));
        } catch (Exception e) {
            return new WebResourceResponse(mime, "utf-8", new ByteArrayInputStream(new byte[0]));
        }
    }

    private static int indexOf(byte[] a, String needle) {
        byte[] n = needle.getBytes();
        for (int i = 0; i + n.length <= a.length; i++) {
            int k = 0;
            while (k < n.length && a[i + k] == n[k]) k++;
            if (k == n.length) return i;
        }
        return -1;
    }

    private static WebResourceResponse fetch(String pathAndQuery) {
        Socket s = new Socket();
        try {
            s.connect(new InetSocketAddress("127.0.0.1", PORT), 2000);
            s.setSoTimeout(15000);
            OutputStream o = s.getOutputStream();
            o.write(("GET " + pathAndQuery + " HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n").getBytes("UTF-8"));
            o.flush();
            ByteArrayOutputStream bo = new ByteArrayOutputStream();
            byte[] buf = new byte[8192];
            InputStream in = s.getInputStream();
            int n;
            while ((n = in.read(buf)) > 0) bo.write(buf, 0, n);
            byte[] all = bo.toByteArray();
            int idx = indexOf(all, "\r\n\r\n");
            if (idx < 0) return reply("text/plain", "пустой ответ панели");
            String head = new String(all, 0, idx, "UTF-8");
            String mime = "text/plain";
            for (String line : head.split("\r\n")) {
                if (line.toLowerCase().startsWith("content-type:")) {
                    mime = line.substring(13).trim();
                    int sc = mime.indexOf(';');
                    if (sc > 0) mime = mime.substring(0, sc).trim();
                }
            }
            return new WebResourceResponse(mime, "utf-8", new ByteArrayInputStream(all, idx + 4, all.length - idx - 4));
        } catch (Exception e) {
            return reply("text/plain", "Панель не отвечает (libmggpanel.so не загружена?): " + e);
        } finally {
            try {
                s.close();
            } catch (Exception ignored) {
            }
        }
    }
}
