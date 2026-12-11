/*
 * 誕生日（12/12）の当日だけ、誕生日カウントダウンのウィンドウのまわりに紙吹雪を降らせる。
 *
 * - 紙片はローポリ（三角・四角・六角形・細長い帯・折れた帯）を 3D で回して、面ごとに陰影を付ける
 * - 解像度を 1/3 にした canvas にアンチエイリアスなしで塗り、拡大して表示する（ドット絵ふう）
 * - 陰影は少ない段数に減らし、段と段の間は 4×4 のディザで混ぜる（ピクセルシェーダーふう）
 * - 表示したとき・左の絵（フィオ）をクリックしたときに、ウィンドウの下の両端からクラッカーのように打ち上げる
 *
 * 確認用: URL に ?birthday を付けると、日付に関係なく表示する（例: index.html?birthday#top）。
 * 「視差効果を減らす」設定の人には、動かさずに散らばった紙吹雪を 1 枚の絵として表示する。
 */
(() => {
    'use strict';

    const BD_MONTH = 11;      // 12 月（0 始まり）
    const BD_DATE = 12;
    const PIX = 3;            // 1 ドットの大きさ（CSS px）
    const MAX_RAIN = 50;      // 上から降っている紙片の上限
    const MAX_PIECES = 200;   // 全体の上限（クラッカーの分を含む）
    const RAIN_PER_SEC = 9;   // 上から降らせる量
    const BURST_COUNT = 26;   // クラッカー 1 発（片側）の量
    const GRAVITY = 62;       // 以下、速さは「ドット / 秒」
    const SHADE_LEVELS = 3;

    // パーティーカラー（ピンク・黄・水色・緑・紫・オレンジ・白）
    const COLORS = [
        [255, 72, 150], [255, 214, 28], [48, 208, 255], [110, 240, 96],
        [176, 100, 255], [255, 128, 36], [255, 250, 240],
    ];
    // 4×4 のベイヤー行列（0〜1）
    const BAYER = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5].map(v => (v + 0.5) / 16);
    // 光の向き（左上手前から）
    const LIGHT = normalize([-0.45, -0.6, 0.66]);

    const win = document.querySelector('.birthday-window');
    if (!win) return;
    const art = win.querySelector('.birthday-art');
    const preview = new URLSearchParams(location.search).has('birthday');
    const reduceMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;

    // ===== 紙片の形（面のリスト。面は凸多角形の頂点リスト） =====
    function polygon(n, r, rot = 0) {
        const pts = [];
        for (let i = 0; i < n; i++) {
            const a = rot + i / n * Math.PI * 2;
            pts.push([Math.cos(a) * r, Math.sin(a) * r, 0]);
        }
        return pts;
    }
    const SHAPES = [
        [polygon(3, 1.05, -Math.PI / 2)],                                   // 三角
        [[[-0.8, -0.8, 0], [0.8, -0.8, 0], [0.8, 0.8, 0], [-0.8, 0.8, 0]]], // 四角
        [[[-0.42, -1.2, 0], [0.42, -1.2, 0], [0.42, 1.2, 0], [-0.42, 1.2, 0]]], // 細長い帯
        [polygon(6, 0.95)],                                                 // 六角形（ローポリの丸）
        [                                                                   // 折れた帯（面が 2 枚）
            [[-1.1, -0.38, 0], [0, -0.38, 0.45], [0, 0.38, 0.45], [-1.1, 0.38, 0]],
            [[0, -0.38, 0.45], [1.1, -0.38, 0], [1.1, 0.38, 0], [0, 0.38, 0.45]],
        ],
    ].map(faces => faces.map(verts => ({ verts, normal: faceNormal(verts) })));

    function normalize(v) { const l = Math.hypot(v[0], v[1], v[2]) || 1; return [v[0] / l, v[1] / l, v[2] / l]; }
    function faceNormal(v) {
        const a = [v[1][0] - v[0][0], v[1][1] - v[0][1], v[1][2] - v[0][2]];
        const b = [v[2][0] - v[0][0], v[2][1] - v[0][1], v[2][2] - v[0][2]];
        return normalize([a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]);
    }
    const rand = (a, b) => a + Math.random() * (b - a);
    const pick = arr => arr[Math.floor(Math.random() * arr.length)];

    // ===== canvas（ウィンドウより少し大きく重ねる。クリックは下へ素通り） =====
    const canvas = document.createElement('canvas');
    canvas.className = 'bd-confetti';
    canvas.setAttribute('aria-hidden', 'true');
    const ctx = canvas.getContext('2d');
    let W = 0, H = 0, image = null, buf = null;
    // canvas の中での、ウィンドウの位置（ドット）
    let winLeft = 0, winRight = 0, winBottom = 0;

    function resize() {
        const r = canvas.getBoundingClientRect();
        const w = Math.max(1, Math.round(r.width / PIX));
        const h = Math.max(1, Math.round(r.height / PIX));
        if (w === W && h === H) return false;
        W = canvas.width = w;
        H = canvas.height = h;
        image = ctx.createImageData(W, H);
        buf = new Uint32Array(image.data.buffer);
        const wr = win.getBoundingClientRect();
        winLeft = (wr.left - r.left) / PIX;
        winRight = (wr.right - r.left) / PIX;
        winBottom = (wr.bottom - r.top) / PIX;
        return true;
    }

    // ===== 紙片 =====
    let pieces = [];
    function makePiece(x, y, vx, vy, rain = false) {
        return {
            x, y, vx, vy, rain,
            shape: pick(SHAPES),
            color: pick(COLORS),
            size: rand(2.4, 4.2),
            drag: rand(2.4, 3.6),           // 空気抵抗（終端速度 = GRAVITY / drag）
            rx: rand(0, 6.3), ry: rand(0, 6.3), rz: rand(0, 6.3),
            wx: rand(-8, 8), wy: rand(-8, 8), wz: rand(-3, 3),
            sway: rand(4, 11), swayFreq: rand(1.2, 2.6), phase: rand(0, 6.3),
        };
    }
    function spawnRain() {
        if (pieces.length >= MAX_PIECES || pieces.filter(p => p.rain).length >= MAX_RAIN) return;
        pieces.push(makePiece(rand(0, W), rand(-8, -2), rand(-4, 4), rand(8, 18), true));
    }
    // ウィンドウの下の両端から、内側の上へ向けて打ち上げる
    function burst() {
        for (const side of [-1, 1]) {
            const ox = side < 0 ? winLeft + 4 : winRight - 4;
            for (let i = 0; i < BURST_COUNT && pieces.length < MAX_PIECES; i++) {
                const speed = rand(120, 210);
                const ang = rand(0.12, 0.8) * Math.PI / 2;    // 真上から内側へ傾ける
                pieces.push(makePiece(
                    ox + rand(-2, 2), winBottom - rand(2, 6),
                    -side * Math.sin(ang) * speed, -Math.cos(ang) * speed,
                ));
            }
        }
    }
    // 「視差効果を減らす」用：画面全体に散らばった状態
    function scatter() {
        pieces = [];
        const n = Math.round(W * H / 420);
        for (let i = 0; i < n; i++) pieces.push(makePiece(rand(0, W), rand(0, H), 0, 0));
    }

    function step(dt, t) {
        for (const p of pieces) {
            p.vy += GRAVITY * dt;
            p.vx -= p.vx * p.drag * dt;
            p.vy -= p.vy * p.drag * dt;
            p.x += (p.vx + Math.sin(t * p.swayFreq + p.phase) * p.sway) * dt;
            p.y += p.vy * dt;
            p.rx += p.wx * dt; p.ry += p.wy * dt; p.rz += p.wz * dt;
        }
        pieces = pieces.filter(p => p.y < H + 8 && p.x > -10 && p.x < W + 10);
    }

    // ===== 描画（アンチエイリアスなしの三角形塗り＋ディザの陰影） =====
    function render() {
        buf.fill(0);
        for (const p of pieces) drawPiece(p);
        ctx.putImageData(image, 0, 0);
    }

    function drawPiece(p) {
        const cx = Math.cos(p.rx), sx = Math.sin(p.rx);
        const cy = Math.cos(p.ry), sy = Math.sin(p.ry);
        const cz = Math.cos(p.rz), sz = Math.sin(p.rz);
        // 回転 = Rz * Ry * Rx
        const m00 = cz * cy, m01 = cz * sy * sx - sz * cx, m02 = cz * sy * cx + sz * sx;
        const m10 = sz * cy, m11 = sz * sy * sx + cz * cx, m12 = sz * sy * cx - cz * sx;
        const m20 = -sy,     m21 = cy * sx,                m22 = cy * cx;
        const s = p.size;
        for (const face of p.shape) {
            const n = face.normal;
            const nx = m00 * n[0] + m01 * n[1] + m02 * n[2];
            const ny = m10 * n[0] + m11 * n[1] + m12 * n[2];
            const nz = m20 * n[0] + m21 * n[1] + m22 * n[2];
            // 紙は両面なので裏も同じように光る。正面を向くほど明るい
            const light = Math.abs(nx * LIGHT[0] + ny * LIGHT[1] + nz * LIGHT[2]);
            const facing = Math.abs(nz);
            const bright = Math.min(1, 0.15 + 0.85 * light);
            const glint = facing > 0.94 && light > 0.86;   // 正面でキラッと光る
            const pts = face.verts.map(v => [
                p.x + (m00 * v[0] + m01 * v[1] + m02 * v[2]) * s,
                p.y + (m10 * v[0] + m11 * v[1] + m12 * v[2]) * s,
            ]);
            for (let i = 1; i < pts.length - 1; i++) {
                fillTri(pts[0], pts[i], pts[i + 1], p.color, bright, glint);
            }
        }
    }

    function fillTri(a, b, c, color, bright, glint) {
        const area = (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]);
        if (Math.abs(area) < 0.05) return;   // 真横を向いた面は描かない
        const sign = area > 0 ? 1 : -1;
        const minX = Math.max(0, Math.floor(Math.min(a[0], b[0], c[0])));
        const maxX = Math.min(W - 1, Math.ceil(Math.max(a[0], b[0], c[0])));
        const minY = Math.max(0, Math.floor(Math.min(a[1], b[1], c[1])));
        const maxY = Math.min(H - 1, Math.ceil(Math.max(a[1], b[1], c[1])));
        for (let y = minY; y <= maxY; y++) {
            const py = y + 0.5;
            for (let x = minX; x <= maxX; x++) {
                const px = x + 0.5;
                const e0 = ((b[0] - a[0]) * (py - a[1]) - (b[1] - a[1]) * (px - a[0])) * sign;
                const e1 = ((c[0] - b[0]) * (py - b[1]) - (c[1] - b[1]) * (px - b[0])) * sign;
                const e2 = ((a[0] - c[0]) * (py - c[1]) - (a[1] - c[1]) * (px - c[0])) * sign;
                if (e0 < 0 || e1 < 0 || e2 < 0) continue;
                const d = BAYER[(x & 3) + (y & 3) * 4];
                const q = Math.min(SHADE_LEVELS, Math.floor(bright * SHADE_LEVELS + d)) / SHADE_LEVELS;
                const k = 0.45 + 0.55 * q;
                let r = color[0] * k, g = color[1] * k, bl = color[2] * k;
                if (glint && d > 0.4) { r = (r + 255) / 2; g = (g + 255) / 2; bl = (bl + 255) / 2; }
                buf[y * W + x] = 0xff000000 | (bl << 16) | (g << 8) | r;
            }
        }
    }

    // ===== 動かす・止める =====
    let active = false, visible = false, rafId = 0, lastT = 0, rainAcc = 0, burstPending = true;

    function frame(now) {
        rafId = 0;
        if (!active || !visible) return;
        const t = now / 1000;
        const dt = Math.min(0.05, lastT ? t - lastT : 0);
        lastT = t;
        if (resize()) burstPending = true;
        if (burstPending) { burstPending = false; burst(); }
        rainAcc += dt * RAIN_PER_SEC;
        while (rainAcc >= 1) { rainAcc -= 1; spawnRain(); }
        step(dt, t);
        render();
        rafId = requestAnimationFrame(frame);
    }
    function run() {
        if (reduceMotion) { resize(); scatter(); render(); return; }
        if (!rafId && active && visible) { lastT = 0; rafId = requestAnimationFrame(frame); }
    }

    const isBirthday = () => {
        const d = new Date();
        return preview || (d.getMonth() === BD_MONTH && d.getDate() === BD_DATE);
    };
    function check() {
        const on = isBirthday();
        if (on === active) return;
        active = on;
        if (on) {
            win.appendChild(canvas);
            pieces = []; burstPending = true;
            run();
        } else {
            if (rafId) cancelAnimationFrame(rafId);
            rafId = 0;
            canvas.remove();
        }
    }

    // 画面に入っているときだけ動かす
    new IntersectionObserver(entries => {
        visible = entries[entries.length - 1].isIntersecting;
        run();
    }, { rootMargin: '120px 0px' }).observe(win);

    window.addEventListener('resize', () => { if (active && reduceMotion) run(); });
    if (art) art.addEventListener('click', () => { if (active && !reduceMotion) burst(); });

    check();
    setInterval(check, 30000);   // 開いたまま日付が変わったときにも始まる・終わる
})();
