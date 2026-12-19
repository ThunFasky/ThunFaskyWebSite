/*
 * ThunDecky（完成版：OctagonEdition ＋ 104×104 正方形 2×2 時計）の Web Canvas 版。
 * D:\ProgrammingWorks\ThunDecky\web_embed の座標・配色・フォント・操作仕様を反映。
 * 曲は music/ フォルダ（music/tracks.json があればそれを優先）。
 * data-base 属性でサブディレクトリ（プレビューページ等）からの相対パスにも対応。
 */
(function () {
    'use strict';

    const canvas = document.getElementById('thundecky');
    if (!canvas || !canvas.getContext) return;
    const ctx = canvas.getContext('2d');
    const BASE = canvas.dataset.base || '';
    const withBase = p => (/^(https?:|data:|\/)/i.test(p) ? p : BASE + p);

    // ===== 定数・カラーパレット（thun_visual.py 準拠） =====
    const W = 600, H = 600;
    const PANEL_X = 450;
    const PANEL_RECT = { x: 18, y: 400, w: 414, h: 124 };
    const ART_CENTER = [225, 244];
    const ART_SIZE = 250;
    const SWIPE_SPACING = 230;
    const MASTER_CENTER = [525, 312];
    const TRACK_CENTER = [525, 492];
    const KNOB_RADIUS = 56;

    const LOOP_RECT = { x: 18, y: 538, w: 44, h: 44 };
    const PLAY_RECT = { x: 34, y: 469, w: 44, h: 44 };
    const MASTER_READOUT = { x: 474, y: 369, w: 102, h: 24 };
    const TRACK_READOUT = { x: 474, y: 549, w: 102, h: 24 };

    const MASTER_MIN = 0, MASTER_MAX = 25, DEFAULT_MASTER = 10;
    const TRACK_MIN = 1, TRACK_MAX = 200, DEFAULT_TRACK = 100;
    const MASTER_STEP = 0.25, MASTER_DRAG_STEP = 0.05;
    const TRACK_STEP = 0.5, TRACK_DRAG_STEP = 0.1;

    const ANIM_DURATION = 0.4, WHEEL_ANIM_DURATION = 0.22;
    const ACTION_COOLDOWN = 0.25;
    const SWIPE_THRESHOLD = 0.3, CLICK_MOVE_TOLERANCE = 8;
    const VIS_NUM_BARS = 24;
    const WEEK = ['MON', 'TUE', 'WED', 'THU', 'FRI', 'SAT', 'SUN'];
    const AUDIO_EXT = /\.(mp3|m4a|aac|ogg|oga|opus|wav|flac|webm)$/i;
    const REPO_CONTENTS_API = 'https://api.github.com/repos/ThunFasky/ThunFaskyWebSite/contents/music';

    const BG = [38, 38, 38];           // #262626
    const BG_WELL = [31, 31, 30];      // #1F1F1E
    const INK = [18, 18, 18];          // #121212
    const INK_HEADER = [27, 27, 26];   // #1B1B1A
    const KEY = [247, 201, 4];         // #F7C904
    const SPOT = [224, 147, 51];       // #E09333
    const PAPER = [243, 240, 230];     // #F3F0E6
    const MUTED = [158, 156, 146];     // #9E9C92
    const DIM = [86, 84, 76];          // #56544C
    const LINE_DARK = [54, 54, 50];    // #363632
    const SHADOW = [6, 6, 6];          // #060606
    const ERR_COL = [232, 82, 62];     // #E8523E

    const rgb = (c, a) => a === undefined ? `rgb(${c[0]},${c[1]},${c[2]})` : `rgba(${c[0]},${c[1]},${c[2]},${a})`;
    const lerpCol = (a, b, t) => {
        t = Math.max(0, Math.min(1, t));
        return [
            Math.round(a[0] + (b[0] - a[0]) * t),
            Math.round(a[1] + (b[1] - a[1]) * t),
            Math.round(a[2] + (b[2] - a[2]) * t)
        ];
    };
    function liftColor(c, minLuma = 72) {
        const [r, g, b] = c;
        const luma = 0.2126 * r + 0.7152 * g + 0.0722 * b;
        if (luma >= minLuma) return [r | 0, g | 0, b | 0];
        if (luma < 8) return [minLuma | 0, Math.round(minLuma * 0.96), Math.round(minLuma * 0.88)];
        const scale = Math.min(3.2, minLuma / Math.max(1, luma));
        let nr = Math.min(255, Math.round(r * scale));
        let ng = Math.min(255, Math.round(g * scale));
        let nb = Math.min(255, Math.round(b * scale));
        const nl = 0.2126 * nr + 0.7152 * ng + 0.0722 * nb;
        if (nl < minLuma) {
            const k = (minLuma - nl) / Math.max(1, 255 - nl);
            nr = Math.round(nr + (255 - nr) * k);
            ng = Math.round(ng + (255 - ng) * k);
            nb = Math.round(nb + (255 - nb) * k);
        }
        return [nr, ng, nb];
    }

    const FONT_SD = "'MyScoreFont', 'Courier New', monospace";
    const FONT_PM = "'PixelMplus12', 'CorporateLogo', 'Hiragino Kaku Gothic ProN', Meiryo, sans-serif";
    const REDUCE_MOTION = window.matchMedia('(prefers-reduced-motion: reduce)').matches;

    // ===== 保存（音量・ループ設定） =====
    const store = {
        get(key, fallback) {
            try { const v = localStorage.getItem('thundecky.' + key); return v === null ? fallback : JSON.parse(v); } catch (e) { return fallback; }
        },
        set(key, value) {
            try { localStorage.setItem('thundecky.' + key, JSON.stringify(value)); } catch (e) {}
        }
    };

    // ===== 状態 =====
    let playlist = [];
    let currentIndex = 0;
    let loopOne = !!store.get('loopOne', false);
    let loopAnim = loopOne ? 1 : 0;
    let masterValue = clampMaster(store.get('master', DEFAULT_MASTER));
    let trackVolumeMap = store.get('trackVolume', {}) || {};

    let isPlaying = false, isPaused = false, audioError = '';
    let visualOffset = 0, lastOffset = 0, slideDir = 1;
    let isAnimating = false, animStart = 0, animTarget = 0, animTimer = 0, animDuration = ANIM_DURATION;
    let moveDirection = 0, playAfterAnimation = false, lastActionTime = 0;

    let mousePos = [-1, -1];
    let pressedControl = null;
    let draggingKnob = null;
    let knobDragLastAngle = null;
    let swiping = false, swipeStart = [0, 0], swipeMoved = false, resumeAfterScroll = false;
    let seeking = false, seekDragRatio = 0;
    let marqueeT = 0, lastTitleKey = '';
    let loaded = false;

    const visMeter = new Float32Array(VIS_NUM_BARS);
    const visPeak = new Float32Array(VIS_NUM_BARS);
    let visPath = '';

    // 当たり判定
    let seekRect = { x: 94, y: 479, w: 200, h: 24 };
    let topSlotRect = null, bottomSlotRect = null, currentArtRect = null;

    // ===== Web Audio =====
    const audio = new Audio();
    audio.preload = 'metadata';
    let audioCtx = null, gainNode = null, analyser = null, freqData = null;
    const bandPeaks = new Float32Array(VIS_NUM_BARS).fill(1e-6);

    function ensureAudioGraph() {
        if (audioCtx) {
            if (audioCtx.state === 'suspended') audioCtx.resume().catch(() => {});
            return;
        }
        const AC = window.AudioContext || window.webkitAudioContext;
        if (!AC) return;
        try {
            audioCtx = new AC();
            const source = audioCtx.createMediaElementSource(audio);
            gainNode = audioCtx.createGain();
            analyser = audioCtx.createAnalyser();
            analyser.fftSize = 2048;
            analyser.smoothingTimeConstant = 0;
            freqData = new Float32Array(analyser.frequencyBinCount);
            source.connect(analyser);
            source.connect(gainNode);
            gainNode.connect(audioCtx.destination);
            audio.volume = 1;
        } catch (e) {
            audioCtx = null; gainNode = null; analyser = null;
        }
        applyEffectiveVolume();
    }

    function applyEffectiveVolume() {
        const gain = Math.max(0, Math.min(2, (masterValue / MASTER_MAX) * (getTrackVolumePercent() / 100)));
        if (gainNode) gainNode.gain.value = gain;
        else { try { audio.volume = Math.min(1, gain); } catch (e) {} }
    }

    audio.addEventListener('ended', () => {
        if (!isPlaying) return;
        if (loopOne) startAudio(currentIndex);
        else if (playlist.length) beginOffsetAnim(1, 1, true);
    });
    audio.addEventListener('pause', () => {
        if (isPlaying && !audio.ended && !isAnimating && !seeking) { isPlaying = false; isPaused = true; }
    });
    audio.addEventListener('play', () => { isPlaying = true; isPaused = false; audioError = ''; });
    audio.addEventListener('error', () => { audioError = 'LOAD ERR'; isPlaying = false; isPaused = false; });

    function currentTrack() { return playlist.length ? playlist[mod(currentIndex, playlist.length)] : null; }
    function getPlaybackState() {
        if (!currentTrack()) return 'STOPPED';
        if (audioError) return 'ERROR';
        if (isPlaying) return 'PLAYING';
        if (isPaused) return 'PAUSED';
        return 'STOPPED';
    }

    function startAudio(index, startPos) {
        if (!playlist.length) return;
        ensureAudioGraph();
        audioError = '';
        currentIndex = mod(index, playlist.length);
        const track = playlist[currentIndex];
        const url = new URL(track.src, location.href).href;
        if (audio.src !== url) audio.src = url;
        applyEffectiveVolume();
        const seekTo = startPos || 0;
        const doPlay = () => {
            try { audio.currentTime = seekTo; } catch (e) {}
            const p = audio.play();
            if (p && p.catch) p.catch(() => { isPlaying = false; isPaused = false; });
        };
        if (audio.readyState >= 1) doPlay();
        else audio.addEventListener('loadedmetadata', doPlay, { once: true });
        isPlaying = true; isPaused = false;
    }

    function stopAudioPlayback() {
        const was = isPlaying;
        isPlaying = false; isPaused = false;
        audio.pause();
        return was;
    }

    function togglePlay() {
        if (!playlist.length) return;
        if (isPlaying) {
            isPlaying = false; isPaused = true; audio.pause();
        } else if (isPaused) {
            ensureAudioGraph();
            isPlaying = true; isPaused = false;
            const p = audio.play();
            if (p && p.catch) p.catch(() => { isPlaying = false; isPaused = true; });
        } else {
            startAudio(currentIndex);
        }
    }

    // ===== 音量（LINEAR / DIRECT 角度追従） =====
    function clampMaster(v) {
        let raw = Number(v);
        if (!isFinite(raw)) raw = DEFAULT_MASTER;
        raw = Math.max(MASTER_MIN, Math.min(raw, MASTER_MAX));
        return Math.round(raw / MASTER_DRAG_STEP) * MASTER_DRAG_STEP;
    }
    function clampTrackPercent(p) {
        let v = Number(p);
        if (!isFinite(v)) v = DEFAULT_TRACK;
        v = Math.round(v / TRACK_DRAG_STEP) * TRACK_DRAG_STEP;
        return Math.max(TRACK_MIN, Math.min(v, TRACK_MAX));
    }
    function getTrackVolumePercent() {
        const t = currentTrack();
        return t ? clampTrackPercent(trackVolumeMap[t.src] ?? DEFAULT_TRACK) : DEFAULT_TRACK;
    }
    function setMaster(v) { masterValue = clampMaster(v); applyEffectiveVolume(); store.set('master', masterValue); }
    function setTrackPercent(p) {
        const t = currentTrack(); if (!t) return;
        trackVolumeMap[t.src] = clampTrackPercent(p);
        applyEffectiveVolume();
        store.set('trackVolume', trackVolumeMap);
    }
    const valToRatio = (v, lo, hi) => clamp01((v - lo) / (hi - lo));
    const ratioToVal = (r, lo, hi) => lo + (hi - lo) * clamp01(r);

    function angleToKnobRatio(cx, cy, px, py) {
        // 135° (左下) → 270° 時計回り → 45° (右下)、下側 90° がデッドゾーン
        let deg = Math.atan2(py - cy, px - cx) * 180 / Math.PI;
        if (deg < 0) deg += 360;
        let rel = deg - 135;
        if (rel < 0) rel += 360;
        if (rel <= 270) return rel / 270;
        // 下のデッドゾーンは近い方の端へスナップ
        return rel < 315 ? 1 : 0;
    }

    // ===== プレイリスト読み込み =====
    async function loadPlaylist() {
        const fromJson = await fetchJson(withBase('music/tracks.json'));
        if (Array.isArray(fromJson)) {
            const tracks = fromJson.map(t => typeof t === 'string' && t ? { src: 'music/' + t } : t)
                .filter(t => t && typeof t.src === 'string' && t.src)
                .map(t => ({
                    src: withBase(t.src),
                    title: t.title || titleFromPath(t.src),
                    artist: t.artist || '',
                    art: t.art ? withBase(t.art) : null
                }));
            return fromJson.length && !tracks.length ? null : tracks;
        }
        let list = null;
        try { list = JSON.parse(sessionStorage.getItem('thundecky.repoList') || 'null'); } catch (e) {}
        if (!Array.isArray(list)) {
            const res = await fetchJson(REPO_CONTENTS_API);
            if (Array.isArray(res)) {
                list = res.filter(f => f.type === 'file' && AUDIO_EXT.test(f.name)).map(f => f.path);
                try { sessionStorage.setItem('thundecky.repoList', JSON.stringify(list)); } catch (e) {}
            }
        }
        if (!Array.isArray(list)) return null;
        return list.sort((a, b) => a.localeCompare(b, 'ja', { numeric: true }))
            .map(p => ({ src: withBase(p.split('/').map(encodeURIComponent).join('/')), title: titleFromPath(p), artist: '', art: null }));
    }
    async function fetchJson(url) {
        try {
            const r = await fetch(url, { cache: 'no-cache' });
            return r.ok ? await r.json() : null;
        } catch (e) { return null; }
    }
    function titleFromPath(p) {
        let name = decodeURIComponentSafe(p.split('/').pop() || '');
        return name.replace(/\.[^.]+$/, '');
    }
    function decodeURIComponentSafe(s) { try { return decodeURIComponent(s); } catch (e) { return s; } }

    // ===== UI 画像 =====
    const icons = {};
    function loadImage(url) {
        return new Promise(resolve => {
            const img = new Image();
            img.onload = () => resolve(img);
            img.onerror = () => resolve(null);
            img.src = url;
        });
    }

    // ===== ジャケット 8色抽出 & 3×3 スムーズ補間 =====
    const artCache = new Map();
    const artPending = new Set();
    let placeholderArt = null;

    function getArtData(index) {
        if (!playlist.length) return placeholderArt || makePlaceholder();
        const track = playlist[mod(index, playlist.length)];
        const hit = artCache.get(track.src);
        if (hit) return hit;
        if (!artPending.has(track.src)) {
            artPending.add(track.src);
            decodeArt(track).then(entry => {
                artCache.set(track.src, entry || makePlaceholder());
                artPending.delete(track.src);
            });
        }
        return placeholderArt || makePlaceholder();
    }

    function makePlaceholder() {
        if (placeholderArt && icons.noImage) return placeholderArt;
        const c = document.createElement('canvas');
        c.width = c.height = ART_SIZE;
        const g = c.getContext('2d');
        g.fillStyle = rgb(BG_WELL); g.fillRect(0, 0, ART_SIZE, ART_SIZE);
        if (icons.noImage) { g.imageSmoothingEnabled = false; g.drawImage(icons.noImage, 0, 0, ART_SIZE, ART_SIZE); }
        const entry = { canvas: c, colors: Array(9).fill(KEY), plates: new Map() };
        if (icons.noImage) placeholderArt = entry;
        return entry;
    }

    async function decodeArt(track) {
        try {
            let blob = null;
            if (track.art) {
                const r = await fetch(track.art);
                if (r.ok) blob = await r.blob();
            }
            if (!blob) return null;
            const img = await blobToImage(blob);
            const c = document.createElement('canvas');
            c.width = c.height = ART_SIZE;
            const g = c.getContext('2d');
            g.imageSmoothingQuality = 'high';
            const iw = img.naturalWidth || img.width, ih = img.naturalHeight || img.height;
            const s = Math.min(iw, ih);
            g.drawImage(img, (iw - s) / 2, (ih - s) / 2, s, s, 0, 0, ART_SIZE, ART_SIZE);
            return { canvas: c, colors: sampleColors(g), plates: new Map() };
        } catch (e) { return null; }
    }
    function blobToImage(blob) {
        return new Promise((resolve, reject) => {
            const url = URL.createObjectURL(blob);
            const img = new Image();
            img.onload = () => { URL.revokeObjectURL(url); resolve(img); };
            img.onerror = e => { URL.revokeObjectURL(url); reject(e); };
            img.src = url;
        });
    }
    function sampleColors(g) {
        const w = ART_SIZE, h = ART_SIZE, p = Math.min(20, w >> 3);
        const regions = [
            [0, 0, p, p], [(w - p) / 2, 0, p, p], [w - p, 0, p, p],
            [w - p, (h - p) / 2, p, p], [w - p, h - p, p, p], [(w - p) / 2, h - p, p, p],
            [0, h - p, p, p], [0, (h - p) / 2, p, p]
        ];
        const pts = regions.map(([x, y, rw, rh]) => {
            const d = g.getImageData(x | 0, y | 0, rw | 0, rh | 0).data;
            let r = 0, gg = 0, b = 0, n = d.length / 4;
            for (let i = 0; i < d.length; i += 4) { r += d[i]; gg += d[i + 1]; b += d[i + 2]; }
            return liftColor([r / n, gg / n, b / n], 66);
        });
        const dom = [0, 1, 2].map(k => Math.round(pts.reduce((s, c) => s + c[k], 0) / 8));
        return [...pts, dom];
    }

    function makeGradFrame(colors, size) {
        const [tl, tm, tr, rm, br, bm, bl, lm] = colors;
        const center = colors[8] || [0, 1, 2].map(k => Math.round(colors.slice(0, 8).reduce((s, c) => s + c[k], 0) / 8));
        const base = document.createElement('canvas');
        base.width = base.height = 3;
        const bg = base.getContext('2d');
        const id = bg.createImageData(3, 3);
        [tl, tm, tr, lm, center, rm, bl, bm, br].forEach((c, i) => id.data.set([c[0], c[1], c[2], 255], i * 4));
        bg.putImageData(id, 0, 0);
        const f = document.createElement('canvas');
        f.width = f.height = size;
        const fg = f.getContext('2d');
        fg.imageSmoothingEnabled = true;
        fg.imageSmoothingQuality = 'high';
        fg.drawImage(base, 0, 0, size, size);
        return f;
    }

    // ===== 静的ベースプレート（4×4 Bayer 斜め帯・中央レール・右イエローパネル・刻印） =====
    let staticBase = null;
    let ringEnabled = null;
    let ringDisabled = null;
    let transportPlate = null;
    let repeatOff = null, repeatHover = null, repeatOn = null;
    const arcCache = new Map();

    function buildStaticBase() {
        const c = document.createElement('canvas');
        c.width = W; c.height = H;
        const g = c.getContext('2d');

        // 1) 左ステージ背景 (#262626) + PixelEdition 4x4 Bayer 斜め帯
        const pitch = 3;
        const cols = Math.floor(PANEL_X / pitch);
        const rows = Math.floor(H / pitch);
        const swatches = [[28, 28, 28], lerpCol(BG, KEY, 0.13), lerpCol(BG, KEY, 0.24), lerpCol(BG, SPOT, 0.43)];
        const palette = [BG, swatches[1], swatches[2], swatches[3], lerpCol(BG, SPOT, 0.69), lerpCol(BG, KEY, 0.81)];
        const bayer = [[0, 8, 2, 10], [12, 4, 14, 6], [3, 11, 1, 9], [15, 7, 13, 5]];
        const img = g.createImageData(cols, rows);
        for (let iy = 0; iy < rows; iy++) {
            for (let ix = 0; ix < cols; ix++) {
                const x = ix * pitch, y = iy * pitch;
                const dist = y + x * 0.66;
                const upper = (dist - 235) / 116;
                const lower = (dist - 481) / 162;
                const band = upper < 1 ? upper : ((x > PANEL_X / 2 && lower < 1) ? lower : 0);
                const fade = Math.pow(Math.max(0, 1 - Math.min(x, PANEL_X - x) / 126), 0.8);
                let val = Math.max(0, Math.min(1, band)) * fade;
                if (y >= 123 && y < 372 && x >= 18 && x < 432) val = Math.min(val, 0.58);
                const th = (bayer[iy % 4][ix % 4] + 0.5) / 16;
                const lv = Math.max(0, Math.min(palette.length - 1, Math.floor(val * (palette.length - 1) + th)));
                const col = palette[lv];
                const idx = (iy * cols + ix) * 4;
                img.data[idx] = col[0]; img.data[idx + 1] = col[1]; img.data[idx + 2] = col[2]; img.data[idx + 3] = 255;
            }
        }
        const small = document.createElement('canvas');
        small.width = cols; small.height = rows;
        small.getContext('2d').putImageData(img, 0, 0);
        g.imageSmoothingEnabled = false;
        g.drawImage(small, 0, 0, PANEL_X, H);

        // 左下4色スウォッチ
        swatches.forEach((col, i) => { g.fillStyle = rgb(col); g.fillRect(78 + 11 * i, 577, 9, 9); });

        // 2) 中央の垂直カルーセルレール
        const chL = 123, chR = 327;
        g.fillStyle = rgb(BG_WELL); g.fillRect(chL, 0, chR - chL, H);
        g.fillStyle = rgb(INK);
        g.fillRect(chL - 2, 0, 2, H);
        g.fillRect(chR, 0, 2, H);
        g.fillStyle = 'rgb(92,78,24)';
        g.fillRect(chL + 3, 0, 1, H);
        g.fillRect(chR - 3, 0, 1, H);
        g.fillStyle = 'rgb(62,58,42)';
        for (let y = 12; y < 594; y += 18) {
            g.fillRect(chL - 5, y, 3, 2);
            g.fillRect(chR + 3, y, 3, 2);
        }

        // 3) 左右スペクトラム裏のスケールガイド
        g.fillStyle = 'rgb(46,46,42)';
        [20, 40, 60, 390, 410, 430].forEach(gx => g.fillRect(gx, 121, 1, 246));
        g.fillStyle = 'rgb(58,56,48)';
        [119, 369].forEach(by => {
            g.fillRect(20, by, 62, 1);
            g.fillRect(368, by, 62, 1);
        });

        // 4) 右イエローパネル + 境界線
        g.fillStyle = rgb(KEY); g.fillRect(PANEL_X, 0, 150, H);
        g.fillStyle = rgb(INK); g.fillRect(PANEL_X - 2, 0, 2, H);

        // 5) MASTER / TRACK 見出し + 左右ライン
        g.font = `700 18px ${FONT_SD}`;
        g.textAlign = 'center'; g.textBaseline = 'middle';
        [['MASTER', 234], ['TRACK', 418]].forEach(([label, cy]) => {
            const tw = g.measureText(label).width;
            const l = 525 - tw / 2, r = 525 + tw / 2;
            g.fillStyle = rgb(INK);
            g.fillText(label, 525, cy);
            if (l - 462 >= 6) {
                g.fillRect(462, cy - 1, l - 468, 2);
                g.fillRect(r + 6, cy - 1, 588 - (r + 6), 2);
            }
        });

        return c;
    }

    function buildDialRing(disabled) {
        const s = 448, cx = 224, cy = 224;
        const c = document.createElement('canvas');
        c.width = c.height = s;
        const g = c.getContext('2d');
        const tickInk = disabled ? 'rgb(146,126,48)' : rgb(INK);
        const tickMinor = disabled ? 'rgb(165,142,54)' : 'rgb(52,44,8)';
        for (let i = 0; i <= 36; i++) {
            const a = (135 + i * 7.5) * Math.PI / 180;
            const major = (i % 6 === 0), end = (i === 0 || i === 36);
            const rIn = major ? 186 : 198;
            const rOut = end ? 220 : (major ? 216 : 212);
            g.strokeStyle = major ? tickInk : tickMinor;
            g.lineWidth = end ? 14 : (major ? 11 : 6);
            g.beginPath();
            g.moveTo(cx + rIn * Math.cos(a), cy + rIn * Math.sin(a));
            g.lineTo(cx + rOut * Math.cos(a), cy + rOut * Math.sin(a));
            g.stroke();
        }
        // 溝リング
        g.strokeStyle = disabled ? 'rgb(158,136,52)' : rgb(INK);
        g.lineWidth = 20; g.lineCap = 'round';
        g.beginPath();
        g.arc(cx, cy, 169, 135 * Math.PI / 180, 405 * Math.PI / 180);
        g.stroke();
        if (!disabled) {
            g.strokeStyle = 'rgb(56,54,48)';
            g.lineWidth = 8; g.lineCap = 'butt';
            g.beginPath();
            g.arc(cx, cy, 169, 135 * Math.PI / 180, 405 * Math.PI / 180);
            g.stroke();
        }
        // ハードシャドウ
        if (!disabled) {
            g.fillStyle = 'rgba(132,106,4,0.6)';
            g.beginPath(); g.arc(cx + 12, cy + 12, 148, 0, Math.PI * 2); g.fill();
        }
        // マットブラックのロータリーキャップ
        g.fillStyle = disabled ? 'rgb(148,128,52)' : rgb(INK);
        g.beginPath(); g.arc(cx, cy, 148, 0, Math.PI * 2); g.fill();
        g.strokeStyle = disabled ? 'rgb(166,144,62)' : 'rgb(46,46,42)';
        g.lineWidth = 5;
        g.beginPath(); g.arc(cx, cy, 130, 0, Math.PI * 2); g.stroke();
        g.fillStyle = disabled ? 'rgb(156,135,56)' : 'rgb(28,28,27)';
        g.beginPath(); g.arc(cx, cy, 124, 0, Math.PI * 2); g.fill();

        const out = document.createElement('canvas');
        out.width = out.height = 112;
        const og = out.getContext('2d');
        og.imageSmoothingQuality = 'high';
        og.drawImage(c, 0, 0, 112, 112);
        return out;
    }

    function buildTransportPlate() {
        const w = PANEL_RECT.w, h = PANEL_RECT.h, cut = 14;
        const c = document.createElement('canvas');
        c.width = w + 4; c.height = h + 4;
        const g = c.getContext('2d');
        const path = (ox, oy) => {
            g.beginPath();
            g.moveTo(ox, oy); g.lineTo(ox + w - cut, oy); g.lineTo(ox + w, oy + cut);
            g.lineTo(ox + w, oy + h); g.lineTo(ox, oy + h); g.closePath();
        };
        path(4, 4); g.fillStyle = rgb(SHADOW); g.fill();
        path(0, 0); g.fillStyle = rgb(INK); g.fill();
        // 上部ヘッダー帯
        g.beginPath();
        g.moveTo(2, 2); g.lineTo(w - cut - 1, 2); g.lineTo(w - 2, cut + 1);
        g.lineTo(w - 2, 27); g.lineTo(2, 27); g.closePath();
        g.fillStyle = rgb(INK_HEADER); g.fill();
        g.fillStyle = rgb(LINE_DARK); g.fillRect(10, 27, w - 20, 1);
        path(1, 1);
        g.strokeStyle = rgb(KEY); g.lineWidth = 2;
        g.beginPath();
        g.moveTo(1, 1); g.lineTo(w - cut, 1); g.lineTo(w - 1, cut);
        g.lineTo(w - 1, h - 1); g.lineTo(1, h - 1); g.closePath();
        g.stroke();
        return c;
    }

    function keyPlatePath(g, x, y, w, h, cut = 10) {
        const r = x + w, b = y + h;
        g.beginPath();
        g.moveTo(x, y); g.lineTo(r - cut, y); g.lineTo(r, y + cut);
        g.lineTo(r, b); g.lineTo(x, b); g.closePath();
    }

    function buildRepeatFace(active, hovered) {
        const c = document.createElement('canvas');
        c.width = 44; c.height = 44;
        const g = c.getContext('2d');
        const border = active ? null : (hovered ? KEY : [112, 110, 102]);
        keyPlatePath(g, 0, 0, 44, 44, 10);
        g.fillStyle = rgb(active ? KEY : INK); g.fill();
        if (border) { g.strokeStyle = rgb(border); g.lineWidth = 3; g.stroke(); }
        // 八角リロード矢印
        const fg = active ? [0, 0, 0] : (hovered ? KEY : [191, 189, 178]);
        g.fillStyle = rgb(fg);
        const band = [[37,17],[37,29],[29,37],[15,37],[7,29],[7,15],[15,7],[23,7],[23,13],[18,13],[13,18],[13,26],[18,31],[26,31],[31,26],[31,17]];
        g.beginPath(); band.forEach(([x, y], i) => i ? g.lineTo(x, y) : g.moveTo(x, y)); g.closePath(); g.fill();
        g.beginPath(); g.moveTo(22, 4); g.lineTo(31, 10); g.lineTo(22, 16); g.closePath(); g.fill();
        return c;
    }

    function getKnobArc(ratio) {
        const step = Math.round(clamp01(ratio) * 120);
        if (step <= 0) return null;
        if (arcCache.has(step)) return arcCache.get(step);
        const c = document.createElement('canvas');
        c.width = c.height = 112;
        const g = c.getContext('2d');
        const frac = step / 120;
        g.strokeStyle = rgb(SPOT);
        g.lineWidth = 3.5; g.lineCap = 'round';
        g.beginPath();
        g.arc(56, 56, 42.25, 135 * Math.PI / 180, (135 + 270 * frac) * Math.PI / 180);
        g.stroke();
        arcCache.set(step, c);
        return c;
    }

    // ===== 描画部品 =====
    function drawCoverPlate(entry, size, focus) {
        const key = `${size}:${focus ? 1 : 0}`;
        let cached = entry.plates.get(key);
        if (cached) return cached;
        const pad = focus ? 4 : 3, bezel = focus ? 8 : 5, edge = 1;
        const border = edge + bezel + pad;
        const frameW = size + border * 2;
        const sh = focus ? 5 : 3;
        const plate = document.createElement('canvas');
        plate.width = frameW + sh; plate.height = frameW + sh;
        const g = plate.getContext('2d');
        g.fillStyle = rgb(SHADOW, focus ? 0.88 : 0.68);
        g.fillRect(sh, sh, frameW, frameW);
        g.fillStyle = rgb(INK);
        g.fillRect(0, 0, frameW, frameW);
        const grad = makeGradFrame(entry.colors, frameW - edge * 2);
        g.drawImage(grad, edge, edge);
        if (!focus) {
            g.fillStyle = 'rgba(0,0,0,0.32)';
            g.fillRect(edge, edge, frameW - edge * 2, frameW - edge * 2);
        } else {
            g.fillStyle = rgb(INK);
            [[edge, edge], [frameW - edge - 3, edge], [edge, frameW - edge - 3], [frameW - edge - 3, frameW - edge - 3]].forEach(([cx, cy]) => g.fillRect(cx, cy, 3, 3));
        }
        g.fillStyle = rgb(INK);
        g.fillRect(edge + bezel, edge + bezel, size + pad * 2, size + pad * 2);
        g.drawImage(entry.canvas, border, border, size, size);
        if (!focus) {
            g.fillStyle = 'rgba(0,0,0,0.32)';
            g.fillRect(border, border, size, size);
        }
        cached = { plate, border };
        entry.plates.set(key, cached);
        return cached;
    }

    function drawRegister(rx, ry, rw, rh, border, shift) {
        const arm = 6, thick = 3, ht = 1;
        const cross = (cx, cy, col) => {
            ctx.fillStyle = rgb(col);
            ctx.fillRect(cx - arm, cy - ht, arm * 2 + 1, thick);
            ctx.fillRect(cx - ht, cy - arm, thick, arm * 2 + 1);
        };
        [[-1, -1], [1, 1]].forEach(([sx, sy]) => {
            const cx = sx < 0 ? (rx - border - 8) : (rx + rw + border + 8);
            const cy = sy < 0 ? (ry - border - 8) : (ry + rh + border + 8);
            cross(cx + 2, cy + 2, SHADOW);
            if (shift) cross(cx, cy + shift, SPOT);
            cross(cx, cy, KEY);
        });
    }

    function drawReel() {
        const n = playlist.length;
        const delta = n > 1 ? visualOffset : 0;
        const nearest = Math.floor(delta + 0.5);
        if (delta !== lastOffset) slideDir = delta > lastOffset ? 1 : -1;
        lastOffset = delta;
        const shift = Math.max(-3, Math.min(3, slideDir * Math.round(6 * Math.abs(delta - nearest))));

        currentArtRect = null; topSlotRect = null; bottomSlotRect = null;
        if (!n) return 0;

        const order = n > 1 ? [nearest - 2, nearest + 2, nearest + 1, nearest - 1, nearest] : [0];
        for (const k of order) {
            const d = delta - k;
            const w = Math.max(0, 1 - Math.abs(d));
            const size = 180 + 2 * Math.round(35 * w * w * (3 - 2 * w));
            const cx = ART_CENTER[0], cy = Math.round(ART_CENTER[1] + SWIPE_SPACING * d);
            const rx = Math.round(cx - size / 2), ry = Math.round(cy - size / 2);
            if (ry + size < -16 || ry > 616) continue;
            const idx = mod(currentIndex + k, n);
            const focus = (k === nearest);
            const { plate, border } = drawCoverPlate(getArtData(idx), size, focus);
            ctx.drawImage(plate, rx - border, ry - border);
            if (focus) drawRegister(rx, ry, size, size, border, shift);
            if (k === 0) currentArtRect = [rx, ry, size, Math.max(0, Math.min(ry + size, PANEL_RECT.y) - ry)];
            else if (k === 1) topSlotRect = [rx, Math.max(0, ry), size, Math.max(0, Math.min(ry + size, PANEL_RECT.y) - Math.max(0, ry))];
            else if (k === -1) bottomSlotRect = [rx, Math.max(PANEL_RECT.y + PANEL_RECT.h, ry), size, Math.max(0, Math.min(ry + size, H) - Math.max(PANEL_RECT.y + PANEL_RECT.h, ry))];
        }
        return Math.abs(delta - nearest);
    }

    function updateSpectrum(dt) {
        const track = currentTrack();
        const path = track ? track.src : '';
        if (path !== visPath) {
            visPath = path;
            if (!path) { visMeter.fill(0); visPeak.fill(0); }
        }
        const raw = new Float32Array(VIS_NUM_BARS);
        let active = false;
        if (analyser && isPlaying && audioCtx && audioCtx.state === 'running') {
            analyser.getFloatFrequencyData(freqData);
            const nyquist = audioCtx.sampleRate / 2;
            const lo = 40, hi = Math.min(16000, nyquist);
            for (let i = 0; i < VIS_NUM_BARS; i++) {
                const f0 = lo * Math.pow(hi / lo, i / VIS_NUM_BARS);
                const f1 = lo * Math.pow(hi / lo, (i + 1) / VIS_NUM_BARS);
                const b0 = Math.max(0, Math.floor(f0 / nyquist * freqData.length));
                const b1 = Math.max(b0 + 1, Math.min(freqData.length, Math.ceil(f1 / nyquist * freqData.length)));
                let sum = 0;
                for (let b = b0; b < b1; b++) sum += Math.pow(10, Math.max(-100, freqData[b]) / 20);
                const v = Math.sqrt(sum / (b1 - b0));
                bandPeaks[i] = Math.max(bandPeaks[i] * Math.pow(0.992, dt * 60), v, 1e-4);
                raw[i] = Math.min(1, v / bandPeaks[i]);
            }
            active = true;
        }
        return { raw, active };
    }

    function drawLevels(dt, slideDist, colors) {
        const track = currentTrack();
        if (!track) return;
        const { raw, active } = updateSpectrum(dt);
        const volScale = clamp01((masterValue / MASTER_MAX) * (getTrackVolumePercent() / 100));
        const slideAtt = Math.max(0.25, 1 - Math.min(1, slideDist * 1.4));
        const scale = volScale * slideAtt;
        const rise = 1 - Math.exp(-dt * 58);
        const fall = 1 - Math.exp(-dt * 13);
        const peakFall = 1 - Math.exp(-dt * (active ? 4.5 : 14));

        let tl = KEY, lm = KEY, bl = KEY, tr = KEY, rm = KEY, br = KEY;
        if (colors && colors.length >= 8) {
            const lifted = colors.slice(0, 8).map(c => liftColor(c, 78));
            tl = lifted[0]; tr = lifted[2]; rm = lifted[3]; br = lifted[4]; bl = lifted[6]; lm = lifted[7];
        }
        const leftAnchor = 81, rightAnchor = 369, maxLen = 61;
        for (let i = 0; i < VIS_NUM_BARS; i++) {
            const target = active ? Math.min(1, raw[i] * scale) : 0;
            let lv = visMeter[i];
            lv += (target - lv) * (target > lv ? rise : fall);
            if (lv < 0.004) lv = 0;
            visMeter[i] = lv;

            let pk = visPeak[i];
            if (lv >= pk) pk = lv;
            else {
                pk = Math.max(lv, pk - (pk - lv) * peakFall - (active ? 0.06 : 0.35) * dt);
                if (pk < 0.02) pk = 0;
            }
            visPeak[i] = pk;

            const t = i / 23;
            const colL = t <= 0.5 ? lerpCol(tl, lm, t * 2) : lerpCol(lm, bl, (t - 0.5) * 2);
            const colR = t <= 0.5 ? lerpCol(tr, rm, t * 2) : lerpCol(rm, br, (t - 0.5) * 2);
            const y = 124 + 10 * i;

            ctx.fillStyle = 'rgb(72,70,62)';
            ctx.fillRect(leftAnchor, y, 2, 7);
            ctx.fillRect(rightAnchor - 2, y, 2, 7);

            const len = Math.round(maxLen * lv);
            if (len > 0) {
                ctx.fillStyle = rgb(SHADOW);
                ctx.fillRect(leftAnchor - len + 2, y + 2, len, 7);
                ctx.fillRect(rightAnchor + 2, y + 2, len, 7);
                ctx.fillStyle = rgb(colL); ctx.fillRect(leftAnchor - len, y, len, 7);
                ctx.fillStyle = rgb(colR); ctx.fillRect(rightAnchor, y, len, 7);
            }
            const pkLen = Math.round(maxLen * pk);
            if (pkLen >= 5 && pkLen > len + 2 && (len > 0 || pk > 0.08)) {
                ctx.fillStyle = rgb(lerpCol(colL, PAPER, 0.35)); ctx.fillRect(leftAnchor - pkLen, y, 3, 7);
                ctx.fillStyle = rgb(lerpCol(colR, PAPER, 0.35)); ctx.fillRect(rightAnchor + pkLen - 3, y, 3, 7);
            }
        }
    }

    function fmtTime(sec) {
        if (!isFinite(sec) || sec < 0) return '--:--';
        const s = Math.floor(sec), m = Math.floor(s / 60), r = s % 60;
        return m >= 60 ? `${Math.floor(m / 60)}:${pad2(m % 60)}:${pad2(r)}` : `${m}:${pad2(r)}`;
    }

    function drawTransport(dt, colors) {
        ctx.drawImage(transportPlate, PANEL_RECT.x, PANEL_RECT.y);
        const track = currentTrack();
        const state = getPlaybackState();
        const dom = state === 'PLAYING' ? liftColor((colors && colors[8]) || KEY, 88)
            : state === 'PAUSED' ? SPOT : state === 'ERROR' ? ERR_COL : [58, 58, 52];
        ctx.fillStyle = rgb(dom);
        ctx.fillRect(PANEL_RECT.x + 5, PANEL_RECT.y + 5, 4, PANEL_RECT.h - 10);

        // ヘッダー行：001 / 006 + ステータスピル + アーティスト
        const hy = PANEL_RECT.y + 14;
        const count = playlist.length, idx = count ? mod(currentIndex, count) + 1 : 0;
        ctx.font = `700 15px ${FONT_SD}`;
        ctx.textAlign = 'left'; ctx.textBaseline = 'middle';
        let x = PANEL_RECT.x + 16;
        const idxS = String(idx).padStart(3, '0'), totS = String(count).padStart(3, '0');
        ctx.fillStyle = rgb(KEY); ctx.fillText(idxS, x, hy); x += ctx.measureText(idxS).width + 5;
        ctx.fillStyle = rgb(SPOT); ctx.fillText('/', x, hy); x += ctx.measureText('/').width + 5;
        ctx.fillStyle = rgb(MUTED); ctx.fillText(totS, x, hy); x += ctx.measureText(totS).width + 12;

        const pillText = state === 'STOPPED' ? 'READY' : state;
        ctx.font = `700 12px ${FONT_SD}`;
        const pw = ctx.measureText(pillText).width + (state === 'PLAYING' ? 14 : 12);
        if (state === 'PLAYING') {
            ctx.fillStyle = rgb(KEY); ctx.fillRect(x, hy - 9, pw, 18);
            ctx.fillStyle = rgb(SPOT); ctx.fillRect(x, hy - 9, 4, 18);
            ctx.fillStyle = rgb(INK); ctx.fillText(pillText, x + 8, hy);
        } else if (state === 'PAUSED') {
            ctx.fillStyle = rgb(INK); ctx.fillRect(x, hy - 9, pw, 18);
            ctx.strokeStyle = rgb(SPOT); ctx.lineWidth = 1; ctx.strokeRect(x + 0.5, hy - 8.5, pw - 1, 17);
            ctx.fillStyle = rgb(SPOT); ctx.fillText(pillText, x + 6, hy);
        } else if (state === 'ERROR') {
            ctx.fillStyle = rgb(ERR_COL); ctx.fillRect(x, hy - 9, pw, 18);
            ctx.fillStyle = rgb(INK); ctx.fillText(pillText, x + 6, hy);
        } else {
            ctx.fillStyle = rgb(INK); ctx.fillRect(x, hy - 9, pw, 18);
            ctx.strokeStyle = rgb(DIM); ctx.lineWidth = 1; ctx.strokeRect(x + 0.5, hy - 8.5, pw - 1, 17);
            ctx.fillStyle = rgb(MUTED); ctx.fillText(pillText, x + 6, hy);
        }

        const byline = state === 'ERROR' ? audioError : (track && track.artist) || 'ThunFasky';
        if (byline) {
            ctx.font = `600 12px ${FONT_PM}`;
            ctx.textAlign = 'right';
            ctx.fillStyle = rgb(state === 'ERROR' ? ERR_COL : MUTED);
            ctx.fillText(byline, PANEL_RECT.x + PANEL_RECT.w - 22, hy);
        }

        // タイトル行（はみ出す場合はスクロール）
        const title = track ? track.title : (loaded ? '楽曲なし' : '読み込み中...');
        if (title !== lastTitleKey) { lastTitleKey = title; marqueeT = 0; }
        const tx = PANEL_RECT.x + 16, ty = PANEL_RECT.y + 48, tw = PANEL_RECT.w - 32;
        ctx.save();
        ctx.beginPath(); ctx.rect(tx, PANEL_RECT.y + 31, tw, 34); ctx.clip();
        ctx.font = `700 22px ${FONT_PM}`;
        ctx.textAlign = 'left'; ctx.textBaseline = 'middle';
        ctx.fillStyle = rgb(PAPER);
        const textW = ctx.measureText(title).width;
        const overflow = Math.max(0, textW - tw);
        if (overflow && state !== 'PAUSED' && !REDUCE_MOTION) {
            marqueeT = (marqueeT + dt) % (2.2 + overflow / 30);
        }
        const scrollX = Math.round(Math.min(overflow, Math.max(0, marqueeT - 1.2) * 30));
        ctx.fillText(title, tx - scrollX, ty);
        ctx.restore();

        // 再生 / 一時停止ボタン
        const pHeld = pressedControl === 'play';
        const pHover = !!track && !pHeld && !pressedControl && inRect(PLAY_RECT, mousePos[0], mousePos[1]);
        const px = PLAY_RECT.x + (pHeld ? 2 : 0), py = PLAY_RECT.y + (pHeld ? 2 : 0);
        ctx.fillStyle = rgb(SHADOW); ctx.fillRect(PLAY_RECT.x + 3, PLAY_RECT.y + 3, PLAY_RECT.w, PLAY_RECT.h);
        ctx.fillStyle = rgb(track ? KEY : [62, 62, 58]); ctx.fillRect(px, py, PLAY_RECT.w, PLAY_RECT.h);
        ctx.strokeStyle = rgb(track ? (pHeld || pHover ? SPOT : INK) : [42, 42, 38]);
        ctx.lineWidth = 2; ctx.strokeRect(px + 1, py + 1, PLAY_RECT.w - 2, PLAY_RECT.h - 2);
        if (pHover) { ctx.fillStyle = rgb(SPOT); ctx.fillRect(px + 2, py + 2, PLAY_RECT.w - 4, 3); }
        ctx.fillStyle = rgb(INK);
        if (state === 'PLAYING') {
            ctx.fillRect(px + 13, py + 11, 6, 22);
            ctx.fillRect(px + 25, py + 11, 6, 22);
        } else {
            ctx.beginPath(); ctx.moveTo(px + 15, py + 10); ctx.lineTo(px + 33, py + 22); ctx.lineTo(px + 15, py + 34); ctx.closePath(); ctx.fill();
        }

        // タイムコード（2トーン）
        const dur = isFinite(audio.duration) ? audio.duration : 0;
        const sec = seeking ? (dur * seekDragRatio) : (audio.currentTime || 0);
        const curStr = track ? fmtTime(sec) : '--:--';
        const totStr = track && dur > 0 ? fmtTime(dur) : '--:--';
        const rightEdge = PANEL_RECT.x + PANEL_RECT.w - 16;
        const cy = PLAY_RECT.y + PLAY_RECT.h / 2;
        ctx.font = `700 15px ${FONT_SD}`;
        ctx.textAlign = 'right'; ctx.textBaseline = 'middle';
        const totW = ctx.measureText(totStr).width;
        const slW = ctx.measureText('/').width;
        ctx.fillStyle = rgb(MUTED); ctx.fillText(totStr, rightEdge, cy);
        ctx.fillStyle = rgb(SPOT); ctx.fillText('/', rightEdge - totW - 5, cy);
        ctx.fillStyle = rgb(PAPER); ctx.fillText(curStr, rightEdge - totW - slW - 10, cy);
        const reservedW = Math.max(96, totW + slW + ctx.measureText(curStr).width + 16);

        // シークバー
        seekRect = {
            x: PLAY_RECT.x + PLAY_RECT.w + 16,
            y: cy - 12,
            w: Math.max(40, rightEdge - reservedW - 14 - (PLAY_RECT.x + PLAY_RECT.w + 16)),
            h: 24
        };
        ctx.fillStyle = 'rgb(32,32,30)'; ctx.fillRect(seekRect.x, cy - 4, seekRect.w, 8);
        ctx.strokeStyle = dur > 0 ? 'rgb(68,68,62)' : 'rgb(46,46,42)';
        ctx.lineWidth = 1; ctx.strokeRect(seekRect.x + 0.5, cy - 3.5, seekRect.w - 1, 7);
        ctx.fillStyle = 'rgb(66,64,58)';
        for (let seg = 1; seg < 8; seg++) {
            ctx.fillRect(Math.round(seekRect.x + seekRect.w * seg / 8), cy + 6, 1, 3);
        }
        if (dur > 0) {
            const ratio = clamp01(sec / dur);
            const len = Math.round(seekRect.w * ratio);
            if (len > 0) { ctx.fillStyle = rgb(KEY); ctx.fillRect(seekRect.x + 1, cy - 3, Math.max(0, len - 1), 6); }
            const sHover = !seeking && !pressedControl && inRect(seekRect, mousePos[0], mousePos[1]);
            const hw = seeking ? 10 : (sHover ? 9 : 8);
            const hh = seeking ? 24 : (sHover ? 20 : 18);
            const hx = seekRect.x + len - Math.floor(hw / 2), hy2 = cy - Math.floor(hh / 2);
            ctx.fillStyle = rgb(INK); ctx.fillRect(hx - 1, hy2 - 1, hw + 2, hh + 2);
            ctx.fillStyle = rgb(SPOT); ctx.fillRect(hx, hy2, hw, hh);
            ctx.fillStyle = rgb(PAPER); ctx.fillRect(seekRect.x + len - 1, hy2 + 3, 2, hh - 6);
        }
    }

    function drawRepeat(dt) {
        const held = pressedControl === 'loop';
        const hot = held || (!pressedControl && inRect(LOOP_RECT, mousePos[0], mousePos[1]));
        const fx = LOOP_RECT.x + (held ? 2 : 0), fy = LOOP_RECT.y + (held ? 2 : 0);
        keyPlatePath(ctx, LOOP_RECT.x + 3, LOOP_RECT.y + 3, LOOP_RECT.w, LOOP_RECT.h, 10);
        ctx.fillStyle = rgb(SHADOW); ctx.fill();
        const delta = (loopOne ? 1 : -1) * (dt / 0.12);
        loopAnim = clamp01(loopAnim + delta);
        const h = Math.round(LOOP_RECT.h * loopAnim * loopAnim * (3 - 2 * loopAnim));
        if (h < LOOP_RECT.h) ctx.drawImage(hot ? repeatHover : repeatOff, fx, fy);
        if (h > 0) {
            ctx.drawImage(repeatOn, 0, LOOP_RECT.h - h, LOOP_RECT.w, h, fx, fy + LOOP_RECT.h - h, LOOP_RECT.w, h);
        }
    }

    function drawDial(name, center, value, lo, hi, readoutBox, text, disabled) {
        const [cx, cy] = center;
        const active = !disabled && draggingKnob === name;
        const hovered = !disabled && !active && !pressedControl && dist2(cx, cy, mousePos[0], mousePos[1]) <= KNOB_RADIUS * KNOB_RADIUS;
        ctx.drawImage(disabled ? ringDisabled : ringEnabled, cx - 56, cy - 56);
        if (!disabled) {
            const ratio = valToRatio(value, lo, hi);
            const arc = getKnobArc(ratio);
            if (arc) ctx.drawImage(arc, cx - 56, cy - 56);
            const a = (135 + 270 * ratio) * Math.PI / 180;
            ctx.strokeStyle = rgb(SPOT); ctx.lineWidth = 5; ctx.lineCap = 'round';
            ctx.beginPath();
            ctx.moveTo(cx + 6 * Math.cos(a), cy + 6 * Math.sin(a));
            ctx.lineTo(cx + 33 * Math.cos(a), cy + 33 * Math.sin(a));
            ctx.stroke();
            if (active) {
                ctx.strokeStyle = rgb(PAPER); ctx.lineWidth = 2;
                ctx.beginPath(); ctx.arc(cx, cy, 36, 0, Math.PI * 2); ctx.stroke();
            } else if (hovered) {
                ctx.strokeStyle = 'rgb(112,110,102)'; ctx.lineWidth = 1;
                ctx.beginPath(); ctx.arc(cx, cy, 36, 0, Math.PI * 2); ctx.stroke();
            }
            ctx.fillStyle = rgb(active ? SPOT : PAPER);
            ctx.beginPath(); ctx.arc(cx, cy, 5, 0, Math.PI * 2); ctx.fill();
            ctx.fillStyle = rgb(INK);
            ctx.beginPath(); ctx.arc(cx, cy, 2, 0, Math.PI * 2); ctx.fill();
        }
        // 数値表示
        if (active) {
            ctx.fillStyle = 'rgb(132,106,4)'; ctx.fillRect(readoutBox.x + 2, readoutBox.y + 2, readoutBox.w, readoutBox.h);
            ctx.fillStyle = rgb(INK); ctx.fillRect(readoutBox.x, readoutBox.y, readoutBox.w, readoutBox.h);
            ctx.strokeStyle = rgb(SPOT); ctx.lineWidth = 1; ctx.strokeRect(readoutBox.x + 0.5, readoutBox.y + 0.5, readoutBox.w - 1, readoutBox.h - 1);
        }
        ctx.font = `700 18px ${FONT_SD}`;
        ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
        ctx.fillStyle = active ? rgb(SPOT) : (disabled ? 'rgb(122,104,38)' : rgb(INK));
        ctx.fillText(text, readoutBox.x + readoutBox.w / 2, readoutBox.y + readoutBox.h / 2 + 1);
    }

    function drawRightPanel() {
        const now = new Date();
        const hh = pad2(now.getHours()), mm = pad2(now.getMinutes());
        const yyyy = now.getFullYear(), mo = pad2(now.getMonth() + 1), dd = pad2(now.getDate());
        const wd = WEEK[(now.getDay() + 6) % 7];

        // 104×104 正方形 2×2 モノリス時計（セル 50×50、隙間 4px）
        ctx.font = `700 58px ${FONT_SD}`;
        ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
        ctx.fillStyle = rgb(INK);
        const cx0 = 525 - 52;
        [[hh[0], 0, 0], [hh[1], 54, 0], [mm[0], 0, 54], [mm[1], 54, 54]].forEach(([d, ox, oy]) => {
            ctx.fillText(d, cx0 + ox + 25, 32 + oy + 27);
        });

        // YYYY/MM/DD
        ctx.font = `700 16px ${FONT_SD}`;
        ctx.fillStyle = rgb(INK);
        ctx.fillText(`${yyyy}/${mo}/${dd}`, 525, 154);

        // 反転黒ピル曜日バッジ
        ctx.fillStyle = 'rgb(132,106,4)'; ctx.fillRect(493, 174, 68, 24);
        ctx.fillStyle = rgb(INK); ctx.fillRect(491, 172, 68, 24);
        ctx.font = `700 15px ${FONT_SD}`;
        ctx.fillStyle = rgb(KEY);
        ctx.fillText(wd, 525, 185);

        const trackPct = playlist.length ? getTrackVolumePercent() : 0;
        drawDial('master', MASTER_CENTER, masterValue, MASTER_MIN, MASTER_MAX, MASTER_READOUT, masterValue.toFixed(2).padStart(5, '0'), false);
        drawDial('track', TRACK_CENTER, trackPct, TRACK_MIN, TRACK_MAX, TRACK_READOUT, playlist.length ? `${trackPct.toFixed(1)}%` : '--.-%', !playlist.length);
    }

    function draw(dt) {
        if (isAnimating) {
            animTimer += dt;
            const p = clamp01(animTimer / animDuration);
            const ease = 1 - Math.pow(1 - p, 3);
            visualOffset = animStart + (animTarget - animStart) * ease;
            if (p >= 1) finishOffsetAnim();
        }
        ctx.drawImage(staticBase, 0, 0);
        const slideDist = drawReel();
        const t = currentTrack();
        const artColors = t ? getArtData(currentIndex).colors : null;
        drawLevels(dt, slideDist, artColors);
        drawTransport(dt, artColors);
        drawRightPanel();
        drawRepeat(dt);

        // 外枠 3px #F7C904
        ctx.strokeStyle = rgb(KEY);
        ctx.lineWidth = 3;
        ctx.strokeRect(1.5, 1.5, W - 3, H - 3);
    }

    // ===== 曲切り替えアニメーション =====
    function beginOffsetAnim(target, dir, autoPlay) {
        if (!playlist.length || isAnimating) return;
        const now = performance.now() / 1000;
        if (now - lastActionTime < ACTION_COOLDOWN && Math.abs(target - visualOffset) < 0.01) return;
        lastActionTime = now;
        isAnimating = true;
        animStart = visualOffset; animTarget = target; animTimer = 0;
        animDuration = WHEEL_ANIM_DURATION;
        moveDirection = dir;
        playAfterAnimation = !!autoPlay;
    }
    function finishOffsetAnim() {
        isAnimating = false;
        const steps = Math.round(animTarget);
        if (steps !== 0 && playlist.length) {
            currentIndex = mod(currentIndex + steps, playlist.length);
            audioError = '';
            if (playAfterAnimation || isPlaying) startAudio(currentIndex);
            else {
                const tr = currentTrack();
                audio.src = new URL(tr.src, location.href).href;
                applyEffectiveVolume();
            }
        }
        visualOffset = 0; lastOffset = 0;
    }

    // ===== 入力（マウス / タッチ / ホイール / キーボード） =====
    function canvasPos(e) {
        const r = canvas.getBoundingClientRect();
        return [(e.clientX - r.left) * W / r.width, (e.clientY - r.top) * H / r.height];
    }
    const inRect = (r, x, y) => r && x >= r.x && x < r.x + r.w && y >= r.y && y < r.y + r.h;
    const inArrRect = (r, x, y) => r && x >= r[0] && x < r[0] + r[2] && y >= r[1] && y < r[1] + r[3];
    const dist2 = (x1, y1, x2, y2) => (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2);

    canvas.addEventListener('pointerdown', e => {
        if (e.button !== 0 && e.pointerType === 'mouse') return;
        const [x, y] = canvasPos(e);
        mousePos = [x, y];
        canvas.focus({ preventScroll: true });
        try { canvas.setPointerCapture(e.pointerId); } catch (err) {}

        if (dist2(MASTER_CENTER[0], MASTER_CENTER[1], x, y) <= KNOB_RADIUS * KNOB_RADIUS) {
            draggingKnob = 'master';
            knobDragLastAngle = angleToKnobRatio(MASTER_CENTER[0], MASTER_CENTER[1], x, y);
            setMaster(ratioToVal(knobDragLastAngle, MASTER_MIN, MASTER_MAX));
            return;
        }
        if (playlist.length && dist2(TRACK_CENTER[0], TRACK_CENTER[1], x, y) <= KNOB_RADIUS * KNOB_RADIUS) {
            draggingKnob = 'track';
            knobDragLastAngle = angleToKnobRatio(TRACK_CENTER[0], TRACK_CENTER[1], x, y);
            setTrackPercent(ratioToVal(knobDragLastAngle, TRACK_MIN, TRACK_MAX));
            return;
        }
        if (inRect(LOOP_RECT, x, y)) {
            pressedControl = 'loop';
            return;
        }
        if (playlist.length && inRect(PLAY_RECT, x, y)) {
            pressedControl = 'play';
            return;
        }
        if (playlist.length && isFinite(audio.duration) && audio.duration > 0 && inRect(seekRect, x, y)) {
            seeking = true;
            seekDragRatio = clamp01((x - seekRect.x) / seekRect.w);
            return;
        }
        if (playlist.length && x < PANEL_X && y < PANEL_RECT.y) {
            swiping = true; swipeStart = [x, y]; swipeMoved = false;
            resumeAfterScroll = isPlaying;
        }
    });

    canvas.addEventListener('pointermove', e => {
        const [x, y] = canvasPos(e);
        mousePos = [x, y];
        if (draggingKnob) {
            const c = draggingKnob === 'master' ? MASTER_CENTER : TRACK_CENTER;
            const r = angleToKnobRatio(c[0], c[1], x, y);
            if (e.shiftKey && knobDragLastAngle !== null) {
                const diff = (r - knobDragLastAngle) * 0.2;
                if (draggingKnob === 'master') setMaster(masterValue + diff * (MASTER_MAX - MASTER_MIN));
                else setTrackPercent(getTrackVolumePercent() + diff * (TRACK_MAX - TRACK_MIN));
            } else {
                if (draggingKnob === 'master') setMaster(ratioToVal(r, MASTER_MIN, MASTER_MAX));
                else setTrackPercent(ratioToVal(r, TRACK_MIN, TRACK_MAX));
            }
            knobDragLastAngle = r;
            return;
        }
        if (seeking) { seekDragRatio = clamp01((x - seekRect.x) / seekRect.w); return; }
        if (swiping) {
            const dy = y - swipeStart[1];
            if (Math.abs(dy) > CLICK_MOVE_TOLERANCE) swipeMoved = true;
            if (swipeMoved && playlist.length > 1) visualOffset = Math.max(-1.2, Math.min(1.2, dy / SWIPE_SPACING));
        }
    });

    canvas.addEventListener('pointerup', e => {
        const [x, y] = canvasPos(e);
        mousePos = [x, y];
        if (draggingKnob) { draggingKnob = null; knobDragLastAngle = null; return; }
        if (seeking) {
            seeking = false;
            if (isFinite(audio.duration) && audio.duration > 0) {
                try { audio.currentTime = audio.duration * seekDragRatio; } catch (err) {}
            }
            return;
        }
        if (pressedControl === 'loop' && inRect(LOOP_RECT, x, y)) {
            loopOne = !loopOne; store.set('loopOne', loopOne);
        } else if (pressedControl === 'play' && inRect(PLAY_RECT, x, y)) {
            togglePlay();
        }
        pressedControl = null;
        if (swiping) {
            swiping = false;
            if (swipeMoved && playlist.length > 1) {
                if (visualOffset >= SWIPE_THRESHOLD) beginOffsetAnim(1, 1, resumeAfterScroll);
                else if (visualOffset <= -SWIPE_THRESHOLD) beginOffsetAnim(-1, -1, resumeAfterScroll);
                else beginOffsetAnim(0, 0, false);
            } else if (!swipeMoved) {
                if (inArrRect(topSlotRect, x, y)) beginOffsetAnim(1, 1, isPlaying);
                else if (inArrRect(bottomSlotRect, x, y)) beginOffsetAnim(-1, -1, isPlaying);
                else if (inArrRect(currentArtRect, x, y)) togglePlay();
            }
            visualOffset = swipeMoved ? visualOffset : 0;
        }
    });
    canvas.addEventListener('pointercancel', () => { draggingKnob = null; seeking = false; pressedControl = null; swiping = false; visualOffset = 0; });
    canvas.addEventListener('pointerleave', () => { mousePos = [-1, -1]; });

    canvas.addEventListener('dblclick', e => {
        const [x, y] = canvasPos(e);
        if (inRect(MASTER_READOUT, x, y) || dist2(MASTER_CENTER[0], MASTER_CENTER[1], x, y) <= KNOB_RADIUS * KNOB_RADIUS) setMaster(DEFAULT_MASTER);
        else if (inRect(TRACK_READOUT, x, y) || dist2(TRACK_CENTER[0], TRACK_CENTER[1], x, y) <= KNOB_RADIUS * KNOB_RADIUS) setTrackPercent(DEFAULT_TRACK);
    });

    canvas.addEventListener('wheel', e => {
        const [x, y] = canvasPos(e);
        const dir = e.deltaY < 0 ? 1 : -1;
        const mul = e.shiftKey ? 0.2 : 1;
        if (dist2(MASTER_CENTER[0], MASTER_CENTER[1], x, y) <= KNOB_RADIUS * KNOB_RADIUS) {
            e.preventDefault(); setMaster(masterValue + dir * MASTER_STEP * mul);
        } else if (playlist.length && dist2(TRACK_CENTER[0], TRACK_CENTER[1], x, y) <= KNOB_RADIUS * KNOB_RADIUS) {
            e.preventDefault(); setTrackPercent(getTrackVolumePercent() + dir * TRACK_STEP * mul);
        } else if (playlist.length > 1 && x < PANEL_X) {
            e.preventDefault(); beginOffsetAnim(dir, dir, isPlaying);
        }
    }, { passive: false });

    canvas.addEventListener('keydown', e => {
        if (!playlist.length) return;
        if (e.code === 'Space') { e.preventDefault(); togglePlay(); }
        else if (e.code === 'ArrowUp') { e.preventDefault(); beginOffsetAnim(1, 1, isPlaying); }
        else if (e.code === 'ArrowDown') { e.preventDefault(); beginOffsetAnim(-1, -1, isPlaying); }
        else if (e.code === 'ArrowRight') { e.preventDefault(); setMaster(masterValue + MASTER_STEP); }
        else if (e.code === 'ArrowLeft') { e.preventDefault(); setMaster(masterValue - MASTER_STEP); }
    });

    // ===== ループ =====
    const mod = (n, m) => ((n % m) + m) % m;
    const pad2 = n => String(n).padStart(2, '0');
    const clamp01 = v => Math.max(0, Math.min(1, v));

    let lastFrame = performance.now();
    function loop(now) {
        const dt = Math.min(0.05, Math.max(0, (now - lastFrame) / 1000));
        lastFrame = now;
        draw(dt);
        requestAnimationFrame(loop);
    }

    // ===== 初期化 =====
    staticBase = buildStaticBase();
    ringEnabled = buildDialRing(false);
    ringDisabled = buildDialRing(true);
    transportPlate = buildTransportPlate();
    repeatOff = buildRepeatFace(false, false);
    repeatHover = buildRepeatFace(false, true);
    repeatOn = buildRepeatFace(true, false);

    Promise.all([
        loadImage(withBase('images/thundecky/NoImage.png')).then(img => { icons.noImage = img; }),
        document.fonts ? document.fonts.load(`20px ${FONT_SD}`).catch(() => {}) : null,
        document.fonts ? document.fonts.load(`22px ${FONT_PM}`).catch(() => {}) : null
    ]).then(async () => {
        makePlaceholder();
        const tracks = await loadPlaylist().catch(() => null);
        playlist = tracks || [];
        loaded = true;
        const status = document.getElementById('thundecky-status');
        if (tracks === null && status) {
            status.textContent = '楽曲の読み込みに失敗しました';
            status.hidden = false;
        }
        currentIndex = 0;
        if (document.fonts && playlist.length) {
            document.fonts.load(`22px ${FONT_PM}`, playlist.map(t => t.title).join('')).catch(() => {});
        }
        lastFrame = performance.now();
        requestAnimationFrame(loop);
    });
})();
