(function () {
  'use strict';

  var reduce = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  var activeIdx = 0;
  var prevHudIdx = 0;
  var activeStep = 0;
  var started = false;
  var lastActionTs = 0;
  var boostOn = false;

  var hudScenes = [];
  var scrimEl, barEl, counterEl, hintEl, toastEl, infoEl, overviewEl;
  var introOverlayEl, introVideoEl, introStartHintEl, introFlashEl, introTitleEl;
  var shieldVideoLayerEl, shieldVideoEl;
  var alienVideoEl, alienMuteBtn, alienReplayBtn, alienBubbleEl;
  var alienFinaleActive = false;
  var alienPlayToken = 0;
  var shieldVideoActive = false;
  var shieldVideoFailed = false;
  var shieldPlayToken = 0;
  var shieldExitTimer = null;
  var shieldPauseTimer = null;
  var bootEl, bootBarEl, bootPctEl, bootStatusEl, bootGpuEl, bootStartBtn, bootSkipIntroBtn, bootForceSkipBtn, bootQualBtn, bootBrightBtn;
  var preloadActive = false;
  var preloadReady = false;
  var preloadPct = 0;
  var preloadDismissed = false;
  var preloadHideTimer = null;
  var launchIntroFn = null;
  var videoIntroState = 'done'; // 'standby' | 'playing' | 'done'
  var videoModeFailed = false;
  var videoHideTimer = null;
  var USE_VIDEO_INTRO = true; // 1080p@60fps cinema intro MP4 with automatic WebGL fallback
  var deckSearch = (window.location && window.location.search) ? window.location.search : '';
  var forceRealtimeIntro = ((!USE_VIDEO_INTRO && deckSearch.indexOf('video=1') === -1) || deckSearch.indexOf('realtime=1') !== -1 || deckSearch.indexOf('cinema=1') !== -1 || deckSearch.indexOf('offline=1') !== -1);
  var forceRealtimeShield = (deckSearch.indexOf('realtime=1') !== -1 || deckSearch.indexOf('offline=1') !== -1);

  // Step counts & scrim side per scene (13 slides)
  var SCENE_META = [
    { title: 'Титул: Юпитер', steps: 1, scrim: 'none' },
    { title: 'Размер, масса и вес', steps: 2, scrim: 'right' },
    { title: 'Где находится и как крутится', steps: 1, scrim: 'right' },
    { title: 'Состав и порог звезды', steps: 2, scrim: 'right' },
    { title: '3D-разрез: от облаков до ядра', steps: 5, scrim: 'right' },
    { title: 'Свита: 115 спутников', steps: 1, scrim: 'right' },
    { title: 'Четыре главных спутника', steps: 4, scrim: 'right' },
    { title: '11 космических миссий (1973–2031)', steps: 1, scrim: 'bottom' },
    { title: 'Возможна ли жизнь? Спутник Европа', steps: 3, scrim: 'right' },
    { title: 'Рекорды Юпитера', steps: 5, scrim: 'right' },
    { title: 'Финал: миссии десятилетия', steps: 1, scrim: 'bottom' },
    { title: 'Блиц для класса', steps: 4, scrim: 'full' },
    { title: 'Спасибо за внимание!', steps: 1, scrim: 'none' }
  ];

  // Dynamic UI state
  var s02MassKg = 65;
  var s05ChemMode = 'volume';
  var s05StarIdx = 0;
  var s05StarTouched = false;
  var s05LastBars = [89.5, 10.2, 0.3];
  var s06PrevStepIdx = 0;
  var s08PrevMoonIdx = 0;
  var s09Filter = 'all';
  var s09SelectedId = 'juno';
  var s09PrevMissionIdx = 8;
  var s11GrsYear = 1880;
  var s11PoleMode = 'north';
  var grsTweenObj = { year: 1880 };

  var PRESET_DEPTHS = [0, 150, 6000, 25000, 62000];

  function pad(n) { return (n < 10 ? '0' : '') + n; }

  function toast(msg) {
    if (!toastEl) return;
    toastEl.textContent = msg;
    toastEl.classList.add('is-on');
    clearTimeout(toast._t);
    toast._t = setTimeout(function () { toastEl.classList.remove('is-on'); }, 2600);
  }

  function requestFull() {
    var el = document.documentElement;
    var fn = el.requestFullscreen || el.webkitRequestFullscreen;
    if (!fn) { toast('F11 — полный экран'); return; }
    try {
      var p = fn.call(el);
      if (p && typeof p.catch === 'function') p.catch(function () { toast('F11 — полный экран'); });
    } catch (e) { toast('F11 — полный экран'); }
  }

  function updateChrome() {
    var total = SCENE_META.length;
    if (counterEl) counterEl.textContent = pad(activeIdx + 1) + ' / ' + pad(total);
    if (barEl) {
      var frac = (activeIdx + (activeStep + 1) / SCENE_META[activeIdx].steps) / total;
      barEl.style.transform = 'scaleX(' + Math.min(1, Math.max(0.02, frac)).toFixed(4) + ')';
    }
    var items = document.querySelectorAll('.overview-item');
    for (var i = 0; i < items.length; i++) {
      items[i].classList.toggle('is-current', i === activeIdx);
    }
  }

  function applyHudContent(sIdx, stIdx, instantFlag) {
    if (sIdx === 1) renderS02(stIdx);
    if (sIdx === 3) renderS05(stIdx, false);
    if (sIdx === 4) renderS06ByStep(stIdx);
    if (sIdx === 5) renderS07();
    if (sIdx === 6) renderS08(stIdx);
    if (sIdx === 7) renderS09();
    if (sIdx === 8) renderS10(stIdx);
    if (sIdx === 9) renderS11(stIdx, instantFlag);
    if (sIdx === 11) renderS13(stIdx);
  }

  function setCinemaHudDim(dimmed, captionText) {
    var hud10 = hudScenes[9] || document.getElementById('hud-11');
    var capEl = document.getElementById('s11-cinema-caption');
    if (hud10) hud10.classList.toggle('is-cinema-dim', Boolean(dimmed));
    if (scrimEl && activeIdx === 9) {
      scrimEl.className = 'hud-scrim ' + (dimmed ? 'scrim-none' : 'scrim-right');
    }
    if (capEl) {
      if (captionText) capEl.textContent = captionText;
      capEl.classList.toggle('is-on', Boolean(dimmed && captionText));
    }
  }

  var HUD_PRESETS = [
    'poster',            // 0: Slide 1 (3D Jupiter poster)
    'telemetry-scan',    // 1: Slide 2 (Size / Cosmic Mass Scale)
    'orbital-drift',     // 2: Slide 3 (Orbit & 9h 55m day)
    'spectral-bars',     // 3: Slide 4 (Chemistry & Star threshold)
    'depth-drop',        // 4: Slide 5 (Atmosphere & 3D Cutaway descent)
    'swarm-scatter',     // 5: Slide 6 (115 Moons swarm)
    'mission-briefing',  // 6: Slide 7 (Galilean moons fly-to)
    'timeline-cascade',  // 7: Slide 8 (11 Missions timeline)
    'bio-diagnostic',    // 8: Slide 9 (Astrobiology & Europa ocean)
    'record-spotlight',  // 9: Slide 10 (5 Unique Records)
    'cinema-credits',    // 10: Slide 11 (Finale crescent)
    'quiz-deck',         // 11: Slide 12 (Class blitz quiz)
    'alien-thanks'       // 12: Slide 13 (Alien horizon meme finale)
  ];

  var activeHudTweens = [];

  function pushHudTween(sceneEl, tw, textEl, finalText) {
    if (!tw) return tw;
    var entry = {
      scene: sceneEl || null,
      tw: tw,
      el: textEl || null,
      finalText: finalText !== undefined ? finalText : null,
      done: false
    };
    if (tw.eventCallback) {
      var prevCb = tw.eventCallback('onComplete');
      tw.eventCallback('onComplete', function () {
        entry.done = true;
        if (prevCb) prevCb.apply(this, arguments);
      });
    }
    activeHudTweens.push(entry);
    return tw;
  }

  function killHudTweens(sceneEl) {
    for (var t = activeHudTweens.length - 1; t >= 0; t--) {
      var entry = activeHudTweens[t];
      if (!sceneEl || entry.scene === sceneEl) {
        try { entry.tw.kill(); } catch (e) {}
        if (!entry.done && entry.el && entry.finalText !== null) {
          entry.el.textContent = entry.finalText;
        }
        activeHudTweens.splice(t, 1);
      }
    }
    if (!sceneEl) return;
    var clearSel = '.col-right, .col-left, .missions-deck, .hairline, .accent-rule, h1, h2, .headline, .lead, .body-copy, .muted-copy, .giant-num, .kicker, .mono, ul li, .earth-compare, .earth-dot, .earth-dot-frac, .earth-bar, .word-inner, #s05-bars > div, #s05-bars [data-bar-fill], #s07-groups > div, #s09-track .traj-node, #s10-checks > div, #s10-checks .js-check-pill, .quiz-row, .quiz-ans, #s11-heat-legend, #s11-grs-controls, #s11-pole-controls, #s11-shield-controls, .alien-actor-wrap, .alien-bubble, .alien-footer';
    var els = sceneEl.querySelectorAll(clearSel);
    for (var i = 0; i < els.length; i++) {
      var el = els[i];
      if (typeof gsap !== 'undefined') gsap.killTweensOf(el);
      el.style.opacity = '';
      el.style.transform = '';
      el.style.clipPath = '';
      el.style.webkitClipPath = '';
      el.style.filter = '';
      el.style.letterSpacing = '';
      el.style.textShadow = '';
    }
  }

  function triggerPanelFx(panelEl, className) {
    if (!panelEl) return;
    panelEl.classList.remove('is-scanning', 'is-scanning-h', 'is-sheen-sweep', 'is-mag-pulse', 'is-gold-pulse', 'is-bio-pulse', 'is-heat-pulse', 'is-impact-pulse');
    void panelEl.offsetWidth;
    if (className) panelEl.classList.add(className);
  }

  function getVisibleEls(root, selector) {
    var raw = root.querySelectorAll(selector);
    var out = [];
    for (var i = 0; i < raw.length; i++) {
      if (raw[i].offsetParent !== null) out.push(raw[i]);
    }
    return out;
  }

  function runTypewriter(sceneEl, el, delay, dur, cursorChar) {
    if (!el || el.offsetParent === null || el.children.length > 0) return;
    var orig = el.textContent;
    if (!orig) return;
    var ch = cursorChar || '▌';
    var state = { p: 0 };
    el.textContent = '';
    pushHudTween(sceneEl, gsap.to(state, {
      p: 1,
      duration: dur || 0.38,
      delay: delay || 0,
      ease: 'none',
      onUpdate: function () {
        var cnt = Math.floor(state.p * orig.length);
        el.textContent = orig.slice(0, cnt) + (state.p < 0.96 && cnt > 0 ? ch : '');
      },
      onComplete: function () { el.textContent = orig; }
    }), el, orig);
  }

  function runCipherDecode(sceneEl, el, delay, dur) {
    if (!el || el.offsetParent === null || el.children.length > 0) return;
    var orig = el.textContent;
    if (!orig) return;
    var alphabet = '░▒▓◈◇◆0123456789АБВГДЕЖЗИКЛМНОПРСТ';
    var state = { p: 0 };
    pushHudTween(sceneEl, gsap.to(state, {
      p: 1,
      duration: dur || 0.48,
      delay: delay || 0,
      ease: 'power2.out',
      onUpdate: function () {
        var locked = Math.floor(state.p * orig.length);
        var res = '';
        for (var i = 0; i < orig.length; i++) {
          var c = orig.charAt(i);
          if (i < locked || c === ' ' || c === '·') {
            res += c;
          } else {
            var idx = Math.floor((state.p * 29 + i * 7) % alphabet.length);
            res += alphabet.charAt(idx);
          }
        }
        el.textContent = res;
      },
      onComplete: function () { el.textContent = orig; }
    }), el, orig);
  }

  function runCountUp(sceneEl, el, delay, dur, scaleFrom, easeStr) {
    if (!el || el.offsetParent === null || el.id === 's06-depth-out') return false;
    var orig = el.textContent.trim();
    var m = orig.match(/^(\d[\d\s]*)(?:,(\d+))?(.*)$/);
    if (!m) return false;
    var intPart = parseInt(m[1].replace(/\s+/g, ''), 10);
    var hasSpace = /\s/.test(m[1]);
    var decStr = m[2] || '';
    var decDigits = decStr.length;
    var targetVal = decDigits ? (intPart + parseInt(decStr, 10) / Math.pow(10, decDigits)) : intPart;
    var suffix = m[3] || '';
    var counter = { v: 0 };
    pushHudTween(sceneEl, gsap.fromTo(
      el,
      { opacity: 0, y: 12, scale: scaleFrom || 0.93 },
      { opacity: 1, y: 0, scale: 1, duration: 0.45, delay: delay || 0, ease: easeStr || 'power3.out', overwrite: 'auto' }
    ));
    pushHudTween(sceneEl, gsap.to(counter, {
      v: targetVal,
      duration: dur || 0.65,
      delay: (delay || 0) + 0.02,
      ease: 'power2.out',
      onUpdate: function () {
        if (decDigits) {
          el.textContent = counter.v.toFixed(decDigits).replace('.', ',') + suffix;
        } else {
          var iv = Math.round(counter.v);
          var s = hasSpace ? iv.toLocaleString('ru-RU').replace(/\u00a0/g, ' ') : String(iv);
          el.textContent = s + suffix;
        }
      },
      onComplete: function () { el.textContent = orig; }
    }), el, orig);
    return true;
  }

  function runClockRoll(sceneEl, el, delay, dur) {
    if (!el || el.offsetParent === null) return false;
    var orig = el.textContent.trim();
    var m = orig.match(/^(\d+)ч\s*(\d+)м$/);
    if (!m) return false;
    var totalMin = parseInt(m[1], 10) * 60 + parseInt(m[2], 10);
    var state = { m: 0 };
    pushHudTween(sceneEl, gsap.fromTo(
      el,
      { opacity: 0, x: -16 },
      { opacity: 1, x: 0, duration: 0.46, delay: delay || 0, ease: 'power3.out', overwrite: 'auto' }
    ));
    pushHudTween(sceneEl, gsap.to(state, {
      m: totalMin,
      duration: dur || 0.68,
      delay: (delay || 0) + 0.04,
      ease: 'power2.out',
      onUpdate: function () {
        var cur = Math.round(state.m);
        var hh = Math.floor(cur / 60);
        var mm = cur % 60;
        el.textContent = hh + 'ч ' + (mm < 10 ? '0' : '') + mm + 'м';
      },
      onComplete: function () { el.textContent = orig; }
    }), el, orig);
    return true;
  }

  function runClipWipe(sceneEl, els, dir, delay, dur, stagger) {
    if (!els || !els.length) return;
    var fromClip = dir === 'up'
      ? 'inset(100% 0% 0% 0%)'
      : (dir === 'down' ? 'inset(0% 0% 100% 0%)' : 'inset(0% 100% 0% 0%)');
    var shiftY = dir === 'up' ? 8 : (dir === 'down' ? -8 : 0);
    var shiftX = dir === 'left' ? -10 : 0;
    pushHudTween(sceneEl, gsap.fromTo(
      els,
      { opacity: 0, x: shiftX, y: shiftY, clipPath: fromClip, webkitClipPath: fromClip },
      {
        opacity: 1, x: 0, y: 0, clipPath: 'inset(0% 0% 0% 0%)', webkitClipPath: 'inset(0% 0% 0% 0%)',
        duration: dur || 0.48, stagger: stagger || 0.06, delay: delay || 0,
        ease: 'power3.out', clearProps: 'clipPath,webkitClipPath', overwrite: 'auto'
      }
    ));
  }

  function runFocusBloom(sceneEl, els, delay, dur, stagger, trackingFrom) {
    if (!els || !els.length) return;
    var fromObj = { opacity: 0, y: 10, filter: 'blur(9px)' };
    var toObj = {
      opacity: 1, y: 0, filter: 'blur(0px)',
      duration: dur || 0.56, stagger: stagger || 0.06, delay: delay || 0,
      ease: 'power3.out', clearProps: 'filter,letterSpacing', overwrite: 'auto'
    };
    if (trackingFrom) {
      fromObj.letterSpacing = trackingFrom;
      toObj.letterSpacing = '-0.025em';
    }
    pushHudTween(sceneEl, gsap.fromTo(els, fromObj, toObj));
  }

  function runRuleDraw(sceneEl, rules, delay, origin, dur) {
    if (!rules || !rules.length) return;
    pushHudTween(sceneEl, gsap.fromTo(
      rules,
      { scaleX: 0, transformOrigin: origin || 'left center' },
      { scaleX: 1, duration: dur || 0.52, delay: delay || 0, ease: 'power2.out', overwrite: 'auto' }
    ));
  }

  function runWordCascade(sceneEl, el, delay, dur, stagger) {
    if (!el || el.offsetParent === null || el.children.length > 0) return false;
    var orig = el.textContent;
    if (!orig || !orig.trim()) return false;
    var words = orig.trim().split(/\s+/);
    if (words.length <= 1) return false;
    el.innerHTML = words.map(function (w) {
      return '<span class="word-mask"><span class="word-inner">' + w + '</span></span>';
    }).join(' ');
    var inners = el.querySelectorAll('.word-inner');
    var tw = gsap.fromTo(
      inners,
      { opacity: 0, yPercent: 110, rotationX: -14, transformPerspective: 700, transformOrigin: 'bottom center' },
      {
        opacity: 1, yPercent: 0, rotationX: 0,
        duration: dur || 0.44, stagger: stagger || 0.045, delay: delay || 0,
        ease: 'power3.out', clearProps: 'transform,opacity',
        onComplete: function () { el.textContent = orig; }
      }
    );
    pushHudTween(sceneEl, tw, el, orig);
    return true;
  }

  function runSplitCurtain(sceneEl, els, mode, delay, dur, stagger) {
    if (!els || !els.length) return;
    var fromClip = mode === 'diag'
      ? 'polygon(0% 0%, 0% 0%, 0% 100%, 0% 100%)'
      : 'inset(0% 50% 0% 50%)';
    var toClip = mode === 'diag'
      ? 'polygon(0% 0%, 100% 0%, 100% 100%, 0% 100%)'
      : 'inset(0% 0% 0% 0%)';
    pushHudTween(sceneEl, gsap.fromTo(
      els,
      { opacity: 0, scale: 0.985, clipPath: fromClip, webkitClipPath: fromClip },
      {
        opacity: 1, scale: 1, clipPath: toClip, webkitClipPath: toClip,
        duration: dur || 0.46, stagger: stagger || 0.055, delay: delay || 0,
        ease: 'power3.out', clearProps: 'clipPath,webkitClipPath,transform', overwrite: 'auto'
      }
    ));
  }

  function runDirectionalSlide(sceneEl, els, dirX, dirY, delay, dur, stagger) {
    if (!els || !els.length) return;
    pushHudTween(sceneEl, gsap.fromTo(
      els,
      { opacity: 0, x: dirX || 0, y: dirY || 0, filter: 'blur(3px)' },
      {
        opacity: 1, x: 0, y: 0, filter: 'blur(0px)',
        duration: dur || 0.40, stagger: stagger || 0.05, delay: delay || 0,
        ease: 'power3.out', clearProps: 'filter,transform', overwrite: 'auto'
      }
    ));
  }

  function runFlipReveal(sceneEl, els, delay, dur, stagger) {
    if (!els || !els.length) return;
    pushHudTween(sceneEl, gsap.fromTo(
      els,
      { opacity: 0, y: 16, rotationX: -18, transformPerspective: 900, transformOrigin: 'top center' },
      {
        opacity: 1, y: 0, rotationX: 0,
        duration: dur || 0.46, stagger: stagger || 0.07, delay: delay || 0,
        ease: 'power3.out', clearProps: 'transform', overwrite: 'auto'
      }
    ));
  }

  function runEarthDotsWave(sceneEl, delay) {
    var box = document.getElementById('s02-earth-compare');
    if (!box || box.offsetParent === null) return;
    pushHudTween(sceneEl, gsap.fromTo(
      box,
      { opacity: 0, y: 10 },
      { opacity: 1, y: 0, duration: 0.38, delay: delay, ease: 'power3.out', overwrite: 'auto' }
    ));
    var dots = box.querySelectorAll('.earth-dot, .earth-dot-frac');
    if (dots.length) {
      pushHudTween(sceneEl, gsap.fromTo(
        dots,
        { opacity: 0, scale: 0.2 },
        { opacity: 1, scale: 1, duration: 0.34, stagger: 0.032, delay: delay + 0.08, ease: 'back.out(1.7)', overwrite: 'auto' }
      ));
    }
    var bar = box.querySelector('.earth-bar');
    if (bar) {
      pushHudTween(sceneEl, gsap.fromTo(
        bar,
        { scaleX: 0, transformOrigin: 'left center' },
        { scaleX: 1, duration: 0.56, delay: delay + 0.14, ease: 'power2.out', overwrite: 'auto' }
      ));
    }
  }

  function runStarModeTransition(sceneEl, starIdx) {
    if (!sceneEl) return;
    var panels = sceneEl.querySelectorAll('.col-right, .col-left');
    var tagEl = document.getElementById('s05-star-tag');
    var titleEl = document.getElementById('s05-star-title');
    var descEl = document.getElementById('s05-star-desc');
    var allEls = getVisibleEls(sceneEl, '#s05-star-tag, #s05-star-title, #s05-star-desc');

    if (starIdx === 0) {
      for (var i0 = 0; i0 < panels.length; i0++) triggerPanelFx(panels[i0], 'is-sheen-sweep');
      if (tagEl) runCipherDecode(sceneEl, tagEl, 0.02, 0.34);
      runDirectionalSlide(sceneEl, getVisibleEls(sceneEl, '#s05-star-title, #s05-star-desc'), 0, 14, 0.04, 0.38, 0.05);
    } else if (starIdx === 1) {
      for (var i1 = 0; i1 < panels.length; i1++) triggerPanelFx(panels[i1], 'is-scanning-h');
      runSplitCurtain(sceneEl, allEls, 'center', 0.02, 0.42, 0.05);
    } else {
      for (var i2 = 0; i2 < panels.length; i2++) triggerPanelFx(panels[i2], 'is-gold-pulse');
      if (titleEl) runFocusBloom(sceneEl, [titleEl], 0.02, 0.46, 0, '0.14em');
      runDirectionalSlide(sceneEl, getVisibleEls(sceneEl, '#s05-star-tag, #s05-star-desc'), -16, 0, 0.06, 0.38, 0.06);
    }
  }

  function animateS05Bars(sceneEl, baseDelay, morphFrom) {
    var barRows = getVisibleEls(sceneEl, '#s05-bars > div');
    if (barRows.length) {
      pushHudTween(sceneEl, gsap.fromTo(
        barRows,
        { opacity: 0, x: morphFrom ? -10 : 0, y: morphFrom ? 0 : 12 },
        { opacity: 1, x: 0, y: 0, duration: 0.38, stagger: 0.07, delay: baseDelay, ease: 'power3.out', overwrite: 'auto' }
      ));
    }
    var fills = getVisibleEls(sceneEl, '#s05-bars [data-bar-fill]');
    for (var fi = 0; fi < fills.length; fi++) {
      var targetW = parseFloat(fills[fi].getAttribute('data-target-w') || '3');
      var startScale = (morphFrom && morphFrom[fi] !== undefined && targetW > 0)
        ? Math.min(2.5, Math.max(0.05, morphFrom[fi] / targetW))
        : 0;
      pushHudTween(sceneEl, gsap.fromTo(
        fills[fi],
        { scaleX: startScale, transformOrigin: 'left center' },
        { scaleX: 1, duration: 0.62, delay: baseDelay + 0.06 + fi * 0.08, ease: 'expo.out', overwrite: 'auto' }
      ));
    }
    var pcts = getVisibleEls(sceneEl, '#s05-bars .js-chem-pct');
    for (var pi = 0; pi < pcts.length; pi++) {
      runCountUp(sceneEl, pcts[pi], baseDelay + 0.04 + pi * 0.08, 0.52, 0.96, 'power2.out');
    }
  }

  function animateHudEntrance(sceneEl, appearDelay, isSubstep, instant, sIdx, stIdx) {
    if (!sceneEl) return;
    killHudTweens(sceneEl);
    var panels = sceneEl.querySelectorAll('.col-right, .col-left');

    if (instant || reduce || typeof gsap === 'undefined') {
      return;
    }

    var preset = HUD_PRESETS[sIdx] || 'telemetry-scan';
    var baseDelay = isSubstep ? 0.04 : Math.max(0.05, appearDelay || 0.16);
    var kickers = getVisibleEls(sceneEl, '.kicker');
    var rules = getVisibleEls(sceneEl, '.hairline, .accent-rule');

    switch (preset) {
      case 'poster':
        return;

      case 'telemetry-scan': {
        for (var p1 = 0; p1 < panels.length; p1++) {
          triggerPanelFx(panels[p1], isSubstep ? (stIdx === 1 ? 'is-gold-pulse' : 'is-scanning-h') : 'is-scanning');
          if (!isSubstep) {
            pushHudTween(sceneEl, gsap.fromTo(
              panels[p1],
              { opacity: 0, x: 28, scale: 0.985 },
              { opacity: 1, x: 0, scale: 1, duration: 0.54, delay: baseDelay * 0.65, ease: 'power3.out', overwrite: 'auto' }
            ));
          }
        }
        if (!isSubstep && kickers.length) runTypewriter(sceneEl, kickers[0], baseDelay + 0.04, 0.34, '▌');
        var heads1 = getVisibleEls(sceneEl, 'h1, h2, .headline');
        if (heads1.length && !runWordCascade(sceneEl, heads1[0], baseDelay + 0.04, 0.42, 0.04)) {
          pushHudTween(sceneEl, gsap.fromTo(heads1, { opacity: 0, y: 14 }, { opacity: 1, y: 0, duration: 0.42, delay: baseDelay + 0.04, ease: 'power3.out', overwrite: 'auto' }));
        }
        var nums1 = getVisibleEls(sceneEl, '.giant-num');
        for (var n1 = 0; n1 < nums1.length; n1++) runCountUp(sceneEl, nums1[n1], baseDelay + 0.08, 0.62, 0.92, 'power3.out');
        runRuleDraw(sceneEl, rules, baseDelay + 0.14, stIdx === 1 ? 'center center' : 'left center', 0.48);
        if (stIdx === 0) runEarthDotsWave(sceneEl, baseDelay + 0.12);
        var copy1 = getVisibleEls(sceneEl, '.lead, .body-copy, .muted-copy, [data-interactive] > div');
        if (stIdx === 1) {
          runSplitCurtain(sceneEl, copy1, 'center', baseDelay + 0.10, 0.44, 0.055);
        } else {
          runClipWipe(sceneEl, copy1, 'left', baseDelay + 0.12, 0.44, 0.055);
        }
        break;
      }

      case 'orbital-drift': {
        for (var p2 = 0; p2 < panels.length; p2++) {
          triggerPanelFx(panels[p2], 'is-sheen-sweep');
          pushHudTween(sceneEl, gsap.fromTo(
            panels[p2],
            { opacity: 0, x: 18, y: 28, rotation: 1.0 },
            { opacity: 1, x: 0, y: 0, rotation: 0, duration: 0.60, delay: baseDelay * 0.65, ease: 'power3.out', overwrite: 'auto' }
          ));
        }
        if (kickers.length) {
          pushHudTween(sceneEl, gsap.fromTo(
            kickers,
            { opacity: 0, letterSpacing: '0.32em' },
            { opacity: 1, letterSpacing: '0.16em', duration: 0.52, delay: baseDelay + 0.04, ease: 'power2.out', clearProps: 'letterSpacing', overwrite: 'auto' }
          ));
        }
        var heads2 = getVisibleEls(sceneEl, 'h1.headline');
        if (heads2.length) {
          pushHudTween(sceneEl, gsap.fromTo(
            heads2,
            { opacity: 0, x: -24, filter: 'blur(8px)' },
            { opacity: 1, x: 0, filter: 'blur(0px)', duration: 0.54, delay: baseDelay + 0.08, ease: 'power3.out', clearProps: 'filter', overwrite: 'auto' }
          ));
        }
        var nums2 = getVisibleEls(sceneEl, '.giant-num');
        for (var n2 = 0; n2 < nums2.length; n2++) {
          if (!runClockRoll(sceneEl, nums2[n2], baseDelay + 0.10, 0.68)) {
            runCountUp(sceneEl, nums2[n2], baseDelay + 0.10, 0.62, 0.94, 'power3.out');
          }
        }
        runRuleDraw(sceneEl, rules, baseDelay + 0.16, 'left center', 0.52);
        var copy2 = getVisibleEls(sceneEl, '.lead, .body-copy, .muted-copy');
        for (var c2 = 0; c2 < copy2.length; c2++) {
          var dirX = (c2 % 2 === 0) ? -22 : 22;
          pushHudTween(sceneEl, gsap.fromTo(
            copy2[c2],
            { opacity: 0, x: dirX },
            { opacity: 1, x: 0, duration: 0.48, delay: baseDelay + 0.16 + c2 * 0.07, ease: 'power3.out', overwrite: 'auto' }
          ));
        }
        break;
      }

      case 'spectral-bars': {
        for (var p4 = 0; p4 < panels.length; p4++) {
          triggerPanelFx(panels[p4], isSubstep ? 'is-gold-pulse' : 'is-scanning');
          if (!isSubstep) {
            pushHudTween(sceneEl, gsap.fromTo(
              panels[p4],
              { opacity: 0, y: -24, scaleY: 0.95, transformOrigin: 'top center' },
              { opacity: 1, y: 0, scaleY: 1, duration: 0.52, delay: baseDelay * 0.65, ease: 'power3.out', overwrite: 'auto' }
            ));
          }
        }
        if (!isSubstep && kickers.length) runCipherDecode(sceneEl, kickers[0], baseDelay + 0.04, 0.38);
        var h4 = getVisibleEls(sceneEl, 'h1.headline');
        if (h4.length && !isSubstep) runWordCascade(sceneEl, h4[0], baseDelay + 0.06, 0.42, 0.04);
        if (!isSubstep) animateS05Bars(sceneEl, baseDelay + 0.12, null);
        var extra4 = getVisibleEls(sceneEl, '#s05-explain');
        if (extra4.length && !isSubstep) {
          runDirectionalSlide(sceneEl, extra4, -14, 0, baseDelay + 0.18, 0.40, 0.05);
        }
        if (stIdx === 1) {
          runStarModeTransition(sceneEl, s05StarIdx);
        }
        break;
      }

      case 'depth-drop': {
        var topHdr = getVisibleEls(sceneEl, ':scope > div:first-child');
        if (!isSubstep && topHdr.length) {
          pushHudTween(sceneEl, gsap.fromTo(topHdr, { opacity: 0, y: -18 }, { opacity: 1, y: 0, duration: 0.46, delay: baseDelay * 0.7, ease: 'power3.out', overwrite: 'auto' }));
        }
        var goingDeeper = !isSubstep || ((stIdx || 0) >= s06PrevStepIdx);
        s06PrevStepIdx = stIdx || 0;
        for (var p5 = 0; p5 < panels.length; p5++) {
          triggerPanelFx(panels[p5], goingDeeper ? 'is-scanning' : 'is-sheen-sweep');
          if (!isSubstep) {
            pushHudTween(sceneEl, gsap.fromTo(
              panels[p5],
              { opacity: 0, y: -30 },
              { opacity: 1, y: 0, duration: 0.54, delay: baseDelay * 0.7, ease: 'back.out(1.2)', overwrite: 'auto' }
            ));
          }
        }
        var depthOut = document.getElementById('s06-depth-out');
        var pressEl = document.getElementById('s06-press-out');
        var tempEl = document.getElementById('s06-temp-out');
        if (depthOut) runDirectionalSlide(sceneEl, [depthOut], 0, goingDeeper ? -14 : 14, baseDelay + 0.02, 0.36, 0);
        if (pressEl) runCipherDecode(sceneEl, pressEl, baseDelay + 0.06, 0.34);
        if (tempEl) runCipherDecode(sceneEl, tempEl, baseDelay + 0.10, 0.34);
        runRuleDraw(sceneEl, rules, baseDelay + 0.08, 'left center', 0.44);
        runClipWipe(
          sceneEl,
          getVisibleEls(sceneEl, '#s06-layer-badge, #s06-layer-title, #s06-phase-out, #s06-layer-desc'),
          goingDeeper ? 'down' : 'up',
          baseDelay + 0.08,
          0.40,
          0.05
        );
        break;
      }

      case 'swarm-scatter': {
        for (var p6 = 0; p6 < panels.length; p6++) {
          triggerPanelFx(panels[p6], 'is-scanning-h');
          pushHudTween(sceneEl, gsap.fromTo(
            panels[p6],
            { opacity: 0, scale: 0.91 },
            { opacity: 1, scale: 1, duration: 0.54, delay: baseDelay * 0.65, ease: 'power3.out', overwrite: 'auto' }
          ));
        }
        if (kickers.length) runTypewriter(sceneEl, kickers[0], baseDelay + 0.05, 0.38, '▌');
        var nums6 = getVisibleEls(sceneEl, '.giant-num');
        for (var n6 = 0; n6 < nums6.length; n6++) runCountUp(sceneEl, nums6[n6], baseDelay + 0.08, 0.62, 0.78, 'back.out(1.5)');
        var lead6 = getVisibleEls(sceneEl, '.col-right .lead, .col-right .muted-copy');
        if (lead6.length) {
          pushHudTween(sceneEl, gsap.fromTo(lead6, { opacity: 0, y: 10 }, { opacity: 1, y: 0, duration: 0.42, stagger: 0.08, delay: baseDelay + 0.14, ease: 'power3.out', overwrite: 'auto' }));
        }
        var rows6 = getVisibleEls(sceneEl, '#s07-groups > div');
        if (rows6.length) {
          pushHudTween(sceneEl, gsap.fromTo(
            rows6,
            { opacity: 0, x: 38, skewX: -4 },
            { opacity: 1, x: 0, skewX: 0, duration: 0.48, stagger: 0.11, delay: baseDelay + 0.16, ease: 'power3.out', overwrite: 'auto' }
          ));
          for (var r6 = 0; r6 < rows6.length; r6++) {
            var cntSpan = rows6[r6].querySelector('.mono');
            if (cntSpan) runCountUp(sceneEl, cntSpan, baseDelay + 0.20 + r6 * 0.10, 0.50, 0.90, 'power2.out');
          }
        }
        break;
      }

      case 'mission-briefing': {
        var moonDir = ((stIdx || 0) >= s08PrevMoonIdx) ? 1 : -1;
        s08PrevMoonIdx = stIdx || 0;
        for (var p7 = 0; p7 < panels.length; p7++) {
          triggerPanelFx(panels[p7], isSubstep ? 'is-sheen-sweep' : 'is-scanning');
          if (!isSubstep) {
            pushHudTween(sceneEl, gsap.fromTo(
              panels[p7],
              { opacity: 0, clipPath: 'inset(0% 100% 0% 0%)', webkitClipPath: 'inset(0% 100% 0% 0%)' },
              {
                opacity: 1, clipPath: 'inset(0% 0% 0% 0%)', webkitClipPath: 'inset(0% 0% 0% 0%)',
                duration: 0.56, delay: baseDelay * 0.65, ease: 'power3.out', clearProps: 'clipPath,webkitClipPath', overwrite: 'auto'
              }
            ));
          }
        }
        if (!isSubstep && kickers.length) runCipherDecode(sceneEl, kickers[0], baseDelay + 0.05, 0.36);
        var moonName = document.getElementById('s08-moon-name');
        if (moonName && moonName.offsetParent !== null) {
          runFocusBloom(sceneEl, [moonName], baseDelay + 0.05, 0.50, 0, '0.20em');
        }
        runSplitCurtain(sceneEl, getVisibleEls(sceneEl, '#s08-moon-tag'), 'diag', baseDelay + 0.10, 0.42, 0.04);
        runRuleDraw(sceneEl, rules, baseDelay + 0.12, 'left center', 0.44);
        var facts7 = getVisibleEls(sceneEl, '#s08-moon-facts li');
        if (facts7.length) {
          runDirectionalSlide(sceneEl, facts7, moonDir * 20, 0, baseDelay + 0.16, 0.40, 0.075);
        }
        break;
      }

      case 'timeline-cascade': {
        runWordCascade(sceneEl, sceneEl.querySelector('h1.headline'), baseDelay * 0.6, 0.42, 0.04);
        var deck9 = sceneEl.querySelector('.missions-deck');
        if (deck9) {
          pushHudTween(sceneEl, gsap.fromTo(
            deck9,
            { opacity: 0, y: 24 },
            { opacity: 1, y: 0, duration: 0.48, delay: baseDelay * 0.75, ease: 'power3.out', overwrite: 'auto' }
          ));
        }
        var nodes9 = getVisibleEls(sceneEl, '#s09-track .traj-node');
        if (nodes9.length) {
          pushHudTween(sceneEl, gsap.fromTo(
            nodes9,
            { opacity: 0, y: 16, scale: 0.86 },
            { opacity: 1, y: 0, scale: 1, duration: 0.34, stagger: 0.032, delay: baseDelay + 0.06, ease: 'back.out(1.35)', overwrite: 'auto' }
          ));
        }
        runRuleDraw(sceneEl, rules, baseDelay + 0.18, 'center center', 0.52);
        runSplitCurtain(sceneEl, getVisibleEls(sceneEl, '#s09-m-name, #s09-m-status, #s09-m-discovery'), 'diag', baseDelay + 0.20, 0.44, 0.055);
        break;
      }

      case 'bio-diagnostic': {
        var bioFx = (stIdx === 2) ? 'is-bio-pulse' : 'is-heat-pulse';
        for (var p9 = 0; p9 < panels.length; p9++) {
          triggerPanelFx(panels[p9], bioFx);
          if (!isSubstep) {
            pushHudTween(sceneEl, gsap.fromTo(
              panels[p9],
              { opacity: 0, scale: 1.035 },
              { opacity: 1, scale: 1, duration: 0.54, delay: baseDelay * 0.65, ease: 'power3.out', overwrite: 'auto' }
            ));
          }
        }
        if (!isSubstep && kickers.length) runTypewriter(sceneEl, kickers[0], baseDelay + 0.04, 0.34, '▌');
        var verdict = document.getElementById('s10-verdict');
        if (verdict && verdict.offsetParent !== null) {
          pushHudTween(sceneEl, gsap.fromTo(verdict, { opacity: 0, scale: 1.12 }, { opacity: 1, scale: 1, duration: 0.40, delay: baseDelay + 0.05, ease: 'back.out(1.4)', overwrite: 'auto' }));
        }
        var t10 = document.getElementById('s10-title');
        if (t10) runWordCascade(sceneEl, t10, baseDelay + 0.07, 0.38, 0.04);
        runDirectionalSlide(sceneEl, getVisibleEls(sceneEl, '#s10-sub, #s10-summary'), 0, 12, baseDelay + 0.10, 0.38, 0.06);
        var chkRows = getVisibleEls(sceneEl, '#s10-checks > div');
        if (chkRows.length) {
          runFlipReveal(sceneEl, chkRows, baseDelay + 0.13, 0.40, 0.085);
        }
        var pills = getVisibleEls(sceneEl, '#s10-checks .js-check-pill');
        if (pills.length) {
          pushHudTween(sceneEl, gsap.fromTo(
            pills,
            { opacity: 0, scale: 0.5 },
            { opacity: 1, scale: 1, duration: 0.34, stagger: 0.09, delay: baseDelay + 0.22, ease: 'back.out(2.0)', overwrite: 'auto' }
          ));
        }
        break;
      }

      case 'record-spotlight': {
        var subVar = (stIdx || 0) % 5;
        var panelClasses = ['is-sheen-sweep', 'is-scanning-h', 'is-mag-pulse', 'is-heat-pulse', 'is-impact-pulse'];
        for (var p10 = 0; p10 < panels.length; p10++) {
          triggerPanelFx(panels[p10], panelClasses[subVar]);
          if (!isSubstep) {
            pushHudTween(sceneEl, gsap.fromTo(
              panels[p10],
              { opacity: 0, x: 18, y: 22 },
              { opacity: 1, x: 0, y: 0, duration: 0.54, delay: baseDelay * 0.65, ease: 'power3.out', overwrite: 'auto' }
            ));
          }
        }
        if (!isSubstep && kickers.length) runTypewriter(sceneEl, kickers[0], baseDelay + 0.04, 0.34, '▌');
        var metEl = document.getElementById('s11-metric');
        if (metEl && metEl.offsetParent !== null) {
          if (!runCountUp(sceneEl, metEl, baseDelay + 0.05, 0.58, 0.90, 'power3.out')) {
            pushHudTween(sceneEl, gsap.fromTo(metEl, { opacity: 0, scale: 0.92 }, { opacity: 1, scale: 1, duration: 0.42, delay: baseDelay + 0.05, ease: 'back.out(1.3)', overwrite: 'auto' }));
            runCipherDecode(sceneEl, metEl, baseDelay + 0.07, 0.40);
          }
        }
        runRuleDraw(sceneEl, rules, baseDelay + 0.11, subVar === 2 ? 'center center' : 'left center', 0.46);

        var recText = getVisibleEls(sceneEl, '#s11-metric-lbl, #s11-title, #s11-desc');
        if (subVar === 0) {
          var t0 = document.getElementById('s11-title');
          if (t0) runWordCascade(sceneEl, t0, baseDelay + 0.09, 0.40, 0.04);
          runClipWipe(sceneEl, getVisibleEls(sceneEl, '#s11-metric-lbl, #s11-desc'), 'left', baseDelay + 0.12, 0.42, 0.06);
        } else if (subVar === 1) {
          runFocusBloom(sceneEl, recText, baseDelay + 0.08, 0.48, 0.06, null);
        } else if (subVar === 2) {
          runSplitCurtain(sceneEl, recText, 'center', baseDelay + 0.09, 0.44, 0.055);
        } else if (subVar === 3) {
          var t3 = document.getElementById('s11-title');
          if (t3) runWordCascade(sceneEl, t3, baseDelay + 0.09, 0.38, 0.04);
          runClipWipe(sceneEl, getVisibleEls(sceneEl, '#s11-metric-lbl, #s11-desc'), 'up', baseDelay + 0.12, 0.42, 0.06);
        } else {
          var lbl11 = document.getElementById('s11-metric-lbl');
          if (lbl11) runCipherDecode(sceneEl, lbl11, baseDelay + 0.07, 0.38);
          runFlipReveal(sceneEl, getVisibleEls(sceneEl, '#s11-title, #s11-desc'), baseDelay + 0.10, 0.44, 0.07);
        }
        var extra11 = getVisibleEls(sceneEl, '#s11-grs-controls, #s11-pole-controls, #s11-heat-legend, #s11-shield-controls');
        if (extra11.length) {
          runDirectionalSlide(sceneEl, extra11, 0, 12, baseDelay + 0.20, 0.38, 0.05);
        }
        break;
      }

      case 'cinema-credits': {
        runRuleDraw(sceneEl, rules, baseDelay + 0.04, 'left center', 0.80);
        var finHead = getVisibleEls(sceneEl, 'h1.headline');
        if (finHead.length) {
          pushHudTween(sceneEl, gsap.fromTo(
            finHead,
            { opacity: 0, y: 26, filter: 'blur(11px)' },
            { opacity: 1, y: 0, filter: 'blur(0px)', duration: 0.88, delay: baseDelay + 0.14, ease: 'power2.out', clearProps: 'filter', overwrite: 'auto' }
          ));
        }
        var finSub = getVisibleEls(sceneEl, ':scope > p.mono, :scope > div:last-child');
        if (finSub.length) {
          pushHudTween(sceneEl, gsap.fromTo(
            finSub,
            { opacity: 0, y: 16 },
            { opacity: 1, y: 0, duration: 0.56, stagger: 0.18, delay: baseDelay + 0.38, ease: 'power2.out', overwrite: 'auto' }
          ));
        }
        break;
      }

      case 'quiz-deck': {
        if (kickers.length) runTypewriter(sceneEl, kickers[0], baseDelay + 0.04, 0.36, '▌');
        var qHead = sceneEl.querySelector('h1.headline');
        if (qHead) runWordCascade(sceneEl, qHead, baseDelay + 0.06, 0.40, 0.05);
        var qRows = getVisibleEls(sceneEl, '.quiz-row');
        if (qRows.length) {
          runFlipReveal(sceneEl, qRows, baseDelay + 0.12, 0.48, 0.11);
        }
        break;
      }

      case 'alien-thanks': {
        var alienDelay = baseDelay + 0.65;
        var alienWrap = sceneEl.querySelector('.alien-actor-wrap');
        var bubble = sceneEl.querySelector('.alien-bubble');
        var footer = sceneEl.querySelector('.alien-footer');
        if (bubble) bubble.classList.remove('is-bobbing');
        if (alienWrap) {
          pushHudTween(sceneEl, gsap.fromTo(
            alienWrap,
            { opacity: 0, y: 54, scale: 0.88 },
            { opacity: 1, y: 0, scale: 1, duration: 0.68, delay: alienDelay, ease: 'back.out(1.35)', clearProps: 'transform', overwrite: 'auto' }
          ));
        }
        if (bubble) {
          pushHudTween(sceneEl, gsap.fromTo(
            bubble,
            { opacity: 0, scale: 0.25, x: -16 },
            {
              opacity: 1, scale: 1, x: 0, duration: 0.56, delay: alienDelay + 0.34, ease: 'back.out(1.75)', clearProps: 'transform', overwrite: 'auto',
              onComplete: function () {
                if (activeIdx === 12) bubble.classList.add('is-bobbing');
              }
            }
          ));
        }
        if (footer) {
          pushHudTween(sceneEl, gsap.fromTo(
            footer,
            { opacity: 0, y: 18 },
            { opacity: 1, y: 0, duration: 0.52, delay: alienDelay + 0.54, ease: 'power3.out', clearProps: 'transform', overwrite: 'auto' }
          ));
        }
        break;
      }
    }
  }

  function updateHudForScene(sIdx, stIdx, instant, prevIdx, isSubstep) {
    document.body.classList.toggle('is-title-scene', sIdx === 0);
    if (sIdx !== 9 || stIdx !== 4) {
      stopShieldBlenderVideo(Boolean(instant));
      setCinemaHudDim(false, '');
    }
    if (sIdx === 12) {
      startAlienFinale(Boolean(instant));
    } else {
      stopAlienFinale();
    }

    if (scrimEl) {
      scrimEl.className = 'hud-scrim scrim-' + (SCENE_META[sIdx] ? SCENE_META[sIdx].scrim : 'none');
    }

    if (isSubstep && !instant && !reduce && typeof gsap !== 'undefined') {
      var curHud = hudScenes[sIdx];
      if (curHud) {
        killHudTweens(curHud);
        applyHudContent(sIdx, stIdx, instant);
        gsap.killTweensOf(curHud);
        curHud.style.opacity = '1';
        curHud.style.transform = 'none';
        animateHudEntrance(curHud, 0.04, true, false, sIdx, stIdx);
        return;
      }
    }

    if (hudScenes[sIdx]) killHudTweens(hudScenes[sIdx]);
    applyHudContent(sIdx, stIdx, instant);

    var appearDelay = (sIdx === 1 && prevIdx === 0) ? 0.55 : 0.22;
    for (var i = 0; i < hudScenes.length; i++) {
      var active = i === sIdx;
      var wasActive = hudScenes[i].classList.contains('is-active');
      if (active) {
        hudScenes[i].classList.remove('is-leaving');
        hudScenes[i].classList.add('is-active');
        if (!instant && !reduce && typeof gsap !== 'undefined') {
          gsap.killTweensOf(hudScenes[i]);
          gsap.fromTo(
            hudScenes[i],
            { opacity: 0, y: 10 },
            { opacity: 1, y: 0, duration: 0.48, delay: appearDelay * 0.65, ease: 'power3.out', overwrite: 'auto' }
          );
          animateHudEntrance(hudScenes[i], appearDelay, false, false, sIdx, stIdx);
        } else {
          if (typeof gsap !== 'undefined') gsap.killTweensOf(hudScenes[i]);
          hudScenes[i].style.opacity = '1';
          hudScenes[i].style.transform = 'none';
          animateHudEntrance(hudScenes[i], 0, false, true, sIdx, stIdx);
        }
      } else if (wasActive && !instant && !reduce && typeof gsap !== 'undefined') {
        (function (el) {
          killHudTweens(el);
          el.classList.add('is-leaving');
          gsap.killTweensOf(el);
          gsap.to(el, {
            opacity: 0, y: -10, duration: 0.24, ease: 'power2.in', overwrite: 'auto',
            onComplete: function () { el.classList.remove('is-active', 'is-leaving'); }
          });
        })(hudScenes[i]);
      } else {
        if (typeof gsap !== 'undefined') gsap.killTweensOf(hudScenes[i]);
        killHudTweens(hudScenes[i]);
        hudScenes[i].classList.remove('is-active', 'is-leaving');
      }
    }
  }

  function canUseVideoIntro() {
    return Boolean(introVideoEl && !forceRealtimeIntro && !videoModeFailed);
  }

  function canUseShieldVideo() {
    return Boolean(shieldVideoEl && shieldVideoLayerEl && !forceRealtimeShield && !shieldVideoFailed);
  }

  function updateShieldCaptionForTime(t) {
    if (!shieldVideoActive) return;
    if (t < 3.6) {
      setCinemaHudDim(true, 'Угроза Земле · курс прямо на Землю');
    } else if (t < 7.0) {
      setCinemaHudDim(true, 'Гравитация Юпитера искривляет орбиту');
    } else if (t < 9.6) {
      setCinemaHudDim(true, 'Удар по атмосфере Юпитера · Земля спасена');
    } else {
      setCinemaHudDim(false, '');
    }
  }

  function fallbackShieldToWebGL(instantAftermath) {
    shieldVideoFailed = true;
    stopShieldBlenderVideo();
    setCinemaHudDim(false, '');
    if (!instantAftermath && activeIdx === 9 && activeStep === 4 && window.JupiterWorld && window.JupiterWorld.replayCometShield) {
      window.JupiterWorld.replayCometShield();
    }
  }

  function clearShieldTimers() {
    if (shieldExitTimer) { clearTimeout(shieldExitTimer); shieldExitTimer = null; }
    if (shieldPauseTimer) { clearTimeout(shieldPauseTimer); shieldPauseTimer = null; }
  }

  function stopShieldBlenderVideo(instant) {
    var token = ++shieldPlayToken;
    clearShieldTimers();
    var wasActive = shieldVideoActive || Boolean(shieldVideoLayerEl && shieldVideoLayerEl.classList.contains('is-active'));
    shieldVideoActive = false;
    if (!wasActive) {
      if (shieldVideoEl) shieldVideoEl.classList.remove('is-revealed');
      if (shieldVideoLayerEl) shieldVideoLayerEl.classList.remove('is-active');
      return;
    }

    if (window.JupiterWorld && window.JupiterWorld.setRenderPaused && videoIntroState === 'done' && !preloadActive) {
      window.JupiterWorld.setRenderPaused(false);
    }

    if (instant || reduce) {
      if (shieldVideoEl) {
        shieldVideoEl.classList.remove('is-revealed');
        try { shieldVideoEl.pause(); } catch (e) {}
      }
      if (shieldVideoLayerEl) shieldVideoLayerEl.classList.remove('is-active');
      return;
    }

    if (shieldVideoEl) shieldVideoEl.classList.remove('is-revealed');
    shieldExitTimer = setTimeout(function () {
      shieldExitTimer = null;
      if (shieldVideoActive || token !== shieldPlayToken) return;
      if (shieldVideoEl) {
        try { shieldVideoEl.pause(); } catch (e) {}
      }
      if (shieldVideoLayerEl) shieldVideoLayerEl.classList.remove('is-active');
    }, 310);
  }

  function startShieldBlenderVideo(instantAftermath) {
    if (!canUseShieldVideo()) return;
    var token = ++shieldPlayToken;
    clearShieldTimers();
    shieldVideoActive = true;
    var pA = document.getElementById('s11-pin-a');
    var pB = document.getElementById('s11-pin-b');
    if (pA) pA.classList.remove('is-visible', 'is-below');
    if (pB) pB.classList.remove('is-visible', 'is-below');

    if (instantAftermath || reduce) {
      if (shieldVideoLayerEl) shieldVideoLayerEl.classList.add('is-active');
      if (shieldVideoEl) shieldVideoEl.classList.add('is-revealed');
      if (window.JupiterWorld && window.JupiterWorld.setRenderPaused) {
        window.JupiterWorld.setRenderPaused(true);
      }
      setCinemaHudDim(false, '');
      try { shieldVideoEl.pause(); } catch (e) {}
      var seekAftermath = function () {
        if (!shieldVideoActive || token !== shieldPlayToken) return;
        if (shieldVideoEl.duration && isFinite(shieldVideoEl.duration)) {
          try { shieldVideoEl.currentTime = Math.max(0, shieldVideoEl.duration - 0.05); } catch (e) {}
        }
        try { shieldVideoEl.pause(); } catch (e) {}
      };
      if (shieldVideoEl.readyState >= 1) {
        seekAftermath();
      } else {
        shieldVideoEl.addEventListener('loadedmetadata', seekAftermath, { once: true });
      }
      return;
    }

    setCinemaHudDim(true, 'Угроза Земле · курс прямо на Землю');
    if (shieldVideoEl) shieldVideoEl.classList.remove('is-revealed');
    if (shieldVideoLayerEl) shieldVideoLayerEl.classList.add('is-active');

    shieldPauseTimer = setTimeout(function () {
      shieldPauseTimer = null;
      if (!shieldVideoActive || token !== shieldPlayToken) return;
      if (window.JupiterWorld && window.JupiterWorld.setRenderPaused) {
        window.JupiterWorld.setRenderPaused(true);
      }
    }, 420);

    var revealVideo = function () {
      if (!shieldVideoActive || token !== shieldPlayToken || !shieldVideoEl) return;
      shieldVideoEl.classList.add('is-revealed');
    };

    try {
      shieldVideoEl.muted = true;
      shieldVideoEl.currentTime = 0;
    } catch (e) {}
    var p = shieldVideoEl.play();
    var fallbackRevTimer = setTimeout(revealVideo, 240);
    if (typeof shieldVideoEl.requestVideoFrameCallback === 'function') {
      shieldVideoEl.requestVideoFrameCallback(function () {
        clearTimeout(fallbackRevTimer);
        revealVideo();
      });
    } else if (typeof requestAnimationFrame === 'function') {
      shieldVideoEl.addEventListener('playing', function () {
        requestAnimationFrame(function () {
          clearTimeout(fallbackRevTimer);
          revealVideo();
        });
      }, { once: true });
    }
    if (p && typeof p.catch === 'function') {
      p.catch(function () {
        clearTimeout(fallbackRevTimer);
        if (token !== shieldPlayToken || !shieldVideoActive) return;
        fallbackShieldToWebGL(false);
      });
    }
  }

  function getActiveIntroState() {
    if (videoIntroState !== 'done') return videoIntroState;
    if (window.JupiterWorld && window.JupiterWorld.getIntroState) {
      return window.JupiterWorld.getIntroState();
    }
    return 'done';
  }

  function finishVideoIntro(immediateHide) {
    if (videoHideTimer) { clearTimeout(videoHideTimer); videoHideTimer = null; }
    videoIntroState = 'done';
    if (introStartHintEl) introStartHintEl.classList.add('is-gone');
    if (introTitleEl) introTitleEl.style.opacity = '0';
    var cardEl = document.getElementById('intro-planet-card');
    if (cardEl) cardEl.style.opacity = '0';
    if (introFlashEl) introFlashEl.style.opacity = '0';
    if (window.JupiterWorld) {
      if (window.JupiterWorld.setRenderPaused) window.JupiterWorld.setRenderPaused(false);
      if (window.JupiterWorld.snapTo) window.JupiterWorld.snapTo(0, 0);
    }
    document.body.classList.remove('is-intro-active');
    updateHudForScene(0, 0, true, 0, false);
    updateChrome();
    if (introVideoEl) {
      try { introVideoEl.volume = 0; introVideoEl.pause(); } catch (e) {}
    }
    if (immediateHide) {
      if (introVideoEl) introVideoEl.classList.remove('is-active');
      if (introOverlayEl) introOverlayEl.classList.remove('is-visible');
    } else {
      var hideFade = function () {
        if (videoIntroState !== 'done') return;
        if (introVideoEl) introVideoEl.classList.remove('is-active');
        if (introOverlayEl) {
          videoHideTimer = setTimeout(function () {
            videoHideTimer = null;
            if (videoIntroState === 'done' && introOverlayEl) {
              introOverlayEl.classList.remove('is-visible');
            }
          }, 400);
        }
      };
      if (typeof requestAnimationFrame === 'function') {
        requestAnimationFrame(function () { requestAnimationFrame(hideFade); });
      } else {
        hideFade();
      }
    }
  }

  function startVideoIntroStandby() {
    if (!canUseVideoIntro()) {
      if (window.JupiterWorld && window.JupiterWorld.startIntroStandby) window.JupiterWorld.startIntroStandby();
      return;
    }
    if (videoHideTimer) { clearTimeout(videoHideTimer); videoHideTimer = null; }
    videoIntroState = 'standby';
    if (window.JupiterWorld) {
      if (window.JupiterWorld.snapTo) window.JupiterWorld.snapTo(0, 0);
      if (window.JupiterWorld.setRenderPaused) window.JupiterWorld.setRenderPaused(true);
    }
    if (introOverlayEl) introOverlayEl.classList.add('is-visible');
    if (introStartHintEl) introStartHintEl.classList.remove('is-gone');
    if (introTitleEl) introTitleEl.style.opacity = '0';
    var cardElStandby = document.getElementById('intro-planet-card');
    if (cardElStandby) cardElStandby.style.opacity = '0';
    if (introFlashEl) introFlashEl.style.opacity = '0';
    document.body.classList.add('is-intro-active');
    try { introVideoEl.pause(); introVideoEl.currentTime = 0; introVideoEl.volume = 1.0; } catch (e) {}
    introVideoEl.classList.add('is-active');
  }

  function goTo(sIdx, stIdx, instant) {
    if (videoIntroState !== 'done') {
      finishVideoIntro(true);
    }
    if (window.JupiterWorld && window.JupiterWorld.getIntroState && window.JupiterWorld.getIntroState() !== 'done') {
      window.JupiterWorld.skipIntro();
    }
    var prevIdx = activeIdx;
    var clamped = Math.max(0, Math.min(SCENE_META.length - 1, sIdx));
    if (prevIdx !== clamped) s05StarTouched = false;
    var maxSt = SCENE_META[clamped].steps - 1;
    prevHudIdx = prevIdx;
    activeIdx = clamped;
    activeStep = Math.max(0, Math.min(maxSt, stIdx || 0));

    if (instant) document.body.classList.add('no-transitions');

    if (window.JupiterWorld && window.JupiterWorld.isReady()) {
      if (instant) window.JupiterWorld.snapTo(activeIdx, activeStep);
      else window.JupiterWorld.flyTo(activeIdx, activeStep);
    }

    updateHudForScene(activeIdx, activeStep, instant, prevIdx, false);
    updateChrome();
    if (instant) {
      void document.body.offsetHeight;
      document.body.classList.remove('no-transitions');
    }
    window.history.replaceState(null, '', '#' + (activeIdx + 1));
  }

  function setStep(stIdx, instant) {
    var maxSt = SCENE_META[activeIdx].steps - 1;
    activeStep = Math.max(0, Math.min(maxSt, stIdx));
    if (instant) document.body.classList.add('no-transitions');
    if (window.JupiterWorld && window.JupiterWorld.isReady()) {
      if (instant) window.JupiterWorld.snapTo(activeIdx, activeStep);
      else window.JupiterWorld.flyTo(activeIdx, activeStep);
    }
    updateHudForScene(activeIdx, activeStep, instant, activeIdx, !instant);
    updateChrome();
    if (instant) {
      void document.body.offsetHeight;
      document.body.classList.remove('no-transitions');
    }
  }

  function canAct() {
    var now = Date.now();
    if (now - lastActionTs < 250) return false;
    lastActionTs = now;
    return true;
  }

  function nextAction() {
    if (!canAct()) return;
    if (activeStep < SCENE_META[activeIdx].steps - 1) {
      setStep(activeStep + 1, false);
    } else if (activeIdx < SCENE_META.length - 1) {
      goTo(activeIdx + 1, 0, false);
    }
  }

  function prevAction() {
    if (!canAct()) return;
    if (activeStep > 0) {
      setStep(activeStep - 1, false);
    } else if (activeIdx > 0) {
      goTo(activeIdx - 1, SCENE_META[activeIdx - 1].steps - 1, false);
    }
  }

  /* ---- Scene 2: Scale & Weight ---- */
  function renderS02(st) {
    var tabs = document.querySelectorAll('[data-s02-step]');
    for (var i = 0; i < tabs.length; i++) tabs[i].classList.toggle('is-active', i === st);
    var p0 = document.getElementById('s02-pane-size');
    var p1 = document.getElementById('s02-pane-mass');
    if (p0) p0.style.display = st === 0 ? 'flex' : 'none';
    if (p1) p1.style.display = st === 1 ? 'flex' : 'none';
    var ew = document.getElementById('s02-weight-earth');
    var jw = document.getElementById('s02-weight-jup');
    if (ew) ew.textContent = s02MassKg + ' кг';
    if (jw) jw.textContent = Math.round(s02MassKg * 2.528) + ' кг';
  }

  /* ---- Scene 4: Chemistry & Star Threshold ---- */
  function renderS05(st, fromStarClick) {
    var data = window.JUPITER_DATA.chemistry;
    var items = s05ChemMode === 'volume' ? data.byVolume : data.byMass;
    var barsEl = document.getElementById('s05-bars');
    if (barsEl) {
      barsEl.innerHTML = '';
      var curWidths = [];
      for (var i = 0; i < items.length; i++) {
        var it = items[i];
        var pctText = it.pct.toFixed(1).replace('.', ',') + '%';
        var col = i === 0 ? 'var(--ice)' : (i === 1 ? 'var(--accent)' : 'var(--warn)');
        var targetW = Math.max(3, it.pct);
        curWidths.push(targetW);
        var row = document.createElement('div');
        row.style.cssText = 'display:flex;flex-direction:column;gap:0.55vmin;';
        row.innerHTML =
          '<div style="display:flex;justify-content:space-between;align-items:baseline;gap:10px;">' +
            '<span class="body-copy">' + it.label + '</span>' +
            '<span class="mono js-chem-pct" style="font-size:clamp(20px,3.0vmin,30px);color:' + col + ';">' + pctText + '</span>' +
          '</div>' +
          '<div style="height:3px;width:100%;background:rgba(242,239,233,0.18);">' +
            '<div data-bar-fill="1" data-target-w="' + targetW + '" style="height:100%;width:' + targetW + '%;background:' + col + ';"></div>' +
          '</div>' +
          '<div class="muted-copy" style="font-size:clamp(14px,1.85vmin,17px);">' + it.note + '</div>';
        barsEl.appendChild(row);
      }
      if (!fromStarClick) s05LastBars = curWidths;
    }
    var ex = document.getElementById('s05-explain');
    if (ex) {
      ex.textContent = s05ChemMode === 'volume'
        ? 'По числу молекул Юпитер почти повторяет газовое облако, из которого родилось Солнце.'
        : 'Атом гелия почти вдвое тяжелее молекулы H₂, а в недрах часть гелия оседает к центру — поэтому по массе его доля заметно выше, чем по объёму.';
    }

    if (!fromStarClick) {
      if (st === 1 && !s05StarTouched) s05StarIdx = 2;
      else if (st === 0 && !s05StarTouched) s05StarIdx = 0;
    }

    var starPane = document.getElementById('s05-star-pane');
    if (starPane) starPane.style.display = st === 1 ? 'flex' : 'none';

    var starBtns = document.querySelectorAll('[data-s05-star]');
    for (var k = 0; k < starBtns.length; k++) starBtns[k].classList.toggle('is-active', k === s05StarIdx);
    var sItem = data.starThresholds[s05StarIdx] || data.starThresholds[0];
    var stTitle = document.getElementById('s05-star-title');
    var stTag = document.getElementById('s05-star-tag');
    var stDesc = document.getElementById('s05-star-desc');
    if (stTitle) stTitle.textContent = sItem.title;
    if (stTag) stTag.textContent = sItem.tag;
    if (stDesc) stDesc.textContent = sItem.desc;
  }

  /* ---- Scene 6: 3D Cutaway & Galileo Probe ---- */
  function depthToSlider(km) {
    if (km <= 150) return Math.round((km / 150) * 250);
    if (km <= 1000) return Math.round(250 + ((km - 150) / 850) * 200);
    if (km <= 25000) return Math.round(450 + ((km - 1000) / 24000) * 300);
    return Math.round(750 + ((km - 25000) / 45000) * 250);
  }
  function sliderToDepth(v) {
    if (v <= 250) return Math.round((v / 250) * 150);
    if (v <= 450) return Math.round(150 + ((v - 250) / 200) * 850);
    if (v <= 750) return Math.round(1000 + ((v - 450) / 300) * 24000);
    return Math.round(25000 + ((v - 750) / 250) * 45000);
  }
  function renderS06ByDepth(km, normSlider) {
    var layers = window.JUPITER_DATA.descentLayers;
    var layer = km < 40 ? layers[0] : (km < 125 ? layers[1] : (km <= 350 ? layers[2] : (km < 18000 ? layers[3] : (km < 46000 ? layers[4] : layers[5]))));
    var isExactPreset = Math.abs(km - layer.depthKm) <= (layer.depthKm < 300 ? 5 : 400);
    var p = isExactPreset ? layer.pressure : (km < 30 ? '1–3 бар' : (km < 125 ? '5–14 бар' : (km <= 260 ? '22–23 бар' : (km < 3000 ? '~120 тыс. бар' : (km < 18000 ? '~400–600 тыс. бар' : (km < 46000 ? '2–20 млн бар' : '45–70 млн бар'))))));
    var t = isExactPreset ? layer.temp : (km < 30 ? '−145…−80 °C' : (km < 125 ? '−20…+75 °C' : (km <= 260 ? '+152 °C' : (km < 3000 ? '+2 200 °C' : (km < 18000 ? '+4 500…+5 500 °C' : (km < 46000 ? '+12 000 °C' : '+22 000 °C'))))));

    var dOut = document.getElementById('s06-depth-out');
    var pOut = document.getElementById('s06-press-out');
    var tOut = document.getElementById('s06-temp-out');
    var phOut = document.getElementById('s06-phase-out');
    var bEl = document.getElementById('s06-layer-badge');
    var tiEl = document.getElementById('s06-layer-title');
    var deEl = document.getElementById('s06-layer-desc');

    if (dOut) dOut.textContent = km.toLocaleString('ru-RU') + ' км';
    if (pOut) pOut.textContent = p;
    if (tOut) tOut.textContent = t;
    if (phOut) phOut.textContent = layer.phase;
    if (bEl) { bEl.textContent = layer.badge; bEl.style.color = layer.isGalileo ? '#FF6B6B' : 'var(--accent)'; }
    if (tiEl) tiEl.textContent = layer.title;
    if (deEl) deEl.textContent = layer.desc;

    var stops = document.querySelectorAll('[data-s06-step]');
    for (var i = 0; i < stops.length; i++) {
      var tk = PRESET_DEPTHS[i];
      stops[i].classList.toggle('is-active', Math.abs(km - tk) <= (tk < 300 ? 35 : 5000));
    }

    var layerIdx = km < 80 ? 0 : (km <= 350 ? 1 : (km < 18000 ? 2 : (km < 46000 ? 3 : 4)));
    var shortLabels = [
      'ОБЛАКА · 0 КМ',
      'ЗОНД «ГАЛИЛЕО» · 150 КМ',
      'ЖИДКИЙ ВОДОРОД · ' + km.toLocaleString('ru-RU') + ' КМ',
      'МЕТАЛЛИЧЕСКИЙ ВОДОРОД · ' + km.toLocaleString('ru-RU') + ' КМ',
      'ЯДРО · ' + km.toLocaleString('ru-RU') + ' КМ'
    ];
    if (window.JupiterWorld) window.JupiterWorld.setCutawayDepth(normSlider, layerIdx, shortLabels[layerIdx]);
  }
  function renderS06ByStep(st) {
    var km = PRESET_DEPTHS[st] !== undefined ? PRESET_DEPTHS[st] : 0;
    var sv = depthToSlider(km);
    var sl = document.getElementById('s06-depth-range');
    if (sl) sl.value = String(sv);
    renderS06ByDepth(km, sv / 1000);
  }

  /* ---- Scene 7: 115 Moons ---- */
  function renderS07() {
    var el = document.getElementById('s07-groups');
    if (!el || el.children.length > 0) return;
    var groups = window.JUPITER_DATA.moonsSummary.groups;
    for (var i = 0; i < groups.length; i++) {
      var g = groups[i];
      var row = document.createElement('div');
      row.style.cssText = 'border-top:var(--hair) solid var(--line);padding:1.6vmin 0;display:grid;grid-template-columns:8.5vmin 1fr;gap:2vmin;align-items:baseline;';
      row.innerHTML =
        '<span class="mono" style="font-size:clamp(24px,3.8vmin,40px);color:' + (i === 0 ? 'var(--accent)' : (i === 1 ? 'var(--ice)' : 'var(--fg)')) + ';">' + g.count + '</span>' +
        '<div>' +
          '<div style="display:flex;justify-content:space-between;align-items:baseline;gap:10px;flex-wrap:wrap;">' +
            '<span style="font-size:clamp(17px,2.4vmin,24px);font-weight:500;">' + g.title + '</span>' +
            '<span class="mono" style="font-size:15px;color:var(--ice);">' + g.massShare + '</span>' +
          '</div>' +
          '<p class="muted-copy" style="margin-top:0.4vmin;">' + g.desc + '</p>' +
        '</div>';
      el.appendChild(row);
    }
  }

  /* ---- Scene 8: Galilean Fly-to ---- */
  function renderS08(st) {
    var m = window.JUPITER_DATA.galileanMoons[st] || window.JUPITER_DATA.galileanMoons[0];
    var btns = document.querySelectorAll('[data-moon]');
    for (var i = 0; i < btns.length; i++) btns[i].classList.toggle('is-active', i === st);

    var nEl = document.getElementById('s08-moon-name');
    var tEl = document.getElementById('s08-moon-tag');
    var dEl = document.getElementById('s08-moon-diam');
    var pEl = document.getElementById('s08-moon-period');
    var fEl = document.getElementById('s08-moon-facts');

    if (nEl) { nEl.textContent = m.name; nEl.style.color = m.color; }
    if (tEl) tEl.textContent = m.tag;
    if (dEl) dEl.textContent = m.diameterKm.toLocaleString('ru-RU') + ' км';
    if (pEl) pEl.textContent = String(m.periodDays).replace('.', ',') + ' сут';
    if (fEl) {
      fEl.innerHTML = '';
      for (var j = 0; j < m.facts.length; j++) {
        var li = document.createElement('li');
        li.textContent = m.facts[j];
        fEl.appendChild(li);
      }
    }
  }

  /* ---- Scene 9: 11 Missions ---- */
  function matchesM(m) {
    if (s09Filter === 'all') return true;
    if (s09Filter === 'orbiter') return m.type === 'orbiter' || m.type === 'enroute';
    return m.type === s09Filter;
  }
  function renderS09() {
    var track = document.getElementById('s09-track');
    var list = window.JUPITER_DATA.missions;
    if (track) {
      track.innerHTML = '';
      for (var i = 0; i < list.length; i++) {
        (function (m, idx) {
          var isLive = (m.id === 'juno' || m.type === 'enroute');
          var btn = document.createElement('button');
          btn.type = 'button';
          btn.className = 'traj-node' + (m.id === s09SelectedId ? ' is-active' : '') + (isLive ? ' is-live' : '') + (!matchesM(m) ? ' is-dim' : '');
          btn.innerHTML = '<span class="traj-dot"></span><span class="mono" style="font-size:12px;">' + m.years + '</span><span style="font-size:13px;font-weight:500;line-height:1.1;">' + m.name + '</span>';
          btn.addEventListener('click', function (e) {
            e.stopPropagation();
            var dirX = (idx >= s09PrevMissionIdx) ? 20 : -20;
            s09PrevMissionIdx = idx;
            s09SelectedId = m.id;
            if (window.JupiterWorld) window.JupiterWorld.setMission(s09SelectedId);
            renderS09();
            if (!reduce && typeof gsap !== 'undefined' && hudScenes[7]) {
              killHudTweens(hudScenes[7]);
              var mHead = getVisibleEls(hudScenes[7], '#s09-m-name, #s09-m-years, #s09-m-agency');
              if (mHead.length) runDirectionalSlide(hudScenes[7], mHead, dirX, 0, 0, 0.34, 0.03);
              var mSt = document.getElementById('s09-m-status');
              if (mSt) runSplitCurtain(hudScenes[7], [mSt], 'center', 0.04, 0.34, 0);
              var mDisc = document.getElementById('s09-m-discovery');
              if (mDisc) runDirectionalSlide(hudScenes[7], [mDisc], dirX * 0.7, 0, 0.05, 0.36, 0);
            }
          });
          track.appendChild(btn);
        })(list[i], i);
      }
    }
    var cur = list.find(function (x) { return x.id === s09SelectedId; }) || list[8];
    var mn = document.getElementById('s09-m-name');
    var my = document.getElementById('s09-m-years');
    var ma = document.getElementById('s09-m-agency');
    var ms = document.getElementById('s09-m-status');
    var md = document.getElementById('s09-m-discovery');
    if (mn) mn.textContent = cur.name;
    if (my) my.textContent = cur.years;
    if (ma) ma.textContent = cur.agency;
    if (ms) {
      ms.textContent = cur.statusLabel;
      ms.style.color = cur.id === 'juno' ? 'var(--ok)' : (cur.type === 'enroute' ? 'var(--ice)' : 'var(--accent)');
    }
    if (md) md.textContent = cur.discovery;
  }

  /* ---- Scene 10: Life? ---- */
  function renderS10(st) {
    var ids = ['clouds', 'surface', 'ocean'];
    var envId = ids[st] || 'ocean';
    var env = window.JUPITER_DATA.lifeEnvs.find(function (x) { return x.id === envId; }) || window.JUPITER_DATA.lifeEnvs[2];
    var tabs = document.querySelectorAll('[data-s10-step]');
    for (var i = 0; i < tabs.length; i++) tabs[i].classList.toggle('is-active', i === st);

    var ti = document.getElementById('s10-title');
    var su = document.getElementById('s10-sub');
    var ve = document.getElementById('s10-verdict');
    var ch = document.getElementById('s10-checks');
    var sm = document.getElementById('s10-summary');

    if (ti) ti.textContent = env.title;
    if (su) su.textContent = env.subtitle;
    if (sm) sm.textContent = env.summary;
    if (ve) {
      ve.textContent = env.verdict;
      ve.style.color = env.verdictTone === 'ok' ? 'var(--ok)' : (env.verdictTone === 'warn' ? 'var(--warn)' : 'var(--danger)');
    }
    if (ch) {
      ch.innerHTML = '';
      for (var c = 0; c < env.checks.length; c++) {
        var rowData = env.checks[c];
        var stLabel = rowData.state === 'ok' ? 'ЕСТЬ' : (rowData.state === 'warn' ? 'СПОРНО' : 'НЕТ');
        var stCol = rowData.state === 'ok' ? 'var(--ok)' : (rowData.state === 'warn' ? 'var(--warn)' : 'var(--danger)');
        var div = document.createElement('div');
        div.style.cssText = 'border-top:var(--hair) solid var(--line);padding:1.3vmin 0;';
        div.innerHTML =
          '<div style="display:flex;justify-content:space-between;align-items:baseline;">' +
            '<span style="font-weight:500;">' + rowData.label + '</span>' +
            '<span class="mono js-check-pill" style="font-size:15px;color:' + stCol + ';">' + stLabel + '</span>' +
          '</div>' +
          '<p class="muted-copy" style="margin-top:0.3vmin;">' + rowData.text + '</p>';
        ch.appendChild(div);
      }
    }
  }

  /* ---- Scene 11: 5 Uniques ---- */
  function updateGrsReadout(yr) {
    s11GrsYear = Math.max(1880, Math.min(2026, Math.round(yr)));
    var norm = (s11GrsYear - 1880) / (2026 - 1880);
    var km = Math.round(41000 - norm * (41000 - 13500));
    var earths = (km / 12742).toFixed(1).replace('.', ',');
    var yEl = document.getElementById('s11-grs-year');
    var kmEl = document.getElementById('s11-grs-km');
    var sl = document.getElementById('s11-grs-range');
    if (yEl) yEl.textContent = String(s11GrsYear) + ' г.';
    if (kmEl) kmEl.textContent = '~' + km.toLocaleString('ru-RU') + ' км · ' + earths + ' Земли';
    if (sl) sl.value = String(s11GrsYear);
    if (window.JupiterWorld && window.JupiterWorld.setGrsYear) window.JupiterWorld.setGrsYear(s11GrsYear);
  }

  function playGrsShrink(delaySec) {
    if (typeof gsap === 'undefined' || reduce) {
      updateGrsReadout(2026);
      return;
    }
    gsap.killTweensOf(grsTweenObj);
    grsTweenObj.year = 1880;
    updateGrsReadout(1880);
    gsap.to(grsTweenObj, {
      year: 2026,
      duration: 3.2,
      delay: delaySec || 0,
      ease: 'power2.inOut',
      onUpdate: function () { updateGrsReadout(grsTweenObj.year); }
    });
  }

  function renderS11(st, instantFlag) {
    var ids = ['barycenter', 'grs', 'poles', 'spinheat', 'sl9'];
    var id = ids[st] || 'barycenter';
    var item = window.JUPITER_DATA.uniques.find(function (u) { return u.id === id; }) || window.JUPITER_DATA.uniques[0];
    var tabs = document.querySelectorAll('[data-s11-step]');
    for (var i = 0; i < tabs.length; i++) tabs[i].classList.toggle('is-active', i === st);

    var mEl = document.getElementById('s11-metric');
    var mlEl = document.getElementById('s11-metric-lbl');
    var tEl = document.getElementById('s11-title');
    var dEl = document.getElementById('s11-desc');
    var grsBox = document.getElementById('s11-grs-controls');
    var poleBox = document.getElementById('s11-pole-controls');
    var heatLegend = document.getElementById('s11-heat-legend');
    var shieldBox = document.getElementById('s11-shield-controls');

    if (mEl) mEl.textContent = item.metric;
    if (mlEl) mlEl.textContent = item.metricLabel;
    if (tEl) tEl.textContent = item.title;
    if (dEl) dEl.textContent = item.desc;
    if (grsBox) grsBox.style.display = id === 'grs' ? 'flex' : 'none';
    if (poleBox) poleBox.style.display = id === 'poles' ? 'flex' : 'none';
    if (heatLegend) heatLegend.style.display = id === 'spinheat' ? 'flex' : 'none';
    if (shieldBox) shieldBox.style.display = id === 'sl9' ? 'flex' : 'none';

    if (id === 'grs') {
      if (!instantFlag) {
        playGrsShrink(0.85);
      } else {
        if (typeof gsap !== 'undefined') gsap.killTweensOf(grsTweenObj);
        updateGrsReadout(s11GrsYear);
      }
    } else if (typeof gsap !== 'undefined') {
      gsap.killTweensOf(grsTweenObj);
    }

    if (id === 'poles') {
      document.querySelectorAll('[data-s11-pole]').forEach(function (b) {
        b.classList.toggle('is-active', b.getAttribute('data-s11-pole') === s11PoleMode);
      });
    }

    if (id === 'sl9') {
      if (canUseShieldVideo()) {
        startShieldBlenderVideo(Boolean(instantFlag));
      }
    } else {
      stopShieldBlenderVideo(Boolean(instantFlag));
    }
  }

  /* ---- Scene 13: Quiz ---- */
  function buildS13() {
    var container = document.getElementById('s13-quiz-rows');
    if (!container || container.children.length > 0) return;
    var list = window.JUPITER_DATA.quiz;
    for (var i = 0; i < list.length; i++) {
      (function (item, idx) {
        var row = document.createElement('div');
        row.className = 'quiz-row';
        row.setAttribute('data-interactive', '1');
        row.innerHTML =
          '<span class="mono" style="font-size:clamp(20px,3vmin,30px);color:var(--ice);">0' + (idx + 1) + '</span>' +
          '<div>' +
            '<div style="font-size:clamp(19px,2.6vmin,27px);font-weight:400;line-height:1.3;">' + item.q + '</div>' +
            '<div class="muted-copy" style="margin-top:0.4vmin;">Подсказка: ' + item.hint + '</div>' +
            '<div class="quiz-ans"><strong>' + item.a + '</strong><br><span class="muted-copy" style="color:var(--fg);">' + item.why + '</span></div>' +
          '</div>' +
          '<span class="mono js-q-st" style="font-size:15px;color:var(--accent);padding-top:4px;">открыть</span>';
        row.addEventListener('click', function (e) {
          e.stopPropagation();
          var open = row.classList.toggle('is-open');
          var s = row.querySelector('.js-q-st');
          if (s) s.textContent = open ? 'скрыть' : 'открыть';
          var ans = row.querySelector('.quiz-ans');
          if (open && ans && !reduce && typeof gsap !== 'undefined') {
            gsap.fromTo(ans, { opacity: 0, y: -8 }, { opacity: 1, y: 0, duration: 0.34, ease: 'power3.out', overwrite: 'auto' });
          }
        });
        container.appendChild(row);
      })(list[i], i);
    }
  }
  function renderS13(st) {
    var rows = document.querySelectorAll('#s13-quiz-rows .quiz-row');
    for (var i = 0; i < rows.length; i++) {
      var wasOpen = rows[i].classList.contains('is-open');
      var open = i < st;
      rows[i].classList.toggle('is-open', open);
      var s = rows[i].querySelector('.js-q-st');
      if (s) s.textContent = open ? 'скрыть' : 'открыть';
      if (open && !wasOpen && !reduce && typeof gsap !== 'undefined') {
        var ans = rows[i].querySelector('.quiz-ans');
        if (ans) gsap.fromTo(ans, { opacity: 0, y: -8 }, { opacity: 1, y: 0, duration: 0.36, ease: 'power3.out', overwrite: 'auto' });
      }
    }
  }

  /* ---- Overview & Info ---- */
  function buildOverview() {
    var list = document.getElementById('overview-list');
    if (!list) return;
    list.innerHTML = '';
    for (var i = 0; i < SCENE_META.length; i++) {
      (function (idx) {
        var btn = document.createElement('button');
        btn.type = 'button';
        btn.className = 'overview-item' + (idx === activeIdx ? ' is-current' : '');
        btn.innerHTML = '<span class="mono" style="color:var(--ice);font-size:15px;">' + pad(idx + 1) + '</span><span style="font-size:clamp(16px,2.2vmin,21px);">' + SCENE_META[idx].title + '</span>';
        btn.addEventListener('click', function (e) {
          e.stopPropagation();
          toggleOverview(false);
          goTo(idx, 0, false);
        });
        list.appendChild(btn);
      })(i);
    }
  }
  function toggleOverview(force) {
    if (!overviewEl) return;
    var open = typeof force === 'boolean' ? force : !overviewEl.classList.contains('is-open');
    overviewEl.classList.toggle('is-open', open);
  }
  var infoRefreshTimer = null;
  function updateInfo() {
    if (!infoEl) return;
    var m = navigator.userAgent.match(/(Chrome|Edg|Firefox)\/([\d.]+)/);
    var gpu = window.JupiterWorld ? window.JupiterWorld.getGpuInfo() : 'loading';
    var qi = (window.JupiterWorld && window.JupiterWorld.getQualityInfo) ? window.JupiterWorld.getQualityInfo() : null;
    var qLine = qi
      ? ('графика: ' + qi.tierName + (qi.auto ? ' (авто)' : '') + ' · ' + qi.fps + ' fps · масштаб ' + qi.scale + ' · PR ' + qi.pixelRatio + ' · MSAA ' + qi.msaa + '\n')
      : '';
    infoEl.textContent =
      'протокол: ' + window.location.protocol + '\n' +
      'браузер: ' + (m ? m[1] + ' ' + m[2] : 'other') + '\n' +
      'WebGL GPU: ' + gpu + '\n' +
      qLine +
      'окно: ' + window.innerWidth + '×' + window.innerHeight + ' @' + (window.devicePixelRatio || 1) + 'x\n' +
      'сцена: ' + (activeIdx + 1) + '/' + SCENE_META.length + ' · шаг: ' + (activeStep + 1);
  }
  function toggleInfo(force) {
    if (!infoEl) return;
    var open = typeof force === 'boolean' ? force : !infoEl.classList.contains('is-on');
    updateInfo();
    infoEl.classList.toggle('is-on', open);
    if (infoRefreshTimer) { clearInterval(infoRefreshTimer); infoRefreshTimer = null; }
    if (open) infoRefreshTimer = setInterval(updateInfo, 1000);
  }

  function isInteractive(target) {
    return target && target.closest && Boolean(target.closest('button, input, a, [data-interactive], .overlay, .counter, .info-panel'));
  }

  function bindAllControls() {
    // Scene 2
    document.querySelectorAll('[data-s02-step]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        setStep(parseInt(b.getAttribute('data-s02-step'), 10) || 0, false);
      });
    });
    var wSl = document.getElementById('s02-weight-range');
    if (wSl) wSl.addEventListener('input', function (e) { s02MassKg = parseInt(e.target.value, 10) || 65; renderS02(activeStep); });

    // Scene 4: Chemistry & Star Threshold
    document.querySelectorAll('[data-s05-chem]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        var prevWidths = s05LastBars.slice();
        s05ChemMode = b.getAttribute('data-s05-chem');
        document.querySelectorAll('[data-s05-chem]').forEach(function (x) { x.classList.toggle('is-active', x === b); });
        if (hudScenes[3]) killHudTweens(hudScenes[3]);
        renderS05(activeStep, false);
        if (!reduce && typeof gsap !== 'undefined' && hudScenes[3]) {
          triggerPanelFx(hudScenes[3].querySelector('.col-right'), 'is-scanning-h');
          animateS05Bars(hudScenes[3], 0.02, prevWidths);
          var ex5 = document.getElementById('s05-explain');
          if (ex5) runDirectionalSlide(hudScenes[3], [ex5], -14, 0, 0.12, 0.36, 0);
        }
      });
    });
    document.querySelectorAll('[data-s05-star]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        var picked = parseInt(b.getAttribute('data-s05-star'), 10);
        s05StarTouched = true;
        s05StarIdx = isNaN(picked) ? 0 : picked;
        if (activeStep !== 1) activeStep = 1;
        if (hudScenes[3]) killHudTweens(hudScenes[3]);
        renderS05(1, true);
        updateChrome();
        if (!reduce && typeof gsap !== 'undefined' && hudScenes[3]) {
          runStarModeTransition(hudScenes[3], s05StarIdx);
        }
      });
    });

    // Scene 6
    var dSl = document.getElementById('s06-depth-range');
    if (dSl) {
      dSl.addEventListener('input', function (e) {
        var v = parseInt(e.target.value, 10) || 0;
        renderS06ByDepth(sliderToDepth(v), v / 1000);
      });
    }
    document.querySelectorAll('[data-s06-step]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        setStep(parseInt(b.getAttribute('data-s06-step'), 10) || 0, false);
      });
    });

    // Scene 8
    document.querySelectorAll('[data-moon]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        setStep(parseInt(b.getAttribute('data-moon'), 10) || 0, false);
      });
    });
    document.querySelectorAll('[data-s08-speed]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        var sp = parseInt(b.getAttribute('data-s08-speed'), 10);
        document.querySelectorAll('[data-s08-speed]').forEach(function (x) { x.classList.toggle('is-active', x === b); });
        if (window.JupiterWorld) window.JupiterWorld.setGalileanSpeed(sp);
      });
    });

    // Scene 8 (11 Missions)
    document.querySelectorAll('[data-s09-filter]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        s09Filter = b.getAttribute('data-s09-filter');
        document.querySelectorAll('[data-s09-filter]').forEach(function (x) { x.classList.toggle('is-active', x === b); });
        var list = window.JUPITER_DATA.missions;
        var cur = list.find(function (x) { return x.id === s09SelectedId; });
        if (!cur || !matchesM(cur)) {
          var fm = list.find(matchesM);
          if (fm) s09SelectedId = fm.id;
        }
        if (window.JupiterWorld) window.JupiterWorld.setMission(s09SelectedId);
        renderS09();
        if (!reduce && typeof gsap !== 'undefined' && hudScenes[7]) {
          killHudTweens(hudScenes[7]);
          runSplitCurtain(hudScenes[7], getVisibleEls(hudScenes[7], '#s09-m-name, #s09-m-status, #s09-m-discovery'), 'center', 0.02, 0.36, 0.04);
        }
      });
    });

    // Scene 10
    document.querySelectorAll('[data-s10-step]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        setStep(parseInt(b.getAttribute('data-s10-step'), 10) || 0, false);
      });
    });

    // Scene 11
    document.querySelectorAll('[data-s11-step]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        setStep(parseInt(b.getAttribute('data-s11-step'), 10) || 0, false);
      });
    });
    var gSl = document.getElementById('s11-grs-range');
    if (gSl) {
      gSl.addEventListener('input', function (e) {
        if (typeof gsap !== 'undefined') gsap.killTweensOf(grsTweenObj);
        updateGrsReadout(parseInt(e.target.value, 10) || 1880);
      });
    }
    var gPlay = document.getElementById('s11-grs-play');
    if (gPlay) {
      gPlay.addEventListener('click', function (e) {
        e.stopPropagation();
        playGrsShrink(0);
      });
    }
    document.querySelectorAll('[data-s11-pole]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        s11PoleMode = b.getAttribute('data-s11-pole') || 'north';
        document.querySelectorAll('[data-s11-pole]').forEach(function (x) { x.classList.toggle('is-active', x === b); });
        if (window.JupiterWorld && window.JupiterWorld.setPoleMode) window.JupiterWorld.setPoleMode(s11PoleMode);
      });
    });
    var shReplay = document.getElementById('s11-shield-replay');
    if (shReplay) {
      shReplay.addEventListener('click', function (e) {
        e.stopPropagation();
        if (canUseShieldVideo()) {
          startShieldBlenderVideo(false);
        } else if (window.JupiterWorld && window.JupiterWorld.replayCometShield) {
          window.JupiterWorld.replayCometShield();
        }
      });
    }
    var scaleReplay = document.getElementById('s02-scale-replay');
    if (scaleReplay) {
      scaleReplay.addEventListener('click', function (e) {
        e.stopPropagation();
        if (window.JupiterWorld && window.JupiterWorld.replayMassScale) window.JupiterWorld.replayMassScale();
      });
    }

    // Scene 11 & 12
    var toQuiz = document.getElementById('s12-to-quiz');
    if (toQuiz) toQuiz.addEventListener('click', function (e) { e.stopPropagation(); goTo(11, 0, false); });
    var rstQuiz = document.getElementById('s13-reset-btn');
    if (rstQuiz) rstQuiz.addEventListener('click', function (e) { e.stopPropagation(); setStep(0, true); });

    // Chrome
    if (counterEl) counterEl.addEventListener('click', function (e) { e.stopPropagation(); toggleOverview(); });
    var clOv = document.getElementById('btn-close-overview');
    if (clOv) clOv.addEventListener('click', function (e) { e.stopPropagation(); toggleOverview(false); });

    var ovFull = document.getElementById('ov-btn-full');
    var ovBright = document.getElementById('ov-btn-bright');
    var ovQuality = document.getElementById('ov-btn-quality');
    var ovInfo = document.getElementById('ov-btn-info');
    var ovIntro = document.getElementById('ov-btn-intro');

    if (ovFull) ovFull.addEventListener('click', function (e) { e.stopPropagation(); requestFull(); });
    if (ovBright) {
      ovBright.addEventListener('click', function (e) {
        e.stopPropagation();
        boostOn = !boostOn;
        if (window.JupiterWorld) window.JupiterWorld.setBrightBoost(boostOn);
        ovBright.classList.toggle('is-on', boostOn);
        toast(boostOn ? 'Яркость для светлого класса: +15%' : 'Стандартная кино-яркость');
      });
    }
    if (ovQuality) {
      ovQuality.addEventListener('click', function (e) {
        e.stopPropagation();
        if (window.JupiterWorld && window.JupiterWorld.cycleQuality) {
          var qLabel = window.JupiterWorld.cycleQuality();
          ovQuality.textContent = '⚙ Графика: ' + qLabel;
          if (infoEl && infoEl.classList.contains('is-on')) updateInfo();
          toast('Качество графики: ' + qLabel);
        }
      });
    }
    if (ovInfo) {
      ovInfo.addEventListener('click', function (e) {
        e.stopPropagation();
        toggleInfo();
        ovInfo.classList.toggle('is-on', Boolean(infoEl && infoEl.classList.contains('is-on')));
      });
    }
    if (ovIntro) {
      ovIntro.addEventListener('click', function (e) {
        e.stopPropagation();
        toggleOverview(false);
        goTo(0, 0, true);
        if (canUseVideoIntro()) startVideoIntroStandby();
        launchIntro();
      });
    }

    function launchIntro() {
      stopShieldBlenderVideo(true);
      started = true;
      if (hintEl) hintEl.classList.add('is-gone');
      if (introStartHintEl) introStartHintEl.classList.add('is-gone');
      requestFull();

      var worldSt = (window.JupiterWorld && window.JupiterWorld.getIntroState) ? window.JupiterWorld.getIntroState() : 'done';
      if (worldSt === 'standby' && videoIntroState !== 'standby') {
        if (window.JupiterWorld && window.JupiterWorld.playIntro) {
          window.JupiterWorld.playIntro(function () {
            updateHudForScene(0, 0, true, 0, false);
            updateChrome();
          });
        }
        return;
      }

      if (canUseVideoIntro()) {
        if (videoHideTimer) { clearTimeout(videoHideTimer); videoHideTimer = null; }
        videoIntroState = 'playing';
        if (window.JupiterWorld && window.JupiterWorld.setRenderPaused) window.JupiterWorld.setRenderPaused(true);
        if (introOverlayEl) introOverlayEl.classList.add('is-visible');
        if (introTitleEl) introTitleEl.style.opacity = '0';
        var cardElPlay = document.getElementById('intro-planet-card');
        if (cardElPlay) cardElPlay.style.opacity = '0';
        document.body.classList.add('is-intro-active');
        introVideoEl.classList.add('is-active');
        try {
          introVideoEl.currentTime = 0;
          introVideoEl.muted = false;
          introVideoEl.volume = 1.0;
        } catch (e) {}
        var fallbackToWebGL = function () {
          videoModeFailed = true;
          videoIntroState = 'done';
          if (introVideoEl) introVideoEl.classList.remove('is-active');
          if (window.JupiterWorld) {
            if (window.JupiterWorld.setRenderPaused) window.JupiterWorld.setRenderPaused(false);
            if (window.JupiterWorld.playIntro) {
              window.JupiterWorld.playIntro(function () {
                updateHudForScene(0, 0, true, 0, false);
                updateChrome();
              });
            }
          }
        };
        var playPromise = introVideoEl.play();
        if (playPromise && typeof playPromise.catch === 'function') {
          playPromise.catch(function () {
            if (!introVideoEl.muted) {
              introVideoEl.muted = true;
              var mutedP = introVideoEl.play();
              if (mutedP && typeof mutedP.catch === 'function') {
                mutedP.catch(fallbackToWebGL);
              }
              return;
            }
            fallbackToWebGL();
          });
        }
        return;
      }

      if (window.JupiterWorld && window.JupiterWorld.playIntro) {
        window.JupiterWorld.playIntro(function () {
          updateHudForScene(0, 0, true, 0, false);
          updateChrome();
        });
      }
    }
    launchIntroFn = launchIntro;

    function skipCurrentIntro() {
      started = true;
      if (hintEl) hintEl.classList.add('is-gone');
      if (videoIntroState !== 'done') {
        finishVideoIntro(true);
        return;
      }
      if (window.JupiterWorld && window.JupiterWorld.skipIntro) {
        window.JupiterWorld.skipIntro();
        updateHudForScene(0, 0, true, 0, false);
        updateChrome();
      }
    }

    // LMB forward (or launch standby intro)
    document.addEventListener('click', function (e) {
      if (e.target && e.target.tagName === 'BUTTON') e.target.blur();
      if (preloadActive) return;
      if (isInteractive(e.target)) return;
      if (overviewEl && overviewEl.classList.contains('is-open')) return;
      var curIntro = getActiveIntroState();
      if (curIntro === 'standby') { launchIntro(); return; }
      if (curIntro === 'playing') return;
      if (!started && activeIdx === 0) {
        started = true;
        requestFull();
        if (hintEl) hintEl.classList.add('is-gone');
        return;
      }
      nextAction();
    });

    // RMB back
    document.addEventListener('contextmenu', function (e) {
      e.preventDefault();
      if (preloadActive) return;
      if (overviewEl && overviewEl.classList.contains('is-open')) { toggleOverview(false); return; }
      var curIntro = getActiveIntroState();
      if (curIntro !== 'done') return;
      if (!started && activeIdx === 0) { started = true; if (hintEl) hintEl.classList.add('is-gone'); return; }
      prevAction();
    });

    // Touch swipe
    var tx = 0, ty = 0, tig = false;
    document.addEventListener('touchstart', function (e) {
      if (preloadActive || !e.touches || !e.touches.length) return;
      tig = isInteractive(e.target);
      tx = e.touches[0].clientX; ty = e.touches[0].clientY;
    }, { passive: true });
    document.addEventListener('touchend', function (e) {
      if (preloadActive || tig || !e.changedTouches || !e.changedTouches.length) return;
      var curIntro = getActiveIntroState();
      var dx = e.changedTouches[0].clientX - tx;
      var dy = e.changedTouches[0].clientY - ty;
      if (curIntro === 'standby') {
        if (Math.abs(dx) < 25 && Math.abs(dy) < 25) launchIntro();
        return;
      }
      if (curIntro === 'playing') {
        if (dx < -60 && Math.abs(dx) > Math.abs(dy) * 1.4) {
          skipCurrentIntro();
        }
        return;
      }
      if (Math.abs(dx) > 60 && Math.abs(dx) > Math.abs(dy) * 1.4) {
        if (dx < 0) nextAction(); else prevAction();
      }
    }, { passive: true });

    // Keyboard
    document.addEventListener('keydown', function (e) {
      var k = e.key;
      var el = document.activeElement;
      var isRange = el && el.tagName === 'INPUT' && el.type === 'range';
      if (preloadActive) {
        if (preloadReady && (k === 'Enter' || k === ' ')) {
          e.preventDefault();
          closeBootPreloader('start');
        }
        return;
      }
      var curIntro = getActiveIntroState();

      if (curIntro === 'standby') {
        if (k === ' ') {
          e.preventDefault();
          launchIntro();
          return;
        }
        if (k === 'ArrowRight' || k === 'Escape') {
          e.preventDefault();
          skipCurrentIntro();
          return;
        }
      } else if (curIntro === 'playing') {
        if (k === ' ') {
          e.preventDefault();
          return;
        }
        if (k === 'Escape' || k === 'ArrowRight') {
          e.preventDefault();
          skipCurrentIntro();
          return;
        }
      }

      if (k === 'Escape') { toggleOverview(false); toggleInfo(false); return; }
      if (overviewEl && overviewEl.classList.contains('is-open')) {
        if (k === 'g' || k === 'G' || k === 'п' || k === 'П') toggleOverview(false);
        return;
      }
      if ((k === 'ArrowLeft' || k === 'ArrowRight') && isRange) return;

      if (k === 'r' || k === 'R' || k === 'к' || k === 'К') {
        e.preventDefault();
        toggleOverview(false);
        goTo(0, 0, true);
        if (canUseVideoIntro()) {
          startVideoIntroStandby();
        }
        launchIntro();
        return;
      }

      if (k === 'ArrowRight' || k === 'ArrowDown' || k === ' ' || k === 'PageDown') {
        e.preventDefault();
        if (!started && activeIdx === 0) { started = true; if (hintEl) hintEl.classList.add('is-gone'); requestFull(); return; }
        nextAction();
      } else if (k === 'ArrowLeft' || k === 'ArrowUp' || k === 'PageUp' || k === 'Backspace') {
        e.preventDefault();
        prevAction();
      } else if (k === 'f' || k === 'F' || k === 'а' || k === 'А') {
        e.preventDefault(); requestFull();
      } else if (k === 't' || k === 'T' || k === 'е' || k === 'Е') {
        e.preventDefault();
        boostOn = !boostOn;
        if (window.JupiterWorld) window.JupiterWorld.setBrightBoost(boostOn);
        toast(boostOn ? 'Яркость для светлого класса: +15%' : 'Стандартная кино-яркость');
      } else if (k === 'g' || k === 'G' || k === 'п' || k === 'П') {
        e.preventDefault(); toggleOverview();
      } else if (k === 'q' || k === 'Q' || k === 'й' || k === 'Й') {
        e.preventDefault(); toggleOverview(false); goTo(11, 0, false);
      } else if (k === 'i' || k === 'I' || k === 'ш' || k === 'Ш') {
        e.preventDefault(); toggleInfo();
      } else if (k === 'p' || k === 'P' || k === 'з' || k === 'З') {
        e.preventDefault();
        if (window.JupiterWorld && window.JupiterWorld.cycleQuality) {
          toast('Качество графики: ' + window.JupiterWorld.cycleQuality());
          if (infoEl && infoEl.classList.contains('is-on')) updateInfo();
        }
      } else if (k === 'Home') {
        e.preventDefault(); goTo(0, 0, false);
      } else if (k === 'End') {
        e.preventDefault(); goTo(SCENE_META.length - 1, 0, false);
      }
    });

    // Wheel navigation (blocked on preloader, overview map & range inputs)
    var wheelAccum = 0;
    var wheelLockUntil = 0;
    document.addEventListener('wheel', function (e) {
      if (preloadActive) return;
      if (overviewEl && overviewEl.classList.contains('is-open')) return;
      if (e.target && e.target.closest && e.target.closest('input')) return;
      e.preventDefault();
      if (getActiveIntroState() !== 'done') return;
      if (!started && activeIdx === 0) {
        started = true;
        if (hintEl) hintEl.classList.add('is-gone');
      }
      var now = Date.now();
      if (now < wheelLockUntil) { wheelAccum = 0; return; }
      wheelAccum += e.deltaY;
      if (Math.abs(wheelAccum) > 60) {
        var dir = wheelAccum > 0 ? 1 : -1;
        wheelAccum = 0;
        wheelLockUntil = now + 650;
        if (dir > 0) nextAction(); else prevAction();
      }
    }, { passive: false });

    // Cursor auto-hide
    var idleT = null;
    document.addEventListener('mousemove', function () {
      document.body.classList.remove('idle');
      clearTimeout(idleT);
      idleT = setTimeout(function () { document.body.classList.add('idle'); }, 2500);
    });

    window.addEventListener('hashchange', function () {
      var n = parseInt(window.location.hash.replace('#', ''), 10);
      if (!isNaN(n) && n >= 1 && n <= SCENE_META.length) {
        started = true;
        if (hintEl) hintEl.classList.add('is-gone');
        goTo(n - 1, 0, true);
      }
    });
  }

  function updateAlienMuteBtn() {
    if (!alienMuteBtn || !alienVideoEl) return;
    alienMuteBtn.textContent = alienVideoEl.muted ? '🔇 Включить звук' : '🔊 Звук вкл';
  }

  function stopAlienFinale() {
    alienPlayToken++;
    alienFinaleActive = false;
    if (alienBubbleEl) alienBubbleEl.classList.remove('is-bobbing');
    if (alienVideoEl) {
      try {
        alienVideoEl.pause();
        alienVideoEl.currentTime = 0;
      } catch (e) {}
    }
  }

  function startAlienFinale(instant) {
    if (!alienVideoEl) return;
    var token = ++alienPlayToken;
    alienFinaleActive = true;
    if (instant || reduce) {
      try {
        alienVideoEl.pause();
        alienVideoEl.currentTime = 1.5;
      } catch (e) {}
      if (alienBubbleEl) alienBubbleEl.classList.remove('is-bobbing');
      updateAlienMuteBtn();
      return;
    }
    try {
      alienVideoEl.currentTime = 0;
      alienVideoEl.muted = false;
      alienVideoEl.volume = 0.92;
    } catch (e) {}
    updateAlienMuteBtn();
    var p = alienVideoEl.play();
    if (p && typeof p.catch === 'function') {
      p.catch(function () {
        if (!alienFinaleActive || token !== alienPlayToken) return;
        try {
          alienVideoEl.muted = true;
          updateAlienMuteBtn();
          var pm = alienVideoEl.play();
          if (pm && typeof pm.catch === 'function') pm.catch(function () {});
        } catch (e) {}
      });
    }
  }

  function setBootProgress(pct, msg) {
    preloadPct = Math.max(0, Math.min(100, Math.round(pct)));
    if (bootBarEl) bootBarEl.style.width = preloadPct + '%';
    if (bootPctEl) bootPctEl.textContent = preloadPct + '%';
    if (msg && bootStatusEl) bootStatusEl.textContent = msg;
  }

  function setBootStage(id, state) {
    var el = document.getElementById(id);
    if (!el) return;
    el.classList.toggle('is-active', state === 'active');
    el.classList.toggle('is-done', state === 'done');
  }

  function syncQualityButtons() {
    if (!window.JupiterWorld || !window.JupiterWorld.getQualityInfo) return;
    var qi = window.JupiterWorld.getQualityInfo();
    if (!qi) return;
    var label = '⚙ Графика: ' + (qi.auto ? ('Авто (' + qi.tierName + ')') : qi.tierName);
    if (bootQualBtn) bootQualBtn.textContent = label;
    var ovQ = document.getElementById('ov-btn-quality');
    if (ovQ) ovQ.textContent = label;
    if (bootGpuEl) {
      var gpu = window.JupiterWorld.getGpuInfo ? window.JupiterWorld.getGpuInfo() : '';
      var shortGpu = (gpu || 'WebGL').replace(/^ANGLE\s*\([^,]+,\s*/i, '').replace(/Direct3D.*$/i, '').trim();
      bootGpuEl.textContent = 'GPU: ' + shortGpu + ' · ' + (qi.auto ? 'Авто: ' : '') + qi.tierName;
    }
  }

  function syncBrightButtons() {
    if (bootBrightBtn) bootBrightBtn.classList.toggle('is-on', boostOn);
    var ovB = document.getElementById('ov-btn-bright');
    if (ovB) ovB.classList.toggle('is-on', boostOn);
  }

  function preloadImage(src) {
    if (!src) return Promise.resolve();
    return new Promise(function (resolve) {
      var img = new Image();
      img.onload = function () { resolve(); };
      img.onerror = function () { resolve(); };
      img.src = src;
    });
  }

  function preloadAndWarmVideo(videoEl, opts) {
    if (!videoEl || !videoEl.getAttribute('data-src')) return Promise.resolve();
    var o = opts || {};
    var timeoutMs = o.timeoutMs || 8000;
    var targetBufferedSec = o.targetBufferedSec || 4;
    return new Promise(function (resolve) {
      var settled = false;
      var origMuted = Boolean(videoEl.muted);
      var timer = null;
      var pollTimer = null;

      function finish() {
        if (settled) return;
        settled = true;
        if (timer) { clearTimeout(timer); timer = null; }
        if (pollTimer) { clearInterval(pollTimer); pollTimer = null; }
        videoEl.removeEventListener('canplaythrough', onReady);
        videoEl.removeEventListener('canplay', onProgressCheck);
        videoEl.removeEventListener('loadeddata', onProgressCheck);
        videoEl.removeEventListener('progress', onProgressCheck);
        videoEl.removeEventListener('error', finish);
        resolve();
      }

      function warmDecoderAndFinish() {
        if (settled) return;
        try {
          videoEl.muted = true;
          var p = videoEl.play();
          var stopWarm = function () {
            try { videoEl.pause(); videoEl.currentTime = 0; videoEl.muted = origMuted; } catch (e) {}
            finish();
          };
          if (p && typeof p.then === 'function') {
            p.then(function () { setTimeout(stopWarm, 75); }, stopWarm);
          } else {
            setTimeout(stopWarm, 75);
          }
        } catch (e) {
          finish();
        }
      }

      function getBufferedEnd() {
        try {
          if (videoEl.buffered && videoEl.buffered.length > 0) {
            return videoEl.buffered.end(videoEl.buffered.length - 1);
          }
        } catch (e) {}
        return 0;
      }

      function onReady() { warmDecoderAndFinish(); }

      function onProgressCheck() {
        if (settled || preloadDismissed) { finish(); return; }
        var buf = getBufferedEnd();
        if (typeof o.onProgress === 'function') {
          var dur = (videoEl.duration && isFinite(videoEl.duration)) ? videoEl.duration : targetBufferedSec;
          o.onProgress(Math.min(1, buf / Math.max(1, Math.min(dur, targetBufferedSec))));
        }
        if (videoEl.readyState >= 4 || (videoEl.readyState >= 3 && buf >= targetBufferedSec)) {
          warmDecoderAndFinish();
        }
      }

      timer = setTimeout(finish, timeoutMs);
      videoEl.addEventListener('canplaythrough', onReady, { once: true });
      videoEl.addEventListener('canplay', onProgressCheck);
      videoEl.addEventListener('loadeddata', onProgressCheck);
      videoEl.addEventListener('progress', onProgressCheck);
      videoEl.addEventListener('error', finish, { once: true });
      try {
        videoEl.preload = 'auto';
        if (!videoEl.src) videoEl.src = videoEl.getAttribute('data-src') || '';
        if (videoEl.readyState === 0) videoEl.load();
      } catch (e) {}
      if (videoEl.readyState >= 3) onProgressCheck();
      pollTimer = setInterval(onProgressCheck, 250);
    });
  }

  function closeBootPreloader(mode) {
    preloadDismissed = true;
    preloadActive = false;
    if (preloadHideTimer) { clearTimeout(preloadHideTimer); preloadHideTimer = null; }
    if (bootEl) {
      bootEl.classList.add('is-hidden');
      preloadHideTimer = setTimeout(function () {
        preloadHideTimer = null;
        if (bootEl) bootEl.classList.add('is-gone');
      }, 500);
    }
    if (mode === 'start') {
      if (canUseVideoIntro()) {
        startVideoIntroStandby();
        if (launchIntroFn) launchIntroFn();
      } else if (window.JupiterWorld && window.JupiterWorld.startIntroStandby) {
        window.JupiterWorld.setRenderPaused(false);
        window.JupiterWorld.startIntroStandby();
        if (launchIntroFn) launchIntroFn();
      } else {
        goTo(0, 0, true);
      }
      return;
    }
    if (window.JupiterWorld && window.JupiterWorld.setRenderPaused) {
      window.JupiterWorld.setRenderPaused(false);
    }
    goTo(0, 0, true);
    started = true;
    if (hintEl) hintEl.classList.add('is-gone');
    requestFull();
  }

  function runBootPreloader(startIdx) {
    if (!bootEl) return;
    if (preloadHideTimer) { clearTimeout(preloadHideTimer); preloadHideTimer = null; }
    preloadActive = true;
    preloadReady = false;
    preloadDismissed = false;
    bootEl.classList.remove('is-gone', 'is-hidden', 'is-ready');
    if (bootStartBtn) {
      bootStartBtn.disabled = true;
      bootStartBtn.textContent = '⏳ Подождите, идёт загрузка…';
    }
    setBootProgress(4, 'Загрузка текстур и 3D-движка…');
    setBootStage('boot-st-assets', 'active');
    setBootStage('boot-st-scenes', 'pending');
    setBootStage('boot-st-shield', 'pending');
    setBootStage('boot-st-intro', 'pending');

    var worldInitP = window.JupiterWorld
      ? window.JupiterWorld.init()
      : Promise.resolve(false);
    var posterP = Promise.all([
      preloadImage(shieldVideoEl ? shieldVideoEl.getAttribute('data-poster') : ''),
      preloadImage(introVideoEl ? introVideoEl.getAttribute('data-poster') : ''),
      preloadImage(alienVideoEl ? alienVideoEl.getAttribute('data-poster') : '')
    ]);

    Promise.all([worldInitP, posterP]).then(function () {
      if (preloadDismissed) return null;
      setBootStage('boot-st-assets', 'done');
      syncQualityButtons();
      syncBrightButtons();
      setBootProgress(25, 'Прогрев шейдеров и всех 13 3D-сцен…');
      setBootStage('boot-st-scenes', 'active');
      if (window.JupiterWorld && window.JupiterWorld.warmUpAllScenes) {
        return window.JupiterWorld.warmUpAllScenes(function (done, total) {
          if (preloadDismissed) return;
          setBootProgress(25 + (done / Math.max(1, total)) * 43, 'Прогрев 3D-сцен (' + done + ' / ' + total + ')…');
        });
      }
      return null;
    }).then(function () {
      if (preloadDismissed) return null;
      setBootStage('boot-st-scenes', 'done');
      syncQualityButtons();
      setBootProgress(68, 'Буферизация видео «Щит Земли» и финала…');
      setBootStage('boot-st-shield', 'active');
      var tasks = [];
      if (canUseShieldVideo()) {
        tasks.push(preloadAndWarmVideo(shieldVideoEl, {
          timeoutMs: 6000,
          targetBufferedSec: 3,
          onProgress: function (f) {
            if (!preloadDismissed) setBootProgress(68 + f * 15, 'Буферизация «Щит Земли»…');
          }
        }));
      }
      if (alienVideoEl && alienVideoEl.getAttribute('data-src')) {
        tasks.push(preloadAndWarmVideo(alienVideoEl, { timeoutMs: 2500, targetBufferedSec: 3 }));
      }
      return tasks.length ? Promise.all(tasks) : null;
    }).then(function () {
      if (preloadDismissed) return null;
      setBootStage('boot-st-shield', 'done');
      setBootProgress(84, 'Буферизация видео-интро и звука…');
      setBootStage('boot-st-intro', 'active');
      if (canUseVideoIntro()) {
        return preloadAndWarmVideo(introVideoEl, {
          timeoutMs: 12000,
          targetBufferedSec: 10,
          onProgress: function (f) {
            if (!preloadDismissed) setBootProgress(84 + f * 15, 'Буферизация видео-интро…');
          }
        });
      }
      return null;
    }).then(function () {
      if (preloadDismissed) return;
      setBootStage('boot-st-intro', 'done');
      if (window.JupiterWorld) {
        if (window.JupiterWorld.snapTo) window.JupiterWorld.snapTo(startIdx || 0, 0);
        if (window.JupiterWorld.setRenderPaused) window.JupiterWorld.setRenderPaused(true);
      }
      preloadReady = true;
      setBootProgress(100, 'Всё загружено и прогрето · Готово к показу (0% нагрузки в ожидании)');
      bootEl.classList.add('is-ready');
      if (bootStartBtn) {
        bootStartBtn.disabled = false;
        bootStartBtn.textContent = '▶ ЗАПУСТИТЬ ПРЕЗЕНТАЦИЮ';
      }
    });
  }

  window.JupiterDeck3D = {
    goTo: goTo,
    setStep: setStep,
    startVideoIntroStandby: startVideoIntroStandby,
    getIntroMode: function () { return canUseVideoIntro() ? 'video' : 'webgl'; },
    usesShieldVideo: canUseShieldVideo,
    getActiveIntroState: getActiveIntroState,
    getPreloadState: function () { return { active: preloadActive, ready: preloadReady, pct: preloadPct }; },
    setCinemaHudDim: setCinemaHudDim,
    setGrsYearUi: function (yr) { updateGrsReadout(yr); },
    setPoleModeUi: function (mode) {
      s11PoleMode = mode === 'south' ? 'south' : 'north';
      document.querySelectorAll('[data-s11-pole]').forEach(function (x) {
        x.classList.toggle('is-active', x.getAttribute('data-s11-pole') === s11PoleMode);
      });
    },
    getHudPreset: function (idx) { return HUD_PRESETS[idx] || 'telemetry-scan'; }
  };

  document.addEventListener('DOMContentLoaded', function () {
    hudScenes = Array.prototype.slice.call(document.querySelectorAll('.hud-scene'));
    scrimEl = document.getElementById('hud-scrim');
    barEl = document.getElementById('progress-bar');
    counterEl = document.getElementById('counter');
    hintEl = document.getElementById('s01-hint');
    toastEl = document.getElementById('toast');
    infoEl = document.getElementById('info-panel');
    overviewEl = document.getElementById('overview-overlay');
    introOverlayEl = document.getElementById('intro-overlay');
    introVideoEl = document.getElementById('intro-video');
    if (introVideoEl && !forceRealtimeIntro) {
      introVideoEl.poster = introVideoEl.getAttribute('data-poster') || '';
      introVideoEl.src = introVideoEl.getAttribute('data-src') || '';
    }
    introStartHintEl = document.getElementById('intro-start-hint');
    introFlashEl = document.getElementById('intro-flash');
    introTitleEl = document.getElementById('intro-planet-title');

    shieldVideoLayerEl = document.getElementById('shield-video-layer');
    shieldVideoEl = document.getElementById('shield-video');
    alienVideoEl = document.getElementById('alien-video');
    alienMuteBtn = document.getElementById('s14-alien-mute');
    alienReplayBtn = document.getElementById('s14-alien-replay');
    alienBubbleEl = document.getElementById('s14-bubble');
    if (alienVideoEl) {
      alienVideoEl.poster = alienVideoEl.getAttribute('data-poster') || '';
      alienVideoEl.src = alienVideoEl.getAttribute('data-src') || '';
    }
    if (alienMuteBtn) {
      alienMuteBtn.addEventListener('click', function (e) {
        e.stopPropagation();
        if (!alienVideoEl) return;
        alienVideoEl.muted = !alienVideoEl.muted;
        if (!alienVideoEl.muted && alienVideoEl.paused) {
          var p = alienVideoEl.play();
          if (p && typeof p.catch === 'function') p.catch(function () {});
        }
        updateAlienMuteBtn();
      });
    }
    if (alienReplayBtn) {
      alienReplayBtn.addEventListener('click', function (e) {
        e.stopPropagation();
        if (!alienVideoEl) return;
        alienVideoEl.currentTime = 0;
        alienVideoEl.muted = false;
        updateAlienMuteBtn();
        var p = alienVideoEl.play();
        if (p && typeof p.catch === 'function') p.catch(function () {});
      });
    }
    if (shieldVideoEl && !forceRealtimeShield) {
      shieldVideoEl.poster = shieldVideoEl.getAttribute('data-poster') || '';
      shieldVideoEl.src = shieldVideoEl.getAttribute('data-src') || '';
      shieldVideoEl.muted = true;
      shieldVideoEl.addEventListener('error', function () {
        fallbackShieldToWebGL(false);
      });
      shieldVideoEl.addEventListener('timeupdate', function () {
        if (shieldVideoActive && !shieldVideoEl.paused) {
          updateShieldCaptionForTime(shieldVideoEl.currentTime || 0);
        }
      });
      shieldVideoEl.addEventListener('ended', function () {
        if (!shieldVideoActive) return;
        setCinemaHudDim(false, '');
        try { shieldVideoEl.pause(); } catch (e) {}
      });
    }

    if (introVideoEl) {
      introVideoEl.addEventListener('error', function () {
        videoModeFailed = true;
        if (videoIntroState === 'standby') {
          videoIntroState = 'done';
          introVideoEl.classList.remove('is-active');
          if (window.JupiterWorld && window.JupiterWorld.startIntroStandby) window.JupiterWorld.startIntroStandby();
        } else if (videoIntroState === 'playing') {
          videoIntroState = 'done';
          introVideoEl.classList.remove('is-active');
          if (window.JupiterWorld) {
            if (window.JupiterWorld.setRenderPaused) window.JupiterWorld.setRenderPaused(false);
            if (window.JupiterWorld.playIntro) window.JupiterWorld.playIntro();
          }
        }
      });
      introVideoEl.addEventListener('ended', function () {
        if (videoIntroState === 'playing') finishVideoIntro(false);
      });
      introVideoEl.addEventListener('timeupdate', function () {
        if (videoIntroState === 'playing' && introVideoEl.duration && (introVideoEl.duration - introVideoEl.currentTime) < 0.12) {
          finishVideoIntro(false);
        }
      });
    }

    buildS13();
    buildOverview();
    bindAllControls();

    bootEl = document.getElementById('boot-preloader');
    bootBarEl = document.getElementById('boot-bar-fill');
    bootPctEl = document.getElementById('boot-pct');
    bootStatusEl = document.getElementById('boot-status');
    bootGpuEl = document.getElementById('boot-gpu-label');
    bootStartBtn = document.getElementById('boot-start-btn');
    bootSkipIntroBtn = document.getElementById('boot-skip-intro-btn');
    bootForceSkipBtn = document.getElementById('boot-force-skip');
    bootQualBtn = document.getElementById('boot-btn-quality');
    bootBrightBtn = document.getElementById('boot-btn-bright');

    if (bootStartBtn) {
      bootStartBtn.addEventListener('click', function (e) {
        e.stopPropagation();
        if (!preloadReady) return;
        closeBootPreloader('start');
      });
    }
    if (bootSkipIntroBtn) {
      bootSkipIntroBtn.addEventListener('click', function (e) {
        e.stopPropagation();
        closeBootPreloader('slide1');
      });
    }
    if (bootForceSkipBtn) {
      bootForceSkipBtn.addEventListener('click', function (e) {
        e.stopPropagation();
        closeBootPreloader('slide1');
      });
    }
    if (bootQualBtn) {
      bootQualBtn.addEventListener('click', function (e) {
        e.stopPropagation();
        if (window.JupiterWorld && window.JupiterWorld.cycleQuality) {
          var qLabel = window.JupiterWorld.cycleQuality();
          syncQualityButtons();
          toast('Качество графики: ' + qLabel);
        }
      });
    }
    if (bootBrightBtn) {
      bootBrightBtn.addEventListener('click', function (e) {
        e.stopPropagation();
        boostOn = !boostOn;
        if (window.JupiterWorld) window.JupiterWorld.setBrightBoost(boostOn);
        syncBrightButtons();
        toast(boostOn ? 'Яркость для светлого класса: +15%' : 'Стандартная кино-яркость');
      });
    }

    var hasHash = window.location.hash.length > 1;
    var h = parseInt(window.location.hash.replace('#', ''), 10);
    var startIdx = (!isNaN(h) && h >= 1 && h <= SCENE_META.length) ? h - 1 : 0;
    if (h >= 1) {
      started = true;
      if (hintEl) hintEl.classList.add('is-gone');
    }

    var shouldPreload = Boolean(
      deckSearch.indexOf('preload=1') !== -1 ||
      (!hasHash && !reduce && deckSearch.indexOf('nopreload=1') === -1 && deckSearch.indexOf('offline=1') === -1 && deckSearch.indexOf('cinema=1') === -1)
    );

    if (shouldPreload && bootEl) {
      runBootPreloader(startIdx);
      if (window.location.search.indexOf('info=1') !== -1) toggleInfo(true);
    } else if (window.JupiterWorld) {
      window.JupiterWorld.init().then(function () {
        syncQualityButtons();
        goTo(startIdx, 0, true);
        if (!hasHash && !reduce && deckSearch.indexOf('offline=1') === -1) {
          if (canUseVideoIntro()) {
            startVideoIntroStandby();
          } else if (window.JupiterWorld.startIntroStandby) {
            window.JupiterWorld.startIntroStandby();
          }
        }
        if (window.location.search.indexOf('info=1') !== -1) toggleInfo(true);
      });
    } else {
      goTo(startIdx, 0, true);
    }
  });
})();
