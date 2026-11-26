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
  var videoIntroState = 'done'; // 'standby' | 'playing' | 'done'
  var videoModeFailed = false;
  var videoHideTimer = null;
  var deckSearch = (window.location && window.location.search) ? window.location.search : '';
  var forceRealtimeIntro = (deckSearch.indexOf('realtime=1') !== -1 || deckSearch.indexOf('cinema=1') !== -1 || deckSearch.indexOf('offline=1') !== -1);

  // Step counts & scrim side per scene
  var SCENE_META = [
    { title: 'Титул: Юпитер', steps: 1, scrim: 'none' },
    { title: 'Размер, масса и вес', steps: 2, scrim: 'right' },
    { title: 'Орбита 5,20 а.е. и вращение', steps: 1, scrim: 'right' },
    { title: 'Магнитосфера-гигант', steps: 2, scrim: 'right' },
    { title: 'Химия атмосферы и порог звезды', steps: 2, scrim: 'right' },
    { title: '3D-разрез: от 1 бара до ядра', steps: 5, scrim: 'right' },
    { title: 'Свита: 115 спутников', steps: 1, scrim: 'right' },
    { title: 'Галилеевы луны и резонанс 1:2:4', steps: 4, scrim: 'right' },
    { title: '11 экспедиций (1973–2031)', steps: 1, scrim: 'bottom' },
    { title: 'Возможна ли жизнь?', steps: 3, scrim: 'right' },
    { title: '5 вещей, которые есть только у Юпитера', steps: 5, scrim: 'right' },
    { title: 'Финал: миссии десятилетия', steps: 1, scrim: 'bottom' },
    { title: 'Блиц для класса', steps: 4, scrim: 'full' }
  ];

  // Dynamic UI state
  var s02MassKg = 65;
  var s05ChemMode = 'volume';
  var s05StarIdx = 0;
  var s09Filter = 'all';
  var s09SelectedId = 'juno';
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
    if (sIdx === 3) renderS04(stIdx);
    if (sIdx === 4) renderS05(stIdx);
    if (sIdx === 5) renderS06ByStep(stIdx);
    if (sIdx === 6) renderS07();
    if (sIdx === 7) renderS08(stIdx);
    if (sIdx === 8) renderS09();
    if (sIdx === 9) renderS10(stIdx);
    if (sIdx === 10) renderS11(stIdx, instantFlag);
    if (sIdx === 12) renderS13(stIdx);
  }

  function setCinemaHudDim(dimmed, captionText) {
    var hud11 = hudScenes[10] || document.getElementById('hud-11');
    var capEl = document.getElementById('s11-cinema-caption');
    if (hud11) hud11.classList.toggle('is-cinema-dim', Boolean(dimmed));
    if (scrimEl && activeIdx === 10) {
      scrimEl.className = 'hud-scrim ' + (dimmed ? 'scrim-none' : 'scrim-right');
    }
    if (capEl) {
      if (captionText) capEl.textContent = captionText;
      capEl.classList.toggle('is-on', Boolean(dimmed && captionText));
    }
  }

  function updateHudForScene(sIdx, stIdx, instant, prevIdx, isSubstep) {
    document.body.classList.toggle('is-title-scene', sIdx === 0);
    if (sIdx !== 10 || stIdx !== 4) {
      setCinemaHudDim(false, '');
    }

    if (scrimEl) {
      scrimEl.className = 'hud-scrim scrim-' + (SCENE_META[sIdx] ? SCENE_META[sIdx].scrim : 'none');
    }

    if (isSubstep && !instant && !reduce && typeof gsap !== 'undefined') {
      var curHud = hudScenes[sIdx];
      if (curHud) {
        applyHudContent(sIdx, stIdx, instant);
        gsap.killTweensOf(curHud);
        gsap.fromTo(
          curHud,
          { opacity: 0.4, y: 6 },
          { opacity: 1, y: 0, duration: 0.24, ease: 'power2.out', overwrite: 'auto' }
        );
        return;
      }
    }

    applyHudContent(sIdx, stIdx, instant);

    var appearDelay = (sIdx === 1 && prevIdx === 0) ? 0.55 : 0.22;
    for (var i = 0; i < hudScenes.length; i++) {
      var active = i === sIdx;
      var wasActive = hudScenes[i].classList.contains('is-active');
      if (active) {
        hudScenes[i].classList.add('is-active');
        if (!instant && !reduce && typeof gsap !== 'undefined') {
          gsap.killTweensOf(hudScenes[i]);
          gsap.fromTo(
            hudScenes[i],
            { opacity: 0, y: 14 },
            { opacity: 1, y: 0, duration: 0.60, delay: appearDelay, ease: 'power3.out', overwrite: 'auto' }
          );
        } else {
          if (typeof gsap !== 'undefined') gsap.killTweensOf(hudScenes[i]);
          hudScenes[i].style.opacity = '1';
          hudScenes[i].style.transform = 'none';
        }
      } else if (wasActive && !instant && !reduce && typeof gsap !== 'undefined') {
        (function (el) {
          gsap.killTweensOf(el);
          gsap.to(el, {
            opacity: 0, y: -10, duration: 0.26, ease: 'power2.in', overwrite: 'auto',
            onComplete: function () { el.classList.remove('is-active'); }
          });
        })(hudScenes[i]);
      } else {
        if (typeof gsap !== 'undefined') gsap.killTweensOf(hudScenes[i]);
        hudScenes[i].classList.remove('is-active');
      }
    }
  }

  function canUseVideoIntro() {
    return Boolean(introVideoEl && !forceRealtimeIntro && !videoModeFailed);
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
    if (introFlashEl) introFlashEl.style.opacity = '0';
    if (window.JupiterWorld) {
      if (window.JupiterWorld.setRenderPaused) window.JupiterWorld.setRenderPaused(false);
      if (window.JupiterWorld.snapTo) window.JupiterWorld.snapTo(0, 0);
    }
    document.body.classList.remove('is-intro-active');
    updateHudForScene(0, 0, true, 0, false);
    updateChrome();
    if (introVideoEl) {
      try { introVideoEl.pause(); } catch (e) {}
      introVideoEl.classList.remove('is-active');
    }
    if (introOverlayEl) {
      if (immediateHide) {
        introOverlayEl.classList.remove('is-visible');
      } else {
        videoHideTimer = setTimeout(function () {
          videoHideTimer = null;
          if (videoIntroState === 'done' && introOverlayEl) {
            introOverlayEl.classList.remove('is-visible');
          }
        }, 400);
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
    if (introFlashEl) introFlashEl.style.opacity = '0';
    document.body.classList.add('is-intro-active');
    try { introVideoEl.pause(); introVideoEl.currentTime = 0; } catch (e) {}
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
    var maxSt = SCENE_META[clamped].steps - 1;
    prevHudIdx = prevIdx;
    activeIdx = clamped;
    activeStep = Math.max(0, Math.min(maxSt, stIdx || 0));

    if (window.JupiterWorld && window.JupiterWorld.isReady()) {
      if (instant) window.JupiterWorld.snapTo(activeIdx, activeStep);
      else window.JupiterWorld.flyTo(activeIdx, activeStep);
    }

    updateHudForScene(activeIdx, activeStep, instant, prevIdx, false);
    updateChrome();
    window.history.replaceState(null, '', '#' + (activeIdx + 1));
  }

  function setStep(stIdx, instant) {
    var maxSt = SCENE_META[activeIdx].steps - 1;
    activeStep = Math.max(0, Math.min(maxSt, stIdx));
    if (window.JupiterWorld && window.JupiterWorld.isReady()) {
      if (instant) window.JupiterWorld.snapTo(activeIdx, activeStep);
      else window.JupiterWorld.flyTo(activeIdx, activeStep);
    }
    updateHudForScene(activeIdx, activeStep, instant, activeIdx, !instant);
    updateChrome();
  }

  function canAct() {
    var now = Date.now();
    if (now - lastActionTs < 300) return false;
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

  /* ---- Scene 4: Magnetosphere ---- */
  function renderS04(st) {
    var tabs = document.querySelectorAll('[data-s04-step]');
    for (var i = 0; i < tabs.length; i++) tabs[i].classList.toggle('is-active', i === st);
    var p0 = document.getElementById('s04-pane-0');
    var p1 = document.getElementById('s04-pane-1');
    if (p0) p0.style.display = st === 0 ? 'flex' : 'none';
    if (p1) p1.style.display = st === 1 ? 'flex' : 'none';
  }

  /* ---- Scene 5: Chemistry & Star Threshold ---- */
  function renderS05(st) {
    var data = window.JUPITER_DATA.chemistry;
    var items = s05ChemMode === 'volume' ? data.byVolume : data.byMass;
    var barsEl = document.getElementById('s05-bars');
    if (barsEl) {
      barsEl.innerHTML = '';
      for (var i = 0; i < items.length; i++) {
        var it = items[i];
        var pctText = it.displayPct ? it.displayPct : it.pct.toFixed(1).replace('.', ',') + '%';
        var col = i === 0 ? 'var(--ice)' : (i === 1 ? 'var(--accent)' : 'var(--warn)');
        var row = document.createElement('div');
        row.style.cssText = 'display:flex;flex-direction:column;gap:0.6vmin;';
        row.innerHTML =
          '<div style="display:flex;justify-content:space-between;align-items:baseline;gap:10px;">' +
            '<span class="body-copy">' + it.label + '</span>' +
            '<span class="mono" style="font-size:clamp(20px,3.0vmin,30px);color:' + col + ';">' + pctText + '</span>' +
          '</div>' +
          '<div style="height:3px;width:100%;background:rgba(242,239,233,0.18);">' +
            '<div style="height:100%;width:' + Math.max(3, it.pct) + '%;background:' + col + ';transition:width 0.35s ease;"></div>' +
          '</div>' +
          '<div class="muted-copy" style="font-size:clamp(14px,1.85vmin,17px);">' + it.note + '</div>';
        barsEl.appendChild(row);
      }
    }
    var ex = document.getElementById('s05-explain');
    if (ex) {
      ex.textContent = s05ChemMode === 'volume'
        ? 'По числу молекул Юпитер повторяет газовое облако, из которого родилось Солнце.'
        : 'Атом гелия в 2× тяжелее молекулы H₂ — поэтому 10% частиц гелия дают 24% массы.';
    }

    if (st === 1 && s05StarIdx === 0) s05StarIdx = 2;
    else if (st === 0 && s05StarIdx === 2) s05StarIdx = 0;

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
    var p = km < 30 ? '1–3 бар' : (km < 125 ? '5–14 бар' : (km <= 260 ? '22–23 бар' : (km < 3000 ? '~120 тыс. бар' : (km < 18000 ? '~500 тыс. бар' : (km < 46000 ? '2–25 млн бар' : '45–70 млн бар')))));
    var t = km < 30 ? '−145…−80 °C' : (km < 125 ? '−20…+75 °C' : (km <= 260 ? '+152 °C' : (km < 3000 ? '+2 200 °C' : (km < 18000 ? '+5 500 °C' : (km < 46000 ? '+12 000 °C' : '+22 000 °C')))));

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
      '1 БАР · 0 КМ',
      'ЗОНД «ГАЛИЛЕО» · 150 КМ',
      'ЖИДКИЙ H₂ · ' + km.toLocaleString('ru-RU') + ' КМ',
      'МЕТАЛЛИЧЕСКИЙ H · ' + km.toLocaleString('ru-RU') + ' КМ',
      'РАЗМЫТОЕ ЯДРО · ' + km.toLocaleString('ru-RU') + ' КМ'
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
        (function (m) {
          var isLive = (m.id === 'juno' || m.type === 'enroute');
          var btn = document.createElement('button');
          btn.type = 'button';
          btn.className = 'traj-node' + (m.id === s09SelectedId ? ' is-active' : '') + (isLive ? ' is-live' : '') + (!matchesM(m) ? ' is-dim' : '');
          btn.innerHTML = '<span class="traj-dot"></span><span class="mono" style="font-size:14px;">' + m.years + '</span><span style="font-size:14px;font-weight:500;line-height:1.15;">' + m.name + '</span>';
          btn.addEventListener('click', function (e) {
            e.stopPropagation();
            s09SelectedId = m.id;
            if (window.JupiterWorld) window.JupiterWorld.setMission(s09SelectedId);
            renderS09();
          });
          track.appendChild(btn);
        })(list[i]);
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
            '<span class="mono" style="font-size:15px;color:' + stCol + ';">' + stLabel + '</span>' +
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
        });
        container.appendChild(row);
      })(list[i], i);
    }
  }
  function renderS13(st) {
    var rows = document.querySelectorAll('#s13-quiz-rows .quiz-row');
    for (var i = 0; i < rows.length; i++) {
      var open = i < st;
      rows[i].classList.toggle('is-open', open);
      var s = rows[i].querySelector('.js-q-st');
      if (s) s.textContent = open ? 'скрыть' : 'открыть';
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
  function updateInfo() {
    if (!infoEl) return;
    var m = navigator.userAgent.match(/(Chrome|Edg|Firefox)\/([\d.]+)/);
    var gpu = window.JupiterWorld ? window.JupiterWorld.getGpuInfo() : 'loading';
    infoEl.textContent =
      'протокол: ' + window.location.protocol + '\n' +
      'браузер: ' + (m ? m[1] + ' ' + m[2] : 'other') + '\n' +
      'WebGL GPU: ' + gpu + '\n' +
      'окно: ' + window.innerWidth + '×' + window.innerHeight + ' @' + (window.devicePixelRatio || 1) + 'x\n' +
      'сцена: ' + (activeIdx + 1) + '/' + SCENE_META.length + ' · шаг: ' + (activeStep + 1);
  }
  function toggleInfo(force) {
    if (!infoEl) return;
    var open = typeof force === 'boolean' ? force : !infoEl.classList.contains('is-on');
    updateInfo();
    infoEl.classList.toggle('is-on', open);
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

    // Scene 4
    document.querySelectorAll('[data-s04-step]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        setStep(parseInt(b.getAttribute('data-s04-step'), 10) || 0, false);
      });
    });

    // Scene 5
    document.querySelectorAll('[data-s05-chem]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        s05ChemMode = b.getAttribute('data-s05-chem');
        document.querySelectorAll('[data-s05-chem]').forEach(function (x) { x.classList.toggle('is-active', x === b); });
        renderS05(activeStep);
      });
    });
    document.querySelectorAll('[data-s05-star]').forEach(function (b) {
      b.addEventListener('click', function (e) {
        e.stopPropagation();
        s05StarIdx = parseInt(b.getAttribute('data-s05-star'), 10) || 0;
        renderS05(1);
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

    // Scene 9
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
        if (window.JupiterWorld && window.JupiterWorld.replayCometShield) window.JupiterWorld.replayCometShield();
      });
    }

    // Scene 12 & 13
    var toQuiz = document.getElementById('s12-to-quiz');
    if (toQuiz) toQuiz.addEventListener('click', function (e) { e.stopPropagation(); goTo(12, 0, false); });
    var rstQuiz = document.getElementById('s13-reset-btn');
    if (rstQuiz) rstQuiz.addEventListener('click', function (e) { e.stopPropagation(); setStep(0, true); });

    // Chrome
    if (counterEl) counterEl.addEventListener('click', function (e) { e.stopPropagation(); toggleOverview(); });
    var clOv = document.getElementById('btn-close-overview');
    if (clOv) clOv.addEventListener('click', function (e) { e.stopPropagation(); toggleOverview(false); });

    function launchIntro() {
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
        document.body.classList.add('is-intro-active');
        introVideoEl.classList.add('is-active');
        try { introVideoEl.currentTime = 0; } catch (e) {}
        var playPromise = introVideoEl.play();
        if (playPromise && typeof playPromise.catch === 'function') {
          playPromise.catch(function () {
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
      if (overviewEl && overviewEl.classList.contains('is-open')) { toggleOverview(false); return; }
      var curIntro = getActiveIntroState();
      if (curIntro !== 'done') return;
      if (!started && activeIdx === 0) { started = true; if (hintEl) hintEl.classList.add('is-gone'); return; }
      prevAction();
    });

    // Touch swipe
    var tx = 0, ty = 0, tig = false;
    document.addEventListener('touchstart', function (e) {
      if (!e.touches || !e.touches.length) return;
      tig = isInteractive(e.target);
      tx = e.touches[0].clientX; ty = e.touches[0].clientY;
    }, { passive: true });
    document.addEventListener('touchend', function (e) {
      if (tig || !e.changedTouches || !e.changedTouches.length) return;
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
        e.preventDefault(); toggleOverview(false); goTo(12, 0, false);
      } else if (k === 'i' || k === 'I' || k === 'ш' || k === 'Ш') {
        e.preventDefault(); toggleInfo();
      } else if (k === 'Home') {
        e.preventDefault(); goTo(0, 0, false);
      } else if (k === 'End') {
        e.preventDefault(); goTo(12, 0, false);
      }
    });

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

  window.JupiterDeck3D = {
    goTo: goTo,
    setStep: setStep,
    startVideoIntroStandby: startVideoIntroStandby,
    getIntroMode: function () { return canUseVideoIntro() ? 'video' : 'webgl'; },
    getActiveIntroState: getActiveIntroState,
    setCinemaHudDim: setCinemaHudDim,
    setGrsYearUi: function (yr) { updateGrsReadout(yr); },
    setPoleModeUi: function (mode) {
      s11PoleMode = mode === 'south' ? 'south' : 'north';
      document.querySelectorAll('[data-s11-pole]').forEach(function (x) {
        x.classList.toggle('is-active', x.getAttribute('data-s11-pole') === s11PoleMode);
      });
    }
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
        if (videoIntroState === 'playing' && introVideoEl.duration && (introVideoEl.duration - introVideoEl.currentTime) < 0.08) {
          finishVideoIntro(false);
        }
      });
    }

    buildS13();
    buildOverview();
    bindAllControls();

    var hasHash = window.location.hash.length > 1;
    var h = parseInt(window.location.hash.replace('#', ''), 10);
    var startIdx = (!isNaN(h) && h >= 1 && h <= SCENE_META.length) ? h - 1 : 0;
    if (h >= 1) {
      started = true;
      if (hintEl) hintEl.classList.add('is-gone');
    }

    if (window.JupiterWorld) {
      window.JupiterWorld.init().then(function () {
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
