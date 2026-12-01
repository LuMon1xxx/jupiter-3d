(function () {
  'use strict';

  var canvas, renderer, scene, camera;
  var ready = false;
  var rafId = null;
  var lastTs = 0;
  var simTime = 0;
  var currentScene = 0;
  var currentStep = 0;
  var highContrastMode = false;

  var INTRO_ACT1_END = 5.60;
  var INTRO_BEAT_DUR = 3.30;
  var INTRO_TRANS_DUR = 1.60;
  var INTRO_ACT2_END = INTRO_ACT1_END + 7 * INTRO_BEAT_DUR;
  var INTRO_ACT3_END = 36.10;
  var INTRO_ACT4A_END = 37.75;
  var INTRO_DURATION = 40.00;
  var PARADE_SUN_POS = [-33.5, 0.5, -24.0];
  var PARADE_JUP_END = [8.4, -1.55, 2.2];
  var PARADE_JUP_R = 3.55;
  var urlSearch = (typeof window !== 'undefined' && window.location && window.location.search) ? window.location.search : '';
  var cinemaMode = urlSearch.indexOf('cinema=1') !== -1;
  var offlineRenderMode = urlSearch.indexOf('offline=1') !== -1;
  var renderPaused = false;

  // Mouse parallax + smooth drift + damped spin + 3D Bezier camera flight
  var mouseNx = 0, mouseNy = 0, smoothMx = 0, smoothMy = 0;
  var smoothDriftScale = 0.22;
  var smoothJupSpin = 0.04;
  var camBankRoll = 0;

  var camFlight = {
    active: false,
    curved: false,
    t: 1,
    posCurve: null,
    lookCurve: null,
    fromPos: new THREE.Vector3(),
    toPos: new THREE.Vector3(),
    fromLook: new THREE.Vector3(),
    toLook: new THREE.Vector3(),
    bankPeak: 0,
    fromFov: 38, toFov: 38,
    fromSun: new THREE.Vector3(5, 16, -8.5),
    toSun: new THREE.Vector3(5, 16, -8.5),
    fromSunInt: 1.68, toSunInt: 1.68,
    fromThermal: 0, toThermal: 0,
    fromTitleY: 9.64, toTitleY: 9.64,
    fromTitleA: 1, toTitleA: 1
  };

  // Permanent 3D Sun coordinates (-86, 15, -46): strictly off-screen on all other shots,
  // naturally enters upper-left on Shot 2 (orbit) and dynamically orbits on Shot 10 Step 0 (barycenter)!
  var SUN_POS = { x: -86, y: 15, z: -46 };
  var BARY_PIVOT = { x: -22, y: 0, z: -4 };

  // Camera rig
  var camRig = {
    px: 0, py: 4.6, pz: 20.5,
    tx: 0, ty: 8.85, tz: 0,
    fov: 36,
    sunX: -24, sunY: 16, sunZ: 12,
    sunInt: 1.52,
    thermalInt: 0.0,
    cutawayR: 9.95,
    titleY: 10.65,
    titleAlpha: 1.0,
    arcY: 0,
    arcZ: 0
  };

  // Smooth reveal, peel & trajectory state (zero abrupt pop-in!)
  var layerRig = {
    earthAlpha: 0,
    earthFly: 0,          // 0 = deep space entry, 1 = beside Jupiter, 2 = deep space exit
    beamProgress: 0,
    magnetoAlpha: 0,
    magnetoDraw: 0,       // 0..1 top-to-bottom North->South pole cascade!
    auroraAlpha: 0,
    cutawayOpen: 0,
    swarmAlpha: 0,
    swarmSpread: 2.5,
    galileanAlpha: 0,
    galileanApproach: 1,  // 0 = deep space -> 1 = locked on orbit
    galileanDepart: 0,    // 0 = on orbit -> 1 = tangent flight off orbit
    galOthersAlpha: 1,    // smoothly hides Io/Ganymede/Callisto during Shot 9 Europa close-up
    europaOpen: 0,
    missionsAlpha: 0,
    missionsDraw: 0,      // 0..1 progressive route draw with probe tips
    baryAlpha: 0,
    grsAlpha: 0,
    polesAlpha: 0,
    heatAlpha: 0,
    sl9Alpha: 0,
    dustAlpha: 0,
    scaleAlpha: 0
  };

  // Scene objects
  var texCache = {};
  var starPoints, heroStars, milkyWaySky;
  var jupiterGroup, jupiterFull, jupiterShaderMats = [], jupiterHalo, jupiterAtmoShell, dustRing, auroraGroup;
  var auroraItems = [];
  var jupiterCutawayGroup, cutWedgeMesh, galileoBeacon, cutawayCoreMesh, cutawayCoreGlow, dynamoPoints;
  var cutawayLayerRings = [], cutawayProbeMesh, cutawayProbeLayerIdx = 0, cutawayCalloutLabel = '1 БАР · 0 КМ';
  var calloutEl, calloutTextEl;
  var earthPinEl, earthPinTextEl;
  var alienClipEl, alienWrapEl, alienBubbleHostEl;
  var lastAlienClipPoly = '';
  var tmpEarthPinVec = typeof THREE !== 'undefined' ? new THREE.Vector3() : null;
  var pinAEl, pinATextEl, pinBEl, pinBTextEl;
  var sl9ScarsGroup, sl9ScarMats = [];
  var titleMesh, titleMat, titleCanvas, titleTex;
  var massScaleGroup, scaleBeamGroup, scaleLeftPan, scaleRightPan, scalePointerPivot, scaleRightJupAnchor;
  var scaleLeftWave, scaleRightWave, scaleVerdictMesh, scaleVerdictMat;
  var scalePointLightA, scalePointLightB;
  var scalePlanets = [], scaleDynamicMats = [];
  var SCALE_DURATION = 5.80;
  var SCALE_JUP_R = 2.35;          // hero Jupiter equatorial radius on scale (jupiterGroup.scale = 0.235)
  var SCALE_JUP_FACTOR = 0.235;    // SCALE_JUP_R / 10.0
  var scaleMovie = { t: 5.80 };
  var scaleFromPan = false;        // true during Replay so hero Jupiter smoothly lifts off pan first
  var scaleTween = null;
  var tmpScaleJupPos = new THREE.Vector3();
  var tmpScaleHoverPos = new THREE.Vector3();
  var earthGroup, earthMesh, earthCloudsMesh, earthAtmo;
  var sunGroup, sunShaderMat, sunHalo;
  var lightBeamLine;
  var magnetoGroup, magnetoLines = [], magnetoTorusRings = [], windPoints, windPositions;
  var swarmGroup, moonsSwarmPoints, moonsSwarmBase = [], moonsSwarmOrbits = [], moonsGalMarkers = [];
  var galileanGroup, galileanMeshes = [], galileanOrbitLines = [], laplaceLine;
  var europaCutawayGroup, europaWedgeMesh;
  var missionsGroup, missionLines = [];

  // Overhauled Slide 11 visualizers
  var grsOverlayGroup, grsGhostRing, grsRingMesh, grsEarths = [], grsPinAnchor;
  var baryOverlayGroup, barySunOrbitRing, baryJupOrbitRing, baryCross, baryDot, baryAxisLine;
  var baryOrbitAngle = 0;
  var polarVortexGroup, polarNorthGroup, polarSouthGroup, polarCycloneSpinners = [];
  var polarNorthPin, polarSouthPin;
  var poleMode = 'north';
  var heatFlowGroup, heatRays = [], heatOutArrows = [], heatEmberPoints, heatEmberPositions, heatEmberSeeds = [], heatAuraSprite, heatWaveRings = [];
  var shieldMovieGroup, cometGroup, cometRockMesh, cometComaSprite, cometTailSprites = [], cometTailPoints, cometTailPos;
  var cometSplitFrags = [], shieldEarthGroup, shieldEarthMesh, shieldEarthClouds, shieldEarthAtmo, shEarthMat;
  var dangerPathLine, deflectPathLine, cometFullCurve;
  var impactFxGroup, impactCoreFlash, impactFireballs = [], impactDebrisPoints, impactDebrisPos, impactDebrisSeeds = [], impactWaves = [];
  var shieldMovie = { active: false, u: 1.0 };
  var shieldTween = null;

  // Cinematic 3D Solar System Intro state & objects
  var solarIntroGroup, introFlyGroup, introSunGroup, introSunShaderMat, introAsteroidGroup;
  var introMontageGroup, introMontageMesh, introMontageMat, introMontageAtmo, introMontageAtmoMat;
  var introMontageRing, introMontageRingMat, introMontageUranusRing, introMontageUranusRingMat;
  var introMontageNeptuneRing, introMontageNeptuneRingMat;
  var introParadeGroup, introParadeSunMat, introParadePlanets = [], introFlyRingMats = [], introParadeRingMats = [];
  var introParadeSunGlowMat, introParadeSunCoronaMat, introParadeSunRaysMat, introParadeSunFlareMat;
  var introParadeAtmoMats = [], introFlyAtmoMats = [];
  var introStarfield, introSpeedDust, introParadeArcs = [], introSunRaysMesh, introParadeSunRaysMesh;
  var cinemaPost = null;
  var introTexMap = {}, introSaturnRingTex, introUranusRingTex, introNeptuneRingTex, introEmptyNightTex;
  var introState = 'done';
  var introRig = { t: 0 };
  var introTween = null;
  var introOnDone = null;
  var introOverlayEl, introTitleEl, introHintEl, introFlashEl;
  var introCardEl, introCardIdxEl, introCardTagEl, introCardNameEl, introCardGhostEl, introCardTypedEl, introCardCursorEl;
  var INTRO_MONTAGE_PLANETS = [
    {
      key: 'mercury', label: 'МЕРКУРИЙ', radius: 2.40, ring: null, atmo: [0.62, 0.76, 0.88], bump: 1.55, isEarth: 0.0,
      tag: 'КАМЕННЫЙ МИР', accent: '#9EC5E6',
      desc: 'Ближайшая к Солнцу планета. Перепад температур — до 600 °C.',
      atmoGain: 0.24, specGain: 0.0, amb: 0.012, termWarmth: 0.0, detailMix: 0.12, spinBase: 0.35, spinRate: 0.14, sunDir: [0.76, 0.34, 0.55]
    },
    {
      key: 'venus', label: 'ВЕНЕРА', radius: 2.40, ring: null, atmo: [1.00, 0.76, 0.34], bump: 0.65, isEarth: 0.0,
      tag: 'ПАРНИКОВЫЙ МИР', accent: '#F6B969',
      desc: 'Самая горячая планета: +465 °C под плотным слоем облаков.',
      atmoGain: 0.96, specGain: 0.0, amb: 0.014, termWarmth: 0.18, detailMix: 0.58, spinBase: 1.00, spinRate: 0.16, sunDir: [0.72, 0.16, 0.67]
    },
    {
      key: 'earth', label: 'ЗЕМЛЯ', radius: 2.40, ring: null, atmo: [0.22, 0.68, 1.00], bump: 0.60, isEarth: 1.0,
      tag: 'ОБИТАЕМЫЙ МИР', accent: '#59B8FF',
      desc: 'Наш дом — единственная известная планета с океанами и жизнью.',
      atmoGain: 1.18, specGain: 0.92, amb: 0.012, termWarmth: 0.08, detailMix: 0.0, spinBase: -0.72, spinRate: 0.12, sunDir: [0.76, 0.18, 0.62]
    },
    {
      key: 'mars', label: 'МАРС', radius: 2.40, ring: null, atmo: [0.94, 0.56, 0.36], bump: 1.45, isEarth: 0.0,
      tag: 'КРАСНАЯ ПЛАНЕТА', accent: '#F08358',
      desc: 'Холодная ржавая пустыня с вулканом Олимп высотой 22 км.',
      atmoGain: 0.82, specGain: 0.0, amb: 0.012, termWarmth: 0.16, detailMix: 0.20, spinBase: 0.78, spinRate: 0.13, sunDir: [0.74, 0.34, 0.58]
    },
    {
      key: 'saturn', label: 'САТУРН', radius: 2.40, ring: 'saturn', atmo: [0.96, 0.82, 0.58], bump: 0.12, isEarth: 0.0,
      tag: 'ГАЗОВЫЙ ГИГАНТ', accent: '#F0CE8B',
      desc: 'Украшен гигантскими ледяными кольцами шириной 280 000 км.',
      atmoGain: 0.54, specGain: 0.0, amb: 0.012, termWarmth: 0.05, detailMix: 0.06, spinBase: 0.30, spinRate: 0.16, sunDir: [0.68, 0.24, 0.69]
    },
    {
      key: 'uranus', label: 'УРАН', radius: 2.40, ring: 'uranus', atmo: [0.44, 0.90, 1.00], bump: 0.22, isEarth: 0.0,
      tag: 'ЛЕДЯНОЙ ГИГАНТ', accent: '#76E2F5',
      desc: 'Вращается почти лёжа на боку под наклоном 98° к своей орбите.',
      atmoGain: 0.80, specGain: 0.0, amb: 0.012, termWarmth: 0.0, detailMix: 0.30, spinBase: 0.50, spinRate: 0.15, sunDir: [0.78, 0.20, 0.59]
    },
    {
      key: 'neptune', label: 'НЕПТУН', radius: 2.40, ring: 'neptune', atmo: [0.24, 0.72, 1.00], bump: 0.38, isEarth: 0.0,
      tag: 'ЛЕДЯНОЙ ГИГАНТ', accent: '#5E9EFF',
      desc: 'Самая далёкая планета системы, где дуют ветры быстрее 2 100 км/ч.',
      atmoGain: 1.12, specGain: 0.0, amb: 0.012, termWarmth: 0.0, detailMix: 0.78, spinBase: 1.35, spinRate: 0.15, sunDir: [0.72, 0.26, 0.64]
    }
  ];

  var COMET_START_POS = typeof THREE !== 'undefined' ? new THREE.Vector3(-82, 13.0, 94) : null;
  var EARTH_TARGET_POS = typeof THREE !== 'undefined' ? new THREE.Vector3(36, -1.5, 18) : null;
  var IMPACT_PT = typeof THREE !== 'undefined' ? new THREE.Vector3(-2.4, -5.8, 7.65) : null;
  var IMPACT_WORLD = typeof THREE !== 'undefined' ? new THREE.Vector3(-2.4, -5.8, 7.65) : null;

  var jupSpinSpeed = 0.08;
  var grsYearVal = 1880;
  var selectedMissionId = 'juno';
  var galileanSpeedMult = 1.0;
  var trackedMoonIdx = 0;
  var moonBlend = { t: 1 };
  var moonFromPose = null;
  var moonArcScale = 1.0;
  var tmpProjVec = typeof THREE !== 'undefined' ? new THREE.Vector3() : null;
  var tmpProjVecB = typeof THREE !== 'undefined' ? new THREE.Vector3() : null;
  var tmpLimbU = typeof THREE !== 'undefined' ? new THREE.Vector3() : null;
  var tmpLimbV = typeof THREE !== 'undefined' ? new THREE.Vector3() : null;
  var tmpLimbN = typeof THREE !== 'undefined' ? new THREE.Vector3() : null;
  var tmpLimbRef = typeof THREE !== 'undefined' ? new THREE.Vector3() : null;
  var tmpLimbW = typeof THREE !== 'undefined' ? new THREE.Vector3() : null;
  var limbPts = [];
  for (var lpInit = 0; lpInit < 72; lpInit++) {
    limbPts.push({ x: 0, y: 0 });
  }

  // Lighting, Post-FX, Quality & Zero-Allocation Render-Loop Scratch State
  var sunLightRef, fillLight, rimLight, hemiLight;
  var post = null;
  var pendingResize = true;
  var contextLost = false;
  var atmoMats = [];
  var glowTexCache = {};
  var onResizeHandler, onPointerMoveHandler, onPointerResetHandler, onContextLostHandler, onContextRestoredHandler, onVisibilityChangeHandler;

  var urlParams = (typeof URLSearchParams !== 'undefined' && urlSearch) ? new URLSearchParams(urlSearch) : null;
  var urlQuality = urlParams ? (urlParams.get('quality') || '').toLowerCase() : '';
  var urlScale = urlParams && urlParams.get('scale') ? parseFloat(urlParams.get('scale')) : 0;
  var stressMs = urlParams && urlParams.get('stress') ? Math.max(0, Math.min(200, parseFloat(urlParams.get('stress')) || 0)) : 0;

  var QUALITY_TIERS = [
    { name: 'Кино', msaa: 4, bloomLevels: 5, ca: 0.0018, grain: 0.022, shadowSize: 2048, maxScale: 1.0, maxPixels: 8.3e6 },
    { name: 'Высокое', msaa: 2, bloomLevels: 4, ca: 0.0010, grain: 0.016, shadowSize: 2048, maxScale: 1.0, maxPixels: 2.6e6 },
    { name: 'Среднее', msaa: 0, bloomLevels: 3, ca: 0.0, grain: 0.010, shadowSize: 1024, maxScale: 0.85, maxPixels: 1.55e6 },
    { name: 'Экономное', msaa: 0, bloomLevels: 0, ca: 0.0, grain: 0.0, shadowSize: 0, maxScale: 0.72, maxPixels: 1.05e6 }
  ];
  var qualityState = null;

  var hasThree = typeof THREE !== 'undefined';
  var moonShadowUniform = hasThree
    ? [new THREE.Vector4(), new THREE.Vector4(), new THREE.Vector4(), new THREE.Vector4()]
    : [];
  var tmpV1 = hasThree ? new THREE.Vector3() : null;
  var tmpV2 = hasThree ? new THREE.Vector3() : null;
  var tmpV3 = hasThree ? new THREE.Vector3() : null;
  var tmpV4 = hasThree ? new THREE.Vector3() : null;
  var tmpV5 = hasThree ? new THREE.Vector3() : null;
  var tmpV6 = hasThree ? new THREE.Vector3() : null;
  var tmpRightV = hasThree ? new THREE.Vector3() : null;
  var tmpUpV = hasThree ? new THREE.Vector3(0, 1, 0) : null;
  var tmpChasePos = hasThree ? new THREE.Vector3() : null;
  var tmpChaseLook = hasThree ? new THREE.Vector3() : null;
  var tmpWideLook = hasThree ? new THREE.Vector3() : null;
  var tmpImpPos = hasThree ? new THREE.Vector3() : null;
  var tmpFinalPos = hasThree ? new THREE.Vector3() : null;
  var tmpFinalLook = hasThree ? new THREE.Vector3() : null;
  var tmpBackTan = hasThree ? new THREE.Vector3() : null;
  var tmpV2_size = hasThree ? new THREE.Vector2() : null;
  var tmpPuffCol = hasThree ? new THREE.Color() : null;
  var PUFF_C0 = hasThree ? new THREE.Color(0xFFF3C4) : null;
  var PUFF_C1 = hasThree ? new THREE.Color(0xFF7B1C) : null;
  var PUFF_C2 = hasThree ? new THREE.Color(0xB82A0A) : null;
  var PUFF_C3 = hasThree ? new THREE.Color(0x3A160E) : null;
  var WIDE_POS = hasThree ? new THREE.Vector3(-2.0, 11.5, 90.0) : null;
  var WIDE_LOOK_TGT = hasThree ? new THREE.Vector3(7.0, -1.5, 10.0) : null;
  var IMP_LOOK = hasThree ? new THREE.Vector3(-1.0, -1.8, 3.0) : null;
  var BARY_VEC = hasThree ? new THREE.Vector3(BARY_PIVOT.x, BARY_PIVOT.y, BARY_PIVOT.z) : null;
  var HEAT_PIN_A = hasThree ? new THREE.Vector3(-12.6, 3.1, 1.5) : null;
  var HEAT_PIN_B = hasThree ? new THREE.Vector3(0.5, 13.3, 1.5) : null;
  var shieldEndPose = null;
  var cometStA = hasThree ? { pos: new THREE.Vector3(), tan: new THREE.Vector3(), s: 0 } : null;
  var cometStB = hasThree ? { pos: new THREE.Vector3(), tan: new THREE.Vector3(), s: 0 } : null;
  var cometStC = hasThree ? { pos: new THREE.Vector3(), tan: new THREE.Vector3(), s: 0 } : null;
  var cometStD = hasThree ? { pos: new THREE.Vector3(), tan: new THREE.Vector3(), s: 0 } : null;

  var camSm = hasThree
    ? { init: false, pos: new THREE.Vector3(), vel: new THREE.Vector3(), look: new THREE.Vector3(), lookVel: new THREE.Vector3(), fov: 38, fovVel: 0 }
    : { init: false, fov: 38, fovVel: 0 };

  function cineEase(t) {
    return t * t * t * (t * (t * 6 - 15) + 10);
  }

  function smoothDampScalar(cur, velObj, key, target, smoothTime, dt) {
    var st = Math.max(0.0001, smoothTime);
    var omega = 2.0 / st;
    var x = omega * dt;
    var exp = 1.0 / (1.0 + x + 0.48 * x * x + 0.235 * x * x * x);
    var change = cur - target;
    var temp = (velObj[key] + omega * change) * dt;
    velObj[key] = (velObj[key] - omega * temp) * exp;
    return target + (change + temp) * exp;
  }

  function smoothDampV(cur, vel, target, smoothTime, dt) {
    var st = Math.max(0.0001, smoothTime);
    var omega = 2.0 / st;
    var x = omega * dt;
    var exp = 1.0 / (1.0 + x + 0.48 * x * x + 0.235 * x * x * x);
    var cx = cur.x - target.x, cy = cur.y - target.y, cz = cur.z - target.z;
    var tx = (vel.x + omega * cx) * dt;
    var ty = (vel.y + omega * cy) * dt;
    var tz = (vel.z + omega * cz) * dt;
    vel.x = (vel.x - omega * tx) * exp;
    vel.y = (vel.y - omega * ty) * exp;
    vel.z = (vel.z - omega * tz) * exp;
    cur.set(target.x + (cx + tx) * exp, target.y + (cy + ty) * exp, target.z + (cz + tz) * exp);
  }

  function applyOceanGlint(mat) {
    mat.customProgramCacheKey = function () { return 'oceanGlint'; };
    mat.onBeforeCompile = function (shader) {
      shader.fragmentShader = shader.fragmentShader.replace(
        '#include <roughnessmap_fragment>',
        '#include <roughnessmap_fragment>\n' +
        'float oceanMask = smoothstep(0.015, 0.09, diffuseColor.b - max(diffuseColor.r, diffuseColor.g * 0.85));\n' +
        'roughnessFactor = mix(roughnessFactor, 0.22, oceanMask);'
      );
    };
    return mat;
  }

  function makeFresnelAtmoMaterial(colorHex, gain) {
    var mat = new THREE.ShaderMaterial({
      uniforms: {
        uColor: { value: new THREE.Color(colorHex) },
        uOpacity: { value: 0.0 },
        uSunDir: { value: new THREE.Vector3(0.5, 0.4, 0.7).normalize() },
        uGain: { value: gain !== undefined ? gain : 3.0 }
      },
      vertexShader: [
        'varying vec3 vNormalW;',
        'varying vec3 vViewW;',
        'void main() {',
        '  vec4 wp = modelMatrix * vec4(position, 1.0);',
        '  vNormalW = normalize(mat3(modelMatrix) * normal);',
        '  vViewW = normalize(cameraPosition - wp.xyz);',
        '  gl_Position = projectionMatrix * viewMatrix * wp;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform vec3 uColor;',
        'uniform float uOpacity;',
        'uniform vec3 uSunDir;',
        'uniform float uGain;',
        'varying vec3 vNormalW;',
        'varying vec3 vViewW;',
        'void main() {',
        '  vec3 N = normalize(vNormalW);',
        '  vec3 V = normalize(vViewW);',
        '  float ndv = clamp(dot(N, V), 0.0, 1.0);',
        '  float fr = pow(1.0 - ndv, 2.6);',
        '  float lit = 0.25 + 0.75 * smoothstep(-0.35, 0.60, dot(N, normalize(uSunDir)));',
        '  float a = clamp(fr * lit * uGain * uOpacity, 0.0, 1.0);',
        '  gl_FragColor = vec4(uColor, a);',
        '}'
      ].join('\n'),
      transparent: true,
      blending: THREE.AdditiveBlending,
      side: THREE.FrontSide,
      depthWrite: false
    });
    Object.defineProperty(mat, 'opacity', {
      get: function () { return mat.uniforms ? mat.uniforms.uOpacity.value : 0; },
      set: function (v) { if (mat.uniforms) mat.uniforms.uOpacity.value = v; },
      configurable: true
    });
    atmoMats.push(mat);
    return mat;
  }

  // Great Red Spot coordinates on Solarsystemscope_texture_8k_jupiter.jpg (u ~ 0.384, lat ~ -21.5 deg)
  var GRS_PHI = 0.384 * Math.PI * 2;
  var GRS_LAT = -21.5 * (Math.PI / 180);

  function smootherstep(e0, e1, x) {
    var t = Math.max(0, Math.min(1, (x - e0) / (e1 - e0)));
    return t * t * t * (t * (t * 6 - 15) + 10);
  }

  function makeFirePuffTexture() {
    var c = document.createElement('canvas');
    c.width = 256;
    c.height = 256;
    var g = c.getContext('2d');
    g.clearRect(0, 0, 256, 256);
    var blobs = [
      { x: 128, y: 128, r: 108, a: 0.72 },
      { x: 104, y: 112, r: 78, a: 0.65 },
      { x: 152, y: 118, r: 74, a: 0.62 },
      { x: 124, y: 154, r: 72, a: 0.58 },
      { x: 128, y: 92, r: 64, a: 0.55 }
    ];
    for (var i = 0; i < blobs.length; i++) {
      var b = blobs[i];
      var gr = g.createRadialGradient(b.x, b.y, 4, b.x, b.y, b.r);
      gr.addColorStop(0.0, 'rgba(255,255,255,' + b.a + ')');
      gr.addColorStop(0.45, 'rgba(255,235,205,' + (b.a * 0.55) + ')');
      gr.addColorStop(1.0, 'rgba(255,200,150,0)');
      g.fillStyle = gr;
      g.beginPath();
      g.arc(b.x, b.y, b.r, 0, Math.PI * 2);
      g.fill();
    }
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  function makeShockwaveTexture() {
    var c = document.createElement('canvas');
    c.width = 256;
    c.height = 256;
    var g = c.getContext('2d');
    g.clearRect(0, 0, 256, 256);
    var gr = g.createRadialGradient(128, 128, 42, 128, 128, 124);
    gr.addColorStop(0.00, 'rgba(255,220,160,0)');
    gr.addColorStop(0.45, 'rgba(255,195,120,0.06)');
    gr.addColorStop(0.72, 'rgba(255,225,175,0.52)');
    gr.addColorStop(0.84, 'rgba(255,250,235,0.90)');
    gr.addColorStop(0.92, 'rgba(255,175,95,0.38)');
    gr.addColorStop(1.00, 'rgba(255,120,40,0)');
    g.fillStyle = gr;
    g.fillRect(0, 0, 256, 256);
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  function makeGlowTexture(innerRgba, midRgba) {
    var cacheKey = innerRgba + '|' + midRgba;
    if (glowTexCache[cacheKey]) return glowTexCache[cacheKey];
    var c = document.createElement('canvas');
    c.width = 256;
    c.height = 256;
    var g = c.getContext('2d');
    var gr = g.createRadialGradient(128, 128, 2, 128, 128, 126);
    gr.addColorStop(0, innerRgba);
    gr.addColorStop(0.35, midRgba);
    gr.addColorStop(1, 'rgba(0,0,0,0)');
    g.fillStyle = gr;
    g.fillRect(0, 0, 256, 256);
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    glowTexCache[cacheKey] = t;
    return t;
  }

  function makeAsteroidTexture() {
    var c = document.createElement('canvas');
    c.width = 256;
    c.height = 256;
    var g = c.getContext('2d');
    var bg = g.createLinearGradient(0, 0, 256, 256);
    bg.addColorStop(0, '#1B1614');
    bg.addColorStop(0.5, '#2E231E');
    bg.addColorStop(1, '#161211');
    g.fillStyle = bg;
    g.fillRect(0, 0, 256, 256);
    for (var i = 0; i < 60; i++) {
      var x = ((Math.sin(i * 19.31) * 43758.5) % 1 + 1) % 1 * 256;
      var y = ((Math.sin(i * 73.17) * 19341.2) % 1 + 1) % 1 * 256;
      var r = 6 + (i % 18);
      var gr = g.createRadialGradient(x, y, 1, x, y, r);
      gr.addColorStop(0, i % 4 === 0 ? 'rgba(62, 46, 38, 0.72)' : 'rgba(10, 8, 7, 0.75)');
      gr.addColorStop(1, 'rgba(20, 15, 13, 0)');
      g.fillStyle = gr;
      g.beginPath();
      g.arc(x, y, r, 0, Math.PI * 2);
      g.fill();
    }
    // Incandescent magma fractures from atmospheric/tidal heating
    for (var k = 0; k < 14; k++) {
      var sx = ((Math.sin(k * 41.7) * 9311.3) % 1 + 1) % 1 * 256;
      var sy = ((Math.sin(k * 63.9) * 7193.1) % 1 + 1) % 1 * 256;
      g.strokeStyle = 'rgba(255, 118, 32, 0.88)';
      g.lineWidth = 2.2;
      g.beginPath();
      g.moveTo(sx, sy);
      g.lineTo(sx + Math.cos(k * 1.4) * 28, sy + Math.sin(k * 1.4) * 22);
      g.lineTo(sx + Math.cos(k * 2.1) * 46, sy + Math.sin(k * 2.1) * 38);
      g.stroke();
    }
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  function makeCometTailTexture() {
    var c = document.createElement('canvas');
    c.width = 256;
    c.height = 64;
    var g = c.getContext('2d');
    var gr = g.createLinearGradient(0, 32, 256, 32);
    gr.addColorStop(0, 'rgba(130, 200, 255, 0)');
    gr.addColorStop(0.55, 'rgba(170, 225, 255, 0.45)');
    gr.addColorStop(0.88, 'rgba(240, 250, 255, 0.95)');
    gr.addColorStop(1, 'rgba(255, 255, 255, 0)');
    g.fillStyle = gr;
    g.fillRect(0, 14, 256, 36);
    var vMask = g.createRadialGradient(210, 32, 2, 210, 32, 160);
    vMask.addColorStop(0, 'rgba(255,255,255,1)');
    vMask.addColorStop(1, 'rgba(255,255,255,0)');
    g.globalCompositeOperation = 'destination-in';
    g.fillStyle = vMask;
    g.fillRect(0, 0, 256, 64);
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  function makePinpointStarTexture() {
    var c = document.createElement('canvas');
    c.width = 128;
    c.height = 128;
    var g = c.getContext('2d');
    g.clearRect(0, 0, 128, 128);
    var halo = g.createRadialGradient(64, 64, 0.5, 64, 64, 48);
    halo.addColorStop(0.00, 'rgba(255,255,255,1.0)');
    halo.addColorStop(0.16, 'rgba(255,255,255,0.88)');
    halo.addColorStop(0.38, 'rgba(220,236,255,0.20)');
    halo.addColorStop(0.74, 'rgba(190,220,255,0.015)');
    halo.addColorStop(1.00, 'rgba(0,0,0,0)');
    g.fillStyle = halo;
    g.beginPath();
    g.arc(64, 64, 48, 0, Math.PI * 2);
    g.fill();

    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  function makeSolarRaysTexture() {
    var c = document.createElement('canvas');
    c.width = 512;
    c.height = 512;
    var g = c.getContext('2d');
    g.clearRect(0, 0, 512, 512);
    g.save();
    g.translate(256, 256);

    var core = g.createRadialGradient(0, 0, 10, 0, 0, 150);
    core.addColorStop(0.0, 'rgba(255, 246, 215, 0.48)');
    core.addColorStop(0.5, 'rgba(255, 165, 68, 0.14)');
    core.addColorStop(1.0, 'rgba(255, 100, 30, 0)');
    g.fillStyle = core;
    g.beginPath();
    g.arc(0, 0, 150, 0, Math.PI * 2);
    g.fill();

    var wisps = 16;
    for (var i = 0; i < wisps; i++) {
      var ang = (i / wisps) * Math.PI * 2 + Math.sin(i * 3.7) * 0.18;
      var len = 145 + ((i * 29) % 30);
      g.save();
      g.rotate(ang);
      g.scale(1.0, 0.13 + (i % 3) * 0.025);
      var gr = g.createRadialGradient(25, 0, 2, 25, 0, len);
      gr.addColorStop(0.00, 'rgba(255, 238, 190, 0.18)');
      gr.addColorStop(0.35, 'rgba(255, 175, 82, 0.08)');
      gr.addColorStop(0.75, 'rgba(255, 110, 35, 0.015)');
      gr.addColorStop(1.00, 'rgba(255, 90, 20, 0)');
      g.fillStyle = gr;
      g.beginPath();
      g.arc(25, 0, len, 0, Math.PI * 2);
      g.fill();
      g.restore();
    }

    // Strict circular radial feather mask so alpha hits 0.000 well inside bounds
    g.globalCompositeOperation = 'destination-in';
    var fMask = g.createRadialGradient(0, 0, 20, 0, 0, 238);
    fMask.addColorStop(0.00, 'rgba(255,255,255,1.0)');
    fMask.addColorStop(0.55, 'rgba(255,255,255,0.55)');
    fMask.addColorStop(0.85, 'rgba(255,255,255,0.08)');
    fMask.addColorStop(1.00, 'rgba(255,255,255,0)');
    g.fillStyle = fMask;
    g.beginPath();
    g.arc(0, 0, 240, 0, Math.PI * 2);
    g.fill();

    g.restore();
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  function makeAnamorphicFlareTexture() {
    var c = document.createElement('canvas');
    c.width = 512;
    c.height = 64;
    var g = c.getContext('2d');
    g.clearRect(0, 0, 512, 64);
    var hGr = g.createLinearGradient(0, 32, 512, 32);
    hGr.addColorStop(0.00, 'rgba(255, 210, 145, 0)');
    hGr.addColorStop(0.24, 'rgba(255, 215, 150, 0.10)');
    hGr.addColorStop(0.42, 'rgba(255, 228, 175, 0.42)');
    hGr.addColorStop(0.50, 'rgba(255, 252, 235, 0.85)');
    hGr.addColorStop(0.58, 'rgba(255, 228, 175, 0.42)');
    hGr.addColorStop(0.76, 'rgba(255, 215, 150, 0.10)');
    hGr.addColorStop(1.00, 'rgba(255, 210, 145, 0)');
    g.fillStyle = hGr;
    g.fillRect(0, 0, 512, 64);
    var vMask = g.createLinearGradient(0, 0, 0, 64);
    vMask.addColorStop(0.00, 'rgba(255,255,255,0)');
    vMask.addColorStop(0.34, 'rgba(255,255,255,0.40)');
    vMask.addColorStop(0.50, 'rgba(255,255,255,1)');
    vMask.addColorStop(0.66, 'rgba(255,255,255,0.40)');
    vMask.addColorStop(1.00, 'rgba(255,255,255,0)');
    g.globalCompositeOperation = 'destination-in';
    g.fillStyle = vMask;
    g.fillRect(0, 0, 512, 64);
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  // Bold 3-row stacked cosmic poster "ЮПИТЕР" tucked behind Jupiter's limb
  function drawTitleCanvas(c) {
    var g = c.getContext('2d');
    var w = c.width, h = c.height;
    g.clearRect(0, 0, w, h);

    g.textAlign = 'center';
    g.textBaseline = 'middle';

    var rowFont = '400 318px "Russo One", "Manrope", "Segoe UI", sans-serif';
    var word = 'ЮПИТЕР';

    function drawPosterWord(yCenter, mode) {
      g.save();
      g.translate(w * 0.5, yCenter);
      g.scale(1.16, 1.0);
      g.font = rowFont;
      var track = 20;
      var cws = [];
      var totalW = 0;
      for (var i = 0; i < word.length; i++) {
        var cw = g.measureText(word[i]).width;
        cws.push(cw);
        totalW += cw + (i < word.length - 1 ? track : 0);
      }
      var curX = -totalW * 0.5;
      for (var k = 0; k < word.length; k++) {
        var cx = curX + cws[k] * 0.5;
        if (mode === 'outline') {
          g.shadowColor = 'rgba(255, 224, 175, 0.26)';
          g.shadowBlur = 14;
          g.lineWidth = 6.2;
          g.lineJoin = 'round';
          g.strokeStyle = 'rgba(246, 242, 234, 0.90)';
          g.strokeText(word[k], cx, 0);
        } else if (mode === 'solid') {
          var grad = g.createLinearGradient(0, -145, 0, 145);
          grad.addColorStop(0.00, '#FFFFFF');
          grad.addColorStop(0.54, '#F7EFE2');
          grad.addColorStop(1.00, '#DFC398');
          g.shadowColor = 'rgba(0, 0, 0, 0.72)';
          g.shadowBlur = 18;
          g.shadowOffsetY = 6;
          g.fillStyle = grad;
          g.fillText(word[k], cx, 0);
        } else {
          var gradLow = g.createLinearGradient(0, -145, 0, 145);
          gradLow.addColorStop(0.00, 'rgba(240, 235, 226, 0.90)');
          gradLow.addColorStop(1.00, 'rgba(176, 194, 214, 0.78)');
          g.shadowColor = 'rgba(0, 0, 0, 0.72)';
          g.shadowBlur = 18;
          g.fillStyle = gradLow;
          g.fillText(word[k], cx, 0);
        }
        curX += cws[k] + track;
      }
      g.restore();
    }

    drawPosterWord(232, 'outline');
    drawPosterWord(528, 'solid');
    drawPosterWord(824, 'lower');
  }

  function makeTitleTexture() {
    titleCanvas = document.createElement('canvas');
    titleCanvas.width = 2048;
    titleCanvas.height = 1024;
    drawTitleCanvas(titleCanvas);

    titleTex = new THREE.CanvasTexture(titleCanvas);
    titleTex.encoding = THREE.sRGBEncoding;
    titleTex.anisotropy = cinemaMode ? 16 : 4;

    if (typeof document !== 'undefined' && document.fonts && document.fonts.load) {
      Promise.all([
        document.fonts.load('400 318px "Russo One"'),
        document.fonts.ready,
      ]).then(function () {
        if (titleCanvas && titleTex) {
          drawTitleCanvas(titleCanvas);
          titleTex.needsUpdate = true;
        }
      }).catch(function () {});
    }
    return titleTex;
  }

  // Swirling multi-arm hurricane spiral texture for Slide 11 Polar Cyclones
  function makeCycloneSpiralTexture(innerHex, outerHex) {
    var c = document.createElement('canvas');
    c.width = 256;
    c.height = 256;
    var g = c.getContext('2d');
    g.clearRect(0, 0, 256, 256);

    var bg = g.createRadialGradient(128, 128, 6, 128, 128, 124);
    bg.addColorStop(0.0, 'rgba(255,255,255,0.92)');
    bg.addColorStop(0.22, innerHex);
    bg.addColorStop(0.75, outerHex);
    bg.addColorStop(1.0, 'rgba(0,0,0,0)');
    g.fillStyle = bg;
    g.beginPath();
    g.arc(128, 128, 124, 0, Math.PI * 2);
    g.fill();

    // 4 spiral vortex arms
    g.lineCap = 'round';
    for (var arm = 0; arm < 4; arm++) {
      var a0 = (arm / 4) * Math.PI * 2;
      g.strokeStyle = arm % 2 === 0 ? 'rgba(255,255,255,0.78)' : 'rgba(155,235,255,0.55)';
      g.lineWidth = arm % 2 === 0 ? 5.5 : 3.5;
      g.beginPath();
      for (var s = 0; s <= 28; s++) {
        var frac = s / 28;
        var rad = 12 + frac * 102;
        var ang = a0 + frac * 2.55;
        var x = 128 + Math.cos(ang) * rad;
        var y = 128 + Math.sin(ang) * rad;
        if (s === 0) g.moveTo(x, y);
        else g.lineTo(x, y);
      }
      g.stroke();
    }

    // Dark hurricane eye
    g.fillStyle = 'rgba(8, 20, 42, 0.85)';
    g.beginPath();
    g.arc(128, 128, 13, 0, Math.PI * 2);
    g.fill();

    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  // Volumetric 1024x1024 Jupiter cross-section texture (Req #6)
  function makeCutawaySliceTexture() {
    var c = document.createElement('canvas');
    c.width = 1024;
    c.height = 1024;
    var g = c.getContext('2d');
    var cx = 512, cy = 512, R = 512;

    var gr = g.createRadialGradient(cx, cy, 6, cx, cy, R);
    gr.addColorStop(0.00, '#FFFFFF');
    gr.addColorStop(0.11, '#FFF1AF');
    gr.addColorStop(0.22, '#F79329');
    gr.addColorStop(0.25, '#5AD2FF');
    gr.addColorStop(0.39, '#1975C8');
    gr.addColorStop(0.555, '#092B56');
    gr.addColorStop(0.575, '#783315');
    gr.addColorStop(0.79, '#4D1F0C');
    gr.addColorStop(0.945, '#BA632F');
    gr.addColorStop(0.975, '#E9AF78');
    gr.addColorStop(1.00, '#FCE3C4');
    g.fillStyle = gr;
    g.fillRect(0, 0, 1024, 1024);

    // Mottled dissolving core tendrils (Juno dilute core)
    for (var k = 0; k < 28; k++) {
      var a = (k / 28) * Math.PI * 2;
      var rDot = 108 + (k % 3) * 18;
      var tx = cx + Math.cos(a) * rDot;
      var ty = cy + Math.sin(a) * rDot;
      var tGr = g.createRadialGradient(tx, ty, 2, tx, ty, 26);
      tGr.addColorStop(0, 'rgba(255, 195, 100, 0.52)');
      tGr.addColorStop(1, 'rgba(255, 145, 50, 0)');
      g.fillStyle = tGr;
      g.beginPath();
      g.arc(tx, ty, 26, 0, Math.PI * 2);
      g.fill();
    }

    // Metallic hydrogen dynamo swirl arcs
    g.lineWidth = 3;
    for (var s = 0; s < 16; s++) {
      var sr = 148 + s * 8.5;
      g.strokeStyle = (s % 2 === 0) ? 'rgba(135, 225, 255, 0.24)' : 'rgba(12, 48, 96, 0.25)';
      g.beginPath();
      g.arc(cx, cy, sr, (s * 0.6) % (Math.PI * 2), (s * 0.6) % (Math.PI * 2) + Math.PI * 1.15);
      g.stroke();
    }

    // Supercritical/molecular convective radial plumes
    for (var p = 0; p < 36; p++) {
      var pa = (p / 36) * Math.PI * 2;
      var px1 = cx + Math.cos(pa) * 310;
      var py1 = cy + Math.sin(pa) * 310;
      var px2 = cx + Math.cos(pa + 0.08) * 475;
      var py2 = cy + Math.sin(pa + 0.08) * 475;
      var lg = g.createLinearGradient(px1, py1, px2, py2);
      lg.addColorStop(0, 'rgba(210, 110, 50, 0.14)');
      lg.addColorStop(0.5, 'rgba(255, 165, 95, 0.08)');
      lg.addColorStop(1, 'rgba(210, 110, 50, 0)');
      g.strokeStyle = lg;
      g.lineWidth = 10;
      g.beginPath();
      g.moveTo(px1, py1);
      g.lineTo(px2, py2);
      g.stroke();
    }

    g.strokeStyle = 'rgba(190, 240, 255, 0.45)';
    g.lineWidth = 2;
    g.beginPath(); g.arc(cx, cy, R * 0.245, 0, Math.PI * 2); g.stroke();
    g.strokeStyle = 'rgba(255, 210, 165, 0.40)';
    g.beginPath(); g.arc(cx, cy, R * 0.565, 0, Math.PI * 2); g.stroke();
    g.strokeStyle = 'rgba(255, 242, 220, 0.55)';
    g.beginPath(); g.arc(cx, cy, R * 0.96, 0, Math.PI * 2); g.stroke();

    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    t.anisotropy = 4;
    return t;
  }

  // Detailed Europa Ice-Ocean-Mantle radial cross-section for S10 cutaway!
  function makeEuropaSliceTexture() {
    var c = document.createElement('canvas');
    c.width = 512;
    c.height = 512;
    var g = c.getContext('2d');
    var cx = 256, cy = 256, R = 256;
    var gr = g.createRadialGradient(cx, cy, 4, cx, cy, R);
    gr.addColorStop(0.00, '#E89248'); // hot metallic core
    gr.addColorStop(0.18, '#B85C2A');
    gr.addColorStop(0.22, '#7D543E'); // warm silicate rocky floor (vents!)
    gr.addColorStop(0.54, '#56392B');
    gr.addColorStop(0.56, '#0E5D9E'); // 100-km salty ocean bottom
    gr.addColorStop(0.76, '#1D8AE0'); // ocean currents
    gr.addColorStop(0.92, '#62CCFF'); // cold upper ocean beneath ice
    gr.addColorStop(0.935, '#EAE4D8'); // 20-km ice shell crust
    gr.addColorStop(1.00, '#CFC8BA');
    g.fillStyle = gr;
    g.fillRect(0, 0, 512, 512);

    // Subtle glowing hydrothermal vents & ocean currents
    g.lineWidth = 2;
    for (var i = 0; i < 10; i++) {
      var sr = 152 + i * 7.5;
      g.strokeStyle = 'rgba(170, 235, 255, 0.22)';
      g.beginPath();
      g.arc(cx, cy, sr, i * 0.7, i * 0.7 + Math.PI);
      g.stroke();
    }
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  function makeSunTexture() {
    var c = document.createElement('canvas');
    c.width = 512;
    c.height = 256;
    var g = c.getContext('2d');
    g.fillStyle = '#FFB647';
    g.fillRect(0, 0, 512, 256);
    for (var i = 0; i < 520; i++) {
      var x = (Math.sin(i * 12.9898) * 43758.5453 % 1 + 1) % 1 * 512;
      var y = (Math.sin(i * 78.233) * 19341.123 % 1 + 1) % 1 * 256;
      var r = 4 + (i % 15);
      var gr = g.createRadialGradient(x, y, 0, x, y, r);
      var hot = i % 3 === 0;
      gr.addColorStop(0, hot ? 'rgba(255, 252, 224, 0.72)' : 'rgba(235, 95, 20, 0.45)');
      gr.addColorStop(1, 'rgba(255, 160, 50, 0)');
      g.fillStyle = gr;
      g.beginPath();
      g.arc(x, y, r, 0, Math.PI * 2);
      g.fill();
    }
    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    t.wrapS = THREE.RepeatWrapping;
    return t;
  }

  // Self-emissive fiery NASA SDO plasma solar shader (supports uFade)
  function createSunShaderMaterial(sunTex) {
    if (sunTex) {
      sunTex.wrapS = THREE.RepeatWrapping;
      sunTex.wrapT = THREE.ClampToEdgeWrapping;
    }
    return new THREE.ShaderMaterial({
      uniforms: {
        uMap: { value: sunTex },
        uTime: { value: 0 },
        uFade: { value: 1.0 }
      },
      vertexShader: [
        'varying vec2 vUv;',
        'varying vec3 vNormalWorld;',
        'varying vec3 vViewDir;',
        'void main() {',
        '  vUv = uv;',
        '  vec4 worldPos = modelMatrix * vec4(position, 1.0);',
        '  vNormalWorld = normalize(mat3(modelMatrix) * normal);',
        '  vViewDir = normalize(cameraPosition - worldPos.xyz);',
        '  gl_Position = projectionMatrix * viewMatrix * worldPos;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform sampler2D uMap;',
        'uniform float uTime;',
        'uniform float uFade;',
        'varying vec2 vUv;',
        'varying vec3 vNormalWorld;',
        'varying vec3 vViewDir;',
        'void main() {',
        '  vec3 g1 = texture2D(uMap, vUv + vec2(uTime * 0.0055, 0.0)).rgb;',
        '  vec3 g2 = texture2D(uMap, vUv * 1.65 - vec2(uTime * 0.0040, 0.0014 * uTime)).rgb;',
        '  vec3 g3 = texture2D(uMap, vUv * 2.40 + vec2(0.0022 * uTime, -0.0025 * uTime)).rgb;',
        '  vec3 gran = clamp(mix(mix(g1, g2, 0.35), g3, 0.18), vec3(0.0), vec3(1.0));',
        '  float luma = dot(gran, vec3(0.38, 0.48, 0.14));',
        '  float f = pow(clamp(luma, 0.0, 1.0), 1.68);',
        '  float ndotv = clamp(dot(normalize(vNormalWorld), normalize(vViewDir)), 0.0, 1.0);',
        '  float limb = 0.32 + 0.68 * pow(ndotv, 0.48);',
        '  vec3 darkSpot = vec3(0.16, 0.014, 0.002);',
        '  vec3 midPlasma = vec3(1.18, 0.30, 0.02);',
        '  vec3 hotFlare = vec3(2.35, 1.42, 0.42);',
        '  vec3 col = mix(darkSpot, midPlasma, smoothstep(0.04, 0.46, f));',
        '  col = mix(col, hotFlare, smoothstep(0.46, 0.92, f)) * limb;',
        '  col += vec3(2.15, 0.76, 0.12) * pow(1.0 - ndotv, 2.8) * 1.15;',
        '  gl_FragColor = vec4(col * uFade, uFade);',
        '  #include <tonemapping_fragment>',
        '  #include <encodings_fragment>',
        '}'
      ].join('\n'),
      transparent: true
    });
  }

  // Physically-linear photographic Jupiter shader (fixed double-gamma!) + integrated Juno JIRAM infrared glow
  function createJupiterShaderMaterial(mapTex, opacityVal, skipRegister) {
    if (mapTex) {
      mapTex.wrapS = THREE.RepeatWrapping;
      mapTex.wrapT = THREE.ClampToEdgeWrapping;
    }
    var mat = new THREE.ShaderMaterial({
      uniforms: {
        uMap: { value: mapTex || null },
        uSunDir: { value: new THREE.Vector3(0.5, 0.4, 0.7).normalize() },
        uSunInt: { value: 1.60 },
        uOpacity: { value: opacityVal !== undefined ? opacityVal : 1.0 },
        uBoost: { value: 1.0 },
        uThermal: { value: 0.0 },
        uTime: { value: 0.0 },
        uMoons: { value: moonShadowUniform }
      },
      vertexShader: [
        'varying vec2 vUv;',
        'varying vec3 vNormalWorld;',
        'varying vec3 vViewDir;',
        'varying vec3 vWorldPos;',
        'void main() {',
        '  vUv = uv;',
        '  vec4 worldPos = modelMatrix * vec4(position, 1.0);',
        '  vWorldPos = worldPos.xyz;',
        '  vNormalWorld = normalize(mat3(modelMatrix) * normal);',
        '  vViewDir = normalize(cameraPosition - worldPos.xyz);',
        '  gl_Position = projectionMatrix * viewMatrix * worldPos;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform sampler2D uMap;',
        'uniform vec3 uSunDir;',
        'uniform float uSunInt;',
        'uniform float uOpacity;',
        'uniform float uBoost;',
        'uniform float uThermal;',
        'uniform float uTime;',
        'uniform vec4 uMoons[4];',
        'varying vec2 vUv;',
        'varying vec3 vNormalWorld;',
        'varying vec3 vViewDir;',
        'varying vec3 vWorldPos;',
        'float lumaFn(vec3 c) { return dot(c, vec3(0.299, 0.587, 0.114)); }',
        'void main() {',
        '  vec3 lin = texture2D(uMap, vUv).rgb;',
        '  float lC = lumaFn(lin);',
        '  float lR = lumaFn(texture2D(uMap, vUv + vec2(0.0009, 0.0)).rgb);',
        '  float lL = lumaFn(texture2D(uMap, vUv - vec2(0.0009, 0.0)).rgb);',
        '  float lU = lumaFn(texture2D(uMap, vUv + vec2(0.0, 0.0018)).rgb);',
        '  float lD = lumaFn(texture2D(uMap, vUv - vec2(0.0, 0.0018)).rgb);',
        '  vec3 n0 = normalize(vNormalWorld);',
        '  vec3 east = normalize(cross(vec3(0.0, 1.0, 0.0), n0) + vec3(0.0001, 0.0, 0.0));',
        '  vec3 north = cross(n0, east);',
        '  vec3 n = normalize(n0 - east * (lR - lL) * 0.48 - north * (lU - lD) * 0.48);',
        '  vec3 rich = pow(max(lin, vec3(0.0)), vec3(1.12));',
        '  float richL = lumaFn(rich);',
        '  vec3 satCol = clamp(mix(vec3(richL), rich, 1.14), vec3(0.0), vec3(1.0));',
        '  vec3 sunDir = normalize(uSunDir);',
        '  float moonShade = 1.0;',
        '  for (int i = 0; i < 4; i++) {',
        '    vec4 m = uMoons[i];',
        '    if (m.w > 0.0) {',
        '      vec3 toM = m.xyz - vWorldPos;',
        '      float tA = dot(toM, sunDir);',
        '      if (tA > 0.0) {',
        '        float dP = length(toM - sunDir * tA);',
        '        float pen = m.w * (1.0 + tA * 0.012);',
        '        moonShade *= mix(0.12, 1.0, smoothstep(m.w * 0.55, pen * 1.25, dP));',
        '      }',
        '    }',
        '  }',
        '  float ndotl = dot(n, sunDir);',
        '  float wrapLit = smoothstep(-0.18, 0.78, ndotl);',
        '  float termGlow = exp(-pow((ndotl - 0.03) * 4.2, 2.0));',
        '  float ndotv = clamp(dot(n, normalize(vViewDir)), 0.0, 1.0);',
        '  float fres = pow(1.0 - ndotv, 3.6);',
        '  float dimSun = 1.0 - 0.78 * uThermal;',
        '  float lightGate = clamp(uSunInt / 0.25, 0.0, 1.0);',
        '  float limbDark = 0.80 + 0.20 * pow(ndotv, 0.35);',
        '  vec3 dayLight = vec3(1.03, 0.98, 0.92) * (0.02 + 0.98 * wrapLit) * (0.60 * uSunInt) * uBoost * dimSun * moonShade * limbDark;',
        '  vec3 nightFill = vec3(0.014, 0.022, 0.048) * lightGate;',
        '  vec3 mieSunset = vec3(1.0, 0.44, 0.16) * termGlow * 0.14 * uSunInt * dimSun * moonShade;',
        '  vec3 dayRim = vec3(1.00, 0.80, 0.56) * fres * smoothstep(-0.12, 0.65, ndotl) * 0.48 * lightGate * moonShade;',
        '  vec3 coolRim = vec3(0.32, 0.68, 1.00) * pow(1.0 - ndotv, 3.8) * smoothstep(0.35, -0.35, ndotl) * 0.34 * lightGate;',
        '  vec3 col = satCol * (dayLight + nightFill) + mieSunset * (0.35 + 0.65 * satCol) + dayRim + coolRim;',
        '  if (uThermal > 0.001) {',
        '    vec3 srgbCol = pow(max(lin, vec3(0.0)), vec3(0.4545));',
        '    float sL = lumaFn(srgbCol);',
        '    float warmBelt = clamp((srgbCol.r - srgbCol.b - 0.05) / 0.26, 0.0, 1.0);',
        '    float darkRift = clamp((0.50 - sL) / 0.32, 0.0, 1.0);',
        '    float latBand  = smoothstep(0.47, 0.28, abs(vUv.y - 0.5));',
        '    float rawHeat  = warmBelt * (0.55 + 0.55 * darkRift) * (0.20 + 0.80 * latBand);',
        '    float heat     = clamp(pow(clamp(rawHeat, 0.0, 1.0), 1.15), 0.0, 1.0);',
        '    vec3 cCold    = vec3(0.012, 0.014, 0.048);',
        '    vec3 cPlum    = vec3(0.11,  0.012, 0.062);',
        '    vec3 cCrimson = vec3(0.58,  0.022, 0.008);',
        '    vec3 cLava    = vec3(1.25,  0.19,  0.008);',
        '    vec3 cHot     = vec3(1.85,  0.58,  0.045);',
        '    vec3 tPal = mix(cCold, cPlum, smoothstep(0.0, 0.24, heat));',
        '    tPal = mix(tPal, cCrimson, smoothstep(0.24, 0.52, heat));',
        '    tPal = mix(tPal, cLava, smoothstep(0.52, 0.76, heat));',
        '    tPal = mix(tPal, cHot, smoothstep(0.76, 0.96, heat));',
        '    float convect = 0.90 + 0.10 * sin(uTime * 2.1 + vUv.y * 24.0);',
        '    float sphereShade = 0.42 + 0.58 * pow(ndotv, 0.50);',
        '    vec3 coldRim = vec3(0.14, 0.20, 0.46) * pow(1.0 - ndotv, 4.5) * 0.26;',
        '    vec3 hotRim  = vec3(0.88, 0.14, 0.02) * pow(1.0 - ndotv, 4.5) * (0.12 + 0.55 * heat);',
        '    vec3 thermalCol = tPal * convect * sphereShade + mix(coldRim, hotRim, smoothstep(0.15, 0.65, heat));',
        '    col = mix(col, thermalCol, uThermal);',
        '  }',
        '  gl_FragColor = vec4(col, uOpacity);',
        '  #include <tonemapping_fragment>',
        '  #include <encodings_fragment>',
        '}'
      ].join('\n'),
      transparent: opacityVal !== undefined && opacityVal < 1.0
    });
    if (!skipRegister) jupiterShaderMats.push(mat);
    return mat;
  }

  function loadBase64Textures() {
    var cinemaReady = cinemaMode
      ? new Promise(function (resolve) {
          var sc = document.createElement('script');
          sc.src = 'assets/tex-hd/cinema-textures.js';
          sc.onload = resolve;
          sc.onerror = resolve;
          document.head.appendChild(sc);
        })
      : Promise.resolve();

    return cinemaReady.then(function () {
      var raw = Object.assign({}, window.PLANET_TEXTURES || {}, (cinemaMode && window.CINEMA_TEXTURES) ? window.CINEMA_TEXTURES : {});
      var keys = Object.keys(raw);
      var promises = keys.map(function (k) {
        return new Promise(function (resolve) {
          var img = new Image();
          img.onload = function () {
            var t = new THREE.Texture(img);
            t.encoding = THREE.sRGBEncoding;
            t.anisotropy = cinemaMode ? 16 : 4;
            t.needsUpdate = true;
            texCache[k] = t;
            resolve();
          };
          img.onerror = function () { resolve(); };
          img.src = raw[k];
        });
      });
      return Promise.all(promises);
    });
  }

  function buildStarsAndNebula() {
    // Real deep-space Milky Way panorama skybox (hot-texel suppressor kills stretched JPEG squares, keeping silky dust!)
    if (texCache.milkyWay) {
      milkyWaySky = new THREE.Mesh(
        new THREE.SphereGeometry(920, 48, 32),
        new THREE.ShaderMaterial({
          uniforms: { uMap: { value: texCache.milkyWay } },
          vertexShader: [
            'varying vec2 vUv;',
            'void main() {',
            '  vUv = uv;',
            '  gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0);',
            '}'
          ].join('\n'),
          fragmentShader: [
            'uniform sampler2D uMap;',
            'varying vec2 vUv;',
            'void main() {',
            '  vec2 px = vec2(1.0 / 2048.0, 1.0 / 1024.0);',
            '  vec3 c0 = texture2D(uMap, vUv).rgb;',
            '  vec3 c1 = texture2D(uMap, vUv + vec2(px.x * 2.5, 0.0)).rgb;',
            '  vec3 c2 = texture2D(uMap, vUv - vec2(px.x * 2.5, 0.0)).rgb;',
            '  vec3 c3 = texture2D(uMap, vUv + vec2(0.0, px.y * 2.5)).rgb;',
            '  vec3 c4 = texture2D(uMap, vUv - vec2(0.0, px.y * 2.5)).rgb;',
            '  vec3 avg = (c1 + c2 + c3 + c4) * 0.25;',
            '  vec3 col = min(c0, avg * 1.40 + vec3(0.015));',
            '  col = mix(col, avg, 0.45) * 0.90;',
            '  col = pow(max(col, vec3(0.0)), vec3(2.2));',
            '  gl_FragColor = vec4(col, 1.0);',
            '  #include <tonemapping_fragment>',
            '  #include <encodings_fragment>',
            '}'
          ].join('\n'),
          side: THREE.BackSide,
          transparent: false,
          depthWrite: false
        })
      );
      milkyWaySky.renderOrder = -20;
      milkyWaySky.rotation.set(0.38, -0.55, 0.46);
      scene.add(milkyWaySky);
    }

    var count = 3200;
    var pos = new Float32Array(count * 3);
    var col = new Float32Array(count * 3);
    var palette = [
      new THREE.Color(0xFFFFFF),
      new THREE.Color(0xB4D8FF),
      new THREE.Color(0xFFE2B4),
      new THREE.Color(0xFFCAA0)
    ];

    for (var i = 0; i < count; i++) {
      var r = 240 + Math.random() * 540;
      var th = Math.random() * Math.PI * 2;
      var ph = Math.acos(2 * Math.random() - 1);
      pos[i * 3] = r * Math.sin(ph) * Math.cos(th);
      pos[i * 3 + 1] = r * Math.cos(ph);
      pos[i * 3 + 2] = r * Math.sin(ph) * Math.sin(th);

      var c = palette[i % palette.length];
      var bright = 0.50 + Math.random() * 0.45;
      col[i * 3] = c.r * bright;
      col[i * 3 + 1] = c.g * bright;
      col[i * 3 + 2] = c.b * bright;
    }

    var geo = new THREE.BufferGeometry();
    geo.setAttribute('position', new THREE.BufferAttribute(pos, 3));
    geo.setAttribute('color', new THREE.BufferAttribute(col, 3));

    // Analytic circular Airy-disk star shader (mathematically zero squares at any point size!)
    function createStarShaderMat(ptScale, minPx, maxPx, opVal) {
      return new THREE.ShaderMaterial({
        uniforms: {
          uScale: { value: ptScale },
          uMinPx: { value: minPx },
          uMaxPx: { value: maxPx },
          uOpacity: { value: opVal }
        },
        vertexShader: [
          'attribute vec3 color;',
          'varying vec3 vColor;',
          'uniform float uScale;',
          'uniform float uMinPx;',
          'uniform float uMaxPx;',
          'void main() {',
          '  vColor = color;',
          '  vec4 mv = modelViewMatrix * vec4(position, 1.0);',
          '  gl_PointSize = clamp(uScale / max(1.0, -mv.z), uMinPx, uMaxPx);',
          '  gl_Position = projectionMatrix * mv;',
          '}'
        ].join('\n'),
        fragmentShader: [
          'uniform float uOpacity;',
          'varying vec3 vColor;',
          'void main() {',
          '  vec2 d = (gl_PointCoord - 0.5) * 2.0;',
          '  float r2 = dot(d, d);',
          '  if (r2 > 1.0) discard;',
          '  float g1 = exp(-r2 * 7.2);',
          '  float g2 = exp(-r2 * 2.4) * 0.20;',
          '  float edge = smoothstep(1.0, 0.20, r2);',
          '  float a = (g1 + g2) * edge * uOpacity;',
          '  gl_FragColor = vec4(vColor * (0.78 + g1 * 0.32), a);',
          '}'
        ].join('\n'),
        transparent: true, depthWrite: false, blending: THREE.AdditiveBlending
      });
    }

    starPoints = new THREE.Points(geo, createStarShaderMat(780.0, 2.2, 4.4, 0.72));
    scene.add(starPoints);

    var hCount = 340;
    var hPos = new Float32Array(hCount * 3);
    var hCol = new Float32Array(hCount * 3);
    for (var h = 0; h < hCount; h++) {
      var hr = 280 + Math.random() * 440;
      var hth = Math.random() * Math.PI * 2;
      var hph = Math.acos(2 * Math.random() - 1);
      hPos[h * 3] = hr * Math.sin(hph) * Math.cos(hth);
      hPos[h * 3 + 1] = hr * Math.cos(hph);
      hPos[h * 3 + 2] = hr * Math.sin(hph) * Math.sin(hth);
      var hc = palette[h % palette.length];
      hCol[h * 3] = hc.r; hCol[h * 3 + 1] = hc.g; hCol[h * 3 + 2] = hc.b;
    }
    var hGeo = new THREE.BufferGeometry();
    hGeo.setAttribute('position', new THREE.BufferAttribute(hPos, 3));
    hGeo.setAttribute('color', new THREE.BufferAttribute(hCol, 3));
    heroStars = new THREE.Points(hGeo, createStarShaderMat(1350.0, 3.0, 6.2, 0.78));
    scene.add(heroStars);
  }

  function buildJupiter() {
    jupiterGroup = new THREE.Group();
    scene.add(jupiterGroup);

    var sphereGeo = new THREE.SphereGeometry(10, 64, 48);
    var jupMat = createJupiterShaderMaterial(texCache.jupiter, 1.0);
    jupiterFull = new THREE.Mesh(sphereGeo, jupMat);
    jupiterFull.scale.set(1, 0.935, 1);
    jupiterGroup.add(jupiterFull);

    // Dark bruised SL9 impact scar decals along southern belt (shown on S11 Step 5!)
    sl9ScarsGroup = new THREE.Group();
    sl9ScarMats = [];
    var scarTex = makeGlowTexture('rgba(28, 12, 8, 0.94)', 'rgba(65, 32, 18, 0.42)');
    var scarLons = [0.29, 0.33, 0.365, 0.40, 0.435, 0.47];
    var scarLat = -44 * (Math.PI / 180);
    for (var scIdx = 0; scIdx < scarLons.length; scIdx++) {
      var phi = scarLons[scIdx] * Math.PI * 2;
      var sMat = new THREE.SpriteMaterial({
        map: scarTex, transparent: true, opacity: 0, depthWrite: false
      });
      var sSp = new THREE.Sprite(sMat);
      var rS = 10.18;
      var cLat = Math.cos(scarLat);
      sSp.position.set(-rS * cLat * Math.cos(phi), rS * Math.sin(scarLat), rS * cLat * Math.sin(phi));
      var scSize = 1.15 + (scIdx % 2) * 0.35;
      sSp.scale.set(scSize, scSize * 0.65, 1);
      sl9ScarsGroup.add(sSp);
      sl9ScarMats.push(sMat);
    }
    jupiterFull.add(sl9ScarsGroup);

    // Great Red Spot shrinking comparator + 3 real 3D mini-Earths lined up inside storm!
    grsOverlayGroup = new THREE.Group();
    var grsR = 10.18;
    var cosLat = Math.cos(GRS_LAT);
    var gx = -grsR * cosLat * Math.cos(GRS_PHI);
    var gy = grsR * Math.sin(GRS_LAT);
    var gz = grsR * cosLat * Math.sin(GRS_PHI);
    grsOverlayGroup.position.set(gx, gy, gz);
    grsOverlayGroup.lookAt(gx * 2, gy * 2, gz * 2);

    grsGhostRing = new THREE.Mesh(
      new THREE.RingGeometry(0.97, 1.01, 72),
      new THREE.MeshBasicMaterial({ color: 0xF5A860, side: THREE.DoubleSide, transparent: true, opacity: 0, depthWrite: false })
    );
    grsGhostRing.scale.set(2.92, 1.48, 1);

    grsRingMesh = new THREE.Mesh(
      new THREE.RingGeometry(0.95, 1.02, 72),
      new THREE.MeshBasicMaterial({ color: 0xFFFFFF, side: THREE.DoubleSide, transparent: true, opacity: 0, depthWrite: false })
    );

    grsEarths = [];
    var earthOffsets = [-1.78, 0, 1.78];
    for (var ge = 0; ge < 3; ge++) {
      var eHolder = new THREE.Group();
      eHolder.position.set(earthOffsets[ge], 0, 0.72);
      eHolder.scale.set(1, 1.07, 1);
      var eSphereMat = applyOceanGlint(new THREE.MeshStandardMaterial({
        map: texCache.earth || null,
        emissive: 0x163858,
        emissiveIntensity: 0.30,
        roughness: 0.62,
        metalness: 0.0,
        transparent: true,
        opacity: 0
      }));
      var eSphere = new THREE.Mesh(new THREE.SphereGeometry(0.84, 32, 24), eSphereMat);
      var eRimMat = makeFresnelAtmoMaterial(0x62C8FF, 3.0);
      var eRim = new THREE.Mesh(new THREE.SphereGeometry(0.90, 24, 18), eRimMat);
      eHolder.add(eSphere, eRim);
      grsOverlayGroup.add(eHolder);
      grsEarths.push({ group: eHolder, sphere: eSphere, mat: eSphereMat, rimMat: eRimMat });
    }
    grsPinAnchor = new THREE.Object3D();
    grsPinAnchor.position.set(0, 1.75, 1.0);
    grsOverlayGroup.add(grsGhostRing, grsRingMesh, grsPinAnchor);
    grsOverlayGroup.visible = false;
    jupiterFull.add(grsOverlayGroup);

    // Thin luminous 3D atmosphere limb shell around Jupiter (hidden on Cutaway / Thermal)
    jupiterAtmoShell = new THREE.Mesh(
      new THREE.SphereGeometry(10.34, 48, 36),
      new THREE.ShaderMaterial({
        uniforms: {
          uWarm: { value: new THREE.Color(1.0, 0.80, 0.54) },
          uCool: { value: new THREE.Color(0.32, 0.68, 1.0) }
        },
        vertexShader: [
          'varying vec3 vNormalW;',
          'varying vec3 vViewW;',
          'void main() {',
          '  vec4 wp = modelMatrix * vec4(position, 1.0);',
          '  vNormalW = normalize(mat3(modelMatrix) * normal);',
          '  vViewW = normalize(cameraPosition - wp.xyz);',
          '  gl_Position = projectionMatrix * viewMatrix * wp;',
          '}'
        ].join('\n'),
        fragmentShader: [
          'uniform vec3 uWarm;',
          'uniform vec3 uCool;',
          'varying vec3 vNormalW;',
          'varying vec3 vViewW;',
          'void main() {',
          '  float d = max(0.0, dot(-vNormalW, vViewW));',
          '  float rim = pow(clamp(1.0 - d, 0.0, 1.0), 3.6) * smoothstep(0.0, 0.58, d);',
          '  vec3 col = mix(uCool, uWarm, smoothstep(-0.3, 0.5, vNormalW.y));',
          '  gl_FragColor = vec4(col * rim * 0.42, rim * 0.42);',
          '}'
        ].join('\n'),
        transparent: true, blending: THREE.AdditiveBlending, side: THREE.BackSide, depthWrite: false
      })
    );
    jupiterAtmoShell.renderOrder = 4;
    jupiterFull.add(jupiterAtmoShell);

    // Soft outer halo bloom behind Jupiter (subtle so zero outline ring!)
    var haloTex = makeGlowTexture('rgba(255, 190, 130, 0.24)', 'rgba(212, 125, 75, 0.06)');
    jupiterHalo = new THREE.Sprite(new THREE.SpriteMaterial({
      map: haloTex, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, opacity: 0.26
    }));
    jupiterHalo.scale.set(26.5, 24.8, 1);
    jupiterGroup.add(jupiterHalo);

    // Slide 10 Tab 3 Heat Balance: Clean volumetric Solar Flux (1x ice-blue) vs Rich Internal Heat waves & rings (1.67x amber-crimson)
    heatFlowGroup = new THREE.Group();

    heatAuraSprite = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 110, 40, 0.34)', 'rgba(180, 32, 12, 0.08)'),
      transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    heatAuraSprite.position.set(0, 0, -2.5);
    heatAuraSprite.scale.set(29.0, 27.5, 1);
    heatFlowGroup.add(heatAuraSprite);

    heatWaveRings = [];
    for (var wr = 0; wr < 2; wr++) {
      var ringMat = new THREE.MeshBasicMaterial({
        color: wr === 0 ? 0xFF7B29 : 0xFFB84D,
        transparent: true, opacity: 0, side: THREE.DoubleSide,
        blending: THREE.AdditiveBlending, depthWrite: false
      });
      var ringMesh = new THREE.Mesh(new THREE.RingGeometry(10.05, 10.32, 72), ringMat);
      ringMesh.position.set(0, 0, -0.4);
      heatFlowGroup.add(ringMesh);
      heatWaveRings.push({ mesh: ringMesh, mat: ringMat, phase: wr * 0.5 });
    }

    heatRays = [];
    var coneInGeo = new THREE.ConeGeometry(0.28, 0.78, 16);
    var beamInGeo = new THREE.CylinderGeometry(0.055, 0.055, 1.0, 8);
    var upVec = new THREE.Vector3(0, 1, 0);
    for (var hr = 0; hr < 3; hr++) {
      var hy = -1.7 + hr * 1.7;
      var hStart = new THREE.Vector3(-16.6, hy, 1.4);
      var hEnd = new THREE.Vector3(-10.8, hy * 0.48, 0.8);
      var rayDiff = new THREE.Vector3().subVectors(hEnd, hStart);
      var rayLen = rayDiff.length();
      var inDir = rayDiff.clone().normalize();
      var beamMid = new THREE.Vector3().addVectors(hStart, hEnd).multiplyScalar(0.5);

      var beamMat = new THREE.MeshBasicMaterial({
        color: 0x7CE6FF, transparent: true, opacity: 0,
        blending: THREE.AdditiveBlending, depthWrite: false
      });
      var beamMesh = new THREE.Mesh(beamInGeo, beamMat);
      beamMesh.position.copy(beamMid);
      beamMesh.scale.set(1, Math.max(0.1, rayLen - 0.5), 1);
      beamMesh.quaternion.setFromUnitVectors(upVec, inDir);

      var coneInMat = new THREE.MeshBasicMaterial({
        color: 0xBCEEFF, transparent: true, opacity: 0, depthWrite: false
      });
      var coneIn = new THREE.Mesh(coneInGeo, coneInMat);
      coneIn.position.copy(hEnd);
      coneIn.quaternion.setFromUnitVectors(upVec, inDir);

      var hBead = new THREE.Sprite(new THREE.SpriteMaterial({
        map: makeGlowTexture('rgba(220, 248, 255, 1)', 'rgba(95, 200, 255, 0.35)'),
        transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
      }));
      hBead.scale.set(1.5, 1.5, 1);
      heatFlowGroup.add(beamMesh, coneIn, hBead);
      heatRays.push({ line: beamMesh, coneMat: coneInMat, bead: hBead, start: hStart, end: hEnd, phase: hr * 0.33 });
    }

    heatOutArrows = [];
    var coneOutGeo = new THREE.ConeGeometry(0.32, 0.86, 16);
    var outSpecs = [
      { ang: 1.88, len: 3.1 },
      { ang: 1.35, len: 3.2 },
      { ang: 0.82, len: 3.0 },
      { ang: 0.32, len: 2.5 },
      { ang: -0.32, len: 2.5 },
      { ang: -0.82, len: 3.0 },
      { ang: -1.35, len: 3.2 },
      { ang: -1.88, len: 3.1 }
    ];
    for (var haIdx = 0; haIdx < outSpecs.length; haIdx++) {
      var os = outSpecs[haIdx];
      var oa = os.ang;
      var ux = Math.cos(oa), uy = Math.sin(oa), uz = 0.14;
      var dirV = new THREE.Vector3(ux, uy, uz).normalize();
      var perpV = new THREE.Vector3(-uy, ux, 0).normalize();
      var rInner = 10.20;
      var rSpan = os.len;
      var stemPts = [];
      for (var seg = 0; seg <= 20; seg++) {
        var fracS = seg / 20;
        var radS = rInner + fracS * rSpan;
        stemPts.push(new THREE.Vector3(dirV.x * radS, dirV.y * radS * 0.935, dirV.z * radS));
      }
      var stemLine = new THREE.Line(
        new THREE.BufferGeometry().setFromPoints(stemPts),
        new THREE.LineBasicMaterial({ color: 0xFFAE52, transparent: true, opacity: 0 })
      );
      var glowPts = stemPts.map(function (p) { return p.clone(); });
      var glowLine = new THREE.Line(
        new THREE.BufferGeometry().setFromPoints(glowPts),
        new THREE.LineBasicMaterial({ color: 0xFF5416, transparent: true, opacity: 0, blending: THREE.AdditiveBlending })
      );
      var tipRad = rInner + rSpan + 0.16;
      var tipPos = new THREE.Vector3(dirV.x * tipRad, dirV.y * tipRad * 0.935, dirV.z * tipRad);
      var coneOutMat = new THREE.MeshBasicMaterial({ color: 0xFFB85C, transparent: true, opacity: 0, depthWrite: false });
      var coneOut = new THREE.Mesh(coneOutGeo, coneOutMat);
      coneOut.position.copy(tipPos);
      coneOut.quaternion.setFromUnitVectors(upVec, new THREE.Vector3(dirV.x, dirV.y * 0.935, dirV.z).normalize());

      var heatPulseSp = new THREE.Sprite(new THREE.SpriteMaterial({
        map: makeGlowTexture('rgba(255, 232, 165, 1)', 'rgba(255, 92, 24, 0.40)'),
        transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
      }));
      heatPulseSp.scale.set(1.55, 1.55, 1);

      heatFlowGroup.add(glowLine, stemLine, coneOut, heatPulseSp);
      heatOutArrows.push({
        line: stemLine,
        glowLine: glowLine,
        cone: coneOut,
        coneMat: coneOutMat,
        pulse: heatPulseSp,
        dir: dirV,
        perp: perpV,
        rInner: rInner,
        rSpan: rSpan,
        tipRad: tipRad,
        phase: haIdx * 0.45
      });
    }

    var heCount = 96;
    heatEmberPositions = new Float32Array(heCount * 3);
    heatEmberSeeds = [];
    for (var he = 0; he < heCount; he++) {
      var hth = Math.random() * Math.PI * 2;
      var hph = Math.acos(2 * Math.random() - 1);
      heatEmberSeeds.push({
        dx: Math.sin(hph) * Math.cos(hth),
        dy: Math.cos(hph) * 0.935,
        dz: Math.sin(hph) * Math.sin(hth),
        phase: Math.random(),
        speed: 0.28 + Math.random() * 0.24
      });
    }
    var heGeo = new THREE.BufferGeometry();
    heGeo.setAttribute('position', new THREE.BufferAttribute(heatEmberPositions, 3));
    heatEmberPoints = new THREE.Points(heGeo, new THREE.PointsMaterial({
      size: 1.05,
      map: makeGlowTexture('rgba(255, 205, 110, 1)', 'rgba(255, 72, 20, 0.35)'),
      transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    heatFlowGroup.add(heatEmberPoints);
    heatFlowGroup.visible = false;
    jupiterGroup.add(heatFlowGroup);

    // Slide 11 Tab 2: True Geometric Swirling Polar Hurricane Polygons (North 8+1 & South 5+1)
    polarVortexGroup = new THREE.Group();
    polarNorthGroup = new THREE.Group();
    polarSouthGroup = new THREE.Group();
    polarCycloneSpinners = [];

    var northSpiralTex = makeCycloneSpiralTexture('rgba(120, 225, 255, 0.72)', 'rgba(30, 110, 195, 0.22)');
    var southSpiralTex = makeCycloneSpiralTexture('rgba(255, 200, 125, 0.72)', 'rgba(185, 85, 45, 0.22)');

    function populatePoleCrystal(targetGroup, sideSign, ringCount, spiralTex, wireColorHex) {
      var ringRadius = sideSign > 0 ? 2.85 : 2.65;
      var centerY = sideSign * 9.42;
      var ringY = sideSign * 9.02;
      var wireY = sideSign * 9.16;

      // Center polar vortex
      var cMat = new THREE.MeshBasicMaterial({
        map: spiralTex, transparent: true, opacity: 0, side: THREE.DoubleSide,
        blending: THREE.AdditiveBlending, depthWrite: false
      });
      var cMesh = new THREE.Mesh(new THREE.CircleGeometry(1.15, 32), cMat);
      cMesh.position.set(0, centerY, 0);
      cMesh.rotation.x = sideSign > 0 ? -Math.PI / 2 : Math.PI / 2;
      targetGroup.add(cMesh);
      polarCycloneSpinners.push({ mesh: cMesh, mat: cMat, speed: sideSign * 1.45, side: sideSign, isWire: false });

      var polyPts = [];
      var spokePts = [];
      for (var k = 0; k < ringCount; k++) {
        var ang = (k / ringCount) * Math.PI * 2;
        var vx = Math.cos(ang) * ringRadius;
        var vz = Math.sin(ang) * ringRadius;

        var vMat = new THREE.MeshBasicMaterial({
          map: spiralTex, transparent: true, opacity: 0, side: THREE.DoubleSide,
          blending: THREE.AdditiveBlending, depthWrite: false
        });
        var vMesh = new THREE.Mesh(new THREE.CircleGeometry(0.95, 28), vMat);
        vMesh.position.set(vx, ringY, vz);
        vMesh.lookAt(vx * 2, sideSign * 21.0, vz * 2);
        targetGroup.add(vMesh);
        polarCycloneSpinners.push({ mesh: vMesh, mat: vMat, speed: sideSign * 1.15, side: sideSign, isWire: false });

        polyPts.push(new THREE.Vector3(vx, wireY, vz));
        spokePts.push(new THREE.Vector3(0, centerY + sideSign * 0.12, 0));
        spokePts.push(new THREE.Vector3(vx, wireY, vz));
      }

      var polyMat = new THREE.LineBasicMaterial({ color: wireColorHex, transparent: true, opacity: 0 });
      var polyLoop = new THREE.LineLoop(new THREE.BufferGeometry().setFromPoints(polyPts), polyMat);
      var spokeMat = new THREE.LineBasicMaterial({ color: wireColorHex, transparent: true, opacity: 0 });
      var spokeLines = new THREE.LineSegments(new THREE.BufferGeometry().setFromPoints(spokePts), spokeMat);
      targetGroup.add(polyLoop, spokeLines);
      polarCycloneSpinners.push({ mat: polyMat, side: sideSign, isWire: true, baseOp: 0.92 });
      polarCycloneSpinners.push({ mat: spokeMat, side: sideSign, isWire: true, baseOp: 0.42 });
    }

    populatePoleCrystal(polarNorthGroup, 1, 8, northSpiralTex, 0x8CE8FF);
    populatePoleCrystal(polarSouthGroup, -1, 5, southSpiralTex, 0xFFD082);

    polarNorthPin = new THREE.Object3D();
    polarNorthPin.position.set(0, 10.6, -2.6);
    polarSouthPin = new THREE.Object3D();
    polarSouthPin.position.set(0, -10.6, -2.6);
    polarNorthGroup.add(polarNorthPin);
    polarSouthGroup.add(polarSouthPin);

    polarVortexGroup.add(polarNorthGroup, polarSouthGroup);
    polarVortexGroup.visible = false;
    jupiterGroup.add(polarVortexGroup);

    // Delicate Voyager dust ring
    dustRing = new THREE.Mesh(
      new THREE.RingGeometry(12.2, 16.4, 96),
      new THREE.MeshBasicMaterial({ color: 0xD8B89A, side: THREE.DoubleSide, transparent: true, opacity: 0, depthWrite: false })
    );
    dustRing.rotation.x = Math.PI / 2;
    dustRing.visible = false;
    jupiterGroup.add(dustRing);

    // Polar auroras (Shot 04 Magnetosphere)
    auroraGroup = new THREE.Group();
    auroraItems = [];
    var aurTex = makeGlowTexture('rgba(130, 210, 255, 0.92)', 'rgba(56, 155, 255, 0.18)');
    var aurDotTex = makeGlowTexture('rgba(140, 225, 255, 0.95)', 'rgba(70, 170, 255, 0.0)');
    for (var sign = -1; sign <= 1; sign += 2) {
      var ringMat2 = new THREE.MeshBasicMaterial({
        color: 0x70D0FF, transparent: true, opacity: 0.14, blending: THREE.AdditiveBlending, depthWrite: false
      });
      var ring = new THREE.Mesh(new THREE.TorusGeometry(2.65, 0.04, 8, 72), ringMat2);
      ring.rotation.x = Math.PI / 2;
      ring.position.y = sign * 9.05;
      auroraGroup.add(ring);
      auroraItems.push({ mat: ringMat2, base: 0.14 });

      var glowMat = new THREE.SpriteMaterial({
        map: aurTex, transparent: true, opacity: 0.48, blending: THREE.AdditiveBlending, depthWrite: false
      });
      var aurGlow = new THREE.Sprite(glowMat);
      aurGlow.position.y = sign * 9.2;
      aurGlow.scale.set(7.5, 3.5, 1);
      auroraGroup.add(aurGlow);
      auroraItems.push({ mat: glowMat, base: 0.48 });

      if (sign === 1) {
        var cMat = new THREE.SpriteMaterial({
          map: aurDotTex, transparent: true, opacity: 0.85, blending: THREE.AdditiveBlending, depthWrite: false
        });
        var cDot = new THREE.Sprite(cMat);
        cDot.position.set(0, 9.45, 0);
        cDot.scale.set(0.9, 0.9, 1);
        auroraGroup.add(cDot);
        auroraItems.push({ mat: cMat, base: 0.85 });

        for (var p8 = 0; p8 < 8; p8++) {
          var a8 = (p8 / 8) * Math.PI * 2;
          var dMat = new THREE.SpriteMaterial({
            map: aurDotTex, transparent: true, opacity: 0.75, blending: THREE.AdditiveBlending, depthWrite: false
          });
          var dot = new THREE.Sprite(dMat);
          dot.position.set(Math.cos(a8) * 1.45, 9.35, Math.sin(a8) * 1.45);
          dot.scale.set(0.65, 0.65, 1);
          auroraGroup.add(dot);
          auroraItems.push({ mat: dMat, base: 0.75 });
        }
      }
    }
    auroraGroup.visible = false;
    jupiterGroup.add(auroraGroup);

    // Clean, unobscured Volumetric 3D Cutaway interior (Shot 6)
    jupiterCutawayGroup = new THREE.Group();
    jupiterCutawayGroup.scale.set(1, 0.935, 1);
    jupiterCutawayGroup.visible = false;

    var cutShell = new THREE.Mesh(
      new THREE.SphereGeometry(10, 64, 48, Math.PI * 0.5, Math.PI * 1.5),
      jupMat
    );
    cutShell.castShadow = true;
    jupiterCutawayGroup.add(cutShell);

    var wedgeShaderMat = createJupiterShaderMaterial(texCache.jupiter, 1.0);
    wedgeShaderMat.transparent = true;
    cutWedgeMesh = new THREE.Mesh(
      new THREE.SphereGeometry(10.03, 48, 36, 0, Math.PI * 0.5),
      wedgeShaderMat
    );
    cutWedgeMesh.castShadow = true;
    jupiterCutawayGroup.add(cutWedgeMesh);

    var sliceTex = makeCutawaySliceTexture();
    var sliceMat = new THREE.MeshStandardMaterial({
      map: sliceTex,
      emissiveMap: sliceTex,
      emissive: 0xFFFFFF,
      emissiveIntensity: 0.50,
      roughness: 0.55,
      metalness: 0.05,
      side: THREE.DoubleSide
    });
    var capGeo = new THREE.CircleGeometry(10, 64, -Math.PI / 2, Math.PI);
    var capA = new THREE.Mesh(capGeo, sliceMat);
    capA.rotation.y = Math.PI;
    capA.receiveShadow = true;
    var capB = new THREE.Mesh(capGeo, sliceMat);
    capB.rotation.y = -Math.PI / 2;
    capB.receiveShadow = true;
    jupiterCutawayGroup.add(capA, capB);

    // 5 glowing radial highlight bands on capA and capB (completely unobstructed!)
    var bandSpecs = [
      { rIn: 9.55, rOut: 10.02, color: 0xFFE8C6 },
      { rIn: 9.15, rOut: 9.72, color: 0xFF6B6B },
      { rIn: 5.75, rOut: 9.25, color: 0xF09B54 },
      { rIn: 2.52, rOut: 5.65, color: 0x55C8FF },
      { rIn: 0.01, rOut: 2.48, color: 0xFFE07A }
    ];
    cutawayLayerRings = [];
    for (var b = 0; b < bandSpecs.length; b++) {
      var bs = bandSpecs[b];
      var bGeo = new THREE.RingGeometry(bs.rIn, bs.rOut, 64, 1, -Math.PI / 2, Math.PI);
      var bMat = new THREE.MeshBasicMaterial({
        color: bs.color, side: THREE.DoubleSide, transparent: true, opacity: 0,
        blending: THREE.AdditiveBlending, depthWrite: false
      });
      var ringA = new THREE.Mesh(bGeo, bMat);
      ringA.rotation.y = Math.PI;
      ringA.position.z = 0.04;
      var ringB = new THREE.Mesh(bGeo, bMat);
      ringB.rotation.y = -Math.PI / 2;
      ringB.position.x = -0.04;
      jupiterCutawayGroup.add(ringA, ringB);
      cutawayLayerRings.push({ mat: bMat });
    }

    // Protruding fiery molten core at vertex + dynamo particles orbiting inside metallic H zone
    cutawayCoreMesh = new THREE.Mesh(
      new THREE.SphereGeometry(2.38, 44, 32),
      createSunShaderMaterial(makeSunTexture())
    );
    cutawayCoreGlow = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 240, 170, 0.85)', 'rgba(255, 145, 45, 0.25)'),
      transparent: true, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    cutawayCoreGlow.scale.set(8.5, 8.5, 1);
    jupiterCutawayGroup.add(cutawayCoreMesh, cutawayCoreGlow);

    var dCount = 120;
    var dPos = new Float32Array(dCount * 3);
    for (var d = 0; d < dCount; d++) {
      var dr = 3.0 + Math.random() * 2.3;
      var dth = Math.random() * Math.PI * 2;
      var dph = Math.acos(2 * Math.random() - 1);
      dPos[d * 3] = dr * Math.sin(dph) * Math.cos(dth);
      dPos[d * 3 + 1] = dr * Math.cos(dph);
      dPos[d * 3 + 2] = dr * Math.sin(dph) * Math.sin(dth);
    }
    var dGeo = new THREE.BufferGeometry();
    dGeo.setAttribute('position', new THREE.BufferAttribute(dPos, 3));
    dynamoPoints = new THREE.Points(dGeo, new THREE.PointsMaterial({
      size: 0.42,
      map: makeGlowTexture('rgba(165,240,255,1)', 'rgba(70,180,255,0.2)'),
      transparent: true, opacity: 0.88, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    jupiterCutawayGroup.add(dynamoPoints);

    // Radial depth rail & accurate 3D probe along capB: (0.06, 0.36 * r, 0.93 * r)
    var railGeo = new THREE.BufferGeometry().setFromPoints([
      new THREE.Vector3(0.06, 0.07, 0.19),
      new THREE.Vector3(0.06, 3.60, 9.30)
    ]);
    jupiterCutawayGroup.add(new THREE.Line(
      railGeo,
      new THREE.LineBasicMaterial({ color: 0xFFFFFF, transparent: true, opacity: 0.38 })
    ));

    cutawayProbeMesh = new THREE.Mesh(
      new THREE.SphereGeometry(0.26, 16, 16),
      new THREE.MeshBasicMaterial({ color: 0xFF8C52 })
    );
    var probeHalo = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255,255,255,0.95)', 'rgba(255,140,70,0.45)'),
      transparent: true, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    probeHalo.scale.set(1.6, 1.6, 1);
    cutawayProbeMesh.add(probeHalo);
    jupiterCutawayGroup.add(cutawayProbeMesh);

    galileoBeacon = new THREE.Mesh(
      new THREE.SphereGeometry(0.28, 16, 16),
      new THREE.MeshBasicMaterial({ color: 0xFF5252 })
    );
    galileoBeacon.position.set(0.08, 0.36 * 9.55, 0.93 * 9.55);
    jupiterCutawayGroup.add(galileoBeacon);

    jupiterCutawayGroup.rotation.y = Math.PI * 0.24;
    jupiterGroup.add(jupiterCutawayGroup);
  }

  function buildTitleMesh() {
    var tTex = makeTitleTexture();
    titleMat = new THREE.MeshBasicMaterial({
      map: tTex, transparent: true, depthTest: true, depthWrite: false
    });
    titleMesh = new THREE.Mesh(new THREE.PlaneGeometry(24.6, 12.3), titleMat);
    titleMesh.position.set(0, 10.65, -1.2);
    titleMesh.rotation.x = 0.14;
    titleMesh.renderOrder = 2;
    scene.add(titleMesh);
  }

  function buildEarthAndSun() {
    earthGroup = new THREE.Group();
    earthMesh = new THREE.Mesh(
      new THREE.SphereGeometry(0.893, 40, 32),
      applyOceanGlint(new THREE.MeshStandardMaterial({
        map: texCache.earth || null,
        roughness: 0.62,
        metalness: 0.0,
        transparent: true,
        opacity: 0
      }))
    );
    earthCloudsMesh = new THREE.Mesh(
      new THREE.SphereGeometry(0.908, 40, 32),
      new THREE.MeshStandardMaterial({
        map: texCache.earthClouds || null,
        alphaMap: texCache.earthClouds || null,
        transparent: true,
        opacity: 0,
        depthWrite: false,
        roughness: 0.88
      })
    );
    earthAtmo = new THREE.Mesh(
      new THREE.SphereGeometry(0.95, 32, 24),
      makeFresnelAtmoMaterial(0x56B8FF, 3.0)
    );
    earthGroup.add(earthMesh, earthCloudsMesh, earthAtmo);
    earthGroup.position.set(42, -10, -48);
    earthGroup.visible = false;
    scene.add(earthGroup);

    // Self-emissive blazing permanent Sun at (-86, 15, -46) (zero crescent shadow & zero flare streak!)
    sunGroup = new THREE.Group();
    sunShaderMat = createSunShaderMaterial(texCache.sun || makeSunTexture());
    var sunSphere = new THREE.Mesh(new THREE.SphereGeometry(11.0, 48, 36), sunShaderMat);
    sunHalo = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 220, 130, 0.95)', 'rgba(255, 115, 30, 0.38)'),
      transparent: true, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    sunHalo.scale.set(42, 42, 1);
    sunGroup.add(sunSphere, sunHalo);
    sunGroup.position.set(SUN_POS.x, SUN_POS.y, SUN_POS.z);
    sunGroup.visible = true;
    scene.add(sunGroup);

    // Light ray line from permanent Sun -> Jupiter on Shot 2
    var beamGeo = new THREE.BufferGeometry().setFromPoints([
      new THREE.Vector3(SUN_POS.x, SUN_POS.y, SUN_POS.z),
      new THREE.Vector3(SUN_POS.x, SUN_POS.y, SUN_POS.z)
    ]);
    lightBeamLine = new THREE.Line(
      beamGeo,
      new THREE.LineBasicMaterial({ color: 0xFFD27A, transparent: true, opacity: 0 })
    );
    lightBeamLine.visible = false;
    scene.add(lightBeamLine);

    // Real mutual Sun-Jupiter Barycenter orbit around empty space pivot BARY_PIVOT (-22, 0, -4)
    baryOverlayGroup = new THREE.Group();
    var sunOrbitPts = [];
    for (var so = 0; so <= 96; so++) {
      var sa = (so / 96) * Math.PI * 2;
      sunOrbitPts.push(new THREE.Vector3(BARY_PIVOT.x + Math.cos(sa) * 9.8, BARY_PIVOT.y, BARY_PIVOT.z + Math.sin(sa) * 9.8));
    }
    barySunOrbitRing = new THREE.Line(
      new THREE.BufferGeometry().setFromPoints(sunOrbitPts),
      new THREE.LineBasicMaterial({ color: 0xFFE39F, transparent: true, opacity: 0 })
    );

    var jupOrbitPts = [];
    for (var jo = 0; jo <= 128; jo++) {
      var ja = (jo / 128) * Math.PI * 2;
      jupOrbitPts.push(new THREE.Vector3(BARY_PIVOT.x + Math.cos(ja) * 22.36, BARY_PIVOT.y, BARY_PIVOT.z + Math.sin(ja) * 22.36));
    }
    baryJupOrbitRing = new THREE.Line(
      new THREE.BufferGeometry().setFromPoints(jupOrbitPts),
      new THREE.LineBasicMaterial({ color: 0xE89B62, transparent: true, opacity: 0 })
    );

    var bx = BARY_PIVOT.x, by = BARY_PIVOT.y, bz = BARY_PIVOT.z;
    var cGeo = new THREE.BufferGeometry().setFromPoints([
      new THREE.Vector3(bx - 3.6, by, bz), new THREE.Vector3(bx + 3.6, by, bz),
      new THREE.Vector3(bx, by - 4.8, bz), new THREE.Vector3(bx, by + 4.8, bz),
      new THREE.Vector3(bx, by, bz - 3.6), new THREE.Vector3(bx, by, bz + 3.6)
    ]);
    baryCross = new THREE.LineSegments(cGeo, new THREE.LineBasicMaterial({ color: 0x8CE2FF, transparent: true, opacity: 0 }));

    baryDot = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(165,240,255,1)', 'rgba(80,190,255,0.45)'),
      transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    baryDot.position.set(bx, by, bz);
    baryDot.scale.set(5.2, 5.2, 1);

    baryAxisLine = new THREE.Line(
      new THREE.BufferGeometry().setFromPoints([new THREE.Vector3(bx, by, bz), new THREE.Vector3(0, 0, 0)]),
      new THREE.LineBasicMaterial({ color: 0x9AD8F2, transparent: true, opacity: 0 })
    );
    baryOverlayGroup.add(barySunOrbitRing, baryJupOrbitRing, baryCross, baryDot, baryAxisLine);
    baryOverlayGroup.visible = false;
    scene.add(baryOverlayGroup);
  }

  function buildMagnetosphere() {
    magnetoGroup = new THREE.Group();
    magnetoGroup.rotation.z = -9.6 * Math.PI / 180;
    magnetoLines = [];

    var tipTex = makeGlowTexture('rgba(180,245,255,1)', 'rgba(80,190,255,0.45)');

    // 14 electric-cyan dipole arcs strictly TOP (+0.47) -> BOTTOM (-0.47) + cascading plasma beads (Req #4)
    for (var i = 0; i < 14; i++) {
      var az = (i / 14) * Math.PI * 2;
      var pts = [];
      var shellR = (i % 2 === 0) ? 18 : 25;
      for (var t = 0.47; t >= -0.471; t -= 0.01) {
        var lat = t * Math.PI;
        var rad = shellR * Math.pow(Math.cos(lat), 2);
        pts.push(new THREE.Vector3(rad * Math.cos(lat) * Math.cos(az), rad * Math.sin(lat), rad * Math.cos(lat) * Math.sin(az)));
      }
      var geo = new THREE.BufferGeometry().setFromPoints(pts);
      geo.setDrawRange(0, 0);
      var line = new THREE.Line(geo, new THREE.LineBasicMaterial({
        color: 0x8CE8FF, transparent: true, opacity: 0, blending: THREE.AdditiveBlending
      }));
      var bead = new THREE.Sprite(new THREE.SpriteMaterial({
        map: tipTex, transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
      }));
      bead.scale.set(2.2, 2.2, 1);
      magnetoGroup.add(line, bead);
      magnetoLines.push({ line: line, bead: bead, pts: pts, count: pts.length });
    }

    // Soft glowing multi-ring Io plasma torus (never flat ribbon!)
    magnetoTorusRings = [];
    var tRadii = [13.5, 13.8, 14.1];
    for (var tr = 0; tr < tRadii.length; tr++) {
      var tm = new THREE.Mesh(
        new THREE.TorusGeometry(tRadii[tr], tr === 1 ? 0.14 : 0.06, 10, 96),
        new THREE.MeshBasicMaterial({ color: 0xFFAE42, transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false })
      );
      tm.rotation.x = Math.PI / 2;
      magnetoGroup.add(tm);
      magnetoTorusRings.push({ mesh: tm, baseOp: tr === 1 ? 0.42 : 0.22 });
    }

    var wCount = 700;
    windPositions = new Float32Array(wCount * 3);
    for (var w = 0; w < wCount; w++) {
      windPositions[w * 3] = -55 + Math.random() * 110;
      windPositions[w * 3 + 1] = (Math.random() - 0.5) * 38;
      windPositions[w * 3 + 2] = (Math.random() - 0.5) * 38;
    }
    var wGeo = new THREE.BufferGeometry();
    wGeo.setAttribute('position', new THREE.BufferAttribute(windPositions, 3));
    windPoints = new THREE.Points(wGeo, new THREE.PointsMaterial({
      size: 0.9,
      map: makeGlowTexture('rgba(255,210,120,1)', 'rgba(255,150,50,0.4)'),
      transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    magnetoGroup.add(windPoints);

    magnetoGroup.visible = false;
    scene.add(magnetoGroup);
  }

  function buildMoonsSwarm() {
    swarmGroup = new THREE.Group();
    var count = 115;
    var pos = new Float32Array(count * 3);
    var col = new Float32Array(count * 3);
    moonsSwarmBase = [];
    moonsSwarmOrbits = [];
    moonsGalMarkers = [];

    for (var i = 0; i < count; i++) {
      var kind = i < 4 ? 'gal' : (i < 8 ? 'inner' : 'outer');
      var r = kind === 'gal' ? (14.5 + i * 3.8) : (kind === 'inner' ? (11.2 + (i - 4) * 0.65) : (29 + Math.random() * 28));
      var speed = kind === 'gal' ? (0.45 - i * 0.08) : (kind === 'inner' ? 0.72 : (Math.random() < 0.72 ? -1 : 1) * (0.08 + Math.random() * 0.14));
      var inc = kind === 'outer' ? (Math.random() - 0.5) * 0.55 : (Math.random() - 0.5) * 0.04;
      moonsSwarmBase.push({ kind: kind, r: r, speed: speed, angle: Math.random() * Math.PI * 2, inc: inc });

      var c = kind === 'gal' ? new THREE.Color(0xFF9F5A) : (kind === 'inner' ? new THREE.Color(0x7AD0FF) : new THREE.Color(0xF5F2EA));
      col[i * 3] = c.r; col[i * 3 + 1] = c.g; col[i * 3 + 2] = c.b;
    }

    var geo = new THREE.BufferGeometry();
    geo.setAttribute('position', new THREE.BufferAttribute(pos, 3));
    geo.setAttribute('color', new THREE.BufferAttribute(col, 3));
    var tex = makeGlowTexture('rgba(255,255,255,1)', 'rgba(205,228,255,0.52)');
    moonsSwarmPoints = new THREE.Points(geo, new THREE.PointsMaterial({
      size: 3.6, map: tex, vertexColors: true, transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    swarmGroup.add(moonsSwarmPoints);

    var galTex = makeGlowTexture('rgba(255,215,155,1)', 'rgba(255,135,55,0.45)');
    for (var gm = 0; gm < 4; gm++) {
      var sp = new THREE.Sprite(new THREE.SpriteMaterial({
        map: galTex, transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
      }));
      sp.scale.set(2.8, 2.8, 1);
      swarmGroup.add(sp);
      moonsGalMarkers.push(sp);
    }

    for (var o = 0; o < 24; o++) {
      var isGal = o < 4;
      var isInn = o >= 4 && o < 8;
      var orad = isGal ? (14.5 + o * 3.8) : (isInn ? (11.2 + (o - 4) * 0.65) : (30 + (o - 8) * 1.8));
      var oinc = (!isGal && !isInn) ? ((o % 2 === 0 ? 1 : -1) * (0.14 + (o % 5) * 0.08)) : 0;
      var opts = [];
      for (var a = 0; a <= 72; a++) {
        var ang = (a / 72) * Math.PI * 2;
        opts.push(new THREE.Vector3(Math.cos(ang) * orad, Math.sin(ang) * orad * Math.sin(oinc), Math.sin(ang) * orad));
      }
      var oLine = new THREE.Line(
        new THREE.BufferGeometry().setFromPoints(opts),
        new THREE.LineBasicMaterial({
          color: isGal ? 0xFF9F5A : (isInn ? 0x7AD0FF : 0xB8C5D6),
          transparent: true, opacity: 0
        })
      );
      swarmGroup.add(oLine);
      moonsSwarmOrbits.push({ line: oLine, baseOp: isGal ? 0.45 : (isInn ? 0.30 : 0.16) });
    }

    swarmGroup.visible = false;
    scene.add(swarmGroup);
  }

  function buildGalileanMoons() {
    galileanGroup = new THREE.Group();
    var specs = [
      { id: 'io', tex: 'io', r: 1.05, dist: 16.5, speed: 0.52, color: 0xF5B041, angle: 0.4 },
      { id: 'europa', tex: 'europa', r: 0.92, dist: 22.0, speed: 0.26, color: 0x7EAEC9, angle: 1.35 },
      { id: 'ganymede', tex: 'ganymede', r: 1.48, dist: 29.0, speed: 0.13, color: 0xB8A4E3, angle: 2.3 },
      { id: 'callisto', tex: 'callisto', r: 1.32, dist: 38.0, speed: 0.056, color: 0xA8B5C4, angle: 3.6 }
    ];

    galileanMeshes = [];
    galileanOrbitLines = [];

    var MOON_SURF = {
      io: { rough: 0.78, bump: 0.035 },
      europa: { rough: 0.42, bump: 0.02 },
      ganymede: { rough: 0.86, bump: 0.04 },
      callisto: { rough: 0.92, bump: 0.05 }
    };

    for (var i = 0; i < specs.length; i++) {
      var sp = specs[i];
      var mSurf = MOON_SURF[sp.id] || { rough: 0.65, bump: 0.03 };
      var mTex = texCache[sp.tex] || null;
      var holder = new THREE.Group();
      var mesh = new THREE.Mesh(
        new THREE.SphereGeometry(sp.r, 40, 32),
        new THREE.MeshStandardMaterial({
          map: mTex,
          bumpMap: mTex,
          bumpScale: mSurf.bump,
          roughness: mSurf.rough,
          metalness: 0.0
        })
      );
      // Orient any spherical UV seam away from initial camera direction
      mesh.rotation.y = Math.PI * 0.65;
      holder.add(mesh);

      if (sp.id === 'europa') {
        europaCutawayGroup = new THREE.Group();
        var iceShell = new THREE.Mesh(
          new THREE.SphereGeometry(sp.r, 40, 32, Math.PI * 0.5, Math.PI * 1.5),
          new THREE.MeshStandardMaterial({
            map: texCache.europa || null,
            bumpMap: texCache.europa || null,
            bumpScale: 0.02,
            roughness: 0.42,
            metalness: 0.0,
            side: THREE.DoubleSide
          })
        );
        iceShell.castShadow = true;
        iceShell.receiveShadow = true;
        europaWedgeMesh = new THREE.Mesh(
          new THREE.SphereGeometry(sp.r * 1.005, 36, 28, 0, Math.PI * 0.5),
          new THREE.MeshStandardMaterial({
            map: texCache.europa || null,
            bumpMap: texCache.europa || null,
            bumpScale: 0.02,
            roughness: 0.42,
            metalness: 0.0,
            transparent: true,
            opacity: 1
          })
        );
        europaWedgeMesh.castShadow = true;
        // Real sealed radial slice caps on Europa cutaway (20km ice crust -> 100km ocean -> rocky core!)
        var euSliceTex = makeEuropaSliceTexture();
        var euSliceMat = new THREE.MeshStandardMaterial({
          map: euSliceTex, emissiveMap: euSliceTex, emissive: 0xFFFFFF, emissiveIntensity: 0.32,
          roughness: 0.55, side: THREE.DoubleSide
        });
        var euCapGeo = new THREE.CircleGeometry(sp.r, 40, -Math.PI / 2, Math.PI);
        var euCapA = new THREE.Mesh(euCapGeo, euSliceMat);
        euCapA.rotation.y = Math.PI;
        euCapA.receiveShadow = true;
        var euCapB = new THREE.Mesh(euCapGeo, euSliceMat);
        euCapB.rotation.y = -Math.PI / 2;
        euCapB.receiveShadow = true;

        europaCutawayGroup.add(iceShell, europaWedgeMesh, euCapA, euCapB);
        europaCutawayGroup.rotation.y = Math.PI * 0.65;
        europaCutawayGroup.visible = false;
        holder.add(europaCutawayGroup);
      }

      galileanGroup.add(holder);
      galileanMeshes.push({ spec: sp, holder: holder, mesh: mesh, angle: sp.angle });

      var pts = [];
      for (var a = 0; a <= 96; a++) {
        var ang = (a / 96) * Math.PI * 2;
        pts.push(new THREE.Vector3(Math.cos(ang) * sp.dist, 0, Math.sin(ang) * sp.dist));
      }
      var oLine = new THREE.Line(
        new THREE.BufferGeometry().setFromPoints(pts),
        new THREE.LineBasicMaterial({ color: sp.color, transparent: true, opacity: 0 })
      );
      galileanGroup.add(oLine);
      galileanOrbitLines.push(oLine);
    }

    laplaceLine = new THREE.Line(
      new THREE.BufferGeometry().setFromPoints([new THREE.Vector3(0, 0, 0), new THREE.Vector3(29, 0, 0)]),
      new THREE.LineBasicMaterial({ color: 0xFFD27A, transparent: true, opacity: 0 })
    );
    galileanGroup.add(laplaceLine);

    galileanGroup.visible = false;
    scene.add(galileanGroup);
  }

  function buildMissionsAndSL9() {
    missionsGroup = new THREE.Group();
    missionLines = [];
    var missions = (window.JUPITER_DATA && window.JUPITER_DATA.missions) || [];
    var probeTex = makeGlowTexture('rgba(255,255,255,1)', 'rgba(130,210,255,0.45)');

    for (var i = 0; i < missions.length; i++) {
      var m = missions[i];
      var pts = [];
      var rot = (i / missions.length) * Math.PI * 1.8;
      if (m.type === 'flyby') {
        for (var t = -1.2; t <= 1.2; t += 0.05) {
          var hx = 14 + t * t * 14;
          var hz = t * 24;
          pts.push(new THREE.Vector3(hx * Math.cos(rot) - hz * Math.sin(rot), t * 5, hx * Math.sin(rot) + hz * Math.cos(rot)));
        }
      } else {
        var rx = m.id === 'juno' ? 16 : 20 + (i % 3) * 4;
        var ry = m.id === 'juno' ? 21 : 15;
        // Tilt Juno's polar orbit off-center so no vertical line bisects Jupiter!
        var orbitTilt = m.id === 'juno' ? rot + 0.95 : rot;
        var zTilt = m.id === 'juno' ? 0.35 : 0;
        for (var a = 0; a <= 72; a++) {
          var ang = (a / 72) * Math.PI * 2;
          var px = Math.cos(ang) * rx;
          var py = Math.sin(ang) * ry;
          pts.push(new THREE.Vector3(
            px * Math.cos(orbitTilt) + py * zTilt,
            py * (m.id === 'juno' ? 0.90 : 0.35),
            px * Math.sin(orbitTilt)
          ));
        }
      }
      var geo = new THREE.BufferGeometry().setFromPoints(pts);
      geo.setDrawRange(0, 0);
      var line = new THREE.Line(geo, new THREE.LineBasicMaterial({
        color: m.type === 'enroute' ? 0x7EAEC9 : (m.id === 'juno' ? 0x5FA882 : 0xD47748),
        transparent: true, opacity: 0
      }));
      var probeSprite = new THREE.Sprite(new THREE.SpriteMaterial({
        map: probeTex, color: m.type === 'enroute' ? 0x9BE0FF : (m.id === 'juno' ? 0x80F0B0 : 0xFFB078),
        transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
      }));
      probeSprite.scale.set(1.5, 1.5, 1);
      missionsGroup.add(line, probeSprite);
      missionLines.push({ id: m.id, line: line, probe: probeSprite, pts: pts, type: m.type, stagger: i * 0.045 });
    }
    missionsGroup.visible = false;
    scene.add(missionsGroup);

    // Dramatic 3D Comet/Meteor Shield Interception Mini-Film (Slide 11 Tab 4)
    shieldMovieGroup = new THREE.Group();

    // Blue target Earth with clouds & glowing blue atmosphere ahead in space
    shieldEarthGroup = new THREE.Group();
    shieldEarthGroup.position.copy(EARTH_TARGET_POS);
    shEarthMat = applyOceanGlint(new THREE.MeshStandardMaterial({
      map: texCache.earth || null,
      emissive: 0x183A5C,
      emissiveIntensity: 0.28,
      roughness: 0.62,
      metalness: 0.0,
      transparent: true,
      opacity: 1.0
    }));
    shieldEarthMesh = new THREE.Mesh(new THREE.SphereGeometry(1.75, 40, 32), shEarthMat);
    shieldEarthClouds = new THREE.Mesh(
      new THREE.SphereGeometry(1.78, 40, 32),
      new THREE.MeshStandardMaterial({
        map: texCache.earthClouds || null,
        alphaMap: texCache.earthClouds || null,
        transparent: true,
        opacity: 0.85,
        depthWrite: false,
        roughness: 0.88
      })
    );
    var shAtmoMat = makeFresnelAtmoMaterial(0x5BC0FF, 3.0);
    shAtmoMat.opacity = 0.28;
    shieldEarthAtmo = new THREE.Mesh(
      new THREE.SphereGeometry(1.88, 32, 24),
      shAtmoMat
    );
    shieldEarthGroup.add(shieldEarthMesh, shieldEarthClouds, shieldEarthAtmo);
    shieldMovieGroup.add(shieldEarthGroup);

    // Red collision danger trajectory straight from Comet -> Earth (updated live ahead of comet)
    var dangerPts = [];
    for (var dp = 0; dp <= 64; dp++) {
      dangerPts.push(new THREE.Vector3().lerpVectors(COMET_START_POS, EARTH_TARGET_POS, dp / 64));
    }
    dangerPathLine = new THREE.Line(
      new THREE.BufferGeometry().setFromPoints(dangerPts),
      new THREE.LineBasicMaterial({ color: 0xFF5A4E, transparent: true, opacity: 0 })
    );
    shieldMovieGroup.add(dangerPathLine);

    // Single C2-continuous centripetal trajectory: deep space -> dead-straight at Earth -> gentle curve into Jupiter
    var pStr1 = new THREE.Vector3().lerpVectors(COMET_START_POS, EARTH_TARGET_POS, 0.24);
    var pStr2 = new THREE.Vector3().lerpVectors(COMET_START_POS, EARTH_TARGET_POS, 0.44);
    cometFullCurve = new THREE.CatmullRomCurve3([
      COMET_START_POS.clone(),
      pStr1,
      pStr2,
      new THREE.Vector3(-12.5, 3.0, 47.0),
      new THREE.Vector3(-5.8, -2.2, 26.5),
      IMPACT_PT.clone()
    ], false, 'centripetal', 0.5);

    var defPts = [];
    for (var df = 0; df <= 120; df++) {
      var sDef = 0.38 + (df / 120) * 0.62;
      defPts.push(cometFullCurve.getPointAt(sDef));
    }
    deflectPathLine = new THREE.Line(
      new THREE.BufferGeometry().setFromPoints(defPts),
      new THREE.LineBasicMaterial({ color: 0x8CE8FF, transparent: true, opacity: 0 })
    );
    shieldMovieGroup.add(deflectPathLine);

    // Craggy charred basalt meteor with glowing thermal fissures + volumetric plasma cone tail + sparks
    cometGroup = new THREE.Group();
    var rockGeo = new THREE.SphereGeometry(0.56, 28, 20);
    var rPos = rockGeo.attributes.position;
    for (var rv = 0; rv < rPos.count; rv++) {
      var rx = rPos.getX(rv), ry = rPos.getY(rv), rz = rPos.getZ(rv);
      var nNoise = 1.0
        + 0.19 * Math.sin(rx * 5.8 + ry * 4.4) * Math.cos(rz * 5.2 - rx * 3.1)
        + 0.09 * Math.cos(rx * 11.5 - ry * 9.2 + rz * 7.8)
        + 0.05 * Math.sin(ry * 19.0 + rz * 17.0);
      rPos.setXYZ(rv, rx * nNoise * 1.24, ry * nNoise * 0.88, rz * nNoise * 1.04);
    }
    rockGeo.computeVertexNormals();
    var cometAstTex = makeAsteroidTexture();
    cometRockMesh = new THREE.Mesh(rockGeo, new THREE.MeshStandardMaterial({
      map: cometAstTex,
      bumpMap: cometAstTex,
      bumpScale: 0.06,
      color: 0x7A5E50,
      emissive: 0xFF5A16,
      emissiveIntensity: 0.48,
      roughness: 0.88,
      metalness: 0.12
    }));
    cometComaSprite = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 245, 210, 1)', 'rgba(255, 130, 45, 0.62)'),
      transparent: true, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    cometComaSprite.scale.set(5.2, 5.2, 1);
    cometGroup.add(cometRockMesh, cometComaSprite);
    shieldMovieGroup.add(cometGroup);

    // Soft additive plasma wake sprites trailing smoothly behind the meteor (zero geometric cone edges!)
    cometTailSprites = [];
    var wakeGlowTex = makeGlowTexture('rgba(255, 240, 200, 0.85)', 'rgba(255, 130, 45, 0.35)');
    for (var ts = 0; ts < 18; ts++) {
      var tsFrac = ts / 17;
      var tsCol = ts < 10 ? 0xFFB85C : 0x8CD4FF;
      var tsMat = new THREE.SpriteMaterial({
        map: wakeGlowTex,
        color: tsCol,
        transparent: true,
        opacity: 0,
        blending: THREE.AdditiveBlending,
        depthWrite: false
      });
      var tsSp = new THREE.Sprite(tsMat);
      tsSp.frustumCulled = false;
      shieldMovieGroup.add(tsSp);
      cometTailSprites.push({ sprite: tsSp, mat: tsMat, frac: tsFrac });
    }

    // Live comet fiery-amber to ion-cyan particle tail (world-space, frustumCulled disabled!)
    var tailCount = 140;
    cometTailPos = new Float32Array(tailCount * 3);
    var tailCol = new Float32Array(tailCount * 3);
    for (var tc = 0; tc < tailCount; tc++) {
      var tf = tc / tailCount;
      tailCol[tc * 3] = 1.0 - tf * 0.35;
      tailCol[tc * 3 + 1] = 0.88 - tf * 0.25;
      tailCol[tc * 3 + 2] = 0.45 + tf * 0.50;
    }
    var tailGeo = new THREE.BufferGeometry();
    tailGeo.setAttribute('position', new THREE.BufferAttribute(cometTailPos, 3));
    tailGeo.setAttribute('color', new THREE.BufferAttribute(tailCol, 3));
    cometTailPoints = new THREE.Points(tailGeo, new THREE.PointsMaterial({
      size: 2.15,
      map: makeGlowTexture('rgba(255, 245, 220, 1)', 'rgba(255, 145, 50, 0.48)'),
      vertexColors: true, transparent: true, opacity: 0.95, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    cometTailPoints.frustumCulled = false;
    shieldMovieGroup.add(cometTailPoints);

    // Tidal disruption string-of-pearls fragments (soft glowing beads)
    cometSplitFrags = [];
    var fragGlowTex = makeGlowTexture('rgba(255, 245, 215, 1)', 'rgba(255, 125, 42, 0.48)');
    for (var sf = 0; sf < 9; sf++) {
      var fSp = new THREE.Sprite(new THREE.SpriteMaterial({
        map: fragGlowTex, color: 0xFFE0B2, transparent: true, opacity: 0,
        blending: THREE.AdditiveBlending, depthWrite: false
      }));
      var scF = 1.05 + (sf === 4 ? 0.42 : (sf % 3) * 0.18);
      fSp.scale.set(scF, scF, 1);
      shieldMovieGroup.add(fSp);
      cometSplitFrags.push({ sprite: fSp, lag: sf * 0.020 });
    }

    // 5-Layer Volumetric Atmospheric Explosion at IMPACT_PT (local +Z = surface normal)
    impactFxGroup = new THREE.Group();
    impactFxGroup.position.copy(IMPACT_PT);
    impactFxGroup.lookAt(IMPACT_PT.clone().multiplyScalar(2));

    impactCoreFlash = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 255, 248, 1)', 'rgba(255, 180, 75, 0.65)'),
      transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    impactCoreFlash.position.set(0, 0, 0.4);
    impactFxGroup.add(impactCoreFlash);

    var puffTex = makeFirePuffTexture();
    impactFireballs = [];
    for (var fb = 0; fb < 14; fb++) {
      var fAng = (fb / 14) * Math.PI * 2 + (fb % 2) * 0.3;
      var fRad = 0.25 + (fb % 4) * 0.34;
      var fbMat = new THREE.SpriteMaterial({
        map: puffTex, color: 0xFFAA44, transparent: true, opacity: 0,
        blending: THREE.AdditiveBlending, depthWrite: false
      });
      var fbSp = new THREE.Sprite(fbMat);
      impactFxGroup.add(fbSp);
      impactFireballs.push({
        sprite: fbSp,
        mat: fbMat,
        ox: Math.cos(fAng) * fRad,
        oy: Math.sin(fAng) * fRad,
        zSpeed: 1.8 + (fb % 5) * 0.52,
        radSpread: 0.45 + (fb % 3) * 0.32,
        baseSc: 1.45 + (fb % 4) * 0.38
      });
    }

    var debCount = 160;
    impactDebrisPos = new Float32Array(debCount * 3);
    impactDebrisSeeds = [];
    for (var db = 0; db < debCount; db++) {
      var da = Math.random() * Math.PI * 2;
      var spdR = 1.4 + Math.random() * 4.2;
      impactDebrisSeeds.push({
        vx: Math.cos(da) * spdR,
        vy: Math.sin(da) * spdR,
        vz: 2.2 + Math.random() * 4.8,
        grav: 3.6 + Math.random() * 1.4
      });
    }
    var debGeo = new THREE.BufferGeometry();
    debGeo.setAttribute('position', new THREE.BufferAttribute(impactDebrisPos, 3));
    impactDebrisPoints = new THREE.Points(debGeo, new THREE.PointsMaterial({
      size: 0.58,
      map: makeGlowTexture('rgba(255, 240, 175, 1)', 'rgba(255, 110, 30, 0.35)'),
      transparent: true, opacity: 0, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    impactDebrisPoints.frustumCulled = false;
    impactFxGroup.add(impactDebrisPoints);

    var waveTex = makeShockwaveTexture();
    impactWaves = [];
    for (var iw = 0; iw < 2; iw++) {
      var wMat = new THREE.MeshBasicMaterial({
        map: waveTex, color: 0xFF9A3C, transparent: true, opacity: 0, side: THREE.DoubleSide,
        blending: THREE.AdditiveBlending, depthWrite: false
      });
      var wMesh = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), wMat);
      wMesh.position.set(0, 0, 0.25 + iw * 0.08);
      impactFxGroup.add(wMesh);
      impactWaves.push({ mesh: wMesh, mat: wMat, startE: iw * 0.10, durE: 0.72, maxScale: iw === 0 ? 7.2 : 4.6 });
    }
    impactFxGroup.visible = false;
    shieldMovieGroup.add(impactFxGroup);

    shieldMovieGroup.visible = false;
    scene.add(shieldMovieGroup);
  }

  function buildIntroTextures() {
    function makeFallbackTex(w, h, drawFn) {
      var c = document.createElement('canvas');
      c.width = w; c.height = h;
      var g = c.getContext('2d');
      drawFn(g, w, h);
      var t = new THREE.CanvasTexture(c);
      t.encoding = THREE.sRGBEncoding;
      t.wrapS = THREE.RepeatWrapping;
      t.anisotropy = 4;
      return t;
    }

    ['mercury', 'venus', 'earth', 'mars', 'jupiter', 'saturn', 'uranus', 'neptune', 'sun'].forEach(function (k) {
      if (texCache[k]) {
        texCache[k].wrapS = THREE.RepeatWrapping;
        texCache[k].wrapT = THREE.ClampToEdgeWrapping;
        introTexMap[k] = texCache[k];
      }
    });

    if (!introTexMap.mercury) {
      introTexMap.mercury = makeFallbackTex(256, 128, function (g, w, h) {
        g.fillStyle = '#6E6D6A'; g.fillRect(0, 0, w, h);
      });
    }
    if (!introTexMap.venus) {
      introTexMap.venus = makeFallbackTex(256, 128, function (g, w, h) {
        g.fillStyle = '#D7A963'; g.fillRect(0, 0, w, h);
      });
    }
    if (!introTexMap.earth) introTexMap.earth = introTexMap.mercury;
    if (!introTexMap.jupiter) introTexMap.jupiter = introTexMap.venus;
    if (!introTexMap.mars) {
      introTexMap.mars = makeFallbackTex(256, 128, function (g, w, h) {
        g.fillStyle = '#B85A34'; g.fillRect(0, 0, w, h);
      });
    }
    if (!introTexMap.saturn) {
      introTexMap.saturn = makeFallbackTex(256, 128, function (g, w, h) {
        g.fillStyle = '#DEC89B'; g.fillRect(0, 0, w, h);
      });
    }
    if (!introTexMap.uranus) {
      introTexMap.uranus = makeFallbackTex(256, 128, function (g, w, h) {
        g.fillStyle = '#7AD5E2'; g.fillRect(0, 0, w, h);
      });
    }
    if (!introTexMap.neptune) {
      introTexMap.neptune = makeFallbackTex(256, 128, function (g, w, h) {
        g.fillStyle = '#2552CC'; g.fillRect(0, 0, w, h);
      });
    }

    if (texCache.saturnRing) {
      texCache.saturnRing.wrapS = THREE.ClampToEdgeWrapping;
      texCache.saturnRing.wrapT = THREE.ClampToEdgeWrapping;
      introSaturnRingTex = texCache.saturnRing;
    } else {
      introSaturnRingTex = makeFallbackTex(256, 32, function (g, w, h) {
        var gr = g.createLinearGradient(0, 0, w, 0);
        gr.addColorStop(0.00, 'rgba(185,165,130,0)');
        gr.addColorStop(0.45, 'rgba(240,225,192,0.9)');
        gr.addColorStop(0.57, 'rgba(20,18,16,0.08)');
        gr.addColorStop(0.75, 'rgba(218,198,162,0.75)');
        gr.addColorStop(1.00, 'rgba(185,165,130,0)');
        g.fillStyle = gr; g.fillRect(0, 0, w, h);
      });
      introSaturnRingTex.wrapS = THREE.ClampToEdgeWrapping;
    }

    introUranusRingTex = makeFallbackTex(256, 32, function (g, w, h) {
      g.clearRect(0, 0, w, h);
      var gr = g.createLinearGradient(0, 0, w, 0);
      gr.addColorStop(0.00, 'rgba(150,225,245,0)');
      gr.addColorStop(0.42, 'rgba(160,232,250,0.20)');
      gr.addColorStop(0.55, 'rgba(195,245,255,0.44)');
      gr.addColorStop(0.64, 'rgba(160,232,250,0.16)');
      gr.addColorStop(0.76, 'rgba(195,245,255,0.32)');
      gr.addColorStop(1.00, 'rgba(150,225,245,0)');
      g.fillStyle = gr;
      g.fillRect(0, 0, w, h);
    });
    introUranusRingTex.wrapS = THREE.ClampToEdgeWrapping;

    introNeptuneRingTex = makeFallbackTex(256, 32, function (g, w, h) {
      g.clearRect(0, 0, w, h);
      var gr = g.createLinearGradient(0, 0, w, 0);
      gr.addColorStop(0.00, 'rgba(165,220,255,0)');
      gr.addColorStop(0.32, 'rgba(175,228,255,0.22)');
      gr.addColorStop(0.50, 'rgba(205,240,255,0.42)');
      gr.addColorStop(0.68, 'rgba(175,228,255,0.20)');
      gr.addColorStop(1.00, 'rgba(165,220,255,0)');
      g.fillStyle = gr;
      g.fillRect(0, 0, w, h);
    });
    introNeptuneRingTex.wrapS = THREE.ClampToEdgeWrapping;

    introEmptyNightTex = makeFallbackTex(4, 4, function (g, w, h) {
      g.fillStyle = '#000000';
      g.fillRect(0, 0, w, h);
    });
  }

  function createIntroBacklitMaterial(mapTex, atmoVec3, bumpVal, sunPosArr, isEarthFlag, keepOpaque) {
    var sp = sunPosArr || [0.0, 0.0, -390.0];
    var cloudsTex = (texCache && texCache.earthClouds) ? texCache.earthClouds : mapTex;
    var nightTex = (texCache && texCache.earthNight) ? texCache.earthNight : (introEmptyNightTex || mapTex);
    if (cloudsTex) {
      cloudsTex.wrapS = THREE.RepeatWrapping;
      cloudsTex.wrapT = THREE.ClampToEdgeWrapping;
    }
    if (nightTex) {
      nightTex.wrapS = THREE.RepeatWrapping;
      nightTex.wrapT = THREE.ClampToEdgeWrapping;
    }
    return new THREE.ShaderMaterial({
      uniforms: {
        uMap: { value: mapTex },
        uClouds: { value: cloudsTex },
        uNightMap: { value: nightTex },
        uAtmo: { value: new THREE.Vector3(atmoVec3[0], atmoVec3[1], atmoVec3[2]) },
        uBump: { value: bumpVal !== undefined ? bumpVal : 0.45 },
        uSunPos: { value: new THREE.Vector3(sp[0], sp[1], sp[2]) },
        uIsEarth: { value: isEarthFlag ? 1.0 : 0.0 },
        uSpin: { value: 0.0 },
        uParadeRim: { value: 0.0 },
        uFade: { value: 1.0 }
      },
      vertexShader: [
        'varying vec2 vUv;',
        'varying vec3 vWorldPos;',
        'varying vec3 vNormalWorld;',
        'varying vec3 vViewDir;',
        'void main() {',
        '  vUv = uv;',
        '  vec4 wp = modelMatrix * vec4(position, 1.0);',
        '  vWorldPos = wp.xyz;',
        '  vNormalWorld = normalize(mat3(modelMatrix) * normal);',
        '  vViewDir = normalize(cameraPosition - wp.xyz);',
        '  gl_Position = projectionMatrix * viewMatrix * wp;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform sampler2D uMap;',
        'uniform sampler2D uClouds;',
        'uniform sampler2D uNightMap;',
        'uniform vec3 uAtmo;',
        'uniform float uBump;',
        'uniform vec3 uSunPos;',
        'uniform float uIsEarth;',
        'uniform float uSpin;',
        'uniform float uParadeRim;',
        'uniform float uFade;',
        'varying vec2 vUv;',
        'varying vec3 vWorldPos;',
        'varying vec3 vNormalWorld;',
        'varying vec3 vViewDir;',
        'float luma3(vec3 c) { return dot(c, vec3(0.299, 0.587, 0.114)); }',
        'void main() {',
        '  vec3 tex = texture2D(uMap, vUv).rgb;',
        '  float lR = luma3(texture2D(uMap, vUv + vec2(0.0014, 0.0)).rgb);',
        '  float lL = luma3(texture2D(uMap, vUv - vec2(0.0014, 0.0)).rgb);',
        '  float lU = luma3(texture2D(uMap, vUv + vec2(0.0, 0.0026)).rgb);',
        '  float lD = luma3(texture2D(uMap, vUv - vec2(0.0, 0.0026)).rgb);',
        '  vec3 n0 = normalize(vNormalWorld);',
        '  vec3 east = normalize(cross(vec3(0.0, 1.0, 0.0), n0) + vec3(0.0001, 0.0, 0.0));',
        '  vec3 north = cross(n0, east);',
        '  vec3 n = normalize(n0 - east * (lR - lL) * uBump * 0.52 - north * (lU - lD) * uBump * 0.52);',
        '  vec3 toSun = normalize(uSunPos - vWorldPos);',
        '  vec3 flySun = normalize(toSun + vec3(sign(vWorldPos.x + 0.001) * -0.18, 0.16, 0.44));',
        '  vec3 paradeSun = normalize(toSun + vec3(0.0, 0.10, 0.24));',
        '  vec3 sDir = normalize(mix(flySun, paradeSun, uParadeRim));',
        '  vec3 vDir = normalize(vViewDir);',
        '  float ndotl = dot(n, sDir);',
        '  float ndotv = clamp(dot(n, vDir), 0.0, 1.0);',
        '  float spec = 0.0;',
        '  vec3 nightGlow = vec3(0.0);',
        '  if (uIsEarth > 0.5) {',
        '    vec3 cl = texture2D(uClouds, vec2(fract(vUv.x + uSpin), vUv.y)).rgb;',
        '    float cOp = smoothstep(0.18, 0.74, luma3(cl)) * 0.85;',
        '    float ocean = smoothstep(0.02, 0.14, tex.b - tex.r) * (1.0 - cOp);',
        '    vec3 halfV = normalize(sDir + vDir);',
        '    spec = pow(max(dot(n, halfV), 0.0), 34.0) * ocean * smoothstep(0.0, 0.25, ndotl);',
        '    vec3 nTex = texture2D(uNightMap, vUv).rgb;',
        '    float nMask = smoothstep(0.06, -0.24, ndotl) * (1.0 - cOp * 0.72);',
        '    nightGlow = nTex * vec3(1.25, 0.88, 0.48) * nMask * 1.10;',
        '    tex = mix(tex, vec3(0.96, 0.98, 1.0), cOp);',
        '  }',
        '  float lit = mix(smoothstep(-0.18, 0.46, ndotl), smoothstep(-0.12, 0.42, ndotl), uParadeRim);',
        '  float limbDark = 0.54 + 0.46 * pow(ndotv, 0.42);',
        '  float termGlow = exp(-pow((ndotl - 0.04) * 4.0, 2.0));',
        '  float fres = pow(1.0 - ndotv, 3.0) * smoothstep(-0.28, 0.55, ndotl);',
        '  vec3 ambBase = mix(tex * vec3(0.11, 0.14, 0.22), tex * vec3(0.075, 0.095, 0.15), uParadeRim);',
        '  float dayGain = mix(1.14, 1.26, uParadeRim);',
        '  float rimGain = mix(0.55, 0.78, uParadeRim);',
        '  vec3 col = ambBase + tex * (dayGain * lit * limbDark) + vec3(1.0, 0.48, 0.16) * termGlow * 0.12 + uAtmo * fres * rimGain + vec3(0.85, 0.94, 1.0) * spec * 0.50 + nightGlow;',
        '  gl_FragColor = vec4(col * uFade, uFade);',
        '  #include <tonemapping_fragment>',
        '  #include <encodings_fragment>',
        '}'
      ].join('\n'),
      transparent: !keepOpaque
    });
  }

  function createIntroMontageMaterial() {
    var fallbackMap = texCache.earthClouds || texCache.earth || introTexMap.mercury;
    var nightMap = texCache.earthNight || introEmptyNightTex || fallbackMap;
    var satRingMap = introSaturnRingTex || fallbackMap;
    if (fallbackMap) {
      fallbackMap.wrapS = THREE.RepeatWrapping;
      fallbackMap.wrapT = THREE.ClampToEdgeWrapping;
    }
    if (nightMap) {
      nightMap.wrapS = THREE.RepeatWrapping;
      nightMap.wrapT = THREE.ClampToEdgeWrapping;
    }
    return new THREE.ShaderMaterial({
      uniforms: {
        uMapA: { value: null },
        uMapB: { value: null },
        uClouds: { value: fallbackMap },
        uNightMap: { value: nightMap },
        uSaturnRingMap: { value: satRingMap },
        uSunDirA: { value: new THREE.Vector3(0.76, 0.34, 0.55).normalize() },
        uSunDirB: { value: new THREE.Vector3(0.72, 0.16, 0.67).normalize() },
        uSpinA: { value: 0.0 },
        uSpinB: { value: 0.0 },
        uBumpA: { value: 0.65 },
        uBumpB: { value: 0.65 },
        uIsEarthA: { value: 0.0 },
        uIsEarthB: { value: 0.0 },
        uAtmoGainA: { value: 0.90 },
        uAtmoGainB: { value: 0.90 },
        uSpecGainA: { value: 0.55 },
        uSpecGainB: { value: 0.55 },
        uAmbA: { value: 0.015 },
        uAmbB: { value: 0.015 },
        uTermWarmthA: { value: 0.0 },
        uTermWarmthB: { value: 0.0 },
        uDetailMixA: { value: 0.0 },
        uDetailMixB: { value: 0.0 },
        uHasRingShadowA: { value: 0.0 },
        uHasRingShadowB: { value: 0.0 },
        uRingNormalA: { value: new THREE.Vector3(0, 1, 0) },
        uRingNormalB: { value: new THREE.Vector3(0, 1, 0) },
        uAtmoA: { value: new THREE.Vector3(0.9, 0.8, 0.6) },
        uAtmoB: { value: new THREE.Vector3(0.9, 0.8, 0.6) },
        uPlanetCenter: { value: new THREE.Vector3(0, -0.15, 0) },
        uPlanetRadius: { value: 4.10 },
        uSphereAlpha: { value: 1.0 },
        uShadowActive: { value: 0.0 },
        uShadowLead: { value: -2.0 },
        uShadowTrail: { value: -5.0 }
      },
      vertexShader: [
        'varying vec2 vUv;',
        'varying vec3 vWorldPos;',
        'varying vec3 vNormalWorld;',
        'varying vec3 vViewDir;',
        'void main() {',
        '  vUv = uv;',
        '  vec4 wp = modelMatrix * vec4(position, 1.0);',
        '  vWorldPos = wp.xyz;',
        '  vNormalWorld = normalize(mat3(modelMatrix) * normal);',
        '  vViewDir = normalize(cameraPosition - wp.xyz);',
        '  gl_Position = projectionMatrix * viewMatrix * wp;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform sampler2D uMapA;',
        'uniform sampler2D uMapB;',
        'uniform sampler2D uClouds;',
        'uniform sampler2D uNightMap;',
        'uniform sampler2D uSaturnRingMap;',
        'uniform vec3 uSunDirA;',
        'uniform vec3 uSunDirB;',
        'uniform float uSpinA;',
        'uniform float uSpinB;',
        'uniform float uBumpA;',
        'uniform float uBumpB;',
        'uniform float uIsEarthA;',
        'uniform float uIsEarthB;',
        'uniform float uAtmoGainA;',
        'uniform float uAtmoGainB;',
        'uniform float uSpecGainA;',
        'uniform float uSpecGainB;',
        'uniform float uAmbA;',
        'uniform float uAmbB;',
        'uniform float uTermWarmthA;',
        'uniform float uTermWarmthB;',
        'uniform float uDetailMixA;',
        'uniform float uDetailMixB;',
        'uniform float uHasRingShadowA;',
        'uniform float uHasRingShadowB;',
        'uniform vec3 uRingNormalA;',
        'uniform vec3 uRingNormalB;',
        'uniform vec3 uAtmoA;',
        'uniform vec3 uAtmoB;',
        'uniform vec3 uPlanetCenter;',
        'uniform float uPlanetRadius;',
        'uniform float uSphereAlpha;',
        'uniform float uShadowActive;',
        'uniform float uShadowLead;',
        'uniform float uShadowTrail;',
        'varying vec2 vUv;',
        'varying vec3 vWorldPos;',
        'varying vec3 vNormalWorld;',
        'varying vec3 vViewDir;',
        'float luma3(vec3 c) { return dot(c, vec3(0.299, 0.587, 0.114)); }',
        'float h21(vec2 p) { return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5453); }',
        'float vnoise(vec2 p) {',
        '  vec2 i = floor(p); vec2 f = fract(p); f = f * f * (3.0 - 2.0 * f);',
        '  return mix(mix(h21(i), h21(i + vec2(1.0, 0.0)), f.x), mix(h21(i + vec2(0.0, 1.0)), h21(i + vec2(1.0, 1.0)), f.x), f.y);',
        '}',
        'float fbm4(vec2 p) {',
        '  float s = 0.0; float a = 0.5;',
        '  for (int i = 0; i < 4; i++) { s += a * vnoise(p); p = p * 2.07 + vec2(7.3, 1.9); a *= 0.5; }',
        '  return s;',
        '}',
        'vec3 shadePlanet(sampler2D mapTex, vec3 sunDir, float spin, float bump, float isEarth, float atmoGain, float specGain, float amb, float termWarmth, float detailMix, float hasRingShadow, vec3 ringNormal, vec3 atmoCol, float eclipseMask) {',
        '  vec2 uvS = vec2(fract(vUv.x + spin), vUv.y);',
        '  vec3 texCol = texture2D(mapTex, uvS).rgb;',
        '  if (detailMix > 0.01) {',
        '    float bandJ = fbm4(vec2(uvS.x * 9.0, uvS.y * 46.0));',
        '    float streakJ = fbm4(vec2(uvS.x * 22.0 + bandJ * 1.4, uvS.y * 92.0));',
        '    float jetDelta = (bandJ - 0.5) * 0.24 + (streakJ - 0.5) * 0.16;',
        '    texCol *= clamp(1.0 + jetDelta * detailMix, 0.72, 1.32);',
        '  }',
        '  float lR = luma3(texture2D(mapTex, uvS + vec2(0.0012, 0.0)).rgb);',
        '  float lL = luma3(texture2D(mapTex, uvS - vec2(0.0012, 0.0)).rgb);',
        '  float lU = luma3(texture2D(mapTex, uvS + vec2(0.0, 0.0022)).rgb);',
        '  float lD = luma3(texture2D(mapTex, uvS - vec2(0.0, 0.0022)).rgb);',
        '  vec3 n0 = normalize(vNormalWorld);',
        '  vec3 east = normalize(cross(vec3(0.0, 1.0, 0.0), n0) + vec3(0.0001, 0.0, 0.0));',
        '  vec3 north = cross(n0, east);',
        '  vec3 n = normalize(n0 - east * (lR - lL) * bump * 0.65 - north * (lU - lD) * bump * 0.65);',
        '  vec3 sDir = normalize(sunDir);',
        '  vec3 vDir = normalize(vViewDir);',
        '  float ndotl = dot(n, sDir);',
        '  float ndotv = clamp(dot(n, vDir), 0.0, 1.0);',
        '  float cOp = 0.0;',
        '  float spec = 0.0;',
        '  vec3 cityLights = vec3(0.0);',
        '  if (isEarth > 0.5) {',
        '    vec3 cl = texture2D(uClouds, vec2(fract(vUv.x + spin * 1.35), vUv.y)).rgb;',
        '    cOp = smoothstep(0.14, 0.72, luma3(cl)) * 0.90;',
        '    float ocean = smoothstep(0.02, 0.14, texCol.b - texCol.r) * (1.0 - cOp);',
        '    vec3 nightTex = texture2D(uNightMap, uvS).rgb;',
        '    float eclipseNight = smoothstep(0.68, 0.12, eclipseMask);',
        '    float nightMask = max(smoothstep(0.06, -0.18, ndotl), eclipseNight * 0.92) * (1.0 - cOp * 0.68);',
        '    float cityUmbraCut = smoothstep(0.01, 0.14, eclipseMask);',
        '    cityLights = nightTex * vec3(1.45, 0.95, 0.42) * nightMask * 1.55 * cityUmbraCut;',
        '    vec3 halfV = normalize(sDir + vDir);',
        '    spec = pow(max(dot(n, halfV), 0.0), 34.0) * ocean * smoothstep(0.0, 0.25, ndotl) * specGain;',
        '    texCol = mix(texCol, vec3(0.96, 0.98, 1.0), cOp);',
        '  }',
        '  float ringShadow = 1.0;',
        '  if (hasRingShadow > 0.5) {',
        '    vec3 rn = normalize(ringNormal);',
        '    float denom = dot(sDir, rn);',
        '    if (abs(denom) > 0.002) {',
        '      float tHit = dot(uPlanetCenter - vWorldPos, rn) / denom;',
        '      if (tHit > 0.0) {',
        '        vec3 hitRel = (vWorldPos + sDir * tHit) - uPlanetCenter;',
        '        float dRing = length(hitRel) / max(0.001, uPlanetRadius);',
        '        if (dRing > 1.32 && dRing < 2.38) {',
        '          float rU = clamp((dRing - 1.32) / (2.38 - 1.32), 0.0, 1.0);',
        '          float rAlp = (',
        '            texture2D(uSaturnRingMap, vec2(clamp(rU - 0.024, 0.0, 1.0), 0.5)).a * 0.15 +',
        '            texture2D(uSaturnRingMap, vec2(clamp(rU - 0.012, 0.0, 1.0), 0.5)).a * 0.22 +',
        '            texture2D(uSaturnRingMap, vec2(rU, 0.5)).a * 0.26 +',
        '            texture2D(uSaturnRingMap, vec2(clamp(rU + 0.012, 0.0, 1.0), 0.5)).a * 0.22 +',
        '            texture2D(uSaturnRingMap, vec2(clamp(rU + 0.024, 0.0, 1.0), 0.5)).a * 0.15',
        '          );',
        '          float edgeFeather = smoothstep(1.32, 1.40, dRing) * (1.0 - smoothstep(2.30, 2.38, dRing));',
        '          ringShadow = 1.0 - rAlp * edgeFeather * 0.52 * smoothstep(0.0, 0.12, ndotl);',
        '        }',
        '      }',
        '    }',
        '  }',
        '  float lit = smoothstep(-0.05, 0.44, ndotl) * ringShadow;',
        '  float effLit = lit * eclipseMask;',
        '  float limbDark = 0.50 + 0.50 * pow(ndotv, 0.44);',
        '  float termGlow = exp(-pow((ndotl - 0.02) * 5.0, 2.0)) * ringShadow;',
        '  float fres = pow(1.0 - ndotv, 3.0) * smoothstep(-0.22, 0.52, ndotl);',
        '  float penEdge = smoothstep(0.02, 0.35, eclipseMask) * (1.0 - smoothstep(0.35, 0.92, eclipseMask));',
        '  vec3 penTint = mix(vec3(1.0, 0.48, 0.18), atmoCol, 0.55) * penEdge * 0.14 * max(0.25, lit);',
        '  float ambEff = amb * smoothstep(0.0, 0.55, eclipseMask);',
        '  float fresEff = fres * smoothstep(0.02, 0.65, eclipseMask);',
        '  vec3 richTex = mix(vec3(luma3(texCol)), texCol, 1.18);',
        '  return richTex * (ambEff + 0.98 * effLit * limbDark) + vec3(1.0, 0.44, 0.14) * termGlow * termWarmth * eclipseMask + atmoCol * fresEff * atmoGain + vec3(0.85, 0.94, 1.0) * spec * eclipseMask + penTint + cityLights;',
        '}',
        'void main() {',
        '  vec3 relP = (vWorldPos - uPlanetCenter) / max(0.001, uPlanetRadius);',
        '  vec3 sweepDir = normalize(vec3(0.95, -0.31, 0.0));',
        '  vec3 perpDir = normalize(vec3(0.31, 0.95, 0.0));',
        '  float pOff = dot(relP, perpDir);',
        '  float sCoord = dot(relP, sweepDir) + 0.16 * pOff * pOff;',
        '  vec3 col = vec3(0.0);',
        '  if (uShadowActive < 0.5) {',
        '    col = shadePlanet(uMapA, uSunDirA, uSpinA, uBumpA, uIsEarthA, uAtmoGainA, uSpecGainA, uAmbA, uTermWarmthA, uDetailMixA, uHasRingShadowA, uRingNormalA, uAtmoA, 1.0);',
        '  } else if (uShadowActive > 1.5) {',
        '    float maskA = smoothstep(uShadowLead - 0.30, uShadowLead + 0.30, sCoord);',
        '    if (maskA > 0.0005) {',
        '      col = shadePlanet(uMapA, uSunDirA, uSpinA, uBumpA, uIsEarthA, uAtmoGainA, uSpecGainA, uAmbA, uTermWarmthA, uDetailMixA, uHasRingShadowA, uRingNormalA, uAtmoA, maskA);',
        '    }',
        '  } else {',
        '    float maskA = smoothstep(uShadowLead - 0.30, uShadowLead + 0.30, sCoord);',
        '    float maskB = 1.0 - smoothstep(uShadowTrail - 0.30, uShadowTrail + 0.30, sCoord);',
        '    float midS = 0.5 * (uShadowLead + uShadowTrail);',
        '    if (sCoord > midS) {',
        '      if (maskA > 0.0005) {',
        '        col = shadePlanet(uMapA, uSunDirA, uSpinA, uBumpA, uIsEarthA, uAtmoGainA, uSpecGainA, uAmbA, uTermWarmthA, uDetailMixA, uHasRingShadowA, uRingNormalA, uAtmoA, maskA);',
        '      }',
        '    } else {',
        '      if (maskB > 0.0005) {',
        '        col = shadePlanet(uMapB, uSunDirB, uSpinB, uBumpB, uIsEarthB, uAtmoGainB, uSpecGainB, uAmbB, uTermWarmthB, uDetailMixB, uHasRingShadowB, uRingNormalB, uAtmoB, maskB);',
        '      }',
        '    }',
        '  }',
        '  gl_FragColor = vec4(col, uSphereAlpha);',
        '  #include <tonemapping_fragment>',
        '  #include <encodings_fragment>',
        '}'
      ].join('\n'),
      transparent: true,
      depthWrite: true
    });
  }

  function createIntroRingMaterial(innerR, outerR, isSaturn) {
    return new THREE.ShaderMaterial({
      uniforms: {
        uMap: { value: null },
        uPlanetCenter: { value: new THREE.Vector3(0.0, -0.45, 0.0) },
        uPlanetRadius: { value: 4.3 },
        uSunDir: { value: new THREE.Vector3(0.0, 0.14, 1.0).normalize() },
        uGate: { value: 1.0 },
        uInnerR: { value: innerR !== undefined ? innerR : 1.32 },
        uOuterR: { value: outerR !== undefined ? outerR : 2.45 },
        uIsSaturn: { value: isSaturn !== undefined ? isSaturn : 1.0 },
        uShadowMode: { value: 0.0 },
        uShadowLead: { value: -2.0 },
        uShadowTrail: { value: -4.0 },
        uRingReveal: { value: 1.0 },
        uRingPhaseOffset: { value: 0.25 }
      },
      vertexShader: [
        'varying vec3 vLocalPos;',
        'varying vec3 vWorldPos;',
        'void main() {',
        '  vLocalPos = position;',
        '  vec4 wp = modelMatrix * vec4(position, 1.0);',
        '  vWorldPos = wp.xyz;',
        '  gl_Position = projectionMatrix * viewMatrix * wp;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform sampler2D uMap;',
        'uniform vec3 uPlanetCenter;',
        'uniform float uPlanetRadius;',
        'uniform vec3 uSunDir;',
        'uniform float uGate;',
        'uniform float uInnerR;',
        'uniform float uOuterR;',
        'uniform float uIsSaturn;',
        'uniform float uShadowMode;',
        'uniform float uShadowLead;',
        'uniform float uShadowTrail;',
        'uniform float uRingReveal;',
        'uniform float uRingPhaseOffset;',
        'varying vec3 vLocalPos;',
        'varying vec3 vWorldPos;',
        'void main() {',
        '  float rNorm = clamp((length(vLocalPos.xy) - uInnerR) / (uOuterR - uInnerR), 0.0, 1.0);',
        '  vec4 tex = texture2D(uMap, vec2(rNorm, 0.5));',
        '  float ringlets = 0.82 + 0.12 * sin(rNorm * 165.0) + 0.08 * cos(rNorm * 310.0);',
        '  vec3 ringTint = uIsSaturn > 0.5 ? vec3(1.24, 1.08, 0.86) * ringlets : vec3(0.76, 0.94, 1.05);',
        '  vec3 sN = normalize(uSunDir);',
        '  vec3 rel = vWorldPos - uPlanetCenter;',
        '  float proj = dot(rel, sN);',
        '  vec3 perp = rel - sN * proj;',
        '  float planetShadow = (proj < 0.0) ? smoothstep(uPlanetRadius * 0.92, uPlanetRadius * 1.08, length(perp)) : 1.0;',
        '  float rLit = 0.14 * uGate + 1.26 * smoothstep(-0.42, 0.42, dot(normalize(rel + vec3(0.0001)), sN)) * (0.05 + 0.95 * planetShadow);',
        '  float swMask = 1.0;',
        '  if (uShadowMode > 0.5) {',
        '    vec3 relR = rel / max(0.001, uPlanetRadius);',
        '    vec3 sweepDir = normalize(vec3(0.95, -0.31, 0.0));',
        '    vec3 perpDir = normalize(vec3(0.31, 0.95, 0.0));',
        '    float rawS = dot(relR, sweepDir);',
        '    float cS = clamp(rawS, -1.0, 1.0) + (rawS - clamp(rawS, -1.0, 1.0)) * 0.25;',
        '    float pOff = clamp(dot(relR, perpDir), -1.2, 1.2);',
        '    float sCoordR = cS + 0.16 * pOff * pOff;',
        '    if (uShadowMode < 1.5) {',
        '      swMask = smoothstep(uShadowLead - 0.30, uShadowLead + 0.30, sCoordR);',
        '    } else {',
        '      swMask = 1.0 - smoothstep(uShadowTrail - 0.30, uShadowTrail + 0.30, sCoordR);',
        '    }',
        '  }',
        '  float revMask = 1.0;',
        '  float tipGlow = 0.0;',
        '  if (uRingReveal < 0.999) {',
        '    float ang = fract((atan(vLocalPos.y, vLocalPos.x) / 6.2831853) + uRingPhaseOffset);',
        '    float head = uRingReveal * 1.18;',
        '    float headMask = 1.0 - smoothstep(head - 0.18, head, ang);',
        '    float tailJoin = mix(smoothstep(0.0, 0.08, ang), 1.0, smoothstep(0.95, 1.16, head));',
        '    revMask = headMask * tailJoin;',
        '    float activeTip = smoothstep(0.02, 0.14, uRingReveal) * (1.0 - smoothstep(0.86, 1.0, uRingReveal));',
        '    tipGlow = smoothstep(head - 0.22, head - 0.06, ang) * (1.0 - smoothstep(head - 0.06, head, ang)) * activeTip;',
        '  }',
        '  vec3 col = (tex.rgb * ringTint * rLit + ringTint * tipGlow * 1.15) * uGate * swMask * revMask;',
        '  gl_FragColor = vec4(col, clamp(tex.a + tipGlow * 0.35, 0.0, 1.0) * uGate * swMask * revMask);',
        '  #include <tonemapping_fragment>',
        '  #include <encodings_fragment>',
        '}'
      ].join('\n'),
      transparent: true,
      side: THREE.DoubleSide,
      depthTest: true,
      depthWrite: false
    });
  }

  function addAtmoShell(parentGroup, radius, atmoRgb, intensity) {
    var shellMat = new THREE.ShaderMaterial({
      uniforms: {
        uColor: { value: new THREE.Color(atmoRgb[0], atmoRgb[1], atmoRgb[2]) },
        uIntensity: { value: intensity || 0.55 }
      },
      vertexShader: [
        'varying vec3 vNormalW;',
        'varying vec3 vViewW;',
        'void main() {',
        '  vec4 wp = modelMatrix * vec4(position, 1.0);',
        '  vNormalW = normalize(mat3(modelMatrix) * normal);',
        '  vViewW = normalize(cameraPosition - wp.xyz);',
        '  gl_Position = projectionMatrix * viewMatrix * wp;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform vec3 uColor;',
        'uniform float uIntensity;',
        'varying vec3 vNormalW;',
        'varying vec3 vViewW;',
        'void main() {',
        '  float d = max(0.0, dot(-vNormalW, vViewW));',
        '  float rim = pow(clamp(1.0 - d, 0.0, 1.0), 3.1) * smoothstep(0.0, 0.45, d);',
        '  gl_FragColor = vec4(uColor * rim * uIntensity, rim * uIntensity);',
        '}'
      ].join('\n'),
      transparent: true,
      blending: THREE.AdditiveBlending,
      side: THREE.BackSide,
      depthWrite: false
    });
    var shellMesh = new THREE.Mesh(new THREE.SphereGeometry(radius * 1.045, 36, 24), shellMat);
    parentGroup.add(shellMesh);
    return shellMesh;
  }

  function ensureSolarIntroBuilt() {
    if (solarIntroGroup) return;
    buildSolarIntro();
    disableFogOnSubtree(solarIntroGroup);
  }

  function buildSolarIntro() {
    buildIntroTextures();
    solarIntroGroup = new THREE.Group();
    introFlyRingMats = [];
    introParadeRingMats = [];
    introParadePlanets = [];
    introParadeArcs = [];
    introParadeAtmoMats = [];
    introFlyAtmoMats = [];

    var sphSegW = cinemaMode ? 96 : 48;
    var sphSegH = cinemaMode ? 64 : 36;
    var ringSeg = cinemaMode ? 144 : 96;

    // Sharp pinpoint circular Airy-disk cinema starfield (no squares!)
    var sfCount = cinemaMode ? 3800 : 1800;
    var sfPos = new Float32Array(sfCount * 3);
    var sfCol = new Float32Array(sfCount * 3);
    var sfSize = new Float32Array(sfCount);
    var starCols = [
      [0.72, 0.84, 1.00], [0.94, 0.96, 1.00], [1.00, 0.96, 0.88], [1.00, 0.84, 0.66], [0.80, 0.90, 1.00]
    ];
    for (var sfi = 0; sfi < sfCount; sfi++) {
      var u0 = ((Math.sin(sfi * 12.9898 + 1.2) * 43758.5453) % 1 + 1) % 1;
      var u1 = ((Math.sin(sfi * 78.233 + 3.4) * 29143.1731) % 1 + 1) % 1;
      var u2 = ((Math.sin(sfi * 45.164 + 7.1) * 19421.8123) % 1 + 1) % 1;
      var sr = 550.0 + u2 * 350.0;
      var sth = u0 * Math.PI * 2.0;
      var sph = Math.acos(2.0 * u1 - 1.0);
      sfPos[sfi * 3] = sr * Math.sin(sph) * Math.cos(sth);
      sfPos[sfi * 3 + 1] = sr * Math.cos(sph);
      sfPos[sfi * 3 + 2] = sr * Math.sin(sph) * Math.sin(sth);
      var scPal = starCols[sfi % starCols.length];
      var sBr = 0.45 + 0.55 * u2;
      sfCol[sfi * 3] = scPal[0] * sBr;
      sfCol[sfi * 3 + 1] = scPal[1] * sBr;
      sfCol[sfi * 3 + 2] = scPal[2] * sBr;
      sfSize[sfi] = 1.1 + Math.pow(u2, 3.8) * 3.4;
    }
    var sfGeo = new THREE.BufferGeometry();
    sfGeo.setAttribute('position', new THREE.BufferAttribute(sfPos, 3));
    sfGeo.setAttribute('color', new THREE.BufferAttribute(sfCol, 3));
    sfGeo.setAttribute('aSize', new THREE.BufferAttribute(sfSize, 1));
    var sfMat = new THREE.ShaderMaterial({
      uniforms: {
        uScale: { value: cinemaMode ? 1450.0 : 1120.0 },
        uOpacity: { value: 1.0 }
      },
      vertexShader: [
        'attribute float aSize;',
        'attribute vec3 color;',
        'varying vec3 vColor;',
        'uniform float uScale;',
        'void main() {',
        '  vColor = color;',
        '  vec4 mvPosition = modelViewMatrix * vec4(position, 1.0);',
        '  gl_PointSize = clamp(aSize * (uScale / max(1.0, -mvPosition.z)), 2.2, 5.8);',
        '  gl_Position = projectionMatrix * mvPosition;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform float uOpacity;',
        'varying vec3 vColor;',
        'void main() {',
        '  vec2 d = (gl_PointCoord - 0.5) * 2.0;',
        '  float r2 = dot(d, d);',
        '  if (r2 > 1.0) discard;',
        '  float g1 = exp(-r2 * 7.2);',
        '  float g2 = exp(-r2 * 2.4) * 0.22;',
        '  float edge = smoothstep(1.0, 0.20, r2);',
        '  float a = (g1 + g2) * edge * 0.88 * uOpacity;',
        '  gl_FragColor = vec4(vColor * (0.80 + g1 * 0.35), a);',
        '}'
      ].join('\n'),
      transparent: true, blending: THREE.AdditiveBlending, depthWrite: false
    });
    introStarfield = new THREE.Points(sfGeo, sfMat);
    introStarfield.renderOrder = 0;
    solarIntroGroup.add(introStarfield);

    // Act 1: Level Majestic Deep-Space Solar System fly-in toward fiery SDO Sun at (0, 0, -390)
    introFlyGroup = new THREE.Group();
    introSunGroup = new THREE.Group();
    introSunGroup.position.set(0, 0, -390);
    introSunShaderMat = createSunShaderMaterial(introTexMap.sun || makeSunTexture());
    var introSunMesh = new THREE.Mesh(new THREE.SphereGeometry(24.0, sphSegW, sphSegH), introSunShaderMat);
    var introSunInnerGlow = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 225, 165, 0.72)', 'rgba(255, 130, 38, 0.24)'),
      transparent: true, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    introSunInnerGlow.scale.set(66, 66, 1);
    introSunRaysMesh = new THREE.Mesh(
      new THREE.PlaneGeometry(130, 130),
      new THREE.MeshBasicMaterial({
        map: makeSolarRaysTexture(), transparent: true, opacity: 0.30,
        blending: THREE.AdditiveBlending, depthWrite: false, side: THREE.DoubleSide
      })
    );
    var introSunCorona = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 190, 95, 0.65)', 'rgba(220, 75, 15, 0.18)'),
      transparent: true, blending: THREE.AdditiveBlending, depthWrite: false
    }));
    introSunCorona.scale.set(96, 96, 1);
    var introSunFlare = new THREE.Sprite(new THREE.SpriteMaterial({
      map: makeAnamorphicFlareTexture(), transparent: true, opacity: 0.22,
      blending: THREE.AdditiveBlending, depthWrite: false
    }));
    introSunFlare.scale.set(140, 9, 1);
    introSunGroup.add(introSunMesh, introSunInnerGlow, introSunRaysMesh, introSunCorona, introSunFlare);
    introFlyGroup.add(introSunGroup);

    var introBeltLight = new THREE.PointLight(0xFFD9A6, 2.3, 620, 0.28);
    introBeltLight.position.set(0, 0, -390);
    var introFillLight = new THREE.PointLight(0x8FB4E8, 0.85, 480, 0.4);
    introFillLight.position.set(0, 18, 40);
    introFlyGroup.add(introBeltLight, introFillLight);

    function addFlyPlanet(key, r, pos, atmo, bumpVal, ringTex, ringRot, isSat, isEarth) {
      var g = new THREE.Group();
      g.position.set(pos[0], pos[1], pos[2]);
      var sp = new THREE.Mesh(
        new THREE.SphereGeometry(r, sphSegW, sphSegH),
        createIntroBacklitMaterial(introTexMap[key], atmo, bumpVal, [0, 0, -390], isEarth, true)
      );
      g.add(sp);
      if (key !== 'mercury') {
        var am = addAtmoShell(g, r, atmo, isEarth ? 0.82 : 0.48);
        introFlyAtmoMats.push(am.material);
      }
      if (ringTex) {
        var rIn = isSat ? 1.32 : 1.52;
        var rOut = isSat ? 2.38 : 1.88;
        var rMat = createIntroRingMaterial(rIn, rOut, isSat ? 1.0 : 0.0);
        rMat.uniforms.uMap.value = ringTex;
        rMat.uniforms.uPlanetCenter.value.set(pos[0], pos[1], pos[2]);
        rMat.uniforms.uPlanetRadius.value = r;
        rMat.uniforms.uSunDir.value.set(-pos[0], -pos[1], -390 - pos[2]).normalize().add(new THREE.Vector3(0, 0.14, 0.40)).normalize();
        rMat.uniforms.uGate.value = 1.0;
        var rm = new THREE.Mesh(new THREE.RingGeometry(rIn, rOut, ringSeg, 1), rMat);
        rm.scale.setScalar(r);
        rm.rotation.set(ringRot[0], ringRot[1], ringRot[2]);
        g.add(rm);
        introFlyRingMats.push(rMat);
      }
      introFlyGroup.add(g);
      return g;
    }

    // Well-spaced logarithmic layout along deep-space corridor (zero clumping, zero Mercury fly-through!)
    addFlyPlanet('neptune', 5.2, [-24.0,  6.0,  235], [0.28, 0.54, 1.00], 0.25);
    addFlyPlanet('uranus',  4.6, [ 26.0, -7.0,  175], [0.55, 0.88, 0.96], 0.18, introUranusRingTex, [0.42, 0.10, 1.35], false);
    addFlyPlanet('saturn',  7.8, [-22.0,-10.0,  102], [0.92, 0.80, 0.56], 0.22, introSaturnRingTex, [-1.18, 0.10, -0.32], true);
    addFlyPlanet('jupiter',14.8, [ 30.0,  9.0,   18], [0.95, 0.68, 0.38], 0.40);
    addFlyPlanet('mars',    4.2, [-20.0,  5.0, -155], [0.92, 0.42, 0.24], 0.80);
    addFlyPlanet('earth',   4.8, [ 19.0, -5.5, -205], [0.32, 0.68, 1.00], 0.42, null, null, false, true);
    addFlyPlanet('venus',   4.5, [-18.0, -4.5, -248], [0.96, 0.78, 0.44], 0.26);
    addFlyPlanet('mercury', 2.5, [ 17.0,  4.0, -288], [0.75, 0.72, 0.66], 0.90);

    // Organic 3D Curved Orbital Torus Asteroid Belt concentric with Sun (0, 0, -390), crossing z ~ -80 (between Jupiter & Mars)
    introAsteroidGroup = new THREE.Group();
    introAsteroidGroup.position.set(0, 0, -390);
    introAsteroidGroup.rotation.set(0.18, 0.0, 0.42);

    var rockBase = new THREE.IcosahedronGeometry(0.45, cinemaMode ? 2 : 1);
    var rbPos = rockBase.attributes.position;
    for (var rv = 0; rv < rbPos.count; rv++) {
      var bx = rbPos.getX(rv), by = rbPos.getY(rv), bz = rbPos.getZ(rv);
      var bNoise = 1.0 + 0.22 * Math.sin(bx * 6.4 + by * 5.1) * Math.cos(bz * 5.9 - bx * 3.7) + 0.10 * Math.cos(by * 11.2 + bz * 9.3);
      rbPos.setXYZ(rv, bx * bNoise, by * bNoise * 0.84, bz * bNoise * 0.96);
    }
    rockBase.computeVertexNormals();

    var rockMat = new THREE.MeshStandardMaterial({ color: 0xFFFFFF, roughness: 0.86, metalness: 0.14 });
    var rockCount = cinemaMode ? 1500 : 500;
    var rockInst = new THREE.InstancedMesh(rockBase, rockMat, rockCount);
    var dummy = new THREE.Object3D();
    var rockTint = new THREE.Color();
    var dustCount = cinemaMode ? 2200 : 800;
    var beltDustPos = new Float32Array(dustCount * 3);
    var eulerBelt = new THREE.Euler(0.18, 0.0, 0.42);
    var tmpBeltVec = new THREE.Vector3();

    function hash01(idx, salt) {
      var x = Math.sin(idx * salt + salt * 0.73) * 43758.5453;
      return x - Math.floor(x);
    }

    for (var ai = 0; ai < rockCount; ai++) {
      var uTh = hash01(ai, 12.9898);
      var theta = ai < Math.floor(rockCount * 0.65) ? (uTh - 0.5) * 1.50 : uTh * Math.PI * 2;
      var gRad = (hash01(ai, 23.17) + hash01(ai, 41.53) + hash01(ai, 67.89) - 1.5);
      var gVert = (hash01(ai, 31.41) + hash01(ai, 53.77) + hash01(ai, 89.19) - 1.5);
      var rOrb = 310.0 + gRad * 38.0;
      var ax = Math.sin(theta) * rOrb;
      var az = Math.cos(theta) * rOrb;
      var ay = gVert * 16.0;

      // Wide central clearance corridor so camera glides smoothly without hitting boulders
      tmpBeltVec.set(ax, ay, az).applyEuler(eulerBelt);
      var distAxis = Math.hypot(tmpBeltVec.x, tmpBeltVec.y);
      var zWorld = -390.0 + tmpBeltVec.z;
      if (distAxis < 16.0 && zWorld > -135.0 && zWorld < -25.0) {
        ax += (ax >= 0 ? 18.0 : -18.0);
        ay += (ay >= 0 ? 14.0 : -14.0);
      }

      dummy.position.set(ax, ay, az);
      dummy.rotation.set(hash01(ai, 17.3) * 6.28, hash01(ai, 29.9) * 6.28, hash01(ai, 71.1) * 6.28);
      var sc = 0.24 + Math.pow(hash01(ai, 97.7), 3.0) * 3.1;
      dummy.scale.set(sc * 1.30, sc * 0.78, sc * 0.95);
      dummy.updateMatrix();
      rockInst.setMatrixAt(ai, dummy.matrix);

      var rShade = hash01(ai, 141.3);
      if (rShade < 0.35) rockTint.setHex(0x2E2824);
      else if (rShade < 0.75) rockTint.setHex(0x4F443B);
      else rockTint.setHex(0x6E6053);
      rockInst.setColorAt(ai, rockTint);
    }
    rockInst.instanceMatrix.needsUpdate = true;
    if (rockInst.instanceColor) rockInst.instanceColor.needsUpdate = true;
    introAsteroidGroup.add(rockInst);

    for (var di = 0; di < dustCount; di++) {
      var dTh = di < Math.floor(dustCount * 0.65) ? (hash01(di, 14.37) - 0.5) * 1.65 : hash01(di, 14.37) * Math.PI * 2;
      var dgR = (hash01(di, 27.91) + hash01(di, 49.13) + hash01(di, 73.61) - 1.5);
      var dgY = (hash01(di, 35.83) + hash01(di, 61.29) + hash01(di, 93.47) - 1.5);
      var drOrb = 310.0 + dgR * 44.0;
      beltDustPos[di * 3] = Math.sin(dTh) * drOrb;
      beltDustPos[di * 3 + 1] = dgY * 18.0;
      beltDustPos[di * 3 + 2] = Math.cos(dTh) * drOrb;
    }
    var beltDustGeo = new THREE.BufferGeometry();
    beltDustGeo.setAttribute('position', new THREE.BufferAttribute(beltDustPos, 3));
    var beltDustPoints = new THREE.Points(beltDustGeo, new THREE.PointsMaterial({
      size: 0.76,
      color: 0xD4C0A5,
      map: makeGlowTexture('rgba(255,235,205,0.80)', 'rgba(200,175,140,0.18)'),
      transparent: true,
      opacity: 0.34,
      blending: THREE.AdditiveBlending,
      depthWrite: false
    }));
    introAsteroidGroup.add(beltDustPoints);
    introFlyGroup.add(introAsteroidGroup);

    // Subtle deep-space micro-dust bokeh specks
    var sdCount = cinemaMode ? 240 : 100;
    var sdPos = new Float32Array(sdCount * 3);
    for (var sdi = 0; sdi < sdCount; sdi++) {
      var sAng = hash01(sdi, 19.7) * Math.PI * 2;
      var sRad = 12.0 + hash01(sdi, 43.3) * 36.0;
      sdPos[sdi * 3] = Math.cos(sAng) * sRad;
      sdPos[sdi * 3 + 1] = Math.sin(sAng) * sRad * 0.7;
      sdPos[sdi * 3 + 2] = -300.0 + hash01(sdi, 83.9) * 620.0;
    }
    var sdGeo = new THREE.BufferGeometry();
    sdGeo.setAttribute('position', new THREE.BufferAttribute(sdPos, 3));
    introSpeedDust = new THREE.Points(sdGeo, new THREE.PointsMaterial({
      size: 0.34,
      color: 0xDCEAFF,
      map: makePinpointStarTexture(),
      transparent: true,
      opacity: 0.30,
      blending: THREE.AdditiveBlending,
      depthWrite: false
    }));
    introFlyGroup.add(introSpeedDust);

    solarIntroGroup.add(introFlyGroup);

    // Act 2: Dramatic Unique Close-up Planet Showcase (NO warp lines!)
    introMontageGroup = new THREE.Group();
    introMontageMat = createIntroMontageMaterial();
    introMontageMesh = new THREE.Mesh(new THREE.SphereGeometry(1.0, sphSegW, sphSegH), introMontageMat);

    introMontageAtmoMat = new THREE.ShaderMaterial({
      uniforms: {
        uColor: { value: new THREE.Color(0.3, 0.7, 1.0) },
        uColorB: { value: new THREE.Color(0.3, 0.7, 1.0) },
        uIntensity: { value: 0.9 },
        uIntensityB: { value: 0.9 },
        uSunDir: { value: new THREE.Vector3(1.0, 0.0, 0.0) },
        uSunDirB: { value: new THREE.Vector3(1.0, 0.0, 0.0) },
        uPlanetCenter: { value: new THREE.Vector3(0.0, -0.15, 0.0) },
        uPlanetRadius: { value: 4.10 },
        uShadowActive: { value: 0.0 },
        uShadowLead: { value: -2.0 },
        uShadowTrail: { value: -5.0 }
      },
      vertexShader: [
        'varying vec3 vNormalW;',
        'varying vec3 vViewW;',
        'varying vec3 vWorldPos;',
        'void main() {',
        '  vec4 wp = modelMatrix * vec4(position, 1.0);',
        '  vWorldPos = wp.xyz;',
        '  vNormalW = normalize(mat3(modelMatrix) * normal);',
        '  vViewW = normalize(cameraPosition - wp.xyz);',
        '  gl_Position = projectionMatrix * viewMatrix * wp;',
        '}'
      ].join('\n'),
      fragmentShader: [
        'uniform vec3 uColor;',
        'uniform vec3 uColorB;',
        'uniform float uIntensity;',
        'uniform float uIntensityB;',
        'uniform vec3 uSunDir;',
        'uniform vec3 uSunDirB;',
        'uniform vec3 uPlanetCenter;',
        'uniform float uPlanetRadius;',
        'uniform float uShadowActive;',
        'uniform float uShadowLead;',
        'uniform float uShadowTrail;',
        'varying vec3 vNormalW;',
        'varying vec3 vViewW;',
        'varying vec3 vWorldPos;',
        'void main() {',
        '  float d = max(0.0, dot(-vNormalW, vViewW));',
        '  float baseRim = pow(clamp(1.0 - d, 0.0, 1.0), 3.4) * smoothstep(0.0, 0.52, d);',
        '  vec3 relP = (vWorldPos - uPlanetCenter) / max(0.001, uPlanetRadius);',
        '  vec3 sweepDir = normalize(vec3(0.95, -0.31, 0.0));',
        '  vec3 perpDir = normalize(vec3(0.31, 0.95, 0.0));',
        '  float pOff = dot(relP, perpDir);',
        '  float sCoord = dot(relP, sweepDir) + 0.16 * pOff * pOff;',
        '  vec3 outCol = vec3(0.0);',
        '  float outInt = 0.0;',
        '  if (uShadowActive < 0.5) {',
        '    float sunMask = smoothstep(-0.20, 0.52, dot(vNormalW, normalize(uSunDir)));',
        '    outInt = baseRim * sunMask * uIntensity;',
        '    outCol = uColor * outInt;',
        '  } else if (uShadowActive > 1.5) {',
        '    float maskA = smoothstep(uShadowLead - 0.30, uShadowLead + 0.30, sCoord);',
        '    float sunMask = smoothstep(-0.20, 0.52, dot(vNormalW, normalize(uSunDir)));',
        '    outInt = baseRim * sunMask * uIntensity * smoothstep(0.02, 0.65, maskA);',
        '    outCol = uColor * outInt;',
        '  } else {',
        '    float maskA = smoothstep(uShadowLead - 0.30, uShadowLead + 0.30, sCoord);',
        '    float maskB = 1.0 - smoothstep(uShadowTrail - 0.30, uShadowTrail + 0.30, sCoord);',
        '    float midS = 0.5 * (uShadowLead + uShadowTrail);',
        '    if (sCoord > midS) {',
        '      float sunMaskA = smoothstep(-0.20, 0.52, dot(vNormalW, normalize(uSunDir)));',
        '      outInt = baseRim * sunMaskA * uIntensity * smoothstep(0.02, 0.65, maskA);',
        '      outCol = uColor * outInt;',
        '    } else {',
        '      float sunMaskB = smoothstep(-0.20, 0.52, dot(vNormalW, normalize(uSunDirB)));',
        '      outInt = baseRim * sunMaskB * uIntensityB * smoothstep(0.02, 0.65, maskB);',
        '      outCol = uColorB * outInt;',
        '    }',
        '  }',
        '  gl_FragColor = vec4(outCol, outInt);',
        '}'
      ].join('\n'),
      transparent: true, blending: THREE.AdditiveBlending, side: THREE.BackSide, depthWrite: false
    });
    introMontageAtmo = new THREE.Mesh(new THREE.SphereGeometry(1.042, 48, 36), introMontageAtmoMat);

    introMontageRingMat = createIntroRingMaterial(1.32, 2.38, 1.0);
    introMontageRing = new THREE.Mesh(new THREE.RingGeometry(1.32, 2.38, ringSeg, 1), introMontageRingMat);
    introMontageRing.visible = false;

    introMontageUranusRingMat = createIntroRingMaterial(1.48, 1.86, 0.0);
    introMontageUranusRing = new THREE.Mesh(new THREE.RingGeometry(1.48, 1.86, ringSeg, 1), introMontageUranusRingMat);
    introMontageUranusRing.visible = false;

    // Hair-thin Neptunian ring with shadow sweep & planet shadow support
    introMontageNeptuneRingMat = createIntroRingMaterial(1.40, 1.46, 0.0);
    introMontageNeptuneRingMat.uniforms.uMap.value = introNeptuneRingTex;
    introMontageNeptuneRing = new THREE.Mesh(new THREE.RingGeometry(1.40, 1.46, ringSeg, 1), introMontageNeptuneRingMat);
    introMontageNeptuneRing.visible = false;

    introMontageMesh.renderOrder = 1;
    introMontageRing.renderOrder = 2;
    introMontageUranusRing.renderOrder = 2;
    introMontageNeptuneRing.renderOrder = 2;
    introMontageAtmo.renderOrder = 3;

    introMontageGroup.add(introMontageMesh, introMontageAtmo, introMontageRing, introMontageUranusRing, introMontageNeptuneRing);
    introMontageGroup.visible = false;
    solarIntroGroup.add(introMontageGroup);

    // Act 3: Fiery SDO Sun + Balanced Chiaroscuro Sequential Left-Shifted Planet Parade
    introParadeGroup = new THREE.Group();
    introParadeSunMat = createSunShaderMaterial(introTexMap.sun || makeSunTexture());
    var paradeSunMesh = new THREE.Mesh(new THREE.SphereGeometry(19.0, sphSegW, sphSegH), introParadeSunMat);
    paradeSunMesh.position.set(PARADE_SUN_POS[0], PARADE_SUN_POS[1], PARADE_SUN_POS[2]);
    introParadeSunGlowMat = new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 225, 165, 0.72)', 'rgba(255, 130, 38, 0.24)'),
      transparent: true, opacity: 1.0, blending: THREE.AdditiveBlending, depthWrite: false
    });
    var paradeSunInnerGlow = new THREE.Sprite(introParadeSunGlowMat);
    paradeSunInnerGlow.position.copy(paradeSunMesh.position);
    paradeSunInnerGlow.scale.set(58, 58, 1);
    introParadeSunRaysMat = new THREE.MeshBasicMaterial({
      map: makeSolarRaysTexture(), transparent: true, opacity: 0.28,
      blending: THREE.AdditiveBlending, depthWrite: false, side: THREE.DoubleSide
    });
    introParadeSunRaysMesh = new THREE.Mesh(new THREE.PlaneGeometry(106, 106), introParadeSunRaysMat);
    introParadeSunRaysMesh.position.copy(paradeSunMesh.position);
    introParadeSunCoronaMat = new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(255, 185, 90, 0.65)', 'rgba(220, 75, 15, 0.18)'),
      transparent: true, opacity: 1.0, blending: THREE.AdditiveBlending, depthWrite: false
    });
    var paradeSunCorona = new THREE.Sprite(introParadeSunCoronaMat);
    paradeSunCorona.position.copy(paradeSunMesh.position);
    paradeSunCorona.scale.set(80, 80, 1);
    introParadeSunFlareMat = new THREE.SpriteMaterial({
      map: makeAnamorphicFlareTexture(), transparent: true, opacity: 0.20,
      blending: THREE.AdditiveBlending, depthWrite: false
    });
    var paradeSunFlare = new THREE.Sprite(introParadeSunFlareMat);
    paradeSunFlare.position.copy(paradeSunMesh.position);
    paradeSunFlare.scale.set(108, 7.5, 1);
    introParadeGroup.add(paradeSunMesh, paradeSunInnerGlow, introParadeSunRaysMesh, paradeSunCorona, paradeSunFlare);

    var paradeSpecs = [
      { key: 'mercury', r: 0.56,         start: [58.0, -2.0, -5.0], end: [-5.8, -0.35, -10.0], atmo: [0.68, 0.66, 0.62], bump: 0.90, idx: 0, ring: null, isEarth: false },
      { key: 'venus',   r: 0.90,         start: [59.0, -2.2, -2.5], end: [-3.0, -0.60, -7.5],  atmo: [0.96, 0.78, 0.44], bump: 0.26, idx: 1, ring: null, isEarth: false },
      { key: 'earth',   r: 0.98,         start: [60.0, -2.4,  0.2], end: [ 0.0, -0.85, -4.8],  atmo: [0.32, 0.68, 1.00], bump: 0.42, idx: 2, ring: null, isEarth: true },
      { key: 'mars',    r: 0.74,         start: [61.0, -2.5,  2.8], end: [ 2.9, -1.10, -2.2],  atmo: [0.92, 0.42, 0.24], bump: 0.80, idx: 3, ring: null, isEarth: false },
      { key: 'jupiter', r: PARADE_JUP_R, start: [62.0, -2.8,  7.0], end: PARADE_JUP_END,       atmo: [0.95, 0.68, 0.38], bump: 0.40, idx: 4, ring: null, isEarth: false },
      { key: 'saturn',  r: 2.65,         start: [64.0, -3.2, 11.0], end: [19.4, -2.05, 6.2],   atmo: [0.92, 0.80, 0.56], bump: 0.22, idx: 5, ring: 'saturn', isEarth: false },
      { key: 'uranus',  r: 1.48,         start: [62.0, -3.5, 14.0], end: [27.8, -2.45, 9.4],   atmo: [0.55, 0.88, 0.96], bump: 0.18, idx: 6, ring: 'uranus', isEarth: false },
      { key: 'neptune', r: 1.44,         start: [60.0, -3.8, 16.0], end: [33.2, -2.75, 11.4],  atmo: [0.28, 0.54, 1.00], bump: 0.25, idx: 7, ring: null, isEarth: false }
    ];
    paradeSpecs.forEach(function (ps) {
      var pg = new THREE.Group();
      var startV = new THREE.Vector3(ps.start[0], ps.start[1], ps.start[2]);
      var endV = new THREE.Vector3(ps.end[0], ps.end[1], ps.end[2]);
      pg.position.copy(startV);
      var keepOpaque = (ps.key === 'jupiter');
      var pMat, pm, pAtmoMat = null, pHaloMat = null;
      if (keepOpaque) {
        pMat = createJupiterShaderMaterial(texCache.jupiter || introTexMap.jupiter, 1.0, true);
        pm = new THREE.Mesh(new THREE.SphereGeometry(ps.r, 64, 48), pMat);
        pm.scale.set(1, 0.935, 1);
        pg.add(pm);

        var pJupAtmo = new THREE.Mesh(
          new THREE.SphereGeometry(ps.r * 1.034, 48, 36),
          new THREE.ShaderMaterial({
            uniforms: {
              uWarm: { value: new THREE.Color(1.0, 0.80, 0.54) },
              uCool: { value: new THREE.Color(0.32, 0.68, 1.0) }
            },
            vertexShader: [
              'varying vec3 vNormalW;',
              'varying vec3 vViewW;',
              'void main() {',
              '  vec4 wp = modelMatrix * vec4(position, 1.0);',
              '  vNormalW = normalize(mat3(modelMatrix) * normal);',
              '  vViewW = normalize(cameraPosition - wp.xyz);',
              '  gl_Position = projectionMatrix * viewMatrix * wp;',
              '}'
            ].join('\n'),
            fragmentShader: [
              'uniform vec3 uWarm;',
              'uniform vec3 uCool;',
              'varying vec3 vNormalW;',
              'varying vec3 vViewW;',
              'void main() {',
              '  float d = max(0.0, dot(-vNormalW, vViewW));',
              '  float rim = pow(clamp(1.0 - d, 0.0, 1.0), 3.6) * smoothstep(0.0, 0.58, d);',
              '  vec3 col = mix(uCool, uWarm, smoothstep(-0.3, 0.5, vNormalW.y));',
              '  gl_FragColor = vec4(col * rim * 0.42, rim * 0.42);',
              '}'
            ].join('\n'),
            transparent: true, blending: THREE.AdditiveBlending, side: THREE.BackSide, depthWrite: false
          })
        );
        pm.add(pJupAtmo);

        var pHaloTex = makeGlowTexture('rgba(255, 190, 130, 0.24)', 'rgba(212, 125, 75, 0.06)');
        pHaloMat = new THREE.SpriteMaterial({
          map: pHaloTex, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, opacity: 0.0
        });
        var pHalo = new THREE.Sprite(pHaloMat);
        pHalo.scale.set(ps.r * 2.65, ps.r * 2.48, 1);
        pg.add(pHalo);
      } else {
        pMat = createIntroBacklitMaterial(introTexMap[ps.key], ps.atmo, ps.bump, PARADE_SUN_POS, ps.isEarth, false);
        pMat.uniforms.uParadeRim.value = 1.0;
        pm = new THREE.Mesh(new THREE.SphereGeometry(ps.r, sphSegW, sphSegH), pMat);
        pg.add(pm);
        if (ps.key !== 'mercury') {
          var am = addAtmoShell(pg, ps.r, ps.atmo, ps.isEarth ? 0.86 : 0.46);
          pAtmoMat = am.material;
          introParadeAtmoMats.push({ mat: pAtmoMat, base: ps.isEarth ? 0.86 : 0.46, isJup: false });
        }
      }
      var pRingMat = null;
      if (ps.ring === 'saturn') {
        pRingMat = createIntroRingMaterial(1.32, 2.38, 1.0);
        pRingMat.uniforms.uMap.value = introSaturnRingTex;
        pRingMat.uniforms.uPlanetRadius.value = ps.r;
        var prm = new THREE.Mesh(new THREE.RingGeometry(1.32, 2.38, ringSeg, 1), pRingMat);
        prm.scale.setScalar(ps.r);
        prm.rotation.set(-1.18, 0.08, -0.30);
        pg.add(prm);
        introParadeRingMats.push(pRingMat);
      } else if (ps.ring === 'uranus') {
        pRingMat = createIntroRingMaterial(1.52, 1.88, 0.0);
        pRingMat.uniforms.uMap.value = introUranusRingTex;
        pRingMat.uniforms.uPlanetRadius.value = ps.r;
        var urm = new THREE.Mesh(new THREE.RingGeometry(1.52, 1.88, ringSeg, 1), pRingMat);
        urm.scale.setScalar(ps.r);
        urm.rotation.set(0.42, 0.0, 1.35);
        pg.add(urm);
        introParadeRingMats.push(pRingMat);
      }
      introParadeGroup.add(pg);
      introParadePlanets.push({
        group: pg, mesh: pm, mat: pMat, atmoMat: pAtmoMat, haloMat: pHaloMat, ringMat: pRingMat,
        startPos: startV, endPos: endV, radius: ps.r, idx: ps.idx, isJup: keepOpaque
      });

      var sunPosP = new THREE.Vector3(PARADE_SUN_POS[0], PARADE_SUN_POS[1], PARADE_SUN_POS[2]);
      var relEnd = endV.clone().sub(sunPosP);
      var orbRad = Math.hypot(relEnd.x, relEnd.z);
      var baseTheta = Math.atan2(relEnd.z, relEnd.x);
      var arcPts = [];
      for (var ak = -18; ak <= 18; ak++) {
        var aTh = baseTheta + ak * 0.032;
        arcPts.push(new THREE.Vector3(sunPosP.x + Math.cos(aTh) * orbRad, endV.y - ak * 0.015, sunPosP.z + Math.sin(aTh) * orbRad));
      }
      var arcMat = new THREE.LineBasicMaterial({ color: 0x7BA2C8, transparent: true, opacity: 0 });
      var arcLine = new THREE.Line(new THREE.BufferGeometry().setFromPoints(arcPts), arcMat);
      introParadeGroup.add(arcLine);
      introParadeArcs.push({ mat: arcMat, baseOp: 0.085 });
    });

    introParadeGroup.visible = false;
    solarIntroGroup.add(introParadeGroup);

    solarIntroGroup.visible = false;
    scene.add(solarIntroGroup);
  }

  function makeScaleBadgeTex(topText, botText, accentHex) {
    var c = document.createElement('canvas');
    c.width = 768;
    c.height = 176;
    var g = c.getContext('2d');
    g.clearRect(0, 0, c.width, c.height);

    // Chamfered dark sapphire HUD badge with metallic trim & corner ticks
    var bgGrad = g.createLinearGradient(0, 12, 0, 164);
    bgGrad.addColorStop(0.0, 'rgba(8, 16, 32, 0.92)');
    bgGrad.addColorStop(1.0, 'rgba(4, 9, 20, 0.88)');
    g.fillStyle = bgGrad;
    g.beginPath();
    g.moveTo(22, 12);
    g.lineTo(746, 12);
    g.lineTo(756, 34);
    g.lineTo(756, 164);
    g.lineTo(26, 164);
    g.lineTo(12, 140);
    g.lineTo(12, 22);
    g.closePath();
    g.fill();

    g.strokeStyle = accentHex;
    g.lineWidth = 3;
    g.stroke();

    // Inner hairline + corner highlights
    g.strokeStyle = 'rgba(255, 255, 255, 0.14)';
    g.lineWidth = 1.5;
    g.beginPath();
    g.moveTo(36, 92);
    g.lineTo(732, 92);
    g.stroke();

    g.fillStyle = accentHex;
    g.fillRect(24, 24, 16, 4);
    g.fillRect(728, 148, 16, 4);

    g.textAlign = 'center';
    g.textBaseline = 'middle';
    g.fillStyle = '#FFFFFF';
    g.font = '600 42px "Russo One", "Manrope", "Segoe UI", sans-serif';
    g.fillText(topText, 384, 58);

    g.fillStyle = accentHex;
    g.font = '500 30px "IBM Plex Mono", "Consolas", monospace';
    g.fillText(botText, 384, 126);

    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    t.anisotropy = 4;
    return t;
  }

  function makeScaleVerdictTex() {
    var c = document.createElement('canvas');
    c.width = 1024;
    c.height = 210;
    var g = c.getContext('2d');
    g.clearRect(0, 0, c.width, c.height);

    var gr = g.createLinearGradient(60, 0, 964, 0);
    gr.addColorStop(0.0, 'rgba(255, 168, 72, 0)');
    gr.addColorStop(0.16, 'rgba(12, 18, 30, 0.90)');
    gr.addColorStop(0.84, 'rgba(12, 18, 30, 0.90)');
    gr.addColorStop(1.0, 'rgba(255, 168, 72, 0)');
    g.fillStyle = gr;
    g.fillRect(50, 18, 924, 174);

    g.strokeStyle = 'rgba(255, 190, 108, 0.85)';
    g.lineWidth = 2.5;
    g.beginPath();
    g.moveTo(130, 20); g.lineTo(894, 20);
    g.moveTo(130, 190); g.lineTo(894, 190);
    g.stroke();

    g.textAlign = 'center';
    g.textBaseline = 'middle';
    var tGrad = g.createLinearGradient(0, 44, 0, 122);
    tGrad.addColorStop(0, '#FFF8E8');
    tGrad.addColorStop(0.55, '#FFD088');
    tGrad.addColorStop(1, '#F08C3E');
    g.shadowColor = 'rgba(255, 158, 62, 0.55)';
    g.shadowBlur = 18;
    g.fillStyle = tGrad;
    g.font = '400 54px "Russo One", "Manrope", "Segoe UI", sans-serif';
    g.fillText('ЮПИТЕР ТЯЖЕЛЕЕ В 2,5 РАЗА', 512, 86);

    g.shadowBlur = 0;
    g.fillStyle = 'rgba(182, 224, 255, 0.88)';
    g.font = '500 22px "IBM Plex Mono", "Consolas", monospace';
    g.fillText('318 МАСС ЗЕМЛИ ПРОТИВ 129 · МАСШТАБ ПЛАНЕТ 1:1', 512, 152);

    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    t.anisotropy = 4;
    return t;
  }

  function makeScaleMetalTexture() {
    var c = document.createElement('canvas');
    c.width = 512;
    c.height = 256;
    var g = c.getContext('2d');
    var bg = g.createLinearGradient(0, 0, 512, 256);
    bg.addColorStop(0.0, '#8FA2BA');
    bg.addColorStop(0.5, '#C4D2E4');
    bg.addColorStop(1.0, '#7B8EA8');
    g.fillStyle = bg;
    g.fillRect(0, 0, 512, 256);

    for (var y = 0; y < 256; y += 2) {
      var a = 0.04 + ((y * 17) % 13) * 0.008;
      g.fillStyle = (y % 4 === 0) ? ('rgba(255,255,255,' + a + ')') : ('rgba(12,18,28,' + a + ')');
      g.fillRect(0, y, 512, 1);
    }
    g.strokeStyle = 'rgba(20, 28, 42, 0.35)';
    g.lineWidth = 2;
    for (var px = 64; px < 512; px += 128) {
      g.beginPath();
      g.moveTo(px, 0);
      g.lineTo(px, 256);
      g.stroke();
    }
    var t = new THREE.CanvasTexture(c);
    t.wrapS = THREE.RepeatWrapping;
    t.wrapT = THREE.RepeatWrapping;
    t.encoding = THREE.sRGBEncoding;
    return t;
  }

  function makeScaleDialTexture() {
    var c = document.createElement('canvas');
    c.width = 1024;
    c.height = 1024;
    var g = c.getContext('2d');
    g.clearRect(0, 0, 1024, 1024);

    var cx = 512, cy = 512;
    var bg = g.createRadialGradient(cx, cy, 80, cx, cy, 480);
    bg.addColorStop(0.0, 'rgba(10, 16, 28, 0.92)');
    bg.addColorStop(0.75, 'rgba(16, 26, 44, 0.88)');
    bg.addColorStop(1.0, 'rgba(28, 40, 62, 0.94)');
    g.fillStyle = bg;
    g.beginPath();
    g.arc(cx, cy, 476, Math.PI, 0);
    g.closePath();
    g.fill();

    // Subtle concentric vernier rings
    g.strokeStyle = 'rgba(160, 205, 240, 0.24)';
    g.lineWidth = 2;
    [320, 385, 448].forEach(function (rr) {
      g.beginPath();
      g.arc(cx, cy, rr, Math.PI * 1.04, -Math.PI * 0.04);
      g.stroke();
    });

    // Left (ice) & right (amber) calibration arcs
    g.lineWidth = 8;
    g.strokeStyle = 'rgba(108, 212, 255, 0.55)';
    g.beginPath();
    g.arc(cx, cy, 460, Math.PI * 1.06, Math.PI * 1.44);
    g.stroke();

    g.strokeStyle = 'rgba(255, 180, 92, 0.62)';
    g.beginPath();
    g.arc(cx, cy, 460, Math.PI * 1.56, Math.PI * 1.94);
    g.stroke();

    // Precision degree ticks (-72..+72 deg)
    for (var deg = -72; deg <= 72; deg += 3) {
      var ang = -Math.PI * 0.5 + (deg * Math.PI) / 180;
      var isMajor = (deg % 15 === 0);
      var isMid = (deg % 9 === 0);
      var rOut = 446;
      var rIn = isMajor ? 392 : (isMid ? 412 : 426);
      g.strokeStyle = deg === 0
        ? '#FFE4A8'
        : (deg < 0 ? 'rgba(130, 215, 255, ' + (isMajor ? '0.92' : '0.45') + ')' : 'rgba(255, 195, 118, ' + (isMajor ? '0.92' : '0.45') + ')');
      g.lineWidth = deg === 0 ? 5 : (isMajor ? 3.2 : 1.5);
      g.beginPath();
      g.moveTo(cx + Math.cos(ang) * rIn, cy + Math.sin(ang) * rIn);
      g.lineTo(cx + Math.cos(ang) * rOut, cy + Math.sin(ang) * rOut);
      g.stroke();
    }

    // Center 0-deg golden diamond indicator
    g.fillStyle = '#FFD382';
    g.beginPath();
    g.moveTo(cx, cy - 375);
    g.lineTo(cx + 12, cy - 355);
    g.lineTo(cx, cy - 335);
    g.lineTo(cx - 12, cy - 355);
    g.closePath();
    g.fill();

    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    t.anisotropy = 4;
    return t;
  }

  function makePanTopTexture(accentHex, ringRgba) {
    var c = document.createElement('canvas');
    c.width = 512;
    c.height = 512;
    var g = c.getContext('2d');
    var cx = 256, cy = 256;

    var bg = g.createRadialGradient(cx, cy, 12, cx, cy, 250);
    bg.addColorStop(0.0, '#1E293D');
    bg.addColorStop(0.55, '#131C2D');
    bg.addColorStop(0.92, '#0D1320');
    bg.addColorStop(1.0, '#27354C');
    g.fillStyle = bg;
    g.fillRect(0, 0, 512, 512);

    // Concentric engraved measurement rings
    [54, 112, 168, 218, 240].forEach(function (rr, idx) {
      g.strokeStyle = idx >= 3 ? ringRgba : 'rgba(185, 215, 240, 0.20)';
      g.lineWidth = idx === 4 ? 4 : 1.8;
      g.beginPath();
      g.arc(cx, cy, rr, 0, Math.PI * 2);
      g.stroke();
    });

    // 24 compass ticks
    for (var i = 0; i < 24; i++) {
      var a = (i / 24) * Math.PI * 2;
      var maj = (i % 6 === 0);
      g.strokeStyle = maj ? accentHex : 'rgba(200, 222, 245, 0.28)';
      g.lineWidth = maj ? 3 : 1.4;
      g.beginPath();
      g.moveTo(cx + Math.cos(a) * (maj ? 204 : 216), cy + Math.sin(a) * (maj ? 204 : 216));
      g.lineTo(cx + Math.cos(a) * 234, cy + Math.sin(a) * 234);
      g.stroke();
    }

    // Subtle crosshair lines
    g.strokeStyle = 'rgba(200, 222, 245, 0.14)';
    g.lineWidth = 1.5;
    g.beginPath();
    g.moveTo(cx - 196, cy); g.lineTo(cx + 196, cy);
    g.moveTo(cx, cy - 196); g.lineTo(cx, cy + 196);
    g.stroke();

    var t = new THREE.CanvasTexture(c);
    t.encoding = THREE.sRGBEncoding;
    t.anisotropy = 4;
    return t;
  }

  function buildMassScale() {
    massScaleGroup = new THREE.Group();
    massScaleGroup.position.set(-2.8, -4.6, 0);
    massScaleGroup.visible = false;
    scalePlanets = [];
    scaleDynamicMats = [];

    function regDynMat(m, baseOp) {
      scaleDynamicMats.push({ mat: m, base: baseOp !== undefined ? baseOp : 1.0 });
      return m;
    }

    var metalTex = makeScaleMetalTexture();
    var dialTex = makeScaleDialTexture();

    var darkTitaniumMat = regDynMat(new THREE.MeshStandardMaterial({
      color: 0x35455C, map: metalTex, metalness: 0.56, roughness: 0.30,
      emissive: 0x0C1320, emissiveIntensity: 0.35, transparent: true, opacity: 1
    }), 1.0);
    var obsidianMat = regDynMat(new THREE.MeshStandardMaterial({
      color: 0x161D2B, metalness: 0.42, roughness: 0.36,
      emissive: 0x070B12, emissiveIntensity: 0.25, transparent: true, opacity: 1
    }), 1.0);
    var satinBrassMat = regDynMat(new THREE.MeshStandardMaterial({
      color: 0xDFAC62, metalness: 0.62, roughness: 0.24,
      emissive: 0x4A2B0A, emissiveIntensity: 0.32, transparent: true, opacity: 1
    }), 1.0);
    var polishedSteelMat = regDynMat(new THREE.MeshStandardMaterial({
      color: 0xA9C2DC, metalness: 0.65, roughness: 0.20,
      emissive: 0x1B2D44, emissiveIntensity: 0.24, transparent: true, opacity: 1
    }), 1.0);
    var iceGlowMat = regDynMat(new THREE.MeshBasicMaterial({
      color: 0x6CD4FF, transparent: true, opacity: 0.92
    }), 0.92);
    var goldGlowMat = regDynMat(new THREE.MeshBasicMaterial({
      color: 0xFFB45C, transparent: true, opacity: 0.94
    }), 0.94);

    // Local scale-only studio rim/specular lights (intensity = 0 when hidden so zero bleed to other slides)
    scalePointLightA = new THREE.PointLight(0xFFEBD2, 0, 38, 1.5);
    scalePointLightA.position.set(1.5, 13.5, 11.0);
    scalePointLightA.visible = false;
    scalePointLightB = new THREE.PointLight(0x78C8FF, 0, 32, 1.5);
    scalePointLightB.position.set(-10.0, 6.0, 9.0);
    scalePointLightB.visible = false;
    massScaleGroup.add(scalePointLightA, scalePointLightB);

    // 1. Multi-tiered Lathe Observatory Pedestal (y = -2.2 .. +0.6)
    var pedPts = [
      new THREE.Vector2(4.35, -2.20),
      new THREE.Vector2(4.25, -1.92),
      new THREE.Vector2(3.88, -1.78),
      new THREE.Vector2(3.85, -1.55),
      new THREE.Vector2(3.55, -1.42),
      new THREE.Vector2(3.50, -1.16),
      new THREE.Vector2(3.05, -0.96),
      new THREE.Vector2(2.45, -0.64),
      new THREE.Vector2(1.85, -0.26),
      new THREE.Vector2(1.42,  0.14),
      new THREE.Vector2(1.18,  0.46),
      new THREE.Vector2(1.06,  0.62),
      new THREE.Vector2(0.00,  0.62)
    ];
    var pedestalMesh = new THREE.Mesh(new THREE.LatheGeometry(pedPts, 56), obsidianMat);
    massScaleGroup.add(pedestalMesh);

    var pedRingIce = new THREE.Mesh(new THREE.TorusGeometry(4.02, 0.055, 14, 72), iceGlowMat);
    pedRingIce.rotation.x = Math.PI / 2;
    pedRingIce.position.y = -1.72;
    var pedRingBrass = new THREE.Mesh(new THREE.TorusGeometry(2.68, 0.065, 14, 64), satinBrassMat);
    pedRingBrass.rotation.x = Math.PI / 2;
    pedRingBrass.position.y = -0.82;
    var pedNeckBrass = new THREE.Mesh(new THREE.TorusGeometry(1.16, 0.06, 12, 48), satinBrassMat);
    pedNeckBrass.rotation.x = Math.PI / 2;
    pedNeckBrass.position.y = 0.56;
    var pedUnderGlow = new THREE.Sprite(regDynMat(new THREE.SpriteMaterial({
      map: makeGlowTexture('rgba(105, 195, 255, 0.35)', 'rgba(0,0,0,0)'),
      transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0.28
    }), 0.28));
    pedUnderGlow.position.y = -2.18;
    pedUnderGlow.scale.set(11.5, 4.2, 1);
    massScaleGroup.add(pedRingIce, pedRingBrass, pedNeckBrass, pedUnderGlow);

    // 4 Radial Buttress Ribs joining pedestal to column collar
    for (var bi = 0; bi < 4; bi++) {
      var bAng = Math.PI * 0.25 + bi * Math.PI * 0.5;
      var p1b = new THREE.Vector3(Math.cos(bAng) * 3.25, -1.25, Math.sin(bAng) * 3.25);
      var p2b = new THREE.Vector3(Math.cos(bAng) * 1.12,  0.48, Math.sin(bAng) * 1.12);
      var ribMesh = new THREE.Mesh(new THREE.TubeGeometry(new THREE.CatmullRomCurve3([
        p1b,
        new THREE.Vector3(Math.cos(bAng) * 2.15, -0.58, Math.sin(bAng) * 2.15),
        p2b
      ]), 18, 0.11, 10, false), darkTitaniumMat);
      massScaleGroup.add(ribMesh);
    }

    // 2. Fluted Architectural Column + Armillary Meridian Ring + Forked Y-Saddle (y = 0.55 .. 10.6)
    var colPts = [
      new THREE.Vector2(1.06, 0.55),
      new THREE.Vector2(0.86, 1.35),
      new THREE.Vector2(0.76, 4.10),
      new THREE.Vector2(0.90, 4.45),
      new THREE.Vector2(0.72, 4.80),
      new THREE.Vector2(0.60, 8.35),
      new THREE.Vector2(0.82, 8.75),
      new THREE.Vector2(0.68, 9.05),
      new THREE.Vector2(0.00, 9.05)
    ];
    var colMesh = new THREE.Mesh(new THREE.LatheGeometry(colPts, 48), darkTitaniumMat);
    massScaleGroup.add(colMesh);

    for (var fi = 0; fi < 6; fi++) {
      var fAng = (fi / 6) * Math.PI * 2;
      var flute = new THREE.Mesh(new THREE.CylinderGeometry(0.048, 0.072, 8.1, 8), satinBrassMat);
      flute.position.set(Math.cos(fAng) * 0.74, 4.7, Math.sin(fAng) * 0.74);
      flute.rotation.z = Math.cos(fAng) * 0.025;
      flute.rotation.x = -Math.sin(fAng) * 0.025;
      massScaleGroup.add(flute);
    }

    // Astrolabe armillary meridian rings encircling mid-column
    var merGroup = new THREE.Group();
    merGroup.position.set(0, 4.8, 0);
    merGroup.rotation.set(0.55, 0.35, 0.25);
    var merOuter = new THREE.Mesh(new THREE.TorusGeometry(1.75, 0.055, 14, 64), satinBrassMat);
    var merInner = new THREE.Mesh(new THREE.TorusGeometry(1.42, 0.028, 12, 48), polishedSteelMat);
    merInner.rotation.y = Math.PI * 0.38;
    merGroup.add(merOuter, merInner);
    massScaleGroup.add(merGroup);

    // Forked fulcrum Y-saddle at y = 8.9 .. 10.6 + horizontal pivot axle
    for (var sSign = -1; sSign <= 1; sSign += 2) {
      var cheekCurve = new THREE.CatmullRomCurve3([
        new THREE.Vector3(0, 8.85, 0),
        new THREE.Vector3(sSign * 0.42, 9.45, 0),
        new THREE.Vector3(sSign * 0.56, 10.42, 0)
      ]);
      var cheekMesh = new THREE.Mesh(new THREE.TubeGeometry(cheekCurve, 18, 0.14, 12, false), satinBrassMat);
      massScaleGroup.add(cheekMesh);
    }
    var pivotAxle = new THREE.Mesh(new THREE.CylinderGeometry(0.24, 0.24, 1.38, 24), polishedSteelMat);
    pivotAxle.rotation.x = Math.PI / 2;
    pivotAxle.position.y = 10.40;
    var fulcrumJewel = new THREE.Mesh(new THREE.OctahedronGeometry(0.32, 0), goldGlowMat);
    fulcrumJewel.position.set(0, 10.40, 0.72);
    massScaleGroup.add(pivotAxle, fulcrumJewel);

    // 3. Engraved Semicircular Astrolabe Protractor Dial & Finial Crown (y = 10.4)
    var dialMat = regDynMat(new THREE.MeshBasicMaterial({
      map: dialTex, transparent: true, opacity: 0.96, side: THREE.DoubleSide, depthWrite: false
    }), 0.96);
    var dialPlate = new THREE.Mesh(new THREE.CircleGeometry(2.85, 64, 0, Math.PI), dialMat);
    dialPlate.position.set(0, 10.40, -0.44);
    var dialArch = new THREE.Mesh(new THREE.TorusGeometry(2.88, 0.085, 14, 64, Math.PI), satinBrassMat);
    dialArch.position.set(0, 10.40, -0.42);
    var dialInnerArch = new THREE.Mesh(new THREE.TorusGeometry(2.05, 0.032, 10, 48, Math.PI), polishedSteelMat);
    dialInnerArch.position.set(0, 10.40, -0.40);
    var finialBase = new THREE.Mesh(new THREE.SphereGeometry(0.18, 16, 12), satinBrassMat);
    finialBase.position.set(0, 13.38, -0.42);
    var finialSpire = new THREE.Mesh(new THREE.ConeGeometry(0.11, 0.55, 8), satinBrassMat);
    finialSpire.position.set(0, 13.72, -0.42);
    massScaleGroup.add(dialPlate, dialArch, dialInnerArch, finialBase, finialSpire);

    // Sculpted pointer needle + counterweight teardrop
    scalePointerPivot = new THREE.Group();
    scalePointerPivot.position.set(0, 10.40, -0.28);
    var needleCone = new THREE.Mesh(new THREE.ConeGeometry(0.10, 2.52, 4), goldGlowMat);
    needleCone.position.y = 1.28;
    var needleBezel = new THREE.Mesh(new THREE.TorusGeometry(0.32, 0.05, 12, 24), satinBrassMat);
    var needleCounter = new THREE.Mesh(new THREE.ConeGeometry(0.16, 0.58, 10), satinBrassMat);
    needleCounter.rotation.x = Math.PI;
    needleCounter.position.y = -0.62;
    scalePointerPivot.add(needleCone, needleBezel, needleCounter);
    massScaleGroup.add(scalePointerPivot);

    // 4. Truss-Engineered Tapered Balance Beam (x in -8.4 .. +8.4, pivot at y = 10.40)
    scaleBeamGroup = new THREE.Group();
    scaleBeamGroup.position.set(0, 10.40, 0);

    var centerHousing = new THREE.Mesh(new THREE.CylinderGeometry(0.58, 0.58, 0.72, 32), darkTitaniumMat);
    centerHousing.rotation.x = Math.PI / 2;
    var centerBezel = new THREE.Mesh(new THREE.TorusGeometry(0.58, 0.065, 14, 48), satinBrassMat);
    centerBezel.position.z = 0.36;
    var centerBackBezel = new THREE.Mesh(new THREE.TorusGeometry(0.58, 0.065, 14, 48), satinBrassMat);
    centerBackBezel.position.z = -0.36;
    scaleBeamGroup.add(centerHousing, centerBezel, centerBackBezel);

    var beamHalf = 8.4;
    var upAxis = new THREE.Vector3(0, 1, 0);
    for (var sideIdx = -1; sideIdx <= 1; sideIdx += 2) {
      var isRight = sideIdx > 0;
      var lowerChord = new THREE.Mesh(new THREE.BoxGeometry(8.2, 0.24, 0.48), darkTitaniumMat);
      lowerChord.position.set(sideIdx * 4.2, -0.16, 0);
      var glowStrip = new THREE.Mesh(new THREE.BoxGeometry(7.9, 0.055, 0.52), isRight ? goldGlowMat : iceGlowMat);
      glowStrip.position.set(sideIdx * 4.2, -0.16, 0);

      var spineCurve = new THREE.CatmullRomCurve3([
        new THREE.Vector3(0, 0.78, 0),
        new THREE.Vector3(sideIdx * 4.2, 0.52, 0),
        new THREE.Vector3(sideIdx * beamHalf, 0.16, 0)
      ]);
      var upperSpine = new THREE.Mesh(new THREE.TubeGeometry(spineCurve, 28, 0.11, 12, false), satinBrassMat);
      scaleBeamGroup.add(lowerChord, glowStrip, upperSpine);

      // Diagonal truss lattice struts connecting upper spine & lower chord
      var trussPts = [
        [new THREE.Vector3(sideIdx * 1.4, -0.12, 0), new THREE.Vector3(sideIdx * 2.2, 0.68, 0)],
        [new THREE.Vector3(sideIdx * 2.2, 0.68, 0),  new THREE.Vector3(sideIdx * 3.4, -0.12, 0)],
        [new THREE.Vector3(sideIdx * 3.4, -0.12, 0), new THREE.Vector3(sideIdx * 4.7, 0.48, 0)],
        [new THREE.Vector3(sideIdx * 4.7, 0.48, 0),  new THREE.Vector3(sideIdx * 6.0, -0.12, 0)],
        [new THREE.Vector3(sideIdx * 6.0, -0.12, 0), new THREE.Vector3(sideIdx * 7.2, 0.28, 0)]
      ];
      for (var ti = 0; ti < trussPts.length; ti++) {
        var pa = trussPts[ti][0], pb = trussPts[ti][1];
        var tLen = pa.distanceTo(pb);
        var strut = new THREE.Mesh(new THREE.CylinderGeometry(0.042, 0.042, tLen, 8), polishedSteelMat);
        strut.position.lerpVectors(pa, pb, 0.5);
        strut.quaternion.setFromUnitVectors(upAxis, pb.clone().sub(pa).normalize());
        scaleBeamGroup.add(strut);
      }

      // Precision knife-edge end clevis & swivel hub
      var hubGroup = new THREE.Group();
      hubGroup.position.set(sideIdx * beamHalf, 0, 0);
      var cheekF = new THREE.Mesh(new THREE.BoxGeometry(0.46, 0.48, 0.10), satinBrassMat);
      cheekF.position.z = 0.24;
      var cheekB = new THREE.Mesh(new THREE.BoxGeometry(0.46, 0.48, 0.10), satinBrassMat);
      cheekB.position.z = -0.24;
      var swivelPin = new THREE.Mesh(new THREE.CylinderGeometry(0.13, 0.13, 0.62, 16), polishedSteelMat);
      swivelPin.rotation.x = Math.PI / 2;
      var endGem = new THREE.Mesh(new THREE.SphereGeometry(0.20, 16, 16), isRight ? goldGlowMat : iceGlowMat);
      endGem.position.x = sideIdx * 0.34;
      hubGroup.add(cheekF, cheekB, swivelPin, endGem);
      scaleBeamGroup.add(hubGroup);
    }
    massScaleGroup.add(scaleBeamGroup);

    // 5. Open-Front Curved Caliper Suspension Cradles + Engraved Lathe Platters
    function createScalePan(xOff, glowRgba, rimMat, accentHex, ringRgba, badgeTop, badgeBot) {
      var pan = new THREE.Group();
      pan.position.set(xOff, 0, 0);
      var dropH = 6.40;
      var plateR = 4.20;

      // Top articulated gimbal shackle
      var shackle = new THREE.Mesh(new THREE.TorusGeometry(0.28, 0.055, 12, 24), satinBrassMat);
      shackle.position.y = -0.18;
      var yokeCap = new THREE.Mesh(new THREE.CylinderGeometry(0.26, 0.36, 0.28, 20), darkTitaniumMat);
      yokeCap.position.y = -0.40;
      pan.add(shackle, yokeCap);

      // Twin wide-bowed open-front curved brass caliper arms (ZERO front bars!)
      for (var armS = -1; armS <= 1; armS += 2) {
        var armCurve = new THREE.CatmullRomCurve3([
          new THREE.Vector3(0, -0.40, 0),
          new THREE.Vector3(armS * 2.55, -1.05, 0),
          new THREE.Vector3(armS * 4.88, -3.55, 0),
          new THREE.Vector3(armS * 4.30, -dropH + 0.06, 0)
        ]);
        var armMesh = new THREE.Mesh(new THREE.TubeGeometry(armCurve, 32, 0.075, 12, false), satinBrassMat);
        var lug = new THREE.Mesh(new THREE.SphereGeometry(0.16, 14, 12), satinBrassMat);
        lug.position.set(armS * 4.30, -dropH + 0.06, 0);
        pan.add(armMesh, lug);
      }

      // Rear stabilizing curved steel spine (-Z side only)
      var backCurve = new THREE.CatmullRomCurve3([
        new THREE.Vector3(0, -0.40, 0),
        new THREE.Vector3(0, -1.15, -2.55),
        new THREE.Vector3(0, -3.55, -4.60),
        new THREE.Vector3(0, -dropH + 0.06, -4.26)
      ]);
      var backArm = new THREE.Mesh(new THREE.TubeGeometry(backCurve, 28, 0.055, 10, false), polishedSteelMat);
      var backLug = new THREE.Mesh(new THREE.SphereGeometry(0.14, 12, 10), satinBrassMat);
      backLug.position.set(0, -dropH + 0.06, -4.26);
      pan.add(backArm, backLug);

      // Multi-layered Lathe gravimetric platter + brass plumb-bob finial underneath
      var trayPts = [
        new THREE.Vector2(4.06,  0.00),
        new THREE.Vector2(4.18,  0.00),
        new THREE.Vector2(4.30,  0.10),
        new THREE.Vector2(4.36, -0.08),
        new THREE.Vector2(4.10, -0.28),
        new THREE.Vector2(3.10, -0.46),
        new THREE.Vector2(1.55, -0.60),
        new THREE.Vector2(0.55, -0.72),
        new THREE.Vector2(0.00, -0.72)
      ];
      var trayMesh = new THREE.Mesh(new THREE.LatheGeometry(trayPts, 64), darkTitaniumMat);
      trayMesh.position.y = -dropH;

      var panTopTex = makePanTopTexture(accentHex, ringRgba);
      var panTopMat = regDynMat(new THREE.MeshBasicMaterial({
        map: panTopTex, transparent: true, opacity: 0.96
      }), 0.96);
      var panTopDisc = new THREE.Mesh(new THREE.CircleGeometry(plateR - 0.12, 64), panTopMat);
      panTopDisc.rotation.x = -Math.PI / 2;
      panTopDisc.position.y = -dropH + 0.015;

      var rim = new THREE.Mesh(new THREE.TorusGeometry(plateR + 0.10, 0.062, 14, 72), rimMat);
      rim.rotation.x = Math.PI / 2;
      rim.position.y = -dropH + 0.08;

      var plumb = new THREE.Mesh(new THREE.ConeGeometry(0.28, 0.62, 16), satinBrassMat);
      plumb.rotation.x = Math.PI;
      plumb.position.y = -dropH - 1.00;
      var plumbBead = new THREE.Mesh(new THREE.SphereGeometry(0.12, 12, 10), rimMat);
      plumbBead.position.y = -dropH - 1.32;

      var underGlow = new THREE.Sprite(regDynMat(new THREE.SpriteMaterial({
        map: makeGlowTexture(glowRgba, 'rgba(0,0,0,0)'),
        transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0.34
      }), 0.34));
      underGlow.position.y = -dropH - 0.35;
      underGlow.scale.set(10.2, 4.4, 1);

      var waveMat = new THREE.MeshBasicMaterial({
        color: accentHex, transparent: true, opacity: 0, side: THREE.DoubleSide,
        blending: THREE.AdditiveBlending, depthWrite: false
      });
      var wave = new THREE.Mesh(new THREE.RingGeometry(plateR * 0.94, plateR * 1.08, 64), waveMat);
      wave.rotation.x = -Math.PI / 2;
      wave.position.y = -dropH + 0.04;

      var badgeTex = makeScaleBadgeTex(badgeTop, badgeBot, accentHex);
      var badgeMat = regDynMat(new THREE.MeshBasicMaterial({ map: badgeTex, transparent: true, depthWrite: false }), 1.0);
      var badge = new THREE.Mesh(new THREE.PlaneGeometry(7.6, 1.72), badgeMat);
      badge.position.set(0, -dropH - 2.15, 0.35);

      pan.add(trayMesh, panTopDisc, rim, plumb, plumbBead, underGlow, wave, badge);
      scaleBeamGroup.add(pan);
      return { pan: pan, dropH: dropH, plateR: plateR, wave: wave, waveMat: waveMat };
    }

    var leftInfo = createScalePan(
      -beamHalf, 'rgba(108, 212, 255, 0.55)', iceGlowMat,
      '#6CD4FF', 'rgba(108, 212, 255, 0.70)',
      '7 ОСТАЛЬНЫХ ПЛАНЕТ', '129 МАСС ЗЕМЛИ · 29%'
    );
    scaleLeftPan = leftInfo.pan;
    scaleLeftWave = leftInfo.wave;

    var rightInfo = createScalePan(
      beamHalf, 'rgba(255, 180, 92, 0.65)', goldGlowMat,
      '#FFB45C', 'rgba(255, 180, 92, 0.78)',
      'ЮПИТЕР', '318 МАСС ЗЕМЛИ · 71%'
    );
    scaleRightPan = rightInfo.pan;
    scaleRightWave = rightInfo.wave;

    // 6. 1:1 REAL Equatorial Radius Proportions relative to Hero Jupiter (SCALE_JUP_R = 2.35 -> 71,492 km)
    var leftSpecs = [
      { key: 'saturn',  r: 1.981, flatY: 0.902, pos: [ 0.00, 0, -1.05], dropT: 0.65, weight: 0.680, ring: 'saturn', atmo: [0.96, 0.82, 0.58], bump: 0.14 },
      { key: 'uranus',  r: 0.840, flatY: 0.977, pos: [-2.35, 0,  1.50], dropT: 0.95, weight: 0.110, ring: 'uranus', atmo: [0.44, 0.90, 1.00], bump: 0.20 },
      { key: 'neptune', r: 0.814, flatY: 0.983, pos: [ 2.35, 0,  1.50], dropT: 1.23, weight: 0.130, ring: null,     atmo: [0.24, 0.72, 1.00], bump: 0.34 },
      { key: 'earth',   r: 0.210, flatY: 1.000, pos: [-1.05, 0,  2.75], dropT: 1.50, weight: 0.035, ring: null,     atmo: [0.22, 0.68, 1.00], bump: 0.55, isEarth: true, tinyHex: 0x59B8FF },
      { key: 'venus',   r: 0.199, flatY: 1.000, pos: [-0.22, 0,  3.02], dropT: 1.74, weight: 0.030, ring: null,     atmo: [1.00, 0.76, 0.34], bump: 0.50, tinyHex: 0xF6B969 },
      { key: 'mars',    r: 0.112, flatY: 1.000, pos: [ 0.52, 0,  3.02], dropT: 1.98, weight: 0.008, ring: null,     atmo: [0.94, 0.56, 0.36], bump: 0.95, tinyHex: 0xF08358 },
      { key: 'mercury', r: 0.080, flatY: 1.000, pos: [ 1.12, 0,  2.78], dropT: 2.22, weight: 0.007, ring: null,     atmo: [0.62, 0.76, 0.88], bump: 1.10, tinyHex: 0x9EC5E6 }
    ];
    leftSpecs.forEach(function (ls) {
      var g = new THREE.Group();
      var baseY = -leftInfo.dropH + ls.r * ls.flatY + 0.02;
      g.position.set(ls.pos[0], baseY, ls.pos[2]);
      var pMat = createIntroBacklitMaterial(introTexMap[ls.key] || texCache.jupiter, ls.atmo, ls.bump, [24, 16, 22], ls.isEarth, false);
      pMat.uniforms.uParadeRim.value = 1.0;
      var pm = new THREE.Mesh(new THREE.SphereGeometry(ls.r, 36, 26), pMat);
      pm.scale.set(1, ls.flatY, 1);
      g.add(pm);

      var rMat = null;
      if (ls.ring === 'saturn') {
        rMat = createIntroRingMaterial(1.24, 2.22, 1.0);
        rMat.uniforms.uMap.value = introSaturnRingTex;
        rMat.uniforms.uPlanetRadius.value = ls.r;
        var sr = new THREE.Mesh(new THREE.RingGeometry(1.24, 2.22, 84, 1), rMat);
        sr.scale.setScalar(ls.r);
        sr.rotation.set(1.22, 0.0, -0.06);
        g.add(sr);
      } else if (ls.ring === 'uranus') {
        rMat = createIntroRingMaterial(1.48, 1.78, 0.0);
        rMat.uniforms.uMap.value = introUranusRingTex;
        rMat.uniforms.uPlanetRadius.value = ls.r;
        var ur = new THREE.Mesh(new THREE.RingGeometry(1.48, 1.78, 64, 1), rMat);
        ur.scale.setScalar(ls.r);
        ur.rotation.set(0.28, 0.12, 1.42);
        g.add(ur);
      }

      var tinyMat = null;
      if (ls.tinyHex) {
        var rInHalo = Math.max(ls.r * 1.38, 0.19);
        var rOutHalo = Math.max(ls.r * 2.05, 0.30);
        tinyMat = new THREE.MeshBasicMaterial({
          color: ls.tinyHex, transparent: true, opacity: 0, side: THREE.DoubleSide,
          blending: THREE.AdditiveBlending, depthWrite: false
        });
        var tRing = new THREE.Mesh(new THREE.RingGeometry(rInHalo, rOutHalo, 32), tinyMat);
        tRing.rotation.x = -Math.PI / 2;
        tRing.position.set(ls.pos[0], -leftInfo.dropH + 0.025, ls.pos[2]);
        scaleLeftPan.add(tRing);
      }

      scaleLeftPan.add(g);
      scalePlanets.push({
        group: g, mesh: pm, mat: pMat, ringMat: rMat, tinyMat: tinyMat,
        baseY: baseY, r: ls.r, dropT: ls.dropT, weight: ls.weight
      });
    });

    // Live world-space landing anchor on the right pan for the ONE hero jupiterGroup!
    scaleRightJupAnchor = new THREE.Object3D();
    scaleRightJupAnchor.position.set(0, -rightInfo.dropH + SCALE_JUP_R * 0.935 + 0.03, 0);
    scaleRightPan.add(scaleRightJupAnchor);

    // Floating Verdict Banner above the scales
    scaleVerdictMat = new THREE.MeshBasicMaterial({ map: makeScaleVerdictTex(), transparent: true, opacity: 0, depthWrite: false });
    scaleVerdictMesh = new THREE.Mesh(new THREE.PlaneGeometry(13.4, 2.75), scaleVerdictMat);
    scaleVerdictMesh.position.set(0, 15.2, 0.25);
    massScaleGroup.add(scaleVerdictMesh);

    scene.add(massScaleGroup);
  }

  function stopMassScaleMovie() {
    if (scaleTween) {
      scaleTween.kill();
      scaleTween = null;
    }
  }

  function startMassScaleMovie(instant, isReplay) {
    stopMassScaleMovie();
    if (instant || typeof gsap === 'undefined') {
      scaleFromPan = false;
      scaleMovie.t = SCALE_DURATION;
      return;
    }
    scaleFromPan = Boolean(isReplay);
    scaleMovie.t = 0.0;
    scaleTween = gsap.to(scaleMovie, {
      t: SCALE_DURATION,
      duration: SCALE_DURATION,
      ease: 'none',
      onComplete: function () {
        scaleFromPan = false;
        scaleMovie.t = SCALE_DURATION;
        scaleTween = null;
      }
    });
  }

  function cacheIntroDom() {
    if (!introOverlayEl || !introCardEl) {
      introOverlayEl = document.getElementById('intro-overlay');
      introTitleEl = document.getElementById('intro-planet-title');
      introHintEl = document.getElementById('intro-start-hint');
      introFlashEl = document.getElementById('intro-flash');
      introCardEl = document.getElementById('intro-planet-card');
      introCardIdxEl = document.getElementById('intro-card-idx');
      introCardTagEl = document.getElementById('intro-card-tag');
      introCardNameEl = document.getElementById('intro-card-name');
      introCardGhostEl = document.getElementById('intro-card-ghost');
      introCardTypedEl = document.getElementById('intro-card-typed');
      introCardCursorEl = document.getElementById('intro-card-cursor');
    }
  }

  function applyIntroAtTime(tSec, dt) {
    cacheIntroDom();
    if (galileanGroup) galileanGroup.visible = false;
    if (swarmGroup) swarmGroup.visible = false;
    if (missionsGroup) missionsGroup.visible = false;
    if (magnetoGroup) magnetoGroup.visible = false;
    if (auroraGroup) auroraGroup.visible = false;
    if (earthGroup) earthGroup.visible = false;
    if (dustRing) dustRing.visible = false;
    if (shieldMovieGroup) shieldMovieGroup.visible = false;
    if (massScaleGroup) massScaleGroup.visible = false;
    if (milkyWaySky) milkyWaySky.visible = true;
    for (var msClr = 0; msClr < 4; msClr++) {
      moonShadowUniform[msClr].w = 0;
    }

    if (tSec < INTRO_ACT1_END) {
      // Act 1 (0..5.60s): Serene level Solar System flythrough (no camera roll, spaced planets, zero Mercury crossing!)
      solarIntroGroup.visible = true;
      if (introStarfield) {
        introStarfield.visible = true;
        if (introStarfield.material && introStarfield.material.uniforms && introStarfield.material.uniforms.uOpacity) {
          introStarfield.material.uniforms.uOpacity.value = 1.0;
        }
        introStarfield.rotation.set(0, 0, 0);
      }
      if (introCardEl) introCardEl.style.opacity = '0';
      if (milkyWaySky) milkyWaySky.rotation.set(0, 0, 0);
      if (starPoints) starPoints.visible = false;
      if (heroStars) heroStars.visible = false;
      introFlyGroup.visible = true;
      introMontageGroup.visible = false;
      introParadeGroup.visible = false;
      jupiterGroup.visible = false;
      if (titleMesh) titleMesh.visible = false;
      if (sunGroup) sunGroup.visible = false;

      if (introSunShaderMat) {
        introSunShaderMat.uniforms.uTime.value = tSec;
        introSunShaderMat.uniforms.uFade.value = 1.0;
      }
      if (introSunRaysMesh) introSunRaysMesh.rotation.z = tSec * 0.06;
      if (introAsteroidGroup) introAsteroidGroup.rotation.y = tSec * 0.022;
      if (introSpeedDust) introSpeedDust.rotation.z = tSec * 0.03;

      var flyF = Math.min(1, tSec / (INTRO_ACT1_END - 0.10));
      var zProg = Math.pow(flyF, 1.14);
      var camZ = 345.0 - zProg * 660.0; // Stops at -315, cleanly ahead of Mercury (-288 passed on right) and Sun (-390)
      var helixEnv = Math.sin(flyF * Math.PI) * (1.0 - flyF * 0.76);
      var isFlying = offlineRenderMode || introState === 'playing';
      var camX = !isFlying ? Math.sin(simTime * 0.40) * 0.9 : Math.sin(flyF * Math.PI * 2.0) * 14.0 * helixEnv;
      var camY = !isFlying ? Math.cos(simTime * 0.30) * 0.5 : Math.cos(flyF * Math.PI * 1.5) * 4.5 * helixEnv;
      var flyFov = 42.0 + flyF * 10.0;

      camera.up.set(0, 1, 0);
      camera.position.set(camX, camY, camZ);
      camera.lookAt(0, 0, -390);
      if (Math.abs(camera.fov - flyFov) > 0.05) {
        camera.fov = flyFov;
        camera.updateProjectionMatrix();
      }

      if (introFlashEl) {
        var fIn = tSec > (INTRO_ACT1_END - 0.35) ? smootherstep(INTRO_ACT1_END - 0.35, INTRO_ACT1_END, tSec) * 0.85 : 0;
        introFlashEl.style.opacity = fIn.toFixed(3);
      }
      if (introTitleEl) {
        introTitleEl.style.opacity = '0';
        introTitleEl.classList.remove('is-showcase', 'is-parade');
      }
    } else if (tSec < INTRO_ACT2_END) {
      // Act 2 (5.60..28.70s): 7 Planets x 3.30s Dual-Planet Continuous 3D Shadow-Eclipse Sweep + Solar Smash Telemetry Card
      solarIntroGroup.visible = true;
      if (introStarfield) {
        introStarfield.visible = true;
        if (introStarfield.material && introStarfield.material.uniforms && introStarfield.material.uniforms.uOpacity) {
          introStarfield.material.uniforms.uOpacity.value = 1.0;
        }
      }
      if (starPoints) starPoints.visible = false;
      if (heroStars) heroStars.visible = false;
      introFlyGroup.visible = false;
      introMontageGroup.visible = true;
      introParadeGroup.visible = false;
      jupiterGroup.visible = false;
      if (titleMesh) titleMesh.visible = false;
      if (sunGroup) sunGroup.visible = false;

      if (introFlashEl) {
        var fOut = tSec < (INTRO_ACT1_END + 0.38) ? (1.0 - smootherstep(INTRO_ACT1_END, INTRO_ACT1_END + 0.38, tSec)) * 0.85 : 0;
        introFlashEl.style.opacity = Math.max(0, fOut).toFixed(3);
      }

      var mTime = tSec - INTRO_ACT1_END;
      var act2Span = INTRO_ACT2_END - INTRO_ACT1_END;
      var numP = INTRO_MONTAGE_PLANETS.length;
      var halfTr = INTRO_TRANS_DUR * 0.5;
      var mCx = 1.15;
      var mCy = -0.05;

      // Continuous starfield & Milky Way drift across all 7 planets (zero jump at match-cut seams!)
      if (introStarfield) {
        introStarfield.rotation.y = mTime * 0.045;
        introStarfield.rotation.x = Math.sin(mTime * 0.18) * 0.035;
      }
      if (milkyWaySky) {
        milkyWaySky.rotation.y = mTime * 0.045;
      }

      // Single continuous, steady 23-second push-in (ZERO zoom pulsing per planet!)
      var act2Progress = Math.max(0, Math.min(1, mTime / act2Span));
      var camDist = 15.8 - act2Progress * 0.8;

      camera.up.set(0, 1, 0);
      camera.position.set(0.0, 0.0, camDist);
      camera.lookAt(0.0, mCy, 0.0);
      if (Math.abs(camera.fov - 38) > 0.05) {
        camera.fov = 38;
        camera.updateProjectionMatrix();
      }

      // Determine dual-planet shadow sweep state from mTime
      var idxA = Math.min(numP - 1, Math.max(0, Math.floor(mTime / INTRO_BEAT_DUR)));
      var idxB = idxA;
      var shadowActive = 0.0;
      var shadowLead = -2.0;
      var shadowTrail = -5.0;
      var sphereAlpha = 1.0;

      var matchedTrans = false;
      for (var bi = 0; bi < numP - 1; bi++) {
        var bnd = (bi + 1) * INTRO_BEAT_DUR;
        if (mTime >= bnd - halfTr && mTime < bnd + halfTr) {
          var tr = (mTime - (bnd - halfTr)) / INTRO_TRANS_DUR;
          shadowActive = 1.0;
          if (tr < 0.44) {
            var pA = tr / 0.44;
            var eA = pA * 0.45 + smootherstep(0.0, 1.0, pA) * 0.55;
            shadowLead = -1.35 + eA * 2.85;
            shadowTrail = -5.0;
          } else if (tr <= 0.56) {
            shadowLead = 5.0;
            shadowTrail = -5.0;
          } else {
            var pB = (tr - 0.56) / 0.44;
            var eB = pB * 0.45 + smootherstep(0.0, 1.0, pB) * 0.55;
            shadowLead = 5.0;
            shadowTrail = -0.95 + eB * 2.45;
          }
          idxA = bi;
          idxB = bi + 1;
          matchedTrans = true;
          break;
        }
      }

      if (!matchedTrans && mTime > (act2Span - 0.95)) {
        var exTr = Math.max(0, Math.min(1, (mTime - (act2Span - 0.95)) / 0.76));
        shadowActive = 2.0;
        shadowLead = -1.35 + smootherstep(0.0, 1.0, exTr) * 2.95;
        shadowTrail = -5.0;
        idxA = numP - 1;
        idxB = numP - 1;
        sphereAlpha = 1.0 - smootherstep(act2Span - 0.18, act2Span - 0.02, mTime);
      }

      var specA = INTRO_MONTAGE_PLANETS[idxA];
      var specB = INTRO_MONTAGE_PLANETS[idxB];

      function computeMontageLightAndSpin(idx, spec) {
        var pTime = mTime - idx * INTRO_BEAT_DUR;
        var pNorm = pTime / INTRO_BEAT_DUR;
        var clNorm = Math.max(-0.3, Math.min(1.3, pNorm));
        var driftX = Math.sin(clNorm * Math.PI) * 0.06;
        var sVec = new THREE.Vector3(
          spec.sunDir[0] + driftX,
          spec.sunDir[1],
          spec.sunDir[2] - driftX * 0.4
        ).normalize();
        return {
          pTime: pTime,
          pNorm: pNorm,
          spin: spec.spinBase + pNorm * spec.spinRate,
          sunDir: sVec
        };
      }

      var stA = computeMontageLightAndSpin(idxA, specA);
      var stB = (idxB !== idxA) ? computeMontageLightAndSpin(idxB, specB) : stA;

      introMontageMesh.visible = true;
      introMontageMesh.position.set(mCx, mCy, 0.0);
      introMontageMesh.scale.setScalar(specA.radius);

      introMontageAtmo.visible = true;
      introMontageAtmo.position.set(mCx, mCy, 0.0);
      introMontageAtmo.scale.setScalar(specA.radius);
      introMontageAtmoMat.uniforms.uColor.value.setRGB(specA.atmo[0], specA.atmo[1], specA.atmo[2]);
      introMontageAtmoMat.uniforms.uColorB.value.setRGB(specB.atmo[0], specB.atmo[1], specB.atmo[2]);
      introMontageAtmoMat.uniforms.uIntensity.value = specA.key === 'mercury' ? 0.0 : specA.atmoGain * 0.62;
      introMontageAtmoMat.uniforms.uIntensityB.value = specB.key === 'mercury' ? 0.0 : specB.atmoGain * 0.62;
      introMontageAtmoMat.uniforms.uSunDir.value.copy(stA.sunDir);
      introMontageAtmoMat.uniforms.uSunDirB.value.copy(stB.sunDir);
      introMontageAtmoMat.uniforms.uPlanetCenter.value.set(mCx, mCy, 0.0);
      introMontageAtmoMat.uniforms.uPlanetRadius.value = specA.radius;
      introMontageAtmoMat.uniforms.uShadowActive.value = shadowActive;
      introMontageAtmoMat.uniforms.uShadowLead.value = shadowLead;
      introMontageAtmoMat.uniforms.uShadowTrail.value = shadowTrail;

      var uM = introMontageMat.uniforms;
      uM.uMapA.value = introTexMap[specA.key];
      uM.uMapB.value = introTexMap[specB.key];
      uM.uSunDirA.value.copy(stA.sunDir);
      uM.uSunDirB.value.copy(stB.sunDir);
      uM.uSpinA.value = stA.spin;
      uM.uSpinB.value = stB.spin;
      uM.uBumpA.value = specA.bump;
      uM.uBumpB.value = specB.bump;
      uM.uIsEarthA.value = specA.isEarth;
      uM.uIsEarthB.value = specB.isEarth;
      uM.uAtmoGainA.value = specA.atmoGain;
      uM.uAtmoGainB.value = specB.atmoGain;
      uM.uSpecGainA.value = specA.specGain;
      uM.uSpecGainB.value = specB.specGain;
      uM.uAmbA.value = specA.amb;
      uM.uAmbB.value = specB.amb;
      uM.uTermWarmthA.value = specA.termWarmth !== undefined ? specA.termWarmth : 0.0;
      uM.uTermWarmthB.value = specB.termWarmth !== undefined ? specB.termWarmth : 0.0;
      uM.uDetailMixA.value = specA.detailMix !== undefined ? specA.detailMix : 0.0;
      uM.uDetailMixB.value = specB.detailMix !== undefined ? specB.detailMix : 0.0;
      uM.uAtmoA.value.set(specA.atmo[0], specA.atmo[1], specA.atmo[2]);
      uM.uAtmoB.value.set(specB.atmo[0], specB.atmo[1], specB.atmo[2]);
      uM.uHasRingShadowA.value = (specA.ring === 'saturn') ? 1.0 : 0.0;
      uM.uHasRingShadowB.value = (specB.ring === 'saturn') ? 1.0 : 0.0;
      uM.uPlanetCenter.value.set(mCx, mCy, 0.0);
      uM.uPlanetRadius.value = specA.radius;
      uM.uSphereAlpha.value = sphereAlpha;
      uM.uShadowActive.value = shadowActive;
      uM.uShadowLead.value = shadowLead;
      uM.uShadowTrail.value = shadowTrail;

      // Configure Rings (supports simultaneous exiting A ring + entering B ring during Saturn -> Uranus -> Neptune!)
      introMontageRing.visible = false;
      introMontageUranusRing.visible = false;
      introMontageNeptuneRing.visible = false;

      function applyRingSpec(ringKey, ringMesh, ringMat, tex, baseRotX, rotY, rotZ, spec, st, shMode) {
        var rInRaw = Math.max(0, Math.min(1, (st.pTime - 0.12) / 1.06));
        var rInEase = 1.0 - Math.pow(1.0 - rInRaw, 2.8);
        var exStart = (spec.key === 'neptune') ? 2.35 : 2.52;
        var exEnd = (spec.key === 'neptune') ? 2.98 : 3.14;
        var rOutRaw = 1.0 - smootherstep(exStart, exEnd, st.pTime);
        var ringReveal = rInEase * rOutRaw;
        if (ringReveal < 0.002) {
          ringMesh.visible = false;
          return;
        }

        var tiltDrift = Math.sin(Math.max(0, Math.min(1, st.pNorm)) * Math.PI) * 0.04;
        var unfurlScale = 0.78 + 0.22 * rInEase;
        var openTilt = (1.0 - rInEase) * 0.16;

        ringMesh.visible = true;
        ringMesh.position.set(mCx, mCy, 0.0);
        ringMesh.scale.setScalar(spec.radius * unfurlScale);
        ringMesh.rotation.set(baseRotX + tiltDrift + openTilt, rotY, rotZ);

        ringMat.uniforms.uMap.value = tex;
        ringMat.uniforms.uPlanetCenter.value.set(mCx, mCy, 0.0);
        ringMat.uniforms.uPlanetRadius.value = spec.radius;
        ringMat.uniforms.uSunDir.value.copy(st.sunDir);
        ringMat.uniforms.uGate.value = 1.0;
        ringMat.uniforms.uShadowMode.value = shMode;
        ringMat.uniforms.uShadowLead.value = shadowLead;
        ringMat.uniforms.uShadowTrail.value = shadowTrail;
        ringMat.uniforms.uRingReveal.value = ringReveal;
        ringMat.uniforms.uRingPhaseOffset.value = (ringKey === 'uranus') ? 0.42 : 0.18;

        if (ringKey === 'saturn') {
          var ringN = new THREE.Vector3(0, 0, 1).applyEuler(ringMesh.rotation).normalize();
          if (spec === specA) uM.uRingNormalA.value.copy(ringN);
          if (spec === specB) uM.uRingNormalB.value.copy(ringN);
        }
      }

      if (specA.ring === 'saturn') {
        applyRingSpec('saturn', introMontageRing, introMontageRingMat, introSaturnRingTex, -1.26, 0.10, -0.18, specA, stA, shadowActive > 0.5 ? 1.0 : 0.0);
      } else if (shadowActive === 1.0 && specB.ring === 'saturn') {
        applyRingSpec('saturn', introMontageRing, introMontageRingMat, introSaturnRingTex, -1.26, 0.10, -0.18, specB, stB, 2.0);
      }

      if (specA.ring === 'uranus') {
        applyRingSpec('uranus', introMontageUranusRing, introMontageUranusRingMat, introUranusRingTex, 0.35, 0.25, 1.38, specA, stA, shadowActive > 0.5 ? 1.0 : 0.0);
      } else if (shadowActive === 1.0 && specB.ring === 'uranus') {
        applyRingSpec('uranus', introMontageUranusRing, introMontageUranusRingMat, introUranusRingTex, 0.35, 0.25, 1.38, specB, stB, 2.0);
      }

      if (specA.ring === 'neptune') {
        applyRingSpec('neptune', introMontageNeptuneRing, introMontageNeptuneRingMat, introNeptuneRingTex, -1.26, 0.34, 0.22, specA, stA, shadowActive > 0.5 ? 1.0 : 0.0);
      } else if (shadowActive === 1.0 && specB.ring === 'neptune') {
        applyRingSpec('neptune', introMontageNeptuneRing, introMontageNeptuneRingMat, introNeptuneRingTex, -1.26, 0.34, 0.22, specB, stB, 2.0);
      }

      if (introTitleEl) {
        introTitleEl.style.opacity = '0';
        introTitleEl.classList.remove('is-showcase', 'is-parade');
      }
      if (introCardEl) {
        var activeLabelIdx = Math.min(numP - 1, Math.max(0, Math.floor(mTime / INTRO_BEAT_DUR)));
        var lblSpec = INTRO_MONTAGE_PLANETS[activeLabelIdx];
        var lblT = Math.max(0, Math.min(1, (mTime - activeLabelIdx * INTRO_BEAT_DUR) / INTRO_BEAT_DUR));
        var cardIdxStr = '0' + (activeLabelIdx + 1) + ' / 0' + numP;
        if (introCardIdxEl && introCardIdxEl.textContent !== cardIdxStr) introCardIdxEl.textContent = cardIdxStr;
        if (introCardTagEl && introCardTagEl.textContent !== lblSpec.tag) introCardTagEl.textContent = lblSpec.tag;
        if (introCardNameEl && introCardNameEl.textContent !== lblSpec.label) introCardNameEl.textContent = lblSpec.label;
        if (introCardGhostEl && introCardGhostEl.textContent !== lblSpec.desc) introCardGhostEl.textContent = lblSpec.desc;
        if (lblSpec.accent) introCardEl.style.setProperty('--planet-accent', lblSpec.accent);

        var tIn = smootherstep(0.06, 0.16, lblT);
        var tOut = 1.0 - smootherstep(0.80, 0.91, lblT);
        var cOp = tIn * tOut;
        var cShiftY = (1.0 - smootherstep(0.06, 0.18, lblT)) * 12.0 - smootherstep(0.79, 0.91, lblT) * 6.0;
        introCardEl.style.opacity = cOp.toFixed(3);
        introCardEl.style.transform = 'translateY(' + cShiftY.toFixed(1) + 'px)';

        var typeProg = Math.max(0, Math.min(1, (lblT - 0.12) / 0.42));
        var fullDesc = lblSpec.desc || '';
        var charCount = Math.floor(typeProg * fullDesc.length + 0.0001);
        var shownText = fullDesc.slice(0, charCount);
        if (introCardTypedEl && introCardTypedEl.textContent !== shownText) {
          introCardTypedEl.textContent = shownText;
        }
        if (introCardCursorEl) {
          if (typeProg <= 0.01) {
            introCardCursorEl.style.opacity = '0';
          } else if (typeProg < 1.0) {
            introCardCursorEl.style.opacity = '1';
          } else {
            introCardCursorEl.style.opacity = (Math.floor(mTime * 4.6) % 2 === 0) ? '0.92' : '0.12';
          }
        }
      }
    } else if (tSec < INTRO_ACT4A_END) {
      // Act 3 (28.70..36.10s) Left-Shifted Sequential Planet Parade + Phase 4A (36.10..37.75s) Seamless Dive onto Parade Jupiter!
      if (introCardEl) introCardEl.style.opacity = '0';
      solarIntroGroup.visible = true;
      var act2Span3 = INTRO_ACT2_END - INTRO_ACT1_END;
      var diveBlend = tSec >= INTRO_ACT3_END ? smootherstep(INTRO_ACT3_END, INTRO_ACT4A_END, tSec) : 0.0;
      if (introStarfield) {
        var sfOp = 1.0 - smootherstep(0.08, 0.92, diveBlend);
        introStarfield.visible = sfOp > 0.01;
        if (introStarfield.material && introStarfield.material.uniforms && introStarfield.material.uniforms.uOpacity) {
          introStarfield.material.uniforms.uOpacity.value = sfOp;
        }
        introStarfield.rotation.y = act2Span3 * 0.045 + (tSec - INTRO_ACT2_END) * 0.006;
        introStarfield.rotation.x = Math.sin(act2Span3 * 0.18) * 0.035 * (1.0 - smootherstep(INTRO_ACT2_END, INTRO_ACT2_END + 1.5, tSec));
      }
      if (milkyWaySky) {
        milkyWaySky.rotation.y = (act2Span3 * 0.045) * (1.0 - diveBlend);
      }
      var starCross = tSec >= INTRO_ACT3_END ? smootherstep(0.15, 0.98, diveBlend) : 0.0;
      if (starPoints) {
        starPoints.visible = starCross > 0.01;
        if (starPoints.material.uniforms && starPoints.material.uniforms.uOpacity) starPoints.material.uniforms.uOpacity.value = 0.78 * starCross;
        starPoints.rotation.y = 0;
      }
      if (heroStars) {
        heroStars.visible = starCross > 0.01;
        if (heroStars.material.uniforms && heroStars.material.uniforms.uOpacity) heroStars.material.uniforms.uOpacity.value = 0.85 * starCross;
        heroStars.rotation.y = 0;
      }
      introFlyGroup.visible = false;
      introMontageGroup.visible = false;
      introParadeGroup.visible = true;
      jupiterGroup.visible = false;
      if (titleMesh) titleMesh.visible = false;
      if (sunGroup) sunGroup.visible = false;

      var sunBloom = smootherstep(INTRO_ACT2_END, INTRO_ACT2_END + 0.75, tSec);
      var otherFade = tSec < (INTRO_ACT3_END + 0.05) ? 1.0 : Math.max(0.0, 1.0 - smootherstep(INTRO_ACT3_END + 0.05, INTRO_ACT4A_END - 0.30, tSec));
      var sunVis = sunBloom * otherFade;
      if (introParadeSunMat) {
        introParadeSunMat.uniforms.uTime.value = tSec;
        introParadeSunMat.uniforms.uFade.value = sunVis;
      }
      if (introParadeSunRaysMesh) introParadeSunRaysMesh.rotation.z = (tSec - INTRO_ACT2_END) * 0.06;
      if (introParadeSunGlowMat) introParadeSunGlowMat.opacity = sunVis;
      if (introParadeSunCoronaMat) introParadeSunCoronaMat.opacity = sunVis;
      if (introParadeSunRaysMat) introParadeSunRaysMat.opacity = 0.28 * sunVis;
      if (introParadeSunFlareMat) introParadeSunFlareMat.opacity = 0.20 * sunVis;

      var arcFade = smootherstep(INTRO_ACT2_END + 0.25, INTRO_ACT2_END + 2.00, tSec) * otherFade;
      for (var ai2 = 0; ai2 < introParadeArcs.length; ai2++) {
        introParadeArcs[ai2].mat.opacity = introParadeArcs[ai2].baseOp * arcFade;
      }

      var pSunDiveEnd = new THREE.Vector3(-26.0, 8.0, 6.0).normalize();
      for (var pi = 0; pi < introParadePlanets.length; pi++) {
        var pp = introParadePlanets[pi];
        var tStart = INTRO_ACT2_END + 0.20 + pp.idx * 0.42;
        var raw = Math.max(0, Math.min(1, (tSec - tStart) / 1.65));
        var em = 1.0 - Math.pow(1.0 - raw, 3.6);
        var pVis = pp.isJup ? (raw > 0.001) : (raw > 0.001 && otherFade > 0.01);
        pp.group.visible = pVis;
        pp.group.position.lerpVectors(pp.startPos, pp.endPos, em);
        pp.group.position.y += Math.sin(em * Math.PI) * (1.2 + (pi % 2) * 0.5);
        pp.group.position.z += Math.sin(em * Math.PI) * 3.5;

        if (!pp.isJup && diveBlend > 0.001) {
          var awaySign = pp.idx < 4 ? -1.0 : 1.0;
          pp.group.position.x += awaySign * diveBlend * 12.0;
        }
        pp.mesh.rotation.y = pp.isJup
          ? (tSec - INTRO_DURATION) * 0.04
          : ((tSec - INTRO_ACT2_END) * 0.16 + pi * 0.45);

        if (pp.isJup && pp.mat && pp.mat.uniforms) {
          var pSunParade = new THREE.Vector3(
            PARADE_SUN_POS[0] - pp.group.position.x,
            PARADE_SUN_POS[1] - pp.group.position.y,
            PARADE_SUN_POS[2] - pp.group.position.z
          ).normalize().add(new THREE.Vector3(0.0, 0.14, 0.34)).normalize();
          pp.mat.uniforms.uSunDir.value.copy(pSunParade).lerp(pSunDiveEnd, diveBlend).normalize();
          pp.mat.uniforms.uSunInt.value = 1.56 + (1.45 - 1.56) * diveBlend;
          pp.mat.uniforms.uBoost.value = highContrastMode ? 1.18 : 1.0;
          pp.mat.uniforms.uThermal.value = 0;
          pp.mat.uniforms.uTime.value = tSec;
          if (pp.haloMat) pp.haloMat.opacity = 0.26 * diveBlend;
        } else if (pp.mat && pp.mat.uniforms) {
          if (pp.mat.uniforms.uSpin) pp.mat.uniforms.uSpin.value = (tSec - INTRO_ACT2_END) * 0.04;
          if (pp.mat.uniforms.uFade) pp.mat.uniforms.uFade.value = otherFade;
          pp.mat.uniforms.uSunPos.value.set(PARADE_SUN_POS[0], PARADE_SUN_POS[1], PARADE_SUN_POS[2]);
        }
        if (pp.atmoMat) {
          pp.atmoMat.uniforms.uIntensity.value = (pp.idx === 2 ? 0.86 : 0.46) * otherFade;
        }
        if (pp.ringMat) {
          pp.ringMat.uniforms.uPlanetCenter.value.copy(pp.group.position);
          pp.ringMat.uniforms.uSunDir.value.set(PARADE_SUN_POS[0], PARADE_SUN_POS[1], PARADE_SUN_POS[2]).sub(pp.group.position).normalize().add(new THREE.Vector3(0, 0.16, 0.44)).normalize();
          pp.ringMat.uniforms.uGate.value = smootherstep(0.0, 0.12, raw) * otherFade;
        }
      }

      if (tSec < INTRO_ACT3_END) {
        var pf = smootherstep(INTRO_ACT2_END, INTRO_ACT2_END + 5.20, tSec);
        var cX = 6.5 + (10.5 - 6.5) * pf;
        var cY = 2.1 + (2.4 - 2.1) * pf;
        var cZ = 56.5 + (62.5 - 56.5) * pf;
        var lX = 8.8 + (10.5 - 8.8) * pf;
        var lY = -1.1 + (-1.2 - (-1.1)) * pf;

        camera.up.set(0, 1, 0);
        camera.position.set(cX, cY, cZ);
        camera.lookAt(lX, lY, 0);
        if (Math.abs(camera.fov - 40.0) > 0.05) {
          camera.fov = 40.0;
          camera.updateProjectionMatrix();
        }
        if (introFlashEl) introFlashEl.style.opacity = '0';
        if (introTitleEl) {
          introTitleEl.classList.remove('is-showcase');
          introTitleEl.classList.add('is-parade');
          if (introTitleEl.textContent !== 'СОЛНЕЧНАЯ\nСИСТЕМА') introTitleEl.textContent = 'СОЛНЕЧНАЯ\nСИСТЕМА';
          var sysOp = smootherstep(INTRO_ACT2_END + 2.10, INTRO_ACT2_END + 3.00, tSec) * (1.0 - smootherstep(INTRO_ACT3_END - 0.70, INTRO_ACT3_END - 0.05, tSec));
          introTitleEl.style.opacity = sysOp.toFixed(3);
          introTitleEl.style.transform = 'translateY(' + ((1.0 - pf) * 8.0).toFixed(1) + 'px)';
        }
      } else {
        // Phase 4A (36.10..37.75s): Continuous seamless dive onto Parade Jupiter — ZERO flash!
        var df = smootherstep(INTRO_ACT3_END, INTRO_ACT4A_END, tSec);
        var endCamX = PARADE_JUP_END[0];
        var endCamY = PARADE_JUP_END[1] + PARADE_JUP_R * 0.12;
        var endCamZ = PARADE_JUP_END[2] + PARADE_JUP_R * 2.78;
        var dX = 10.5 + (endCamX - 10.5) * df + Math.sin(df * Math.PI) * -2.2;
        var dY = 2.4 + (endCamY - 2.4) * df;
        var dZ = 62.5 + (endCamZ - 62.5) * df;
        var dlX = 10.5 + (PARADE_JUP_END[0] - 10.5) * df;
        var dlY = -1.2 + (PARADE_JUP_END[1] - (-1.2)) * df;
        var dlZ = 0.0 + (PARADE_JUP_END[2] - 0.0) * df;
        var dFov = 40.0 + (38.0 - 40.0) * df;

        camera.up.set(0, 1, 0);
        camera.position.set(dX, dY, dZ);
        camera.lookAt(dlX, dlY, dlZ);
        if (Math.abs(camera.fov - dFov) > 0.05) {
          camera.fov = dFov;
          camera.updateProjectionMatrix();
        }
        if (introTitleEl) {
          introTitleEl.style.opacity = '0';
          introTitleEl.classList.remove('is-parade');
        }
        if (introFlashEl) introFlashEl.style.opacity = '0';
      }
    } else {
      // Act 4B (37.75..40.00s): Continuous orbital ascent over luminous 4K/8K Jupiter -> exact Slide 1!
      if (introCardEl) introCardEl.style.opacity = '0';
      solarIntroGroup.visible = false;
      if (milkyWaySky) milkyWaySky.rotation.set(0, 0, 0);
      jupiterGroup.visible = true;
      if (jupiterAtmoShell) jupiterAtmoShell.visible = true;
      if (jupiterFull) jupiterFull.rotation.y = (tSec - INTRO_DURATION) * 0.04;
      if (sunGroup) sunGroup.visible = true;
      if (starPoints) {
        starPoints.visible = true;
        if (starPoints.material.uniforms && starPoints.material.uniforms.uOpacity) starPoints.material.uniforms.uOpacity.value = 0.78;
        starPoints.rotation.y = 0;
      }
      if (heroStars) {
        heroStars.visible = true;
        if (heroStars.material.uniforms && heroStars.material.uniforms.uOpacity) heroStars.material.uniforms.uOpacity.value = 0.85;
        heroStars.rotation.y = 0;
      }
      if (introTitleEl) {
        introTitleEl.style.opacity = '0';
        introTitleEl.classList.remove('is-showcase', 'is-parade');
      }
      if (introFlashEl) introFlashEl.style.opacity = '0';

      var fAsc = smootherstep(INTRO_ACT4A_END, INTRO_DURATION - 0.05, tSec);
      var fLight = smootherstep(INTRO_ACT4A_END, INTRO_DURATION - 0.50, tSec);
      var fTitle = smootherstep(INTRO_ACT4A_END + 0.85, INTRO_DURATION - 0.15, tSec);

      camRig.px = 0;
      camRig.py = 1.2 + (4.6 - 1.2) * fAsc;
      camRig.pz = 27.8 + (20.5 - 27.8) * fAsc;
      camRig.tx = 0;
      camRig.ty = 0.0 + (8.85 - 0.0) * fAsc;
      camRig.tz = 0;
      camRig.fov = 38.0 + (36.0 - 38.0) * fAsc;
      camRig.sunX = -26.0 + (-24.0 - (-26.0)) * fLight;
      camRig.sunY = 8.0 + (16.0 - 8.0) * fLight;
      camRig.sunZ = 6.0 + (12.0 - 6.0) * fLight;
      camRig.sunInt = 1.45 + (1.52 - 1.45) * fLight;
      camRig.thermalInt = 0;
      camRig.titleY = 9.05 + (10.65 - 9.05) * fTitle;
      camRig.titleAlpha = fTitle;

      camera.up.set(0, 1, 0);
      camera.position.set(camRig.px, camRig.py, camRig.pz);
      camera.lookAt(camRig.tx, camRig.ty, camRig.tz);
      if (Math.abs(camera.fov - camRig.fov) > 0.05) {
        camera.fov = camRig.fov;
        camera.updateProjectionMatrix();
      }
      var sl3 = scene.getObjectByName('sunLight');
      if (sl3) {
        sl3.position.set(camRig.sunX, camRig.sunY, camRig.sunZ);
        sl3.intensity = camRig.sunInt;
      }
      for (var sm3 = 0; sm3 < jupiterShaderMats.length; sm3++) {
        var u3 = jupiterShaderMats[sm3].uniforms;
        u3.uSunDir.value.set(camRig.sunX, camRig.sunY, camRig.sunZ).normalize();
        u3.uSunInt.value = camRig.sunInt;
        u3.uBoost.value = highContrastMode ? 1.18 : 1.0;
        u3.uThermal.value = 0;
        u3.uTime.value = tSec;
      }
      if (titleMesh && titleMat) {
        titleMesh.position.y = camRig.titleY;
        titleMat.opacity = camRig.titleAlpha;
        titleMesh.visible = camRig.titleAlpha > 0.005;
      }
    }
  }

  function finishIntroPlayback() {
    if (introTween) {
      introTween.kill();
      introTween = null;
    }
    introState = 'done';
    introRig.t = INTRO_DURATION;
    renderPaused = false;
    if (solarIntroGroup) solarIntroGroup.visible = false;
    if (introStarfield) introStarfield.rotation.set(0, 0, 0);
    if (milkyWaySky) milkyWaySky.rotation.set(0, 0, 0);
    if (starPoints) {
      starPoints.visible = true;
      if (starPoints.material.uniforms && starPoints.material.uniforms.uOpacity) starPoints.material.uniforms.uOpacity.value = 0.78;
    }
    if (heroStars) {
      heroStars.visible = true;
      if (heroStars.material.uniforms && heroStars.material.uniforms.uOpacity) heroStars.material.uniforms.uOpacity.value = 0.85;
    }
    jupiterGroup.visible = true;
    if (jupiterAtmoShell) jupiterAtmoShell.visible = true;
    if (jupiterFull) jupiterFull.rotation.y = 0;
    if (introOverlayEl) introOverlayEl.classList.remove('is-visible');
    if (introTitleEl) {
      introTitleEl.style.opacity = '0';
      introTitleEl.classList.remove('is-showcase', 'is-parade');
    }
    if (introCardEl) introCardEl.style.opacity = '0';
    if (introFlashEl) introFlashEl.style.opacity = '0';
    document.body.classList.remove('is-intro-active');
    flyTo(0, 0, true);
    if (introOnDone) {
      var cb = introOnDone;
      introOnDone = null;
      cb();
    }
  }

  function evalCometState(u, out) {
    var impactU = 0.72;
    var raw = Math.max(0, Math.min(1, u / impactU));
    var s = Math.pow(raw, 1.06);
    var res = out || { pos: new THREE.Vector3(), tan: new THREE.Vector3(), s: 0 };
    cometFullCurve.getPointAt(s, res.pos);
    cometFullCurve.getTangentAt(s, res.tan).normalize();
    res.s = s;
    return res;
  }

  function setCinemaHud(dimmed, label) {
    if (window.JupiterDeck3D && window.JupiterDeck3D.setCinemaHudDim) {
      window.JupiterDeck3D.setCinemaHudDim(dimmed, label);
    }
  }

  function stopCometShieldMovie() {
    if (shieldTween) {
      shieldTween.kill();
      shieldTween = null;
    }
    shieldMovie.active = false;
    shieldMovie.u = 1.0;
    setCinemaHud(false, '');
  }

  function startCometShieldMovie() {
    stopCometShieldMovie();
    camFlight.active = false;
    camBankRoll = 0;
    if (typeof gsap !== 'undefined') {
      gsap.killTweensOf(camRig);
      gsap.to(camRig, { thermalInt: 0, sunX: 22, sunY: 14, sunZ: 24, sunInt: 1.55, duration: 0.45, ease: 'power2.out' });
    } else {
      camRig.thermalInt = 0;
    }
    layerRig.heatAlpha = 0;

    if (typeof gsap === 'undefined') {
      shieldMovie.u = 1.0;
      return;
    }
    shieldMovie.active = true;
    shieldMovie.u = 0.0;
    setCinemaHud(true, 'ОПАСНЫЙ ОБЪЕКТ · КУРС ПРЯМО НА ЗЕМЛЮ');
    shieldTween = gsap.to(shieldMovie, {
      u: 1.0,
      duration: 10.0,
      ease: 'none',
      onUpdate: function () {
        var u = shieldMovie.u;
        if (u < 0.34) {
          setCinemaHud(true, 'ОПАСНЫЙ ОБЪЕКТ · КУРС ПРЯМО НА ЗЕМЛЮ');
        } else if (u < 0.71) {
          setCinemaHud(true, 'ГРАВИТАЦИЯ ЮПИТЕРА ИСКРИВЛЯЕТ ТРАЕКТОРИЮ');
        } else if (u < 0.87) {
          setCinemaHud(true, 'УДАР ПРИНЯТ · ЗЕМЛЯ СПАСЕНА');
        } else {
          setCinemaHud(false, '');
        }
      },
      onComplete: function () {
        shieldMovie.active = false;
        shieldMovie.u = 1.0;
        camBankRoll = 0;
        setCinemaHud(false, '');
        var tgt = getShotTarget(9, 4);
        Object.keys(tgt).forEach(function (k) { camRig[k] = tgt[k]; });
      }
    });
  }

  function projectPin(el, textEl, worldPos, label, maxRightRatio) {
    if (!el || !camera || !tmpProjVec) return;
    tmpProjVec.copy(worldPos);
    tmpProjVec.project(camera);
    if (tmpProjVec.z > 1 || tmpProjVec.z < -1) {
      el.classList.remove('is-visible');
      return;
    }
    var rx = (maxRightRatio || 0.45) * window.innerWidth;
    var minX = Math.max(132, el.offsetWidth ? Math.ceil(el.offsetWidth * 0.5) + 14 : 132);
    var cx = Math.min(rx, Math.max(minX, (tmpProjVec.x * 0.5 + 0.5) * window.innerWidth));
    var cy = Math.min(window.innerHeight * 0.84, Math.max(96, (-tmpProjVec.y * 0.5 + 0.5) * window.innerHeight));
    if (el._lastPx === undefined || Math.abs(cx - el._lastPx) > 0.1 || Math.abs(cy - el._lastPy) > 0.1) {
      el._lastPx = cx;
      el._lastPy = cy;
      el.style.setProperty('--px', cx.toFixed(1) + 'px');
      el.style.setProperty('--py', cy.toFixed(1) + 'px');
    }
    if (textEl && textEl.textContent !== label) textEl.textContent = label;
    el.classList.add('is-visible');
  }

  function updateAlienHorizonOcclusion() {
    if (!alienClipEl) {
      alienClipEl = document.getElementById('s14-alien-clip');
      alienWrapEl = document.getElementById('s14-alien-wrap');
      alienBubbleHostEl = document.getElementById('s14-bubble');
    }
    if (!alienClipEl || !camera || !jupiterGroup || !tmpLimbW) return;
    if (currentScene !== 12) {
      if (lastAlienClipPoly !== '') {
        alienClipEl.style.clipPath = '';
        alienClipEl.style.webkitClipPath = '';
        lastAlienClipPoly = '';
      }
      return;
    }

    var width = window.innerWidth || 1;
    var height = window.innerHeight || 1;
    if (Math.abs(camera.aspect - width / height) > 0.0005) {
      camera.aspect = width / height;
      camera.updateProjectionMatrix();
    }
    camera.updateMatrixWorld();

    var a = 10.01, b = 9.36, c = 10.01;
    var cx = jupiterGroup.position.x;
    var cy = jupiterGroup.position.y;
    var cz = jupiterGroup.position.z;

    var dx = camera.position.x - cx;
    var dy = camera.position.y - cy;
    var dz = camera.position.z - cz;
    var qx = dx / a, qy = dy / b, qz = dz / c;
    var qLen = Math.hypot(qx, qy, qz);
    if (qLen <= 1.02) return;

    var nx = qx / qLen, ny = qy / qLen, nz = qz / qLen;
    var cDist = 1 / qLen;
    var radS = Math.sqrt(Math.max(0, 1 - cDist * cDist));

    tmpLimbN.set(nx, ny, nz);
    if (Math.abs(ny) < 0.9) tmpLimbRef.set(0, 1, 0);
    else tmpLimbRef.set(1, 0, 0);
    tmpLimbU.crossVectors(tmpLimbRef, tmpLimbN).normalize();
    tmpLimbV.crossVectors(tmpLimbN, tmpLimbU);

    var nPts = limbPts.length;
    for (var i = 0; i < nPts; i++) {
      var ang = (i / nPts) * Math.PI * 2;
      var ca = Math.cos(ang) * radS;
      var sa = Math.sin(ang) * radS;
      var sxUnit = cDist * nx + ca * tmpLimbU.x + sa * tmpLimbV.x;
      var syUnit = cDist * ny + ca * tmpLimbU.y + sa * tmpLimbV.y;
      var szUnit = cDist * nz + ca * tmpLimbU.z + sa * tmpLimbV.z;
      tmpLimbW.set(cx + sxUnit * a, cy + syUnit * b, cz + szUnit * c);
      tmpLimbW.project(camera);
      limbPts[i].x = (tmpLimbW.x * 0.5 + 0.5) * width;
      limbPts[i].y = (-tmpLimbW.y * 0.5 + 0.5) * height;
    }

    var area = 0;
    for (var j = 0; j < nPts; j++) {
      var p1 = limbPts[j];
      var p2 = limbPts[(j + 1) % nPts];
      area += p1.x * p2.y - p2.x * p1.y;
    }
    if (area > 0) {
      limbPts.reverse();
    }

    var bIdx = 0, tIdx = 0;
    for (var m = 1; m < nPts; m++) {
      if (limbPts[m].y > limbPts[bIdx].y) bIdx = m;
      if (limbPts[m].y < limbPts[tIdx].y) tIdx = m;
    }

    var bottomY = Math.max(height + 120, limbPts[bIdx].y + 120);
    var parts = [
      '0px 0px',
      width.toFixed(1) + 'px 0px',
      width.toFixed(1) + 'px ' + bottomY.toFixed(1) + 'px',
      limbPts[bIdx].x.toFixed(1) + 'px ' + bottomY.toFixed(1) + 'px'
    ];
    for (var k = 0; k <= nPts; k++) {
      var pt = limbPts[(bIdx + k) % nPts];
      parts.push(pt.x.toFixed(1) + 'px ' + pt.y.toFixed(1) + 'px');
    }
    parts.push(
      limbPts[bIdx].x.toFixed(1) + 'px ' + bottomY.toFixed(1) + 'px',
      '0px ' + bottomY.toFixed(1) + 'px'
    );
    var poly = 'polygon(' + parts.join(', ') + ')';
    if (poly !== lastAlienClipPoly) {
      lastAlienClipPoly = poly;
      alienClipEl.style.clipPath = poly;
      alienClipEl.style.webkitClipPath = poly;
    }

    var horizonX = limbPts[tIdx].x;
    var horizonY = limbPts[tIdx].y;
    var minDim = Math.min(width, height);
    var alienSize = Math.round(Math.max(200, Math.min(430, minDim * 0.39)));
    var alienCenterX = horizonX - minDim * 0.145;
    var alienTop = horizonY - alienSize * 0.77;

    if (alienWrapEl) {
      var leftPx = Math.round(alienCenterX - alienSize * 0.5) + 'px';
      var topPx = Math.round(alienTop) + 'px';
      var sizePx = alienSize + 'px';
      if (alienWrapEl.style.width !== sizePx) alienWrapEl.style.width = sizePx;
      if (alienWrapEl.style.height !== sizePx) alienWrapEl.style.height = sizePx;
      if (alienWrapEl.style.left !== leftPx) alienWrapEl.style.left = leftPx;
      if (alienWrapEl.style.top !== topPx) alienWrapEl.style.top = topPx;
    }
    if (alienBubbleHostEl) {
      var bubbleLeftPx, bubbleTopPx;
      if (width <= 720) {
        bubbleLeftPx = Math.round(width * 0.09) + 'px';
        bubbleTopPx = Math.max(24, Math.round(alienTop - Math.max(105, minDim * 0.22))) + 'px';
      } else {
        bubbleLeftPx = Math.round(alienCenterX + alienSize * 0.45) + 'px';
        bubbleTopPx = Math.round(alienTop + alienSize * 0.19) + 'px';
      }
      if (alienBubbleHostEl.style.left !== bubbleLeftPx) alienBubbleHostEl.style.left = bubbleLeftPx;
      if (alienBubbleHostEl.style.top !== bubbleTopPx) alienBubbleHostEl.style.top = bubbleTopPx;
    }
  }

  function updateMissionHighlight() {
    var a = layerRig.missionsAlpha;
    for (var i = 0; i < missionLines.length; i++) {
      var ml = missionLines[i];
      var isSel = ml.id === selectedMissionId;
      ml.line.material.opacity = (isSel ? 0.98 : 0.24) * a;
      var sc = isSel ? 2.2 : 1.25;
      ml.probe.scale.set(sc, sc, 1);
    }
  }

  function configureShotLayers(sIdx, stIdx, prevScene, instant) {
    var wasGal = (prevScene === 6 || prevScene === 8);
    var isGal = (sIdx === 6 || sIdx === 8);
    var wasSwarm = (prevScene === 5);
    var isSwarm = (sIdx === 5);
    var wasEarth = (prevScene === 1 || prevScene === 2);
    var isScale = (sIdx === 1 && stIdx === 1);
    var isEarth = (sIdx === 1 && stIdx === 0) || sIdx === 2;

    jupSpinSpeed = 0.08;
    if (sIdx === 0) jupSpinSpeed = 0.04;
    else if (sIdx === 2) jupSpinSpeed = 0.36;
    else if (sIdx === 4 || (sIdx === 9 && (stIdx === 1 || stIdx === 4))) jupSpinSpeed = 0;

    var tgtL = {
      earthAlpha: isEarth ? 1 : 0,
      earthFly: isEarth ? 1 : (wasEarth && sIdx > 2 ? 2 : 0),
      scaleAlpha: isScale ? 1 : 0,
      beamProgress: sIdx === 2 ? 1 : 0,
      magnetoAlpha: 0,
      magnetoDraw: 0,
      auroraAlpha: 0,
      cutawayOpen: sIdx === 4 ? 1 : 0,
      swarmAlpha: isSwarm ? 1 : 0,
      swarmSpread: isSwarm ? 1.0 : 2.5,
      galileanAlpha: isGal ? 1 : 0,
      galileanApproach: isGal ? 1 : 0,
      galileanDepart: (!isGal && wasGal) ? 1 : 0,
      galOthersAlpha: (sIdx === 8) ? 0 : 1,
      europaOpen: (sIdx === 8 && stIdx === 2) ? 1 : 0,
      missionsAlpha: sIdx === 7 ? 1 : 0,
      missionsDraw: sIdx === 7 ? 1 : 0,
      baryAlpha: (sIdx === 9 && stIdx === 0) ? 1 : 0,
      grsAlpha: (sIdx === 9 && stIdx === 1) ? 1 : 0,
      polesAlpha: (sIdx === 9 && stIdx === 2) ? 1 : 0,
      heatAlpha: (sIdx === 9 && stIdx === 3) ? 1 : 0,
      sl9Alpha: (sIdx === 9 && stIdx === 4) ? 1 : 0,
      dustAlpha: (sIdx === 5 || sIdx === 7) ? 1 : 0
    };

    if (typeof gsap !== 'undefined') gsap.killTweensOf(layerRig);

    if (instant || typeof gsap === 'undefined') {
      Object.keys(tgtL).forEach(function (k) { layerRig[k] = tgtL[k]; });
      if (isScale) startMassScaleMovie(true, false);
      else stopMassScaleMovie();
      return;
    }

    if (isScale) {
      startMassScaleMovie(false, false);
    } else {
      stopMassScaleMovie();
    }

    if (isEarth && !wasEarth) layerRig.earthFly = 0;
    gsap.to(layerRig, {
      earthAlpha: tgtL.earthAlpha,
      earthFly: tgtL.earthFly,
      duration: isEarth ? 1.85 : 1.25,
      ease: 'power2.inOut'
    });

    gsap.to(layerRig, {
      magnetoAlpha: tgtL.magnetoAlpha,
      magnetoDraw: tgtL.magnetoDraw,
      auroraAlpha: tgtL.auroraAlpha,
      duration: 1.05,
      ease: 'power2.inOut'
    });

    if (sIdx === 4 && prevScene !== 4 && jupiterFull) {
      var targetCutRot = Math.PI * 0.24;
      var curRot = jupiterFull.rotation.y;
      var twoPi = Math.PI * 2;
      var nearestRot = curRot + ((((targetCutRot - curRot) % twoPi) + twoPi * 1.5) % twoPi - Math.PI);
      gsap.to(jupiterFull.rotation, { y: nearestRot, duration: 0.65, ease: 'power2.out' });
    }
    gsap.to(layerRig, {
      cutawayOpen: tgtL.cutawayOpen,
      duration: tgtL.cutawayOpen ? 1.85 : 1.05,
      delay: tgtL.cutawayOpen ? 0.35 : 0,
      ease: 'power3.inOut'
    });

    if (isSwarm && !wasSwarm) layerRig.swarmSpread = 2.6;
    gsap.to(layerRig, {
      swarmAlpha: tgtL.swarmAlpha,
      swarmSpread: tgtL.swarmSpread,
      dustAlpha: tgtL.dustAlpha,
      duration: isSwarm ? 1.95 : 1.15,
      ease: 'power2.out'
    });

    if (isGal && !wasGal) {
      layerRig.galileanApproach = 0;
      layerRig.galileanDepart = 0;
      gsap.to(layerRig, {
        galileanAlpha: 1,
        galileanApproach: 1,
        galOthersAlpha: tgtL.galOthersAlpha,
        duration: 2.2,
        ease: 'power3.out'
      });
    } else if (!isGal && wasGal) {
      layerRig.galileanDepart = 0;
      gsap.to(layerRig, {
        galileanAlpha: 0,
        galileanDepart: 1,
        galOthersAlpha: 1,
        duration: 1.35,
        ease: 'power2.in'
      });
    } else {
      gsap.to(layerRig, {
        galileanAlpha: tgtL.galileanAlpha,
        galOthersAlpha: tgtL.galOthersAlpha,
        duration: 1.0,
        ease: 'power2.inOut'
      });
    }

    gsap.to(layerRig, {
      missionsAlpha: tgtL.missionsAlpha,
      missionsDraw: tgtL.missionsDraw,
      duration: sIdx === 7 ? 2.25 : 1.0,
      ease: 'power2.inOut'
    });

    gsap.to(layerRig, {
      europaOpen: tgtL.europaOpen,
      baryAlpha: tgtL.baryAlpha,
      grsAlpha: tgtL.grsAlpha,
      polesAlpha: tgtL.polesAlpha,
      heatAlpha: tgtL.heatAlpha,
      sl9Alpha: tgtL.sl9Alpha,
      duration: 1.55,
      ease: 'power2.inOut'
    });
    gsap.to(layerRig, {
      scaleAlpha: tgtL.scaleAlpha,
      duration: isScale ? 1.10 : 1.25,
      ease: 'power2.inOut'
    });
    gsap.to(layerRig, {
      beamProgress: tgtL.beamProgress,
      duration: tgtL.beamProgress ? 1.65 : 0.6,
      delay: tgtL.beamProgress ? 0.75 : 0,
      ease: 'power2.out'
    });
  }

  function getShotTarget(sIdx, stIdx) {
    switch (sIdx) {
      case 0: // Swirling banded horizon + 3-row stacked "ЮПИТЕР" poster behind limb
        return { px: 0, py: 4.6, pz: 20.5, tx: 0, ty: 8.85, tz: 0, fov: 36, sunX: -24, sunY: 16, sunZ: 12, sunInt: 1.52, thermalInt: 0, titleY: 10.65, titleAlpha: 1 };
      case 1: // Scale (Earth vs Jupiter) OR Cosmic Mass Scale (7 planets vs Jupiter)
        return stIdx === 0
          ? { px: 13.4, py: 1.6, pz: 41.0, tx: 13.0, ty: -0.2, tz: 0, fov: 40, sunX: 24, sunY: 14, sunZ: 22, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 }
          : { px: 10.2, py: 3.0, pz: 46.5, tx: 10.0, ty: -0.3, tz: 0, fov: 40, sunX: 24, sunY: 16, sunZ: 22, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 2: // Camera turns left to reveal permanent Sun (-86, 15, -46) cleanly upper-left while Jupiter stays 26%..49%!
        return { px: 30.0, py: 4.0, pz: 50.0, tx: 10.5, ty: 1.5, tz: -4.0, fov: 48, sunX: -36, sunY: 14, sunZ: 14, sunInt: 1.60, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 3: // Chemistry & Star Threshold: close-up rich equatorial belts
        return { px: 9.8, py: -0.4, pz: 27.5, tx: 9.2, ty: -0.2, tz: 0, fov: 38, sunX: 18, sunY: 10, sunZ: 24, sunInt: 1.54, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 4: // Clear, well-margined Volumetric 3D Cutaway
        if (stIdx <= 2) return { px: 11.4, py: 5.2, pz: 45.5, tx: 11.2, ty: 0.0, tz: 0, fov: 38, sunX: 20, sunY: 18, sunZ: 26, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
        if (stIdx === 3) return { px: 10.8, py: 4.8, pz: 43.5, tx: 10.6, ty: 0.0, tz: 0, fov: 38, sunX: 20, sunY: 18, sunZ: 26, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
        return { px: 10.2, py: 4.2, pz: 41.5, tx: 10.0, ty: 0.0, tz: 0, fov: 38, sunX: 20, sunY: 18, sunZ: 26, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 5: // 115 moons swarm
        return { px: 20, py: 42, pz: 46, tx: 19, ty: 0, tz: 0, fov: 42, sunX: 30, sunY: 28, sunZ: 25, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 6: // Galilean moons tracked live
        return { px: 0, py: 6, pz: 38, tx: 0, ty: 0, tz: 0, fov: 40, sunX: 30, sunY: 18, sunZ: 28, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 7: // 11 Missions framed well ABOVE compact bottom .missions-deck!
        return { px: 4, py: 18, pz: 52, tx: 0, ty: -3.2, tz: 0, fov: 42, sunX: 24, sunY: 18, sunZ: 28, sunInt: 1.52, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 8: // Life? Tracked Europa
        return { px: 0, py: 2, pz: 26, tx: 0, ty: 0, tz: 0, fov: 36, sunX: 28, sunY: 14, sunZ: 26, sunInt: 1.54, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 9: // 5 Uniques: completely overhauled visualizers!
        if (stIdx === 0) return { px: -2.0, py: 56.0, pz: 24.0, tx: -10.0, ty: 0.0, tz: -6.0, fov: 44, sunX: -12, sunY: 18, sunZ: 22, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
        if (stIdx === 1) return { px: 5.5, py: -3.2, pz: 28.0, tx: 5.2, ty: -2.2, tz: 0, fov: 36, sunX: 16, sunY: 8, sunZ: 26, sunInt: 1.50, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
        if (stIdx === 2) {
          var isSouth = (poleMode === 'south');
          return { px: 8.8, py: isSouth ? -31.5 : 31.5, pz: 6.2, tx: 8.4, ty: isSouth ? -5.8 : 5.8, tz: 0, fov: 38, sunX: 20, sunY: isSouth ? -20 : 20, sunZ: 18, sunInt: 1.50, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
        }
        if (stIdx === 3) return { px: 11.8, py: 1.6, pz: 50.0, tx: 11.6, ty: 0.0, tz: 0, fov: 38, sunX: -24, sunY: 10, sunZ: -6, sunInt: 0.72, thermalInt: 1.0, titleY: 15.0, titleAlpha: 0 };
        return { px: 19.8, py: 2.0, pz: 55.0, tx: 18.2, ty: -1.0, tz: 0, fov: 42, sunX: 22, sunY: 14, sunZ: 24, sunInt: 1.55, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 10: // Finale crescent cleanly shifted right so bottom-left quote has pure black sky!
        return { px: -12.5, py: 0.6, pz: 26.5, tx: -8.2, ty: -1.8, tz: 0, fov: 38, sunX: -24, sunY: 8, sunZ: -20, sunInt: 1.85, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 11:
        return { px: 0, py: 3.5, pz: 40, tx: 0, ty: 0, tz: 0, fov: 40, sunX: 22, sunY: 14, sunZ: 20, sunInt: 1.38, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
      case 12:
      default:
        return { px: 0, py: 4.6, pz: 22.0, tx: 0, ty: 12.2, tz: 0, fov: 36, sunX: 16, sunY: 22, sunZ: 18, sunInt: 1.62, thermalInt: 0, titleY: 15.0, titleAlpha: 0 };
    }
  }

  function computeMoonCamPose(moonIdx) {
    var item = galileanMeshes[moonIdx] || galileanMeshes[0];
    if (!item) return null;
    var sp = item.spec;
    var mx = Math.cos(item.angle) * sp.dist;
    var mz = Math.sin(item.angle) * sp.dist;

    var dirX = mx / sp.dist;
    var dirZ = mz / sp.dist;
    var rightX = dirZ;
    var rightZ = -dirX;
    var camDist = sp.r * 6.4;

    var px = mx + dirX * camDist - rightX * (sp.r * 0.5);
    var py = sp.r * 0.75;
    var pz = mz + dirZ * camDist - rightZ * (sp.r * 0.5);

    var tx = mx + rightX * (sp.r * 1.95) - dirX * (sp.r * 1.4);
    var ty = 0;
    var tz = mz + rightZ * (sp.r * 1.95) - dirZ * (sp.r * 1.4);

    var sX = px - rightX * 18 + dirX * 8;
    var sY = 12;
    var sZ = pz - rightZ * 18 + dirZ * 8;

    return {
      px: px, py: py, pz: pz,
      tx: tx, ty: ty, tz: tz,
      sunX: sX, sunY: sY, sunZ: sZ,
      fov: 36, sunInt: 1.65, thermalInt: 0,
      titleY: 15.0, titleAlpha: 0
    };
  }

  function segmentDistToOrigin(a, b) {
    var abx = b.x - a.x, aby = b.y - a.y, abz = b.z - a.z;
    var len2 = abx * abx + aby * aby + abz * abz;
    if (len2 < 1e-6) return Math.hypot(a.x, a.y, a.z);
    var t = Math.max(0, Math.min(1, -(a.x * abx + a.y * aby + a.z * abz) / len2));
    return Math.hypot(a.x + abx * t, a.y + aby * t, a.z + abz * t);
  }

  function getTransitionProfile(prevS, prevSt, nextS, nextSt, dist, fromPos, toPos) {
    // Sub-step transitions inside static slides: crisp straight dolly (or 0-move if pose identical)
    if (prevS === nextS && prevS !== 9) {
      return { curved: false, dur: dist < 4 ? 0.85 : 1.15, side: 0, up: 0, depth: 0, bank: 0 };
    }

    // Selective cinematic orbital curves where an arc reveals geometry or orbits Jupiter
    if (prevS === 0 && nextS === 1) return { curved: true, dur: 2.6, side: -5.5, up: 2.5, depth: 7.0, bank: -0.015 };
    if (prevS === 1 && nextS === 2) return { curved: true, dur: 2.3, side: 7.5, up: -1.5, depth: 7.0, bank: 0.016 };
    if (prevS === 4 && nextS === 5) return { curved: true, dur: 2.3, side: 7.0, up: 7.5, depth: 6.5, bank: 0.015 };
    if (prevS === 6 && nextS === 7) return { curved: true, dur: 2.2, side: -8.0, up: 7.0, depth: 7.5, bank: -0.015 };
    if (prevS === 8 && nextS === 9) return { curved: true, dur: 2.3, side: 8.5, up: 9.0, depth: 7.0, bank: 0.015 };
    if (prevS === 9 && nextS === 9 && prevSt !== nextSt) {
      if (prevSt === 0 && nextSt === 1) return { curved: true, dur: 2.05, side: -8.0, up: 3.5, depth: 9.5, bank: -0.016 };
      if (prevSt === 1 && nextSt === 2) return { curved: true, dur: 2.00, side: 7.5, up: 4.0, depth: 9.5, bank: 0.015 };
      if (prevSt === 2 && nextSt === 3) return { curved: true, dur: 1.95, side: -8.0, up: 2.5, depth: 10.5, bank: -0.015 };
      return { curved: true, dur: 1.85, side: (nextSt > prevSt ? 1 : -1) * 7.0, up: 3.0, depth: 8.5, bank: 0.014 };
    }
    if (prevS === 9 && nextS === 10) return { curved: true, dur: 2.4, side: -10.5, up: 3.0, depth: 10.5, bank: -0.018 };
    if (prevS === 11 && nextS === 12) return { curved: true, dur: 1.85, side: -4.5, up: 3.0, depth: 5.0, bank: -0.014 };

    // Clean straight transitions where direct dolly/pullback reads sharpest
    if (prevS === 2 && nextS === 3) return { curved: false, dur: 1.80, side: 0, up: 0, depth: 0, bank: 0 };
    if (prevS === 3 && nextS === 4) return { curved: false, dur: 1.80, side: 0, up: 0, depth: 0, bank: 0 };
    if (prevS === 10 && nextS === 11) return { curved: false, dur: 1.60, side: 0, up: 0, depth: 0, bank: 0 };

    // Reverse or Overview jump: arc ONLY if the straight chord would clip through Jupiter!
    var minR = segmentDistToOrigin(fromPos, toPos);
    var sign = (nextS >= prevS) ? 1 : -1;
    if (minR < 15.5) {
      return {
        curved: true,
        dur: 2.1,
        side: sign * Math.min(11, Math.max(4.5, dist * 0.2)),
        up: 3.0,
        depth: Math.max(10, 17 - minR),
        bank: sign * 0.015
      };
    }
    return {
      curved: false,
      dur: Math.min(2.1, Math.max(1.0, dist * 0.045)),
      side: 0, up: 0, depth: 0, bank: 0
    };
  }

  function startCurvedFlight(tgt, profile) {
    var fromPos = new THREE.Vector3(camRig.px, camRig.py, camRig.pz);
    var toPos = new THREE.Vector3(tgt.px, tgt.py, tgt.pz);
    var fromLook = new THREE.Vector3(camRig.tx, camRig.ty, camRig.tz);
    var toLook = new THREE.Vector3(tgt.tx, tgt.ty, tgt.tz);

    var posDist = fromPos.distanceTo(toPos);
    var lookDist = fromLook.distanceTo(toLook);
    var fovDiff = Math.abs(tgt.fov - camRig.fov);

    // Zero-move guard: never animate or loop the camera when view coordinates haven't changed!
    if (posDist < 0.25 && lookDist < 0.25 && fovDiff < 0.25) {
      gsap.killTweensOf(camFlight);
      camFlight.active = false;
      camBankRoll = 0;
      var lightChanged = Math.hypot(tgt.sunX - camRig.sunX, tgt.sunY - camRig.sunY, tgt.sunZ - camRig.sunZ) > 0.1 ||
        Math.abs(tgt.sunInt - camRig.sunInt) > 0.01 ||
        Math.abs(tgt.thermalInt - camRig.thermalInt) > 0.01 ||
        Math.abs(tgt.titleAlpha - camRig.titleAlpha) > 0.01;
      if (lightChanged) {
        gsap.to(camRig, {
          sunX: tgt.sunX, sunY: tgt.sunY, sunZ: tgt.sunZ,
          sunInt: tgt.sunInt, thermalInt: tgt.thermalInt,
          titleY: tgt.titleY, titleAlpha: tgt.titleAlpha,
          duration: 0.75, ease: 'power2.out'
        });
      }
      return;
    }

    camFlight.fromPos.copy(fromPos);
    camFlight.toPos.copy(toPos);
    camFlight.fromLook.copy(fromLook);
    camFlight.toLook.copy(toLook);
    camFlight.curved = Boolean(profile.curved);

    if (camFlight.curved) {
      var chord = new THREE.Vector3().subVectors(toPos, fromPos);
      var chordLen = Math.max(0.01, chord.length());
      var chordDir = chord.clone().multiplyScalar(1 / chordLen);
      var upWorld = new THREE.Vector3(0, 1, 0);
      var sideVec = new THREE.Vector3().crossVectors(chordDir, upWorld);
      if (sideVec.lengthSq() < 0.01) sideVec.set(1, 0, 0);
      sideVec.normalize();

      var midPos = new THREE.Vector3().lerpVectors(fromPos, toPos, 0.5);
      var radialOut = new THREE.Vector3(midPos.x, midPos.y * 0.45, midPos.z);
      if (radialOut.lengthSq() < 0.1) radialOut.set(0, 0, 1);
      radialOut.normalize();

      var p1 = new THREE.Vector3().lerpVectors(fromPos, toPos, 0.32)
        .addScaledVector(sideVec, profile.side * 0.85)
        .addScaledVector(upWorld, profile.up * 0.80)
        .addScaledVector(radialOut, profile.depth * 0.80);
      var p2 = new THREE.Vector3().lerpVectors(fromPos, toPos, 0.68)
        .addScaledVector(sideVec, profile.side * 0.72)
        .addScaledVector(upWorld, profile.up * 0.65)
        .addScaledVector(radialOut, profile.depth * 0.72);

      camFlight.posCurve = new THREE.CubicBezierCurve3(fromPos, p1, p2, toPos);

      var lp1 = new THREE.Vector3().lerpVectors(fromLook, toLook, 0.36).addScaledVector(sideVec, profile.side * 0.22);
      var lp2 = new THREE.Vector3().lerpVectors(fromLook, toLook, 0.72).addScaledVector(sideVec, profile.side * 0.14);
      camFlight.lookCurve = new THREE.CubicBezierCurve3(fromLook, lp1, lp2, toLook);
    } else {
      camFlight.posCurve = null;
      camFlight.lookCurve = null;
    }

    camFlight.fromFov = camRig.fov; camFlight.toFov = tgt.fov;
    camFlight.fromSun.set(camRig.sunX, camRig.sunY, camRig.sunZ);
    camFlight.toSun.set(tgt.sunX, tgt.sunY, tgt.sunZ);
    camFlight.fromSunInt = camRig.sunInt; camFlight.toSunInt = tgt.sunInt;
    camFlight.fromThermal = camRig.thermalInt; camFlight.toThermal = tgt.thermalInt;
    camFlight.fromTitleY = camRig.titleY; camFlight.toTitleY = tgt.titleY;
    camFlight.fromTitleA = camRig.titleAlpha; camFlight.toTitleA = tgt.titleAlpha;
    camFlight.bankPeak = camFlight.curved ? (profile.bank || 0) : 0;

    gsap.killTweensOf(camFlight);
    camFlight.t = 0;
    camFlight.active = true;
    var posTmp = new THREE.Vector3();
    var lookTmp = new THREE.Vector3();
    gsap.to(camFlight, {
      t: 1,
      duration: profile.dur,
      ease: cineEase,
      onUpdate: function () {
        var b = camFlight.t;
        if (camFlight.curved && camFlight.posCurve) {
          camFlight.posCurve.getPoint(b, posTmp);
          camFlight.lookCurve.getPoint(b, lookTmp);
        } else {
          posTmp.lerpVectors(camFlight.fromPos, camFlight.toPos, b);
          lookTmp.lerpVectors(camFlight.fromLook, camFlight.toLook, b);
        }
        camRig.px = posTmp.x; camRig.py = posTmp.y; camRig.pz = posTmp.z;
        camRig.tx = lookTmp.x; camRig.ty = lookTmp.y; camRig.tz = lookTmp.z;
        camRig.fov = camFlight.fromFov + (camFlight.toFov - camFlight.fromFov) * b;
        camRig.sunX = camFlight.fromSun.x + (camFlight.toSun.x - camFlight.fromSun.x) * b;
        camRig.sunY = camFlight.fromSun.y + (camFlight.toSun.y - camFlight.fromSun.y) * b;
        camRig.sunZ = camFlight.fromSun.z + (camFlight.toSun.z - camFlight.fromSun.z) * b;
        camRig.sunInt = camFlight.fromSunInt + (camFlight.toSunInt - camFlight.fromSunInt) * b;
        camRig.thermalInt = camFlight.fromThermal + (camFlight.toThermal - camFlight.fromThermal) * b;
        camRig.titleY = camFlight.fromTitleY + (camFlight.toTitleY - camFlight.fromTitleY) * b;
        camRig.titleAlpha = camFlight.fromTitleA + (camFlight.toTitleA - camFlight.fromTitleA) * b;
        camBankRoll = camFlight.bankPeak ? Math.sin(b * Math.PI) * camFlight.bankPeak : 0;
      },
      onComplete: function () {
        camFlight.active = false;
        camFlight.t = 1;
        camBankRoll = 0;
        Object.keys(tgt).forEach(function (k) { camRig[k] = tgt[k]; });
      }
    });
  }

  function flyTo(sIdx, stIdx, instant) {
    var prevScene = currentScene;
    var prevStep = currentStep;
    currentScene = sIdx;
    currentStep = stIdx || 0;
    configureShotLayers(currentScene, currentStep, prevScene, instant);

    if (currentScene !== 9 || currentStep !== 4) {
      stopCometShieldMovie();
    }

    if (currentScene === 9 && (currentStep === 1 || currentStep === 4)) {
      var targetAngle = Math.atan2(Math.cos(GRS_PHI), Math.sin(GRS_PHI));
      if (instant || typeof gsap === 'undefined') {
        jupiterFull.rotation.y = targetAngle;
      } else {
        gsap.to(jupiterFull.rotation, { y: targetAngle, duration: 1.8, ease: 'power2.out' });
      }
    }

    if (currentScene === 9 && currentStep === 4) {
      var useShieldVideo = Boolean(window.JupiterDeck3D && window.JupiterDeck3D.usesShieldVideo && window.JupiterDeck3D.usesShieldVideo());
      if (!instant && !useShieldVideo) {
        startCometShieldMovie();
        return;
      } else {
        stopCometShieldMovie();
        layerRig.heatAlpha = 0;
        camRig.thermalInt = 0;
        if (pinAEl) pinAEl.classList.remove('is-visible', 'is-below');
        if (pinBEl) pinBEl.classList.remove('is-visible', 'is-below');
      }
    }

    if (currentScene === 6 || currentScene === 8) {
      if (typeof gsap !== 'undefined') gsap.killTweensOf(camFlight);
      camFlight.active = false;
      camBankRoll = 0;
      var nextMoonIdx = (currentScene === 8) ? 1 : (currentStep || 0);
      var isSameMoon = (prevScene === currentScene) && (nextMoonIdx === trackedMoonIdx);
      trackedMoonIdx = nextMoonIdx;
      galileanSpeedMult = (currentScene === 8) ? 0 : galileanSpeedMult;
      if (currentScene === 8 && prevScene !== 8) {
        galileanMeshes[1].angle = 1.1;
      }
      if (isSameMoon && !instant) {
        return;
      }
      var livePose = computeMoonCamPose(trackedMoonIdx);
      if (instant || typeof gsap === 'undefined') {
        moonBlend.t = 1;
        moonFromPose = null;
        camSm.init = false;
        if (livePose) Object.keys(livePose).forEach(function (k) { camRig[k] = livePose[k]; });
      } else {
        gsap.killTweensOf(moonBlend);
        var dMoon = livePose ? Math.hypot(livePose.px - camRig.px, livePose.py - camRig.py, livePose.pz - camRig.pz) : 0;
        moonArcScale = Math.min(1.0, Math.max(0.0, (dMoon - 10.0) / 28.0));
        moonFromPose = {
          px: camRig.px, py: camRig.py, pz: camRig.pz,
          tx: camRig.tx, ty: camRig.ty, tz: camRig.tz,
          sunX: camRig.sunX, sunY: camRig.sunY, sunZ: camRig.sunZ,
          fov: camRig.fov, sunInt: camRig.sunInt, thermalInt: camRig.thermalInt
        };
        moonBlend.t = 0;
        gsap.to(moonBlend, { t: 1, duration: 2.2, ease: cineEase });
      }
      return;
    }

    moonFromPose = null;
    moonBlend.t = 1;
    galileanSpeedMult = 1.0;
    var tgt = getShotTarget(currentScene, currentStep);
    if (instant || typeof gsap === 'undefined') {
      if (typeof gsap !== 'undefined') gsap.killTweensOf(camFlight);
      camFlight.active = false;
      camBankRoll = 0;
      camSm.init = false;
      Object.keys(tgt).forEach(function (k) { camRig[k] = tgt[k]; });
      camRig.arcY = 0;
      camRig.arcZ = 0;
      smoothDriftScale = (currentScene === 0) ? 0.22 : 1.0;
      if (currentScene === 12 && camera && jupiterGroup) {
        jupiterGroup.position.set(0, 0, 0);
        jupiterGroup.scale.setScalar(1.0);
        camera.position.set(camRig.px, camRig.py, camRig.pz);
        camera.lookAt(camRig.tx, camRig.ty, camRig.tz);
        camera.fov = camRig.fov;
        camera.updateProjectionMatrix();
        updateAlienHorizonOcclusion();
      }
    } else {
      gsap.killTweensOf(camRig);
      var fromV = new THREE.Vector3(camRig.px, camRig.py, camRig.pz);
      var toV = new THREE.Vector3(tgt.px, tgt.py, tgt.pz);
      var dChord = fromV.distanceTo(toV);
      var prof = getTransitionProfile(prevScene, prevStep, currentScene, currentStep, dChord, fromV, toV);
      startCurvedFlight(tgt, prof);
    }
  }

  function resizeCinemaPost(w, h) {
    if (!cinemaPost || !w || !h) return;
    if (cinemaPost.w === w && cinemaPost.h === h) return;
    cinemaPost.w = w;
    cinemaPost.h = h;
    var ssW = Math.max(1, Math.round(w * 1.5));
    var ssH = Math.max(1, Math.round(h * 1.5));
    var hW = Math.max(1, Math.round(w * 0.5));
    var hH = Math.max(1, Math.round(h * 0.5));
    var qW = Math.max(1, Math.round(w * 0.25));
    var qH = Math.max(1, Math.round(h * 0.25));
    cinemaPost.rtScene.setSize(ssW, ssH);
    cinemaPost.rtAccumA.setSize(ssW, ssH);
    cinemaPost.rtAccumB.setSize(ssW, ssH);
    cinemaPost.rtBright.setSize(hW, hH);
    cinemaPost.rtBlurH1.setSize(hW, hH);
    cinemaPost.rtBlurV1.setSize(hW, hH);
    cinemaPost.rtBlurH2.setSize(qW, qH);
    cinemaPost.rtBlurV2.setSize(qW, qH);
    cinemaPost.rtAnam1.setSize(qW, qH);
    cinemaPost.rtAnam2.setSize(qW, qH);
  }

  function initCinemaPost(w, h) {
    var rtType = (renderer.capabilities && renderer.capabilities.isWebGL2) ? THREE.HalfFloatType : THREE.UnsignedByteType;
    var makeRT = function (rw, rh) {
      return new THREE.WebGLRenderTarget(rw, rh, {
        format: THREE.RGBAFormat,
        type: rtType,
        minFilter: THREE.LinearFilter,
        magFilter: THREE.LinearFilter,
        depthBuffer: true,
        stencilBuffer: false
      });
    };
    var ssW = Math.max(1, Math.round(w * 1.5));
    var ssH = Math.max(1, Math.round(h * 1.5));
    var hW = Math.max(1, Math.round(w * 0.5));
    var hH = Math.max(1, Math.round(h * 0.5));
    var qW = Math.max(1, Math.round(w * 0.25));
    var qH = Math.max(1, Math.round(h * 0.25));

    var quadVert = [
      'varying vec2 vUv;',
      'void main() {',
      '  vUv = uv;',
      '  gl_Position = vec4(position.xy, 0.0, 1.0);',
      '}'
    ].join('\n');

    var postCam = new THREE.OrthographicCamera(-1, 1, 1, -1, 0, 1);
    var postGeo = new THREE.PlaneGeometry(2, 2);

    var accumMat = new THREE.ShaderMaterial({
      uniforms: {
        tA: { value: null },
        tB: { value: null },
        uWeightA: { value: 0.5 },
        uWeightB: { value: 0.5 }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tA;',
        'uniform sampler2D tB;',
        'uniform float uWeightA;',
        'uniform float uWeightB;',
        'varying vec2 vUv;',
        'void main() {',
        '  vec3 c = texture2D(tA, vUv).rgb * uWeightA + texture2D(tB, vUv).rgb * uWeightB;',
        '  gl_FragColor = vec4(c, 1.0);',
        '}'
      ].join('\n'),
      depthTest: false, depthWrite: false
    });

    var brightMat = new THREE.ShaderMaterial({
      uniforms: {
        tDiffuse: { value: null },
        uThreshold: { value: 0.55 },
        uKnee: { value: 0.18 }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tDiffuse;',
        'uniform float uThreshold;',
        'uniform float uKnee;',
        'varying vec2 vUv;',
        'void main() {',
        '  vec3 c = texture2D(tDiffuse, vUv).rgb;',
        '  float lum = max(c.r, max(c.g, c.b));',
        '  float soft = clamp((lum - (uThreshold - uKnee)) / (2.0 * uKnee + 0.0001), 0.0, 1.0);',
        '  float w = max(smoothstep(uThreshold - uKnee, uThreshold + uKnee, lum), soft * soft * 0.45);',
        '  gl_FragColor = vec4(c * w, 1.0);',
        '}'
      ].join('\n'),
      depthTest: false, depthWrite: false
    });

    var blurMat = new THREE.ShaderMaterial({
      uniforms: {
        tDiffuse: { value: null },
        uStep: { value: new THREE.Vector2(1.0 / hW, 0.0) }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tDiffuse;',
        'uniform vec2 uStep;',
        'varying vec2 vUv;',
        'void main() {',
        '  vec3 sum = texture2D(tDiffuse, vUv).rgb * 0.227027;',
        '  sum += (texture2D(tDiffuse, vUv + uStep * 1.3846).rgb + texture2D(tDiffuse, vUv - uStep * 1.3846).rgb) * 0.316216;',
        '  sum += (texture2D(tDiffuse, vUv + uStep * 3.2308).rgb + texture2D(tDiffuse, vUv - uStep * 3.2308).rgb) * 0.070270;',
        '  gl_FragColor = vec4(sum, 1.0);',
        '}'
      ].join('\n'),
      depthTest: false, depthWrite: false
    });

    var anamMat = new THREE.ShaderMaterial({
      uniforms: {
        tDiffuse: { value: null },
        uStepX: { value: 3.5 / qW }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tDiffuse;',
        'uniform float uStepX;',
        'varying vec2 vUv;',
        'void main() {',
        '  vec3 sum = texture2D(tDiffuse, vUv).rgb * 0.16;',
        '  sum += (texture2D(tDiffuse, vUv + vec2(uStepX * 1.5, 0.0)).rgb + texture2D(tDiffuse, vUv - vec2(uStepX * 1.5, 0.0)).rgb) * 0.14;',
        '  sum += (texture2D(tDiffuse, vUv + vec2(uStepX * 3.5, 0.0)).rgb + texture2D(tDiffuse, vUv - vec2(uStepX * 3.5, 0.0)).rgb) * 0.11;',
        '  sum += (texture2D(tDiffuse, vUv + vec2(uStepX * 6.0, 0.0)).rgb + texture2D(tDiffuse, vUv - vec2(uStepX * 6.0, 0.0)).rgb) * 0.08;',
        '  sum += (texture2D(tDiffuse, vUv + vec2(uStepX * 9.0, 0.0)).rgb + texture2D(tDiffuse, vUv - vec2(uStepX * 9.0, 0.0)).rgb) * 0.055;',
        '  sum += (texture2D(tDiffuse, vUv + vec2(uStepX * 13.0, 0.0)).rgb + texture2D(tDiffuse, vUv - vec2(uStepX * 13.0, 0.0)).rgb) * 0.035;',
        '  gl_FragColor = vec4(sum, 1.0);',
        '}'
      ].join('\n'),
      depthTest: false, depthWrite: false
    });

    var compMat = new THREE.ShaderMaterial({
      uniforms: {
        tBase: { value: null },
        tBloom1: { value: null },
        tBloom2: { value: null },
        tAnam: { value: null },
        uPostMix: { value: 1.0 },
        uSeed: { value: 0.0 }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tBase;',
        'uniform sampler2D tBloom1;',
        'uniform sampler2D tBloom2;',
        'uniform sampler2D tAnam;',
        'uniform float uPostMix;',
        'uniform float uSeed;',
        'varying vec2 vUv;',
        'float hash12(vec2 p) { vec3 p3 = fract(vec3(p.xyx) * 0.1031); p3 += dot(p3, p3.yzx + 33.33); return fract((p3.x + p3.y) * p3.z); }',
        'void main() {',
        '  vec2 dc = vUv - vec2(0.5);',
        '  float r2 = dot(dc, dc);',
        '  float ca = 0.0008 * r2 * uPostMix;',
        '  float rCh = texture2D(tBase, vUv + dc * ca).r;',
        '  float gCh = texture2D(tBase, vUv).g;',
        '  float bCh = texture2D(tBase, vUv - dc * ca).b;',
        '  vec3 base = vec3(rCh, gCh, bCh);',
        '  vec3 b1 = texture2D(tBloom1, vUv).rgb;',
        '  vec3 b2 = texture2D(tBloom2, vUv).rgb;',
        '  vec3 an = texture2D(tAnam, vUv).rgb;',
        '  vec3 col = base + uPostMix * (b1 * 0.24 + b2 * 0.28 + an * vec3(1.05, 0.90, 0.78) * 0.16);',
        '  vec3 graded = col / (col + vec3(0.85)) * 1.15;',
        '  graded = pow(max(graded, vec3(0.0)), vec3(1.04));',
        '  col = mix(col, mix(col, graded, 0.35), uPostMix);',
        '  gl_FragColor = vec4(max(col, vec3(0.0)), 1.0);',
        '  #include <encodings_fragment>',
        '  float dither = (hash12(gl_FragCoord.xy + vec2(uSeed * 17.3, uSeed * 9.7)) - 0.5) * (1.1 / 255.0) * uPostMix;',
        '  gl_FragColor.rgb = clamp(gl_FragColor.rgb + dither, 0.0, 1.0);',
        '}'
      ].join('\n'),
      depthTest: false, depthWrite: false
    });

    var quadScene = new THREE.Scene();
    var quadMesh = new THREE.Mesh(postGeo, compMat);
    quadScene.add(quadMesh);

    cinemaPost = {
      w: w, h: h,
      rtScene: makeRT(ssW, ssH),
      rtAccumA: makeRT(ssW, ssH),
      rtAccumB: makeRT(ssW, ssH),
      rtBright: makeRT(hW, hH),
      rtBlurH1: makeRT(hW, hH),
      rtBlurV1: makeRT(hW, hH),
      rtBlurH2: makeRT(qW, qH),
      rtBlurV2: makeRT(qW, qH),
      rtAnam1: makeRT(qW, qH),
      rtAnam2: makeRT(qW, qH),
      postCam: postCam,
      quadScene: quadScene,
      quadMesh: quadMesh,
      accumMat: accumMat,
      brightMat: brightMat,
      blurMat: blurMat,
      anamMat: anamMat,
      compMat: compMat
    };
  }

  function renderCinemaFrame(tSec, dt) {
    if (!cinemaPost) {
      applyIntroAtTime(tSec, dt);
      renderer.render(scene, camera);
      return;
    }
    var cp = cinemaPost;
    var hW = cp.rtBright.width;
    var hH = cp.rtBright.height;
    var qW = cp.rtBlurH2.width;
    var qH = cp.rtBlurH2.height;

    var useMotionBlur = (tSec > 0.04 && tSec < INTRO_ACT1_END - 0.12) || (tSec > INTRO_ACT3_END + 0.04 && tSec < INTRO_ACT4A_END - 0.03);
    var baseTex = cp.rtScene.texture;

    if (useMotionBlur) {
      var stepDt = dt || (1.0 / 60.0);
      applyIntroAtTime(Math.max(0, tSec - stepDt * 0.58), stepDt);
      renderer.setRenderTarget(cp.rtAccumB);
      renderer.render(scene, camera);

      applyIntroAtTime(Math.max(0, tSec - stepDt * 0.28), stepDt);
      renderer.setRenderTarget(cp.rtScene);
      renderer.render(scene, camera);

      cp.quadMesh.material = cp.accumMat;
      cp.accumMat.uniforms.tA.value = cp.rtAccumB.texture;
      cp.accumMat.uniforms.tB.value = cp.rtScene.texture;
      cp.accumMat.uniforms.uWeightA.value = 0.40;
      cp.accumMat.uniforms.uWeightB.value = 0.60;
      renderer.setRenderTarget(cp.rtAccumA);
      renderer.render(cp.quadScene, cp.postCam);

      applyIntroAtTime(tSec, stepDt);
      renderer.setRenderTarget(cp.rtScene);
      renderer.render(scene, camera);

      cp.quadMesh.material = cp.accumMat;
      cp.accumMat.uniforms.tA.value = cp.rtAccumA.texture;
      cp.accumMat.uniforms.tB.value = cp.rtScene.texture;
      cp.accumMat.uniforms.uWeightA.value = 0.55;
      cp.accumMat.uniforms.uWeightB.value = 0.45;
      renderer.setRenderTarget(cp.rtAccumB);
      renderer.render(cp.quadScene, cp.postCam);
      baseTex = cp.rtAccumB.texture;
    } else {
      applyIntroAtTime(tSec, dt);
      renderer.setRenderTarget(cp.rtScene);
      renderer.render(scene, camera);
      baseTex = cp.rtScene.texture;
    }

    var postMix = tSec < (INTRO_DURATION - 1.00) ? 1.0 : (1.0 - smootherstep(INTRO_DURATION - 1.00, INTRO_DURATION - 0.05, tSec));
    if (postMix > 0.002) {
      // Pass 2: Bright extract for Bloom
      cp.quadMesh.material = cp.brightMat;
      cp.brightMat.uniforms.tDiffuse.value = baseTex;
      cp.brightMat.uniforms.uThreshold.value = 0.84;
      cp.brightMat.uniforms.uKnee.value = 0.10;
      renderer.setRenderTarget(cp.rtBright);
      renderer.render(cp.quadScene, cp.postCam);

      // Pass 3a: Half-res separable blur H/V
      cp.quadMesh.material = cp.blurMat;
      cp.blurMat.uniforms.tDiffuse.value = cp.rtBright.texture;
      cp.blurMat.uniforms.uStep.value.set(1.25 / hW, 0.0);
      renderer.setRenderTarget(cp.rtBlurH1);
      renderer.render(cp.quadScene, cp.postCam);

      cp.blurMat.uniforms.tDiffuse.value = cp.rtBlurH1.texture;
      cp.blurMat.uniforms.uStep.value.set(0.0, 1.25 / hH);
      renderer.setRenderTarget(cp.rtBlurV1);
      renderer.render(cp.quadScene, cp.postCam);

      // Pass 3b: Quarter-res wide blur H/V
      cp.blurMat.uniforms.tDiffuse.value = cp.rtBlurV1.texture;
      cp.blurMat.uniforms.uStep.value.set(1.65 / qW, 0.0);
      renderer.setRenderTarget(cp.rtBlurH2);
      renderer.render(cp.quadScene, cp.postCam);

      cp.blurMat.uniforms.tDiffuse.value = cp.rtBlurH2.texture;
      cp.blurMat.uniforms.uStep.value.set(0.0, 1.65 / qH);
      renderer.setRenderTarget(cp.rtBlurV2);
      renderer.render(cp.quadScene, cp.postCam);

      // Pass 4: Anamorphic solar flare extract + horizontal streak
      cp.quadMesh.material = cp.brightMat;
      cp.brightMat.uniforms.tDiffuse.value = cp.rtBlurV1.texture;
      cp.brightMat.uniforms.uThreshold.value = 0.90;
      cp.brightMat.uniforms.uKnee.value = 0.08;
      renderer.setRenderTarget(cp.rtAnam1);
      renderer.render(cp.quadScene, cp.postCam);

      cp.quadMesh.material = cp.anamMat;
      cp.anamMat.uniforms.tDiffuse.value = cp.rtAnam1.texture;
      cp.anamMat.uniforms.uStepX.value = 3.2 / qW;
      renderer.setRenderTarget(cp.rtAnam2);
      renderer.render(cp.quadScene, cp.postCam);
    }

    // Pass 5: Final composite onto screen
    cp.quadMesh.material = cp.compMat;
    cp.compMat.uniforms.tBase.value = baseTex;
    cp.compMat.uniforms.tBloom1.value = cp.rtBlurV1.texture;
    cp.compMat.uniforms.tBloom2.value = cp.rtBlurV2.texture;
    cp.compMat.uniforms.tAnam.value = cp.rtAnam2.texture;
    cp.compMat.uniforms.uPostMix.value = postMix;
    cp.compMat.uniforms.uSeed.value = (tSec * 60.0) % 100.0;
    renderer.setRenderTarget(null);
    renderer.render(cp.quadScene, cp.postCam);
  }

  function disableFogOnSubtree(root) {
    if (!root) return;
    root.traverse(function (obj) {
      var m = obj.material;
      if (!m) return;
      if (Array.isArray(m)) {
        for (var i = 0; i < m.length; i++) {
          if (m[i]) m[i].fog = false;
        }
      } else {
        m.fog = false;
      }
    });
  }

  function warmUpGpu() {
    if (!renderer || !scene || !camera) return;
    var groups = [
      earthGroup, magnetoGroup, auroraGroup, swarmGroup, galileanGroup,
      missionsGroup, shieldMovieGroup, impactFxGroup, jupiterCutawayGroup,
      europaCutawayGroup, grsOverlayGroup, polarVortexGroup, heatFlowGroup,
      baryOverlayGroup, sl9ScarsGroup, dustRing, lightBeamLine, cometGroup
    ];
    var savedVis = [];
    for (var i = 0; i < groups.length; i++) {
      savedVis.push(groups[i] ? groups[i].visible : false);
      if (groups[i]) groups[i].visible = true;
    }
    var seenTex = [];
    var initOneTex = function (t) {
      if (t && t.isTexture && seenTex.indexOf(t) === -1) {
        seenTex.push(t);
        try { renderer.initTexture(t); } catch (e) {}
      }
    };
    Object.keys(texCache).forEach(function (k) { initOneTex(texCache[k]); });
    Object.keys(introTexMap).forEach(function (k) { initOneTex(introTexMap[k]); });
    scene.traverse(function (obj) {
      var m = obj.material;
      if (!m) return;
      var mats = Array.isArray(m) ? m : [m];
      for (var j = 0; j < mats.length; j++) {
        var mt = mats[j];
        if (!mt) continue;
        initOneTex(mt.map);
        initOneTex(mt.bumpMap);
        initOneTex(mt.alphaMap);
        initOneTex(mt.emissiveMap);
      }
    });
    try { renderer.compile(scene, camera); } catch (e) {}
    for (var k = 0; k < groups.length; k++) {
      if (groups[k]) groups[k].visible = savedVis[k];
    }
  }

  function disposePost() {
    if (!post) return;
    if (post.rtScene) post.rtScene.dispose();
    if (post.mips) {
      for (var i = 0; i < post.mips.length; i++) {
        if (post.mips[i]) post.mips[i].dispose();
      }
    }
    ['prefilterMat', 'downMat', 'upMat', 'compMat'].forEach(function (k) {
      if (post[k]) post[k].dispose();
    });
    if (post.quadGeo) post.quadGeo.dispose();
    post = null;
    if (renderer) renderer.toneMapping = THREE.ACESFilmicToneMapping;
    document.body.classList.remove('has-post-fx');
  }

  function initPost() {
    if (!renderer || cinemaMode) return;
    disposePost();
    var gl = renderer.getContext();
    var isW2 = Boolean(renderer.capabilities && renderer.capabilities.isWebGL2);
    var hasHF = isW2
      ? renderer.extensions.has('EXT_color_buffer_float')
      : (renderer.extensions.has('OES_texture_half_float') && renderer.extensions.has('EXT_color_buffer_half_float'));
    var rtType = hasHF ? THREE.HalfFloatType : THREE.UnsignedByteType;

    var tier = QUALITY_TIERS[qualityState ? qualityState.tier : 1];
    var msaa = isW2 ? tier.msaa : 0;
    var levels = tier.bloomLevels;
    if (levels <= 0) {
      renderer.toneMapping = THREE.ACESFilmicToneMapping;
      return;
    }

    renderer.getDrawingBufferSize(tmpV2_size);
    var w = Math.max(2, tmpV2_size.x);
    var h = Math.max(2, tmpV2_size.y);

    var rtScene = new THREE.WebGLRenderTarget(w, h, {
      format: THREE.RGBAFormat,
      type: rtType,
      minFilter: THREE.LinearFilter,
      magFilter: THREE.LinearFilter,
      depthBuffer: true,
      stencilBuffer: false,
      samples: msaa
    });

    var mips = [];
    var mw = Math.max(2, Math.floor(w / 2));
    var mh = Math.max(2, Math.floor(h / 2));
    for (var i = 0; i < levels; i++) {
      mips.push(new THREE.WebGLRenderTarget(mw, mh, {
        format: THREE.RGBAFormat,
        type: rtType,
        minFilter: THREE.LinearFilter,
        magFilter: THREE.LinearFilter,
        depthBuffer: false,
        stencilBuffer: false
      }));
      mw = Math.max(2, Math.floor(mw / 2));
      mh = Math.max(2, Math.floor(mh / 2));
    }

    var quadVert = [
      'varying vec2 vUv;',
      'void main() {',
      '  vUv = uv;',
      '  gl_Position = vec4(position.xy, 0.0, 1.0);',
      '}'
    ].join('\n');

    var prefilterMat = new THREE.ShaderMaterial({
      uniforms: {
        tDiffuse: { value: null },
        uTexel: { value: new THREE.Vector2(1.0 / w, 1.0 / h) },
        uThreshold: { value: hasHF ? 1.0 : 0.82 },
        uKnee: { value: 0.50 }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tDiffuse;',
        'uniform vec2 uTexel;',
        'uniform float uThreshold;',
        'uniform float uKnee;',
        'varying vec2 vUv;',
        'vec3 fireflySample(vec2 uv) {',
        '  vec3 c = texture2D(tDiffuse, uv).rgb;',
        '  float l = dot(c, vec3(0.2126, 0.7152, 0.0722));',
        '  return c / (1.0 + max(0.0, l));',
        '}',
        'void main() {',
        '  vec3 c = (fireflySample(vUv + vec2(-uTexel.x, -uTexel.y)) +',
        '            fireflySample(vUv + vec2( uTexel.x, -uTexel.y)) +',
        '            fireflySample(vUv + vec2(-uTexel.x,  uTexel.y)) +',
        '            fireflySample(vUv + vec2( uTexel.x,  uTexel.y))) * 0.25;',
        '  float lum = max(c.r, max(c.g, c.b));',
        '  float rq = clamp(lum - (uThreshold - uKnee), 0.0, 2.0 * uKnee);',
        '  rq = (rq * rq) / (4.0 * uKnee + 0.0001);',
        '  float w = max(rq, lum - uThreshold) / max(lum, 0.0001);',
        '  gl_FragColor = vec4(c * max(w, 0.0), 1.0);',
        '}'
      ].join('\n'),
      depthTest: false, depthWrite: false
    });

    var downMat = new THREE.ShaderMaterial({
      uniforms: {
        tDiffuse: { value: null },
        uHalfTexel: { value: new THREE.Vector2(0.5 / w, 0.5 / h) }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tDiffuse;',
        'uniform vec2 uHalfTexel;',
        'varying vec2 vUv;',
        'void main() {',
        '  vec3 sum = texture2D(tDiffuse, vUv).rgb * 4.0;',
        '  sum += texture2D(tDiffuse, vUv - uHalfTexel).rgb;',
        '  sum += texture2D(tDiffuse, vUv + uHalfTexel).rgb;',
        '  sum += texture2D(tDiffuse, vUv + vec2(uHalfTexel.x, -uHalfTexel.y)).rgb;',
        '  sum += texture2D(tDiffuse, vUv - vec2(uHalfTexel.x, -uHalfTexel.y)).rgb;',
        '  gl_FragColor = vec4(sum * 0.125, 1.0);',
        '}'
      ].join('\n'),
      depthTest: false, depthWrite: false
    });

    var upMat = new THREE.ShaderMaterial({
      uniforms: {
        tDiffuse: { value: null },
        uHalfTexel: { value: new THREE.Vector2(0.5 / w, 0.5 / h) }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tDiffuse;',
        'uniform vec2 uHalfTexel;',
        'varying vec2 vUv;',
        'void main() {',
        '  vec2 h = uHalfTexel;',
        '  vec3 sum = texture2D(tDiffuse, vUv + vec2(-h.x * 2.0, 0.0)).rgb;',
        '  sum += texture2D(tDiffuse, vUv + vec2(-h.x, h.y)).rgb * 2.0;',
        '  sum += texture2D(tDiffuse, vUv + vec2(0.0, h.y * 2.0)).rgb;',
        '  sum += texture2D(tDiffuse, vUv + vec2(h.x, h.y)).rgb * 2.0;',
        '  sum += texture2D(tDiffuse, vUv + vec2(h.x * 2.0, 0.0)).rgb;',
        '  sum += texture2D(tDiffuse, vUv + vec2(h.x, -h.y)).rgb * 2.0;',
        '  sum += texture2D(tDiffuse, vUv + vec2(0.0, -h.y * 2.0)).rgb;',
        '  sum += texture2D(tDiffuse, vUv + vec2(-h.x, -h.y)).rgb * 2.0;',
        '  gl_FragColor = vec4(sum / 12.0, 1.0);',
        '}'
      ].join('\n'),
      transparent: true, blending: THREE.AdditiveBlending, depthTest: false, depthWrite: false
    });

    var compMat = new THREE.ShaderMaterial({
      uniforms: {
        tBase: { value: null },
        tBloom: { value: null },
        uExposure: { value: highContrastMode ? 1.16 : 1.02 },
        uBloomStrength: { value: 0.34 },
        uVignette: { value: 0.42 },
        uAspect: { value: w / h },
        uCA: { value: tier.ca },
        uGrain: { value: tier.grain },
        uTime: { value: 0 }
      },
      vertexShader: quadVert,
      fragmentShader: [
        'uniform sampler2D tBase;',
        'uniform sampler2D tBloom;',
        'uniform float uExposure;',
        'uniform float uBloomStrength;',
        'uniform float uVignette;',
        'uniform float uAspect;',
        'uniform float uCA;',
        'uniform float uGrain;',
        'uniform float uTime;',
        'varying vec2 vUv;',
        'vec3 rrtAndODTFit(vec3 v) {',
        '  vec3 a = v * (v + 0.0245786) - 0.000090537;',
        '  vec3 b = v * (0.983729 * v + 0.4329510) + 0.238081;',
        '  return a / b;',
        '}',
        'vec3 acesFilmic(vec3 color) {',
        '  const mat3 ACESInputMat = mat3(',
        '    vec3(0.59719, 0.07600, 0.02840),',
        '    vec3(0.35458, 0.90834, 0.13383),',
        '    vec3(0.04823, 0.01566, 0.83777)',
        '  );',
        '  const mat3 ACESOutputMat = mat3(',
        '    vec3( 1.60475, -0.10208, -0.00327),',
        '    vec3(-0.53108,  1.10813, -0.07276),',
        '    vec3(-0.07367, -0.00605,  1.07602)',
        '  );',
        '  color *= uExposure / 0.6;',
        '  color = ACESInputMat * color;',
        '  color = rrtAndODTFit(color);',
        '  color = ACESOutputMat * color;',
        '  return clamp(color, 0.0, 1.0);',
        '}',
        'float hash12(vec2 p) {',
        '  vec3 p3 = fract(vec3(p.xyx) * 0.1031);',
        '  p3 += dot(p3, p3.yzx + 33.33);',
        '  return fract((p3.x + p3.y) * p3.z);',
        '}',
        'void main() {',
        '  vec2 dc = vUv - vec2(0.5);',
        '  vec3 base;',
        '  if (uCA > 0.00001) {',
        '    float r2 = dot(dc, dc);',
        '    vec2 off = dc * uCA * r2;',
        '    base = vec3(',
        '      texture2D(tBase, vUv + off).r,',
        '      texture2D(tBase, vUv).g,',
        '      texture2D(tBase, vUv - off).b',
        '    );',
        '  } else {',
        '    base = texture2D(tBase, vUv).rgb;',
        '  }',
        '  vec3 bloom = texture2D(tBloom, vUv).rgb;',
        '  vec3 col = base + bloom * uBloomStrength;',
        '  col = acesFilmic(col);',
        '  float vigDist = length(dc * vec2(uAspect, 1.0)) * 1.25;',
        '  col *= 1.0 - uVignette * smoothstep(0.35, 1.05, vigDist);',
        '  gl_FragColor = vec4(col, 1.0);',
        '  #include <encodings_fragment>',
        '  float dither = (hash12(gl_FragCoord.xy + fract(uTime) * vec2(113.1, 71.7)) - 0.5) * (uGrain + 1.0 / 255.0);',
        '  gl_FragColor.rgb = clamp(gl_FragColor.rgb + dither, 0.0, 1.0);',
        '}'
      ].join('\n'),
      depthTest: false, depthWrite: false
    });

    var quadGeo = new THREE.PlaneGeometry(2, 2);
    var postCam = new THREE.OrthographicCamera(-1, 1, 1, -1, 0, 1);
    var quadScene = new THREE.Scene();
    var quadMesh = new THREE.Mesh(quadGeo, compMat);
    quadMesh.frustumCulled = false;
    quadScene.add(quadMesh);

    post = {
      w: w, h: h, msaa: msaa, levels: levels, isHalfFloat: hasHF,
      rtScene: rtScene, mips: mips,
      quadGeo: quadGeo, postCam: postCam, quadScene: quadScene, quadMesh: quadMesh,
      prefilterMat: prefilterMat, downMat: downMat, upMat: upMat, compMat: compMat
    };

    renderer.toneMapping = THREE.NoToneMapping;
    document.body.classList.add('has-post-fx');
  }

  function resizePost() {
    if (!post || !renderer) return;
    renderer.getDrawingBufferSize(tmpV2_size);
    var w = Math.max(2, tmpV2_size.x);
    var h = Math.max(2, tmpV2_size.y);
    if (post.w === w && post.h === h) return;
    post.w = w;
    post.h = h;
    post.rtScene.setSize(w, h);
    var mw = Math.max(2, Math.floor(w / 2));
    var mh = Math.max(2, Math.floor(h / 2));
    for (var i = 0; i < post.mips.length; i++) {
      post.mips[i].setSize(mw, mh);
      mw = Math.max(2, Math.floor(mw / 2));
      mh = Math.max(2, Math.floor(mh / 2));
    }
    post.compMat.uniforms.uAspect.value = w / h;
  }

  function rebuildPost() {
    if (cinemaMode) return;
    initPost();
  }

  function renderMain() {
    if (!renderer || !scene || !camera) return;
    if (!post) {
      renderer.setRenderTarget(null);
      renderer.render(scene, camera);
      return;
    }
    var p = post;
    var lv = p.mips.length;

    renderer.setRenderTarget(p.rtScene);
    renderer.render(scene, camera);

    p.quadMesh.material = p.prefilterMat;
    p.prefilterMat.uniforms.tDiffuse.value = p.rtScene.texture;
    p.prefilterMat.uniforms.uTexel.value.set(1.0 / p.w, 1.0 / p.h);
    renderer.setRenderTarget(p.mips[0]);
    renderer.render(p.quadScene, p.postCam);

    p.quadMesh.material = p.downMat;
    for (var i = 1; i < lv; i++) {
      var prev = p.mips[i - 1];
      p.downMat.uniforms.tDiffuse.value = prev.texture;
      p.downMat.uniforms.uHalfTexel.value.set(0.5 / prev.width, 0.5 / prev.height);
      renderer.setRenderTarget(p.mips[i]);
      renderer.render(p.quadScene, p.postCam);
    }

    p.quadMesh.material = p.upMat;
    renderer.autoClear = false;
    for (var j = lv - 1; j >= 1; j--) {
      var src = p.mips[j];
      var dst = p.mips[j - 1];
      p.upMat.uniforms.tDiffuse.value = src.texture;
      p.upMat.uniforms.uHalfTexel.value.set(0.5 / src.width, 0.5 / src.height);
      renderer.setRenderTarget(dst);
      renderer.render(p.quadScene, p.postCam);
    }
    renderer.autoClear = true;

    p.quadMesh.material = p.compMat;
    p.compMat.uniforms.tBase.value = p.rtScene.texture;
    p.compMat.uniforms.tBloom.value = p.mips[0].texture;
    p.compMat.uniforms.uTime.value = simTime;
    p.compMat.uniforms.uBloomStrength.value = 0.9 / Math.max(1, lv) * 2.0;
    renderer.setRenderTarget(null);
    renderer.render(p.quadScene, p.postCam);
  }

  function computeInitialQuality(gpuStr) {
    var s = (gpuStr || '').toLowerCase();
    var w = window.innerWidth || 1280;
    var h = window.innerHeight || 720;
    var basePR = Math.min(window.devicePixelRatio || 1, 2);
    var tier = 2;
    var isUltraLow = /swiftshader|llvmpipe|microsoft basic|mali-4|mali-t|powervr/.test(s);
    var isDiscrete = !isUltraLow && /nvidia|geforce|rtx|gtx|radeon rx|radeon pro|arc a/.test(s) && !/vega|radeon\(tm\) graphics|uhd|hd graphics/.test(s);
    if (isDiscrete) {
      tier = 0;
    } else if (isUltraLow) {
      tier = 3;
    } else if (/iris\s*xe|apple\s*m/.test(s) && (w * h * basePR * basePR) <= 2.3e6) {
      tier = 1;
    } else {
      tier = 2;
    }
    var budget = QUALITY_TIERS[tier].maxPixels || 1.55e6;
    var rawScale = Math.sqrt(budget / Math.max(1, w * h * basePR * basePR));
    var sc = Math.max(0.35, Math.min(QUALITY_TIERS[tier].maxScale, rawScale));
    return { tier: tier, scale: sc, startTier: tier };
  }

  function applyRenderSize() {
    if (!renderer || !camera) return;
    var w = Math.max(1, window.innerWidth || 1);
    var h = Math.max(1, window.innerHeight || 1);
    var basePR = Math.min(window.devicePixelRatio || 1, 2);
    var sc = qualityState ? qualityState.scale : 1.0;
    var pr = basePR * sc;
    if (qualityState && !cinemaMode && !(urlScale > 0)) {
      var capPx = QUALITY_TIERS[qualityState.tier].maxPixels;
      if (capPx > 0) {
        var maxPr = Math.sqrt(capPx / Math.max(1, w * h));
        if (pr > maxPr) pr = Math.max(0.5, maxPr);
      }
    }
    if (qualityState) qualityState.pixelRatio = pr;
    renderer.setPixelRatio(pr);
    renderer.setSize(w, h, false);
    camera.aspect = w / h;
    camera.updateProjectionMatrix();
    if (cinemaMode) resizeCinemaPost(w, h);
    else resizePost();
  }

  function applyQualityTier(tierIdx, newScale) {
    if (!qualityState) return;
    var clampedTier = Math.max(0, Math.min(QUALITY_TIERS.length - 1, tierIdx));
    var t = QUALITY_TIERS[clampedTier];
    var prevPost = Boolean(post);
    var wantPost = t.bloomLevels > 0;
    var needPostRebuild = (
      clampedTier !== qualityState.tier &&
      (QUALITY_TIERS[qualityState.tier].msaa !== t.msaa || QUALITY_TIERS[qualityState.tier].bloomLevels !== t.bloomLevels)
    );
    var prevSh = qualityState.shadows;
    qualityState.tier = clampedTier;
    qualityState.shadows = t.shadowSize > 0;
    qualityState.scale = Math.max(0.35, Math.min(t.maxScale, newScale !== undefined ? newScale : t.maxScale));
    document.body.classList.toggle('perf-lite', clampedTier >= 2);

    if (sunLightRef) {
      var wantShadow = qualityState.shadows;
      if (sunLightRef.castShadow !== wantShadow) {
        sunLightRef.castShadow = wantShadow;
      }
      if (wantShadow && sunLightRef.shadow.mapSize.x !== t.shadowSize) {
        sunLightRef.shadow.mapSize.set(t.shadowSize, t.shadowSize);
        if (sunLightRef.shadow.map) {
          sunLightRef.shadow.map.dispose();
          sunLightRef.shadow.map = null;
        }
      }
      if (wantShadow && !prevSh) renderer.shadowMap.needsUpdate = true;
    }

    if (post && post.compMat) {
      post.compMat.uniforms.uCA.value = t.ca;
      post.compMat.uniforms.uGrain.value = t.grain;
    }

    applyRenderSize();
    if (wantPost !== prevPost || (wantPost && needPostRebuild)) {
      if (wantPost) rebuildPost();
      else disposePost();
    }
  }

  function initQualityController() {
    var gpuStr = window.JupiterWorld ? window.JupiterWorld.getGpuInfo() : '';
    var initQ = computeInitialQuality(gpuStr);
    var autoFlag = true;
    var chosenTier = initQ.tier;
    var chosenScale = initQ.scale;

    if (urlQuality) {
      var qMap = { ultra: 0, high: 1, medium: 2, low: 3 };
      if (qMap[urlQuality] !== undefined) {
        chosenTier = qMap[urlQuality];
        chosenScale = QUALITY_TIERS[chosenTier].maxScale;
        autoFlag = false;
      }
    } else {
      try {
        var saved = window.localStorage.getItem('jupiter.quality');
        if (saved !== null) {
          var parsed = parseInt(saved, 10);
          if (!isNaN(parsed) && parsed >= 0 && parsed < QUALITY_TIERS.length) {
            chosenTier = parsed;
            chosenScale = QUALITY_TIERS[chosenTier].maxScale;
            autoFlag = false;
          }
        }
      } catch (e) {}
    }

    if (urlScale > 0) {
      chosenScale = Math.max(0.35, Math.min(1.0, urlScale));
      autoFlag = false;
    }

    var t = QUALITY_TIERS[chosenTier];
    qualityState = {
      auto: autoFlag,
      tier: chosenTier,
      startTier: initQ.startTier,
      scale: chosenScale,
      pixelRatio: Math.min(window.devicePixelRatio || 1, 2) * chosenScale,
      shadows: t.shadowSize > 0,
      fps: 60,
      frames: 0,
      accumSec: 0,
      highWindows: 0,
      lastChangeTime: 0,
      lastRaiseTime: -10,
      prevBeforeRaise: null,
      failedCeiling: 1.0
    };
    document.body.classList.toggle('perf-lite', chosenTier >= 2);
    if (sunLightRef) {
      sunLightRef.castShadow = qualityState.shadows;
      if (qualityState.shadows) sunLightRef.shadow.mapSize.set(t.shadowSize, t.shadowSize);
    }
  }

  function tickQualityController(rawDt) {
    if (!qualityState || document.hidden || rawDt > 0.25) return;
    qualityState.frames++;
    qualityState.accumSec += rawDt;
    if (qualityState.accumSec < 1.0) return;

    var fps = Math.round(qualityState.frames / qualityState.accumSec);
    qualityState.fps = fps;
    qualityState.frames = 0;
    qualityState.accumSec = 0;

    if (!qualityState.auto || cinemaMode || offlineRenderMode) return;
    var now = simTime;
    var minScaleFloor = ((window.innerWidth || 1280) * (window.innerHeight || 720) * Math.pow(Math.min(window.devicePixelRatio || 1, 2), 2)) > 4e6 ? 0.42 : 0.60;

    if (fps < 48) {
      qualityState.highWindows = 0;
      if (qualityState.prevBeforeRaise && (now - qualityState.lastRaiseTime) <= 3.0) {
        qualityState.failedCeiling = Math.min(qualityState.failedCeiling, qualityState.prevBeforeRaise.scale);
        var back = qualityState.prevBeforeRaise;
        qualityState.prevBeforeRaise = null;
        qualityState.lastChangeTime = now;
        applyQualityTier(back.tier, back.scale);
        return;
      }
      if (now - qualityState.lastChangeTime > 1.5) {
        qualityState.lastChangeTime = now;
        if (qualityState.scale > minScaleFloor + 0.02) {
          applyQualityTier(qualityState.tier, Math.max(minScaleFloor, qualityState.scale * 0.85));
        } else if (qualityState.tier < QUALITY_TIERS.length - 1) {
          applyQualityTier(qualityState.tier + 1, 0.72);
        }
      }
    } else if (fps >= 58 && !camFlight.active) {
      qualityState.highWindows++;
      if (qualityState.highWindows >= 5 && (now - qualityState.lastChangeTime) > 6.0) {
        var curT = QUALITY_TIERS[qualityState.tier];
        var nextScale = Math.min(curT.maxScale, qualityState.scale * 1.10, qualityState.failedCeiling);
        if (nextScale > qualityState.scale + 0.02) {
          qualityState.prevBeforeRaise = { tier: qualityState.tier, scale: qualityState.scale };
          qualityState.lastRaiseTime = now;
          qualityState.lastChangeTime = now;
          qualityState.highWindows = 0;
          applyQualityTier(qualityState.tier, nextScale);
        } else if (qualityState.tier > qualityState.startTier && qualityState.failedCeiling >= curT.maxScale - 0.02) {
          qualityState.prevBeforeRaise = { tier: qualityState.tier, scale: qualityState.scale };
          qualityState.lastRaiseTime = now;
          qualityState.lastChangeTime = now;
          qualityState.highWindows = 0;
          applyQualityTier(qualityState.tier - 1, Math.min(QUALITY_TIERS[qualityState.tier - 1].maxScale, 0.85));
        }
      }
    } else {
      qualityState.highWindows = 0;
    }
  }

  function resize() {
    pendingResize = true;
    applyRenderSize();
  }

  function renderFrame(ts) {
    rafId = null;
    if (!ready) return;
    if (contextLost) {
      lastTs = ts;
      rafId = requestAnimationFrame(renderFrame);
      return;
    }
    if (pendingResize) {
      pendingResize = false;
      applyRenderSize();
    }
    if (!lastTs) lastTs = ts;
    var rawDt = (ts - lastTs) / 1000;
    var dt = Math.min(0.05, Math.max(0.0001, rawDt));
    lastTs = ts;
    simTime += dt;

    if (stressMs > 0) {
      var stressEnd = performance.now() + stressMs;
      while (performance.now() < stressEnd) {}
    }

    if (renderPaused || offlineRenderMode || document.hidden) {
      return;
    }

    tickQualityController(rawDt);

    if (introState === 'standby' || introState === 'playing') {
      if (cinemaMode && cinemaPost) {
        renderCinemaFrame(introRig.t, dt);
      } else {
        applyIntroAtTime(introRig.t, dt);
        renderMain();
      }
      rafId = requestAnimationFrame(renderFrame);
      return;
    }

    // 1. Update Galilean moons (deep-space entry -> orbit -> tangent departure)
    var showGal = layerRig.galileanAlpha > 0.004;
    if (galileanGroup && showGal) {
      var app = layerRig.galileanApproach;
      var dep = layerRig.galileanDepart;
      for (var g = 0; g < galileanMeshes.length; g++) {
        var gm = galileanMeshes[g];
        if (currentScene === 6 && galileanSpeedMult > 0 && app > 0.7 && dep < 0.05) {
          gm.angle += gm.spec.speed * dt * 0.14 * galileanSpeedMult;
        }
        var ox = Math.cos(gm.angle) * gm.spec.dist;
        var oz = Math.sin(gm.angle) * gm.spec.dist;
        var radX = Math.cos(gm.angle), radZ = Math.sin(gm.angle);
        var tangX = -radZ, tangZ = radX;

        var gx = ox, gy = 0, gz = oz;
        if (app < 0.999) {
          var inv = 1 - app;
          var eIn = inv * inv * (1 + g * 0.10);
          gx -= tangX * 52 * eIn - radX * 10 * eIn;
          gy += (g - 1.5) * 4.5 * eIn;
          gz -= tangZ * 52 * eIn - radZ * 10 * eIn;
        }
        if (dep > 0.001) {
          var eOut = Math.pow(dep, 1.45) * (1 + g * 0.1);
          gx += tangX * 95 * eOut;
          gy += (g - 1.5) * 5.0 * dep;
          gz += tangZ * 95 * eOut;
        }

        gm.holder.position.set(gx, gy, gz);
        // Hide background moons cleanly during Shot 9 Europa close-up
        if (g !== 1) {
          var oSc = Math.max(0.001, layerRig.galOthersAlpha);
          gm.holder.scale.setScalar(oSc);
          gm.holder.visible = layerRig.galOthersAlpha > 0.02;
        } else {
          gm.holder.scale.setScalar(1);
          gm.holder.visible = true;
        }
        gm.mesh.rotation.y += dt * 0.25;
      }

      if (laplaceLine) {
        laplaceLine.material.opacity = 0;
      }
    }

    // 2. Curved orbital live camera lock on Galilean moons (Shots 6 & 8)
    if (currentScene === 6 || currentScene === 8) {
      var livePose = computeMoonCamPose(trackedMoonIdx);
      if (livePose) {
        var b = moonBlend.t;
        if (moonFromPose && b < 0.999) {
          var arcSin = Math.sin(b * Math.PI) * moonArcScale;
          camRig.px = moonFromPose.px + (livePose.px - moonFromPose.px) * b + arcSin * 3.5;
          camRig.py = moonFromPose.py + (livePose.py - moonFromPose.py) * b + arcSin * 4.2;
          camRig.pz = moonFromPose.pz + (livePose.pz - moonFromPose.pz) * b + arcSin * 3.0;
          camRig.tx = moonFromPose.tx + (livePose.tx - moonFromPose.tx) * b;
          camRig.ty = moonFromPose.ty + (livePose.ty - moonFromPose.ty) * b;
          camRig.tz = moonFromPose.tz + (livePose.tz - moonFromPose.tz) * b;
          camRig.sunX = moonFromPose.sunX + (livePose.sunX - moonFromPose.sunX) * b;
          camRig.sunY = moonFromPose.sunY + (livePose.sunY - moonFromPose.sunY) * b;
          camRig.sunZ = moonFromPose.sunZ + (livePose.sunZ - moonFromPose.sunZ) * b;
          camRig.fov = moonFromPose.fov + (livePose.fov - moonFromPose.fov) * b;
          camRig.sunInt = moonFromPose.sunInt + (livePose.sunInt - moonFromPose.sunInt) * b;
          camRig.thermalInt = (moonFromPose.thermalInt || 0) * (1 - b);
          camBankRoll = arcSin * 0.014;
        } else {
          camRig.px = livePose.px; camRig.py = livePose.py; camRig.pz = livePose.pz;
          camRig.tx = livePose.tx; camRig.ty = livePose.ty; camRig.tz = livePose.tz;
          camRig.sunX = livePose.sunX; camRig.sunY = livePose.sunY; camRig.sunZ = livePose.sunZ;
          camRig.fov = livePose.fov; camRig.sunInt = livePose.sunInt;
          camRig.thermalInt = 0;
          camBankRoll = 0;
        }
      }
      if (europaCutawayGroup && currentScene === 8) {
        var euItem = galileanMeshes[1];
        europaCutawayGroup.rotation.y = Math.atan2(Math.cos(euItem.angle), Math.sin(euItem.angle)) + Math.PI * 0.25;
      }
    }

    // 3. 4-Act Continuous Comet Shield Camera vs Hybrid Rig Camera (frame-rate independent SmoothDamp + multi-sine idle)
    var mEase = 1 - Math.exp(-dt * 3.2);
    smoothMx += (mouseNx - smoothMx) * mEase;
    smoothMy += (mouseNy - smoothMy) * mEase;
    var targetDrift = (currentScene === 0 || currentScene === 6 || currentScene === 8 || shieldMovie.active || camFlight.active) ? 0.14 : 1.0;
    smoothDriftScale += (targetDrift - smoothDriftScale) * (1 - Math.exp(-dt * 2.4));

    var bx = (Math.sin(simTime * 0.21) * 0.36 + Math.sin(simTime * 0.53 + 1.3) * 0.12) * smoothDriftScale;
    var by = (Math.sin(simTime * 0.17 + 0.7) * 0.20 + Math.sin(simTime * 0.41 + 2.1) * 0.07) * smoothDriftScale;
    var bz = Math.sin(simTime * 0.13 + 2.4) * 0.26 * smoothDriftScale;
    var bRoll = (Math.sin(simTime * 0.19 + 0.4) * 0.0016 + Math.sin(simTime * 0.47) * 0.0006) * smoothDriftScale;
    var bFov = Math.sin(simTime * 0.11 + 1.0) * 0.18 * smoothDriftScale;

    camera.up.set(0, 1, 0);
    if (currentScene === 9 && currentStep === 4 && (shieldMovie.active || shieldMovie.u < 0.999)) {
      var mu = shieldMovie.u;
      var cState = evalCometState(mu, cometStA);
      tmpRightV.crossVectors(cState.tan, tmpUpV);
      if (tmpRightV.lengthSq() < 1e-6) tmpRightV.set(1, 0, 0);
      tmpRightV.normalize();

      // Act 1 (0..0.32): Close dynamic chase behind & right-above blazing meteor, looking straight past it toward Earth
      tmpChasePos.copy(cState.pos).addScaledVector(cState.tan, -12.5).addScaledVector(tmpRightV, 3.8);
      tmpChasePos.y += 2.0;
      tmpChaseLook.copy(cState.pos).lerp(EARTH_TARGET_POS, 0.28);

      // Act 2 (0.28..0.58): Wide orbital crane behind deflection curve keeping Meteor, Jupiter & Earth ALL clearly inside frame
      tmpWideLook.copy(cState.pos).lerp(WIDE_LOOK_TGT, 0.38);

      // Act 3 (0.58..0.86): Dramatic close-up onto Jupiter's southern impact site keeping full globe inside 16:9
      var impDrift = smootherstep(0.72, 0.86, mu);
      tmpImpPos.set(4.5 + impDrift * 1.4, 0.8 - impDrift * 0.3, 39.5 - impDrift * 2.2);

      // Act 4 (0.86..1.00): Clean final rest pose (Jupiter big on left, pure starfield behind right HUD!)
      if (!shieldEndPose) {
        var sep = getShotTarget(9, 4);
        shieldEndPose = { pos: new THREE.Vector3(sep.px, sep.py, sep.pz), look: new THREE.Vector3(sep.tx, sep.ty, sep.tz) };
      }

      var wWide = smootherstep(0.26, 0.54, mu);
      var wImp = smootherstep(0.56, 0.73, mu);
      var wEnd = smootherstep(0.86, 1.00, mu);

      tmpFinalPos.copy(tmpChasePos).lerp(WIDE_POS, wWide);
      tmpFinalPos.z += Math.sin(wWide * Math.PI) * 15.0;
      tmpFinalPos.y += Math.sin(wWide * Math.PI) * 2.4;
      tmpFinalLook.copy(tmpChaseLook).lerp(tmpWideLook, wWide);

      tmpFinalPos.lerp(tmpImpPos, wImp);
      tmpFinalLook.lerp(IMP_LOOK, wImp);

      tmpFinalPos.lerp(shieldEndPose.pos, wEnd);
      tmpFinalLook.lerp(shieldEndPose.look, wEnd);

      var finalFov = 45 - 2 * wWide - 3 * wImp;
      var shakeAmt = mu < 0.32 ? 0.032 : (mu < 0.715 ? 0.014 * (1 - wWide) : (mu < 0.785 ? (1 - (mu - 0.715) / 0.07) * 0.22 : 0));
      var shX = Math.sin(simTime * 38.0) * shakeAmt;
      var shY = Math.cos(simTime * 33.0) * shakeAmt;
      camBankRoll = Math.sin(wWide * Math.PI) * 0.016;

      camRig.px = tmpFinalPos.x; camRig.py = tmpFinalPos.y; camRig.pz = tmpFinalPos.z;
      camRig.tx = tmpFinalLook.x; camRig.ty = tmpFinalLook.y; camRig.tz = tmpFinalLook.z;
      camRig.fov = finalFov;

      if (!camSm.init) {
        camSm.pos.copy(tmpFinalPos);
        camSm.look.copy(tmpFinalLook);
        camSm.vel.set(0, 0, 0);
        camSm.lookVel.set(0, 0, 0);
        camSm.fov = finalFov;
        camSm.fovVel = 0;
        camSm.init = true;
      } else {
        smoothDampV(camSm.pos, camSm.vel, tmpFinalPos, 0.10, dt);
        smoothDampV(camSm.look, camSm.lookVel, tmpFinalLook, 0.10, dt);
        camSm.fov = smoothDampScalar(camSm.fov, camSm, 'fovVel', finalFov, 0.12, dt);
      }

      camera.position.set(camSm.pos.x + shX, camSm.pos.y + shY, camSm.pos.z);
      camera.lookAt(camSm.look);
      if (Math.abs(camBankRoll) > 0.0001) camera.rotateZ(camBankRoll);
      if (Math.abs(camera.fov - camSm.fov) > 0.01) {
        camera.fov = camSm.fov;
        camera.updateProjectionMatrix();
      }
    } else {
      tmpFinalPos.set(camRig.px, camRig.py + camRig.arcY, camRig.pz + camRig.arcZ);
      tmpFinalLook.set(camRig.tx, camRig.ty, camRig.tz);

      if (!camSm.init) {
        camSm.pos.copy(tmpFinalPos);
        camSm.look.copy(tmpFinalLook);
        camSm.vel.set(0, 0, 0);
        camSm.lookVel.set(0, 0, 0);
        camSm.fov = camRig.fov;
        camSm.fovVel = 0;
        camSm.init = true;
      } else {
        smoothDampV(camSm.pos, camSm.vel, tmpFinalPos, 0.16, dt);
        smoothDampV(camSm.look, camSm.lookVel, tmpFinalLook, 0.16, dt);
        camSm.fov = smoothDampScalar(camSm.fov, camSm, 'fovVel', camRig.fov, 0.20, dt);
      }

      // Camera-basis parallax + subtle idle motion
      tmpV1.subVectors(camSm.look, camSm.pos);
      if (tmpV1.lengthSq() < 1e-6) tmpV1.set(0, 0, -1);
      tmpV1.normalize();
      tmpRightV.crossVectors(tmpV1, tmpUpV);
      if (tmpRightV.lengthSq() < 1e-6) tmpRightV.set(1, 0, 0);
      tmpRightV.normalize();
      tmpV2.crossVectors(tmpRightV, tmpV1).normalize();

      var par = 0.6 + 0.4 * smoothDriftScale;
      camera.position.copy(camSm.pos)
        .addScaledVector(tmpRightV, smoothMx * 0.65 * par)
        .addScaledVector(tmpV2, smoothMy * 0.40 * par);
      camera.position.x += bx;
      camera.position.y += by;
      camera.position.z += bz;

      tmpV3.copy(camSm.look)
        .addScaledVector(tmpRightV, smoothMx * 0.15 * par)
        .addScaledVector(tmpV2, smoothMy * 0.10 * par);
      camera.lookAt(tmpV3);

      var totalRoll = camBankRoll + bRoll;
      if (Math.abs(totalRoll) > 0.00005) camera.rotateZ(totalRoll);
      var targetFov = camSm.fov + bFov;
      if (Math.abs(camera.fov - targetFov) > 0.01) {
        camera.fov = targetFov;
        camera.updateProjectionMatrix();
      }
    }

    // 4. Sync 3-point cinema lighting, dynamic cutaway shadows, Fresnel atmospheres, shaders & Galilean transit shadows
    tmpV4.set(camRig.sunX, camRig.sunY, camRig.sunZ);
    if (tmpV4.lengthSq() < 1e-6) tmpV4.set(0, 1, 0);
    tmpV4.normalize();

    if (sunLightRef) {
      var focusHalf = 14.0;
      if (layerRig.europaOpen > 0.01 && galileanMeshes[1]) {
        galileanMeshes[1].holder.getWorldPosition(tmpV5);
        focusHalf = 2.4;
      } else if (layerRig.cutawayOpen > 0.01 && jupiterGroup) {
        tmpV5.copy(jupiterGroup.position);
        focusHalf = 13.5;
      } else {
        tmpV5.set(0, 0, 0);
        focusHalf = 14.0;
      }
      sunLightRef.position.copy(tmpV5).addScaledVector(tmpV4, 60.0);
      sunLightRef.target.position.copy(tmpV5);
      sunLightRef.target.updateMatrixWorld();
      if (Math.abs(sunLightRef.shadow.camera.right - focusHalf) > 0.05) {
        sunLightRef.shadow.camera.left = -focusHalf;
        sunLightRef.shadow.camera.right = focusHalf;
        sunLightRef.shadow.camera.top = focusHalf;
        sunLightRef.shadow.camera.bottom = -focusHalf;
        sunLightRef.shadow.camera.updateProjectionMatrix();
      }
      sunLightRef.intensity = camRig.sunInt * (highContrastMode ? 1.15 : 1.0);
      renderer.shadowMap.needsUpdate = Boolean(qualityState && qualityState.shadows && (layerRig.cutawayOpen > 0.01 || layerRig.europaOpen > 0.01));
    }

    if (fillLight && rimLight) {
      tmpV1.subVectors(camSm.look, camSm.pos);
      if (tmpV1.lengthSq() < 1e-6) tmpV1.set(0, 0, -1);
      tmpV1.normalize();
      tmpRightV.crossVectors(tmpV1, tmpUpV);
      if (tmpRightV.lengthSq() < 1e-6) tmpRightV.set(1, 0, 0);
      tmpRightV.normalize();
      tmpV2.copy(tmpV1).negate();
      var fillSide = tmpV4.dot(tmpRightV) >= 0 ? -1 : 1;

      fillLight.position.copy(camSm.look)
        .addScaledVector(tmpRightV, fillSide * 40.0)
        .addScaledVector(tmpV2, 30.0)
        .addScaledVector(tmpUpV, -10.0);
      fillLight.target.position.copy(camSm.look);
      fillLight.target.updateMatrixWorld();

      rimLight.position.copy(camSm.look)
        .addScaledVector(tmpV2, -45.0)
        .addScaledVector(tmpUpV, 14.0)
        .addScaledVector(tmpRightV, -fillSide * 10.0);
      rimLight.target.position.copy(camSm.look);
      rimLight.target.updateMatrixWorld();
    }

    for (var am = 0; am < atmoMats.length; am++) {
      atmoMats[am].uniforms.uSunDir.value.copy(tmpV4);
    }

    // Analytical Galilean moon transit shadows on Jupiter
    if (galileanGroup && galileanGroup.visible && layerRig.galileanAlpha > 0.05) {
      galileanGroup.updateMatrixWorld(false);
      for (var gmIdx = 0; gmIdx < 4; gmIdx++) {
        var gmItem = galileanMeshes[gmIdx];
        if (gmItem && gmItem.holder.visible) {
          gmItem.holder.getWorldPosition(tmpV6);
          moonShadowUniform[gmIdx].set(tmpV6.x, tmpV6.y, tmpV6.z, gmItem.spec.r * gmItem.holder.scale.x);
        } else {
          moonShadowUniform[gmIdx].set(0, 0, 0, 0);
        }
      }
    } else {
      for (var gmClr = 0; gmClr < 4; gmClr++) {
        moonShadowUniform[gmClr].w = 0;
      }
    }

    var boostVal = highContrastMode ? 1.18 : 1.0;
    for (var sm = 0; sm < jupiterShaderMats.length; sm++) {
      var u = jupiterShaderMats[sm].uniforms;
      u.uSunDir.value.copy(tmpV4);
      u.uSunInt.value = camRig.sunInt;
      u.uBoost.value = boostVal;
      u.uThermal.value = camRig.thermalInt;
      u.uTime.value = simTime;
    }
    if (sunShaderMat) {
      sunShaderMat.uniforms.uTime.value = simTime;
    }
    if (cutawayCoreMesh && cutawayCoreMesh.material.uniforms && cutawayCoreMesh.material.uniforms.uTime) {
      cutawayCoreMesh.material.uniforms.uTime.value = simTime;
    }
    if (titleMesh && titleMat) {
      titleMesh.position.y = camRig.titleY;
      titleMat.opacity = camRig.titleAlpha;
      titleMesh.visible = camRig.titleAlpha > 0.005;
    }

    // 5. Real mutual Sun-Jupiter Barycenter Orbit + Cosmic Mass Scale (Slide 2 Tab 2)
    var sa = layerRig.scaleAlpha;
    var st = scaleMovie.t;
    if (massScaleGroup) {
      massScaleGroup.visible = sa > 0.005;
      if (massScaleGroup.visible) {
        massScaleGroup.scale.setScalar(0.90 + 0.10 * sa);
        massScaleGroup.position.set(-2.8, -4.6 - (1.0 - sa) * 2.2, 0);
        if (scalePointLightA) { scalePointLightA.visible = true; scalePointLightA.intensity = 1.35 * sa; }
        if (scalePointLightB) { scalePointLightB.visible = true; scalePointLightB.intensity = 0.55 * sa; }

        for (var dmi = 0; dmi < scaleDynamicMats.length; dmi++) {
          scaleDynamicMats[dmi].mat.opacity = scaleDynamicMats[dmi].base * sa;
        }

        // Update 7 left planets (real 1:1 proportions, dropT = 0.65..2.22s)
        var leftLoad = 0;
        var leftHitImpulse = 0;
        var replayHide = scaleFromPan && st < 0.30;
        for (var spi = 0; spi < scalePlanets.length; spi++) {
          var spObj = scalePlanets[spi];
          var dp = replayHide ? 0 : Math.max(0, Math.min(1, (st - spObj.dropT) / 0.50));
          var landedT = st - (spObj.dropT + 0.50);
          var fallH = dp < 1.0 ? Math.pow(1.0 - dp, 2.2) * 14.5 : 0.0;
          var bounce = (!replayHide && landedT > 0 && landedT < 0.72)
            ? Math.abs(Math.sin(landedT * 10.5)) * Math.exp(-landedT * 4.5) * 0.45
            : 0.0;
          var jupKick = (st > 3.72 && st < 4.50)
            ? Math.sin((st - 3.72) * 8.0) * Math.exp(-(st - 3.72) * 3.8) * 0.38
            : 0.0;
          spObj.group.visible = dp > 0.01;
          spObj.group.position.y = spObj.baseY + fallH + bounce + Math.max(0, jupKick);
          spObj.group.scale.setScalar(dp < 0.18 ? (0.30 + 0.70 * (dp / 0.18)) : 1.0);
          spObj.mesh.rotation.y += dt * (0.28 + spi * 0.04);
          if (spObj.mat && spObj.mat.uniforms && spObj.mat.uniforms.uFade) {
            spObj.mat.uniforms.uFade.value = sa;
          }
          if (spObj.ringMat && spObj.ringMat.uniforms && spObj.ringMat.uniforms.uGate) {
            spObj.ringMat.uniforms.uGate.value = sa;
          }
          if (spObj.tinyMat) {
            spObj.tinyMat.opacity = (dp > 0.85 ? ((dp - 0.85) / 0.15) * 0.55 : 0) * sa;
          }
          if (dp >= 1.0) leftLoad += spObj.weight;
          else if (dp > 0.85) leftLoad += spObj.weight * ((dp - 0.85) / 0.15);
          if (!replayHide && landedT >= 0 && landedT < 0.45) {
            leftHitImpulse = Math.max(leftHitImpulse, Math.sin((landedT / 0.45) * Math.PI) * 0.028);
          }
        }

        // Beam physics: +0.25 rad (left heavy) -> damped slam at st >= 3.72 to -0.34 rad (right Jupiter 2.5x heavier!)
        var resetBias = (scaleFromPan && st < 0.55) ? (-0.34 * (1.0 - smootherstep(0.0, 0.52, st))) : 0.0;
        var leftTilt = resetBias + leftLoad * 0.25 + leftHitImpulse;
        var beamAng = leftTilt;
        if (st >= 3.72) {
          var dtJ = st - 3.72;
          var reach = 1.0 - Math.exp(-dtJ * 3.8) * (Math.cos(dtJ * 5.6) + 0.24 * Math.sin(dtJ * 5.6));
          beamAng = leftTilt + (-0.34 - leftTilt) * reach;
        }
        if (st > 4.95) {
          beamAng += Math.sin(simTime * 1.35) * 0.006;
        }
        scaleBeamGroup.rotation.z = beamAng;
        scaleLeftPan.rotation.z = -beamAng;
        scaleRightPan.rotation.z = -beamAng;
        if (scalePointerPivot) scalePointerPivot.rotation.z = beamAng;

        // Track exact right-pan Jupiter anchor in world space AFTER beam & pan rotations!
        massScaleGroup.updateMatrixWorld(true);
        if (scaleRightJupAnchor) scaleRightJupAnchor.getWorldPosition(tmpScaleJupPos);

        // Impact shockwave rings
        if (scaleRightWave) {
          var rwT = st - 3.72;
          if (rwT > 0 && rwT < 0.90) {
            var rwP = rwT / 0.90;
            scaleRightWave.visible = true;
            scaleRightWave.scale.setScalar(1.0 + rwP * 1.35);
            scaleRightWave.material.opacity = (1.0 - rwP) * 0.85 * sa;
          } else {
            scaleRightWave.visible = false;
          }
        }
        if (scaleLeftWave) {
          var lwAct = leftHitImpulse > 0.002;
          scaleLeftWave.visible = lwAct;
          if (lwAct) {
            scaleLeftWave.scale.setScalar(1.0 + (leftHitImpulse / 0.028) * 0.55);
            scaleLeftWave.material.opacity = (leftHitImpulse / 0.028) * 0.65 * sa;
          }
        }
        if (scaleVerdictMat && scaleVerdictMesh) {
          var vOp = smootherstep(4.05, 4.60, st);
          scaleVerdictMesh.visible = vOp > 0.01;
          scaleVerdictMat.opacity = vOp * sa;
          scaleVerdictMesh.scale.setScalar(0.86 + 0.14 * vOp);
        }
      } else {
        if (scalePointLightA) { scalePointLightA.visible = false; scalePointLightA.intensity = 0; }
        if (scalePointLightB) { scalePointLightB.visible = false; scalePointLightB.intensity = 0; }
      }
    }

    // Continuous ONE Hero Jupiter (NEVER disappears!)
    jupiterGroup.visible = true;
    var ba = layerRig.baryAlpha;
    if (ba > 0.005) {
      if (currentScene === 9 && currentStep === 0) {
        baryOrbitAngle += dt * 0.62;
      }
      var baseA = Math.atan2(-BARY_PIVOT.z, -BARY_PIVOT.x);
      var curA = baseA + baryOrbitAngle;
      var jOrbX = BARY_PIVOT.x + Math.cos(curA) * 22.36;
      var jOrbZ = BARY_PIVOT.z + Math.sin(curA) * 22.36;
      jupiterGroup.position.set(jOrbX * ba, BARY_PIVOT.y * ba, jOrbZ * ba);
      jupiterGroup.scale.setScalar(1.0 - 0.48 * ba);

      if (sunGroup) {
        var sOrbX = BARY_PIVOT.x + Math.cos(curA + Math.PI) * 9.8;
        var sOrbZ = BARY_PIVOT.z + Math.sin(curA + Math.PI) * 9.8;
        sunGroup.position.set(
          SUN_POS.x + (sOrbX - SUN_POS.x) * ba,
          SUN_POS.y + (BARY_PIVOT.y - SUN_POS.y) * ba,
          SUN_POS.z + (sOrbZ - SUN_POS.z) * ba
        );
        sunGroup.scale.setScalar(1.0 - 0.28 * ba);
      }

      if (baryOverlayGroup) {
        baryOverlayGroup.visible = true;
        barySunOrbitRing.material.opacity = 0.72 * ba;
        baryJupOrbitRing.material.opacity = 0.45 * ba;
        baryCross.material.opacity = ba;
        baryDot.material.opacity = 0.92 * ba;
        var axArr = baryAxisLine.geometry.attributes.position.array;
        axArr[0] = sunGroup ? sunGroup.position.x : sOrbX;
        axArr[1] = sunGroup ? sunGroup.position.y : BARY_PIVOT.y;
        axArr[2] = sunGroup ? sunGroup.position.z : sOrbZ;
        axArr[3] = jupiterGroup.position.x;
        axArr[4] = jupiterGroup.position.y;
        axArr[5] = jupiterGroup.position.z;
        baryAxisLine.geometry.attributes.position.needsUpdate = true;
        baryAxisLine.material.opacity = 0.48 * ba;
      }
    } else if (sa > 0.005) {
      var hoverY = Math.max(tmpScaleJupPos.y + 3.6, 5.8) + Math.sin(simTime * 2.2) * 0.14;
      tmpScaleHoverPos.set(tmpScaleJupPos.x, hoverY, tmpScaleJupPos.z);

      var scalePosX, scalePosY, scalePosZ;
      if (scaleFromPan && st < 0.55) {
        var lift = smootherstep(0.0, 0.55, st);
        scalePosX = tmpScaleJupPos.x + (tmpScaleHoverPos.x - tmpScaleJupPos.x) * lift;
        scalePosY = tmpScaleJupPos.y + (tmpScaleHoverPos.y - tmpScaleJupPos.y) * lift;
        scalePosZ = tmpScaleJupPos.z + (tmpScaleHoverPos.z - tmpScaleJupPos.z) * lift;
      } else if (st < 3.10) {
        scalePosX = tmpScaleHoverPos.x;
        scalePosY = tmpScaleHoverPos.y;
        scalePosZ = tmpScaleHoverPos.z;
      } else if (st < 3.72) {
        var dpJ = (st - 3.10) / 0.62;
        var dropEase = Math.pow(dpJ, 2.25);
        scalePosX = tmpScaleHoverPos.x + (tmpScaleJupPos.x - tmpScaleHoverPos.x) * dropEase;
        scalePosY = tmpScaleHoverPos.y + (tmpScaleJupPos.y - tmpScaleHoverPos.y) * dropEase;
        scalePosZ = tmpScaleHoverPos.z + (tmpScaleJupPos.z - tmpScaleHoverPos.z) * dropEase;
      } else {
        var jImpactT = st - 3.72;
        var jBounce = (jImpactT > 0 && jImpactT < 0.62)
          ? Math.abs(Math.sin(jImpactT * 10.5)) * Math.exp(-jImpactT * 6.0) * 0.24
          : 0.0;
        scalePosX = tmpScaleJupPos.x;
        scalePosY = tmpScaleJupPos.y + jBounce;
        scalePosZ = tmpScaleJupPos.z;
      }

      var sBlend = smootherstep(0.0, 1.0, sa);
      var arcZ = Math.sin(sBlend * Math.PI) * 1.8;
      jupiterGroup.position.set(scalePosX * sBlend, scalePosY * sBlend, scalePosZ * sBlend + arcZ);
      jupiterGroup.scale.setScalar(1.0 + (SCALE_JUP_FACTOR - 1.0) * sBlend);
      if (jupiterHalo) jupiterHalo.material.opacity = 0.26 - 0.11 * sBlend;
      if (baryOverlayGroup) baryOverlayGroup.visible = false;
    } else {
      baryOrbitAngle = 0;
      jupiterGroup.position.set(0, 0, 0);
      jupiterGroup.scale.setScalar(1.0);
      if (jupiterHalo) jupiterHalo.material.opacity = 0.26;
      if (sunGroup) {
        sunGroup.position.set(SUN_POS.x, SUN_POS.y, SUN_POS.z);
        sunGroup.scale.setScalar(1.0);
      }
      if (baryOverlayGroup) baryOverlayGroup.visible = false;
    }
    if (sunGroup) {
      sunGroup.visible = (layerRig.sl9Alpha < 0.05);
      sunGroup.rotation.y += dt * 0.04;
    }

    // SL9 dark impact scars on Jupiter's southern belt (fade in cleanly beneath the fireball plume!)
    if (sl9ScarsGroup) {
      var impactReveal = (currentScene === 9 && currentStep === 4)
        ? Math.max(0, Math.min(1, (shieldMovie.u - 0.74) / 0.10))
        : 1;
      var scAlpha = layerRig.sl9Alpha * impactReveal;
      sl9ScarsGroup.visible = scAlpha > 0.01;
      for (var si = 0; si < sl9ScarMats.length; si++) {
        sl9ScarMats[si].opacity = 0.92 * scAlpha;
      }
    }

    if (dustRing) {
      dustRing.material.opacity = 0.055 * layerRig.dustAlpha;
      dustRing.visible = layerRig.dustAlpha > 0.01;
    }

    // Cutaway spiral wedge peel, dynamo particles & radial probe
    jupiterCutawayGroup.visible = layerRig.cutawayOpen > 0.004;
    jupiterFull.visible = layerRig.cutawayOpen < 0.04;
    if (jupiterAtmoShell) jupiterAtmoShell.visible = jupiterFull.visible && camRig.thermalInt < 0.30;
    if (cutWedgeMesh) {
      var wd = layerRig.cutawayOpen * 4.8;
      cutWedgeMesh.position.set(-wd, 0.35 * wd, wd);
      cutWedgeMesh.rotation.y = layerRig.cutawayOpen * 0.28;
      var wOp = Math.max(0, 1 - layerRig.cutawayOpen * 1.35);
      cutWedgeMesh.material.uniforms.uOpacity.value = wOp;
      cutWedgeMesh.visible = wOp > 0.01;
    }
    if (dynamoPoints && jupiterCutawayGroup.visible) {
      dynamoPoints.rotation.y += dt * 0.45;
      dynamoPoints.material.opacity = 0.88 * layerRig.cutawayOpen;
    }
    if (cutawayProbeMesh) {
      var pr = camRig.cutawayR;
      cutawayProbeMesh.position.set(0.06, 0.36 * pr, 0.93 * pr);
      cutawayProbeMesh.scale.setScalar(1 + 0.12 * Math.sin(simTime * 4.0));
    }
    if (galileoBeacon) {
      galileoBeacon.visible = (cutawayProbeLayerIdx === 1) && (layerRig.cutawayOpen > 0.25);
      galileoBeacon.scale.setScalar(1 + 0.22 * Math.sin(simTime * 5.2));
    }
    for (var rb = 0; rb < cutawayLayerRings.length; rb++) {
      cutawayLayerRings[rb].mat.opacity = (rb === cutawayProbeLayerIdx)
        ? (0.38 + 0.14 * Math.sin(simTime * 3.5)) * layerRig.cutawayOpen
        : 0;
    }

    // Europa cutaway peel
    if (galileanMeshes[1] && europaCutawayGroup) {
      europaCutawayGroup.visible = layerRig.europaOpen > 0.004;
      galileanMeshes[1].mesh.visible = layerRig.europaOpen < 0.04;
      if (europaWedgeMesh) {
        var ew = layerRig.europaOpen * 0.55;
        europaWedgeMesh.position.set(-ew, 0.3 * ew, ew);
        europaWedgeMesh.rotation.y = layerRig.europaOpen * 0.25;
        europaWedgeMesh.material.opacity = Math.max(0, 1 - layerRig.europaOpen * 1.35);
        europaWedgeMesh.visible = europaWedgeMesh.material.opacity > 0.01;
      }
    }

    // Curved orbital Earth fly-in / fly-out
    earthGroup.visible = layerRig.earthAlpha > 0.005;
    if (earthGroup.visible) {
      var ef = layerRig.earthFly;
      var ex = 11.6, ey = -2.2, ez = 3.0;
      if (ef < 1) {
        var kIn = 1 - ef;
        ex = 11.6 + 30.4 * kIn - Math.sin(kIn * Math.PI) * 9.5;
        ey = -2.2 - 7.8 * kIn + Math.sin(kIn * Math.PI) * 2.5;
        ez = 3.0 - 51.0 * kIn;
      } else if (ef > 1) {
        var kOut = ef - 1;
        ex = 11.6 + 32.4 * kOut + Math.sin(kOut * Math.PI) * 8.5;
        ey = -2.2 + 12.2 * kOut;
        ez = 3.0 - 51.0 * kOut;
      }
      earthGroup.position.set(ex, ey, ez);
      earthMesh.material.opacity = layerRig.earthAlpha;
      if (earthCloudsMesh) earthCloudsMesh.material.opacity = 0.85 * layerRig.earthAlpha;
      earthAtmo.material.opacity = 0.28 * layerRig.earthAlpha;
    }

    // Light ray progressive draw from SUN_POS -> Jupiter
    lightBeamLine.visible = layerRig.beamProgress > 0.01;
    if (lightBeamLine.visible) {
      var bPos = lightBeamLine.geometry.attributes.position.array;
      bPos[0] = SUN_POS.x; bPos[1] = SUN_POS.y; bPos[2] = SUN_POS.z;
      bPos[3] = SUN_POS.x * (1 - layerRig.beamProgress);
      bPos[4] = SUN_POS.y * (1 - layerRig.beamProgress);
      bPos[5] = SUN_POS.z * (1 - layerRig.beamProgress);
      lightBeamLine.geometry.attributes.position.needsUpdate = true;
      lightBeamLine.material.opacity = 0.55 * layerRig.beamProgress;
    }

    // Top-to-bottom cascading magnetosphere + plasma tip beads (Req #4)
    magnetoGroup.visible = layerRig.magnetoAlpha > 0.005;
    if (magnetoGroup.visible) {
      var mDraw = layerRig.magnetoDraw;
      for (var ml = 0; ml < magnetoLines.length; ml++) {
        var mlObj = magnetoLines[ml];
        var drawCount = Math.floor(mlObj.count * mDraw);
        mlObj.line.geometry.setDrawRange(0, drawCount);
        mlObj.line.material.opacity = 0.88 * layerRig.magnetoAlpha;
        if (mDraw > 0.02 && mDraw < 0.96 && drawCount > 0) {
          var tipPt = mlObj.pts[Math.min(mlObj.count - 1, drawCount - 1)];
          mlObj.bead.position.set(tipPt.x, tipPt.y, tipPt.z);
          mlObj.bead.material.opacity = 0.95 * layerRig.magnetoAlpha;
          mlObj.bead.visible = true;
        } else {
          mlObj.bead.visible = false;
        }
      }
      var restOp = Math.max(0, (mDraw - 0.35) / 0.65) * layerRig.magnetoAlpha;
      for (var trI = 0; trI < magnetoTorusRings.length; trI++) {
        magnetoTorusRings[trI].mesh.material.opacity = magnetoTorusRings[trI].baseOp * restOp;
      }
      if (windPoints) windPoints.material.opacity = 0.85 * restOp;
    }

    auroraGroup.visible = layerRig.auroraAlpha > 0.005;
    if (auroraGroup.visible) {
      for (var ai = 0; ai < auroraItems.length; ai++) {
        auroraItems[ai].mat.opacity = auroraItems[ai].base * layerRig.auroraAlpha;
      }
    }

    // 115 Moons swarm stream-in
    swarmGroup.visible = layerRig.swarmAlpha > 0.005;
    if (swarmGroup.visible && moonsSwarmBase.length) {
      var posArr = moonsSwarmPoints.geometry.attributes.position.array;
      var spr = layerRig.swarmSpread;
      var galSlot = 0;
      for (var m = 0; m < moonsSwarmBase.length; m++) {
        var md = moonsSwarmBase[m];
        md.angle += md.speed * dt;
        var mx = Math.cos(md.angle) * md.r * spr;
        var my = Math.sin(md.angle) * md.r * Math.sin(md.inc) * spr + (spr - 1) * ((m % 5) - 2) * 3.5;
        var mz = Math.sin(md.angle) * md.r * spr;
        posArr[m * 3] = mx; posArr[m * 3 + 1] = my; posArr[m * 3 + 2] = mz;
        if (md.kind === 'gal' && galSlot < 4) {
          moonsGalMarkers[galSlot].position.set(mx, my, mz);
          moonsGalMarkers[galSlot].material.opacity = layerRig.swarmAlpha;
          galSlot++;
        }
      }
      moonsSwarmPoints.geometry.attributes.position.needsUpdate = true;
      moonsSwarmPoints.material.opacity = 0.96 * layerRig.swarmAlpha;
      for (var oi = 0; oi < moonsSwarmOrbits.length; oi++) {
        moonsSwarmOrbits[oi].line.material.opacity = moonsSwarmOrbits[oi].baseOp * layerRig.swarmAlpha;
      }
    }

    galileanGroup.visible = showGal;
    if (galileanGroup.visible) {
      for (var ol = 0; ol < galileanOrbitLines.length; ol++) {
        galileanOrbitLines[ol].material.opacity = 0.35 * layerRig.galileanAlpha * Math.max(0, 1 - layerRig.galileanDepart * 1.8) * layerRig.galOthersAlpha;
      }
    }

    // 11 Missions progressive drawing
    missionsGroup.visible = layerRig.missionsAlpha > 0.005;
    if (missionsGroup.visible) {
      var mdProg = layerRig.missionsDraw;
      for (var mli = 0; mli < missionLines.length; mli++) {
        var mItem = missionLines[mli];
        var localProg = Math.max(0, Math.min(1, (mdProg - mItem.stagger) / 0.55));
        var nPts = mItem.pts.length;
        var drawN = Math.max(2, Math.floor(nPts * localProg));
        mItem.line.geometry.setDrawRange(0, localProg > 0.01 ? drawN : 0);

        var tipIdx = localProg < 0.99
          ? Math.min(nPts - 1, drawN - 1)
          : Math.floor(((simTime * 0.16 + mli * 0.11) % 1.0) * (nPts - 1));
        var pt = mItem.pts[tipIdx];
        mItem.probe.position.set(pt.x, pt.y, pt.z);
        mItem.probe.material.opacity = (localProg > 0.01 ? 0.95 : 0) * layerRig.missionsAlpha;
      }
      updateMissionHighlight();
    }

    // Slide 11 Tab 1: Shrinking GRS oval + 3 real 3D mini-Earth spheres
    if (grsOverlayGroup) {
      grsOverlayGroup.visible = layerRig.grsAlpha > 0.005;
      if (grsOverlayGroup.visible) {
        var normY = (grsYearVal - 1880) / (2026 - 1880);
        var scX = 2.92 - normY * 1.96;
        var scY = 1.48 - normY * 0.70;
        grsRingMesh.scale.set(scX, scY, 1);
        grsRingMesh.material.opacity = 0.92 * layerRig.grsAlpha;
        grsGhostRing.material.opacity = (0.18 + 0.24 * normY) * layerRig.grsAlpha;
        for (var geI = 0; geI < grsEarths.length; geI++) {
          var gObj = grsEarths[geI];
          gObj.sphere.rotation.y += dt * 0.35;
          var eVis = (geI === 1) ? 1.0 : Math.max(0.16, 1.0 - normY * 1.25);
          gObj.mat.opacity = eVis * layerRig.grsAlpha;
          gObj.rimMat.opacity = 0.28 * eVis * layerRig.grsAlpha;
        }
      }
    }

    // Slide 11 Tab 2: Swirling polar hurricane octagon (8+1) & pentagon (5+1)
    if (polarVortexGroup) {
      polarVortexGroup.visible = layerRig.polesAlpha > 0.005;
      if (polarVortexGroup.visible) {
        var showN = (poleMode === 'north');
        polarNorthGroup.visible = showN;
        polarSouthGroup.visible = !showN;
        for (var ps = 0; ps < polarCycloneSpinners.length; ps++) {
          var spItem = polarCycloneSpinners[ps];
          var sideMatch = (showN && spItem.side > 0) || (!showN && spItem.side < 0);
          if (spItem.isWire) {
            spItem.mat.opacity = sideMatch ? spItem.baseOp * layerRig.polesAlpha : 0;
          } else {
            spItem.mat.opacity = sideMatch ? 0.92 * layerRig.polesAlpha : 0;
            if (sideMatch && spItem.mesh) {
              spItem.mesh.rotateZ(dt * spItem.speed);
            }
          }
        }
      }
    }

    // Slide 10 Tab 3: Incoming 1x Solar rays vs Outgoing 1.67x rich radiant heat waves & rings (strictly inside frame!)
    if (heatFlowGroup) {
      heatFlowGroup.visible = layerRig.heatAlpha > 0.005;
      if (heatFlowGroup.visible) {
        var ha = layerRig.heatAlpha;
        if (heatAuraSprite) {
          var auraPulse = 1.0 + Math.sin(simTime * 2.1) * 0.035;
          heatAuraSprite.scale.set(29.0 * auraPulse, 27.5 * auraPulse, 1);
          heatAuraSprite.material.opacity = (0.55 + Math.sin(simTime * 2.1) * 0.12) * ha;
        }
        for (var wi = 0; wi < heatWaveRings.length; wi++) {
          var wrObj = heatWaveRings[wi];
          var wProg = (simTime * 0.34 + wrObj.phase) % 1.0;
          var wSc = 1.0 + wProg * 0.34;
          wrObj.mesh.scale.set(wSc, wSc * 0.935, 1);
          wrObj.mat.opacity = Math.sin(wProg * Math.PI) * 0.42 * ha;
        }
        for (var hri = 0; hri < heatRays.length; hri++) {
          var hrObj = heatRays[hri];
          hrObj.line.material.opacity = 0.46 * ha;
          hrObj.coneMat.opacity = 0.88 * ha;
          var hp = (simTime * 0.62 + hrObj.phase) % 1.0;
          hrObj.bead.position.lerpVectors(hrObj.start, hrObj.end, hp);
          hrObj.bead.material.opacity = Math.sin(hp * Math.PI) * 0.95 * ha;
        }
        for (var hoi = 0; hoi < heatOutArrows.length; hoi++) {
          var arObj = heatOutArrows[hoi];
          var arrPos = arObj.line.geometry.attributes.position.array;
          var glowArr = arObj.glowLine ? arObj.glowLine.geometry.attributes.position.array : null;
          var tipWaveOff = 0;
          for (var segI = 0; segI <= 20; segI++) {
            var fs = segI / 20;
            var rSeg = arObj.rInner + fs * arObj.rSpan;
            var wv = Math.sin(fs * Math.PI * 2.5 - simTime * 4.2 + arObj.phase) * 0.22 * fs;
            if (segI === 20) tipWaveOff = wv;
            var pxW = arObj.dir.x * rSeg + arObj.perp.x * wv;
            var pyW = arObj.dir.y * rSeg * 0.935 + arObj.perp.y * wv;
            var pzW = arObj.dir.z * rSeg;
            arrPos[segI * 3] = pxW;
            arrPos[segI * 3 + 1] = pyW;
            arrPos[segI * 3 + 2] = pzW;
            if (glowArr) {
              glowArr[segI * 3] = pxW;
              glowArr[segI * 3 + 1] = pyW;
              glowArr[segI * 3 + 2] = pzW;
            }
          }
          arObj.line.geometry.attributes.position.needsUpdate = true;
          arObj.line.material.opacity = 0.90 * ha;
          if (arObj.glowLine) {
            arObj.glowLine.geometry.attributes.position.needsUpdate = true;
            arObj.glowLine.material.opacity = 0.65 * ha;
          }
          arObj.cone.position.set(
            arObj.dir.x * arObj.tipRad + arObj.perp.x * tipWaveOff,
            arObj.dir.y * arObj.tipRad * 0.935 + arObj.perp.y * tipWaveOff,
            arObj.dir.z * arObj.tipRad
          );
          arObj.coneMat.opacity = 0.95 * ha;
          if (arObj.pulse) {
            var pFrac = (simTime * 0.52 + arObj.phase) % 1.0;
            var rP = arObj.rInner + pFrac * arObj.rSpan;
            var pWv = Math.sin(pFrac * Math.PI * 2.5 - simTime * 4.2 + arObj.phase) * 0.22 * pFrac;
            arObj.pulse.position.set(
              arObj.dir.x * rP + arObj.perp.x * pWv,
              arObj.dir.y * rP * 0.935 + arObj.perp.y * pWv,
              arObj.dir.z * rP
            );
            arObj.pulse.material.opacity = Math.sin(pFrac * Math.PI) * 0.95 * ha;
          }
        }
        if (heatEmberPositions) {
          for (var hei = 0; hei < heatEmberSeeds.length; hei++) {
            var hsSeed = heatEmberSeeds[hei];
            var ep = (simTime * hsSeed.speed + hsSeed.phase) % 1.0;
            var er = 10.1 + ep * 3.7;
            heatEmberPositions[hei * 3] = hsSeed.dx * er;
            heatEmberPositions[hei * 3 + 1] = hsSeed.dy * er;
            heatEmberPositions[hei * 3 + 2] = hsSeed.dz * er;
          }
          heatEmberPoints.geometry.attributes.position.needsUpdate = true;
          heatEmberPoints.material.opacity = 0.85 * ha;
        }
      }
    }

    smoothJupSpin += (jupSpinSpeed - smoothJupSpin) * Math.min(1, dt * 3.2);
    if (jupiterFull) jupiterFull.rotation.y += dt * smoothJupSpin;
    if (earthGroup.visible && earthMesh) {
      earthMesh.rotation.y += dt * (smoothJupSpin / 2.42);
      if (earthCloudsMesh) earthCloudsMesh.rotation.y += dt * (smoothJupSpin / 2.42) * 1.35;
    }
    if (milkyWaySky) milkyWaySky.rotation.y += dt * 0.0012;
    if (starPoints) starPoints.rotation.y += dt * 0.004;
    if (heroStars) heroStars.rotation.y += dt * 0.004;

    if (magnetoGroup.visible && windPositions) {
      for (var w = 0; w < windPositions.length; w += 3) {
        windPositions[w] += dt * 28;
        if (windPositions[w] > 55) windPositions[w] = -55;
      }
      windPoints.geometry.attributes.position.needsUpdate = true;
    }

    // Slide 11 Tab 4: Dramatic C2-Smooth Comet Interception + 5-Layer Atmospheric Explosion
    if (shieldMovieGroup) {
      var showSh = layerRig.sl9Alpha > 0.005;
      shieldMovieGroup.visible = showSh;
      if (showSh) {
        var sha = layerRig.sl9Alpha;
        var su = shieldMovie.u;
        var earthVisFade = 1.0 - smootherstep(0.85, 0.96, su);
        if (shieldEarthGroup) {
          shieldEarthGroup.visible = (earthVisFade > 0.02);
          if (shEarthMat) shEarthMat.opacity = earthVisFade * sha;
          if (shieldEarthMesh) shieldEarthMesh.rotation.y += dt * 0.25;
          if (shieldEarthClouds) {
            shieldEarthClouds.rotation.y += dt * 0.34;
            shieldEarthClouds.material.opacity = 0.85 * earthVisFade * sha;
          }
          if (shieldEarthAtmo) shieldEarthAtmo.material.opacity = 0.28 * earthVisFade * sha;
        }

        var stComet = evalCometState(su, cometStB);
        var dangerStartSt = evalCometState(Math.min(su, 0.36), cometStC);
        var dArr = dangerPathLine.geometry.attributes.position.array;
        for (var dpi = 0; dpi <= 64; dpi++) {
          var df = dpi / 64;
          dArr[dpi * 3] = dangerStartSt.pos.x + (EARTH_TARGET_POS.x - dangerStartSt.pos.x) * df;
          dArr[dpi * 3 + 1] = dangerStartSt.pos.y + (EARTH_TARGET_POS.y - dangerStartSt.pos.y) * df;
          dArr[dpi * 3 + 2] = dangerStartSt.pos.z + (EARTH_TARGET_POS.z - dangerStartSt.pos.z) * df;
        }
        dangerPathLine.geometry.attributes.position.needsUpdate = true;

        var dangerPulse = su < 0.36 ? (0.48 + 0.14 * Math.sin(simTime * 7.5)) : 0.24;
        dangerPathLine.material.opacity = dangerPulse * earthVisFade * sha;
        var defReveal = smootherstep(0.32, 0.48, su);
        deflectPathLine.material.opacity = defReveal * 0.82 * earthVisFade * sha;

        // Comet rock, coma, soft plasma wake sprites & particle stream
        var cometAlive = (su < 0.725);
        cometGroup.visible = cometAlive;
        cometTailPoints.visible = cometAlive;
        for (var tsi = 0; tsi < cometTailSprites.length; tsi++) {
          cometTailSprites[tsi].sprite.visible = cometAlive;
        }
        if (cometAlive) {
          cometGroup.position.copy(stComet.pos);
          cometRockMesh.rotation.x += dt * 2.6;
          cometRockMesh.rotation.y += dt * 3.4;
          var comaPulse = 5.0 + Math.sin(simTime * 18.0) * 0.55;
          cometComaSprite.scale.set(comaPulse, comaPulse, 1);

          tmpBackTan.copy(stComet.tan).negate();
          for (var tsk = 0; tsk < cometTailSprites.length; tsk++) {
            var tsItem = cometTailSprites[tsk];
            var tf = tsItem.frac;
            var distWake = 0.9 + tf * 17.5;
            var waveA = Math.sin(simTime * 8.5 - tf * 6.0 + tsk) * (0.14 + tf * 0.42);
            var waveB = Math.cos(simTime * 7.2 - tf * 5.2 + tsk) * (0.10 + tf * 0.34);
            tsItem.sprite.position.set(
              stComet.pos.x + tmpBackTan.x * distWake + waveA,
              stComet.pos.y + tmpBackTan.y * distWake + waveB,
              stComet.pos.z + tmpBackTan.z * distWake
            );
            var wSc = 2.1 + Math.pow(tf, 0.85) * 3.1;
            tsItem.sprite.scale.set(wSc, wSc, 1);
            tsItem.mat.opacity = (0.42 * (1.0 - tf * 0.86)) * sha;
          }

          var tPosArr = cometTailPoints.geometry.attributes.position.array;
          for (var tp = 0; tp < 140; tp++) {
            var frac = tp / 140;
            var spread = frac * 1.95;
            var jitX = Math.sin(simTime * 13 + tp * 1.9) * spread * 0.48;
            var jitY = Math.cos(simTime * 11 + tp * 2.3) * spread * 0.48;
            var jitZ = Math.sin(simTime * 10 + tp * 3.1) * spread * 0.48;
            tPosArr[tp * 3] = stComet.pos.x + tmpBackTan.x * frac * 24.0 + jitX;
            tPosArr[tp * 3 + 1] = stComet.pos.y + tmpBackTan.y * frac * 24.0 + jitY;
            tPosArr[tp * 3 + 2] = stComet.pos.z + tmpBackTan.z * frac * 24.0 + jitZ;
          }
          cometTailPoints.geometry.attributes.position.needsUpdate = true;
          cometTailPoints.material.opacity = 0.94 * sha;
        }

        // Tidal disruption string-of-pearls split fragments (u in 0.48 .. 0.77)
        var splitVis = (su > 0.48 && su < 0.78);
        for (var sfi = 0; sfi < cometSplitFrags.length; sfi++) {
          var sfObj = cometSplitFrags[sfi];
          sfObj.sprite.visible = splitVis;
          if (splitVis) {
            var fu = Math.min(0.72, Math.max(0.32, su - sfObj.lag));
            var fSt = evalCometState(fu, cometStD);
            sfObj.sprite.position.copy(fSt.pos);
            sfObj.sprite.position.y += (sfi - 4) * 0.12;
            var fadeF = su > 0.70 ? Math.max(0, 1 - (su - 0.70) / 0.08) : Math.min(1, (su - 0.48) / 0.08);
            sfObj.sprite.material.opacity = fadeF * 0.92 * sha;
          }
        }

        // 5-Layer Atmospheric Explosion (e in 0 .. 1 during su in 0.715 .. 0.955)
        var expE = (su - 0.715) / 0.24;
        if (expE > 0 && expE < 1) {
          impactFxGroup.visible = true;

          // Layer 1: Blinding bolide entry flash
          var flashOp = expE < 0.08 ? (expE / 0.08) : Math.max(0, 1 - (expE - 0.08) / 0.42);
          impactCoreFlash.visible = flashOp > 0.01;
          impactCoreFlash.material.opacity = flashOp * 1.0 * sha;
          impactCoreFlash.scale.setScalar(2.0 + Math.min(1, expE / 0.22) * 16.0);

          // Layer 2: Rising turbulent mushroom fireball puffs
          if (expE < 0.22) tmpPuffCol.copy(PUFF_C0);
          else if (expE < 0.52) tmpPuffCol.lerpColors(PUFF_C0, PUFF_C1, (expE - 0.22) / 0.30);
          else if (expE < 0.80) tmpPuffCol.lerpColors(PUFF_C1, PUFF_C2, (expE - 0.52) / 0.28);
          else tmpPuffCol.lerpColors(PUFF_C2, PUFF_C3, (expE - 0.80) / 0.20);

          var puffOp = expE < 0.14 ? (expE / 0.14) : Math.max(0, 1 - (expE - 0.14) / 0.86);
          for (var fbi = 0; fbi < impactFireballs.length; fbi++) {
            var fbItem = impactFireballs[fbi];
            fbItem.mat.color.copy(tmpPuffCol);
            fbItem.mat.opacity = puffOp * 0.68 * sha;
            var zRise = 0.25 + Math.pow(expE, 0.72) * fbItem.zSpeed * 1.45;
            var rExpand = 1.0 + expE * fbItem.radSpread * 2.2;
            fbItem.sprite.position.set(fbItem.ox * rExpand, fbItem.oy * rExpand, zRise);
            fbItem.sprite.scale.setScalar(fbItem.baseSc * (0.75 + Math.pow(expE, 0.65) * 3.1));
          }

          // Layer 3: Ballistic ejecta sparks arcing back under Jupiter gravity
          var tDeb = expE * 1.5;
          var debOp = Math.max(0, 1 - expE / 0.85);
          for (var dbi = 0; dbi < impactDebrisSeeds.length; dbi++) {
            var sd = impactDebrisSeeds[dbi];
            var zArc = Math.max(0.05, sd.vz * tDeb - 0.5 * sd.grav * tDeb * tDeb);
            impactDebrisPos[dbi * 3] = sd.vx * tDeb;
            impactDebrisPos[dbi * 3 + 1] = sd.vy * tDeb;
            impactDebrisPos[dbi * 3 + 2] = zArc;
          }
          impactDebrisPoints.geometry.attributes.position.needsUpdate = true;
          impactDebrisPoints.material.opacity = debOp * 0.95 * sha;
          impactDebrisPoints.visible = debOp > 0.01;

          // Layer 4: 2 Staggered warm atmospheric shockwaves
          for (var iwi = 0; iwi < impactWaves.length; iwi++) {
            var iwItem = impactWaves[iwi];
            var wp = (expE - iwItem.startE) / iwItem.durE;
            if (wp > 0 && wp < 1) {
              iwItem.mesh.visible = true;
              iwItem.mesh.scale.setScalar(1.0 + Math.pow(wp, 0.72) * iwItem.maxScale);
              iwItem.mat.opacity = Math.sin(wp * Math.PI) * 0.55 * sha;
            } else {
              iwItem.mesh.visible = false;
            }
          }
        } else {
          impactFxGroup.visible = false;
        }
      }
    }

    // Project Slide 2 Earth 3D Pin (#s02-earth-pin)
    if (!earthPinEl) {
      earthPinEl = document.getElementById('s02-earth-pin');
      earthPinTextEl = document.getElementById('s02-earth-pin-text');
    }
    if (earthPinEl) {
      if (currentScene === 1 && currentStep === 0 && layerRig.earthAlpha > 0.55 && earthGroup && tmpEarthPinVec) {
        tmpEarthPinVec.set(earthGroup.position.x, earthGroup.position.y + 1.05, earthGroup.position.z);
        earthPinEl.classList.remove('is-below');
        projectPin(earthPinEl, earthPinTextEl, tmpEarthPinVec, 'ЗЕМЛЯ · В 11,2 РАЗА МЕНЬШЕ', 0.48);
      } else {
        earthPinEl.classList.remove('is-visible', 'is-below');
      }
    }

    // Project Slide 10 3D Pins (#s11-pin-a, #s11-pin-b)
    if (!pinAEl) {
      pinAEl = document.getElementById('s11-pin-a');
      pinATextEl = document.getElementById('s11-pin-a-text');
      pinBEl = document.getElementById('s11-pin-b');
      pinBTextEl = document.getElementById('s11-pin-b-text');
    }
    if (pinAEl && pinBEl) {
      var shieldVideoOn = currentStep === 4 && Boolean(window.JupiterDeck3D && window.JupiterDeck3D.usesShieldVideo && window.JupiterDeck3D.usesShieldVideo());
      var hidePins = (currentScene !== 9) || shieldMovie.active || shieldVideoOn || !tmpProjVecB;
      if (hidePins) {
        pinAEl.classList.remove('is-visible', 'is-below');
        pinBEl.classList.remove('is-visible', 'is-below');
      } else if (currentStep === 0 && layerRig.baryAlpha > 0.55) {
        pinAEl.classList.add('is-below');
        projectPin(pinAEl, pinATextEl, BARY_VEC, 'ЦЕНТР ВРАЩЕНИЯ · ВНЕ СОЛНЦА', 0.48);
        pinBEl.classList.remove('is-below');
        if (sunGroup) {
          tmpProjVecB.copy(sunGroup.position);
          tmpProjVecB.y += 9.8;
          projectPin(pinBEl, pinBTextEl, tmpProjVecB, 'СОЛНЦЕ ОПИСЫВАЕТ ПЕТЛЮ', 0.48);
        }
      } else if (currentStep === 1 && layerRig.grsAlpha > 0.55 && grsPinAnchor) {
        pinAEl.classList.remove('is-below');
        jupiterFull.updateMatrixWorld(true);
        grsPinAnchor.getWorldPosition(tmpProjVecB);
        var yrNorm = (grsYearVal - 1880) / (2026 - 1880);
        var kmShow = Math.round(41000 - yrNorm * (41000 - 13500));
        var eShow = (kmShow / 12742).toFixed(1).replace('.', ',');
        projectPin(pinAEl, pinATextEl, tmpProjVecB, String(grsYearVal) + ' Г. · ~' + kmShow.toLocaleString('ru-RU') + ' КМ (' + eShow + ' ЗЕМЛИ)', 0.48);
        pinBEl.classList.remove('is-visible', 'is-below');
      } else if (currentStep === 2 && layerRig.polesAlpha > 0.55) {
        pinAEl.classList.remove('is-below');
        jupiterGroup.updateMatrixWorld(true);
        var activePinObj = (poleMode === 'south') ? polarSouthPin : polarNorthPin;
        if (activePinObj) {
          activePinObj.getWorldPosition(tmpProjVecB);
          projectPin(pinAEl, pinATextEl, tmpProjVecB, poleMode === 'south' ? 'ЮГ · ПЯТИУГОЛЬНИК (5+1)' : 'СЕВЕР · ВОСЬМИУГОЛЬНИК (8+1)', 0.48);
        }
        pinBEl.classList.remove('is-visible', 'is-below');
      } else if (currentStep === 3 && layerRig.heatAlpha > 0.55) {
        pinAEl.classList.remove('is-below');
        pinBEl.classList.remove('is-below');
        projectPin(pinAEl, pinATextEl, HEAT_PIN_A, '1,0× ПОТОК ОТ СОЛНЦА →', 0.45);
        projectPin(pinBEl, pinBTextEl, HEAT_PIN_B, '1,67× ТЕПЛА ИЗ НЕДР ↑', 0.45);
      } else if (currentStep === 4 && layerRig.sl9Alpha > 0.55 && shieldMovie.u >= 0.9) {
        pinAEl.classList.add('is-below');
        projectPin(pinAEl, pinATextEl, IMPACT_WORLD, 'ШРАМЫ УДАРА · ЮПИТЕР СПАС ЗЕМЛЮ', 0.46);
        pinBEl.classList.remove('is-visible', 'is-below');
      } else {
        pinAEl.classList.remove('is-visible', 'is-below');
        pinBEl.classList.remove('is-visible', 'is-below');
      }
    }

    // Project 3D Cutaway probe -> floating DOM callout
    if (!calloutEl) {
      calloutEl = document.getElementById('s06-3d-callout');
      calloutTextEl = document.getElementById('s06-callout-text');
    }
    if (calloutEl) {
      if (currentScene === 4 && layerRig.cutawayOpen > 0.45 && cutawayProbeMesh && tmpProjVec) {
        jupiterCutawayGroup.updateMatrixWorld(true);
        cutawayProbeMesh.getWorldPosition(tmpProjVec);
        tmpProjVec.project(camera);
        var cx = Math.min(window.innerWidth * 0.43, Math.max(120, (tmpProjVec.x * 0.5 + 0.5) * window.innerWidth));
        var cy = Math.min(window.innerHeight * 0.78, Math.max(145, (-tmpProjVec.y * 0.5 + 0.5) * window.innerHeight));
        if (calloutEl._lastPx === undefined || Math.abs(cx - calloutEl._lastPx) > 0.1 || Math.abs(cy - calloutEl._lastPy) > 0.1) {
          calloutEl._lastPx = cx;
          calloutEl._lastPy = cy;
          calloutEl.style.setProperty('--px', cx.toFixed(1) + 'px');
          calloutEl.style.setProperty('--py', cy.toFixed(1) + 'px');
        }
        if (calloutTextEl && calloutTextEl.textContent !== cutawayCalloutLabel) {
          calloutTextEl.textContent = cutawayCalloutLabel;
        }
        calloutEl.classList.add('is-visible');
      } else {
        calloutEl.classList.remove('is-visible');
      }
    }

    // Project Slide 13 Jupiter limb occlusion & horizon anchor
    updateAlienHorizonOcclusion();

    renderMain();
    rafId = requestAnimationFrame(renderFrame);
  }

  window.JupiterWorld = {
    init: function () {
      canvas = document.getElementById('world3d');
      if (!canvas || typeof THREE === 'undefined') return Promise.resolve(false);

      renderer = new THREE.WebGLRenderer({
        canvas: canvas,
        antialias: cinemaMode,
        powerPreference: 'high-performance',
        stencil: false
      });
      renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
      renderer.setSize(window.innerWidth, window.innerHeight, false);
      renderer.outputEncoding = THREE.sRGBEncoding;
      renderer.toneMapping = cinemaMode ? THREE.ACESFilmicToneMapping : THREE.NoToneMapping;
      renderer.toneMappingExposure = 1.02;
      renderer.shadowMap.enabled = true;
      renderer.shadowMap.type = THREE.PCFSoftShadowMap;
      renderer.shadowMap.autoUpdate = false;

      scene = new THREE.Scene();
      scene.background = new THREE.Color(0x030408);
      scene.fog = new THREE.FogExp2(0x04060C, 0.0042);

      camera = new THREE.PerspectiveCamera(38, window.innerWidth / window.innerHeight, 0.2, 1600);

      sunLightRef = new THREE.DirectionalLight(0xFFF1DC, 1.55);
      sunLightRef.name = 'sunLight';
      sunLightRef.position.set(14, 28, 12);
      sunLightRef.castShadow = true;
      sunLightRef.shadow.mapSize.set(2048, 2048);
      sunLightRef.shadow.camera.left = -14;
      sunLightRef.shadow.camera.right = 14;
      sunLightRef.shadow.camera.top = 14;
      sunLightRef.shadow.camera.bottom = -14;
      sunLightRef.shadow.camera.near = 1;
      sunLightRef.shadow.camera.far = 140;
      sunLightRef.shadow.bias = -0.0006;
      sunLightRef.shadow.normalBias = 0.02;

      fillLight = new THREE.DirectionalLight(0x6F8FC8, 0.18);
      fillLight.position.set(-24, -8, 20);

      rimLight = new THREE.DirectionalLight(0x7FC4FF, 0.85);
      rimLight.position.set(-28, -10, -24);

      hemiLight = new THREE.HemisphereLight(0x2B3F66, 0x1A0F08, 0.30);

      scene.add(
        sunLightRef, sunLightRef.target,
        fillLight, fillLight.target,
        rimLight, rimLight.target,
        hemiLight
      );

      var fontWait = (document.fonts && document.fonts.ready)
        ? document.fonts.ready.then(function () {
          if (!document.fonts.load) return null;
          return Promise.all([
            document.fonts.load('500 200px Manrope').catch(function () {}),
            document.fonts.load('600 200px Manrope').catch(function () {}),
            document.fonts.load('400 200px "Russo One"').catch(function () {})
          ]);
        })
        : Promise.resolve();

      return Promise.all([loadBase64Textures(), fontWait]).then(function () {
        buildStarsAndNebula();
        buildJupiter();
        buildTitleMesh();
        buildEarthAndSun();
        buildMagnetosphere();
        buildMoonsSwarm();
        buildGalileanMoons();
        buildMissionsAndSL9();
        if (cinemaMode || offlineRenderMode || urlSearch.indexOf('realtime=1') !== -1) {
          ensureSolarIntroBuilt();
        }
        buildMassScale();

        disableFogOnSubtree(massScaleGroup);
        disableFogOnSubtree(sunGroup);
        if (titleMat) titleMat.fog = false;

        initQualityController();
        applyRenderSize();

        if (cinemaMode) {
          initCinemaPost(window.innerWidth, window.innerHeight);
        } else {
          initPost();
        }

        warmUpGpu();

        onResizeHandler = function () { pendingResize = true; };
        onPointerMoveHandler = function (e) {
          if (e.pointerType && e.pointerType !== 'mouse') return;
          var w = window.innerWidth || 1;
          var h = window.innerHeight || 1;
          mouseNx = (e.clientX / w - 0.5) * 2;
          mouseNy = -(e.clientY / h - 0.5) * 2;
        };
        onPointerResetHandler = function () {
          mouseNx = 0;
          mouseNy = 0;
        };
        onContextLostHandler = function (e) {
          e.preventDefault();
          contextLost = true;
        };
        onContextRestoredHandler = function () {
          contextLost = false;
          if (!cinemaMode) rebuildPost();
          pendingResize = true;
        };
        onVisibilityChangeHandler = function () {
          if (document.hidden) {
            if (rafId !== null) { cancelAnimationFrame(rafId); rafId = null; }
          } else if (ready && !renderPaused && !offlineRenderMode && rafId === null) {
            lastTs = 0;
            rafId = requestAnimationFrame(renderFrame);
          }
        };

        window.addEventListener('resize', onResizeHandler);
        document.addEventListener('fullscreenchange', onResizeHandler);
        window.addEventListener('pointermove', onPointerMoveHandler);
        window.addEventListener('blur', onPointerResetHandler);
        document.addEventListener('mouseleave', onPointerResetHandler);
        document.addEventListener('visibilitychange', onVisibilityChangeHandler);
        canvas.addEventListener('webglcontextlost', onContextLostHandler);
        canvas.addEventListener('webglcontextrestored', onContextRestoredHandler);

        ready = true;
        flyTo(0, 0, true);
        if (!offlineRenderMode && !renderPaused) renderFrame(performance.now());
        return true;
      });
    },
    isReady: function () { return ready; },
    isRenderPaused: function () { return renderPaused; },
    setRenderPaused: function (p) {
      var next = Boolean(p);
      renderPaused = next;
      if (next) {
        if (rafId !== null) { cancelAnimationFrame(rafId); rafId = null; }
      } else if (ready && !offlineRenderMode && !document.hidden && rafId === null) {
        lastTs = 0;
        rafId = requestAnimationFrame(renderFrame);
      }
    },
    warmUpAllScenes: function (onProgress) {
      if (!ready) return Promise.resolve({ medianMs: 0, tier: qualityState ? qualityState.tier : 1, tierName: '' });
      var shots = [
        [0, 0], [1, 0], [1, 1], [2, 0], [3, 0], [4, 2], [5, 0], [6, 0],
        [7, 0], [8, 2], [9, 0], [9, 1], [9, 2], [9, 3], [10, 0], [11, 0], [12, 0]
      ];
      var frameMs = [];
      var idx = 0;
      var prevPaused = renderPaused;
      renderPaused = true;
      if (rafId !== null) { cancelAnimationFrame(rafId); rafId = null; }

      return new Promise(function (resolve) {
        function stepNext() {
          if (idx >= shots.length) {
            var tail = frameMs.slice(-8).sort(function (a, b) { return a - b; });
            var medianMs = tail.length ? tail[Math.floor(tail.length / 2)] : 0;
            if (qualityState && qualityState.auto && medianMs > 24 && qualityState.tier < QUALITY_TIERS.length - 1) {
              applyQualityTier(qualityState.tier + 1);
              flyTo(0, 0, true);
              camSm.init = false;
              renderMain();
            } else {
              flyTo(0, 0, true);
              camSm.init = false;
              renderMain();
            }
            renderPaused = prevPaused;
            resolve({
              medianMs: Number(medianMs.toFixed(1)),
              tier: qualityState ? qualityState.tier : 1,
              tierName: qualityState ? QUALITY_TIERS[qualityState.tier].name : 'Высокое'
            });
            return;
          }
          var pair = shots[idx];
          var t0 = performance.now();
          flyTo(pair[0], pair[1], true);
          camSm.init = false;
          renderMain();
          var dtMs = performance.now() - t0;
          frameMs.push(dtMs);
          idx++;
          if (typeof onProgress === 'function') {
            try { onProgress(idx, shots.length); } catch (e) {}
          }
          if (typeof requestAnimationFrame === 'function') requestAnimationFrame(stepNext);
          else setTimeout(stepNext, 0);
        }
        if (typeof requestAnimationFrame === 'function') requestAnimationFrame(stepNext);
        else setTimeout(stepNext, 0);
      });
    },
    renderIntroFrame: function (tSec, dtVal) {
      if (!ready) return;
      ensureSolarIntroBuilt();
      var tClamped = Math.max(0, Math.min(INTRO_DURATION, tSec));
      var d = dtVal || (1.0 / 60.0);
      simTime = tClamped;
      introRig.t = tClamped;
      introState = tClamped === 0 ? 'standby' : 'playing';
      cacheIntroDom();
      if (introOverlayEl) introOverlayEl.classList.add('is-visible');
      if (introHintEl) introHintEl.classList.add('is-gone');
      var iv = document.getElementById('intro-video');
      if (iv) iv.classList.remove('is-active');
      document.body.classList.add('is-intro-active');
      if (cinemaMode && cinemaPost) renderCinemaFrame(tClamped, d);
      else { applyIntroAtTime(tClamped, d); renderMain(); }
    },
    startIntroStandby: function () {
      if (!ready) return;
      ensureSolarIntroBuilt();
      if (introTween) { introTween.kill(); introTween = null; }
      renderPaused = false;
      introState = 'standby';
      introRig.t = 0;
      cacheIntroDom();
      var iv = document.getElementById('intro-video');
      if (iv) { try { iv.pause(); } catch (e) {} iv.classList.remove('is-active'); }
      if (introOverlayEl) introOverlayEl.classList.add('is-visible');
      if (introHintEl) introHintEl.classList.remove('is-gone');
      if (introTitleEl) introTitleEl.style.opacity = '0';
      if (introCardEl) introCardEl.style.opacity = '0';
      if (introFlashEl) introFlashEl.style.opacity = '0';
      document.body.classList.add('is-intro-active');
      if (cinemaMode && cinemaPost) renderCinemaFrame(0, 0.016);
      else { applyIntroAtTime(0, 0.016); renderMain(); }
      if (!offlineRenderMode && !document.hidden && rafId === null) {
        lastTs = 0;
        rafId = requestAnimationFrame(renderFrame);
      }
    },
    playIntro: function (onComplete) {
      if (!ready) { if (onComplete) onComplete(); return; }
      ensureSolarIntroBuilt();
      if (introTween) { introTween.kill(); introTween = null; }
      renderPaused = false;
      cacheIntroDom();
      var iv = document.getElementById('intro-video');
      if (iv) { try { iv.pause(); } catch (e) {} iv.classList.remove('is-active'); }
      introOnDone = onComplete || null;
      introState = 'playing';
      introRig.t = 0;
      if (introOverlayEl) introOverlayEl.classList.add('is-visible');
      if (introHintEl) introHintEl.classList.add('is-gone');
      document.body.classList.add('is-intro-active');
      if (!offlineRenderMode && !document.hidden && rafId === null) {
        lastTs = 0;
        rafId = requestAnimationFrame(renderFrame);
      }
      if (typeof gsap === 'undefined') {
        finishIntroPlayback();
        return;
      }
      introTween = gsap.to(introRig, {
        t: INTRO_DURATION,
        duration: INTRO_DURATION,
        ease: 'none',
        onComplete: finishIntroPlayback
      });
    },
    skipIntro: function () {
      if (!ready) return;
      introOnDone = null;
      camSm.init = false;
      finishIntroPlayback();
      renderMain();
    },
    previewIntroAt: function (sec) {
      if (!ready) return;
      ensureSolarIntroBuilt();
      if (introTween) { introTween.kill(); introTween = null; }
      renderPaused = false;
      introOnDone = null;
      camSm.init = false;
      var iv = document.getElementById('intro-video');
      if (iv) { try { iv.pause(); } catch (e) {} iv.classList.remove('is-active'); }
      var tVal = Math.max(0, Math.min(INTRO_DURATION, sec));
      introRig.t = tVal;
      if (tVal >= INTRO_DURATION) {
        finishIntroPlayback();
        renderMain();
        return;
      }
      introState = tVal === 0 ? 'standby' : 'playing';
      cacheIntroDom();
      if (introOverlayEl) introOverlayEl.classList.add('is-visible');
      if (introHintEl) introHintEl.classList.toggle('is-gone', introState !== 'standby');
      document.body.classList.add('is-intro-active');
      if (cinemaMode && cinemaPost) renderCinemaFrame(tVal, 1.0 / 60.0);
      else { applyIntroAtTime(tVal, 0.016); renderMain(); }
    },
    getIntroState: function () { return introState; },
    flyTo: function (sIdx, stIdx) { flyTo(sIdx, stIdx, false); },
    snapTo: function (sIdx, stIdx) {
      camSm.init = false;
      flyTo(sIdx, stIdx, true);
      if (ready) renderMain();
    },
    setCutawayDepth: function (norm, layerIdx, shortLabel) {
      var targetR;
      if (norm <= 0.25) {
        targetR = 9.85 - (norm / 0.25) * 0.50;
      } else if (norm <= 0.65) {
        targetR = 9.35 - ((norm - 0.25) / 0.40) * 3.65;
      } else if (norm <= 0.85) {
        targetR = 5.70 - ((norm - 0.65) / 0.20) * 3.20;
      } else {
        targetR = 2.50 - ((norm - 0.85) / 0.15) * 1.15;
      }
      if (typeof layerIdx === 'number') cutawayProbeLayerIdx = layerIdx;
      else cutawayProbeLayerIdx = norm < 0.14 ? 0 : (norm < 0.34 ? 1 : (norm < 0.52 ? 2 : (norm < 0.75 ? 3 : 4)));
      if (shortLabel) cutawayCalloutLabel = shortLabel;
      if (typeof gsap !== 'undefined') {
        gsap.to(camRig, { cutawayR: targetR, duration: 0.9, ease: 'power2.out' });
      } else {
        camRig.cutawayR = targetR;
      }
      if (cutawayCoreMesh) cutawayCoreMesh.scale.setScalar(norm > 0.72 ? 1.12 : 1.0);
    },
    getTrackedMoonNdc: function (moonIdx) {
      if (!galileanMeshes || !camera || !tmpProjVec) return null;
      var gm = galileanMeshes[moonIdx || 0];
      if (!gm) return null;
      gm.holder.updateMatrixWorld(true);
      gm.holder.getWorldPosition(tmpProjVec);
      tmpProjVec.project(camera);
      return { x: Number(tmpProjVec.x.toFixed(3)), y: Number(tmpProjVec.y.toFixed(3)) };
    },
    setGrsYear: function (yr) { grsYearVal = yr; },
    setPoleMode: function (mode, instant) {
      var nextMode = (mode === 'south') ? 'south' : 'north';
      if (!instant && nextMode === poleMode && currentScene === 9 && currentStep === 2) return;
      poleMode = nextMode;
      if (currentScene === 9 && currentStep === 2) {
        var tgt = getShotTarget(9, 2);
        if (!instant && typeof gsap !== 'undefined') {
          gsap.killTweensOf(camRig);
          startCurvedFlight(tgt, {
            curved: true,
            dur: 2.15,
            side: -7.5,
            up: 0,
            depth: 24.0,
            bank: poleMode === 'south' ? -0.020 : 0.020
          });
        } else {
          if (typeof gsap !== 'undefined') {
            gsap.killTweensOf(camFlight);
            gsap.killTweensOf(camRig);
          }
          camFlight.active = false;
          camBankRoll = 0;
          camSm.init = false;
          Object.keys(tgt).forEach(function (k) { camRig[k] = tgt[k]; });
          if (ready) renderMain();
        }
      }
    },
    getCamRigState: function () {
      return {
        px: Number(camRig.px.toFixed(3)),
        py: Number(camRig.py.toFixed(3)),
        pz: Number(camRig.pz.toFixed(3)),
        active: Boolean(camFlight.active || (moonFromPose && moonBlend.t < 0.999))
      };
    },
    replayCometShield: function () {
      if (currentScene === 9 && currentStep === 4) {
        startCometShieldMovie();
      }
    },
    replayMassScale: function () {
      if (currentScene === 1 && currentStep === 1) {
        startMassScaleMovie(false, true);
      }
    },
    setMassScaleTime: function (sec) {
      stopMassScaleMovie();
      scaleFromPan = false;
      scaleMovie.t = Math.max(0, Math.min(SCALE_DURATION, sec));
    },
    getMassScaleState: function () {
      return {
        jupVisible: Boolean(jupiterGroup && jupiterGroup.visible),
        jupScale: jupiterGroup ? Number(jupiterGroup.scale.x.toFixed(4)) : 0,
        jupPos: jupiterGroup ? [
          Number(jupiterGroup.position.x.toFixed(3)),
          Number(jupiterGroup.position.y.toFixed(3)),
          Number(jupiterGroup.position.z.toFixed(3))
        ] : [0, 0, 0],
        scaleAlpha: Number(layerRig.scaleAlpha.toFixed(4)),
        scaleT: Number(scaleMovie.t.toFixed(3)),
        beamAngle: scaleBeamGroup ? Number(scaleBeamGroup.rotation.z.toFixed(4)) : 0,
        planetRadii: scalePlanets.map(function (p) { return { r: Number(p.r.toFixed(4)) }; })
      };
    },
    previewCometAt: function (u) {
      if (shieldTween) {
        shieldTween.kill();
        shieldTween = null;
      }
      if (typeof gsap !== 'undefined') {
        gsap.killTweensOf(camFlight);
        gsap.killTweensOf(camRig);
      }
      camFlight.active = false;
      camBankRoll = 0;
      camSm.init = false;
      camRig.thermalInt = 0;
      camRig.sunX = 22; camRig.sunY = 14; camRig.sunZ = 24; camRig.sunInt = 1.55;
      layerRig.heatAlpha = 0;
      shieldMovie.active = false;
      var cu = Math.max(0, Math.min(1, u));
      shieldMovie.u = cu;
      if (cu >= 0.999) {
        var endTgt = getShotTarget(9, 4);
        Object.keys(endTgt).forEach(function (k) { camRig[k] = endTgt[k]; });
      }
      if (cu < 0.36) {
        setCinemaHud(true, 'ОПАСНЫЙ ОБЪЕКТ · КУРС ПРЯМО НА ЗЕМЛЮ');
      } else if (cu < 0.71) {
        setCinemaHud(true, 'ГРАВИТАЦИЯ ЮПИТЕРА ИСКРИВЛЯЕТ ТРАЕКТОРИЮ');
      } else if (cu < 0.87) {
        setCinemaHud(true, 'УДАР ПРИНЯТ · ЗЕМЛЯ СПАСЕНА');
      } else {
        setCinemaHud(false, '');
      }
    },
    getThermalInt: function () { return Number(camRig.thermalInt.toFixed(3)); },
    setMission: function (id) { selectedMissionId = id; updateMissionHighlight(); },
    setGalileanSpeed: function (sp) { galileanSpeedMult = sp; },
    setBrightBoost: function (on) {
      highContrastMode = on;
      var exp = on ? 1.16 : 1.02;
      if (renderer) renderer.toneMappingExposure = exp;
      if (post && post.compMat) post.compMat.uniforms.uExposure.value = exp;
    },
    cycleQuality: function () {
      if (!qualityState) return 'Авто';
      if (qualityState.auto) {
        qualityState.auto = false;
        applyQualityTier(0, 1.0);
        try { window.localStorage.setItem('jupiter.quality', '0'); } catch (e) {}
      } else if (qualityState.tier < QUALITY_TIERS.length - 1) {
        var nextT = qualityState.tier + 1;
        applyQualityTier(nextT, QUALITY_TIERS[nextT].maxScale);
        try { window.localStorage.setItem('jupiter.quality', String(nextT)); } catch (e) {}
      } else {
        qualityState.auto = true;
        qualityState.highWindows = 0;
        qualityState.failedCeiling = 1.0;
        try { window.localStorage.removeItem('jupiter.quality'); } catch (e) {}
        var autoInit = computeInitialQuality(this.getGpuInfo());
        applyQualityTier(autoInit.tier, autoInit.scale);
      }
      return qualityState.auto ? ('Авто (' + QUALITY_TIERS[qualityState.tier].name + ')') : QUALITY_TIERS[qualityState.tier].name;
    },
    getQualityInfo: function () {
      if (!qualityState) return null;
      var t = QUALITY_TIERS[qualityState.tier];
      return {
        auto: qualityState.auto,
        tier: qualityState.tier,
        tierName: t.name,
        scale: Number(qualityState.scale.toFixed(2)),
        pixelRatio: Number(qualityState.pixelRatio.toFixed(2)),
        fps: qualityState.fps,
        msaa: post ? post.msaa : 0,
        bloomLevels: post ? post.levels : 0,
        halfFloat: post ? post.isHalfFloat : false
      };
    },
    getGpuInfo: function () {
      if (!renderer) return 'no-webgl';
      var gl = renderer.getContext();
      var ext = gl && gl.getExtension('WEBGL_debug_renderer_info');
      return ext ? gl.getParameter(ext.UNMASKED_RENDERER_WEBGL) : 'WebGL OK';
    },
    destroy: function () {
      ready = false;
      if (rafId !== null) { cancelAnimationFrame(rafId); rafId = null; }
      if (introTween) { introTween.kill(); introTween = null; }
      if (shieldTween) { shieldTween.kill(); shieldTween = null; }
      if (scaleTween) { scaleTween.kill(); scaleTween = null; }
      if (typeof gsap !== 'undefined') {
        gsap.killTweensOf(camFlight);
        gsap.killTweensOf(camRig);
        gsap.killTweensOf(layerRig);
        gsap.killTweensOf(moonBlend);
      }
      if (onResizeHandler) {
        window.removeEventListener('resize', onResizeHandler);
        document.removeEventListener('fullscreenchange', onResizeHandler);
      }
      if (onPointerMoveHandler) window.removeEventListener('pointermove', onPointerMoveHandler);
      if (onPointerResetHandler) {
        window.removeEventListener('blur', onPointerResetHandler);
        document.removeEventListener('mouseleave', onPointerResetHandler);
      }
      if (onVisibilityChangeHandler) document.removeEventListener('visibilitychange', onVisibilityChangeHandler);
      if (canvas && onContextLostHandler) canvas.removeEventListener('webglcontextlost', onContextLostHandler);
      if (canvas && onContextRestoredHandler) canvas.removeEventListener('webglcontextrestored', onContextRestoredHandler);

      var disposeTex = function (tx) { if (tx && tx.dispose) tx.dispose(); };
      var disposeMat = function (m) {
        if (!m) return;
        disposeTex(m.map); disposeTex(m.bumpMap); disposeTex(m.alphaMap); disposeTex(m.emissiveMap);
        if (m.uniforms) {
          Object.keys(m.uniforms).forEach(function (uk) {
            var val = m.uniforms[uk] && m.uniforms[uk].value;
            if (val && val.isTexture) disposeTex(val);
          });
        }
        if (m.dispose) m.dispose();
      };
      if (scene) {
        scene.traverse(function (obj) {
          if (obj.geometry && obj.geometry.dispose) obj.geometry.dispose();
          if (Array.isArray(obj.material)) obj.material.forEach(disposeMat);
          else if (obj.material) disposeMat(obj.material);
        });
      }
      Object.keys(texCache).forEach(function (k) { disposeTex(texCache[k]); });
      Object.keys(introTexMap).forEach(function (k) { disposeTex(introTexMap[k]); });
      Object.keys(glowTexCache).forEach(function (k) { disposeTex(glowTexCache[k]); });
      disposeTex(introSaturnRingTex);
      disposeTex(introUranusRingTex);
      disposeTex(introNeptuneRingTex);
      disposeTex(introEmptyNightTex);

      disposePost();
      if (cinemaPost) {
        ['rtScene', 'rtAccumA', 'rtAccumB', 'rtBright', 'rtBlurH1', 'rtBlurV1', 'rtBlurH2', 'rtBlurV2', 'rtAnam1', 'rtAnam2'].forEach(function (rk) {
          if (cinemaPost[rk] && cinemaPost[rk].dispose) cinemaPost[rk].dispose();
        });
        ['accumMat', 'brightMat', 'blurMat', 'anamMat', 'compMat'].forEach(function (mk) {
          if (cinemaPost[mk] && cinemaPost[mk].dispose) cinemaPost[mk].dispose();
        });
        if (cinemaPost.quadMesh && cinemaPost.quadMesh.geometry) cinemaPost.quadMesh.geometry.dispose();
        cinemaPost = null;
      }
      if (renderer) {
        renderer.dispose();
        renderer = null;
      }
      document.body.classList.remove('has-post-fx');
    }
  };
})();
