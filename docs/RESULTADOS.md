# Registro de resultados — Open Problem 4.1

Cada entrada: afirmación, estado (Lean / cálculo exacto / numérico), script o módulo que la
reproduce y fecha. "Numérico" = no certificado.

> **Estado vigente (2026-12-24).** Cota de paso D = 15 por el censo exacto de 558 sistemas
> (módulo p con datos aleatorios: evidencia fuerte, no prueba) ⇒ **7 ≤ n ≤ 15** para el OP 4.1,
> condicional a esa cota. Las entradas con D = 21 y n ≤ 22 / n ≤ 16 de más abajo son históricas.
> El «21» de Alperin–Lang no nombra ningún sistema; sus tablas dan como mayor factor 15
> (AL6ab7ab), y la complejidad (grado de f₀, hasta 18 en AL6ab*) incluye soluciones degeneradas.
> Para n ≥ 13 hace falta un paso con ≥ n soluciones genuinas: 7 sistemas para n = 13, 3 para
> n = 14, sólo AL6ab7ab para n = 15. Ojo: 132 = 2²·3·11 sólo se obstruye por Gal = S₁₃₂.

## Marco de obstrucción (Lean: `TowerObstruction.lean`, 2026-11-28)

- **Origen de la cota:** Alperin & Lang (*One-, Two-, and Multi-Fold Origami Axioms*): cada 2FA da
  4 ecuaciones de grado ≤ 4 en 4 incógnitas (Bézout ≤ 192), pero "at most 21 solutions in the
  worst case" (bases de Gröbner en Magma). Es una cota **computacional**, no un teorema; en Lean
  entra como `twoFoldStepBound := 21` (modelado). Los pasos de 1 pliegue tienen grado ≤ 3.
  La constante 22 de `TowerSmoothness.lean` la cubre.
- **Modelo:** todo número construible con 2 pliegues sobre K está en `InTower K 21`
  (torre de adjunciones con polinomio mínimo de grado ≤ 21 en cada paso).
- **Teorema (`prime_le_of_inTower`, probado sin axiomas):** si `InTower K D x`, todo primo que
  divide `[normalClosure K K(x) : K]` es ≤ D. Clave: la clausura normal de una torre de pasos ≤ D
  está contenida en otra torre de pasos ≤ D (conjugados + concatenación).
- **Corolarios:** `not_inTower_of_prime_dvd_degree` (obstrucción por grado),
  `not_inTower_of_factorial` (obstrucción por Gal = Sₙ), y las aplicaciones condicionales
  `case7_obstructed` (grado 215), `case7_galois_obstructed` (215!) y `al6ab5a7b_s0_obstructed`
  (clausura normal de grado 132!).
- **Cota superior para el OP 4.1 (2026-11-29):** la ecuación general de grado n tiene clausura
  normal de grado n!; si n ≥ 23, el primo 23 > 21 la divide ⇒ el origami de 2 pliegues **no resuelve
  la ecuación general de grado n ≥ 23**. Respuesta al OP 4.1: **7 ≤ n ≤ 22** (condicionado a la cota
  de 21 de Alperin–Lang). Lean: `twoFold_general_degree_bound`; versión con cota de paso D:
  `general_degree_bound_of_step_bound` (si un censo diera D ≤ 16 ⇒ n ≤ 16).
- **Censo de los 2FAs (2026-11-29)** (`scripts/census/`, `scripts/data/census_2fa.json`): 558
  sistemas finitos (superconjunto de los 489; 247 sin AL10 frente a 203), resueltos por homotopía de
  grado total sin caminos fallidos y con 2 semillas: **máximo 15 soluciones** (AL6ab7ab); distribución
  d: 1:91, 2:93, 3:82, 4:101, 5:37, 6:35, 7:19, 8:34, 9:6, 10:30, 11:6, 12:17, 13:4, 14:2, 15:1.
  Reproduce 24/26 grados conocidos (discrepan AL3a6b5b7a y AL3a6b7aa, en el sentido de menos
  soluciones). Los 7 con d ≥ 13 confirmados exactamente (factor irreducible sobre ℚ de grado d).
  Separables excluidos = dos pasos de ≤ 16 (Bézout); datos compartidos = especialización (no
  aumenta el nº de soluciones aisladas). ⇒ todo paso ≤ 16 ⇒ **OP 4.1: 7 ≤ n ≤ 16**. Lean:
  `twoFold_general_degree_bound_census` (con `twoFoldStepBoundCensus = 16`, modelado).
- **Afinado a n ≤ 15 (2026-12-09, en papel):** (i) los "separables" no son pasos de 2 pliegues:
  F_a se fija con dos condiciones propias (AL2/AL3/AL6 ⇒ construible con 1 pliegue, ≤ 3) y luego
  cada alineamiento restante es una condición de 1 pliegue sobre F_b (≤ 3) ⇒ cota de paso real
  D = 15. (ii) Factores de composición: el grupo de la clausura normal de una torre de pasos ≤ D
  tiene todos sus factores de composición como secciones de S_D; si resuelve una ecuación con
  grupo Sₙ, Aₙ es sección de S_D ⇒ n!/2 ≤ D! ⇒ n ≤ D. ⇒ **OP 4.1: 7 ≤ n ≤ 15**. Grados 14–15
  requerirían AL6ab7ab o AL6ab7a10a/b; grado 15 sólo AL6ab7ab (grupo S₁₅). Bajar de 15 por teoría
  de grupos es imposible (S₁₅ existe); requeriría analizar esas familias concretas.
  **Formalizado en Lean (2026-12-09)**, `CompositionBound.lean`: `le_of_galois_perm_of_tower` (si E/K es
  de Galois con grupo Sₙ, n ≥ 5, y E está en una torre de pasos ≤ D, entonces n ≤ D; prueba por la
  cadena de fijadores Gal(E/E∩Kⱼ), disjunción lineal y simplicidad de Aₙ) y
  `twoFold_general_degree_bound_sharp` (n ≤ 15 con `twoFoldStepBoundSharp = 15`, modelado del censo).
- **Salvedad:** obstruye que los *parámetros de un corte concreto* sean construibles; no prueba
  que la óctica sea irresoluble con 2 pliegues (otras construcciones podrían resolverla).
- Hull (*Origametry*) sólo define construibilidad para 1 pliegue (Def. 3.1) y no da cota superior
  para 2 pliegues; la literatura posterior (König–Nedrenco 2016, Lucero 2018–19) no trata ócticas.

## Familias descartadas o con cortes obstruidos

### AL6ab9 — descartada
- La óctica factoriza en dos cuárticas conjugadas sobre ℤ√(a²+b²) ⇒ Gal ⊂ S₄≀S₂ (orden 1152),
  no contiene A₈. **Lean:** `DualCubicAL6ab9.lean`.

### AL6ab7aa, Caso 7 — corte de Bring–Jerrard obstruido (grado y Galois), certificado
Fecha: 2026-11-28. Script: `scripts/case7_dedekind.py`; datos `scripts/data/case7_dedekind*.json`.
- Sistema 4×4 en (X, A, B, λ) de `octic_bj_monodromy.py` (μ = −a₀A²λ⁴/(4B³)), validado: un punto
  racional conocido anula el sistema y el residuo original exactamente.
- **N_inv = 215 = 5·43** (no 138): constante en 3 bases y 66+13 primos ~2⁶²; A separa las hojas; todas
  no singulares. Eliminante genuino reconstruido sobre ℚ (CRT, verificado con primos reservados),
  **irreducible**.
- **Gal = S₂₁₅** (Dedekind, 1566 primos): 197-ciclo (p = 4611686018427387761, patrón [1,4,13,197],
  107.5 < 197 < 213 ⇒ primitivo ⇒ ⊇ A₂₁₅ por Jordan) y el mismo patrón es impar.
- Obstrucción: 43 > 21 divide el grado (y |Gal|). **Lean:** `case7_inv_215_obstructed`
  (`TowerSmoothness`), `case7_obstructed` y `case7_galois_obstructed` (`TowerObstruction`), condicionales.
- El valor 138 de la monodromía numérica era **incorrecto** (recuento incompleto: caminos fallidos
  saltados en silencio + parada por estancamiento). Salvedad: obstruye este corte, no AL6ab7aa entera.
- `octic_inverse_fiber.py` / `octic_filter_fiber.py` / `octic_bj_analysis.py` tratan el mapa sin
  normalizar del caso 7 (grado 1, cálculo exacto mod 1009), no la fibra de Bring–Jerrard.
- Salvedad: obstruye el *corte* usado (sistema 4×4 en X, A, B, λ), no AL6ab7aa entera.

### AL6ab5a7b [Q₁ = P₁] — corte s = 0 obstruido (por grupo de Galois)
Fecha: 2026-11-28.
- **Dominancia (corte c = 0, 7 parámetros):** rango del jacobiano 7/8 (mónicos), 6/6 (mod Aff₁),
  5/5 (mod PGL₂), 4/4 (mod Bring–Jerrard); bloque 5-lineal (x₂, y₂, β, γ) rango 4/4.
  Script: `al6ab5a7b_inversion.py` (parte 1). *Cálculo exacto de rango.*
- **Inversión (corte s = 0, sistema 3×3 en (c, X, η), λ = η³, D = d₀η⁴):**
  - Grado genuino de la fibra: **N_inv = 132** (no 76). Eliminante genuino en c, constante en
    3 puntos base (r1, r2, z0) y 24–70 primos cada uno; c separa las hojas.
    *Cálculo exacto* (resultantes mod p + CRT). Script: `al6ab5a7b_dedekind.py`.
  - Irreducible sobre ℚ en r1 = (−5,−3,−4,4,2) y r2 = (2,6,−1,−3,−5)
    [orden (a₄,a₃,a₂,a₁,d₀)]: reconstrucción CRT verificada con primos reservados.
  - **Gal = S₁₃₂** sobre ℚ(a₄..a₁, d₀) (certificados de Dedekind, datos en
    `scripts/data/al6ab5a7b_dedekind_{r1,r2,z0}.json`):
    - q-ciclo, r1: p = 4611686018427387751, patrón [1, 34, 97] ⇒ 97-ciclo, 66 < 97 < 130 ⇒
      primitivo ⇒ (Jordan) ⊇ A₁₃₂.
    - Impar, r2: p = 4611686018427387587, patrón [6, 24, 102].
  - Validación del sistema (`al6ab5a7b_validate.py`): los modelos simbólicos b_k, A_k coinciden
    con los del tracker numérico; las ecuaciones difieren sólo en factores det; en la base z0
    (construida desde la parametrización original) el punto (5/4, 25/9, 1) anula el sistema
    original exactamente y c = 5/4 es raíz del eliminante genuino (3 primos).
- **Consecuencia:** cualquier punto de la fibra genera una extensión cuyo cierre de Galois tiene
  A₁₃₂ como factor de composición (131 divide su orden); una torre de pasos de grado ≤ 22 sólo
  produce grupos con primos ≤ 19. ⇒ El corte s = 0 de AL6ab5a7b **no** resuelve ócticas generales.
- **Salvedad:** obstruye el corte s = 0, no la familia AL6ab5a7b entera (la fibra completa sobre
  una óctica tiene dimensión positiva; otros cortes podrían tener puntos construibles).
- **Pendiente (no esencial):** reconciliar con la monodromía numérica, que encontró 76 (77) hojas.
  Hipótesis: el tracker no alcanza hojas con |z| grande (`is_valid_root` descarta |z| > 1e6, y se
  observaron hojas con |X| ≈ 5.7·10⁶). La monodromía numérica de este sistema no es fiable;
  usar métodos exactos.

### AL6ab5a7b [Q₁ = P₁] — mapa completo sin normalizar (NUMÉRICO, no certificado)
Fecha: 2026-11-28. Scripts: `scripts/hc/` (HomotopyContinuation.jl 2.24.1), modelo exportado de
`al6ab5a7b_slices.py` y verificado contra Lean (dif. relativa ~1e-15).
- Φ: (c, s, x₀, y₀, α, β, γ, p, q) ↦ coeficientes de H en u⁰..u⁸ tiene jacobiano de rango 9
  (exacto): dominante sobre las ócticas sin ninguna normalización, fibra finita.
- **deg Φ ≥ 230** (230 soluciones certificadas y distintas por `certify`, 0 reales); la monodromía
  se estabiliza en 230 en 3 ejecuciones independientes. Trace test NO concluyente (`nothing`):
  caminos que fallan cerca de L → ∞ (soluciones con p ≈ β, q ≈ −α, i.e. (x₂, y₂) ≈ (0, 1)).
- Si deg Φ = 230 = 2·5·23: como el origen A⁹ es irreducible, la fibra genérica es una sola órbita
  de Galois ⇒ todo punto genera una extensión de grado 230 ⇒ 23 > 22 ⇒ obstruido por
  `TowerSmoothness` (para este corte g = id). **Pendiente certificar 230 exacto.**
- Cortes normalizados (Aff₁ / PGL₂): grados ≥ 533 … ≥ 1678 (sin estabilizar). No reducen el grado.

### AL6ab5a7a [Q₁ = P₁] — estructura (exacto) y un recubrimiento auxiliar
Fecha: 2026-11-28. Script: `scripts/al6ab5a7a_dedekind.py`; datos `scripts/data/al6ab5a7a_dedekind_*.json`.
- Modelo traducido del Lean y verificado (forma lineal, líder c·α − s·β, H(0) = 4cα(−4c(1+y₀))³
  en s = 0, concordancia con `new_octics_dominance.py`).
- **No dominante sin normalizar:** el jacobiano de (N, L) ↦ coeficientes tiene rango 8/9; M(N) tiene
  rango 4 (β actúa como calibre; núcleo (0,1,c(1+y₀),1,0) en s = 0). Parámetros efectivos: 7.
- **Dominante módulo afines:** cortes s = 0 y c = 0: rangos 6/8 (mónicos), 6/6 (mod Aff₁),
  5/5 (mod PGL₂), 4/4 (mod BJ).
- El corte s = 0 con objetivo Bring–Jerrard + escala está **sobredeterminado** (7 incógnitas,
  8 ecuaciones): no es un problema de inversión para ócticas genéricas.
- Recubrimiento auxiliar "a₁ libre" (objetivos BJ con a₁ determinado por la solución, una
  subfamilia de codimensión 1): grado 144 = 2⁴·3², irreducible, Gal = S₁₄₄ (certificados: q-ciclo
  107, p = 4611686018427386911, patrón [9,12,16,107]; impar [24,53,67]). **No obstruye nada** sobre
  ócticas genéricas; sólo ilustra que la prueba por grado fallaría (144 sin primos > 3) mientras que
  la de Galois detecta el obstáculo.
- **Corte s = 0 con normalización afín** (`scripts/al6ab5a7a_affine.py`, `scripts/hc/al6ab5a7a_affine.jl`):
  calibre β = 0 legítimo (núcleo de M con β = 1); sistema cuadrado 9×9 en (c, x₀, y₀, α, γ, p, q, λ, μ),
  validado con una solución racional exacta (jacobiano de rango 9). HomotopyContinuation:
  **≥ 1493 soluciones certificadas** (semilla 1, dos veces, parada heurística); semilla 2 cortada por
  tiempo en 1015; trace test sin terminar; sin permutaciones completas; espurias (λ = 0, c = 0,
  c = 1/2) sin descontar. **NUMÉRICO, no certificado.** No hay inversión racional (grado ≫ 1).
  Si el grado fuera exactamente 1493 (primo > 21) quedaría obstruido; sin probar.

### Círculo-parábola AL3a6b* — criba (2026-11-28)
Scripts: `scripts/circle_parabola/` (`cp_model.py`, `triage.py`, `galois.py`, `dominance.py`); datos
`scripts/data/circle_parabola_*.json`. Modelo: parábola normalizada x² = 4y, F_b tangente
(parámetro u), F_a recta por P de pendiente m; definiciones reconstruidas del texto de Alperin–Lang
(los glifos de la Fig. 4 se pierden en la extracción; convención a/b calibrada con 5 combinaciones
cuyos grados coinciden).
| Axioma | grado (AL) | Gal (Dedekind, 3 especializaciones) | rango mónico / Aff₁ / PGL₂ |
|---|---|---|---|
| AL3a6b5a7b | 8 (8) | S₈ | 8/8, 6/6, 5/5 |
| AL3a6b7bb | 8 (8) | S₈ | 8/8, 6/6, 5/5 |
| AL3a6b5a10a | 8 (8), irreducible sin factores espurios | S₈ | 8/8, 6/6, 5/5 |
| AL3a6b5b7a | **7** (AL: 8) — discrepancia sin explicar | S₇ | 7/7 |
| AL3a6b7aa | **6** (AL: 10) — discrepancia sin explicar | S₆ | 6/6 |
| AL3a6b7ab | 10 (10) | S₁₀ | 10/10, 8/8, 7/7 |
| AL3a6b7a10b | 10 (10) | S₁₀ | 10/10, 8/8, 7/7 |
- Ninguno colapsa a 1 pliegue. Rangos de dominancia calculados numéricamente (60 dígitos).
- **Calibración** (`scripts/circle_parabola/calibrate*.py`, `scripts/data/circle_parabola_calibration.json`):
  reflexiones comprobadas contra la reflexión euclídea (20 casos, 0 fallos); el modelo reproduce
  13/15 grados de Alperin–Lang (también 4b = 3, 8 = 4, 9 = 6); en todos, el número de soluciones
  en carta proyectiva con forma lineal genérica = grado del factor máximo (nada en el infinito ni
  pendientes compartidas). Discrepancias estables en 5 semillas: 5b7a (7 vs 8) y 7aa (6 vs 10;
  Bézout 12 = 6 genuinas + 6 isotrópicas). Las 10 definiciones del modelo se cotejaron con la
  Figura 4 original de Alperin–Lang (2026-11-28) y coinciden, incluida la convención a/b: la
  discrepancia no es de definiciones (¿errata de la tabla u objetos compartidos dentro del axioma?).
  Los candidatos 5a7b, 7bb y 5a10a tienen exactamente 8 soluciones: sus conclusiones se mantienen.
- **Candidatos serios:** AL3a6b5a7b, AL3a6b7bb, AL3a6b5a10a: grado 8, Gal = S₈ y rango 8/8 en
  ócticas mónicas.
- **Inversión sin normalizar** (`scripts/circle_parabola/invert.py`, `jac_exact.py`, `mono*.py`):
  - Rango del jacobiano **exacto** (sobre ℚ, 3 puntos): 8/8 en 5a10a y 5a7b (8 parámetros ⇒ Φ
    dominante y genéricamente finito); 8/10 en 7bb (10 parámetros ⇒ **fibra de dimensión 2**).
  - deg Φ ≥ 1084 (5a10a) y ≥ 727 (5a7b): cotas inferiores por monodromía numérica (puntos
    distintos con residuo ≤ 6e-10), sin saturar. ⇒ **no hay inversión racional** en ninguno de los dos.
    Galois de la fibra sin certificar (no es viable exactamente con N ≥ 700): sin obstrucción probada.
  - 7bb, corte q₁ = 3, r₁ = −2: ≥ 34 puntos (sin saturar). Como la fibra es una superficie, otros
    cortes podrían tener grado pequeño o puntos racionales: **es la vía positiva más prometedora**.
  - Salvedad de modelado: 5b7a y 7aa no reproducen los grados de Alperin–Lang.
- **AL3a6b7bb, barrido de cortes** (`scripts/circle_parabola/slices_7bb.py`, `slices_mono.py`;
  datos `scripts/data/circle_parabola_7bb_slices_*`):
  - 14 cortes de 2 condiciones **dominantes** (rango exacto 8, factor de grado 8): una condición
    sobre Q₁ y otra sobre Q₂ (directriz, eje, parábola, rectas y = 1, x = 1, y = −2…) o M₁ fijada
    por dos puntos (M₁ = Q₁Q₂, FQ₂, PQ₂; M₁ ∋ Q₂ y M₂ ∋ Q₁).
  - No dominantes: fijar un solo punto (Q = F, P, O), M = directriz o eje, etc. dan rango 7 (o
    menos); P = F y Q₁ = Q₂ bajan el factor a grado 4; M₁ = M₂ a grado 6.
  - Fibras numéricas (sin saturar): entre ≥ 22 y ≥ 56 en los cortes medidos, con crecimiento
    aproximadamente geométrico; M₁ = FQ₂ quedó abierto (≥ 14, muy lento). **Ningún corte natural
    con fibra pequeña**: no se encontró inversión racional ni candidato con grupo resoluble.
    NUMÉRICO; 5 cortes dominantes sin medir.

### Especializaciones que se parten en una óctica (2026-11-28)
Scripts: `scripts/splitting/` (`lib.py`, `geo.py`, `ext_scan.py`, `analyze.py`, `effpar.py`, `mono.py`);
datos `scripts/data/splitting_*.json` (tabla completa: `splitting_candidates.json`).
- Grados genéricos reproducidos: AL6ab5ab 10, AL6ab7aa 11, AL6ab7ab 15, AL6ab7a10a 14,
  AL3a6b7ab 10, AL3a6b7a10b 10 (todos = Alperin–Lang).
- Barrido de ~285–1710 especializaciones por familia (1–2 condiciones); ~280 con factor de grado 8.
- **Nuevas ócticas dominantes con Gal = S₈** (rangos mónico/Aff₁/PGL₂ = 8/6/5, numérico de alta
  precisión): AL3a6b7ab y AL3a6b7a10b con M₁ = directriz (8 parámetros efectivos);
  AL6ab7a10a con F₁ = F₂ y L₂ = D₂ (8); AL6ab7aa / AL6ab7ab con Q = F₁ y M = D₁ (8).
- **6 parámetros efectivos, rangos 6/6/5**: AL3a6b7ab con M₁ = M₂ = D; AL3a6b7a10b con M₁ = L₂ = D.
  Con normalización de Möbius (construible con 1 pliegue) la fibra sobre una óctica genérica es
  una **curva**. Si tiene una componente de género 0 definida sobre K, hay puntos sobre una
  extensión cuadrática ⇒ construcción positiva.
- **Curva de fibra de A** (`scripts/fibre_curves/`): sistema H_θ(m) = κ·(cm+d)⁸P((m+b)/(cm+d)) en
  10 incógnitas, validado (punto construido exacto, rango 9 ⇒ curva; Julia = Python). Witness set
  sin saturar: una sola órbita de monodromía supera **15 000 puntos** en la coordenada b (crecimiento
  ×1.5–1.8 por lazo); 25–45 % de caminos fallidos en un test de ida y vuelta (puntos con |x| hasta
  10¹⁰). Componentes y género **no determinados**; un grado ≥ 10⁴ hace muy improbable una cónica.
  NUMÉRICO, no fiable para la descomposición. Familia B no calculada.
- AL6ab7aa con M₂ ∥ M₁ (y variantes): colapso (sólo primos 2 y 3). AL6ab5ab con Q₁ = F₂, Q₂ = F₁:
  S₈ pero sólo 4 parámetros (no dominante).
- Tamaños de fibra: no estimados (monodromía numérica mal condicionada; cotas ≥ 1 … ≥ 22).
- Observación general: con normalización de Möbius toda familia de 8 parámetros dominante tiene
  fibras de dimensión 3; los "cortes" sin normalizar son una elección, no la pregunta completa.

### König–Nedrenco (sépticas, AL6ab8) — reproducción desde la geometría (2026-11-29)
Scripts: `scripts/kn_septic/` (step1–5, lemma2, example_A7); datos `scripts/data/kn_septic_summary.json`.
- Cúbica de origami (X²+Y²)(aX+bY)+t₁X²+t₂XY+t₃Y² verificada; Lema 2 verificado (signo de a
  corregido: a = 2/(t₁+t₃−2e−2f t₀)). Reflejo de S = vértice por las tangentes de y = x²/4: cisoide
  (u³, −2u²)/(u²+4) con cúspide en S.
- Séptica: grado 9 − 2 (puntos en el infinito, factor u²+4) = 7; coeficientes **afines en t₀..t₃**;
  identidades: mónica y **coeficiente de W¹ ≡ 0** (por la cúspide).
- Inversión (f = 0): objetivo normalizado por traslación (absorbe W¹) y escala ν; 6 ecuaciones,
  6 incógnitas (t₀..t₃, e, ν); W⁶..W³ triangulares en t's; quedan 2 ecuaciones en (e, ν); su
  resultante en ν da **p_e de grado 8, par** (simetría especular x ↦ −x), cuártica en e² con Gal S₄
  (resoluble). Verificación extremo a extremo: error 1e−34. Ejemplo A₇ reproducido (disc. 2⁸·31²·157²).
- **Receta estructural:** (1) sistema lineal de curvas de origami evaluado sobre una curva racional
  FIJA ⇒ coeficientes afines; (2) identidades de la familia que absorben la normalización del
  objetivo (mónica, W¹ = 0 por una cúspide); (3) recuento que deja 2 no lineales con resultante de
  grado bajo; (4) una simetría geométrica que hace par la ecuación auxiliar.

### Correcciones tras el feedback del profesor (2026-12-11)
- **Censo exacto** (`scripts/census_exact/`, `scripts/data/census_exact_all.json`): los 558 sistemas
  resueltos con bases de Gröbner sobre F_p (Groebner.jl), 2 semillas × 2 primos ~2⁶², sin homotopía:
  el número de soluciones genuinas coincide con el censo en los 558; máximo 15 (AL6ab7ab); el
  polinomio mínimo de una forma lineal es libre de cuadrados y de grado = dim del cociente, e
  irreducible sobre ℚ en todos (patrones mod hasta 30 primos).
- **Completitud de las fibras sobre r₁** (`scripts/fibre_check/`): caso 7 (215) y AL6ab5a7b s=0 (132):
  todos los factores clasificados en 2 primos (ninguno genuino perdido), segundo orden de eliminación
  con el mismo polinomio, puntos simples; los lugares excluidos son la definición abierta del corte.
  Certificados nuevos: irreducible mod 1003039 (215) y 1000367 (132), ciclos 179/101, impares.
- **Discrepancias con Alperin–Lang** (`scripts/al_discrepancy/`): en la carta de pendiente, cada
  axioma 3a6b*/3ab* tiene un par isotrópico extra (X = Z = ±i), estable por Galois. Explica AL3ab7ab
  (cuadrática × séxtica) y el 10 de AL3a6b7aa (6 + par doble). AL3a6b5b7a (7 vs 8) sigue sin explicar.
- Artículo reestructurado: un solo teorema con D (n ≤ D) y una sola hipótesis (D = 15); certificados
  para una óctica racional explícita; crédito a Alperin–Lang; corrección sobre el origami de 1 pliegue.

## Abierto
- AL6ab5a7a [Q₁ = P₁]: certificar el grado del corte afín s = 0 (≥ 1493).
- Para AL6ab5a7b y AL6ab7aa: buscar cortes del sistema reducido con fibra pequeña o con puntos
  sobre ℚ(a), o probar la obstrucción para *todos* los cortes.
