# Registro de resultados — Open Problem 4.1

Cada entrada: afirmación, estado (Lean / cálculo exacto / numérico), script o módulo que la
reproduce y fecha. "Numérico" = no certificado.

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

## Abierto
- AL6ab5a7a [Q₁ = P₁]: análogo pendiente (dominancia en `new_octics_dominance.py`; inversión sin
  calcular).
- Para AL6ab5a7b y AL6ab7aa: buscar cortes del sistema reducido con fibra pequeña o con puntos
  sobre ℚ(a), o probar la obstrucción para *todos* los cortes.
