# Registro de resultados — Open Problem 4.1

Cada entrada: afirmación, estado (Lean / cálculo exacto / numérico), script o módulo que la
reproduce y fecha. "Numérico" = no certificado.

Hipótesis de trabajo para las obstrucciones por torres: cada paso de construcción disponible
genera una extensión de grado ≤ `D_max = 22` (la misma hipótesis que `TowerSmoothness.lean`).

## Familias descartadas o con cortes obstruidos

### AL6ab9 — descartada
- La óctica factoriza en dos cuárticas conjugadas sobre ℤ√(a²+b²) ⇒ Gal ⊂ S₄≀S₂ (orden 1152),
  no contiene A₈. **Lean:** `DualCubicAL6ab9.lean`.

### AL6ab7aa, Caso 7 — corte obstruido (por grado)
- Grado de la fibra inversa 138 = 2·3·23; el primo 23 > 22. **Lean:** `TowerSmoothness.lean`
  (`case7_inv_138_obstructed`). Scripts: `octic_inverse_fiber.py`, `octic_bj_monodromy.py`.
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
