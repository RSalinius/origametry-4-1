# Results log — Open Problem 4.1

English version of `docs/RESULTADOS.md` (the Spanish file is the working log; if they differ, the Spanish file is the more recent).

Each entry: claim, status (Lean / exact computation / numerical), script or module that
reproduces it, and date. "Numerical" = not certified.

> **Current status (2026-12-24).** Step bound D = 15 from the exact census of 558 systems
> (modulo p at random data: strong evidence, not a proof) ⇒ **7 ≤ n ≤ 15** for OP 4.1,
> conditional on that bound. The entries below with D = 21 and n ≤ 22 / n ≤ 16 are historical.
> Alperin–Lang's "21" names no system; their tables give 15 as the largest factor (AL6ab7ab), and
> the complexity (degree of f₀, up to 18 for AL6ab*) includes degenerate solutions.
> For n ≥ 13 a step with ≥ n genuine solutions is needed: 7 systems for n = 13, 3 for n = 14,
> only AL6ab7ab for n = 15. Note: 132 = 2²·3·11 is obstructed only through Gal = S₁₃₂.

## Obstruction framework (Lean: `TowerObstruction.lean`, 2026-11-28)

- **Origin of the bound:** Alperin & Lang (*One-, Two-, and Multi-Fold Origami Axioms*): each 2FA gives
  4 equations of degree ≤ 4 in 4 unknowns (Bézout ≤ 192), but "at most 21 solutions in the
  worst case" (Gröbner bases in Magma). This is a **computational** bound, not a theorem; in Lean
  it enters as `twoFoldStepBound := 21` (modelled). One-fold steps have degree ≤ 3.
  The constant 22 of `TowerSmoothness.lean` covers it.
- **Model:** every number constructible with two folds over K lies in `InTower K 21`
  (tower of adjunctions with minimal polynomial of degree ≤ 21 at each step).
- **Theorem (`prime_le_of_inTower`, proved without axioms):** if `InTower K D x`, every prime
  dividing `[normalClosure K K(x) : K]` is ≤ D. Key point: the normal closure of a tower of steps ≤ D
  is contained in another tower of steps ≤ D (conjugates + concatenation).
- **Corollaries:** `not_inTower_of_prime_dvd_degree` (obstruction by degree),
  `not_inTower_of_factorial` (obstruction by Gal = Sₙ), and the conditional applications
  `case7_obstructed` (degree 215), `case7_galois_obstructed` (215!) and `al6ab5a7b_s0_obstructed`
  (normal closure of degree 132!).
- **Upper bound for OP 4.1 (2026-11-29):** the general equation of degree n has a normal closure of
  degree n!; if n ≥ 23, the prime 23 > 21 divides it ⇒ two-fold origami **does not solve the
  general equation of degree n ≥ 23**. Answer to OP 4.1: **7 ≤ n ≤ 22** (conditional on the bound
  of 21 of Alperin–Lang). Lean: `twoFold_general_degree_bound`; version with step bound D:
  `general_degree_bound_of_step_bound` (if a census gave D ≤ 16 ⇒ n ≤ 16).
- **Census of the 2FAs (2026-11-29)** (`scripts/census/`, `scripts/data/census_2fa.json`): 558
  finite systems (a superset of the 489; 247 without AL10 versus 203), solved by total-degree
  homotopy with no failed paths and with 2 seeds: **maximum 15 solutions** (AL6ab7ab); distribution
  d: 1:91, 2:93, 3:82, 4:101, 5:37, 6:35, 7:19, 8:34, 9:6, 10:30, 11:6, 12:17, 13:4, 14:2, 15:1.
  It reproduces 24/26 known degrees (AL3a6b5b7a and AL3a6b7aa disagree, in the direction of fewer
  solutions). The 7 with d ≥ 13 are confirmed exactly (irreducible factor over ℚ of degree d).
  Separable ones excluded = two steps of ≤ 16 (Bézout); shared data = specialisation (does not
  increase the number of isolated solutions). ⇒ every step ≤ 16 ⇒ **OP 4.1: 7 ≤ n ≤ 16**. Lean:
  `twoFold_general_degree_bound_census` (with `twoFoldStepBoundCensus = 16`, modelled).
- **Refined to n ≤ 15 (2026-12-09, on paper):** (i) the "separable" ones are not two-fold steps:
  F_a is fixed by two conditions of its own (AL2/AL3/AL6 ⇒ constructible with one fold, ≤ 3) and then
  each remaining alignment is a one-fold condition on F_b (≤ 3) ⇒ true step bound
  D = 15. (ii) Composition factors: the group of the normal closure of a tower of steps ≤ D
  has all its composition factors as sections of S_D; if it solves an equation with
  group Sₙ, Aₙ is a section of S_D ⇒ n!/2 ≤ D! ⇒ n ≤ D. ⇒ **OP 4.1: 7 ≤ n ≤ 15**. Degrees 14–15
  would require AL6ab7ab or AL6ab7a10a/b; degree 15 only AL6ab7ab (group S₁₅). Going below 15 by group
  theory is impossible (S₁₅ exists); it would require analysing those specific families.
  **Formalised in Lean (2026-12-09)**, `CompositionBound.lean`: `le_of_galois_perm_of_tower` (if E/K is
  Galois with group Sₙ, n ≥ 5, and E lies in a tower of steps ≤ D, then n ≤ D; proof via the
  chain of stabilisers Gal(E/E∩Kⱼ), linear disjointness and simplicity of Aₙ) and
  `twoFold_general_degree_bound_sharp` (n ≤ 15 with `twoFoldStepBoundSharp = 15`, modelling the census).
- **Caveat:** it obstructs the *parameters of a specific slice* from being constructible; it does not
  prove that the octic is unsolvable with two folds (other constructions might solve it).
- Hull (*Origametry*) only defines constructibility for one fold (Def. 3.1) and gives no upper bound
  for two folds; the later literature (König–Nedrenco 2016, Lucero 2018–19) does not treat octics.

## Discarded families or families with obstructed slices

### AL6ab9 — discarded
- The octic factors into two conjugate quartics over ℤ√(a²+b²) ⇒ Gal ⊂ S₄≀S₂ (order 1152),
  which does not contain A₈. **Lean:** `DualCubicAL6ab9.lean`.

### AL6ab7aa, Case 7 — Bring–Jerrard slice obstructed (degree and Galois), certified
Date: 2026-11-28. Script: `scripts/case7_dedekind.py`; data `scripts/data/case7_dedekind*.json`.
- 4×4 system in (X, A, B, λ) from `octic_bj_monodromy.py` (μ = −a₀A²λ⁴/(4B³)), validated: a known
  rational point annihilates the system and the original residual exactly.
- **N_inv = 215 = 5·43** (not 138): constant over 3 bases and 66+13 primes ~2⁶²; A separates the
  sheets; all non-singular. Genuine eliminant reconstructed over ℚ (CRT, verified with reserved
  primes), **irreducible**.
- **Gal = S₂₁₅** (Dedekind, 1566 primes): 197-cycle (p = 4611686018427387761, pattern [1,4,13,197],
  107.5 < 197 < 213 ⇒ primitive ⇒ ⊇ A₂₁₅ by Jordan) and the same pattern is odd.
- Obstruction: 43 > 21 divides the degree (and |Gal|). **Lean:** `case7_inv_215_obstructed`
  (`TowerSmoothness`), `case7_obstructed` and `case7_galois_obstructed` (`TowerObstruction`), conditional.
- The value 138 from the numerical monodromy was **incorrect** (incomplete count: failed paths
  silently skipped + stagnation stop). Caveat: it obstructs this slice, not the whole of AL6ab7aa.
- `octic_inverse_fiber.py` / `octic_filter_fiber.py` / `octic_bj_analysis.py` treat the unnormalised
  map of case 7 (degree 1, exact computation mod 1009), not the Bring–Jerrard fibre.
- Caveat: it obstructs the *slice* used (4×4 system in X, A, B, λ), not the whole of AL6ab7aa.

### AL6ab5a7b [Q₁ = P₁] — slice s = 0 obstructed (by Galois group)
Date: 2026-11-28.
- **Dominance (slice c = 0, 7 parameters):** Jacobian rank 7/8 (monic), 6/6 (mod Aff₁),
  5/5 (mod PGL₂), 4/4 (mod Bring–Jerrard); 5-linear block (x₂, y₂, β, γ) rank 4/4.
  Script: `al6ab5a7b_inversion.py` (part 1). *Exact rank computation.*
- **Inversion (slice s = 0, 3×3 system in (c, X, η), λ = η³, D = d₀η⁴):**
  - Genuine degree of the fibre: **N_inv = 132** (not 76). Genuine eliminant in c, constant over
    3 base points (r1, r2, z0) and 24–70 primes each; c separates the sheets.
    *Exact computation* (resultants mod p + CRT). Script: `al6ab5a7b_dedekind.py`.
  - Irreducible over ℚ at r1 = (−5,−3,−4,4,2) and r2 = (2,6,−1,−3,−5)
    [order (a₄,a₃,a₂,a₁,d₀)]: CRT reconstruction verified with reserved primes.
  - **Gal = S₁₃₂** over ℚ(a₄..a₁, d₀) (Dedekind certificates, data in
    `scripts/data/al6ab5a7b_dedekind_{r1,r2,z0}.json`):
    - q-cycle, r1: p = 4611686018427387751, pattern [1, 34, 97] ⇒ 97-cycle, 66 < 97 < 130 ⇒
      primitive ⇒ (Jordan) ⊇ A₁₃₂.
    - Odd, r2: p = 4611686018427387587, pattern [6, 24, 102].
  - Validation of the system (`al6ab5a7b_validate.py`): the symbolic models b_k, A_k coincide
    with those of the numerical tracker; the equations differ only by det factors; on the base z0
    (built from the original parametrisation) the point (5/4, 25/9, 1) annihilates the original
    system exactly and c = 5/4 is a root of the genuine eliminant (3 primes).
- **Consequence:** any point of the fibre generates an extension whose Galois closure has
  A₁₃₂ as a composition factor (131 divides its order); a tower of steps of degree ≤ 22 only
  produces groups with primes ≤ 19. ⇒ The slice s = 0 of AL6ab5a7b does **not** solve general octics.
- **Caveat:** it obstructs the slice s = 0, not the whole AL6ab5a7b family (the complete fibre over
  an octic has positive dimension; other slices might have constructible points).
- **Pending (not essential):** reconcile with the numerical monodromy, which found 76 (77) sheets.
  Hypothesis: the tracker does not reach sheets with large |z| (`is_valid_root` discards |z| > 1e6, and
  sheets with |X| ≈ 5.7·10⁶ were observed). The numerical monodromy of this system is not reliable;
  use exact methods.

### AL6ab5a7b [Q₁ = P₁] — full unnormalised map (NUMERICAL, not certified)
Date: 2026-11-28. Scripts: `scripts/hc/` (HomotopyContinuation.jl 2.24.1), model exported from
`al6ab5a7b_slices.py` and verified against Lean (relative diff. ~1e-15).
- Φ: (c, s, x₀, y₀, α, β, γ, p, q) ↦ coefficients of H in u⁰..u⁸ has Jacobian of rank 9
  (exact): dominant over the octics with no normalisation at all, finite fibre.
- **deg Φ ≥ 230** (230 certified and distinct solutions by `certify`, 0 real); the monodromy
  stabilises at 230 in 3 independent runs. Trace test NOT conclusive (`nothing`):
  paths that fail near L → ∞ (solutions with p ≈ β, q ≈ −α, i.e. (x₂, y₂) ≈ (0, 1)).
- If deg Φ = 230 = 2·5·23: since the source A⁹ is irreducible, the generic fibre is a single Galois
  orbit ⇒ every point generates an extension of degree 230 ⇒ 23 > 22 ⇒ obstructed by
  `TowerSmoothness` (for this slice g = id). **Pending: certify exactly 230.**
- Normalised slices (Aff₁ / PGL₂): degrees ≥ 533 … ≥ 1678 (not stabilised). They do not reduce the degree.

### AL6ab5a7a [Q₁ = P₁] — structure (exact) and an auxiliary covering
Date: 2026-11-28. Script: `scripts/al6ab5a7a_dedekind.py`; data `scripts/data/al6ab5a7a_dedekind_*.json`.
- Model translated from the Lean and verified (linear form, leader c·α − s·β, H(0) = 4cα(−4c(1+y₀))³
  at s = 0, agreement with `new_octics_dominance.py`).
- **Not dominant without normalisation:** the Jacobian of (N, L) ↦ coefficients has rank 8/9; M(N) has
  rank 4 (β acts as a gauge; kernel (0,1,c(1+y₀),1,0) at s = 0). Effective parameters: 7.
- **Dominant modulo affine maps:** slices s = 0 and c = 0: ranks 6/8 (monic), 6/6 (mod Aff₁),
  5/5 (mod PGL₂), 4/4 (mod BJ).
- The slice s = 0 with Bring–Jerrard target + scale is **overdetermined** (7 unknowns,
  8 equations): it is not an inversion problem for generic octics.
- Auxiliary covering "a₁ free" (BJ targets with a₁ determined by the solution, a
  subfamily of codimension 1): degree 144 = 2⁴·3², irreducible, Gal = S₁₄₄ (certificates: q-cycle
  107, p = 4611686018427386911, pattern [9,12,16,107]; odd [24,53,67]). It **obstructs nothing** over
  generic octics; it only illustrates that the degree proof would fail (144 has no primes > 3) whereas
  the Galois one detects the obstacle.
- **Slice s = 0 with affine normalisation** (`scripts/al6ab5a7a_affine.py`, `scripts/hc/al6ab5a7a_affine.jl`):
  gauge β = 0 legitimate (kernel of M with β = 1); square 9×9 system in (c, x₀, y₀, α, γ, p, q, λ, μ),
  validated with an exact rational solution (Jacobian of rank 9). HomotopyContinuation:
  **≥ 1493 certified solutions** (seed 1, twice, heuristic stop); seed 2 cut off by
  time at 1015; trace test unfinished; no complete permutations; spurious ones (λ = 0, c = 0,
  c = 1/2) not discounted. **NUMERICAL, not certified.** There is no rational inversion (degree ≫ 1).
  If the degree were exactly 1493 (a prime > 21) it would be obstructed; unproved.

### Circle–parabola AL3a6b* — screening (2026-11-28)
Scripts: `scripts/circle_parabola/` (`cp_model.py`, `triage.py`, `galois.py`, `dominance.py`); data
`scripts/data/circle_parabola_*.json`. Model: normalised parabola x² = 4y, F_b tangent
(parameter u), F_a a line through P of slope m; definitions reconstructed from the text of Alperin–Lang
(the glyphs of Fig. 4 are lost in the extraction; the a/b convention was calibrated with 5 combinations
whose degrees coincide).
| Axiom | degree (AL) | Gal (Dedekind, 3 specialisations) | rank monic / Aff₁ / PGL₂ |
|---|---|---|---|
| AL3a6b5a7b | 8 (8) | S₈ | 8/8, 6/6, 5/5 |
| AL3a6b7bb | 8 (8) | S₈ | 8/8, 6/6, 5/5 |
| AL3a6b5a10a | 8 (8), irreducible with no spurious factors | S₈ | 8/8, 6/6, 5/5 |
| AL3a6b5b7a | **7** (AL: 8) — unexplained discrepancy | S₇ | 7/7 |
| AL3a6b7aa | **6** (AL: 10) — unexplained discrepancy | S₆ | 6/6 |
| AL3a6b7ab | 10 (10) | S₁₀ | 10/10, 8/8, 7/7 |
| AL3a6b7a10b | 10 (10) | S₁₀ | 10/10, 8/8, 7/7 |
- None collapses to one fold. Dominance ranks computed numerically (60 digits).
- **Calibration** (`scripts/circle_parabola/calibrate*.py`, `scripts/data/circle_parabola_calibration.json`):
  reflections checked against the Euclidean reflection (20 cases, 0 failures); the model reproduces
  13/15 degrees of Alperin–Lang (also 4b = 3, 8 = 4, 9 = 6); in all of them, the number of solutions
  in a projective chart with a generic linear form = degree of the largest factor (nothing at infinity
  nor shared slopes). Discrepancies stable across 5 seeds: 5b7a (7 vs 8) and 7aa (6 vs 10;
  Bézout 12 = 6 genuine + 6 isotropic). The 10 definitions of the model were checked against
  the original Figure 4 of Alperin–Lang (2026-11-28) and coincide, including the a/b convention: the
  discrepancy is not one of definitions (a typo in the table, or shared objects within the axiom?).
  The candidates 5a7b, 7bb and 5a10a have exactly 8 solutions: their conclusions stand.
- **Serious candidates:** AL3a6b5a7b, AL3a6b7bb, AL3a6b5a10a: degree 8, Gal = S₈ and rank 8/8 on
  monic octics.
- **Unnormalised inversion** (`scripts/circle_parabola/invert.py`, `jac_exact.py`, `mono*.py`):
  - **Exact** Jacobian rank (over ℚ, 3 points): 8/8 in 5a10a and 5a7b (8 parameters ⇒ Φ
    dominant and generically finite); 8/10 in 7bb (10 parameters ⇒ **fibre of dimension 2**).
  - deg Φ ≥ 1084 (5a10a) and ≥ 727 (5a7b): lower bounds from numerical monodromy (distinct
    points with residual ≤ 6e-10), not saturated. ⇒ **there is no rational inversion** in either of the two.
    Galois group of the fibre uncertified (not feasible exactly with N ≥ 700): no obstruction proved.
  - 7bb, slice q₁ = 3, r₁ = −2: ≥ 34 points (not saturated). Since the fibre is a surface, other
    slices might have small degree or rational points: **this is the most promising positive route**.
  - Modelling caveat: 5b7a and 7aa do not reproduce the degrees of Alperin–Lang.
- **AL3a6b7bb, slice sweep** (`scripts/circle_parabola/slices_7bb.py`, `slices_mono.py`;
  data `scripts/data/circle_parabola_7bb_slices_*`):
  - 14 slices of 2 conditions that are **dominant** (exact rank 8, factor of degree 8): one condition
    on Q₁ and another on Q₂ (directrix, axis, parabola, lines y = 1, x = 1, y = −2…) or M₁ fixed by
    two points (M₁ = Q₁Q₂, FQ₂, PQ₂; M₁ ∋ Q₂ and M₂ ∋ Q₁).
  - Non-dominant: fixing a single point (Q = F, P, O), M = directrix or axis, etc. give rank 7 (or
    less); P = F and Q₁ = Q₂ lower the factor to degree 4; M₁ = M₂ to degree 6.
  - Numerical fibres (not saturated): between ≥ 22 and ≥ 56 in the slices measured, with roughly
    geometric growth; M₁ = FQ₂ was left open (≥ 14, very slow). **No natural slice
    with a small fibre**: no rational inversion and no candidate with solvable group was found.
    NUMERICAL; 5 dominant slices unmeasured.

### Specialisations that split into an octic (2026-11-28)
Scripts: `scripts/splitting/` (`lib.py`, `geo.py`, `ext_scan.py`, `analyze.py`, `effpar.py`, `mono.py`);
data `scripts/data/splitting_*.json` (full table: `splitting_candidates.json`).
- Generic degrees reproduced: AL6ab5ab 10, AL6ab7aa 11, AL6ab7ab 15, AL6ab7a10a 14,
  AL3a6b7ab 10, AL3a6b7a10b 10 (all = Alperin–Lang).
- Sweep of ~285–1710 specialisations per family (1–2 conditions); ~280 with a factor of degree 8.
- **New dominant octics with Gal = S₈** (ranks monic/Aff₁/PGL₂ = 8/6/5, high-precision
  numerical): AL3a6b7ab and AL3a6b7a10b with M₁ = directrix (8 effective parameters);
  AL6ab7a10a with F₁ = F₂ and L₂ = D₂ (8); AL6ab7aa / AL6ab7ab with Q = F₁ and M = D₁ (8).
- **6 effective parameters, ranks 6/6/5**: AL3a6b7ab with M₁ = M₂ = D; AL3a6b7a10b with M₁ = L₂ = D.
  With Möbius normalisation (constructible with one fold) the fibre over a generic octic is a
  **curve**. If it has a genus-0 component defined over K, there are points over a quadratic
  extension ⇒ positive construction.
- **Fibre curve of A** (`scripts/fibre_curves/`): system H_θ(m) = κ·(cm+d)⁸P((m+b)/(cm+d)) in
  10 unknowns, validated (exact constructed point, rank 9 ⇒ curve; Julia = Python). Witness set
  not saturated: a single monodromy orbit exceeds **15 000 points** in the coordinate b (growth
  ×1.5–1.8 per loop); 25–45 % of failed paths in a round-trip test (points with |x| up to
  10¹⁰). Components and genus **undetermined**; a degree ≥ 10⁴ makes a conic very unlikely.
  NUMERICAL, not reliable for the decomposition. Family B not computed.
- AL6ab7aa with M₂ ∥ M₁ (and variants): collapse (only primes 2 and 3). AL6ab5ab with Q₁ = F₂, Q₂ = F₁:
  S₈ but only 4 parameters (not dominant).
- Fibre sizes: not estimated (numerical monodromy ill-conditioned; bounds ≥ 1 … ≥ 22).
- General observation: with Möbius normalisation every dominant 8-parameter family has
  fibres of dimension 3; the unnormalised "slices" are a choice, not the full question.

### König–Nedrenco (septics, AL6ab8) — reproduction from the geometry (2026-11-29)
Scripts: `scripts/kn_septic/` (step1–5, lemma2, example_A7); data `scripts/data/kn_septic_summary.json`.
- Origami cubic (X²+Y²)(aX+bY)+t₁X²+t₂XY+t₃Y² verified; Lemma 2 verified (sign of a
  corrected: a = 2/(t₁+t₃−2e−2f t₀)). Reflection of S = vertex across the tangents of y = x²/4:
  cissoid (u³, −2u²)/(u²+4) with a cusp at S.
- Septic: degree 9 − 2 (points at infinity, factor u²+4) = 7; coefficients **affine in t₀..t₃**;
  identities: monic and **coefficient of W¹ ≡ 0** (because of the cusp).
- Inversion (f = 0): target normalised by translation (absorbs W¹) and scale ν; 6 equations,
  6 unknowns (t₀..t₃, e, ν); W⁶..W³ triangular in the t's; 2 equations in (e, ν) remain; their
  resultant in ν gives **p_e of degree 8, even** (mirror symmetry x ↦ −x), a quartic in e² with Gal S₄
  (solvable). End-to-end verification: error 1e−34. Example A₇ reproduced (disc. 2⁸·31²·157²).
- **Structural recipe:** (1) linear system of origami curves evaluated on a FIXED rational curve
  ⇒ affine coefficients; (2) identities of the family that absorb the normalisation of the
  target (monic, W¹ = 0 by a cusp); (3) a count that leaves 2 nonlinear equations with a resultant of
  low degree; (4) a geometric symmetry that makes the auxiliary equation even.

## Open
- AL6ab5a7a [Q₁ = P₁]: certify the degree of the affine slice s = 0 (≥ 1493).
- For AL6ab5a7b and AL6ab7aa: look for slices of the reduced system with a small fibre or with points
  over ℚ(a), or prove the obstruction for *all* slices.
