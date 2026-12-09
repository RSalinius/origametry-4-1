# Lean Origami

**English** · [Español](README.es.md)

Research on **Open Problem 4.1** of T. C. Hull, *Origametry* (Cambridge University Press, 2020):
what is the greatest degree *n* such that **two-fold origami** (two simultaneous creases) can solve
arbitrary polynomial equations of degree *n*? Quintics (Nishimura 2015) and septics
(König–Nedrenco 2016) are known; octics are open.

The repository combines a **Lean 4 / Mathlib** formalisation, **exact and numerical computations**
(Python, Julia) and a **paper draft**. Notation follows Alperin–Lang, *One-, Two-, and Multi-Fold
Origami Axioms* (alignments AL1–AL10, two-fold axioms "2FAs").

## Main results

- **Upper bound for Problem 4.1: 7 ≤ n ≤ 15.** If a number lies in a tower of extensions with steps
  of degree at most *D* and generates a Galois extension with group Sₙ (n ≥ 5), then n ≤ D
  (formalised: `le_of_galois_perm_of_tower`). A census of all two-fold axioms (558 systems, a
  superset of Alperin–Lang's 489) shows that no two-fold step exceeds degree 15, hence two-fold origami
  cannot solve the general equation of degree n ≥ 16 (`twoFold_general_degree_bound_sharp`; the step
  bound 15 is a computational modelling hypothesis, recorded as a constant, not an axiom).
- **Tower obstruction** (`TowerObstruction.lean`): every prime dividing the degree of the normal
  closure of K(x)/K is at most the step bound *D*.
- **AL6ab9 collapses**: its octic always factors into two conjugate quartics over a quadratic ring
  (`DualCubicAL6ab9.lean`).
- **Obstructed octic inversion slices** (certified by exact elimination and Dedekind–Jordan
  certificates): AL6ab7aa case 7 (fibre degree 215, Galois group S₂₁₅) and AL6ab5a7b with
  Q₁ = P₁, slice s = 0 (degree 132, group S₁₃₂).
- Several further octic families (AL6ab5a7a, circle–parabola axioms AL3a6b*, specialisations of
  higher-degree axioms) dominate the space of octics with group S₈ but show very large inversion
  fibres (numerical lower bounds). A reproduction of König–Nedrenco's septic method explains why it
  does not transfer to octics.

Each result is tagged in [`docs/RESULTS.md`](docs/RESULTS.md) (English) /
[`docs/RESULTADOS.md`](docs/RESULTADOS.md) (Spanish working log) as proved in Lean, certified
computation, or numerical.

## Layout

| Path | Content |
|---|---|
| `Lean Origami/` | Lean 4 modules (all imported by `Lean Origami.lean`) |
| `scripts/` | Python scripts: Galois certificates, Jacobian ranks, exact elimination, monodromy |
| `scripts/hc/`, `scripts/census/` | Julia (`HomotopyContinuation.jl`) scripts, including the census of 2FAs |
| `scripts/circle_parabola/`, `scripts/splitting/`, `scripts/kn_septic/`, … | Studies of specific families |
| `scripts/data/` | Computed data (JSON) |
| `paper/` | Paper draft (`main.tex`, compiled with `pdflatex` + `bibtex`) |
| `docs/` | Results log (English and Spanish); reference PDFs are not tracked |

## Building

```
lake build
```

Lean `v4.37.0-rc1` with Mathlib (see `lean-toolchain`, `lake-manifest.json`). The build completes
with no warnings and no `sorry`.

Python scripts need Python 3.12 with SymPy, python-flint, NumPy and mpmath. With python-flint
installed, SymPy's modular factorisation requires `SYMPY_GROUND_TYPES=python`. Julia scripts need
Julia 1.13 with `HomotopyContinuation.jl`.

## Author

Ricardo Salinas H. — Pontificia Universidad Católica de Chile.
