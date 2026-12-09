# Lean Origami

[English](README.md) · **Español**

Investigación sobre el **Problema Abierto 4.1** de T. C. Hull, *Origametry* (Cambridge University
Press, 2020): ¿cuál es el mayor grado *n* tal que el **origami de 2 pliegues** (dos pliegues
simultáneos) resuelve ecuaciones polinómicas arbitrarias de grado *n*? Se conocen las quínticas
(Nishimura 2015) y las sépticas (König–Nedrenco 2016); las ócticas siguen abiertas.

El repositorio combina una **formalización en Lean 4 / Mathlib**, **cálculos exactos y numéricos**
(Python, Julia) y un **borrador de artículo**. La notación sigue a Alperin–Lang, *One-, Two-, and
Multi-Fold Origami Axioms* (alineamientos AL1–AL10, axiomas de 2 pliegues o "2FAs").

## Resultados principales

- **Cota superior para el Problema 4.1: 7 ≤ n ≤ 15.** Si un número está en una torre de extensiones
  con pasos de grado ≤ *D* y genera una extensión de Galois con grupo Sₙ (n ≥ 5), entonces n ≤ D
  (formalizado: `le_of_galois_perm_of_tower`). Un censo de todos los axiomas de 2 pliegues (558
  sistemas, que contienen los 489 de Alperin–Lang) muestra que ningún paso de 2 pliegues supera el
  grado 15; por tanto el origami de 2 pliegues no resuelve la ecuación general de grado n ≥ 16
  (`twoFold_general_degree_bound_sharp`; la cota de paso 15 es una hipótesis de modelado
  computacional, registrada como constante, no como axioma).
- **Obstrucción por torres** (`TowerObstruction.lean`): todo primo que divide el grado de la
  clausura normal de K(x)/K es ≤ la cota de paso *D*.
- **Colapso de AL6ab9**: su óctica siempre factoriza en dos cuárticas conjugadas sobre un anillo
  cuadrático (`DualCubicAL6ab9.lean`).
- **Cortes de inversión ócticos obstruidos** (certificados por eliminación exacta y certificados de
  Dedekind–Jordan): AL6ab7aa caso 7 (fibra de grado 215, grupo de Galois S₂₁₅) y AL6ab5a7b con
  Q₁ = P₁, corte s = 0 (grado 132, grupo S₁₃₂).
- Varias familias ócticas más (AL6ab5a7a, axiomas círculo–parábola AL3a6b*, especializaciones de
  axiomas de grado mayor) cubren el espacio de ócticas con grupo S₈, pero tienen fibras de inversión
  muy grandes (cotas inferiores numéricas). Una reproducción del método de König–Nedrenco para
  sépticas explica por qué no se traslada a las ócticas.

Cada resultado está etiquetado en [`docs/RESULTADOS.md`](docs/RESULTADOS.md) (registro de trabajo en
español) / [`docs/RESULTS.md`](docs/RESULTS.md) (inglés) como demostrado en Lean, cálculo
certificado o numérico.

## Estructura

| Ruta | Contenido |
|---|---|
| `Lean Origami/` | Módulos de Lean 4 (todos importados por `Lean Origami.lean`) |
| `scripts/` | Scripts de Python: certificados de Galois, rangos de jacobianos, eliminación exacta, monodromía |
| `scripts/hc/`, `scripts/census/` | Scripts de Julia (`HomotopyContinuation.jl`), incluido el censo de 2FAs |
| `scripts/circle_parabola/`, `scripts/splitting/`, `scripts/kn_septic/`, … | Estudios de familias concretas |
| `scripts/data/` | Datos calculados (JSON) |
| `paper/` | Borrador del artículo (`main.tex`, se compila con `pdflatex` + `bibtex`) |
| `docs/` | Registro de resultados (inglés y español); los PDF de referencia no se versionan |

## Compilación

```
lake build
```

Lean `v4.37.0-rc1` con Mathlib (ver `lean-toolchain`, `lake-manifest.json`). La compilación termina
sin avisos y sin `sorry`.

Los scripts de Python necesitan Python 3.12 con SymPy, python-flint, NumPy y mpmath. Con python-flint
instalado, la factorización modular de SymPy requiere `SYMPY_GROUND_TYPES=python`. Los scripts de
Julia necesitan Julia 1.13 con `HomotopyContinuation.jl`.

## Autor

Ricardo Salinas H. — Pontificia Universidad Católica de Chile.
