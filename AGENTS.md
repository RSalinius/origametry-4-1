# AGENTS.md — Lean Origami (Open Problem 4.1)

## 1. Problema central

**Open Problem 4.1** de *Origametry* (Thomas C. Hull, Cap. 4.6): determinar el poder algebraico
completo del origami de 2 pliegues simultáneos (*2-fold origami*), es decir, el mayor grado `n`
tal que el origami de 2 pliegues resuelve ecuaciones polinomiales **arbitrarias** de grado `n`.

Estado en la literatura:
- Nishimura (2013): grado 5 (quínticas).
- König & Nedrenco (2016): grado 7 (sépticas).
- **Abierto:** el límite superior exacto (grado 8 / ócticas o superior).

## 2. Notación estándar (Alperin & Lang, *One-, Two-, and Multi-Fold Origami Axioms*)

Usar SIEMPRE esta notación en nombres de lemas, comentarios y scripts:

- **AL1–AL10**: los 10 alineamientos de 2 pliegues de Alperin–Lang. Las subfamilias se nombran
  concatenando alineamientos y sub-casos (p. ej. `AL6ab7aa`, `AL6ab7ab`, `AL6ab5a7a`,
  `AL6ab5a7b`, `AL6ab9`), como en los archivos existentes.
- **2FAs**: los 489 axiomas de doble pliegue (*two-fold axioms*).
- Pliegues simultáneos: `F₁`, `F₂`; puntos `Pᵢ`, `Qᵢ`; rectas `Lᵢ`. Coincidencias se escriben
  como restricciones explícitas (p. ej. `Q₁ = P₁`).
- **Curvas cúbicas de origami / duales**: la cúbica (y su dual) que describe el lugar de pliegues
  de un alineamiento.
- Complejidad algebraica: grado de la ecuación resultante, dominancia (rango del jacobiano del
  mapa parámetros → coeficientes), grado de fibras `Φ⁻¹(Φ(θ₀))`, grupo de Galois genérico
  (certificados de Dedekind / criterio de Jordan para `Sₙ`), reducciones a forma de Bring–Jerrard.

## 3. Estructura del repositorio (detectada)

- **Lean:** `leanprover/lean4:v4.37.0-rc1` (`lean-toolchain`).
- **Lake:** `lakefile.toml` — paquete `Lean Origami`; `lean_lib «Lean Origami»`;
  `lean_exe "lean origami"` con raíz `Main`; requiere `mathlib` (leanprover-community).
- El módulo raíz `Lean Origami.lean` importa (`public import`) todos los módulos, así que
  `lake build` compila todo el proyecto. Al crear un módulo nuevo, añádelo a la raíz.
- **Sistema de módulos:** todos los archivos usan la cabecera
  `module` / `public import Mathlib.X` / docstring / `@[expose] public section` … `end`.
  Los módulos nuevos deben seguir el mismo patrón (si no, Lean emite avisos de import).
- Todos los módulos usan Mathlib (`Nat.factorial`, `GaussianInt`/`Zsqrtd`, `Equiv.Perm`,
  `Subgroup`, …); no reimplementar estructuras que Mathlib ya ofrece.
- **CI:** `.github/workflows/lean_action_ci.yml`.

### Módulos Lean (`Lean Origami/`)
| Archivo | Tema |
|---|---|
| `Basic.lean` | Formalización inicial del OP 4.1 |
| `TowerSmoothness.lean` | Obstrucción por suavidad de torres (tower law) |
| `TowerObstruction.lean` | Marco formal: torres de pasos ≤ D, clausura normal, obstrucción por primo (grado y Galois); `twoFoldStepBound = 21` (Alperin–Lang) |
| `CompositionBound.lean` | Cota n ≤ D por cadena de fijadores y simplicidad de Aₙ; OP 4.1: n ≤ 15 (`twoFoldStepBoundSharp`) |
| `JordanSn.lean` | Criterio de Jordan para `Sₙ` (certificados Dedekind) |
| `DualCubicAL6ab9.lean` | Teorema de colapso de AL6ab9 |
| `AL6ab7Geometry.lean` | Geometría isotrópica de AL6ab7aa (d=11) y AL6ab7ab (d=15) |
| `AL6ab7Pencil.lean` | Simetría de haz (GL₂) y reducción canónica de AL6ab7aa |
| `AL6ab7Octic.lean` | Reducción de AL6ab7aa (caso 7) a óctica afín-lineal |
| `AL6ab7OcticSymmetry.lean` | Simetría `u ↦ -u` y eliminación Bring–Jerrard |
| `AL6ab7BringJerrard.lean` | Descomposición afín-lineal / eliminación triangular (grado 8) |
| `AL6ab7BringJerrardClosed.lean` | Parametrización cerrada de Bring–Jerrard |
| `AL6ab7MuReduction.lean` | Linealización en `μ = c/(A·c+4)` y sistema 4×4 |
| `AL6ab5a7aOctic.lean` | AL6ab5a7a (`Q₁=P₁`) → óctica 5-lineal, desacople cúbico |
| `AL6ab5a7bOctic.lean` | AL6ab5a7b (`Q₁=P₁`) → óctica 5-lineal, desacople birracional en η |

### Scripts Python (`scripts/`, Python 3.12, SymPy 1.14)
Extracción simbólica y Galois (`al6ab7_galois.py`, `al6ab9_galois.py`), jacobianos/dominancia
(`al6ab7_jacobian.py`, `octic_dominance.py`, `new_octics_dominance.py`), estructura y
especializaciones (`al6ab7aa_structure.py`, `al6ab7aa_specializations.py`), fibras
(`octic_inverse_fiber.py`, `octic_filter_fiber.py`), Bring–Jerrard/monodromía
(`octic_bj_analysis.py`, `octic_bj_monodromy.py`), inversión (`al6ab5a7b_inversion.py`) y
barrido de 2FAs (`scan_octic_axioms.py`).

## 4. Referencias (`docs/`)

- `docs/Origametry (1).pdf` — Hull, *Origametry* (OP 4.1 en Cap. 4.6).
- `docs/A-LangMultiFolds.pdf` — Alperin & Lang, *One-, Two-, and Multi-Fold Origami Axioms*.

**NUNCA leas estos PDFs completos desde Opus.** Delega siempre al subagente `explorador` la
búsqueda de teoremas, ecuaciones o alineamientos puntuales, pidiendo página y cita exacta.

## 5. Regla estricta de delegación

**Opus (agente principal)** se encarga ÚNICAMENTE de:
arquitectura de demostraciones, reducciones algebraicas, diseño de lemas, teoría de Galois y
revisión crítica.

**`explorador`** (Haiku, sólo lectura) — delegar SIEMPRE:
- lectura extensa de archivos `.lean` / `.py`;
- búsqueda de lemas y firmas en Mathlib (`.lake/packages/mathlib/`);
- consultas a `docs/`;
- revisión y resumen de logs de error.

**`verificador`** (Sonnet) — delegar SIEMPRE:
- `lake build` y compilación de archivos individuales (`lake env lean <archivo>`);
- prueba iterativa de tácticas;
- ejecución de scripts Python (cálculos simbólicos, jacobianos, grupos de Galois, fibras).

**Criterio de escalada:** si `verificador` falla 2 veces seguidas en el mismo paso, o encuentra
un error de tipos/lógica no trivial, se detiene y devuelve el error exacto y el contexto mínimo
(archivo, línea, objetivo, hipótesis relevantes) para que Opus intervenga.

**Nunca** asumas que una demostración compila ni que un cálculo simbólico es válido sin
confirmación real de `lake build` / `lake env lean` o de la ejecución del script.
