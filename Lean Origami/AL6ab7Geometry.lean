module

public import Mathlib.Tactic.Ring

/-!
# Geometría Isotrópica de AL6ab7aa (d = 11) y AL6ab7ab (d = 15)
Formalización en Lean 4 + Mathlib sobre cualquier anillo conmutativo `R`
con `i : R`, `i ^ 2 = -1`.

Prueba las identidades exactas que determinan la caída de grado del resultante
de Sylvester (17 → 11 en AL6ab7aa por factor (t²+4)³, y 17 → 15 en AL6ab7ab
por factor (t²+4)¹):
  1. En t = 2i, la reflexión AL6 colapsa todo punto al punto circular I = [1 : i : 0].
  2. La recta dual reflejada satisface U(u) + i·V(u) = -(α - i·β)·(u - 2i)².
  3. La incidencia directa AL7 en t = 2i tiene raíz doble en u = 2i y pierde
     su término líder en u³ (raíz común en u = ∞).
  4. La incidencia invertida AL7 en u = 2i tiene raíz doble en t = 2i, pero
     conserva el término líder en u³.
-/

@[expose] public section

namespace Origametry41.AL6ab7Geometry

variable {R : Type*} [CommRing R]

-- ============================================================================
-- 1. Reflexiones homogéneas locales (parábola normalizada P = (0,1), L : y = -1)
-- ============================================================================

def refX (x y t : R) : R := (4 - t ^ 2) * x + 4 * t * y + t ^ 3
def refY (x y t : R) : R := 4 * t * x + (t ^ 2 - 4) * y - 2 * t ^ 2
def refZ (t : R) : R := t ^ 2 + 4

def dualU (α β t : R) : R := α * (4 - t ^ 2) + 4 * β * t
def dualV (α β t : R) : R := β * (t ^ 2 - 4) + 4 * α * t
def dualW (α β γ t : R) : R := α * t ^ 3 + (γ - 2 * β) * t ^ 2 + 4 * γ

-- ============================================================================
-- 2. Cambio de marco racional del segundo pliegue b(u) a coordenadas globales
-- ============================================================================

def globalU (c s α β u : R) : R := c * dualU α β u - s * dualV α β u
def globalV (c s α β u : R) : R := s * dualU α β u + c * dualV α β u
def globalW (c s x0 y0 α β γ u : R) : R :=
  dualW α β γ u - globalU c s α β u * x0 - globalV c s α β u * y0

def globalX (c s x0 _y0 x y u : R) : R :=
  (c ^ 2 + s ^ 2) * x0 * refZ u + c * refX x y u - s * refY x y u
def globalY (c s _x0 y0 x y u : R) : R :=
  (c ^ 2 + s ^ 2) * y0 * refZ u + s * refX x y u + c * refY x y u
def globalZ (c s u : R) : R := (c ^ 2 + s ^ 2) * refZ u

/-- Incidencia directa AL7: Ref_{a(t)}(Q₁) ∈ Ref_{b(u)}(M₁). -/
def incAL7 (c s x0 y0 x y α β γ t u : R) : R :=
  globalU c s α β u * refX x y t +
  globalV c s α β u * refY x y t +
  globalW c s x0 y0 α β γ u * refZ t

/-- Incidencia invertida AL7: Ref_{b(u)}(Q₂) ∈ Ref_{a(t)}(M₂). -/
def incAL7Rev (c s x0 y0 x2 y2 α2 β2 γ2 t u : R) : R :=
  dualU α2 β2 t * globalX c s x0 y0 x2 y2 u +
  dualV α2 β2 t * globalY c s x0 y0 x2 y2 u +
  dualW α2 β2 γ2 t * globalZ c s u

-- ============================================================================
-- 3. Colapso isotrópico en t = 2i y factorización exacta de la incidencia AL7
-- ============================================================================

theorem ref_point_at_2i_X {i : R} (hi : i ^ 2 = -1) (x y : R) :
    refX x y (2 * i) = 8 * (x + i * y - i) := by
  have h : refX x y (2 * i) = 8 * (x + i * y - i) + (i ^ 2 + 1) * (-4 * x + 8 * i) := by
    unfold refX; ring
  rw [h, hi]; ring

theorem ref_point_at_2i_Y {i : R} (hi : i ^ 2 = -1) (x y : R) :
    refY x y (2 * i) = i * (8 * (x + i * y - i)) := by
  have h : refY x y (2 * i) = i * (8 * (x + i * y - i)) + (i ^ 2 + 1) * (-4 * y) := by
    unfold refY; ring
  rw [h, hi]; ring

theorem ref_point_at_2i_Z {i : R} (hi : i ^ 2 = -1) :
    refZ (2 * i) = 0 := by
  have h : refZ (2 * i) = (i ^ 2 + 1) * 4 := by
    unfold refZ; ring
  rw [h, hi]; ring

theorem dual_line_isotropic_factor {i : R} (hi : i ^ 2 = -1) (α β u : R) :
    dualU α β u + i * dualV α β u = -(α - i * β) * (u - 2 * i) ^ 2 := by
  have h : dualU α β u + i * dualV α β u =
      -(α - i * β) * (u - 2 * i) ^ 2 + (i ^ 2 + 1) * (4 * α + 4 * β * u - 4 * i * β) := by
    unfold dualU dualV; ring
  rw [h, hi]; ring

theorem rot_dual_isotropic {i : R} (hi : i ^ 2 = -1) (c s α β u : R) :
    globalU c s α β u + i * globalV c s α β u =
    (c + i * s) * (dualU α β u + i * dualV α β u) := by
  have h : globalU c s α β u + i * globalV c s α β u =
      (c + i * s) * (dualU α β u + i * dualV α β u) + (i ^ 2 + 1) * (-s * dualV α β u) := by
    unfold globalU globalV; ring
  rw [h, hi]; ring

/-- TEOREMA 1: En t = 2i, la condición directa AL7 se factoriza exactamente con
    raíz doble en u = 2i para toda configuración geométrica. -/
theorem incAL7_at_2i {i : R} (hi : i ^ 2 = -1) (c s x0 y0 x y α β γ u : R) :
    incAL7 c s x0 y0 x y α β γ (2 * i) u =
    -8 * (x + i * y - i) * (c + i * s) * (α - i * β) * (u - 2 * i) ^ 2 := by
  unfold incAL7
  rw [ref_point_at_2i_X hi, ref_point_at_2i_Y hi, ref_point_at_2i_Z hi]
  have h1 : globalU c s α β u * (8 * (x + i * y - i)) +
            globalV c s α β u * (i * (8 * (x + i * y - i))) +
            globalW c s x0 y0 α β γ u * 0
          = 8 * (x + i * y - i) * (globalU c s α β u + i * globalV c s α β u) := by ring
  rw [h1, rot_dual_isotropic hi, dual_line_isotropic_factor hi]
  ring

/-- TEOREMA 2: Separación del término líder en u³ de la incidencia directa AL7.
    Su coeficiente es exactamente α·(t² + 4), por lo que ambas ecuaciones de AL6ab7aa
    comparten además una raíz en u = ∞ cuando t = ±2i (explicando (t²+4)³). -/
theorem incAL7_u3_split (c s x0 y0 x y α β γ t u : R) :
    incAL7 c s x0 y0 x y α β γ t u =
    (α * refZ t) * u ^ 3 +
    (globalU c s α β u * (refX x y t - x0 * refZ t) +
     globalV c s α β u * (refY x y t - y0 * refZ t) +
     ((γ - 2 * β) * u ^ 2 + 4 * γ) * refZ t) := by
  unfold incAL7 globalW dualW
  ring

-- ============================================================================
-- 4. Incidencia invertida (AL6ab7ab) en u = 2i y término líder en u³
-- ============================================================================

theorem globalX_at_2i {i : R} (hi : i ^ 2 = -1) (c s x0 y0 x y : R) :
    globalX c s x0 y0 x y (2 * i) = (c - i * s) * (8 * (x + i * y - i)) := by
  unfold globalX
  rw [ref_point_at_2i_X hi, ref_point_at_2i_Y hi, ref_point_at_2i_Z hi]
  ring

theorem globalY_at_2i {i : R} (hi : i ^ 2 = -1) (c s x0 y0 x y : R) :
    globalY c s x0 y0 x y (2 * i) = i * ((c - i * s) * (8 * (x + i * y - i))) := by
  unfold globalY
  rw [ref_point_at_2i_X hi, ref_point_at_2i_Y hi, ref_point_at_2i_Z hi]
  have h : (c ^ 2 + s ^ 2) * y0 * 0 + s * (8 * (x + i * y - i)) +
           c * (i * (8 * (x + i * y - i))) =
           i * ((c - i * s) * (8 * (x + i * y - i))) +
           (i ^ 2 + 1) * (s * (8 * (x + i * y - i))) := by ring
  rw [h, hi]; ring

theorem globalZ_at_2i {i : R} (hi : i ^ 2 = -1) (c s : R) :
    globalZ c s (2 * i) = 0 := by
  unfold globalZ
  rw [ref_point_at_2i_Z hi]
  ring

/-- TEOREMA 3: En u = 2i, la condición invertida AL7 se factoriza con raíz doble
    en t = 2i. -/
theorem incAL7Rev_at_2i {i : R} (hi : i ^ 2 = -1) (c s x0 y0 x2 y2 α2 β2 γ2 t : R) :
    incAL7Rev c s x0 y0 x2 y2 α2 β2 γ2 t (2 * i) =
    -8 * (x2 + i * y2 - i) * (c - i * s) * (α2 - i * β2) * (t - 2 * i) ^ 2 := by
  unfold incAL7Rev
  rw [globalX_at_2i hi, globalY_at_2i hi, globalZ_at_2i hi]
  have h1 : dualU α2 β2 t * ((c - i * s) * (8 * (x2 + i * y2 - i))) +
            dualV α2 β2 t * (i * ((c - i * s) * (8 * (x2 + i * y2 - i)))) +
            dualW α2 β2 γ2 t * 0
          = 8 * (x2 + i * y2 - i) * (c - i * s) * (dualU α2 β2 t + i * dualV α2 β2 t) := by ring
  rw [h1, dual_line_isotropic_factor hi]
  ring

/-- TEOREMA 4: En la incidencia invertida, el coeficiente de u³ es c·U₂(t) + s·V₂(t),
    que NO se anula genéricamente en t = 2i (no hay raíz común en u = ∞ en AL6ab7ab). -/
theorem incAL7Rev_u3_split (c s x0 y0 x2 y2 α2 β2 γ2 t u : R) :
    incAL7Rev c s x0 y0 x2 y2 α2 β2 γ2 t u =
    (c * dualU α2 β2 t + s * dualV α2 β2 t) * u ^ 3 +
    (dualU α2 β2 t * ((c ^ 2 + s ^ 2) * x0 * refZ u + c * ((4 - u ^ 2) * x2 + 4 * u * y2) - s * refY x2 y2 u) +
     dualV α2 β2 t * ((c ^ 2 + s ^ 2) * y0 * refZ u + s * ((4 - u ^ 2) * x2 + 4 * u * y2) + c * refY x2 y2 u) +
     dualW α2 β2 γ2 t * globalZ c s u) := by
  unfold incAL7Rev globalX globalY refX
  ring

/-- Corolario: (t, u) = (2i, 2i) es punto base común de ambas ecuaciones. -/
theorem common_isotropic_point {i : R} (hi : i ^ 2 = -1)
    (c s x0 y0 x y α β γ x2 y2 α2 β2 γ2 : R) :
    incAL7 c s x0 y0 x y α β γ (2 * i) (2 * i) = 0 ∧
    incAL7Rev c s x0 y0 x2 y2 α2 β2 γ2 (2 * i) (2 * i) = 0 := by
  constructor
  · rw [incAL7_at_2i hi]; ring
  · rw [incAL7Rev_at_2i hi]; ring

end Origametry41.AL6ab7Geometry

end
