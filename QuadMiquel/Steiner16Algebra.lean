import Mathlib

/-!
# Algebraic core for Steiner's 16-center theorem of a complete quadrilateral

Four lines in Hesse normal form `(uₖ, dₖ)` where `uₖ` is a unit complex direction (`conj uₖ = uₖ⁻¹`)
and `dₖ` is real (`conj dₖ = dₖ`), so the line equation is `cr uₖ z = dₖ`, i.e.,
`(uₖ⁻¹ * z - uₖ * conj z) / (2 * I) = dₖ`.

The tritangent center (incenter or excenter) of the three lines `(u₁, d₁), (u₂, d₂), (u₃, d₃)` with
signs absorbed into `(uᵢ, dᵢ)` is `triPt u₁ u₂ u₃ d₁ d₂ d₃`.
For four signed lines `(u₀, d₀), (u₁, d₁), (u₂, d₂), (u₃, d₃)`, the Steiner 16-point circle
center is `stein16O` and its complex radius vector is `stein16Z`.
-/

open Complex

namespace QuadMiquel

noncomputable section

/-- Tritangent center (incenter/excenter) of three signed Hesse lines `(u₁, d₁), (u₂, d₂), (u₃, d₃)`. -/
def triPt (u₁ u₂ u₃ d₁ d₂ d₃ : ℂ) : ℂ :=
  2 * I * (u₁ * u₂ * u₃) *
    (d₁ / ((u₁ - u₂) * (u₁ - u₃)) +
     d₂ / ((u₂ - u₁) * (u₂ - u₃)) +
     d₃ / ((u₃ - u₁) * (u₃ - u₂)))

/-- Conjugate formula for `triPt` with `conj uᵢ = uᵢ⁻¹` and `conj dᵢ = dᵢ`. -/
def triPtConj (u₁ u₂ u₃ d₁ d₂ d₃ : ℂ) : ℂ :=
  -2 * I * (u₁⁻¹ * u₂⁻¹ * u₃⁻¹) *
    (d₁ / ((u₁⁻¹ - u₂⁻¹) * (u₁⁻¹ - u₃⁻¹)) +
     d₂ / ((u₂⁻¹ - u₁⁻¹) * (u₂⁻¹ - u₃⁻¹)) +
     d₃ / ((u₃⁻¹ - u₁⁻¹) * (u₃⁻¹ - u₂⁻¹)))

/-- Signed inradius/exradius of three signed Hesse lines `(u₁, d₁), (u₂, d₂), (u₃, d₃)`. -/
def triRad (u₁ u₂ u₃ d₁ d₂ d₃ : ℂ) : ℂ :=
  (d₁ * u₁ * (u₂ ^ 2 - u₃ ^ 2) - d₂ * u₂ * (u₁ ^ 2 - u₃ ^ 2) + d₃ * u₃ * (u₁ ^ 2 - u₂ ^ 2)) /
    ((u₁ - u₂) * (u₁ - u₃) * (u₂ - u₃))

/-- Center of the Steiner 16-point circle for four signed Hesse lines. -/
def stein16O (u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ : ℂ) : ℂ :=
  -2 * I * (u₀ * u₁ * u₂ * u₃) *
    (d₀ / ((u₀ - u₁) * (u₀ - u₂) * (u₀ - u₃)) +
     d₁ / ((u₁ - u₀) * (u₁ - u₂) * (u₁ - u₃)) +
     d₂ / ((u₂ - u₀) * (u₂ - u₁) * (u₂ - u₃)) +
     d₃ / ((u₃ - u₀) * (u₃ - u₁) * (u₃ - u₂)))

/-- Complex radius vector `Z` of the Steiner 16-point circle (`dist Pₘ O = ‖Z‖`). -/
def stein16Z (u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ : ℂ) : ℂ :=
  2 * I * (u₀ * u₁ * u₂ * u₃) *
    (u₀ * d₀ / ((u₀ - u₁) * (u₀ - u₂) * (u₀ - u₃)) +
     u₁ * d₁ / ((u₁ - u₀) * (u₁ - u₂) * (u₁ - u₃)) +
     u₂ * d₂ / ((u₂ - u₀) * (u₂ - u₁) * (u₂ - u₃)) +
     u₃ * d₃ / ((u₃ - u₀) * (u₃ - u₁) * (u₃ - u₂)))

/-- Conjugate formula for `stein16Z` with `conj uᵢ = uᵢ⁻¹` and `conj dᵢ = dᵢ`. -/
def stein16ZConj (u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ : ℂ) : ℂ :=
  -2 * I * (u₀⁻¹ * u₁⁻¹ * u₂⁻¹ * u₃⁻¹) *
    (u₀⁻¹ * d₀ / ((u₀⁻¹ - u₁⁻¹) * (u₀⁻¹ - u₂⁻¹) * (u₀⁻¹ - u₃⁻¹)) +
     u₁⁻¹ * d₁ / ((u₁⁻¹ - u₀⁻¹) * (u₁⁻¹ - u₂⁻¹) * (u₁⁻¹ - u₃⁻¹)) +
     u₂⁻¹ * d₂ / ((u₂⁻¹ - u₀⁻¹) * (u₂⁻¹ - u₁⁻¹) * (u₂⁻¹ - u₃⁻¹)) +
     u₃⁻¹ * d₃ / ((u₃⁻¹ - u₀⁻¹) * (u₃⁻¹ - u₁⁻¹) * (u₃⁻¹ - u₂⁻¹)))

private lemma inv_sub_inv_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
  field_simp

private lemma div_neg_cube (a b c d x : ℂ) :
    x / ((-a - -b) * (-a - -c) * (-a - -d)) = -(x / ((a - b) * (a - c) * (a - d))) := by
  rw [show (-a - -b) * (-a - -c) * (-a - -d) = -((a - b) * (a - c) * (a - d)) by ring, div_neg]

section Invariance

theorem triPt_neg_all (u₁ u₂ u₃ d₁ d₂ d₃ : ℂ) :
    triPt (-u₁) (-u₂) (-u₃) (-d₁) (-d₂) (-d₃) = triPt u₁ u₂ u₃ d₁ d₂ d₃ := by
  unfold triPt
  ring

theorem stein16O_neg_all (u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ : ℂ) :
    stein16O (-u₀) (-u₁) (-u₂) (-u₃) (-d₀) (-d₁) (-d₂) (-d₃) =
      stein16O u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ := by
  unfold stein16O
  simp_rw [div_neg_cube]
  ring

theorem stein16Z_neg_all (u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ : ℂ) :
    stein16Z (-u₀) (-u₁) (-u₂) (-u₃) (-d₀) (-d₁) (-d₂) (-d₃) =
      -stein16Z u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ := by
  unfold stein16Z
  simp_rw [div_neg_cube]
  ring

end Invariance

section Tritangent

variable {u₁ u₂ u₃ d₁ d₂ d₃ : ℂ}

theorem triPt_signedDist₁ (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0) (h23 : u₂ - u₃ ≠ 0) :
    (u₁⁻¹ * triPt u₁ u₂ u₃ d₁ d₂ d₃ - u₁ * triPtConj u₁ u₂ u₃ d₁ d₂ d₃) / (2 * I) - d₁ =
      triRad u₁ u₂ u₃ d₁ d₂ d₃ := by
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  unfold triPt triPtConj triRad
  rw [inv_sub_inv_eq hu₁ hu₂, inv_sub_inv_eq hu₁ hu₃,
      inv_sub_inv_eq hu₂ hu₁, inv_sub_inv_eq hu₂ hu₃,
      inv_sub_inv_eq hu₃ hu₁, inv_sub_inv_eq hu₃ hu₂]
  have r21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  have r31 : u₃ - u₁ = -(u₁ - u₃) := by ring
  have r32 : u₃ - u₂ = -(u₂ - u₃) := by ring
  simp only [r21, r31, r32]
  field_simp
  ring

theorem triPt_signedDist₂ (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0) (h23 : u₂ - u₃ ≠ 0) :
    (u₂⁻¹ * triPt u₁ u₂ u₃ d₁ d₂ d₃ - u₂ * triPtConj u₁ u₂ u₃ d₁ d₂ d₃) / (2 * I) - d₂ =
      triRad u₁ u₂ u₃ d₁ d₂ d₃ := by
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  unfold triPt triPtConj triRad
  rw [inv_sub_inv_eq hu₁ hu₂, inv_sub_inv_eq hu₁ hu₃,
      inv_sub_inv_eq hu₂ hu₁, inv_sub_inv_eq hu₂ hu₃,
      inv_sub_inv_eq hu₃ hu₁, inv_sub_inv_eq hu₃ hu₂]
  have r21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  have r31 : u₃ - u₁ = -(u₁ - u₃) := by ring
  have r32 : u₃ - u₂ = -(u₂ - u₃) := by ring
  simp only [r21, r31, r32]
  field_simp
  ring

theorem triPt_signedDist₃ (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0) (h23 : u₂ - u₃ ≠ 0) :
    (u₃⁻¹ * triPt u₁ u₂ u₃ d₁ d₂ d₃ - u₃ * triPtConj u₁ u₂ u₃ d₁ d₂ d₃) / (2 * I) - d₃ =
      triRad u₁ u₂ u₃ d₁ d₂ d₃ := by
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  unfold triPt triPtConj triRad
  rw [inv_sub_inv_eq hu₁ hu₂, inv_sub_inv_eq hu₁ hu₃,
      inv_sub_inv_eq hu₂ hu₁, inv_sub_inv_eq hu₂ hu₃,
      inv_sub_inv_eq hu₃ hu₁, inv_sub_inv_eq hu₃ hu₂]
  have r21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  have r31 : u₃ - u₁ = -(u₁ - u₃) := by ring
  have r32 : u₃ - u₂ = -(u₂ - u₃) := by ring
  simp only [r21, r31, r32]
  field_simp
  ring

end Tritangent

section SteinerCircle

variable {u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ : ℂ}

theorem triPt_omit0_sub_O (hu₀ : u₀ ≠ 0)
    (h01 : u₀ - u₁ ≠ 0) (h02 : u₀ - u₂ ≠ 0) (h03 : u₀ - u₃ ≠ 0)
    (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0) (h23 : u₂ - u₃ ≠ 0) :
    triPt u₁ u₂ u₃ d₁ d₂ d₃ - stein16O u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ =
      u₀⁻¹ * stein16Z u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ := by
  unfold triPt stein16O stein16Z
  have r10 : u₁ - u₀ = -(u₀ - u₁) := by ring
  have r20 : u₂ - u₀ = -(u₀ - u₂) := by ring
  have r30 : u₃ - u₀ = -(u₀ - u₃) := by ring
  have r21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  have r31 : u₃ - u₁ = -(u₁ - u₃) := by ring
  have r32 : u₃ - u₂ = -(u₂ - u₃) := by ring
  simp only [r10, r20, r30, r21, r31, r32]
  field_simp
  ring

theorem triPt_omit1_sub_O (hu₁ : u₁ ≠ 0)
    (h01 : u₀ - u₁ ≠ 0) (h02 : u₀ - u₂ ≠ 0) (h03 : u₀ - u₃ ≠ 0)
    (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0) (h23 : u₂ - u₃ ≠ 0) :
    triPt u₀ u₂ u₃ d₀ d₂ d₃ - stein16O u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ =
      u₁⁻¹ * stein16Z u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ := by
  unfold triPt stein16O stein16Z
  have r10 : u₁ - u₀ = -(u₀ - u₁) := by ring
  have r20 : u₂ - u₀ = -(u₀ - u₂) := by ring
  have r30 : u₃ - u₀ = -(u₀ - u₃) := by ring
  have r21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  have r31 : u₃ - u₁ = -(u₁ - u₃) := by ring
  have r32 : u₃ - u₂ = -(u₂ - u₃) := by ring
  simp only [r10, r20, r30, r21, r31, r32]
  field_simp
  ring

theorem triPt_omit2_sub_O (hu₂ : u₂ ≠ 0)
    (h01 : u₀ - u₁ ≠ 0) (h02 : u₀ - u₂ ≠ 0) (h03 : u₀ - u₃ ≠ 0)
    (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0) (h23 : u₂ - u₃ ≠ 0) :
    triPt u₀ u₁ u₃ d₀ d₁ d₃ - stein16O u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ =
      u₂⁻¹ * stein16Z u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ := by
  unfold triPt stein16O stein16Z
  have r10 : u₁ - u₀ = -(u₀ - u₁) := by ring
  have r20 : u₂ - u₀ = -(u₀ - u₂) := by ring
  have r30 : u₃ - u₀ = -(u₀ - u₃) := by ring
  have r21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  have r31 : u₃ - u₁ = -(u₁ - u₃) := by ring
  have r32 : u₃ - u₂ = -(u₂ - u₃) := by ring
  simp only [r10, r20, r30, r21, r31, r32]
  field_simp
  ring

theorem triPt_omit3_sub_O (hu₃ : u₃ ≠ 0)
    (h01 : u₀ - u₁ ≠ 0) (h02 : u₀ - u₂ ≠ 0) (h03 : u₀ - u₃ ≠ 0)
    (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0) (h23 : u₂ - u₃ ≠ 0) :
    triPt u₀ u₁ u₂ d₀ d₁ d₂ - stein16O u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ =
      u₃⁻¹ * stein16Z u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ := by
  unfold triPt stein16O stein16Z
  have r10 : u₁ - u₀ = -(u₀ - u₁) := by ring
  have r20 : u₂ - u₀ = -(u₀ - u₂) := by ring
  have r30 : u₃ - u₀ = -(u₀ - u₃) := by ring
  have r21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  have r31 : u₃ - u₁ = -(u₁ - u₃) := by ring
  have r32 : u₃ - u₂ = -(u₂ - u₃) := by ring
  simp only [r10, r20, r30, r21, r31, r32]
  field_simp
  ring

theorem stein16ZConj_eq (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (h01 : u₀ - u₁ ≠ 0) (h02 : u₀ - u₂ ≠ 0) (h03 : u₀ - u₃ ≠ 0)
    (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0) (h23 : u₂ - u₃ ≠ 0) :
    stein16ZConj u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ =
      (u₀ * u₁ * u₂ * u₃)⁻¹ * stein16Z u₀ u₁ u₂ u₃ d₀ d₁ d₂ d₃ := by
  unfold stein16ZConj stein16Z
  rw [inv_sub_inv_eq hu₀ hu₁, inv_sub_inv_eq hu₀ hu₂, inv_sub_inv_eq hu₀ hu₃,
      inv_sub_inv_eq hu₁ hu₀, inv_sub_inv_eq hu₁ hu₂, inv_sub_inv_eq hu₁ hu₃,
      inv_sub_inv_eq hu₂ hu₀, inv_sub_inv_eq hu₂ hu₁, inv_sub_inv_eq hu₂ hu₃,
      inv_sub_inv_eq hu₃ hu₀, inv_sub_inv_eq hu₃ hu₁, inv_sub_inv_eq hu₃ hu₂]
  have r10 : u₁ - u₀ = -(u₀ - u₁) := by ring
  have r20 : u₂ - u₀ = -(u₀ - u₂) := by ring
  have r30 : u₃ - u₀ = -(u₀ - u₃) := by ring
  have r21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  have r31 : u₃ - u₁ = -(u₁ - u₃) := by ring
  have r32 : u₃ - u₂ = -(u₂ - u₃) := by ring
  simp only [r10, r20, r30, r21, r31, r32]
  field_simp
  ring

end SteinerCircle

end

end QuadMiquel
