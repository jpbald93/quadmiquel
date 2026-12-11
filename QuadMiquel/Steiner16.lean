import QuadMiquel.Basic
import QuadMiquel.Frame
import QuadMiquel.Steiner16Algebra

/-!
# Steiner's 16-center theorem of the complete quadrilateral

Given four lines `L₀, L₁, L₂, L₃` in general position (with unit direction vectors
`eᵢ = (Lᵢ).d`, `eᵢ * conj eᵢ = 1`, and pairwise non-parallel `cr eᵢ eⱼ ≠ 0`),
the four triangles formed by omitting one line each have `4 × 4 = 16` tritangent centers
(4 incenters and 12 excenters).

We formalize the complete Steiner 16-center theorem:
1. **Tritangent characterization** (`tritangentCenter_equidist`): each `tritangentCenter Q s m`
   has equal signed distance `s k * r` (`k ≠ m`) to the three sidelines of the `m`-th triangle.
2. **Eight 4-point circles** (`tritangentCenter_mem_steiner16Circle`, `steiner16_cospherical`):
   the 16 sign tuples `s : Fin 4 → ℝ` (`s i = ±1`), modulo `s ↦ -s`, define 8 circles
   `(steiner16Center Q s, steiner16Radius Q s)`, each passing through 4 tritangent centers
   (one from each triangle).
3. **Partition into two families** (`tritangentCenter_on_two_families`): every tritangent center
   lies on two circles, one with `∏ i, s i = 1` (family `𝒜`) and one with `∏ i, s i = -1`
   (family `ℬ`).
4. **Mutual orthogonality** (`steiner16_orthogonal`): every circle in family `𝒜` is orthogonal
   to every circle in family `ℬ`:
   `dist (steiner16Center Q s) (steiner16Center Q t) ^ 2 = steiner16Radius Q s ^ 2 + steiner16Radius Q t ^ 2`.
5. **Perpendicular radical axes** (`steiner16_axes_perp`, `steiner16_familyA_collinear`,
   `steiner16_familyB_collinear`): the centers of family `𝒜` and family `ℬ` are collinear along
   two perpendicular lines (the radical axes of the two conjugate coaxal systems).
-/

open Complex ComplexConjugate

namespace QuadMiquel

noncomputable section

/-- Four lines in the plane with unit direction vectors and pairwise non-parallel directions. -/
structure UnitQuad where
  L : Fin 4 → Line
  unit : ∀ i : Fin 4, (L i).d * conj (L i).d = 1
  nonpar : ∀ i j : Fin 4, i ≠ j → cr (L i).d (L j).d ≠ 0

namespace UnitQuad

/-- The unit direction vector of the `i`-th line. -/
def dir (Q : UnitQuad) (i : Fin 4) : ℂ := (Q.L i).d

/-- The Hesse normal offset `cᵢ = cr eᵢ pᵢ` of the `i`-th line. -/
def offset (Q : UnitQuad) (i : Fin 4) : ℝ := cr (Q.dir i) (Q.L i).p

/-- The signed distance from `z` to the `i`-th unit-direction line: `cr eᵢ z - cᵢ`. -/
def signedDist (Q : UnitQuad) (i : Fin 4) (z : ℂ) : ℝ := cr (Q.dir i) z - Q.offset i

theorem dir_ne_zero (Q : UnitQuad) (i : Fin 4) : Q.dir i ≠ 0 := by
  intro h
  have hu := Q.unit i
  rw [dir] at h
  rw [h, zero_mul] at hu
  exact zero_ne_one hu

theorem conj_dir (Q : UnitQuad) (i : Fin 4) : conj (Q.dir i) = (Q.dir i)⁻¹ := by
  have hu := Q.unit i
  exact eq_inv_of_mul_eq_one_right (by simpa [dir, mul_comm] using hu)

theorem mem_carrier_iff (Q : UnitQuad) (i : Fin 4) (z : ℂ) :
    z ∈ (Q.L i).carrier ↔ Q.signedDist i z = 0 := by
  simp only [Line.carrier, Set.mem_ofPred_eq, signedDist, offset, dir, cr_sub_right]

/-- The algebraic signed-distance expression `(u⁻¹ * z - u * conj z) / (2 * I)` equals `cr u z`
when `u * conj u = 1`. -/
theorem cr_eq_alg {u z : ℂ} (hu : u * conj u = 1) (_h0 : u ≠ 0) :
    (u⁻¹ * z - u * conj z) / (2 * I) = (cr u z : ℂ) := by
  have hconj : conj u = u⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hu)
  rw [← hconj]
  have hcr : cr u z = (conj u * z).im := rfl
  rw [hcr]
  have hcc : u * conj z = conj (conj u * z) := by simp
  rw [hcc, Complex.sub_conj]
  have hI : (2 * I : ℂ) ≠ 0 := by norm_num
  field_simp
  push_cast
  ring

/-- Signed unit direction `sᵢ * eᵢ` for `sᵢ = ±1`. -/
def sDir (Q : UnitQuad) (s : Fin 4 → ℝ) (i : Fin 4) : ℂ := (s i : ℂ) * Q.dir i

/-- Signed Hesse offset `sᵢ * cᵢ` for `sᵢ = ±1`. -/
def sOff (Q : UnitQuad) (s : Fin 4 → ℝ) (i : Fin 4) : ℂ := ((s i * Q.offset i : ℝ) : ℂ)

theorem sDir_unit {Q : UnitQuad} {s : Fin 4 → ℝ} (hs : ∀ i, s i ^ 2 = 1) (i : Fin 4) :
    Q.sDir s i * conj (Q.sDir s i) = 1 := by
  have hsq : (s i : ℂ) * (s i : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hs i)
  calc
    Q.sDir s i * conj (Q.sDir s i)
      = ((s i : ℂ) * (s i : ℂ)) * (Q.dir i * conj (Q.dir i)) := by
        simp [sDir]; ring
    _ = 1 * 1 := by rw [hsq]; simp [dir, Q.unit i]
    _ = 1 := mul_one 1

theorem sDir_ne_zero {Q : UnitQuad} {s : Fin 4 → ℝ} (hs : ∀ i, s i ^ 2 = 1) (i : Fin 4) :
    Q.sDir s i ≠ 0 := by
  intro h
  have hu := Q.sDir_unit hs i
  rw [h, zero_mul] at hu
  exact zero_ne_one hu

theorem conj_sDir {Q : UnitQuad} {s : Fin 4 → ℝ} (hs : ∀ i, s i ^ 2 = 1) (i : Fin 4) :
    conj (Q.sDir s i) = (Q.sDir s i)⁻¹ := by
  have hu := Q.sDir_unit hs i
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hu)

theorem sDir_ne {Q : UnitQuad} {s : Fin 4 → ℝ} (hs : ∀ i, s i ^ 2 = 1)
    {i j : Fin 4} (hij : i ≠ j) : Q.sDir s i - Q.sDir s j ≠ 0 := by
  intro h
  have heq : Q.sDir s i = Q.sDir s j := sub_eq_zero.mp h
  have hcr : cr (Q.sDir s i) (Q.sDir s j) = 0 := by rw [heq, cr_self]
  rw [sDir, sDir, cr_smul] at hcr
  have hsi : s i ≠ 0 := fun h0 => by have := hs i; rw [h0] at this; norm_num at this
  have hsj : s j ≠ 0 := fun h0 => by have := hs j; rw [h0] at this; norm_num at this
  rcases mul_eq_zero.mp hcr with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact hsi h1
    · exact hsj h2
  · exact Q.nonpar i j hij h3

end UnitQuad

/-- The tritangent center (incenter or excenter) of the triangle obtained by omitting line `m`,
corresponding to the sign tuple `s : Fin 4 → ℝ` (`s i = ±1`). -/
def tritangentCenter (Q : UnitQuad) (s : Fin 4 → ℝ) (m : Fin 4) : ℂ :=
  match m with
  | 0 => triPt (Q.sDir s 1) (Q.sDir s 2) (Q.sDir s 3) (Q.sOff s 1) (Q.sOff s 2) (Q.sOff s 3)
  | 1 => triPt (Q.sDir s 0) (Q.sDir s 2) (Q.sDir s 3) (Q.sOff s 0) (Q.sOff s 2) (Q.sOff s 3)
  | 2 => triPt (Q.sDir s 0) (Q.sDir s 1) (Q.sDir s 3) (Q.sOff s 0) (Q.sOff s 1) (Q.sOff s 3)
  | 3 => triPt (Q.sDir s 0) (Q.sDir s 1) (Q.sDir s 2) (Q.sOff s 0) (Q.sOff s 1) (Q.sOff s 2)

/-- The signed inradius/exradius of `tritangentCenter Q s m`. -/
def tritangentRadius (Q : UnitQuad) (s : Fin 4 → ℝ) (m : Fin 4) : ℝ :=
  match m with
  | 0 => (triRad (Q.sDir s 1) (Q.sDir s 2) (Q.sDir s 3) (Q.sOff s 1) (Q.sOff s 2) (Q.sOff s 3)).re
  | 1 => (triRad (Q.sDir s 0) (Q.sDir s 2) (Q.sDir s 3) (Q.sOff s 0) (Q.sOff s 2) (Q.sOff s 3)).re
  | 2 => (triRad (Q.sDir s 0) (Q.sDir s 1) (Q.sDir s 3) (Q.sOff s 0) (Q.sOff s 1) (Q.sOff s 3)).re
  | 3 => (triRad (Q.sDir s 0) (Q.sDir s 1) (Q.sDir s 2) (Q.sOff s 0) (Q.sOff s 1) (Q.sOff s 2)).re

/-- The center of the Steiner 16-point circle indexed by `s : Fin 4 → ℝ`. -/
def steiner16Center (Q : UnitQuad) (s : Fin 4 → ℝ) : ℂ :=
  stein16O (Q.sDir s 0) (Q.sDir s 1) (Q.sDir s 2) (Q.sDir s 3)
    (Q.sOff s 0) (Q.sOff s 1) (Q.sOff s 2) (Q.sOff s 3)

/-- The complex radius vector of the Steiner 16-point circle indexed by `s : Fin 4 → ℝ`. -/
def steiner16Z (Q : UnitQuad) (s : Fin 4 → ℝ) : ℂ :=
  stein16Z (Q.sDir s 0) (Q.sDir s 1) (Q.sDir s 2) (Q.sDir s 3)
    (Q.sOff s 0) (Q.sOff s 1) (Q.sOff s 2) (Q.sOff s 3)

/-- The radius of the Steiner 16-point circle indexed by `s : Fin 4 → ℝ`. -/
def steiner16Radius (Q : UnitQuad) (s : Fin 4 → ℝ) : ℝ :=
  ‖steiner16Z Q s‖

section InvarianceLemmas

private theorem sDir_neg (Q : UnitQuad) (s : Fin 4 → ℝ) (i : Fin 4) :
    Q.sDir (-s) i = -Q.sDir s i := by
  simp [UnitQuad.sDir]

private theorem sOff_neg (Q : UnitQuad) (s : Fin 4 → ℝ) (i : Fin 4) :
    Q.sOff (-s) i = -Q.sOff s i := by
  simp [UnitQuad.sOff]

theorem tritangentCenter_neg (Q : UnitQuad) (s : Fin 4 → ℝ) (m : Fin 4) :
    tritangentCenter Q (-s) m = tritangentCenter Q s m := by
  fin_cases m <;> simp [tritangentCenter, sDir_neg, sOff_neg, triPt_neg_all]

theorem tritangentCenter_update_self (Q : UnitQuad) (s : Fin 4 → ℝ) (m : Fin 4) (v : ℝ) :
    tritangentCenter Q (Function.update s m v) m = tritangentCenter Q s m := by
  fin_cases m <;>
    simp [tritangentCenter, UnitQuad.sDir, UnitQuad.sOff, Function.update_of_ne]

theorem steiner16Center_neg (Q : UnitQuad) (s : Fin 4 → ℝ) :
    steiner16Center Q (-s) = steiner16Center Q s := by
  simp [steiner16Center, sDir_neg, sOff_neg, stein16O_neg_all]

theorem steiner16Z_neg (Q : UnitQuad) (s : Fin 4 → ℝ) :
    steiner16Z Q (-s) = -steiner16Z Q s := by
  simp [steiner16Z, sDir_neg, sOff_neg, stein16Z_neg_all]

theorem steiner16Radius_neg (Q : UnitQuad) (s : Fin 4 → ℝ) :
    steiner16Radius Q (-s) = steiner16Radius Q s := by
  simp [steiner16Radius, steiner16Z_neg]

end InvarianceLemmas

section TritangentCharacterization

private theorem conj_triPt {Q : UnitQuad} {s : Fin 4 → ℝ} (hs : ∀ i, s i ^ 2 = 1)
    (i j k : Fin 4) :
    conj (triPt (Q.sDir s i) (Q.sDir s j) (Q.sDir s k) (Q.sOff s i) (Q.sOff s j) (Q.sOff s k)) =
      triPtConj (Q.sDir s i) (Q.sDir s j) (Q.sDir s k) (Q.sOff s i) (Q.sOff s j) (Q.sOff s k) := by
  unfold triPt triPtConj UnitQuad.sOff
  simp only [map_mul, map_add, map_div₀, map_sub, Complex.conj_I, Complex.conj_ofReal,
    Q.conj_sDir hs]
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  rw [h2]
  ring

/-- **Tritangent characterization**: `tritangentCenter Q s m` has equal signed distance
`s k * tritangentRadius Q s m` to each of the three sidelines `k ≠ m` of the `m`-th triangle. -/
theorem tritangentCenter_equidist {Q : UnitQuad} {s : Fin 4 → ℝ} (hs : ∀ i, s i ^ 2 = 1)
    (m k : Fin 4) (hkm : k ≠ m) :
    Q.signedDist k (tritangentCenter Q s m) = s k * tritangentRadius Q s m := by
  have helper : ∀ (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      let P := triPt (Q.sDir s a) (Q.sDir s b) (Q.sDir s c) (Q.sOff s a) (Q.sOff s b) (Q.sOff s c)
      let R := (triRad (Q.sDir s a) (Q.sDir s b) (Q.sDir s c) (Q.sOff s a) (Q.sOff s b) (Q.sOff s c)).re
      Q.signedDist a P = s a * R ∧ Q.signedDist b P = s b * R ∧ Q.signedDist c P = s c * R := by
    intro a b c hab hac hbc P R
    have ha0 := Q.sDir_ne_zero hs a
    have hb0 := Q.sDir_ne_zero hs b
    have hc0 := Q.sDir_ne_zero hs c
    have hab' := Q.sDir_ne hs hab
    have hac' := Q.sDir_ne hs hac
    have hbc' := Q.sDir_ne hs hbc
    have h1 := triPt_signedDist₁ (d₁ := Q.sOff s a) (d₂ := Q.sOff s b) (d₃ := Q.sOff s c)
      ha0 hb0 hc0 hab' hac' hbc'
    have h2 := triPt_signedDist₂ (d₁ := Q.sOff s a) (d₂ := Q.sOff s b) (d₃ := Q.sOff s c)
      ha0 hb0 hc0 hab' hac' hbc'
    have h3 := triPt_signedDist₃ (d₁ := Q.sOff s a) (d₂ := Q.sOff s b) (d₃ := Q.sOff s c)
      ha0 hb0 hc0 hab' hac' hbc'
    rw [← conj_triPt hs a b c] at h1 h2 h3
    have eval_line : ∀ x : Fin 4,
        ((Q.sDir s x)⁻¹ * P - Q.sDir s x * conj P) / (2 * I) - Q.sOff s x =
          ((s x * Q.signedDist x P : ℝ) : ℂ) := by
      intro x
      rw [UnitQuad.cr_eq_alg (Q.sDir_unit hs x) (Q.sDir_ne_zero hs x)]
      have hcr : cr (Q.sDir s x) P = s x * cr (Q.dir x) P := by
        simpa [UnitQuad.sDir, cr_smul] using cr_smul (s x) 1 (Q.dir x) P
      rw [hcr]
      simp only [UnitQuad.sOff, UnitQuad.signedDist]
      push_cast
      ring
    rw [eval_line a] at h1
    rw [eval_line b] at h2
    rw [eval_line c] at h3
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at this
      calc Q.signedDist a P = s a * (s a * Q.signedDist a P) := by
            rw [← mul_assoc, ← sq, hs a, one_mul]
        _ = s a * R := by rw [this]
    · have := congrArg Complex.re h2
      simp only [Complex.ofReal_re] at this
      calc Q.signedDist b P = s b * (s b * Q.signedDist b P) := by
            rw [← mul_assoc, ← sq, hs b, one_mul]
        _ = s b * R := by rw [this]
    · have := congrArg Complex.re h3
      simp only [Complex.ofReal_re] at this
      calc Q.signedDist c P = s c * (s c * Q.signedDist c P) := by
            rw [← mul_assoc, ← sq, hs c, one_mul]
        _ = s c * R := by rw [this]
  fin_cases m <;> fin_cases k <;> try exact absurd rfl hkm
  · exact (helper 1 2 3 (by decide) (by decide) (by decide)).1
  · exact (helper 1 2 3 (by decide) (by decide) (by decide)).2.1
  · exact (helper 1 2 3 (by decide) (by decide) (by decide)).2.2
  · exact (helper 0 2 3 (by decide) (by decide) (by decide)).1
  · exact (helper 0 2 3 (by decide) (by decide) (by decide)).2.1
  · exact (helper 0 2 3 (by decide) (by decide) (by decide)).2.2
  · exact (helper 0 1 3 (by decide) (by decide) (by decide)).1
  · exact (helper 0 1 3 (by decide) (by decide) (by decide)).2.1
  · exact (helper 0 1 3 (by decide) (by decide) (by decide)).2.2
  · exact (helper 0 1 2 (by decide) (by decide) (by decide)).1
  · exact (helper 0 1 2 (by decide) (by decide) (by decide)).2.1
  · exact (helper 0 1 2 (by decide) (by decide) (by decide)).2.2

end TritangentCharacterization

section EightCircles

theorem tritangentCenter_sub_steiner16Center {Q : UnitQuad} {s : Fin 4 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (m : Fin 4) :
    tritangentCenter Q s m - steiner16Center Q s = (Q.sDir s m)⁻¹ * steiner16Z Q s := by
  have h0 := Q.sDir_ne_zero hs 0
  have h1 := Q.sDir_ne_zero hs 1
  have h2 := Q.sDir_ne_zero hs 2
  have h3 := Q.sDir_ne_zero hs 3
  have h01 := Q.sDir_ne hs (by decide : (0 : Fin 4) ≠ 1)
  have h02 := Q.sDir_ne hs (by decide : (0 : Fin 4) ≠ 2)
  have h03 := Q.sDir_ne hs (by decide : (0 : Fin 4) ≠ 3)
  have h12 := Q.sDir_ne hs (by decide : (1 : Fin 4) ≠ 2)
  have h13 := Q.sDir_ne hs (by decide : (1 : Fin 4) ≠ 3)
  have h23 := Q.sDir_ne hs (by decide : (2 : Fin 4) ≠ 3)
  fin_cases m
  · exact triPt_omit0_sub_O h0 h01 h02 h03 h12 h13 h23
  · exact triPt_omit1_sub_O h1 h01 h02 h03 h12 h13 h23
  · exact triPt_omit2_sub_O h2 h01 h02 h03 h12 h13 h23
  · exact triPt_omit3_sub_O h3 h01 h02 h03 h12 h13 h23

/-- **Main incidence theorem (16 centers on 8 circles)**: for every sign tuple `s` and every
omitted triangle `m : Fin 4`, `tritangentCenter Q s m` lies on the Steiner 16-point circle
`Metric.sphere (steiner16Center Q s) (steiner16Radius Q s)`. -/
theorem tritangentCenter_mem_steiner16Circle {Q : UnitQuad} {s : Fin 4 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (m : Fin 4) :
    tritangentCenter Q s m ∈ Metric.sphere (steiner16Center Q s) (steiner16Radius Q s) := by
  rw [Metric.mem_sphere, Complex.dist_eq, tritangentCenter_sub_steiner16Center hs m,
    norm_mul, norm_inv]
  have hnorm : ‖Q.sDir s m‖ = 1 := by
    have hsq : ((‖Q.sDir s m‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.sq_norm, ← Complex.mul_conj]
      exact Q.sDir_unit hs m
    have hsqR : ‖Q.sDir s m‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg (Q.sDir s m)]
  rw [hnorm, inv_one, one_mul]
  rfl

/-- **Cosphericality**: for each sign tuple `s`, the four tritangent centers (one from each
triangle) are cospherical. -/
theorem steiner16_cospherical {Q : UnitQuad} {s : Fin 4 → ℝ} (hs : ∀ i, s i ^ 2 = 1) :
    EuclideanGeometry.Cospherical
      ({tritangentCenter Q s 0, tritangentCenter Q s 1,
        tritangentCenter Q s 2, tritangentCenter Q s 3} : Set ℂ) := by
  refine ⟨steiner16Center Q s, steiner16Radius Q s, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact tritangentCenter_mem_steiner16Circle hs 0
  · exact tritangentCenter_mem_steiner16Circle hs 1
  · exact tritangentCenter_mem_steiner16Circle hs 2
  · exact tritangentCenter_mem_steiner16Circle hs 3

/-- **Two-circle incidence**: every tritangent center `tritangentCenter Q s m` lies on two
Steiner 16-point circles, one from family `𝒜` (`∏ s = 1`) and one from family `ℬ` (`∏ s = -1`). -/
theorem tritangentCenter_on_two_families {Q : UnitQuad} {s : Fin 4 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (m : Fin 4) :
    let s' := Function.update s m (-s m)
    tritangentCenter Q s m ∈ Metric.sphere (steiner16Center Q s) (steiner16Radius Q s) ∧
    tritangentCenter Q s m ∈ Metric.sphere (steiner16Center Q s') (steiner16Radius Q s') ∧
    (∏ i : Fin 4, s i) * (∏ i : Fin 4, s' i) = -1 := by
  intro s'
  have hs' : ∀ i, s' i ^ 2 = 1 := by
    intro i
    by_cases hi : i = m
    · subst hi; simp only [s', Function.update_self, neg_sq, hs]
    · simp only [s', Function.update_of_ne hi, hs]
  refine ⟨tritangentCenter_mem_steiner16Circle hs m, ?_, ?_⟩
  · rw [← tritangentCenter_update_self Q s m (-s m)]
    exact tritangentCenter_mem_steiner16Circle hs' m
  · have hprod : ∏ i : Fin 4, s' i = -(∏ i : Fin 4, s i) := by
      fin_cases m <;> simp [s', Fin.prod_univ_four]
    rw [hprod]
    have hsq : (∏ i : Fin 4, s i) ^ 2 = 1 := by
      simp [Fin.prod_univ_four, mul_pow, hs 0, hs 1, hs 2, hs 3]
    linarith

end EightCircles

section Orthogonality

theorem conj_steiner16Z {Q : UnitQuad} {s : Fin 4 → ℝ} (hs : ∀ i, s i ^ 2 = 1) :
    conj (steiner16Z Q s) =
      (Q.sDir s 0 * Q.sDir s 1 * Q.sDir s 2 * Q.sDir s 3)⁻¹ * steiner16Z Q s := by
  have hconj : conj (steiner16Z Q s) =
      stein16ZConj (Q.sDir s 0) (Q.sDir s 1) (Q.sDir s 2) (Q.sDir s 3)
        (Q.sOff s 0) (Q.sOff s 1) (Q.sOff s 2) (Q.sOff s 3) := by
    unfold steiner16Z stein16Z stein16ZConj UnitQuad.sOff
    simp only [map_mul, map_add, map_div₀, map_sub, Complex.conj_I, Complex.conj_ofReal,
      Q.conj_sDir hs]
    have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    rw [h2]
    ring
  rw [hconj]
  exact stein16ZConj_eq (Q.sDir_ne_zero hs 0) (Q.sDir_ne_zero hs 1)
    (Q.sDir_ne_zero hs 2) (Q.sDir_ne_zero hs 3)
    (Q.sDir_ne hs (by decide : (0 : Fin 4) ≠ 1))
    (Q.sDir_ne hs (by decide : (0 : Fin 4) ≠ 2))
    (Q.sDir_ne hs (by decide : (0 : Fin 4) ≠ 3))
    (Q.sDir_ne hs (by decide : (1 : Fin 4) ≠ 2))
    (Q.sDir_ne hs (by decide : (1 : Fin 4) ≠ 3))
    (Q.sDir_ne hs (by decide : (2 : Fin 4) ≠ 3))

private theorem prod_sDir_eq {Q : UnitQuad} {s : Fin 4 → ℝ} :
    Q.sDir s 0 * Q.sDir s 1 * Q.sDir s 2 * Q.sDir s 3 =
      ((∏ i : Fin 4, s i : ℝ) : ℂ) * (Q.dir 0 * Q.dir 1 * Q.dir 2 * Q.dir 3) := by
  simp only [UnitQuad.sDir, Fin.prod_univ_four]
  push_cast
  ring

private theorem orth_of_diff_one {Q : UnitQuad} {s : Fin 4 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (hs_prod : ∏ i : Fin 4, s i = 1) (m : Fin 4) :
    let t := Function.update s m (-s m)
    dist (steiner16Center Q s) (steiner16Center Q t) ^ 2 =
      steiner16Radius Q s ^ 2 + steiner16Radius Q t ^ 2 := by
  intro t
  have ht : ∀ i, t i ^ 2 = 1 := by
    intro i
    by_cases hi : i = m
    · subst hi; simp only [t, Function.update_self, neg_sq, hs]
    · simp only [t, Function.update_of_ne hi, hs]
  have ht_prod : ∏ i : Fin 4, t i = -1 := by
    have hp : ∏ i : Fin 4, t i = -(∏ i : Fin 4, s i) := by
      fin_cases m <;> simp [t, Fin.prod_univ_four]
    rw [hp, hs_prod]
  have hP : tritangentCenter Q t m = tritangentCenter Q s m :=
    tritangentCenter_update_self Q s m (-s m)
  have hsub_s := tritangentCenter_sub_steiner16Center (Q := Q) hs m
  have hsub_t := tritangentCenter_sub_steiner16Center (Q := Q) ht m
  rw [hP] at hsub_t
  have htm : Q.sDir t m = -Q.sDir s m := by
    simp [t, UnitQuad.sDir, Function.update_self]
  rw [htm, inv_neg, neg_mul] at hsub_t
  have hdiff : steiner16Center Q s - steiner16Center Q t =
      -(Q.sDir s m)⁻¹ * (steiner16Z Q s + steiner16Z Q t) := by
    linear_combination hsub_t - hsub_s
  have hperp : steiner16Z Q s * conj (steiner16Z Q t) +
      conj (steiner16Z Q s) * steiner16Z Q t = 0 := by
    rw [conj_steiner16Z hs, conj_steiner16Z ht, prod_sDir_eq, prod_sDir_eq,
      hs_prod, ht_prod]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul, inv_neg]
    ring
  have hnorm_u : ‖-(Q.sDir s m)⁻¹‖ = 1 := by
    rw [norm_neg, norm_inv]
    have : ‖Q.sDir s m‖ = 1 := by
      have hsq : ((‖Q.sDir s m‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.sq_norm, ← Complex.mul_conj]
        exact Q.sDir_unit hs m
      have hsqR : ‖Q.sDir s m‖ ^ 2 = 1 := by exact_mod_cast hsq
      nlinarith [norm_nonneg (Q.sDir s m)]
    rw [this, inv_one]
  rw [Complex.dist_eq, hdiff, norm_mul, hnorm_u, one_mul]
  simp only [steiner16Radius]
  have hcalc : (steiner16Z Q s + steiner16Z Q t) * conj (steiner16Z Q s + steiner16Z Q t) =
      steiner16Z Q s * conj (steiner16Z Q s) + steiner16Z Q t * conj (steiner16Z Q t) := by
    rw [map_add]
    linear_combination hperp
  rw [Complex.mul_conj, Complex.mul_conj, Complex.mul_conj] at hcalc
  have hcalcR : Complex.normSq (steiner16Z Q s + steiner16Z Q t) =
      Complex.normSq (steiner16Z Q s) + Complex.normSq (steiner16Z Q t) := by
    exact_mod_cast hcalc
  simpa only [Complex.sq_norm] using hcalcR

private theorem diff_one_or_neg_diff_one {s t : Fin 4 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (ht : ∀ i, t i ^ 2 = 1)
    (hs_prod : ∏ i : Fin 4, s i = 1) (ht_prod : ∏ i : Fin 4, t i = -1) :
    (∃ m : Fin 4, t = Function.update s m (-s m)) ∨
    (∃ m : Fin 4, -t = Function.update s m (-s m)) := by
  have hp_pm : ∀ i, s i * t i = 1 ∨ s i * t i = -1 := fun i =>
    sq_eq_one_iff.mp (by rw [mul_pow, hs i, ht i, one_mul])
  have hp_prod : (s 0 * t 0) * (s 1 * t 1) * (s 2 * t 2) * (s 3 * t 3) = -1 := by
    simp only [Fin.prod_univ_four] at hs_prod ht_prod
    linear_combination (t 0 * t 1 * t 2 * t 3) * hs_prod + ht_prod
  have heq_of_one : ∀ i, s i * t i = 1 → t i = s i := fun i h => by
    linear_combination s i * h - t i * hs i
  have heq_of_neg : ∀ i, s i * t i = -1 → t i = -s i := fun i h => by
    linear_combination s i * h - t i * hs i
  rcases hp_pm 0 with h0 | h0 <;> rcases hp_pm 1 with h1 | h1 <;>
  rcases hp_pm 2 with h2 | h2 <;> rcases hp_pm 3 with h3 | h3
  all_goals try (rw [h0, h1, h2, h3] at hp_prod; norm_num at hp_prod)
  · exact Or.inl ⟨3, by ext i; fin_cases i <;> simp [heq_of_one 0 h0, heq_of_one 1 h1, heq_of_one 2 h2, heq_of_neg 3 h3]⟩
  · exact Or.inl ⟨2, by ext i; fin_cases i <;> simp [heq_of_one 0 h0, heq_of_one 1 h1, heq_of_neg 2 h2, heq_of_one 3 h3]⟩
  · exact Or.inl ⟨1, by ext i; fin_cases i <;> simp [heq_of_one 0 h0, heq_of_neg 1 h1, heq_of_one 2 h2, heq_of_one 3 h3]⟩
  · exact Or.inr ⟨0, by ext i; fin_cases i <;> simp [heq_of_one 0 h0, heq_of_neg 1 h1, heq_of_neg 2 h2, heq_of_neg 3 h3]⟩
  · exact Or.inl ⟨0, by ext i; fin_cases i <;> simp [heq_of_neg 0 h0, heq_of_one 1 h1, heq_of_one 2 h2, heq_of_one 3 h3]⟩
  · exact Or.inr ⟨1, by ext i; fin_cases i <;> simp [heq_of_neg 0 h0, heq_of_one 1 h1, heq_of_neg 2 h2, heq_of_neg 3 h3]⟩
  · exact Or.inr ⟨2, by ext i; fin_cases i <;> simp [heq_of_neg 0 h0, heq_of_neg 1 h1, heq_of_one 2 h2, heq_of_neg 3 h3]⟩
  · exact Or.inr ⟨3, by ext i; fin_cases i <;> simp [heq_of_neg 0 h0, heq_of_neg 1 h1, heq_of_neg 2 h2, heq_of_one 3 h3]⟩

/-- **Orthogonality of the two families**: every Steiner 16-point circle in family `𝒜`
(`∏ s = 1`) is orthogonal to every Steiner 16-point circle in family `ℬ` (`∏ t = -1`). -/
theorem steiner16_orthogonal {Q : UnitQuad} {s t : Fin 4 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (ht : ∀ i, t i ^ 2 = 1)
    (hs_prod : ∏ i : Fin 4, s i = 1) (ht_prod : ∏ i : Fin 4, t i = -1) :
    dist (steiner16Center Q s) (steiner16Center Q t) ^ 2 =
      steiner16Radius Q s ^ 2 + steiner16Radius Q t ^ 2 := by
  rcases diff_one_or_neg_diff_one hs ht hs_prod ht_prod with ⟨m, rfl⟩ | ⟨m, hm⟩
  · exact orth_of_diff_one hs hs_prod m
  · have hnt : t = -Function.update s m (-s m) := by rw [← hm]; ext i; simp
    rw [hnt, steiner16Center_neg, steiner16Radius_neg]
    exact orth_of_diff_one hs hs_prod m

end Orthogonality

section CoaxalAxes

/-- **Perpendicular radical axes**: any vector between two centers in family `𝒜` is
perpendicular to any vector between two centers in family `ℬ`. -/
theorem steiner16_axes_perp {Q : UnitQuad} {s₁ s₂ t₁ t₂ : Fin 4 → ℝ}
    (hs₁ : ∀ i, s₁ i ^ 2 = 1) (hs₂ : ∀ i, s₂ i ^ 2 = 1)
    (ht₁ : ∀ i, t₁ i ^ 2 = 1) (ht₂ : ∀ i, t₂ i ^ 2 = 1)
    (hs₁_prod : ∏ i : Fin 4, s₁ i = 1) (hs₂_prod : ∏ i : Fin 4, s₂ i = 1)
    (ht₁_prod : ∏ i : Fin 4, t₁ i = -1) (ht₂_prod : ∏ i : Fin 4, t₂ i = -1) :
    ((steiner16Center Q s₂ - steiner16Center Q s₁) *
      conj (steiner16Center Q t₂ - steiner16Center Q t₁)).re = 0 := by
  have o11 := steiner16_orthogonal (Q := Q) hs₁ ht₁ hs₁_prod ht₁_prod
  have o12 := steiner16_orthogonal (Q := Q) hs₁ ht₂ hs₁_prod ht₂_prod
  have o21 := steiner16_orthogonal (Q := Q) hs₂ ht₁ hs₂_prod ht₁_prod
  have o22 := steiner16_orthogonal (Q := Q) hs₂ ht₂ hs₂_prod ht₂_prod
  simp only [Complex.dist_eq, Complex.sq_norm] at o11 o12 o21 o22
  have h1 : Complex.normSq (steiner16Center Q s₁ - steiner16Center Q t₁) -
      Complex.normSq (steiner16Center Q s₁ - steiner16Center Q t₂) =
      steiner16Radius Q t₁ ^ 2 - steiner16Radius Q t₂ ^ 2 := by linarith
  have h2 : Complex.normSq (steiner16Center Q s₂ - steiner16Center Q t₁) -
      Complex.normSq (steiner16Center Q s₂ - steiner16Center Q t₂) =
      steiner16Radius Q t₁ ^ 2 - steiner16Radius Q t₂ ^ 2 := by linarith
  have hexp : ∀ a b c : ℂ,
      Complex.normSq (a - b) - Complex.normSq (a - c) =
        Complex.normSq b - Complex.normSq c - 2 * (a * conj (b - c)).re := by
    intro a b c
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hexp] at h1 h2
  have hdiff : (steiner16Center Q s₂ * conj (steiner16Center Q t₁ - steiner16Center Q t₂)).re -
      (steiner16Center Q s₁ * conj (steiner16Center Q t₁ - steiner16Center Q t₂)).re = 0 := by
    linarith
  have hlin : ((steiner16Center Q s₂ - steiner16Center Q s₁) *
      conj (steiner16Center Q t₂ - steiner16Center Q t₁)).re =
      -((steiner16Center Q s₂ * conj (steiner16Center Q t₁ - steiner16Center Q t₂)).re -
        (steiner16Center Q s₁ * conj (steiner16Center Q t₁ - steiner16Center Q t₂)).re) := by
    simp only [sub_mul, map_sub, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hlin, hdiff, neg_zero]

private theorem cr_eq_zero_of_perp {u v w : ℂ} (hw_ne : w ≠ 0)
    (hu : (u * conj w).re = 0) (hv : (v * conj w).re = 0) : cr u v = 0 := by
  have hw : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
    intro h0
    apply hw_ne
    exact Complex.ext
      (by simp only [Complex.zero_re]; nlinarith [sq_nonneg w.re, sq_nonneg w.im])
      (by simp only [Complex.zero_im]; nlinarith [sq_nonneg w.re, sq_nonneg w.im])
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hu hv
  rw [cr_eq]
  have key : (w.re ^ 2 + w.im ^ 2) * (u.re * v.im - u.im * v.re) = 0 := by
    linear_combination (v.im * w.re - v.re * w.im) * hu - (u.im * w.re - u.re * w.im) * hv
  exact (mul_eq_zero.mp key).resolve_left hw

/-- **Collinearity of centers in family `𝒜`**: if two circles in family `ℬ` have distinct centers,
then all centers in family `𝒜` lie on one line (the radical axis of family `ℬ`). -/
theorem steiner16_familyA_collinear {Q : UnitQuad} {t₁ t₂ : Fin 4 → ℝ}
    (ht₁ : ∀ i, t₁ i ^ 2 = 1) (ht₂ : ∀ i, t₂ i ^ 2 = 1)
    (ht₁_prod : ∏ i : Fin 4, t₁ i = -1) (ht₂_prod : ∏ i : Fin 4, t₂ i = -1)
    (hne : steiner16Center Q t₂ - steiner16Center Q t₁ ≠ 0)
    {s₁ s₂ s₃ : Fin 4 → ℝ}
    (hs₁ : ∀ i, s₁ i ^ 2 = 1) (hs₂ : ∀ i, s₂ i ^ 2 = 1) (hs₃ : ∀ i, s₃ i ^ 2 = 1)
    (hs₁_prod : ∏ i : Fin 4, s₁ i = 1) (hs₂_prod : ∏ i : Fin 4, s₂ i = 1)
    (hs₃_prod : ∏ i : Fin 4, s₃ i = 1) :
    cr (steiner16Center Q s₂ - steiner16Center Q s₁)
      (steiner16Center Q s₃ - steiner16Center Q s₁) = 0 :=
  cr_eq_zero_of_perp hne
    (steiner16_axes_perp (Q := Q) hs₁ hs₂ ht₁ ht₂ hs₁_prod hs₂_prod ht₁_prod ht₂_prod)
    (steiner16_axes_perp (Q := Q) hs₁ hs₃ ht₁ ht₂ hs₁_prod hs₃_prod ht₁_prod ht₂_prod)

/-- **Collinearity of centers in family `ℬ`**: if two circles in family `𝒜` have distinct centers,
then all centers in family `ℬ` lie on one line (the radical axis of family `𝒜`). -/
theorem steiner16_familyB_collinear {Q : UnitQuad} {s₁ s₂ : Fin 4 → ℝ}
    (hs₁ : ∀ i, s₁ i ^ 2 = 1) (hs₂ : ∀ i, s₂ i ^ 2 = 1)
    (hs₁_prod : ∏ i : Fin 4, s₁ i = 1) (hs₂_prod : ∏ i : Fin 4, s₂ i = 1)
    (hne : steiner16Center Q s₂ - steiner16Center Q s₁ ≠ 0)
    {t₁ t₂ t₃ : Fin 4 → ℝ}
    (ht₁ : ∀ i, t₁ i ^ 2 = 1) (ht₂ : ∀ i, t₂ i ^ 2 = 1) (ht₃ : ∀ i, t₃ i ^ 2 = 1)
    (ht₁_prod : ∏ i : Fin 4, t₁ i = -1) (ht₂_prod : ∏ i : Fin 4, t₂ i = -1)
    (ht₃_prod : ∏ i : Fin 4, t₃ i = -1) :
    cr (steiner16Center Q t₂ - steiner16Center Q t₁)
      (steiner16Center Q t₃ - steiner16Center Q t₁) = 0 := by
  have p12 : ((steiner16Center Q t₂ - steiner16Center Q t₁) *
      conj (steiner16Center Q s₂ - steiner16Center Q s₁)).re = 0 := by
    have h := steiner16_axes_perp (Q := Q) hs₁ hs₂ ht₁ ht₂ hs₁_prod hs₂_prod ht₁_prod ht₂_prod
    rw [← Complex.conj_re] at h
    simpa [mul_comm] using h
  have p13 : ((steiner16Center Q t₃ - steiner16Center Q t₁) *
      conj (steiner16Center Q s₂ - steiner16Center Q s₁)).re = 0 := by
    have h := steiner16_axes_perp (Q := Q) hs₁ hs₂ ht₁ ht₃ hs₁_prod hs₂_prod ht₁_prod ht₃_prod
    rw [← Complex.conj_re] at h
    simpa [mul_comm] using h
  exact cr_eq_zero_of_perp hne p12 p13

end CoaxalAxes

end

end QuadMiquel
