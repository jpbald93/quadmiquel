import QuadMiquel.Bridge

/-!
# Steiner's parallel for the whole orthocentre line

The four orthocentres `H₁ … H₄` of the triangles `T₁ … T₄` of a complete quadrilateral are
collinear, not all equal, and their line is parallel to the Simson line of the Miquel point. No
perpendicularity hypothesis is needed: when `L₁ ⊥ L₂` the orthocentres `H₃ = H₄` coincide, but
`H₁` and `H₂` differ from them.
-/

open Complex ComplexConjugate

namespace QuadMiquel

section
variable {u U v V s t : ℂ}

/-! ### Normalised frame: the differences `Hᵢ − H₄` -/

theorem dH14 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) :
    (v + t * v + qA34 u v s t - 2 * qO1 u U v V s t) - (u + v - 2 * qO4 u U v V) =
      -t * (U * v + V * u - 2 * V * v) * (s * u - t * v - u + v) / ((s - t) * (V * u - U * v)) := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have hA : qA34 u v s t * (t - s) = s * t * u - s * t * v - s * u + t * v := by
    unfold qA34; exact div_mul_cancel₀ _ hst
  have h1 : qO1 u U v V s t * ((s - t) * (V * u - U * v)) = v * (U * s * t * u - U * s * t * v
      - U * s * u + U * t * v + V * s * u - V * t ^ 2 * u + V * t ^ 2 * v - V * t * v) := by
    unfold qO1; exact div_mul_cancel₀ _ (mul_ne_zero hts hK)
  have h4 : qO4 u U v V * (V * u - U * v) = -u * v * (U - V) := by
    unfold qO4; exact div_mul_cancel₀ _ hK
  rw [eq_div_iff (mul_ne_zero hts hK)]
  linear_combination (-(V * u - U * v)) * hA - 2 * h1 + 2 * (s - t) * h4

theorem dH24 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) :
    (u + s * u + qA34 u v s t - 2 * qO2 u U v V s t) - (u + v - 2 * qO4 u U v V) =
      -s * (2 * U * u - U * v - V * u) * (s * u - t * v - u + v) / ((s - t) * (V * u - U * v)) := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have hA : qA34 u v s t * (t - s) = s * t * u - s * t * v - s * u + t * v := by
    unfold qA34; exact div_mul_cancel₀ _ hst
  have h2 : qO2 u U v V s t * ((s - t) * (V * u - U * v)) = u * (U * s ^ 2 * u - U * s ^ 2 * v
      - U * s * u + U * t * v - V * s * t * u + V * s * t * v + V * s * u - V * t * v) := by
    unfold qO2; exact div_mul_cancel₀ _ (mul_ne_zero hts hK)
  have h4 : qO4 u U v V * (V * u - U * v) = -u * v * (U - V) := by
    unfold qO4; exact div_mul_cancel₀ _ hK
  rw [eq_div_iff (mul_ne_zero hts hK)]
  linear_combination (-(V * u - U * v)) * hA - 2 * h2 + 2 * (s - t) * h4

theorem par14 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) :
    qW U u V v s t * ((v + t * v + qA34 u v s t - 2 * qO1 u U v V s t) - (u + v - 2 * qO4 u U v V)) -
      qW u U v V s t * ((V + t * V + qA34 U V s t - 2 * qO1 U u V v s t) -
        (U + V - 2 * qO4 U u V v)) = 0 := by
  have hK' := neg_K hK
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  rw [dH14 hK hst, dH14 hK' hst]
  unfold qW
  rw [div_mul_div_comm, div_mul_div_comm, sub_eq_zero, div_eq_div_iff (by simp [*]) (by simp [*])]
  ring

theorem par24 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) :
    qW U u V v s t * ((u + s * u + qA34 u v s t - 2 * qO2 u U v V s t) - (u + v - 2 * qO4 u U v V)) -
      qW u U v V s t * ((U + s * U + qA34 U V s t - 2 * qO2 U u V v s t) -
        (U + V - 2 * qO4 U u V v)) = 0 := by
  have hK' := neg_K hK
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  rw [dH24 hK hst, dH24 hK' hst]
  unfold qW
  rw [div_mul_div_comm, div_mul_div_comm, sub_eq_zero, div_eq_div_iff (by simp [*]) (by simp [*])]
  ring

end

/-! ### The orthocentres in the normalised frame -/

/-- The Simson direction and the differences `Hᵢ − H₄` of the orthocentres, in one frame. -/
theorem ortho_frame {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ∃ (u v : ℂ) (s t : ℝ),
      foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁ =
        ((-(s - t) : ℝ) : ℂ) * qW u (conj u) v (conj v) s t ∧
      ortho (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄) - ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) =
        (v + (t : ℂ) * v + qA34 u v s t - 2 * qO1 u (conj u) v (conj v) s t) -
          (u + v - 2 * qO4 u (conj u) v (conj v)) ∧
      ortho (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄) - ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) =
        (u + (s : ℂ) * u + qA34 u v s t - 2 * qO2 u (conj u) v (conj v) s t) -
          (u + v - 2 * qO4 u (conj u) v (conj v)) ∧
      ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) - ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) =
        ((s : ℂ) * u + t * v - 2 * qO3 u (conj u) v (conj v) s t) -
          (u + v - 2 * qO4 u (conj u) v (conj v)) ∧
      u ≠ 0 ∧ v ≠ 0 ∧ conj v * u - conj u * v ≠ 0 ∧ (s : ℂ) ≠ 0 ∧ (t : ℂ) ≠ 0 ∧
      (t : ℂ) - s ≠ 0 ∧
      (s : ℂ) * u - t * v - u + v ≠ 0 ∧ (s : ℂ) * conj u - t * conj v - conj u + conj v ≠ 0 := by
  obtain ⟨u, v, s, t, h13, h23, h14, h24, h34, hM, c1, c2, c3, c4, hK, hs0, -, ht0, -, hts,
    hD, hE⟩ := circ_frame h
  have q21 : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  have q31 : cr L₃.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p13
  have q32 : cr L₃.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p23
  have hu0 : u ≠ 0 := by
    intro h0; apply h.c123; rw [show meet L₁ L₂ = meet L₁ L₃ by rw [h13, h0, add_zero]]
    exact meet_mem_right q31
  have hv0 : v ≠ 0 := by
    intro h0; apply h.c123; rw [show meet L₁ L₂ = meet L₂ L₃ by rw [h23, h0, add_zero]]
    exact meet_mem_right q32
  have f1 := foot_eq h.d₁ (meet_mem_left L₁ L₂) (meet_mem_left L₁ L₃)
    (by rw [h13]; simpa using hu0) (miquelPt L₁ L₂ L₃ L₄)
  have f2 := foot_eq h.d₂ (meet_mem_right q21) (meet_mem_left L₂ L₃)
    (by rw [h23]; simpa using hv0) (miquelPt L₁ L₂ L₃ L₄)
  rw [hM, h13, foot_shift0] at f1
  rw [hM, h23, foot_shift0] at f2
  have hUc : conj u ≠ 0 := by simpa using hu0
  have hVc : conj v ≠ 0 := by simpa using hv0
  refine ⟨u, v, s, t, ?_, ?_, ?_, ?_, hu0, hv0, hK, hs0, ht0, hts, hD, hE⟩
  · rw [hM, f1, f2, add_sub_add_left_eq_sub, conj_qM]
    push_cast
    exact simF2 hK hD hE hu0 hUc hv0 hVc
  · rw [ortho, ortho, c1, c4, h13, h23, h24, h34]
    ring
  · rw [ortho, ortho, c2, c4, h13, h23, h14, h34]
    ring
  · rw [ortho, ortho, c3, c4, h13, h23, h14, h24]
    ring

/-! ### Headline theorems -/

/-- **Steiner's parallel, all four orthocentres**: every difference `Hᵢ − H₄` is parallel to the
Simson line of the Miquel point (hence so is every difference `Hᵢ − Hⱼ`). -/
theorem steiner_parallel_all {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    cr (foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁)
      (ortho (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄) -
        ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) = 0 ∧
    cr (foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁)
      (ortho (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄) -
        ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) = 0 ∧
    cr (foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁)
      (ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) -
        ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) = 0 := by
  obtain ⟨u, v, s, t, eF, e1, e2, -, -, -, hK, -, -, hts, hD, hE⟩ := ortho_frame h
  refine ⟨?_, ?_, steiner_parallel h⟩
  · rw [eF, e1]
    apply cr_eq_zero_of
    rw [map_mul, Complex.conj_ofReal, conj_qW]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, conj_qA34, conj_qO1, conj_qO4,
      show conj (2 : ℂ) = 2 from map_ofNat _ 2]
    have := par14 hK hts hD hE
    linear_combination ((-(s - t) : ℝ) : ℂ) * this
  · rw [eF, e2]
    apply cr_eq_zero_of
    rw [map_mul, Complex.conj_ofReal, conj_qW]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, conj_qA34, conj_qO2, conj_qO4,
      show conj (2 : ℂ) = 2 from map_ofNat _ 2]
    have := par24 hK hts hD hE
    linear_combination ((-(s - t) : ℝ) : ℂ) * this

/-- If `H₃ = H₄` (i.e. `L₁ ⊥ L₂`, see `ortho34_eq_iff`), then `H₁` and `H₂` both differ from
this common point. -/
theorem ortho12_ne_of_eq34 {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄)
    (e : ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) =
      ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) :
    ortho (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄) ≠ ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) ∧
    ortho (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄) ≠ ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) := by
  obtain ⟨u, v, s, t, -, e1, e2, e3, hu0, hv0, hK, hs0, ht0, hts, hD, -⟩ := ortho_frame h
  have hts' : (s : ℂ) - t ≠ 0 := fun h0 => hts (by linear_combination -h0)
  rw [dH14 hK hts] at e1
  rw [dH24 hK hts] at e2
  rw [dH34 hK, e, sub_self, eq_comm, div_eq_zero_iff] at e3
  have z : conj u * v + conj v * u = 0 := by
    rcases e3 with e3 | e3
    · exact (mul_eq_zero.1 e3).resolve_right hD
    · exact absurd e3 hK
  rw [e]
  constructor
  · intro e'
    rw [e', sub_self, eq_comm, div_eq_zero_iff] at e1
    rcases e1 with e1 | e1
    · have : (t : ℂ) * (conj v * v) * ((s : ℂ) * u - t * v - u + v) = 0 := by
        linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * (t : ℂ) * ((s : ℂ) * u - t * v - u + v) * z
      have hvv : conj v * v ≠ 0 := mul_ne_zero (by simpa using hv0) hv0
      exact mul_ne_zero (mul_ne_zero ht0 hvv) hD this
    · exact mul_ne_zero hts' hK e1
  · intro e'
    rw [e', sub_self, eq_comm, div_eq_zero_iff] at e2
    rcases e2 with e2 | e2
    · have : (s : ℂ) * (conj u * u) * ((s : ℂ) * u - t * v - u + v) = 0 := by
        linear_combination (-1 / 2 : ℂ) * e2 + (1 / 2 : ℂ) * (s : ℂ) * ((s : ℂ) * u - t * v - u + v) * z
      have huu : conj u * u ≠ 0 := mul_ne_zero (by simpa using hu0) hu0
      exact mul_ne_zero (mul_ne_zero hs0 huu) hD this
    · exact mul_ne_zero hts' hK e2

/-- The four orthocentres are not all equal. -/
theorem orthocentres_not_all_eq' {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ¬ (ortho (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄) = ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) ∧
      ortho (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄) = ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) ∧
      ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) =
        ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) := by
  rintro ⟨a, -, c⟩
  exact (ortho12_ne_of_eq34 h c).1 (by rw [a, c])

/-- Four points whose differences from the last are real multiples of a nonzero `f₂ − f₁`, not
all zero, span an affine line parallel to `line[f₁, f₂]`. -/
theorem parallel_of_real_mul {f₁ f₂ h₁ h₂ h₃ h₄ : ℂ} {k₁ k₂ k₃ : ℝ}
    (e1 : h₁ - h₄ = (k₁ : ℂ) * (f₂ - f₁)) (e2 : h₂ - h₄ = (k₂ : ℂ) * (f₂ - f₁))
    (e3 : h₃ - h₄ = (k₃ : ℂ) * (f₂ - f₁)) (hk : k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0) :
    line[ℝ, f₁, f₂].Parallel (affineSpan ℝ ({h₁, h₂, h₃, h₄} : Set ℂ)) := by
  rw [AffineSubspace.affineSpan_parallel_iff_vectorSpan_eq_and_eq_empty_iff_eq_empty]
  refine ⟨?_, ⟨fun e => absurd e (Set.insert_nonempty _ _).ne_empty,
    fun e => absurd e (Set.insert_nonempty _ _).ne_empty⟩⟩
  rw [vectorSpan_pair, vectorSpan_eq_span_vsub_set_right ℝ (by simp : h₄ ∈ ({h₁, h₂, h₃, h₄} : Set ℂ))]
  simp only [Set.image_insert_eq, Set.image_singleton, vsub_eq_sub, sub_self]
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    rcases hk with hk | hk | hk
    · have hk' : (k₁ : ℂ) ≠ 0 := by exact_mod_cast hk
      have : f₁ - f₂ = (-k₁⁻¹ : ℝ) • (h₁ - h₄) := by
        rw [e1, Complex.real_smul]; push_cast
        rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hk', one_mul, neg_sub]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hk' : (k₂ : ℂ) ≠ 0 := by exact_mod_cast hk
      have : f₁ - f₂ = (-k₂⁻¹ : ℝ) • (h₂ - h₄) := by
        rw [e2, Complex.real_smul]; push_cast
        rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hk', one_mul, neg_sub]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hk' : (k₃ : ℂ) ≠ 0 := by exact_mod_cast hk
      have : f₁ - f₂ = (-k₃⁻¹ : ℝ) • (h₃ - h₄) := by
        rw [e3, Complex.real_smul]; push_cast
        rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hk', one_mul, neg_sub]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨-k₁, by rw [e1, Complex.real_smul]; push_cast; ring⟩
    · exact ⟨-k₂, by rw [e2, Complex.real_smul]; push_cast; ring⟩
    · exact ⟨-k₃, by rw [e3, Complex.real_smul]; push_cast; ring⟩
    · exact ⟨0, by simp⟩

/-- **Steiner's parallel, whole orthocentre line** (no perpendicularity hypothesis): the Simson
line of the Miquel point is parallel to the affine span of the four orthocentres
`H₁ = ortho T₁, H₂ = ortho T₂, H₃ = ortho T₃, H₄ = ortho T₄`. -/
theorem steiner_parallel_line {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    line[ℝ, foot (miquelPt L₁ L₂ L₃ L₄) L₁, foot (miquelPt L₁ L₂ L₃ L₄) L₂].Parallel
      (affineSpan ℝ ({ortho (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄),
        ortho (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄),
        ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄),
        ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)} : Set ℂ)) := by
  obtain ⟨hF, -⟩ := simson_feet_ne h
  have hF' : foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁ ≠ 0 :=
    sub_ne_zero.2 hF.symm
  obtain ⟨p1, p2, p3⟩ := steiner_parallel_all h
  obtain ⟨k₁, hk₁⟩ := real_mul_of_cr hF' p1
  obtain ⟨k₂, hk₂⟩ := real_mul_of_cr hF' p2
  obtain ⟨k₃, hk₃⟩ := real_mul_of_cr hF' p3
  refine parallel_of_real_mul hk₁ hk₂ hk₃ ?_
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  apply orthocentres_not_all_eq' h
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero, hk₁, c1, Complex.ofReal_zero, zero_mul]
  · rw [← sub_eq_zero, hk₂, c2, Complex.ofReal_zero, zero_mul]
  · rw [← sub_eq_zero, hk₃, c3, Complex.ofReal_zero, zero_mul]

/-- The four orthocentres of a complete quadrilateral are collinear. -/
theorem orthocentres_collinear' {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    Collinear ℝ ({ortho (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄),
        ortho (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄),
        ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄),
        ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)} : Set ℂ) := by
  obtain ⟨hF, -⟩ := simson_feet_ne h
  have hF' : foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁ ≠ 0 :=
    sub_ne_zero.2 hF.symm
  obtain ⟨p1, p2, p3⟩ := steiner_parallel_all h
  obtain ⟨k₁, hk₁⟩ := real_mul_of_cr hF' p1
  obtain ⟨k₂, hk₂⟩ := real_mul_of_cr hF' p2
  obtain ⟨k₃, hk₃⟩ := real_mul_of_cr hF' p3
  rw [collinear_iff_of_mem (p₀ := ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) (by simp)]
  refine ⟨foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨k₁, by rw [vadd_eq_add, Complex.real_smul, ← hk₁]; ring⟩
  · exact ⟨k₂, by rw [vadd_eq_add, Complex.real_smul, ← hk₂]; ring⟩
  · exact ⟨k₃, by rw [vadd_eq_add, Complex.real_smul, ← hk₃]; ring⟩
  · exact ⟨0, by simp⟩

end QuadMiquel
