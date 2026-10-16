import QuadMiquel.Frame

/-!
# The Miquel point and the Steiner circle of the complete quadrilateral

`A i j := meet Lᵢ Lⱼ`; `T₄ = (A₁₂, A₁₃, A₂₃)`, `T₃ = (A₁₂, A₁₄, A₂₄)`, `T₂ = (A₁₃, A₁₄, A₃₄)`,
`T₁ = (A₂₃, A₂₄, A₃₄)`. The Miquel point is given by an explicit formula: it is the centre of the
spiral similarity taking `A₁₃ ↦ A₁₄`, `A₂₃ ↦ A₂₄` (fixing directions through `A₁₂`).
-/

open Complex ComplexConjugate

namespace QuadMiquel

/-- The Miquel point of the complete quadrilateral `L₁ L₂ L₃ L₄`:
`A₁₂ + ((A₁₃ - A₁₂)(A₂₄ - A₁₂) - (A₂₃ - A₁₂)(A₁₄ - A₁₂)) / (A₁₃ + A₂₄ - A₂₃ - A₁₄)`. -/
noncomputable def miquelPt (L₁ L₂ L₃ L₄ : Line) : ℂ :=
  meet L₁ L₂ + ((meet L₁ L₃ - meet L₁ L₂) * (meet L₂ L₄ - meet L₁ L₂) -
      (meet L₂ L₃ - meet L₁ L₂) * (meet L₁ L₄ - meet L₁ L₂)) /
    (meet L₁ L₃ + meet L₂ L₄ - meet L₂ L₃ - meet L₁ L₄)

/-! ### Bridges between `Basic` and the normalised algebra -/

theorem circ_eq_circC (a b c : ℂ) : circ a b c = circC a (conj a) b (conj b) c (conj c) := by
  simp only [circ, circC, ← Complex.mul_conj, map_sub]

theorem circC_shift (a A x X y Y z Z : ℂ) :
    circC (a + x) (A + X) (a + y) (A + Y) (a + z) (A + Z) = a + circC x X y Y z Z := by
  unfold circC; simp only [add_sub_add_left_eq_sub]; ring

theorem circ_shift (a x y z : ℂ) :
    circ (a + x) (a + y) (a + z) = a + circC x (conj x) y (conj y) z (conj z) := by
  rw [circ_eq_circC, map_add, map_add, map_add, circC_shift]

theorem circ_shift0 (a y z : ℂ) :
    circ a (a + y) (a + z) = a + circC 0 0 y (conj y) z (conj z) := by
  have := circ_shift a 0 y z
  rw [add_zero, map_zero] at this
  exact this

theorem dist_eq_of_mul_conj {p q c : ℂ} (h : (p - c) * conj (p - c) = (q - c) * conj (q - c)) :
    dist p c = dist q c := by
  rw [Complex.dist_eq, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  rw [Complex.mul_conj, Complex.mul_conj] at h
  exact_mod_cast h

theorem conj_real_mul (r : ℝ) (z : ℂ) : conj ((r : ℂ) * z) = (r : ℂ) * conj z := by
  simp

theorem conj_qA34 (u v : ℂ) (s t : ℝ) : conj (qA34 u v s t) = qA34 (conj u) (conj v) s t := by
  simp [qA34, map_div₀]

theorem conj_qM (u v : ℂ) (s t : ℝ) : conj (qM u v s t) = qM (conj u) (conj v) s t := by
  simp [qM, map_div₀]

theorem conj_qO1 (u v : ℂ) (s t : ℝ) :
    conj (qO1 u (conj u) v (conj v) s t) = qO1 (conj u) u (conj v) v s t := by
  simp [qO1, map_div₀]

theorem conj_qO2 (u v : ℂ) (s t : ℝ) :
    conj (qO2 u (conj u) v (conj v) s t) = qO2 (conj u) u (conj v) v s t := by
  simp [qO2, map_div₀]

theorem conj_qO3 (u v : ℂ) (s t : ℝ) :
    conj (qO3 u (conj u) v (conj v) s t) = qO3 (conj u) u (conj v) v s t := by
  simp [qO3, map_div₀]

theorem conj_qO4 (u v : ℂ) : conj (qO4 u (conj u) v (conj v)) = qO4 (conj u) u (conj v) v := by
  simp [qO4, map_div₀]

theorem conj_qC (u v : ℂ) (s t : ℝ) :
    conj (qC u (conj u) v (conj v) s t) = qC (conj u) u (conj v) v s t := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [qC, map_div₀, h2]

/-- The denominator of the Miquel point does not vanish. -/
theorem miquel_den {u v : ℂ} {s t : ℝ} (hK : conj v * u - conj u * v ≠ 0) (hs1 : (s : ℂ) - 1 ≠ 0) :
    (s : ℂ) * u - t * v - u + v ≠ 0 := by
  intro h0
  have h0c : (s : ℂ) * conj u - t * conj v - conj u + conj v = 0 := by
    have := congrArg conj h0; simpa using this
  apply hK
  have : ((s : ℂ) - 1) * (conj v * u - conj u * v) = 0 := by
    linear_combination conj v * h0 - v * h0c
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hs1
  · exact h1

theorem miquel_den' {u v : ℂ} {s t : ℝ} (hK : conj v * u - conj u * v ≠ 0) (hs1 : (s : ℂ) - 1 ≠ 0) :
    (s : ℂ) * conj u - t * conj v - conj u + conj v ≠ 0 := by
  intro h0
  apply miquel_den hK hs1
  have := congrArg conj h0
  simpa using this

theorem miquelPt_frame {L₁ L₂ L₃ L₄ : Line} {u v : ℂ} {s t : ℝ}
    (h13 : meet L₁ L₃ = meet L₁ L₂ + u) (h23 : meet L₂ L₃ = meet L₁ L₂ + v)
    (h14 : meet L₁ L₄ = meet L₁ L₂ + (s : ℂ) * u) (h24 : meet L₂ L₄ = meet L₁ L₂ + (t : ℂ) * v)
    (hD : (s : ℂ) * u - t * v - u + v ≠ 0) :
    miquelPt L₁ L₂ L₃ L₄ = meet L₁ L₂ + qM u v s t := by
  unfold miquelPt qM
  rw [h13, h23, h14, h24]
  congr 1
  have hD' : meet L₁ L₂ + u + (meet L₁ L₂ + (t : ℂ) * v) - (meet L₁ L₂ + v) -
      (meet L₁ L₂ + (s : ℂ) * u) ≠ 0 := by
    intro h0; apply hD; linear_combination -h0
  rw [div_eq_div_iff hD' hD]
  ring

/-- All the normalised data of the circle side of a complete quadrilateral. -/
theorem circ_frame {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ∃ (u v : ℂ) (s t : ℝ),
      meet L₁ L₃ = meet L₁ L₂ + u ∧ meet L₂ L₃ = meet L₁ L₂ + v ∧
      meet L₁ L₄ = meet L₁ L₂ + (s : ℂ) * u ∧ meet L₂ L₄ = meet L₁ L₂ + (t : ℂ) * v ∧
      meet L₃ L₄ = meet L₁ L₂ + qA34 u v s t ∧
      miquelPt L₁ L₂ L₃ L₄ = meet L₁ L₂ + qM u v s t ∧
      circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄) = meet L₁ L₂ + qO1 u (conj u) v (conj v) s t ∧
      circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄) = meet L₁ L₂ + qO2 u (conj u) v (conj v) s t ∧
      circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) = meet L₁ L₂ + qO3 u (conj u) v (conj v) s t ∧
      circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) = meet L₁ L₂ + qO4 u (conj u) v (conj v) ∧
      conj v * u - conj u * v ≠ 0 ∧ (s : ℂ) ≠ 0 ∧ (s : ℂ) - 1 ≠ 0 ∧ (t : ℂ) ≠ 0 ∧
      (t : ℂ) - 1 ≠ 0 ∧ (t : ℂ) - s ≠ 0 ∧
      (s : ℂ) * u - t * v - u + v ≠ 0 ∧ (s : ℂ) * conj u - t * conj v - conj u + conj v ≠ 0 := by
  obtain ⟨u, v, s, t, h13, h23, h14, h24, h34, hK, hs0, hs1, ht0, ht1, hts⟩ := frame h
  have hD := miquel_den (t := t) hK hs1
  have hE := miquel_den' (t := t) hK hs1
  refine ⟨u, v, s, t, h13, h23, h14, h24, h34, miquelPt_frame h13 h23 h14 h24 hD, ?_, ?_, ?_, ?_,
    hK, hs0, hs1, ht0, ht1, hts, hD, hE⟩
  · rw [h23, h24, h34, circ_shift, conj_real_mul, conj_qA34, circC_T1 hK hs0 ht1 hts]
  · rw [h13, h14, h34, circ_shift, conj_real_mul, conj_qA34, circC_T2 hK ht0 hs1 hts]
  · rw [h14, h24, circ_shift0, conj_real_mul, conj_real_mul, circC_T3 hK hs0 ht0]
  · rw [h13, h23, circ_shift0, circC_T4 hK]

/-! ### Headline theorems -/

/-- **Miquel's theorem for the complete quadrilateral**, coordinate form: the Miquel point is at
the same distance from the circumcentre `circ Tₖ` as a vertex of `Tₖ`, for `k = 1, 2, 3, 4`. -/
theorem miquel_norm {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ‖miquelPt L₁ L₂ L₃ L₄ - circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄)‖ =
        ‖meet L₂ L₃ - circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄)‖ ∧
      ‖miquelPt L₁ L₂ L₃ L₄ - circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄)‖ =
        ‖meet L₁ L₃ - circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄)‖ ∧
      ‖miquelPt L₁ L₂ L₃ L₄ - circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)‖ =
        ‖meet L₁ L₂ - circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)‖ ∧
      ‖miquelPt L₁ L₂ L₃ L₄ - circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)‖ =
        ‖meet L₁ L₂ - circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)‖ := by
  obtain ⟨u, v, s, t, h13, h23, h14, h24, h34, hM, c1, c2, c3, c4, hK, hs0, hs1, ht0, ht1, hts,
    hD, hE⟩ := circ_frame h
  simp only [← Complex.dist_eq]
  rw [hM, c1, c2, c3, c4, h13, h23]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply dist_eq_of_mul_conj <;>
    simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, map_sub, map_neg, conj_qM, conj_qO1,
      conj_qO2, conj_qO3, conj_qO4]
  · exact miq1 hK hts hD hE
  · exact miq2 hK hts hD hE
  · have := miq3 hK hD hE; simpa using this
  · have := miq4 hK hD hE; simpa using this

/-- **Miquel's theorem for the complete quadrilateral**: the circumcircles of the four triangles
`T₁ T₂ T₃ T₄` pass through the common point `miquelPt L₁ L₂ L₃ L₄`. -/
theorem miquel {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    miquelPt L₁ L₂ L₃ L₄ ∈ Metric.sphere (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄))
      (dist (meet L₂ L₃) (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄))) ∧
    miquelPt L₁ L₂ L₃ L₄ ∈ Metric.sphere (circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄))
      (dist (meet L₁ L₃) (circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄))) ∧
    miquelPt L₁ L₂ L₃ L₄ ∈ Metric.sphere (circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄))
      (dist (meet L₁ L₂) (circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄))) ∧
    miquelPt L₁ L₂ L₃ L₄ ∈ Metric.sphere (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃))
      (dist (meet L₁ L₂) (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃))) := by
  obtain ⟨e1, e2, e3, e4⟩ := miquel_norm h
  simp only [Metric.mem_sphere, Complex.dist_eq]
  exact ⟨e1, e2, e3, e4⟩

/-- **Steiner circle (Miquel–Steiner)**, coordinate form: the four circumcentres and the Miquel
point are equidistant from one centre. -/
theorem steiner_circle_dist {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ∃ C : ℂ,
      dist (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄)) C =
        dist (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) C ∧
      dist (circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄)) C =
        dist (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) C ∧
      dist (circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)) C =
        dist (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) C ∧
      dist (miquelPt L₁ L₂ L₃ L₄) C = dist (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) C := by
  obtain ⟨u, v, s, t, h13, h23, h14, h24, h34, hM, c1, c2, c3, c4, hK, hs0, hs1, ht0, ht1, hts,
    hD, hE⟩ := circ_frame h
  refine ⟨meet L₁ L₂ + qC u (conj u) v (conj v) s t, ?_⟩
  rw [hM, c1, c2, c3, c4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply dist_eq_of_mul_conj <;>
    simp only [add_sub_add_left_eq_sub, map_sub, conj_qM, conj_qO1, conj_qO2, conj_qO3, conj_qO4,
      conj_qC]
  · exact stein1 hK hts
  · exact stein2 hK hts
  · exact stein3 hK hts
  · exact steinM hK hts hD hE

/-- **Steiner circle (Miquel–Steiner)**: the circumcentres of `T₁ T₂ T₃ T₄` and the Miquel point
lie on one circle. -/
theorem steiner_circle {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    EuclideanGeometry.Cospherical
      ({circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄), circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄),
        circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄), circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃),
        miquelPt L₁ L₂ L₃ L₄} : Set ℂ) := by
  obtain ⟨C, e1, e2, e3, eM⟩ := steiner_circle_dist h
  refine ⟨C, dist (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) C, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3
  · rfl
  · exact eM

end QuadMiquel
