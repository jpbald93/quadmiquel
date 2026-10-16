import QuadMiquel.Miquel

/-!
# The Simson line of the Miquel point and Steiner's parallel

The feet of the perpendiculars from the Miquel point `M` to the four lines are collinear (the
Simson line of `M` with respect to each of the four triangles), and this line is parallel to the
line through the orthocentres of `T₃` and `T₄`.
-/

open Complex ComplexConjugate

namespace QuadMiquel

/-- `foot` written through two distinct points `x y` of the line. -/
theorem foot_eq {L : Line} (hd : L.d ≠ 0) {x y : ℂ} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : y - x ≠ 0) (z : ℂ) :
    foot z L = footC z (conj z) x (conj x) y (conj y) := by
  obtain ⟨k, hk⟩ := diff_mem hd hx hy
  have hx' : cr L.d (x - L.p) = 0 := hx
  obtain ⟨m, hm⟩ := real_mul_of_cr hd hx'
  have hk0 : (k : ℂ) ≠ 0 := by intro h0; apply hxy; rw [hk, h0, zero_mul]
  have hdc : conj L.d ≠ 0 := by simpa using hd
  have hN : (Complex.normSq L.d : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact Complex.normSq_pos.2 hd |>.ne'
  have hyx : y = x + (k : ℂ) * L.d := by linear_combination hk
  have hxp : x = L.p + (m : ℂ) * L.d := by linear_combination hm
  have hkc : (k : ℂ) * conj L.d ≠ 0 := mul_ne_zero hk0 hdc
  have hnd : L.d * conj L.d ≠ 0 := by rw [Complex.mul_conj]; exact hN
  unfold foot footC
  rw [Complex.ofReal_div, Complex.re_eq_add_conj, ← Complex.mul_conj, hyx, hxp]
  simp only [map_add, map_mul, Complex.conj_ofReal, map_sub, Complex.conj_conj]
  have e1 : L.p + (m : ℂ) * L.d + (k : ℂ) * L.d - (L.p + (m : ℂ) * L.d) = (k : ℂ) * L.d := by ring
  have e2 : conj L.p + (m : ℂ) * conj L.d + (k : ℂ) * conj L.d - (conj L.p + (m : ℂ) * conj L.d) =
      (k : ℂ) * conj L.d := by ring
  rw [e1, e2]
  field_simp
  ring

theorem foot_shift (a x y z : ℂ) :
    footC (a + z) (conj (a + z)) (a + x) (conj (a + x)) (a + y) (conj (a + y)) =
      a + footC z (conj z) x (conj x) y (conj y) := by
  unfold footC; simp only [map_add, add_sub_add_left_eq_sub]; ring

theorem foot_shift0 (a y z : ℂ) :
    footC (a + z) (conj (a + z)) a (conj a) (a + y) (conj (a + y)) =
      a + footC z (conj z) 0 0 y (conj y) := by
  have := foot_shift a 0 y z
  simpa using this

theorem conj_qW (u v : ℂ) (s t : ℝ) :
    conj (qW u (conj u) v (conj v) s t) = qW (conj u) u (conj v) v s t := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [qW, map_div₀, h2]

theorem cr_eq_zero_of {a b : ℂ} (h : conj a * b - conj b * a = 0) : cr a b = 0 := by
  have := conj_sub_eq_cr b a
  rw [h] at this
  have h' : (cr a b : ℂ) = 0 := by
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · exact absurd h1 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact h1
  exact_mod_cast h'

/-- The feet of the perpendiculars from the Miquel point to the four lines, as differences from
the foot on `L₁`: real multiples of one vector `W`. -/
theorem feet_frame {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ∃ (u v : ℂ) (s t : ℝ),
      foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁ =
        ((-(s - t) : ℝ) : ℂ) * qW u (conj u) v (conj v) s t ∧
      foot (miquelPt L₁ L₂ L₃ L₄) L₃ - foot (miquelPt L₁ L₂ L₃ L₄) L₁ =
        ((-(s - 1) : ℝ) : ℂ) * qW u (conj u) v (conj v) s t ∧
      foot (miquelPt L₁ L₂ L₃ L₄) L₄ - foot (miquelPt L₁ L₂ L₃ L₄) L₁ =
        ((-(t * (s - 1)) : ℝ) : ℂ) * qW u (conj u) v (conj v) s t ∧
      ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) - ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) =
        ((s : ℂ) * u + t * v - 2 * qO3 u (conj u) v (conj v) s t) -
          (u + v - 2 * qO4 u (conj u) v (conj v)) ∧
      conj v * u - conj u * v ≠ 0 ∧
      (s : ℂ) * u - t * v - u + v ≠ 0 ∧ (s : ℂ) * conj u - t * conj v - conj u + conj v ≠ 0 := by
  obtain ⟨u, v, s, t, h13, h23, h14, h24, h34, hM, c1, c2, c3, c4, hK, hs0, hs1, ht0, ht1, hts,
    hD, hE⟩ := circ_frame h
  have q21 : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  have q31 : cr L₃.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p13
  have q32 : cr L₃.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p23
  have q41 : cr L₄.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p14
  have q42 : cr L₄.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p24
  have hu0 : u ≠ 0 := by
    intro h0; apply h.c123; rw [show meet L₁ L₂ = meet L₁ L₃ by rw [h13, h0, add_zero]]
    exact meet_mem_right q31
  have hv0 : v ≠ 0 := by
    intro h0; apply h.c123; rw [show meet L₁ L₂ = meet L₂ L₃ by rw [h23, h0, add_zero]]
    exact meet_mem_right q32
  have huv : meet L₂ L₃ - meet L₁ L₃ ≠ 0 := by
    intro h0; apply hK
    have : v = u := by rw [h13, h23] at h0; linear_combination h0
    rw [this]; ring
  have h44 : meet L₂ L₄ - meet L₁ L₄ ≠ 0 := by
    intro h0
    have e1 : (t : ℂ) * v = (s : ℂ) * u := by rw [h14, h24] at h0; linear_combination h0
    have ec : (t : ℂ) * conj v = (s : ℂ) * conj u := by
      have := congrArg conj e1; simpa using this
    apply hs0
    have : (s : ℂ) * (conj v * u - conj u * v) = 0 := by
      linear_combination v * ec - conj v * e1
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hK
  have f1 := foot_eq h.d₁ (meet_mem_left L₁ L₂) (meet_mem_left L₁ L₃)
    (by rw [h13]; simpa using hu0) (miquelPt L₁ L₂ L₃ L₄)
  have f2 := foot_eq h.d₂ (meet_mem_right q21) (meet_mem_left L₂ L₃)
    (by rw [h23]; simpa using hv0) (miquelPt L₁ L₂ L₃ L₄)
  have f3 := foot_eq h.d₃ (meet_mem_right q31) (meet_mem_right q32) huv (miquelPt L₁ L₂ L₃ L₄)
  have f4 := foot_eq h.d₄ (meet_mem_right q41) (meet_mem_right q42) h44 (miquelPt L₁ L₂ L₃ L₄)
  rw [hM, h13, foot_shift0] at f1
  rw [hM, h23, foot_shift0] at f2
  rw [hM, h13, h23, foot_shift] at f3
  rw [hM, h14, h24, foot_shift] at f4
  have hUc : conj u ≠ 0 := by simpa using hu0
  have hVc : conj v ≠ 0 := by simpa using hv0
  have hUV : conj v - conj u ≠ 0 := by
    intro h0; apply hK
    have : conj v = conj u := by linear_combination h0
    have : v = u := by simpa using congrArg conj this
    rw [this]; ring
  have h4 : (t : ℂ) * v - s * u ≠ 0 := by
    intro h0; apply h44; rw [h14, h24]; linear_combination h0
  have h4' : (t : ℂ) * conj v - s * conj u ≠ 0 := by
    intro h0; apply h4; have := congrArg conj h0; simpa using this
  refine ⟨u, v, s, t, ?_, ?_, ?_, ?_, hK, hD, hE⟩ <;> try rw [hM]
  · rw [f1, f2, add_sub_add_left_eq_sub, conj_qM]
    push_cast
    exact simF2 hK hD hE hu0 hUc hv0 hVc
  · rw [f1, f3, add_sub_add_left_eq_sub, conj_qM]
    push_cast
    exact simF3 hK hD hE hu0 hUc (sub_ne_zero.2 (fun h0 => huv (by rw [h13, h23, h0]; ring))) hUV
  · rw [f1, f4, add_sub_add_left_eq_sub, conj_qM, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
    push_cast
    exact simF4 hK hD hE hu0 hUc h4 h4'
  · rw [ortho, ortho, c3, c4, h13, h23, h14, h24]
    ring

/-- **Simson line of the Miquel point**, coordinate form. -/
theorem simson_cr {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    cr (foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁)
        (foot (miquelPt L₁ L₂ L₃ L₄) L₃ - foot (miquelPt L₁ L₂ L₃ L₄) L₁) = 0 ∧
      cr (foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁)
        (foot (miquelPt L₁ L₂ L₃ L₄) L₄ - foot (miquelPt L₁ L₂ L₃ L₄) L₁) = 0 := by
  obtain ⟨u, v, s, t, e2, e3, e4, -, -, -, -⟩ := feet_frame h
  rw [e2, e3, e4, cr_smul, cr_smul, cr_self, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- **Simson line of the Miquel point**: the feet of the perpendiculars from the Miquel point to
the four lines of the complete quadrilateral are collinear. -/
theorem simson {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    Collinear ℝ ({foot (miquelPt L₁ L₂ L₃ L₄) L₁, foot (miquelPt L₁ L₂ L₃ L₄) L₂,
      foot (miquelPt L₁ L₂ L₃ L₄) L₃, foot (miquelPt L₁ L₂ L₃ L₄) L₄} : Set ℂ) := by
  obtain ⟨u, v, s, t, e2, e3, e4, -, -, -, -⟩ := feet_frame h
  rw [collinear_iff_of_mem (p₀ := foot (miquelPt L₁ L₂ L₃ L₄) L₁) (by simp)]
  refine ⟨qW u (conj u) v (conj v) s t, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨-(s - t), by rw [vadd_eq_add, Complex.real_smul, ← e2]; ring⟩
  · exact ⟨-(s - 1), by rw [vadd_eq_add, Complex.real_smul, ← e3]; ring⟩
  · exact ⟨-(t * (s - 1)), by rw [vadd_eq_add, Complex.real_smul, ← e4]; ring⟩

/-- **Steiner's parallel**: the Simson line of the Miquel point is parallel to the line through the
orthocentres `H₄ = ortho T₄` and `H₃ = ortho T₃`. -/
theorem steiner_parallel {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    cr (foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁)
      (ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) -
        ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)) = 0 := by
  obtain ⟨u, v, s, t, e2, -, -, eH, hK, hD, hE⟩ := feet_frame h
  rw [e2, eH]
  apply cr_eq_zero_of
  rw [map_mul, Complex.conj_ofReal, conj_qW]
  simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, conj_qO3, conj_qO4,
    show conj (2 : ℂ) = 2 from map_ofNat _ 2]
  have := par34 hK hD hE
  linear_combination ((-(s - t) : ℝ) : ℂ) * this

end QuadMiquel
