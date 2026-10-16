import QuadMiquel.Basic
import QuadMiquel.Algebra

/-!
# From `GenPos` to the normalised frame

Every vertex of the complete quadrilateral is written as `A₁₂ + (normalised point)`, with
`A₁₃ = A₁₂ + u`, `A₂₃ = A₁₂ + v`, `A₁₄ = A₁₂ + s u`, `A₂₄ = A₁₂ + t v` (`s t` real) and
`A₃₄ = A₁₂ + qA34 u v s t`; all nondegeneracies used by `QuadMiquel.Algebra` follow from `GenPos`.
-/

open Complex ComplexConjugate

namespace QuadMiquel

theorem cr_eq (a b : ℂ) : cr a b = a.re * b.im - a.im * b.re := by
  simp [cr, Complex.mul_im]; ring

theorem cr_anti (a b : ℂ) : cr b a = -cr a b := by
  rw [cr_eq, cr_eq]; ring

theorem cr_smul (a b : ℝ) (x y : ℂ) : cr ((a : ℂ) * x) ((b : ℂ) * y) = a * b * cr x y := by
  simp [cr_eq]; ring

/-- `conj b * a - conj a * b = 2 i · cr b a`. -/
theorem conj_sub_eq_cr (a b : ℂ) : conj b * a - conj a * b = 2 * I * (cr b a : ℂ) := by
  apply Complex.ext <;> simp [cr_eq] <;> ring

theorem cr_self (a : ℂ) : cr a a = 0 := by rw [cr_eq]; ring

theorem cr_add_right (a b c : ℂ) : cr a (b + c) = cr a b + cr a c := by
  simp only [cr_eq, Complex.add_re, Complex.add_im]; ring

theorem cr_sub_right (a b c : ℂ) : cr a (b - c) = cr a b - cr a c := by
  simp only [cr_eq, Complex.sub_re, Complex.sub_im]; ring

theorem cr_real_mul_right (a b : ℂ) (k : ℝ) : cr a ((k : ℂ) * b) = k * cr a b := by
  simp only [cr_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem meet_mem_left (L M : Line) : meet L M ∈ L.carrier := by
  show cr L.d (meet L M - L.p) = 0
  rw [meet, add_sub_cancel_left, cr_real_mul_right, cr_self, mul_zero]

theorem meet_mem_right {L M : Line} (h : cr M.d L.d ≠ 0) : meet L M ∈ M.carrier := by
  show cr M.d (meet L M - M.p) = 0
  rw [meet, show L.p + ((cr M.d (M.p - L.p) / cr M.d L.d : ℝ) : ℂ) * L.d - M.p =
      ((cr M.d (M.p - L.p) / cr M.d L.d : ℝ) : ℂ) * L.d - (M.p - L.p) by ring,
    cr_sub_right, cr_real_mul_right, div_mul_cancel₀ _ h, sub_self]

/-- A vector with zero cross product against a nonzero direction is a real multiple of it. -/
theorem real_mul_of_cr {d w : ℂ} (hd : d ≠ 0) (h : cr d w = 0) : ∃ k : ℝ, w = (k : ℂ) * d := by
  have hN : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
    intro h0
    apply hd
    have h1 : d.re = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have h2 : d.im = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    exact Complex.ext h1 h2
  rw [cr_eq] at h
  refine ⟨(d.re * w.re + d.im * w.im) / (d.re ^ 2 + d.im ^ 2), ?_⟩
  apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> field_simp <;>
    first
    | linear_combination (-d.im) * h
    | linear_combination d.im * h
    | linear_combination d.re * h
    | linear_combination (-d.re) * h

theorem diff_mem {L : Line} (hd : L.d ≠ 0) {x y : ℂ} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    ∃ k : ℝ, y - x = (k : ℂ) * L.d := by
  simp only [Line.carrier, Set.mem_ofPred_eq] at hx hy
  obtain ⟨a, ha⟩ := real_mul_of_cr hd hx
  obtain ⟨b, hb⟩ := real_mul_of_cr hd hy
  exact ⟨b - a, by push_cast; linear_combination hb - ha⟩

/-- Three points on a line: the third is an affine real combination of the first two. -/
theorem on_line {L : Line} (hd : L.d ≠ 0) {x y z : ℂ} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hz : z ∈ L.carrier) (hxy : y - x ≠ 0) : ∃ r : ℝ, z - x = (r : ℂ) * (y - x) := by
  obtain ⟨a, ha⟩ := diff_mem hd hx hy
  obtain ⟨b, hb⟩ := diff_mem hd hx hz
  have ha0 : (a : ℂ) ≠ 0 := by intro h0; apply hxy; rw [ha, h0, zero_mul]
  refine ⟨b / a, ?_⟩
  rw [ha, hb]; push_cast; field_simp

theorem not_mem_ne {L : Line} {x y : ℂ} (hx : x ∉ L.carrier) (hy : y ∈ L.carrier) : y - x ≠ 0 := by
  intro h; apply hx; rwa [show x = y by linear_combination -h]

theorem cross_of_real {x y z : ℂ} {r : ℝ} (hr : z - x = (r : ℂ) * (y - x)) :
    (conj y - conj x) * (z - x) = (y - x) * (conj z - conj x) := by
  have hc : conj z - conj x = (r : ℂ) * (conj y - conj x) := by
    have := congrArg conj hr; simpa using this
  rw [hr, hc]; ring

/-- The normalised frame, for six points with the incidences of a complete quadrilateral. -/
theorem frame_pts {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) {a b c d e f : ℂ}
    (a1 : a ∈ L₁.carrier) (a2 : a ∈ L₂.carrier) (b1 : b ∈ L₁.carrier) (b3 : b ∈ L₃.carrier)
    (c1 : c ∈ L₁.carrier) (c4 : c ∈ L₄.carrier) (d2 : d ∈ L₂.carrier) (d3 : d ∈ L₃.carrier)
    (e2 : e ∈ L₂.carrier) (e4 : e ∈ L₄.carrier) (f3 : f ∈ L₃.carrier) (f4 : f ∈ L₄.carrier)
    (na3 : a ∉ L₃.carrier) (na4 : a ∉ L₄.carrier) (nb4 : b ∉ L₄.carrier) (nd4 : d ∉ L₄.carrier) :
    ∃ (u v : ℂ) (s t : ℝ),
      b = a + u ∧ d = a + v ∧ c = a + (s : ℂ) * u ∧ e = a + (t : ℂ) * v ∧
      f = a + qA34 u v s t ∧
      conj v * u - conj u * v ≠ 0 ∧ (s : ℂ) ≠ 0 ∧ (s : ℂ) - 1 ≠ 0 ∧ (t : ℂ) ≠ 0 ∧
      (t : ℂ) - 1 ≠ 0 ∧ (t : ℂ) - s ≠ 0 := by
  have q21 : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  have hu0 : b - a ≠ 0 := not_mem_ne na3 b3
  have hv0 : d - a ≠ 0 := not_mem_ne na3 d3
  obtain ⟨s, hs⟩ := on_line h.d₁ a1 b1 c1 hu0
  obtain ⟨t, ht⟩ := on_line h.d₂ a2 d2 e2 hv0
  obtain ⟨k₁, hk₁⟩ := diff_mem h.d₁ a1 b1
  obtain ⟨k₂, hk₂⟩ := diff_mem h.d₂ a2 d2
  have hK : conj (d - a) * (b - a) - conj (b - a) * (d - a) ≠ 0 := by
    have hk₁0 : k₁ ≠ 0 := by intro h0; apply hu0; rw [hk₁, h0]; simp
    have hk₂0 : k₂ ≠ 0 := by intro h0; apply hv0; rw [hk₂, h0]; simp
    rw [conj_sub_eq_cr, hk₁, hk₂, cr_smul]
    simp [hk₁0, hk₂0, q21, Complex.I_ne_zero]
  have hs0 : (s : ℂ) ≠ 0 := by
    intro h0; apply not_mem_ne na4 c4; rw [hs, h0, zero_mul]
  have hs1 : (s : ℂ) - 1 ≠ 0 := by
    intro h0
    apply not_mem_ne nb4 c4
    linear_combination hs + (b - a) * h0
  have ht0 : (t : ℂ) ≠ 0 := by
    intro h0; apply not_mem_ne na4 e4; rw [ht, h0, zero_mul]
  have ht1 : (t : ℂ) - 1 ≠ 0 := by
    intro h0
    apply not_mem_ne nd4 e4
    linear_combination ht + (d - a) * h0
  have huv : d - b ≠ 0 := by
    intro h0
    apply hK
    rw [show d = b by linear_combination h0]; ring
  have hce : e - c ≠ 0 := by
    intro h0
    have e1 : (t : ℂ) * (d - a) = (s : ℂ) * (b - a) := by linear_combination -ht + hs + h0
    have ec : (t : ℂ) * conj (d - a) = (s : ℂ) * conj (b - a) := by
      have := congrArg conj e1; simpa using this
    apply hs0
    have : (s : ℂ) * (conj (d - a) * (b - a) - conj (b - a) * (d - a)) = 0 := by
      linear_combination (d - a) * ec - conj (d - a) * e1
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hK
  obtain ⟨r₁, hr₁⟩ := on_line h.d₃ b3 d3 f3 huv
  obtain ⟨r₂, hr₂⟩ := on_line h.d₄ c4 e4 f4 hce
  have cr1 : conj f - conj b = (r₁ : ℂ) * (conj d - conj b) := by
    have := congrArg conj hr₁; simpa using this
  have cr2 : conj f - conj c = (r₂ : ℂ) * (conj e - conj c) := by
    have := congrArg conj hr₂; simpa using this
  have cs : conj c - conj a = (s : ℂ) * (conj b - conj a) := by
    have := congrArg conj hs; simpa using this
  have ct : conj e - conj a = (t : ℂ) * (conj d - conj a) := by
    have := congrArg conj ht; simpa using this
  have x1 := cross_of_real hr₁
  have x2 := cross_of_real hr₂
  have hcc : conj c = conj a + (s : ℂ) * (conj b - conj a) := by linear_combination cs
  have hec : conj e = conj a + (t : ℂ) * (conj d - conj a) := by linear_combination ct
  have hc : c = a + (s : ℂ) * (b - a) := by linear_combination hs
  have he : e = a + (t : ℂ) * (d - a) := by linear_combination ht
  rw [hcc, hec, hc, he] at x2
  obtain ⟨hts, hzq⟩ := solve_A34 (u := b - a) (v := d - a) (U := conj (b - a)) (V := conj (d - a))
    (s := (s : ℂ)) (t := (t : ℂ)) (z := f - a) (Z := conj (f - a)) hK hs0 hs1
    (by intro h0; apply huv; linear_combination -h0)
    (by simp only [map_sub]; linear_combination x1)
    (by simp only [map_sub]; linear_combination x2)
  refine ⟨b - a, d - a, s, t, by ring, by ring, by linear_combination hs, by linear_combination ht,
    by linear_combination hzq, hK, hs0, hs1, ht0, ht1, hts⟩

/-- The normalised frame of a complete quadrilateral in general position. -/
theorem frame {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ∃ (u v : ℂ) (s t : ℝ),
      meet L₁ L₃ = meet L₁ L₂ + u ∧ meet L₂ L₃ = meet L₁ L₂ + v ∧
      meet L₁ L₄ = meet L₁ L₂ + (s : ℂ) * u ∧ meet L₂ L₄ = meet L₁ L₂ + (t : ℂ) * v ∧
      meet L₃ L₄ = meet L₁ L₂ + qA34 u v s t ∧
      conj v * u - conj u * v ≠ 0 ∧ (s : ℂ) ≠ 0 ∧ (s : ℂ) - 1 ≠ 0 ∧ (t : ℂ) ≠ 0 ∧
      (t : ℂ) - 1 ≠ 0 ∧ (t : ℂ) - s ≠ 0 := by
  have q21 : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  have q31 : cr L₃.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p13
  have q41 : cr L₄.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p14
  have q32 : cr L₃.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p23
  have q42 : cr L₄.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p24
  have q43 : cr L₄.d L₃.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p34
  exact frame_pts h (meet_mem_left _ _) (meet_mem_right q21) (meet_mem_left _ _)
    (meet_mem_right q31) (meet_mem_left _ _) (meet_mem_right q41) (meet_mem_left _ _)
    (meet_mem_right q32) (meet_mem_left _ _) (meet_mem_right q42) (meet_mem_left _ _)
    (meet_mem_right q43) h.c123 h.c124 h.c134 h.c234

end QuadMiquel
