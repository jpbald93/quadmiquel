import QuadMiquel.Simson

/-!
# Bridges from the local definitions to Mathlib's notions

`Line.carrier` is a Mathlib affine line, `meet` is the intersection point, `circ` and `ortho` are
Mathlib's circumcentre and orthocentre, `foot` is Mathlib's orthogonal projection. Under `GenPos`
the four triangles are nondegenerate and the six vertices are distinct. The Miquel point is the
second intersection of the circumcircles of `T₄` and `T₃`, and the unique point on all four
circumcircles; the four feet are pairwise distinct, and Steiner's parallel holds as an
`AffineSubspace.Parallel` statement when the two orthocentres differ.
-/

open Complex ComplexConjugate

namespace QuadMiquel

theorem mem_line_iff {p d : ℂ} (hd : d ≠ 0) (z : ℂ) :
    z ∈ (line[ℝ, p, p + d] : Set ℂ) ↔ cr d (z - p) = 0 := by
  rw [SetLike.mem_coe, show z = (z - p) +ᵥ p by rw [vadd_eq_add, sub_add_cancel],
    vadd_left_mem_affineSpan_pair, vadd_eq_add, add_sub_cancel_right]
  simp only [vsub_eq_sub, add_sub_cancel_left, Complex.real_smul]
  constructor
  · rintro ⟨r, hr⟩; rw [← hr, cr_real_mul_right, cr_self, mul_zero]
  · intro h; obtain ⟨k, hk⟩ := real_mul_of_cr hd h; exact ⟨k, hk.symm⟩

/-- **B1.** The carrier of a line is Mathlib's affine line through `p` and `p + d`. -/
theorem carrier_eq_line (L : Line) (hd : L.d ≠ 0) :
    L.carrier = (line[ℝ, L.p, L.p + L.d] : Set ℂ) := by
  ext z; rw [mem_line_iff hd]; rfl

theorem cr_zero_right (a : ℂ) : cr a 0 = 0 := by simp [cr]

/-- **B2.** `meet L M` is the unique common point of two non-parallel lines. -/
theorem meet_eq_iff {L M : Line} (h : cr M.d L.d ≠ 0) (z : ℂ) :
    (z ∈ L.carrier ∧ z ∈ M.carrier) ↔ z = meet L M := by
  constructor
  · rintro ⟨hL, hM⟩
    have hd : L.d ≠ 0 := by rintro h0; apply h; rw [h0, cr_zero_right]
    obtain ⟨k, hk⟩ := real_mul_of_cr hd hL
    have hM' : cr M.d (z - M.p) = 0 := hM
    rw [show z - M.p = (k : ℂ) * L.d - (M.p - L.p) by linear_combination hk, cr_sub_right,
      cr_real_mul_right, sub_eq_zero] at hM'
    rw [meet, show z = L.p + (k : ℂ) * L.d by linear_combination hk, eq_div_iff h |>.2 hM']
  · rintro rfl; exact ⟨meet_mem_left L M, meet_mem_right h⟩

/-! ### Circumcentre and orthocentre -/

theorem collinear_of_cr {a b c : ℂ} (h : cr (b - a) (c - a) = 0) :
    Collinear ℝ ({a, b, c} : Set ℂ) := by
  by_cases hb : b - a = 0
  · rw [show b = a by linear_combination hb, Set.insert_eq_of_mem (Set.mem_insert _ _)]
    exact collinear_pair ℝ a c
  obtain ⟨k, hk⟩ := real_mul_of_cr hb h
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨k, by rw [vadd_eq_add, Complex.real_smul, ← hk]; ring⟩

theorem circ_den_ne {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    conj (b - a) * (c - a) - (b - a) * conj (c - a) ≠ 0 := by
  intro h0
  apply h
  apply collinear_of_cr
  apply cr_eq_zero_of
  linear_combination h0

theorem conj_circC (a b c : ℂ) :
    conj (circC a (conj a) b (conj b) c (conj c)) = circC (conj a) a (conj b) b (conj c) c := by
  simp [circC, map_div₀]

/-- The vertices of a nondegenerate triangle are equidistant from `circ`. -/
theorem circ_dist {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    dist b (circ a b c) = dist a (circ a b c) ∧ dist c (circ a b c) = dist a (circ a b c) := by
  have hD := circ_den_ne h
  have hD' : (b - a) * conj (c - a) - conj (b - a) * (c - a) ≠ 0 := by
    intro h0; apply hD; linear_combination -h0
  obtain ⟨e1, e2⟩ := circC_spec (a := a) (A := conj a) (b := b) (B := conj b) (c := c) (C := conj c)
    (by simpa [map_sub] using hD) (by simpa [map_sub] using hD')
  rw [← conj_circC, ← circ_eq_circC] at e1 e2
  constructor <;> apply dist_eq_of_mul_conj <;> simp only [map_sub]
  · exact e1
  · exact e2

theorem not_collinear_iff_affineIndependent {a b c : ℂ} :
    ¬ Collinear ℝ ({a, b, c} : Set ℂ) ↔ AffineIndependent ℝ ![a, b, c] :=
  affineIndependent_iff_not_collinear_set.symm

/-- **B3.** `circ` is Mathlib's circumcentre. -/
theorem circ_eq_circumcenter {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    circ a b c =
      (⟨![a, b, c], affineIndependent_iff_not_collinear_set.2 h⟩ : Affine.Triangle ℝ ℂ).circumcenter := by
  set T : Affine.Triangle ℝ ℂ := ⟨![a, b, c], affineIndependent_iff_not_collinear_set.2 h⟩
  have htop : affineSpan ℝ (Set.range T.points) = ⊤ := by
    rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one, Complex.finrank_real_complex]
    simp
  obtain ⟨e1, e2⟩ := circ_dist h
  refine T.eq_circumcenter_of_dist_eq (by rw [htop]; trivial) (r := dist a (circ a b c)) ?_
  intro i
  fin_cases i
  · rfl
  · exact e1
  · exact e2

theorem centroid_triangle (a b c : ℂ) (hT : AffineIndependent ℝ ![a, b, c]) :
    (Finset.univ : Finset (Fin 3)).centroid ℝ (⟨![a, b, c], hT⟩ : Affine.Triangle ℝ ℂ).points =
      (a + b + c) / 3 := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_card_ne_zero _ _ (by simp))]
  simp [Fin.sum_univ_three, Finset.centroidWeights_apply, Complex.real_smul]
  ring

/-- **B4.** `ortho` is Mathlib's orthocentre. -/
theorem ortho_eq_orthocenter {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    ortho a b c = Affine.Triangle.orthocenter
      (⟨![a, b, c], affineIndependent_iff_not_collinear_set.2 h⟩ : Affine.Triangle ℝ ℂ) := by
  rw [Affine.Triangle.orthocenter_eq_smul_vsub_vadd_circumcenter, centroid_triangle,
    ← circ_eq_circumcenter h, ortho, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
  push_cast
  ring

/-! ### Feet of perpendiculars -/

/-- **B5.** `foot` is Mathlib's orthogonal projection onto the line. -/
theorem foot_eq_orthogonalProjection (z : ℂ) (L : Line) (hd : L.d ≠ 0) :
    foot z L = (EuclideanGeometry.orthogonalProjection (line[ℝ, L.p, L.p + L.d]) z : ℂ) := by
  have hN : Complex.normSq L.d ≠ 0 := (Complex.normSq_pos.2 hd).ne'
  have hmem : foot z L ∈ (line[ℝ, L.p, L.p + L.d] : Set ℂ) := by
    rw [mem_line_iff hd, foot, add_sub_cancel_left, cr_real_mul_right, cr_self, mul_zero]
  have horth : foot z L ∈ AffineSubspace.mk' z (line[ℝ, L.p, L.p + L.d]).directionᗮ := by
    rw [AffineSubspace.mem_mk', direction_affineSpan, vectorSpan_pair,
      Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner, vsub_eq_sub, vsub_eq_sub]
    have hk : ((conj L.d * (z - L.p)).re / Complex.normSq L.d) * Complex.normSq L.d =
        (conj L.d * (z - L.p)).re := div_mul_cancel₀ _ hN
    unfold foot
    generalize ((conj L.d * (z - L.p)).re / Complex.normSq L.d) = k at hk ⊢
    simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply, Complex.mul_im] at hk ⊢
    linear_combination (-1 : ℝ) * hk
  have := EuclideanGeometry.inter_eq_singleton_orthogonalProjection
    (s := line[ℝ, L.p, L.p + L.d]) z
  have hin : foot z L ∈ ((line[ℝ, L.p, L.p + L.d] : Set ℂ) ∩
      AffineSubspace.mk' z (line[ℝ, L.p, L.p + L.d]).directionᗮ) := ⟨hmem, horth⟩
  rw [this] at hin
  exact hin


/-! ### General position: nondegenerate triangles, distinct vertices -/

theorem cr_real_mul_left (a b : ℂ) (k : ℝ) : cr ((k : ℂ) * a) b = k * cr a b := by
  simp only [cr_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem cr_of_collinear {a b c : ℂ} (h : Collinear ℝ ({a, b, c} : Set ℂ)) (hab : a ≠ b) :
    cr (b - a) (c - a) = 0 := by
  have hc : c ∈ line[ℝ, a, b] := h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  have hc' : c ∈ (line[ℝ, a, a + (b - a)] : Set ℂ) := by rw [add_sub_cancel]; exact hc
  exact (mem_line_iff (sub_ne_zero.2 hab.symm) c).1 hc'

/-- If `a ≠ b` lie on `L` and `a b c` are collinear, then `c` lies on `L`. -/
theorem mem_of_collinear {L : Line} (hd : L.d ≠ 0) {a b c : ℂ} (h : Collinear ℝ ({a, b, c} : Set ℂ))
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hab : a ≠ b) : c ∈ L.carrier := by
  have h0 := cr_of_collinear h hab
  obtain ⟨k, hk⟩ := diff_mem hd ha hb
  have hk0 : k ≠ 0 := by
    rintro rfl; apply hab
    have : b - a = 0 := by rw [hk]; simp
    linear_combination -this
  rw [hk, cr_real_mul_left] at h0
  have h1 : cr L.d (c - a) = 0 := (mul_eq_zero.1 h0).resolve_left hk0
  have ha' : cr L.d (a - L.p) = 0 := ha
  show cr L.d (c - L.p) = 0
  rw [show c - L.p = (c - a) + (a - L.p) by ring, cr_add_right, h1, ha', add_zero]

theorem no123 {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) {P : ℂ} (h1 : P ∈ L₁.carrier)
    (h2 : P ∈ L₂.carrier) (h3 : P ∈ L₃.carrier) : False := by
  have q : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  apply h.c123; rw [← (meet_eq_iff q P).1 ⟨h1, h2⟩]; exact h3

theorem no124 {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) {P : ℂ} (h1 : P ∈ L₁.carrier)
    (h2 : P ∈ L₂.carrier) (h4 : P ∈ L₄.carrier) : False := by
  have q : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  apply h.c124; rw [← (meet_eq_iff q P).1 ⟨h1, h2⟩]; exact h4

theorem no134 {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) {P : ℂ} (h1 : P ∈ L₁.carrier)
    (h3 : P ∈ L₃.carrier) (h4 : P ∈ L₄.carrier) : False := by
  have q : cr L₃.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p13
  apply h.c134; rw [← (meet_eq_iff q P).1 ⟨h1, h3⟩]; exact h4

theorem no234 {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) {P : ℂ} (h2 : P ∈ L₂.carrier)
    (h3 : P ∈ L₃.carrier) (h4 : P ∈ L₄.carrier) : False := by
  have q : cr L₃.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p23
  apply h.c234; rw [← (meet_eq_iff q P).1 ⟨h2, h3⟩]; exact h4

/-- **B6 (vertices).** The six vertices of a complete quadrilateral in general position are
pairwise distinct. -/
theorem genPos_vertices_ne {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    meet L₁ L₂ ≠ meet L₁ L₃ ∧ meet L₁ L₂ ≠ meet L₁ L₄ ∧ meet L₁ L₂ ≠ meet L₂ L₃ ∧
    meet L₁ L₂ ≠ meet L₂ L₄ ∧ meet L₁ L₂ ≠ meet L₃ L₄ ∧
    meet L₁ L₃ ≠ meet L₁ L₄ ∧ meet L₁ L₃ ≠ meet L₂ L₃ ∧ meet L₁ L₃ ≠ meet L₂ L₄ ∧
    meet L₁ L₃ ≠ meet L₃ L₄ ∧
    meet L₁ L₄ ≠ meet L₂ L₃ ∧ meet L₁ L₄ ≠ meet L₂ L₄ ∧ meet L₁ L₄ ≠ meet L₃ L₄ ∧
    meet L₂ L₃ ≠ meet L₂ L₄ ∧ meet L₂ L₃ ≠ meet L₃ L₄ ∧ meet L₂ L₄ ≠ meet L₃ L₄ := by
  have q21 : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  have q31 : cr L₃.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p13
  have q41 : cr L₄.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p14
  have q32 : cr L₃.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p23
  have q42 : cr L₄.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p24
  have q43 : cr L₄.d L₃.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p34
  have a1 := meet_mem_left L₁ L₂; have a2 := meet_mem_right q21
  have b1 := meet_mem_left L₁ L₃; have b3 := meet_mem_right q31
  have c1 := meet_mem_left L₁ L₄; have c4 := meet_mem_right q41
  have d2 := meet_mem_left L₂ L₃; have d3 := meet_mem_right q32
  have e2 := meet_mem_left L₂ L₄; have e4 := meet_mem_right q42
  have f3 := meet_mem_left L₃ L₄; have f4 := meet_mem_right q43
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
    fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
    fun e => ?_⟩
  · exact no123 h a1 a2 (by rw [e]; exact b3)
  · exact no124 h a1 a2 (by rw [e]; exact c4)
  · exact no123 h a1 a2 (by rw [e]; exact d3)
  · exact no124 h a1 a2 (by rw [e]; exact e4)
  · exact no123 h a1 a2 (by rw [e]; exact f3)
  · exact no134 h b1 b3 (by rw [e]; exact c4)
  · exact no123 h b1 (by rw [e]; exact d2) b3
  · exact no124 h b1 (by rw [e]; exact e2) (by rw [e]; exact e4)
  · exact no134 h b1 b3 (by rw [e]; exact f4)
  · exact no124 h c1 (by rw [e]; exact d2) c4
  · exact no124 h c1 (by rw [e]; exact e2) c4
  · exact no134 h c1 (by rw [e]; exact f3) c4
  · exact no234 h d2 d3 (by rw [e]; exact e4)
  · exact no234 h d2 d3 (by rw [e]; exact f4)
  · exact no234 h e2 (by rw [e]; exact f3) e4

/-- **B6 (triangles).** The four triangles `T₄ T₃ T₂ T₁` are nondegenerate, so `B3`/`B4` apply. -/
theorem genPos_triangles {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ¬ Collinear ℝ ({meet L₁ L₂, meet L₁ L₃, meet L₂ L₃} : Set ℂ) ∧
    ¬ Collinear ℝ ({meet L₁ L₂, meet L₁ L₄, meet L₂ L₄} : Set ℂ) ∧
    ¬ Collinear ℝ ({meet L₁ L₃, meet L₁ L₄, meet L₃ L₄} : Set ℂ) ∧
    ¬ Collinear ℝ ({meet L₂ L₃, meet L₂ L₄, meet L₃ L₄} : Set ℂ) := by
  have q21 : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  have q31 : cr L₃.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p13
  have q41 : cr L₄.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p14
  have q32 : cr L₃.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p23
  have q42 : cr L₄.d L₂.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p24
  have q43 : cr L₄.d L₃.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p34
  obtain ⟨n1, n2, -, -, -, n6, -, -, -, -, -, -, n13, -, -⟩ := genPos_vertices_ne h
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · exact no123 h (mem_of_collinear h.d₁ hc (meet_mem_left _ _) (meet_mem_left _ _) n1)
      (meet_mem_left _ _) (meet_mem_right q32)
  · exact no124 h (mem_of_collinear h.d₁ hc (meet_mem_left _ _) (meet_mem_left _ _) n2)
      (meet_mem_left _ _) (meet_mem_right q42)
  · exact no134 h (mem_of_collinear h.d₁ hc (meet_mem_left _ _) (meet_mem_left _ _) n6)
      (meet_mem_left _ _) (meet_mem_right q43)
  · exact no234 h (mem_of_collinear h.d₂ hc (meet_mem_left _ _) (meet_mem_left _ _) n13)
      (meet_mem_left _ _) (meet_mem_right q43)

/-! ### The Miquel point -/

section alg
variable {u U v V s t : ℂ}

theorem ne_of_mul_eq {x D y : ℂ} (h : x * D = y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl; rw [zero_mul] at h; exact hy h.symm

theorem qM_sub_u (hD : s * u - t * v - u + v ≠ 0) :
    (qM u v s t - u) * (s * u - t * v - u + v) = -u * (s - 1) * (u - v) := by
  unfold qM; rw [sub_mul, div_mul_cancel₀ _ hD]; ring

theorem qM_sub_v (hD : s * u - t * v - u + v ≠ 0) :
    (qM u v s t - v) * (s * u - t * v - u + v) = -v * (t - 1) * (u - v) := by
  unfold qM; rw [sub_mul, div_mul_cancel₀ _ hD]; ring

theorem qM_sub_su (hD : s * u - t * v - u + v ≠ 0) :
    (qM u v s t - s * u) * (s * u - t * v - u + v) = -u * (s - 1) * (s * u - t * v) := by
  unfold qM; rw [sub_mul, div_mul_cancel₀ _ hD]; ring

theorem qM_sub_tv (hD : s * u - t * v - u + v ≠ 0) :
    (qM u v s t - t * v) * (s * u - t * v - u + v) = -v * (t - 1) * (s * u - t * v) := by
  unfold qM; rw [sub_mul, div_mul_cancel₀ _ hD]; ring

theorem qM_mul (hD : s * u - t * v - u + v ≠ 0) :
    qM u v s t * (s * u - t * v - u + v) = u * v * (s - t) := by
  unfold qM; exact div_mul_cancel₀ _ hD

theorem qM_sub_A34 (hD : s * u - t * v - u + v ≠ 0) (hst : t - s ≠ 0) :
    (qM u v s t - qA34 u v s t) * ((t - s) * (s * u - t * v - u + v)) =
      -((s - 1) * (t - 1) * (u - v) * (s * u - t * v)) := by
  have e1 := qM_mul (t := t) hD
  have e2 : qA34 u v s t * (t - s) = s * t * u - s * t * v - s * u + t * v := by
    unfold qA34; exact div_mul_cancel₀ _ hst
  linear_combination (t - s) * e1 - (s * u - t * v - u + v) * e2

theorem qO1_swap (hK : V * u - U * v ≠ 0) (hst : s - t ≠ 0) : qO1 U u V v s t =
    -(V * (u * s * t * U - u * s * t * V - u * s * U + u * t * V + v * s * U - v * t ^ 2 * U
      + v * t ^ 2 * V - v * t * V)) / ((s - t) * (V * u - U * v)) := by
  have hK' := neg_K hK
  unfold qO1; rw [div_eq_div_iff (mul_ne_zero hst hK') (mul_ne_zero hst hK)]; ring

theorem qO2_swap (hK : V * u - U * v ≠ 0) (hst : s - t ≠ 0) : qO2 U u V v s t =
    -(U * (u * s ^ 2 * U - u * s ^ 2 * V - u * s * U + u * t * V - v * s * t * U + v * s * t * V
      + v * s * U - v * t * V)) / ((s - t) * (V * u - U * v)) := by
  have hK' := neg_K hK
  unfold qO2; rw [div_eq_div_iff (mul_ne_zero hst hK') (mul_ne_zero hst hK)]; ring

theorem qO3_swap (hK : V * u - U * v ≠ 0) : qO3 U u V v s t = U * V * (u * s - v * t) / (V * u - U * v) := by
  have hK' := neg_K hK
  unfold qO3; rw [div_eq_div_iff hK' hK]; ring

theorem qO4_swap (hK : V * u - U * v ≠ 0) : qO4 U u V v = U * V * (u - v) / (V * u - U * v) := by
  have hK' := neg_K hK
  unfold qO4; rw [div_eq_div_iff hK' hK]; ring

theorem cross_O34 (hK : V * u - U * v ≠ 0) :
    ((qO3 U u V v s t - qO4 U u V v) * (0 - qO4 u U v V) -
      (qO3 u U v V s t - qO4 u U v V) * (0 - qO4 U u V v)) * (V * u - U * v) =
      -(U * V * u * v * (s - t)) := by
  rw [qO3_swap hK, qO4_swap hK]
  unfold qO3 qO4; field_simp; ring

theorem power_T1 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) :
    (v - qO1 u U v V s t) * (V - qO1 U u V v s t) - (0 - qO1 u U v V s t) * (0 - qO1 U u V v s t) =
      -(V * t * v) := by
  have hst' : s - t ≠ 0 := fun h0 => hst (by linear_combination -h0)
  have hd : (s - t) * (V * u - U * v) ≠ 0 := mul_ne_zero hst' hK
  have e1 : qO1 u U v V s t * ((s - t) * (V * u - U * v)) =
      v * (U * s * t * u - U * s * t * v - U * s * u + U * t * v + V * s * u - V * t ^ 2 * u
      + V * t ^ 2 * v - V * t * v) := by
    unfold qO1; exact div_mul_cancel₀ _ hd
  have e2 : qO1 U u V v s t * ((s - t) * (V * u - U * v)) =
      -(V * (u * s * t * U - u * s * t * V - u * s * U + u * t * V + v * s * U - v * t ^ 2 * U
      + v * t ^ 2 * V - v * t * V)) := by
    rw [qO1_swap hK hst']; exact div_mul_cancel₀ _ hd
  apply mul_right_cancel₀ hd
  linear_combination (-V) * e1 - v * e2

theorem power_T2 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) :
    (u - qO2 u U v V s t) * (U - qO2 U u V v s t) - (0 - qO2 u U v V s t) * (0 - qO2 U u V v s t) =
      -(U * s * u) := by
  have hst' : s - t ≠ 0 := fun h0 => hst (by linear_combination -h0)
  have hd : (s - t) * (V * u - U * v) ≠ 0 := mul_ne_zero hst' hK
  have e1 : qO2 u U v V s t * ((s - t) * (V * u - U * v)) =
      u * (U * s ^ 2 * u - U * s ^ 2 * v - U * s * u + U * t * v - V * s * t * u + V * s * t * v
      + V * s * u - V * t * v) := by
    unfold qO2; exact div_mul_cancel₀ _ hd
  have e2 : qO2 U u V v s t * ((s - t) * (V * u - U * v)) =
      -(U * (u * s ^ 2 * U - u * s ^ 2 * V - u * s * U + u * t * V - v * s * t * U + v * s * t * V
      + v * s * U - v * t * V)) := by
    rw [qO2_swap hK hst']; exact div_mul_cancel₀ _ hd
  apply mul_right_cancel₀ hd
  linear_combination (-U) * e1 - u * e2

end alg

theorem mul_conj_of_dist_eq {p q c : ℂ} (h : dist p c = dist q c) :
    (p - c) * conj (p - c) = (q - c) * conj (q - c) := by
  rw [Complex.dist_eq, Complex.dist_eq] at h
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

/-- The Miquel point is none of the six vertices. -/
theorem miquelPt_ne_vertices {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    miquelPt L₁ L₂ L₃ L₄ ≠ meet L₁ L₂ ∧ miquelPt L₁ L₂ L₃ L₄ ≠ meet L₁ L₃ ∧
    miquelPt L₁ L₂ L₃ L₄ ≠ meet L₁ L₄ ∧ miquelPt L₁ L₂ L₃ L₄ ≠ meet L₂ L₃ ∧
    miquelPt L₁ L₂ L₃ L₄ ≠ meet L₂ L₄ ∧ miquelPt L₁ L₂ L₃ L₄ ≠ meet L₃ L₄ := by
  obtain ⟨n1, -, n3, -, -, -, n7, -, -, -, n11, -, -, -, -⟩ := genPos_vertices_ne h
  obtain ⟨u, v, s, t, h13, h23, h14, h24, h34, hM, -, -, -, -, hK, hs0, hs1, ht0, ht1, hts,
    hD, -⟩ := circ_frame h
  have hu0 : u ≠ 0 := fun h0 => n1 (by rw [h13, h0, add_zero])
  have hv0 : v ≠ 0 := fun h0 => n3 (by rw [h23, h0, add_zero])
  have huv : u - v ≠ 0 := fun h0 => n7 (by rw [h13, h23]; linear_combination h0)
  have hsv : (s : ℂ) * u - t * v ≠ 0 := fun h0 => n11 (by rw [h14, h24]; linear_combination h0)
  have hst : (s : ℂ) - t ≠ 0 := fun h0 => hts (by linear_combination -h0)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    rw [hM] at e
  · have h0 : qM u v s t = 0 := by linear_combination e
    have := qM_mul (t := (t : ℂ)) hD
    rw [h0, zero_mul] at this
    exact mul_ne_zero (mul_ne_zero hu0 hv0) hst this.symm
  · rw [h13] at e
    exact ne_of_mul_eq (qM_sub_u hD) (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hu0) hs1) huv)
      (by linear_combination e)
  · rw [h14] at e
    exact ne_of_mul_eq (qM_sub_su hD) (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hu0) hs1) hsv)
      (by linear_combination e)
  · rw [h23] at e
    exact ne_of_mul_eq (qM_sub_v hD) (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hv0) ht1) huv)
      (by linear_combination e)
  · rw [h24] at e
    exact ne_of_mul_eq (qM_sub_tv hD) (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hv0) ht1) hsv)
      (by linear_combination e)
  · rw [h34] at e
    exact ne_of_mul_eq (qM_sub_A34 hD hts)
      (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 ht1) huv) hsv))
      (by linear_combination e)

/-- `A₁₂` lies on neither of the circumcircles of `T₁`, `T₂`. -/
theorem A12_not_on_circ {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    dist (meet L₁ L₂) (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄)) ≠
        dist (meet L₂ L₃) (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄)) ∧
      dist (meet L₁ L₂) (circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄)) ≠
        dist (meet L₁ L₃) (circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄)) := by
  obtain ⟨n1, -, n3, -⟩ := genPos_vertices_ne h
  obtain ⟨u, v, s, t, h13, h23, -, -, -, -, c1, c2, -, -, hK, hs0, -, ht0, -, hts, -, -⟩ :=
    circ_frame h
  have hu0 : u ≠ 0 := fun h0 => n1 (by rw [h13, h0, add_zero])
  have hv0 : v ≠ 0 := fun h0 => n3 (by rw [h23, h0, add_zero])
  constructor
  · intro e
    have e' := mul_conj_of_dist_eq e
    rw [c1, h23] at e'
    simp only [add_sub_add_left_eq_sub, show ∀ a b : ℂ, a - (a + b) = 0 - b from
      fun a b => by ring, map_sub, map_zero, conj_qO1] at e'
    have := power_T1 (U := conj u) (V := conj v) (s := (s : ℂ)) (t := (t : ℂ)) hK hts
    rw [← e', sub_self] at this
    exact mul_ne_zero (mul_ne_zero (by simpa using hv0) ht0) hv0 (neg_eq_zero.1 this.symm)
  · intro e
    have e' := mul_conj_of_dist_eq e
    rw [c2, h13] at e'
    simp only [add_sub_add_left_eq_sub, show ∀ a b : ℂ, a - (a + b) = 0 - b from
      fun a b => by ring, map_sub, map_zero, conj_qO2] at e'
    have := power_T2 (U := conj u) (V := conj v) (s := (s : ℂ)) (t := (t : ℂ)) hK hts
    rw [← e', sub_self] at this
    exact mul_ne_zero (mul_ne_zero (by simpa using hu0) hs0) hu0 (neg_eq_zero.1 this.symm)

/-- `A₁₂` is not on the line of centres of the circumcircles of `T₄` and `T₃`
(in particular the two centres differ). -/
theorem A12_not_mem_centres {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) ≠ circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) ∧
    meet L₁ L₂ ∉ line[ℝ, circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃),
      circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)] := by
  obtain ⟨n1, -, n3, -⟩ := genPos_vertices_ne h
  obtain ⟨u, v, s, t, h13, h23, -, -, -, -, -, -, c3, c4, hK, -, -, -, -, hts, -, -⟩ :=
    circ_frame h
  have hu0 : u ≠ 0 := fun h0 => n1 (by rw [h13, h0, add_zero])
  have hv0 : v ≠ 0 := fun h0 => n3 (by rw [h23, h0, add_zero])
  have hst : (s : ℂ) - t ≠ 0 := fun h0 => hts (by linear_combination -h0)
  set O4 := circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)
  set O3 := circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)
  have hX : cr (O3 - O4) (meet L₁ L₂ - O4) ≠ 0 := by
    intro h0
    have e := conj_sub_eq_cr (meet L₁ L₂ - O4) (O3 - O4)
    rw [h0, c3, c4] at e
    simp only [add_sub_add_left_eq_sub, show ∀ a b : ℂ, a - (a + b) = 0 - b from
      fun a b => by ring, map_sub, map_zero, conj_qO3, conj_qO4, Complex.ofReal_zero,
      mul_zero] at e
    have := cross_O34 (u := u) (U := conj u) (v := v) (V := conj v) (s := (s : ℂ)) (t := (t : ℂ)) hK
    rw [show (qO3 (conj u) u (conj v) v s t - qO4 (conj u) u (conj v) v) *
        (0 - qO4 u (conj u) v (conj v)) - (qO3 u (conj u) v (conj v) s t -
        qO4 u (conj u) v (conj v)) * (0 - qO4 (conj u) u (conj v) v) = 0 by
      linear_combination e, zero_mul] at this
    have hU : conj u ≠ 0 := by simpa using hu0
    have hV : conj v ≠ 0 := by simpa using hv0
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hU hV) hu0) hv0) hst)
      this.symm
  have hO : O3 - O4 ≠ 0 := by intro h0; apply hX; rw [h0]; simp [cr]
  refine ⟨fun e => hO (by rw [e, sub_self]), fun hm => hX ?_⟩
  have hm' : meet L₁ L₂ ∈ (line[ℝ, O4, O4 + (O3 - O4)] : Set ℂ) := by
    rw [add_sub_cancel]; exact hm
  exact (mem_line_iff hO _).1 hm'

/-- **M1.** The Miquel point is the second intersection of the circumcircles of `T₄` and `T₃`
(besides their common vertex `A₁₂`): it differs from `A₁₂`, and it is the reflection of `A₁₂` in
the line through the two (distinct) circumcentres. -/
theorem miquelPt_spec {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    miquelPt L₁ L₂ L₃ L₄ ≠ meet L₁ L₂ ∧
    circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) ≠ circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) ∧
    miquelPt L₁ L₂ L₃ L₄ = EuclideanGeometry.reflection
      (line[ℝ, circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃),
        circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)]) (meet L₁ L₂) := by
  obtain ⟨hMA, -⟩ := miquelPt_ne_vertices h
  obtain ⟨hO, hnot⟩ := A12_not_mem_centres h
  obtain ⟨-, -, e3, e4⟩ := miquel_norm h
  refine ⟨hMA, hO, ?_⟩
  set O4 := circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)
  set O3 := circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)
  set S := line[ℝ, O4, O3]
  have r4 := EuclideanGeometry.dist_reflection_eq_of_mem S (left_mem_affineSpan_pair ℝ O4 O3)
    (meet L₁ L₂)
  have r3 := EuclideanGeometry.dist_reflection_eq_of_mem S (right_mem_affineSpan_pair ℝ O4 O3)
    (meet L₁ L₂)
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
      (c₁ := O4) (c₂ := O3) (p₁ := meet L₁ L₂) (p₂ := miquelPt L₁ L₂ L₃ L₄)
      (p := EuclideanGeometry.reflection S (meet L₁ L₂)) (r₁ := dist (meet L₁ L₂) O4)
      (r₂ := dist (meet L₁ L₂) O3) hO hMA.symm rfl (by rw [Complex.dist_eq, Complex.dist_eq]; exact e4)
      (by rw [dist_comm, r4, dist_comm]) rfl (by rw [Complex.dist_eq, Complex.dist_eq]; exact e3)
      (by rw [dist_comm, r3, dist_comm]) with hR | hR
  · exact absurd ((EuclideanGeometry.reflection_eq_self_iff _).1 hR) hnot
  · exact hR.symm

/-- **M1 (uniqueness).** A point on the circumcircles of `T₄`, `T₃` and `T₁` is the Miquel point;
in particular the Miquel point is the unique common point of all four circumcircles. -/
theorem miquelPt_unique {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) {z : ℂ}
    (h4 : z ∈ Metric.sphere (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃))
      (dist (meet L₁ L₂) (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃))))
    (h3 : z ∈ Metric.sphere (circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄))
      (dist (meet L₁ L₂) (circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄))))
    (h1 : z ∈ Metric.sphere (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄))
      (dist (meet L₂ L₃) (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄)))) :
    z = miquelPt L₁ L₂ L₃ L₄ := by
  obtain ⟨hMA, -⟩ := miquelPt_ne_vertices h
  obtain ⟨hO, -⟩ := A12_not_mem_centres h
  obtain ⟨-, -, e3, e4⟩ := miquel_norm h
  obtain ⟨hp1, -⟩ := A12_not_on_circ h
  rw [Metric.mem_sphere] at h4 h3 h1
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
      (c₁ := circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃))
      (c₂ := circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)) (p₁ := meet L₁ L₂)
      (p₂ := miquelPt L₁ L₂ L₃ L₄) (p := z) hO hMA.symm rfl
      (by rw [Complex.dist_eq, Complex.dist_eq]; exact e4) h4 rfl
      (by rw [Complex.dist_eq, Complex.dist_eq]; exact e3) h3 with hz | hz
  · rw [hz] at h1; exact absurd h1 hp1
  · exact hz

/-! ### Feet of perpendiculars and the Simson line -/

theorem foot_mem (z : ℂ) (L : Line) : foot z L ∈ L.carrier := by
  show cr L.d (foot z L - L.p) = 0
  rw [foot, add_sub_cancel_left, cr_real_mul_right, cr_self, mul_zero]

theorem foot_perp (z : ℂ) (L : Line) (hd : L.d ≠ 0) : (conj L.d * (z - foot z L)).re = 0 := by
  have hN : Complex.normSq L.d ≠ 0 := (Complex.normSq_pos.2 hd).ne'
  have hk : ((conj L.d * (z - L.p)).re / Complex.normSq L.d) * Complex.normSq L.d =
      (conj L.d * (z - L.p)).re := div_mul_cancel₀ _ hN
  unfold foot
  generalize ((conj L.d * (z - L.p)).re / Complex.normSq L.d) = k at hk ⊢
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_apply, Complex.mul_im] at hk ⊢
  linear_combination (-1 : ℝ) * hk

theorem eq_zero_of_perp {a b w : ℂ} (ha : (conj a * w).re = 0) (hb : (conj b * w).re = 0)
    (hab : cr a b ≠ 0) : w = 0 := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at ha hb
  have e1 : w.re * cr a b = 0 := by rw [cr_eq]; linear_combination b.im * ha - a.im * hb
  have e2 : w.im * cr a b = 0 := by rw [cr_eq]; linear_combination -b.re * ha + a.re * hb
  exact Complex.ext ((mul_eq_zero.1 e1).resolve_right hab) ((mul_eq_zero.1 e2).resolve_right hab)

/-- If the feet of `z` on two non-parallel lines coincide, `z` is their intersection point. -/
theorem eq_meet_of_foot_eq {L M : Line} (hL : L.d ≠ 0) (hM : M.d ≠ 0) (h : cr L.d M.d ≠ 0)
    {z : ℂ} (e : foot z L = foot z M) : z = meet L M := by
  have h' : cr M.d L.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h
  have hF : foot z L = meet L M := (meet_eq_iff h' _).1 ⟨foot_mem z L, e ▸ foot_mem z M⟩
  have pL := foot_perp z L hL
  have pM := foot_perp z M hM
  rw [← e] at pM
  have := eq_zero_of_perp pL pM h
  rw [← hF]; linear_combination this

/-- **M3.** The four feet of the perpendiculars from the Miquel point are pairwise distinct
(so the Simson line is determined by any two of them). -/
theorem simson_feet_ne {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    foot (miquelPt L₁ L₂ L₃ L₄) L₁ ≠ foot (miquelPt L₁ L₂ L₃ L₄) L₂ ∧
    foot (miquelPt L₁ L₂ L₃ L₄) L₁ ≠ foot (miquelPt L₁ L₂ L₃ L₄) L₃ ∧
    foot (miquelPt L₁ L₂ L₃ L₄) L₁ ≠ foot (miquelPt L₁ L₂ L₃ L₄) L₄ ∧
    foot (miquelPt L₁ L₂ L₃ L₄) L₂ ≠ foot (miquelPt L₁ L₂ L₃ L₄) L₃ ∧
    foot (miquelPt L₁ L₂ L₃ L₄) L₂ ≠ foot (miquelPt L₁ L₂ L₃ L₄) L₄ ∧
    foot (miquelPt L₁ L₂ L₃ L₄) L₃ ≠ foot (miquelPt L₁ L₂ L₃ L₄) L₄ := by
  obtain ⟨m12, m13, m14, m23, m24, m34⟩ := miquelPt_ne_vertices h
  exact ⟨fun e => m12 (eq_meet_of_foot_eq h.d₁ h.d₂ h.p12 e),
    fun e => m13 (eq_meet_of_foot_eq h.d₁ h.d₃ h.p13 e),
    fun e => m14 (eq_meet_of_foot_eq h.d₁ h.d₄ h.p14 e),
    fun e => m23 (eq_meet_of_foot_eq h.d₂ h.d₃ h.p23 e),
    fun e => m24 (eq_meet_of_foot_eq h.d₂ h.d₄ h.p24 e),
    fun e => m34 (eq_meet_of_foot_eq h.d₃ h.d₄ h.p34 e)⟩

/-! ### Steiner's parallel as `AffineSubspace.Parallel` -/

theorem conj_mul_add (a b : ℂ) : conj a * b + conj b * a = 2 * (((conj a * b).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The orthocentres of `T₃` and `T₄` coincide exactly when `L₁ ⊥ L₂` (both triangles then have
their right angle at `A₁₂`). -/
theorem ortho34_eq_iff {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄) :
    ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) = ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) ↔
      (conj L₁.d * L₂.d).re = 0 := by
  have q21 : cr L₂.d L₁.d ≠ 0 := by rw [cr_anti]; exact neg_ne_zero.2 h.p12
  obtain ⟨n1, -, n3, -⟩ := genPos_vertices_ne h
  obtain ⟨u, v, s, t, h13, h23, h14, h24, -, -, -, -, c3, c4, hK, -, -, -, -, -, hD, -⟩ :=
    circ_frame h
  obtain ⟨k₁, hk₁⟩ := diff_mem h.d₁ (meet_mem_left L₁ L₂) (meet_mem_left L₁ L₃)
  obtain ⟨k₂, hk₂⟩ := diff_mem h.d₂ (meet_mem_right q21) (meet_mem_left L₂ L₃)
  rw [h13, add_sub_cancel_left] at hk₁
  rw [h23, add_sub_cancel_left] at hk₂
  have hk₁0 : (k₁ : ℂ) ≠ 0 := fun h0 => n1 (by rw [h13, hk₁, h0, zero_mul, add_zero])
  have hk₂0 : (k₂ : ℂ) ≠ 0 := fun h0 => n3 (by rw [h23, hk₂, h0, zero_mul, add_zero])
  have key : ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) -
      ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) =
      (conj u * v + conj v * u) * ((s : ℂ) * u - t * v - u + v) / (conj v * u - conj u * v) := by
    rw [ortho, ortho, c3, c4, h13, h23, h14, h24]
    have := dH34 (u := u) (U := conj u) (v := v) (V := conj v) (s := (s : ℂ)) (t := (t : ℂ)) hK
    linear_combination this
  have huv : conj u * v + conj v * u = (k₁ : ℂ) * k₂ * (2 * (((conj L₁.d * L₂.d).re : ℝ) : ℂ)) := by
    rw [← conj_mul_add, hk₁, hk₂]; simp only [map_mul, Complex.conj_ofReal]; ring
  rw [← sub_eq_zero, key, huv, div_eq_zero_iff, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    mul_eq_zero]
  simp only [hk₁0, hk₂0, hD, hK, two_ne_zero, Complex.ofReal_eq_zero, false_or, or_false]

/-- **M2.** Steiner's parallel with Mathlib's `AffineSubspace.Parallel`: the Simson line of the
Miquel point (through the distinct feet on `L₁`, `L₂`) is parallel to the line through the
orthocentres `H₄ = ortho T₄` and `H₃ = ortho T₃`. The extra hypothesis `L₁ ⊥̸ L₂` is exactly
`H₃ ≠ H₄` (see `ortho34_eq_iff`); without it `line[H₄, H₃]` is a point. -/
theorem steiner_parallel_affine {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄)
    (hperp : (conj L₁.d * L₂.d).re ≠ 0) :
    line[ℝ, foot (miquelPt L₁ L₂ L₃ L₄) L₁, foot (miquelPt L₁ L₂ L₃ L₄) L₂].Parallel
      line[ℝ, ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃),
        ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)] := by
  obtain ⟨hF, -⟩ := simson_feet_ne h
  have hF' : foot (miquelPt L₁ L₂ L₃ L₄) L₂ - foot (miquelPt L₁ L₂ L₃ L₄) L₁ ≠ 0 :=
    sub_ne_zero.2 hF.symm
  have hH : ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) -
      ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) ≠ 0 :=
    sub_ne_zero.2 (fun e => hperp ((ortho34_eq_iff h).1 e))
  obtain ⟨k, hk⟩ := real_mul_of_cr hF' (steiner_parallel h)
  have hk0 : k ≠ 0 := by rintro rfl; apply hH; rw [hk, Complex.ofReal_zero, zero_mul]
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul']
  refine ⟨Units.mk0 k hk0, ?_⟩
  rw [Units.smul_def, Units.val_mk0, vsub_eq_sub, vsub_eq_sub, Complex.real_smul, hk]

/-! ### General position in Mathlib terms -/

theorem parallel_iff_cr {L M : Line} (hL : L.d ≠ 0) (hM : M.d ≠ 0) :
    line[ℝ, L.p, L.p + L.d].Parallel line[ℝ, M.p, M.p + M.d] ↔ cr L.d M.d = 0 := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul']
  simp only [vsub_eq_sub, add_sub_cancel_left]
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk, Units.smul_def, Complex.real_smul, cr_real_mul_right, cr_self, mul_zero]
  · intro h0
    obtain ⟨k, hk⟩ := real_mul_of_cr hL h0
    have hk0 : k ≠ 0 := by rintro rfl; apply hM; rw [hk]; simp
    exact ⟨Units.mk0 k hk0, by rw [Units.smul_def, Units.val_mk0, Complex.real_smul, hk]⟩

theorem conc_iff {L M N : Line} (h : cr M.d L.d ≠ 0) :
    meet L M ∉ N.carrier ↔ ¬ ∃ z, z ∈ L.carrier ∧ z ∈ M.carrier ∧ z ∈ N.carrier := by
  constructor
  · rintro hn ⟨z, h1, h2, h3⟩; apply hn; rwa [← (meet_eq_iff h z).1 ⟨h1, h2⟩]
  · intro hn hm; exact hn ⟨_, meet_mem_left L M, meet_mem_right h, hm⟩

/-- **B7.** `GenPos` in Mathlib terms: nonzero directions, the six pairs of lines (as Mathlib
affine lines) are not parallel, and no three of the lines have a common point. -/
theorem genPos_iff (L₁ L₂ L₃ L₄ : Line) :
    GenPos L₁ L₂ L₃ L₄ ↔
      (L₁.d ≠ 0 ∧ L₂.d ≠ 0 ∧ L₃.d ≠ 0 ∧ L₄.d ≠ 0) ∧
      (¬ line[ℝ, L₁.p, L₁.p + L₁.d].Parallel line[ℝ, L₂.p, L₂.p + L₂.d] ∧
        ¬ line[ℝ, L₁.p, L₁.p + L₁.d].Parallel line[ℝ, L₃.p, L₃.p + L₃.d] ∧
        ¬ line[ℝ, L₁.p, L₁.p + L₁.d].Parallel line[ℝ, L₄.p, L₄.p + L₄.d] ∧
        ¬ line[ℝ, L₂.p, L₂.p + L₂.d].Parallel line[ℝ, L₃.p, L₃.p + L₃.d] ∧
        ¬ line[ℝ, L₂.p, L₂.p + L₂.d].Parallel line[ℝ, L₄.p, L₄.p + L₄.d] ∧
        ¬ line[ℝ, L₃.p, L₃.p + L₃.d].Parallel line[ℝ, L₄.p, L₄.p + L₄.d]) ∧
      (¬ ∃ z, z ∈ L₁.carrier ∧ z ∈ L₂.carrier ∧ z ∈ L₃.carrier) ∧
      (¬ ∃ z, z ∈ L₁.carrier ∧ z ∈ L₂.carrier ∧ z ∈ L₄.carrier) ∧
      (¬ ∃ z, z ∈ L₁.carrier ∧ z ∈ L₃.carrier ∧ z ∈ L₄.carrier) ∧
      (¬ ∃ z, z ∈ L₂.carrier ∧ z ∈ L₃.carrier ∧ z ∈ L₄.carrier) := by
  have flip : ∀ a b : ℂ, cr a b ≠ 0 → cr b a ≠ 0 := fun a b h => by
    rw [cr_anti]; exact neg_ne_zero.2 h
  constructor
  · intro h
    refine ⟨⟨h.d₁, h.d₂, h.d₃, h.d₄⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (conc_iff (flip _ _ h.p12)).1 h.c123,
      (conc_iff (flip _ _ h.p12)).1 h.c124, (conc_iff (flip _ _ h.p13)).1 h.c134,
      (conc_iff (flip _ _ h.p23)).1 h.c234⟩
    · rw [parallel_iff_cr h.d₁ h.d₂]; exact h.p12
    · rw [parallel_iff_cr h.d₁ h.d₃]; exact h.p13
    · rw [parallel_iff_cr h.d₁ h.d₄]; exact h.p14
    · rw [parallel_iff_cr h.d₂ h.d₃]; exact h.p23
    · rw [parallel_iff_cr h.d₂ h.d₄]; exact h.p24
    · rw [parallel_iff_cr h.d₃ h.d₄]; exact h.p34
  · rintro ⟨⟨d₁, d₂, d₃, d₄⟩, ⟨n12, n13, n14, n23, n24, n34⟩, c123, c124, c134, c234⟩
    rw [parallel_iff_cr d₁ d₂] at n12
    rw [parallel_iff_cr d₁ d₃] at n13
    rw [parallel_iff_cr d₁ d₄] at n14
    rw [parallel_iff_cr d₂ d₃] at n23
    rw [parallel_iff_cr d₂ d₄] at n24
    rw [parallel_iff_cr d₃ d₄] at n34
    exact ⟨d₁, d₂, d₃, d₄, n12, n13, n14, n23, n24, n34, (conc_iff (flip _ _ n12)).2 c123,
      (conc_iff (flip _ _ n12)).2 c124, (conc_iff (flip _ _ n13)).2 c134,
      (conc_iff (flip _ _ n23)).2 c234⟩

end QuadMiquel
