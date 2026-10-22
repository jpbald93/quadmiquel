import QuadMiquel.Parallel

/-!
# Layer 14: Mathlib-only restatements of the Miquel / Simson / Steiner side

Every `l14_*` theorem below has a statement mentioning only Mathlib notions. The four lines are
`line[ℝ, pᵢ, qᵢ]` with `pᵢ ≠ qᵢ`; general position is stated with `AffineSubspace.Parallel` and
common points; the six vertices are any points `aᵢⱼ` lying on both lines; the four triangles are
Mathlib triangles with the given vertices; circumspheres, circumcentres, orthocentres and
orthogonal projections are Mathlib's. The Miquel point is any point `M` on the four circumspheres
(`l14_miquel` shows there is exactly one).
The `l14b_*` lemmas are the bridges to the library's own definitions; the `l14w_*` theorems are
explicit witnesses (non-vacuity).
-/

open Complex ComplexConjugate

namespace QuadMiquel

/-! ### Bridges -/

theorem l14b_carrier {p q : ℂ} (h : p ≠ q) :
    (⟨p, q - p⟩ : Line).carrier = (line[ℝ, p, q] : Set ℂ) := by
  rw [carrier_eq_line _ (sub_ne_zero.2 h.symm)]; simp

theorem l14b_mem {p q z : ℂ} (h : p ≠ q) : z ∈ (⟨p, q - p⟩ : Line).carrier ↔ z ∈ line[ℝ, p, q] := by
  rw [l14b_carrier h]; rfl

theorem l14b_mem_iff {p q z : ℂ} (h : p ≠ q) : z ∈ line[ℝ, p, q] ↔ cr (q - p) (z - p) = 0 := by
  rw [← l14b_mem h]; rfl

theorem l14b_genPos {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℂ}
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (h₃ : p₃ ≠ q₃) (h₄ : p₄ ≠ q₄)
    (n₁₂ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₂, q₂])
    (n₁₃ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₃, q₃])
    (n₁₄ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₄, q₄])
    (n₂₃ : ¬ line[ℝ, p₂, q₂].Parallel line[ℝ, p₃, q₃])
    (n₂₄ : ¬ line[ℝ, p₂, q₂].Parallel line[ℝ, p₄, q₄])
    (n₃₄ : ¬ line[ℝ, p₃, q₃].Parallel line[ℝ, p₄, q₄])
    (c₁₂₃ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₃, q₃])
    (c₁₂₄ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₄, q₄])
    (c₁₃₄ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₃, q₃] ∧ z ∈ line[ℝ, p₄, q₄])
    (c₂₃₄ : ¬ ∃ z, z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₃, q₃] ∧ z ∈ line[ℝ, p₄, q₄]) :
    GenPos ⟨p₁, q₁ - p₁⟩ ⟨p₂, q₂ - p₂⟩ ⟨p₃, q₃ - p₃⟩ ⟨p₄, q₄ - p₄⟩ := by
  rw [genPos_iff]
  simp only [l14b_mem h₁, l14b_mem h₂, l14b_mem h₃, l14b_mem h₄, add_sub_cancel]
  exact ⟨⟨sub_ne_zero.2 h₁.symm, sub_ne_zero.2 h₂.symm, sub_ne_zero.2 h₃.symm,
    sub_ne_zero.2 h₄.symm⟩, ⟨n₁₂, n₁₃, n₁₄, n₂₃, n₂₄, n₃₄⟩, c₁₂₃, c₁₂₄, c₁₃₄, c₂₃₄⟩

theorem l14b_meet {p q p' q' a : ℂ} (h : p ≠ q) (h' : p' ≠ q')
    (hc : cr (⟨p, q - p⟩ : Line).d (⟨p', q' - p'⟩ : Line).d ≠ 0)
    (ha : a ∈ line[ℝ, p, q] ∧ a ∈ line[ℝ, p', q']) : a = meet ⟨p, q - p⟩ ⟨p', q' - p'⟩ :=
  (meet_eq_iff (by rw [cr_anti]; exact neg_ne_zero.2 hc) a).1 ⟨(l14b_mem h).2 ha.1, (l14b_mem h').2 ha.2⟩

theorem l14b_setup {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ : ℂ}
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (h₃ : p₃ ≠ q₃) (h₄ : p₄ ≠ q₄)
    (n₁₂ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₂, q₂])
    (n₁₃ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₃, q₃])
    (n₁₄ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₄, q₄])
    (n₂₃ : ¬ line[ℝ, p₂, q₂].Parallel line[ℝ, p₃, q₃])
    (n₂₄ : ¬ line[ℝ, p₂, q₂].Parallel line[ℝ, p₄, q₄])
    (n₃₄ : ¬ line[ℝ, p₃, q₃].Parallel line[ℝ, p₄, q₄])
    (c₁₂₃ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₃, q₃])
    (c₁₂₄ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₄, q₄])
    (c₁₃₄ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₃, q₃] ∧ z ∈ line[ℝ, p₄, q₄])
    (c₂₃₄ : ¬ ∃ z, z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₃, q₃] ∧ z ∈ line[ℝ, p₄, q₄])
    (m₁₂ : a₁₂ ∈ line[ℝ, p₁, q₁] ∧ a₁₂ ∈ line[ℝ, p₂, q₂])
    (m₁₃ : a₁₃ ∈ line[ℝ, p₁, q₁] ∧ a₁₃ ∈ line[ℝ, p₃, q₃])
    (m₁₄ : a₁₄ ∈ line[ℝ, p₁, q₁] ∧ a₁₄ ∈ line[ℝ, p₄, q₄])
    (m₂₃ : a₂₃ ∈ line[ℝ, p₂, q₂] ∧ a₂₃ ∈ line[ℝ, p₃, q₃])
    (m₂₄ : a₂₄ ∈ line[ℝ, p₂, q₂] ∧ a₂₄ ∈ line[ℝ, p₄, q₄])
    (m₃₄ : a₃₄ ∈ line[ℝ, p₃, q₃] ∧ a₃₄ ∈ line[ℝ, p₄, q₄]) :
    GenPos ⟨p₁, q₁ - p₁⟩ ⟨p₂, q₂ - p₂⟩ ⟨p₃, q₃ - p₃⟩ ⟨p₄, q₄ - p₄⟩ ∧
    a₁₂ = meet ⟨p₁, q₁ - p₁⟩ ⟨p₂, q₂ - p₂⟩ ∧ a₁₃ = meet ⟨p₁, q₁ - p₁⟩ ⟨p₃, q₃ - p₃⟩ ∧
    a₁₄ = meet ⟨p₁, q₁ - p₁⟩ ⟨p₄, q₄ - p₄⟩ ∧ a₂₃ = meet ⟨p₂, q₂ - p₂⟩ ⟨p₃, q₃ - p₃⟩ ∧
    a₂₄ = meet ⟨p₂, q₂ - p₂⟩ ⟨p₄, q₄ - p₄⟩ ∧ a₃₄ = meet ⟨p₃, q₃ - p₃⟩ ⟨p₄, q₄ - p₄⟩ := by
  have hG := l14b_genPos h₁ h₂ h₃ h₄ n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄ c₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄
  exact ⟨hG, l14b_meet h₁ h₂ hG.p12 m₁₂, l14b_meet h₁ h₃ hG.p13 m₁₃, l14b_meet h₁ h₄ hG.p14 m₁₄,
    l14b_meet h₂ h₃ hG.p23 m₂₃, l14b_meet h₂ h₄ hG.p24 m₂₄, l14b_meet h₃ h₄ hG.p34 m₃₄⟩

theorem l14b_tri {T : Affine.Triangle ℝ ℂ} {a b c : ℂ} (e : T.points = ![a, b, c])
    (hn : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    T = ⟨![a, b, c], affineIndependent_iff_not_collinear_set.2 hn⟩ :=
  Affine.Simplex.ext fun i => by rw [e]

theorem l14b_orthocenter {T : Affine.Triangle ℝ ℂ} {a b c : ℂ} (e : T.points = ![a, b, c])
    (hn : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) : T.orthocenter = ortho a b c := by
  rw [ortho_eq_orthocenter hn, ← l14b_tri e hn]

theorem l14b_circumcenter {T : Affine.Triangle ℝ ℂ} {a b c : ℂ} (e : T.points = ![a, b, c])
    (hn : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) : T.circumcenter = circ a b c := by
  rw [circ_eq_circumcenter hn, ← l14b_tri e hn]

theorem l14b_mem_circumsphere {T : Affine.Triangle ℝ ℂ} {a b c : ℂ} (e : T.points = ![a, b, c])
    (hn : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) (z : ℂ) :
    z ∈ T.circumsphere ↔ z ∈ Metric.sphere (circ a b c) (dist a (circ a b c)) := by
  have h0 : T.points 0 = a := by rw [e]; rfl
  rw [EuclideanGeometry.mem_sphere, Affine.Simplex.circumsphere_center,
    Affine.Simplex.circumsphere_radius, ← T.dist_circumcenter_eq_circumradius 0, h0,
    l14b_circumcenter e hn, Metric.mem_sphere]

theorem l14b_setupT {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄)
    {T₁ T₂ T₃ T₄ : Affine.Triangle ℝ ℂ}
    (e₁ : T₁.points = ![meet L₂ L₃, meet L₂ L₄, meet L₃ L₄])
    (e₂ : T₂.points = ![meet L₁ L₃, meet L₁ L₄, meet L₃ L₄])
    (e₃ : T₃.points = ![meet L₁ L₂, meet L₁ L₄, meet L₂ L₄])
    (e₄ : T₄.points = ![meet L₁ L₂, meet L₁ L₃, meet L₂ L₃]) :
    T₁.orthocenter = ortho (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄) ∧
    T₂.orthocenter = ortho (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄) ∧
    T₃.orthocenter = ortho (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄) ∧
    T₄.orthocenter = ortho (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃) ∧
    (∀ z, z ∈ T₁.circumsphere ↔ z ∈ Metric.sphere (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄))
      (dist (meet L₂ L₃) (circ (meet L₂ L₃) (meet L₂ L₄) (meet L₃ L₄)))) ∧
    (∀ z, z ∈ T₂.circumsphere ↔ z ∈ Metric.sphere (circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄))
      (dist (meet L₁ L₃) (circ (meet L₁ L₃) (meet L₁ L₄) (meet L₃ L₄)))) ∧
    (∀ z, z ∈ T₃.circumsphere ↔ z ∈ Metric.sphere (circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄))
      (dist (meet L₁ L₂) (circ (meet L₁ L₂) (meet L₁ L₄) (meet L₂ L₄)))) ∧
    (∀ z, z ∈ T₄.circumsphere ↔ z ∈ Metric.sphere (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃))
      (dist (meet L₁ L₂) (circ (meet L₁ L₂) (meet L₁ L₃) (meet L₂ L₃)))) := by
  obtain ⟨t4, t3, t2, t1⟩ := genPos_triangles h
  exact ⟨l14b_orthocenter e₁ t1, l14b_orthocenter e₂ t2, l14b_orthocenter e₃ t3,
    l14b_orthocenter e₄ t4, l14b_mem_circumsphere e₁ t1, l14b_mem_circumsphere e₂ t2,
    l14b_mem_circumsphere e₃ t3, l14b_mem_circumsphere e₄ t4⟩

theorem l14b_miquel {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄)
    {T₁ T₂ T₃ T₄ : Affine.Triangle ℝ ℂ}
    (e₁ : T₁.points = ![meet L₂ L₃, meet L₂ L₄, meet L₃ L₄])
    (e₂ : T₂.points = ![meet L₁ L₃, meet L₁ L₄, meet L₃ L₄])
    (e₃ : T₃.points = ![meet L₁ L₂, meet L₁ L₄, meet L₂ L₄])
    (e₄ : T₄.points = ![meet L₁ L₂, meet L₁ L₃, meet L₂ L₃]) {M : ℂ}
    (hM : M ∈ T₁.circumsphere ∧ M ∈ T₂.circumsphere ∧ M ∈ T₃.circumsphere ∧ M ∈ T₄.circumsphere) :
    M = miquelPt L₁ L₂ L₃ L₄ := by
  obtain ⟨-, -, -, -, s1, -, s3, s4⟩ := l14b_setupT h e₁ e₂ e₃ e₄
  exact miquelPt_unique h ((s4 M).1 hM.2.2.2) ((s3 M).1 hM.2.2.1) ((s1 M).1 hM.1)

theorem l14b_miquel_mem {L₁ L₂ L₃ L₄ : Line} (h : GenPos L₁ L₂ L₃ L₄)
    {T₁ T₂ T₃ T₄ : Affine.Triangle ℝ ℂ}
    (e₁ : T₁.points = ![meet L₂ L₃, meet L₂ L₄, meet L₃ L₄])
    (e₂ : T₂.points = ![meet L₁ L₃, meet L₁ L₄, meet L₃ L₄])
    (e₃ : T₃.points = ![meet L₁ L₂, meet L₁ L₄, meet L₂ L₄])
    (e₄ : T₄.points = ![meet L₁ L₂, meet L₁ L₃, meet L₂ L₃]) :
    miquelPt L₁ L₂ L₃ L₄ ∈ T₁.circumsphere ∧ miquelPt L₁ L₂ L₃ L₄ ∈ T₂.circumsphere ∧
      miquelPt L₁ L₂ L₃ L₄ ∈ T₃.circumsphere ∧ miquelPt L₁ L₂ L₃ L₄ ∈ T₄.circumsphere := by
  obtain ⟨-, -, -, -, s1, s2, s3, s4⟩ := l14b_setupT h e₁ e₂ e₃ e₄
  obtain ⟨k1, k2, k3, k4⟩ := miquel h
  exact ⟨(s1 _).2 k1, (s2 _).2 k2, (s3 _).2 k3, (s4 _).2 k4⟩

theorem l14b_parallel_iff {p q p' q' : ℂ} (h : p ≠ q) (h' : p' ≠ q') :
    line[ℝ, p, q].Parallel line[ℝ, p', q'] ↔ cr (q - p) (q' - p') = 0 := by
  have := parallel_iff_cr (L := ⟨p, q - p⟩) (M := ⟨p', q' - p'⟩) (sub_ne_zero.2 h.symm)
    (sub_ne_zero.2 h'.symm)
  simpa using this

theorem l14b_noconc {p q p' q' p'' q'' a : ℂ} (h : p ≠ q) (h' : p' ≠ q') (h'' : p'' ≠ q'')
    (hc : cr (q - p) (q' - p') ≠ 0) (ha : a ∈ line[ℝ, p, q] ∧ a ∈ line[ℝ, p', q'])
    (hn : cr (q'' - p'') (a - p'') ≠ 0) :
    ¬ ∃ z, z ∈ line[ℝ, p, q] ∧ z ∈ line[ℝ, p', q'] ∧ z ∈ line[ℝ, p'', q''] := by
  rintro ⟨z, hz, hz', hz''⟩
  have e1 := l14b_meet h h' hc ha
  have e2 := l14b_meet h h' hc ⟨hz, hz'⟩
  rw [l14b_mem_iff h'', e2, ← e1] at hz''
  exact hn hz''

theorem l14b_foot {p q : ℂ} (h : p ≠ q) (z : ℂ) :
    (EuclideanGeometry.orthogonalProjection line[ℝ, p, q] z : ℂ) = foot z ⟨p, q - p⟩ := by
  have hf := foot_eq_orthogonalProjection z (⟨p, q - p⟩ : Line) (sub_ne_zero.2 h.symm)
  simp only [add_sub_cancel] at hf
  exact hf.symm

section Config

variable {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℂ}
  (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (h₃ : p₃ ≠ q₃) (h₄ : p₄ ≠ q₄)
  (n₁₂ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₂, q₂])
  (n₁₃ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₃, q₃])
  (n₁₄ : ¬ line[ℝ, p₁, q₁].Parallel line[ℝ, p₄, q₄])
  (n₂₃ : ¬ line[ℝ, p₂, q₂].Parallel line[ℝ, p₃, q₃])
  (n₂₄ : ¬ line[ℝ, p₂, q₂].Parallel line[ℝ, p₄, q₄])
  (n₃₄ : ¬ line[ℝ, p₃, q₃].Parallel line[ℝ, p₄, q₄])
  (c₁₂₃ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₃, q₃])
  (c₁₂₄ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₄, q₄])
  (c₁₃₄ : ¬ ∃ z, z ∈ line[ℝ, p₁, q₁] ∧ z ∈ line[ℝ, p₃, q₃] ∧ z ∈ line[ℝ, p₄, q₄])
  (c₂₃₄ : ¬ ∃ z, z ∈ line[ℝ, p₂, q₂] ∧ z ∈ line[ℝ, p₃, q₃] ∧ z ∈ line[ℝ, p₄, q₄])
  {a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ : ℂ}
  (m₁₂ : a₁₂ ∈ line[ℝ, p₁, q₁] ∧ a₁₂ ∈ line[ℝ, p₂, q₂])
  (m₁₃ : a₁₃ ∈ line[ℝ, p₁, q₁] ∧ a₁₃ ∈ line[ℝ, p₃, q₃])
  (m₁₄ : a₁₄ ∈ line[ℝ, p₁, q₁] ∧ a₁₄ ∈ line[ℝ, p₄, q₄])
  (m₂₃ : a₂₃ ∈ line[ℝ, p₂, q₂] ∧ a₂₃ ∈ line[ℝ, p₃, q₃])
  (m₂₄ : a₂₄ ∈ line[ℝ, p₂, q₂] ∧ a₂₄ ∈ line[ℝ, p₄, q₄])
  (m₃₄ : a₃₄ ∈ line[ℝ, p₃, q₃] ∧ a₃₄ ∈ line[ℝ, p₄, q₄])
include h₁ h₂ h₃ h₄ n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄ c₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄ m₁₂ m₁₃ m₁₄ m₂₃ m₂₄ m₃₄

/-- The four triangles exist as Mathlib triangles (their vertices are affinely independent). -/
theorem l14_triangles_exist :
    ∃ T₁ T₂ T₃ T₄ : Affine.Triangle ℝ ℂ, T₁.points = ![a₂₃, a₂₄, a₃₄] ∧
      T₂.points = ![a₁₃, a₁₄, a₃₄] ∧ T₃.points = ![a₁₂, a₁₄, a₂₄] ∧
      T₄.points = ![a₁₂, a₁₃, a₂₃] := by
  obtain ⟨hG, rfl, rfl, rfl, rfl, rfl, rfl⟩ := l14b_setup h₁ h₂ h₃ h₄ n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄
    c₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄ m₁₂ m₁₃ m₁₄ m₂₃ m₂₄ m₃₄
  obtain ⟨t4, t3, t2, t1⟩ := genPos_triangles hG
  exact ⟨⟨_, affineIndependent_iff_not_collinear_set.2 t1⟩,
    ⟨_, affineIndependent_iff_not_collinear_set.2 t2⟩,
    ⟨_, affineIndependent_iff_not_collinear_set.2 t3⟩,
    ⟨_, affineIndependent_iff_not_collinear_set.2 t4⟩, rfl, rfl, rfl, rfl⟩


/-- **Miquel's theorem**, Mathlib form: exactly one point lies on the four circumspheres. -/
theorem l14_miquel {T₁ T₂ T₃ T₄ : Affine.Triangle ℝ ℂ}
    (e₁ : T₁.points = ![a₂₃, a₂₄, a₃₄]) (e₂ : T₂.points = ![a₁₃, a₁₄, a₃₄])
    (e₃ : T₃.points = ![a₁₂, a₁₄, a₂₄]) (e₄ : T₄.points = ![a₁₂, a₁₃, a₂₃]) :
    ∃! M : ℂ, M ∈ T₁.circumsphere ∧ M ∈ T₂.circumsphere ∧ M ∈ T₃.circumsphere ∧
      M ∈ T₄.circumsphere := by
  obtain ⟨hG, rfl, rfl, rfl, rfl, rfl, rfl⟩ := l14b_setup h₁ h₂ h₃ h₄ n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄
    c₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄ m₁₂ m₁₃ m₁₄ m₂₃ m₂₄ m₃₄
  exact ⟨_, l14b_miquel_mem hG e₁ e₂ e₃ e₄, fun M hM => l14b_miquel hG e₁ e₂ e₃ e₄ hM⟩

/-- **Steiner circle**, Mathlib form: for any point `M` on the four circumspheres, the four
circumcentres and `M` are concyclic. -/
theorem l14_steiner_circle {T₁ T₂ T₃ T₄ : Affine.Triangle ℝ ℂ}
    (e₁ : T₁.points = ![a₂₃, a₂₄, a₃₄]) (e₂ : T₂.points = ![a₁₃, a₁₄, a₃₄])
    (e₃ : T₃.points = ![a₁₂, a₁₄, a₂₄]) (e₄ : T₄.points = ![a₁₂, a₁₃, a₂₃]) {M : ℂ}
    (hM : M ∈ T₁.circumsphere ∧ M ∈ T₂.circumsphere ∧ M ∈ T₃.circumsphere ∧
      M ∈ T₄.circumsphere) :
    EuclideanGeometry.Cospherical
      ({T₁.circumcenter, T₂.circumcenter, T₃.circumcenter, T₄.circumcenter, M} : Set ℂ) := by
  obtain ⟨hG, rfl, rfl, rfl, rfl, rfl, rfl⟩ := l14b_setup h₁ h₂ h₃ h₄ n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄
    c₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄ m₁₂ m₁₃ m₁₄ m₂₃ m₂₄ m₃₄
  obtain rfl := l14b_miquel hG e₁ e₂ e₃ e₄ hM
  obtain ⟨t4, t3, t2, t1⟩ := genPos_triangles hG
  rw [l14b_circumcenter e₁ t1, l14b_circumcenter e₂ t2, l14b_circumcenter e₃ t3,
    l14b_circumcenter e₄ t4]
  exact steiner_circle hG

/-- **Simson line of the quadrilateral**, Mathlib form: for any point `M` on the four
circumspheres, the orthogonal projections of `M` on the four lines are collinear. -/
theorem l14_simson {T₁ T₂ T₃ T₄ : Affine.Triangle ℝ ℂ}
    (e₁ : T₁.points = ![a₂₃, a₂₄, a₃₄]) (e₂ : T₂.points = ![a₁₃, a₁₄, a₃₄])
    (e₃ : T₃.points = ![a₁₂, a₁₄, a₂₄]) (e₄ : T₄.points = ![a₁₂, a₁₃, a₂₃]) {M : ℂ}
    (hM : M ∈ T₁.circumsphere ∧ M ∈ T₂.circumsphere ∧ M ∈ T₃.circumsphere ∧
      M ∈ T₄.circumsphere) :
    Collinear ℝ ({(EuclideanGeometry.orthogonalProjection line[ℝ, p₁, q₁] M : ℂ),
      (EuclideanGeometry.orthogonalProjection line[ℝ, p₂, q₂] M : ℂ),
      (EuclideanGeometry.orthogonalProjection line[ℝ, p₃, q₃] M : ℂ),
      (EuclideanGeometry.orthogonalProjection line[ℝ, p₄, q₄] M : ℂ)} : Set ℂ) := by
  obtain ⟨hG, rfl, rfl, rfl, rfl, rfl, rfl⟩ := l14b_setup h₁ h₂ h₃ h₄ n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄
    c₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄ m₁₂ m₁₃ m₁₄ m₂₃ m₂₄ m₃₄
  obtain rfl := l14b_miquel hG e₁ e₂ e₃ e₄ hM
  rw [l14b_foot h₁, l14b_foot h₂, l14b_foot h₃, l14b_foot h₄]
  exact simson hG

/-- **Steiner's theorem**, Mathlib form: for any point `M` on the four circumspheres, the Simson
line (through the projections of `M` on the first two lines) is parallel to the affine span of the
four orthocentres. -/
theorem l14_steiner_parallel_line {T₁ T₂ T₃ T₄ : Affine.Triangle ℝ ℂ}
    (e₁ : T₁.points = ![a₂₃, a₂₄, a₃₄]) (e₂ : T₂.points = ![a₁₃, a₁₄, a₃₄])
    (e₃ : T₃.points = ![a₁₂, a₁₄, a₂₄]) (e₄ : T₄.points = ![a₁₂, a₁₃, a₂₃]) {M : ℂ}
    (hM : M ∈ T₁.circumsphere ∧ M ∈ T₂.circumsphere ∧ M ∈ T₃.circumsphere ∧
      M ∈ T₄.circumsphere) :
    line[ℝ, (EuclideanGeometry.orthogonalProjection line[ℝ, p₁, q₁] M : ℂ),
        (EuclideanGeometry.orthogonalProjection line[ℝ, p₂, q₂] M : ℂ)].Parallel
      (affineSpan ℝ ({T₁.orthocenter, T₂.orthocenter, T₃.orthocenter, T₄.orthocenter} : Set ℂ)) := by
  obtain ⟨hG, rfl, rfl, rfl, rfl, rfl, rfl⟩ := l14b_setup h₁ h₂ h₃ h₄ n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄
    c₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄ m₁₂ m₁₃ m₁₄ m₂₃ m₂₄ m₃₄
  obtain rfl := l14b_miquel hG e₁ e₂ e₃ e₄ hM
  obtain ⟨o₁, o₂, o₃, o₄, -⟩ := l14b_setupT hG e₁ e₂ e₃ e₄
  rw [l14b_foot h₁, l14b_foot h₂, o₁, o₂, o₃, o₄]
  exact steiner_parallel_line hG

end Config

/-! ### Witnesses (non-vacuity) -/

theorem l14wbA_base :
    (0 : ℂ) ≠ 1 ∧
    (1 - I : ℂ) ≠ -2 + 2 * I ∧
    (-1 + 3 * I : ℂ) ≠ -2 ∧
    (-1 - 2 * I : ℂ) ≠ 3 ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (-1 + 3 * I : ℂ), -2].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I]) ∧
    ((-2 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (-2 : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((3 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (3 : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((1 - I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (1 - I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ (-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) := by
  have h1 : (0 : ℂ) ≠ 1 := by norm_num [Complex.ext_iff]
  have h2 : (1 - I : ℂ) ≠ -2 + 2 * I := by norm_num [Complex.ext_iff]
  have h3 : (-1 + 3 * I : ℂ) ≠ -2 := by norm_num [Complex.ext_iff]
  have h4 : (-1 - 2 * I : ℂ) ≠ 3 := by norm_num [Complex.ext_iff]
  have m12 : (0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] := by
    rw [l14b_mem_iff h1, l14b_mem_iff h2]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m13 : (-2 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (-2 : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] := by
    rw [l14b_mem_iff h1, l14b_mem_iff h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m14 : (3 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (3 : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3] := by
    rw [l14b_mem_iff h1, l14b_mem_iff h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m23 : (-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] := by
    rw [l14b_mem_iff h2, l14b_mem_iff h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m24 : (1 - I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (1 - I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3] := by
    rw [l14b_mem_iff h2, l14b_mem_iff h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m34 : (-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ (-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3] := by
    rw [l14b_mem_iff h3, l14b_mem_iff h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  exact ⟨h1, h2, h3, h4,
    (by rw [l14b_parallel_iff h1 h2]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h1 h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h1 h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h2 h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h2 h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h3 h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (l14b_noconc h1 h2 h3 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]) m12 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im])),
    (l14b_noconc h1 h2 h4 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]) m12 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im])),
    (l14b_noconc h1 h3 h4 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]) m13 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im])),
    (l14b_noconc h2 h3 h4 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]) m23 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im])),
    m12, m13, m14, m23, m24, m34⟩

theorem l14wbA_master :
    ((0 : ℂ) ≠ 1 ∧
    (1 - I : ℂ) ≠ -2 + 2 * I ∧
    (-1 + 3 * I : ℂ) ≠ -2 ∧
    (-1 - 2 * I : ℂ) ≠ 3 ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (-1 + 3 * I : ℂ), -2].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I]) ∧
    ((-2 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (-2 : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((3 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (3 : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((1 - I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (1 - I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ (-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-3/2 + 3/2 * I : ℂ), 1 - I, -3 - 3 * I] ∧ T2.points = ![(-2 : ℂ), 3, -3 - 3 * I] ∧ T3.points = ![(0 : ℂ), 3, 1 - I] ∧ T4.points = ![(0 : ℂ), -2, -3/2 + 3/2 * I]) ∧
    ((I : ℂ) ∈ T1.circumsphere ∧ (I : ℂ) ∈ T2.circumsphere ∧ (I : ℂ) ∈ T3.circumsphere ∧ (I : ℂ) ∈ T4.circumsphere) ∧
    T1.circumcenter = -3/2 - I ∧
    T2.circumcenter = 1/2 - 5/2 * I ∧
    T3.circumcenter = 3/2 + 1/2 * I ∧
    T4.circumcenter = -1 + 1/2 * I ∧
    T1.orthocenter = -1/2 - 1/2 * I ∧
    T2.orthocenter = -3 + 2 * I ∧
    T3.orthocenter = 1 - 2 * I ∧
    T4.orthocenter = -3/2 + 1/2 * I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (I : ℂ) : ℂ) = 0 ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (1 - I : ℂ), -2 + 2 * I] (I : ℂ) : ℂ) = -1/2 + 1/2 * I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 + 3 * I : ℂ), -2] (I : ℂ) : ℂ) = -3/2 + 3/2 * I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 - 2 * I : ℂ), 3] (I : ℂ) : ℂ) = 1 - I := by
  obtain ⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, c123, c124, c134, c234, m12, m13, m14, m23, m24, m34⟩ := l14wbA_base
  obtain ⟨hG, e12, e13, e14, e23, e24, e34⟩ := l14b_setup h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 c123 c124 c134 c234 m12 m13 m14 m23 m24 m34
  obtain ⟨T1, T2, T3, T4, e1, e2, e3, e4⟩ := l14_triangles_exist h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 c123 c124 c134 c234 m12 m13 m14 m23 m24 m34
  have e1' : T1.points = ![meet (⟨1 - I, -2 + 2 * I - (1 - I)⟩ : Line) (⟨-1 + 3 * I, -2 - (-1 + 3 * I)⟩ : Line), meet (⟨1 - I, -2 + 2 * I - (1 - I)⟩ : Line) (⟨-1 - 2 * I, 3 - (-1 - 2 * I)⟩ : Line), meet (⟨-1 + 3 * I, -2 - (-1 + 3 * I)⟩ : Line) (⟨-1 - 2 * I, 3 - (-1 - 2 * I)⟩ : Line)] := by
    rw [e1, ← e23, ← e24, ← e34]
  have e2' : T2.points = ![meet (⟨0, 1 - (0)⟩ : Line) (⟨-1 + 3 * I, -2 - (-1 + 3 * I)⟩ : Line), meet (⟨0, 1 - (0)⟩ : Line) (⟨-1 - 2 * I, 3 - (-1 - 2 * I)⟩ : Line), meet (⟨-1 + 3 * I, -2 - (-1 + 3 * I)⟩ : Line) (⟨-1 - 2 * I, 3 - (-1 - 2 * I)⟩ : Line)] := by
    rw [e2, ← e13, ← e14, ← e34]
  have e3' : T3.points = ![meet (⟨0, 1 - (0)⟩ : Line) (⟨1 - I, -2 + 2 * I - (1 - I)⟩ : Line), meet (⟨0, 1 - (0)⟩ : Line) (⟨-1 - 2 * I, 3 - (-1 - 2 * I)⟩ : Line), meet (⟨1 - I, -2 + 2 * I - (1 - I)⟩ : Line) (⟨-1 - 2 * I, 3 - (-1 - 2 * I)⟩ : Line)] := by
    rw [e3, ← e12, ← e14, ← e24]
  have e4' : T4.points = ![meet (⟨0, 1 - (0)⟩ : Line) (⟨1 - I, -2 + 2 * I - (1 - I)⟩ : Line), meet (⟨0, 1 - (0)⟩ : Line) (⟨-1 + 3 * I, -2 - (-1 + 3 * I)⟩ : Line), meet (⟨1 - I, -2 + 2 * I - (1 - I)⟩ : Line) (⟨-1 + 3 * I, -2 - (-1 + 3 * I)⟩ : Line)] := by
    rw [e4, ← e12, ← e13, ← e23]
  have hM : miquelPt (⟨0, 1 - (0)⟩ : Line) (⟨1 - I, -2 + 2 * I - (1 - I)⟩ : Line) (⟨-1 + 3 * I, -2 - (-1 + 3 * I)⟩ : Line) (⟨-1 - 2 * I, 3 - (-1 - 2 * I)⟩ : Line) = (I : ℂ) := by
    rw [miquelPt, ← e12, ← e13, ← e14, ← e23, ← e24]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have hMc := l14b_miquel_mem hG e1' e2' e3' e4'
  rw [hM] at hMc
  obtain ⟨O1, O2, O3, O4, -⟩ := l14b_setupT hG e1' e2' e3' e4'
  obtain ⟨t4, t3, t2, t1⟩ := genPos_triangles hG
  have c1 : T1.circumcenter = -3/2 - I := by
    rw [l14b_circumcenter e1' t1, ← e23, ← e24, ← e34]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have o1 : T1.orthocenter = -1/2 - 1/2 * I := by
    rw [O1, ← e23, ← e24, ← e34]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have c2 : T2.circumcenter = 1/2 - 5/2 * I := by
    rw [l14b_circumcenter e2' t2, ← e13, ← e14, ← e34]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have o2 : T2.orthocenter = -3 + 2 * I := by
    rw [O2, ← e13, ← e14, ← e34]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have c3 : T3.circumcenter = 3/2 + 1/2 * I := by
    rw [l14b_circumcenter e3' t3, ← e12, ← e14, ← e24]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have o3 : T3.orthocenter = 1 - 2 * I := by
    rw [O3, ← e12, ← e14, ← e24]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have c4 : T4.circumcenter = -1 + 1/2 * I := by
    rw [l14b_circumcenter e4' t4, ← e12, ← e13, ← e23]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have o4 : T4.orthocenter = -3/2 + 1/2 * I := by
    rw [O4, ← e12, ← e13, ← e23]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have f1 : (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (I : ℂ) : ℂ) = 0 := by
    rw [l14b_foot h1]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have f2 : (EuclideanGeometry.orthogonalProjection line[ℝ, (1 - I : ℂ), -2 + 2 * I] (I : ℂ) : ℂ) = -1/2 + 1/2 * I := by
    rw [l14b_foot h2]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have f3 : (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 + 3 * I : ℂ), -2] (I : ℂ) : ℂ) = -3/2 + 3/2 * I := by
    rw [l14b_foot h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have f4 : (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 - 2 * I : ℂ), 3] (I : ℂ) : ℂ) = 1 - I := by
    rw [l14b_foot h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  exact ⟨⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, c123, c124, c134, c234, m12, m13, m14, m23, m24, m34⟩, T1, T2, T3, T4, ⟨e1, e2, e3, e4⟩, hMc, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩

/-- Witness for `l14_miquel`: `M = I` lies on the four circumspheres, which have pairwise distinct centres; `M` is none of the six vertices. -/
theorem l14w_miquel :
    ((0 : ℂ) ≠ 1 ∧
    (1 - I : ℂ) ≠ -2 + 2 * I ∧
    (-1 + 3 * I : ℂ) ≠ -2 ∧
    (-1 - 2 * I : ℂ) ≠ 3 ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (-1 + 3 * I : ℂ), -2].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I]) ∧
    ((-2 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (-2 : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((3 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (3 : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((1 - I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (1 - I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ (-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-3/2 + 3/2 * I : ℂ), 1 - I, -3 - 3 * I] ∧ T2.points = ![(-2 : ℂ), 3, -3 - 3 * I] ∧ T3.points = ![(0 : ℂ), 3, 1 - I] ∧ T4.points = ![(0 : ℂ), -2, -3/2 + 3/2 * I]) ∧
    ((I : ℂ) ∈ T1.circumsphere ∧ (I : ℂ) ∈ T2.circumsphere ∧ (I : ℂ) ∈ T3.circumsphere ∧ (I : ℂ) ∈ T4.circumsphere) ∧
    (I : ℂ) ≠ 0 ∧
    (I : ℂ) ≠ -2 ∧
    (I : ℂ) ≠ 3 ∧
    (I : ℂ) ≠ -3/2 + 3/2 * I ∧
    (I : ℂ) ≠ 1 - I ∧
    (I : ℂ) ≠ -3 - 3 * I ∧
    T1.circumcenter ≠ T2.circumcenter ∧
    T1.circumcenter ≠ T3.circumcenter ∧
    T1.circumcenter ≠ T4.circumcenter ∧
    T2.circumcenter ≠ T3.circumcenter ∧
    T2.circumcenter ≠ T4.circumcenter ∧
    T3.circumcenter ≠ T4.circumcenter := by
  obtain ⟨B, T1, T2, T3, T4, E, C, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩ := l14wbA_master
  refine ⟨B, T1, T2, T3, T4, E, C, ?_⟩
  rw [c1, c2, c3, c4]
  norm_num [Complex.ext_iff]

/-- Witness for `l14_steiner_circle`: the four circumcentres and `M` are five pairwise distinct points. -/
theorem l14w_steiner_circle :
    ((0 : ℂ) ≠ 1 ∧
    (1 - I : ℂ) ≠ -2 + 2 * I ∧
    (-1 + 3 * I : ℂ) ≠ -2 ∧
    (-1 - 2 * I : ℂ) ≠ 3 ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (-1 + 3 * I : ℂ), -2].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I]) ∧
    ((-2 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (-2 : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((3 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (3 : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((1 - I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (1 - I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ (-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-3/2 + 3/2 * I : ℂ), 1 - I, -3 - 3 * I] ∧ T2.points = ![(-2 : ℂ), 3, -3 - 3 * I] ∧ T3.points = ![(0 : ℂ), 3, 1 - I] ∧ T4.points = ![(0 : ℂ), -2, -3/2 + 3/2 * I]) ∧
    ((I : ℂ) ∈ T1.circumsphere ∧ (I : ℂ) ∈ T2.circumsphere ∧ (I : ℂ) ∈ T3.circumsphere ∧ (I : ℂ) ∈ T4.circumsphere) ∧
    T1.circumcenter = -3/2 - I ∧
    T2.circumcenter = 1/2 - 5/2 * I ∧
    T3.circumcenter = 3/2 + 1/2 * I ∧
    T4.circumcenter = -1 + 1/2 * I ∧
    T1.circumcenter ≠ T2.circumcenter ∧
    T1.circumcenter ≠ T3.circumcenter ∧
    T1.circumcenter ≠ T4.circumcenter ∧
    T1.circumcenter ≠ (I : ℂ) ∧
    T2.circumcenter ≠ T3.circumcenter ∧
    T2.circumcenter ≠ T4.circumcenter ∧
    T2.circumcenter ≠ (I : ℂ) ∧
    T3.circumcenter ≠ T4.circumcenter ∧
    T3.circumcenter ≠ (I : ℂ) ∧
    T4.circumcenter ≠ (I : ℂ) := by
  obtain ⟨B, T1, T2, T3, T4, E, C, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩ := l14wbA_master
  refine ⟨B, T1, T2, T3, T4, E, C, ?_⟩
  refine ⟨c1, c2, c3, c4, ?_⟩
  rw [c1, c2, c3, c4]
  norm_num [Complex.ext_iff]

/-- Witness for `l14_simson`: the four feet are explicit and pairwise distinct. -/
theorem l14w_simson :
    ((0 : ℂ) ≠ 1 ∧
    (1 - I : ℂ) ≠ -2 + 2 * I ∧
    (-1 + 3 * I : ℂ) ≠ -2 ∧
    (-1 - 2 * I : ℂ) ≠ 3 ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (-1 + 3 * I : ℂ), -2].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I]) ∧
    ((-2 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (-2 : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((3 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (3 : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((1 - I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (1 - I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ (-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-3/2 + 3/2 * I : ℂ), 1 - I, -3 - 3 * I] ∧ T2.points = ![(-2 : ℂ), 3, -3 - 3 * I] ∧ T3.points = ![(0 : ℂ), 3, 1 - I] ∧ T4.points = ![(0 : ℂ), -2, -3/2 + 3/2 * I]) ∧
    ((I : ℂ) ∈ T1.circumsphere ∧ (I : ℂ) ∈ T2.circumsphere ∧ (I : ℂ) ∈ T3.circumsphere ∧ (I : ℂ) ∈ T4.circumsphere) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (I : ℂ) : ℂ) = 0 ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (1 - I : ℂ), -2 + 2 * I] (I : ℂ) : ℂ) = -1/2 + 1/2 * I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 + 3 * I : ℂ), -2] (I : ℂ) : ℂ) = -3/2 + 3/2 * I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 - 2 * I : ℂ), 3] (I : ℂ) : ℂ) = 1 - I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (1 - I : ℂ), -2 + 2 * I] (I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 + 3 * I : ℂ), -2] (I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 - 2 * I : ℂ), 3] (I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (1 - I : ℂ), -2 + 2 * I] (I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 + 3 * I : ℂ), -2] (I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (1 - I : ℂ), -2 + 2 * I] (I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 - 2 * I : ℂ), 3] (I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 + 3 * I : ℂ), -2] (I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-1 - 2 * I : ℂ), 3] (I : ℂ) : ℂ) := by
  obtain ⟨B, T1, T2, T3, T4, E, C, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩ := l14wbA_master
  refine ⟨B, T1, T2, T3, T4, E, C, ?_⟩
  refine ⟨f1, f2, f3, f4, ?_⟩
  rw [f1, f2, f3, f4]
  norm_num [Complex.ext_iff]

/-- Witness for `l14_steiner_parallel_line`: the Simson line is a genuine line (distinct feet) and the orthocentres are pairwise distinct. -/
theorem l14w_steiner_parallel_line :
    ((0 : ℂ) ≠ 1 ∧
    (1 - I : ℂ) ≠ -2 + 2 * I ∧
    (-1 + 3 * I : ℂ) ≠ -2 ∧
    (-1 - 2 * I : ℂ) ≠ 3 ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 + 3 * I : ℂ), -2] ∧
    ¬ line[ℝ, (1 - I : ℂ), -2 + 2 * I].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    ¬ line[ℝ, (-1 + 3 * I : ℂ), -2].Parallel line[ℝ, (-1 - 2 * I : ℂ), 3] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ z ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ z ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I]) ∧
    ((-2 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (-2 : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((3 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (3 : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (-3/2 + 3/2 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2]) ∧
    ((1 - I : ℂ) ∈ line[ℝ, (1 - I : ℂ), -2 + 2 * I] ∧ (1 - I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3]) ∧
    ((-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 + 3 * I : ℂ), -2] ∧ (-3 - 3 * I : ℂ) ∈ line[ℝ, (-1 - 2 * I : ℂ), 3])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-3/2 + 3/2 * I : ℂ), 1 - I, -3 - 3 * I] ∧ T2.points = ![(-2 : ℂ), 3, -3 - 3 * I] ∧ T3.points = ![(0 : ℂ), 3, 1 - I] ∧ T4.points = ![(0 : ℂ), -2, -3/2 + 3/2 * I]) ∧
    ((I : ℂ) ∈ T1.circumsphere ∧ (I : ℂ) ∈ T2.circumsphere ∧ (I : ℂ) ∈ T3.circumsphere ∧ (I : ℂ) ∈ T4.circumsphere) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (1 - I : ℂ), -2 + 2 * I] (I : ℂ) : ℂ) ∧
    T1.orthocenter = -1/2 - 1/2 * I ∧
    T2.orthocenter = -3 + 2 * I ∧
    T3.orthocenter = 1 - 2 * I ∧
    T4.orthocenter = -3/2 + 1/2 * I ∧
    T1.orthocenter ≠ T2.orthocenter ∧
    T1.orthocenter ≠ T3.orthocenter ∧
    T1.orthocenter ≠ T4.orthocenter ∧
    T2.orthocenter ≠ T3.orthocenter ∧
    T2.orthocenter ≠ T4.orthocenter ∧
    T3.orthocenter ≠ T4.orthocenter := by
  obtain ⟨B, T1, T2, T3, T4, E, C, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩ := l14wbA_master
  refine ⟨B, T1, T2, T3, T4, E, C, ?_⟩
  refine ⟨by rw [f1, f2]; norm_num [Complex.ext_iff], o1, o2, o3, o4, ?_⟩
  rw [o1, o2, o3, o4]
  norm_num [Complex.ext_iff]

theorem l14wbP_base :
    (0 : ℂ) ≠ 1 ∧
    (0 : ℂ) ≠ I ∧
    (-I : ℂ) ≠ -1 - 2 * I ∧
    (-2 + 3 * I : ℂ) ≠ 2 + I ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (0 : ℂ), I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (-I : ℂ), -1 - 2 * I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (0 : ℂ), I]) ∧
    ((1 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (1 : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((4 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (4 : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((-I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (-I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((2 * I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (2 * I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((2 + I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ (2 + I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) := by
  have h1 : (0 : ℂ) ≠ 1 := by norm_num [Complex.ext_iff]
  have h2 : (0 : ℂ) ≠ I := by norm_num [Complex.ext_iff]
  have h3 : (-I : ℂ) ≠ -1 - 2 * I := by norm_num [Complex.ext_iff]
  have h4 : (-2 + 3 * I : ℂ) ≠ 2 + I := by norm_num [Complex.ext_iff]
  have m12 : (0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (0 : ℂ), I] := by
    rw [l14b_mem_iff h1, l14b_mem_iff h2]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m13 : (1 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (1 : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] := by
    rw [l14b_mem_iff h1, l14b_mem_iff h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m14 : (4 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (4 : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I] := by
    rw [l14b_mem_iff h1, l14b_mem_iff h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m23 : (-I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (-I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] := by
    rw [l14b_mem_iff h2, l14b_mem_iff h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m24 : (2 * I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (2 * I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I] := by
    rw [l14b_mem_iff h2, l14b_mem_iff h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have m34 : (2 + I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ (2 + I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I] := by
    rw [l14b_mem_iff h3, l14b_mem_iff h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  exact ⟨h1, h2, h3, h4,
    (by rw [l14b_parallel_iff h1 h2]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h1 h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h1 h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h2 h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h2 h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (by rw [l14b_parallel_iff h3 h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]),
    (l14b_noconc h1 h2 h3 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]) m12 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im])),
    (l14b_noconc h1 h2 h4 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]) m12 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im])),
    (l14b_noconc h1 h3 h4 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]) m13 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im])),
    (l14b_noconc h2 h3 h4 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]) m23 (by norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im])),
    m12, m13, m14, m23, m24, m34⟩

theorem l14wbP_master :
    ((0 : ℂ) ≠ 1 ∧
    (0 : ℂ) ≠ I ∧
    (-I : ℂ) ≠ -1 - 2 * I ∧
    (-2 + 3 * I : ℂ) ≠ 2 + I ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (0 : ℂ), I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (-I : ℂ), -1 - 2 * I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (0 : ℂ), I]) ∧
    ((1 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (1 : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((4 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (4 : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((-I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (-I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((2 * I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (2 * I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((2 + I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ (2 + I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-I : ℂ), 2 * I, 2 + I] ∧ T2.points = ![(1 : ℂ), 4, 2 + I] ∧ T3.points = ![(0 : ℂ), 4, 2 * I] ∧ T4.points = ![(0 : ℂ), 1, -I]) ∧
    ((1 - I : ℂ) ∈ T1.circumsphere ∧ (1 - I : ℂ) ∈ T2.circumsphere ∧ (1 - I : ℂ) ∈ T3.circumsphere ∧ (1 - I : ℂ) ∈ T4.circumsphere) ∧
    T1.circumcenter = 1/2 + 1/2 * I ∧
    T2.circumcenter = 5/2 - 1/2 * I ∧
    T3.circumcenter = 2 + I ∧
    T4.circumcenter = 1/2 - 1/2 * I ∧
    T1.orthocenter = 1 + I ∧
    T2.orthocenter = 2 + 2 * I ∧
    T3.orthocenter = 0 ∧
    T4.orthocenter = 0 ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (1 - I : ℂ) : ℂ) = 1 ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), I] (1 - I : ℂ) : ℂ) = -I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-I : ℂ), -1 - 2 * I] (1 - I : ℂ) : ℂ) = 1/2 - 1/2 * I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-2 + 3 * I : ℂ), 2 + I] (1 - I : ℂ) : ℂ) = 2 + I := by
  obtain ⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, c123, c124, c134, c234, m12, m13, m14, m23, m24, m34⟩ := l14wbP_base
  obtain ⟨hG, e12, e13, e14, e23, e24, e34⟩ := l14b_setup h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 c123 c124 c134 c234 m12 m13 m14 m23 m24 m34
  obtain ⟨T1, T2, T3, T4, e1, e2, e3, e4⟩ := l14_triangles_exist h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 c123 c124 c134 c234 m12 m13 m14 m23 m24 m34
  have e1' : T1.points = ![meet (⟨0, I - (0)⟩ : Line) (⟨-I, -1 - 2 * I - (-I)⟩ : Line), meet (⟨0, I - (0)⟩ : Line) (⟨-2 + 3 * I, 2 + I - (-2 + 3 * I)⟩ : Line), meet (⟨-I, -1 - 2 * I - (-I)⟩ : Line) (⟨-2 + 3 * I, 2 + I - (-2 + 3 * I)⟩ : Line)] := by
    rw [e1, ← e23, ← e24, ← e34]
  have e2' : T2.points = ![meet (⟨0, 1 - (0)⟩ : Line) (⟨-I, -1 - 2 * I - (-I)⟩ : Line), meet (⟨0, 1 - (0)⟩ : Line) (⟨-2 + 3 * I, 2 + I - (-2 + 3 * I)⟩ : Line), meet (⟨-I, -1 - 2 * I - (-I)⟩ : Line) (⟨-2 + 3 * I, 2 + I - (-2 + 3 * I)⟩ : Line)] := by
    rw [e2, ← e13, ← e14, ← e34]
  have e3' : T3.points = ![meet (⟨0, 1 - (0)⟩ : Line) (⟨0, I - (0)⟩ : Line), meet (⟨0, 1 - (0)⟩ : Line) (⟨-2 + 3 * I, 2 + I - (-2 + 3 * I)⟩ : Line), meet (⟨0, I - (0)⟩ : Line) (⟨-2 + 3 * I, 2 + I - (-2 + 3 * I)⟩ : Line)] := by
    rw [e3, ← e12, ← e14, ← e24]
  have e4' : T4.points = ![meet (⟨0, 1 - (0)⟩ : Line) (⟨0, I - (0)⟩ : Line), meet (⟨0, 1 - (0)⟩ : Line) (⟨-I, -1 - 2 * I - (-I)⟩ : Line), meet (⟨0, I - (0)⟩ : Line) (⟨-I, -1 - 2 * I - (-I)⟩ : Line)] := by
    rw [e4, ← e12, ← e13, ← e23]
  have hM : miquelPt (⟨0, 1 - (0)⟩ : Line) (⟨0, I - (0)⟩ : Line) (⟨-I, -1 - 2 * I - (-I)⟩ : Line) (⟨-2 + 3 * I, 2 + I - (-2 + 3 * I)⟩ : Line) = (1 - I : ℂ) := by
    rw [miquelPt, ← e12, ← e13, ← e14, ← e23, ← e24]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have hMc := l14b_miquel_mem hG e1' e2' e3' e4'
  rw [hM] at hMc
  obtain ⟨O1, O2, O3, O4, -⟩ := l14b_setupT hG e1' e2' e3' e4'
  obtain ⟨t4, t3, t2, t1⟩ := genPos_triangles hG
  have c1 : T1.circumcenter = 1/2 + 1/2 * I := by
    rw [l14b_circumcenter e1' t1, ← e23, ← e24, ← e34]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have o1 : T1.orthocenter = 1 + I := by
    rw [O1, ← e23, ← e24, ← e34]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have c2 : T2.circumcenter = 5/2 - 1/2 * I := by
    rw [l14b_circumcenter e2' t2, ← e13, ← e14, ← e34]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have o2 : T2.orthocenter = 2 + 2 * I := by
    rw [O2, ← e13, ← e14, ← e34]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have c3 : T3.circumcenter = 2 + I := by
    rw [l14b_circumcenter e3' t3, ← e12, ← e14, ← e24]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have o3 : T3.orthocenter = 0 := by
    rw [O3, ← e12, ← e14, ← e24]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have c4 : T4.circumcenter = 1/2 - 1/2 * I := by
    rw [l14b_circumcenter e4' t4, ← e12, ← e13, ← e23]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have o4 : T4.orthocenter = 0 := by
    rw [O4, ← e12, ← e13, ← e23]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have f1 : (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (1 - I : ℂ) : ℂ) = 1 := by
    rw [l14b_foot h1]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have f2 : (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), I] (1 - I : ℂ) : ℂ) = -I := by
    rw [l14b_foot h2]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have f3 : (EuclideanGeometry.orthogonalProjection line[ℝ, (-I : ℂ), -1 - 2 * I] (1 - I : ℂ) : ℂ) = 1/2 - 1/2 * I := by
    rw [l14b_foot h3]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have f4 : (EuclideanGeometry.orthogonalProjection line[ℝ, (-2 + 3 * I : ℂ), 2 + I] (1 - I : ℂ) : ℂ) = 2 + I := by
    rw [l14b_foot h4]; norm_num [Complex.ext_iff, cr, foot, ortho, circ, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  exact ⟨⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, c123, c124, c134, c234, m12, m13, m14, m23, m24, m34⟩, T1, T2, T3, T4, ⟨e1, e2, e3, e4⟩, hMc, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩

/-- Witness for `l14_miquel`: `M = 1 - I` lies on the four circumspheres, which have pairwise distinct centres; `M` is none of the six vertices. -/
theorem l14w_miquel_perp :
    ((0 : ℂ) ≠ 1 ∧
    (0 : ℂ) ≠ I ∧
    (-I : ℂ) ≠ -1 - 2 * I ∧
    (-2 + 3 * I : ℂ) ≠ 2 + I ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (0 : ℂ), I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (-I : ℂ), -1 - 2 * I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (0 : ℂ), I]) ∧
    ((1 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (1 : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((4 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (4 : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((-I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (-I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((2 * I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (2 * I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((2 + I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ (2 + I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-I : ℂ), 2 * I, 2 + I] ∧ T2.points = ![(1 : ℂ), 4, 2 + I] ∧ T3.points = ![(0 : ℂ), 4, 2 * I] ∧ T4.points = ![(0 : ℂ), 1, -I]) ∧
    ((1 - I : ℂ) ∈ T1.circumsphere ∧ (1 - I : ℂ) ∈ T2.circumsphere ∧ (1 - I : ℂ) ∈ T3.circumsphere ∧ (1 - I : ℂ) ∈ T4.circumsphere) ∧
    (1 - I : ℂ) ≠ 0 ∧
    (1 - I : ℂ) ≠ 1 ∧
    (1 - I : ℂ) ≠ 4 ∧
    (1 - I : ℂ) ≠ -I ∧
    (1 - I : ℂ) ≠ 2 * I ∧
    (1 - I : ℂ) ≠ 2 + I ∧
    T1.circumcenter ≠ T2.circumcenter ∧
    T1.circumcenter ≠ T3.circumcenter ∧
    T1.circumcenter ≠ T4.circumcenter ∧
    T2.circumcenter ≠ T3.circumcenter ∧
    T2.circumcenter ≠ T4.circumcenter ∧
    T3.circumcenter ≠ T4.circumcenter := by
  obtain ⟨B, T1, T2, T3, T4, E, C, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩ := l14wbP_master
  refine ⟨B, T1, T2, T3, T4, E, C, ?_⟩
  rw [c1, c2, c3, c4]
  norm_num [Complex.ext_iff]

/-- Witness for `l14_steiner_circle`: the four circumcentres and `M` are five pairwise distinct points. -/
theorem l14w_steiner_circle_perp :
    ((0 : ℂ) ≠ 1 ∧
    (0 : ℂ) ≠ I ∧
    (-I : ℂ) ≠ -1 - 2 * I ∧
    (-2 + 3 * I : ℂ) ≠ 2 + I ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (0 : ℂ), I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (-I : ℂ), -1 - 2 * I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (0 : ℂ), I]) ∧
    ((1 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (1 : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((4 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (4 : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((-I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (-I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((2 * I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (2 * I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((2 + I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ (2 + I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-I : ℂ), 2 * I, 2 + I] ∧ T2.points = ![(1 : ℂ), 4, 2 + I] ∧ T3.points = ![(0 : ℂ), 4, 2 * I] ∧ T4.points = ![(0 : ℂ), 1, -I]) ∧
    ((1 - I : ℂ) ∈ T1.circumsphere ∧ (1 - I : ℂ) ∈ T2.circumsphere ∧ (1 - I : ℂ) ∈ T3.circumsphere ∧ (1 - I : ℂ) ∈ T4.circumsphere) ∧
    T1.circumcenter = 1/2 + 1/2 * I ∧
    T2.circumcenter = 5/2 - 1/2 * I ∧
    T3.circumcenter = 2 + I ∧
    T4.circumcenter = 1/2 - 1/2 * I ∧
    T1.circumcenter ≠ T2.circumcenter ∧
    T1.circumcenter ≠ T3.circumcenter ∧
    T1.circumcenter ≠ T4.circumcenter ∧
    T1.circumcenter ≠ (1 - I : ℂ) ∧
    T2.circumcenter ≠ T3.circumcenter ∧
    T2.circumcenter ≠ T4.circumcenter ∧
    T2.circumcenter ≠ (1 - I : ℂ) ∧
    T3.circumcenter ≠ T4.circumcenter ∧
    T3.circumcenter ≠ (1 - I : ℂ) ∧
    T4.circumcenter ≠ (1 - I : ℂ) := by
  obtain ⟨B, T1, T2, T3, T4, E, C, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩ := l14wbP_master
  refine ⟨B, T1, T2, T3, T4, E, C, ?_⟩
  refine ⟨c1, c2, c3, c4, ?_⟩
  rw [c1, c2, c3, c4]
  norm_num [Complex.ext_iff]

/-- Witness for `l14_simson`: the four feet are explicit and pairwise distinct. -/
theorem l14w_simson_perp :
    ((0 : ℂ) ≠ 1 ∧
    (0 : ℂ) ≠ I ∧
    (-I : ℂ) ≠ -1 - 2 * I ∧
    (-2 + 3 * I : ℂ) ≠ 2 + I ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (0 : ℂ), I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (-I : ℂ), -1 - 2 * I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (0 : ℂ), I]) ∧
    ((1 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (1 : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((4 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (4 : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((-I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (-I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((2 * I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (2 * I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((2 + I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ (2 + I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-I : ℂ), 2 * I, 2 + I] ∧ T2.points = ![(1 : ℂ), 4, 2 + I] ∧ T3.points = ![(0 : ℂ), 4, 2 * I] ∧ T4.points = ![(0 : ℂ), 1, -I]) ∧
    ((1 - I : ℂ) ∈ T1.circumsphere ∧ (1 - I : ℂ) ∈ T2.circumsphere ∧ (1 - I : ℂ) ∈ T3.circumsphere ∧ (1 - I : ℂ) ∈ T4.circumsphere) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (1 - I : ℂ) : ℂ) = 1 ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), I] (1 - I : ℂ) : ℂ) = -I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-I : ℂ), -1 - 2 * I] (1 - I : ℂ) : ℂ) = 1/2 - 1/2 * I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-2 + 3 * I : ℂ), 2 + I] (1 - I : ℂ) : ℂ) = 2 + I ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (1 - I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), I] (1 - I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (1 - I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-I : ℂ), -1 - 2 * I] (1 - I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (1 - I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-2 + 3 * I : ℂ), 2 + I] (1 - I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), I] (1 - I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-I : ℂ), -1 - 2 * I] (1 - I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), I] (1 - I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-2 + 3 * I : ℂ), 2 + I] (1 - I : ℂ) : ℂ) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (-I : ℂ), -1 - 2 * I] (1 - I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (-2 + 3 * I : ℂ), 2 + I] (1 - I : ℂ) : ℂ) := by
  obtain ⟨B, T1, T2, T3, T4, E, C, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩ := l14wbP_master
  refine ⟨B, T1, T2, T3, T4, E, C, ?_⟩
  refine ⟨f1, f2, f3, f4, ?_⟩
  rw [f1, f2, f3, f4]
  norm_num [Complex.ext_iff]

/-- Witness for `l14_steiner_parallel_line`: the Simson line is a genuine line (distinct feet) and the orthocentres are not all equal (two coincide: L₁ ⟂ L₂). -/
theorem l14w_steiner_parallel_line_perp :
    ((0 : ℂ) ≠ 1 ∧
    (0 : ℂ) ≠ I ∧
    (-I : ℂ) ≠ -1 - 2 * I ∧
    (-2 + 3 * I : ℂ) ≠ 2 + I ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (0 : ℂ), I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), 1].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-I : ℂ), -1 - 2 * I] ∧
    ¬ line[ℝ, (0 : ℂ), I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    ¬ line[ℝ, (-I : ℂ), -1 - 2 * I].Parallel line[ℝ, (-2 + 3 * I : ℂ), 2 + I] ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), 1] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    (¬ ∃ z, z ∈ line[ℝ, (0 : ℂ), I] ∧ z ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ z ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((0 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (0 : ℂ) ∈ line[ℝ, (0 : ℂ), I]) ∧
    ((1 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (1 : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((4 : ℂ) ∈ line[ℝ, (0 : ℂ), 1] ∧ (4 : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((-I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (-I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I]) ∧
    ((2 * I : ℂ) ∈ line[ℝ, (0 : ℂ), I] ∧ (2 * I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I]) ∧
    ((2 + I : ℂ) ∈ line[ℝ, (-I : ℂ), -1 - 2 * I] ∧ (2 + I : ℂ) ∈ line[ℝ, (-2 + 3 * I : ℂ), 2 + I])) ∧
    ∃ T1 T2 T3 T4 : Affine.Triangle ℝ ℂ, (T1.points = ![(-I : ℂ), 2 * I, 2 + I] ∧ T2.points = ![(1 : ℂ), 4, 2 + I] ∧ T3.points = ![(0 : ℂ), 4, 2 * I] ∧ T4.points = ![(0 : ℂ), 1, -I]) ∧
    ((1 - I : ℂ) ∈ T1.circumsphere ∧ (1 - I : ℂ) ∈ T2.circumsphere ∧ (1 - I : ℂ) ∈ T3.circumsphere ∧ (1 - I : ℂ) ∈ T4.circumsphere) ∧
    (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), 1] (1 - I : ℂ) : ℂ) ≠ (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), I] (1 - I : ℂ) : ℂ) ∧
    T1.orthocenter = 1 + I ∧
    T2.orthocenter = 2 + 2 * I ∧
    T3.orthocenter = 0 ∧
    T4.orthocenter = 0 ∧
    T1.orthocenter ≠ T2.orthocenter ∧
    T1.orthocenter ≠ T3.orthocenter ∧
    T1.orthocenter ≠ T4.orthocenter ∧
    T2.orthocenter ≠ T3.orthocenter ∧
    T2.orthocenter ≠ T4.orthocenter ∧
    T3.orthocenter = T4.orthocenter := by
  obtain ⟨B, T1, T2, T3, T4, E, C, c1, c2, c3, c4, o1, o2, o3, o4, f1, f2, f3, f4⟩ := l14wbP_master
  refine ⟨B, T1, T2, T3, T4, E, C, ?_⟩
  refine ⟨by rw [f1, f2]; norm_num [Complex.ext_iff], o1, o2, o3, o4, ?_⟩
  rw [o1, o2, o3, o4]
  norm_num [Complex.ext_iff]

end QuadMiquel
