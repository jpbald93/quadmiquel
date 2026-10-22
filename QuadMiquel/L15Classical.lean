import QuadMiquel.Basic
import QuadMiquel.Algebra
import QuadMiquel.Frame
import QuadMiquel.Miquel
import QuadMiquel.Simson
import QuadMiquel.Bridge
import QuadMiquel.Parallel
import QuadMiquel.L14Miquel

/-!
# Layer 15: classical reference statements

Layer 15. These definitions and statements were written independently, from textbook statements,
by an AI model that did not see this code; they are reproduced verbatim. Each cov_* theorem proves
(or proves part of) one of them from this development.

The writer's file used the namespace `ClassicalQuadrilateral`; here it is `QuadMiquel.Classical`.
Each `cov_X` theorem has exactly the statement of the writer's `classical_X` (only the name and
the proof differ). The two construction obligations (`Configuration.vertex_exists_unique`,
`Configuration.triangle_independent`) keep the writer's statements and receive proofs. The
blocks marked "comparer" (the bridge `rl`, `genPos`, `vertex_eq`, ... and the lemmas before
the `cov_*` theorems) were added to connect the classical definitions to this development.

Writer's original header:
-/

/-!
Classical-source reconstruction of E1--E8 from writer_brief.txt alone.
Points are complex numbers, regarded as the real Euclidean affine plane.
All theorem proofs are intentionally omitted. No source-paper definitions or
statements have been consulted.

The two anchors for each line are merely a representation of an arbitrary
Euclidean line; they are not additional quadrilateral vertices or hypotheses.
-/

namespace QuadMiquel.Classical

noncomputable section

/-- OWN DEFINITION: a genuine affine line, using Mathlib's affine span. -/
def IsLine (s : AffineSubspace ℝ ℂ) : Prop :=
  ∃ a b : ℂ, a ≠ b ∧ s = line[ℝ, a, b]

/-- OWN DEFINITION: four lines in general position, represented by two distinct anchors each.
`nonparallel` and `noTriple` are exactly the two general-position requirements.
No orientation, ordering around a polygon, or metric normalization is imposed.
-/
structure Configuration where
  anchorA : Fin 4 → ℂ
  anchorB : Fin 4 → ℂ
  anchors_distinct : ∀ i, anchorA i ≠ anchorB i
  nonparallel : ∀ i j, i ≠ j →
    ¬ AffineSubspace.Parallel (line[ℝ, anchorA i, anchorB i])
      (line[ℝ, anchorA j, anchorB j])
  noTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ p : ℂ,
    ¬ (p ∈ line[ℝ, anchorA i, anchorB i] ∧
       p ∈ line[ℝ, anchorA j, anchorB j] ∧
       p ∈ line[ℝ, anchorA k, anchorB k])

namespace Configuration

/-- The represented lines; the geometry uses Mathlib affine subspaces. -/
def carrier (Q : Configuration) (i : Fin 4) : AffineSubspace ℝ ℂ :=
  line[ℝ, Q.anchorA i, Q.anchorB i]

/-! ### L15 bridge (inserted by the comparer; not part of the classical text)
Configuration line `i` as a repository `QuadMiquel.Line`. -/
def rl (Q : Configuration) (i : Fin 4) : QuadMiquel.Line := ⟨Q.anchorA i, Q.anchorB i - Q.anchorA i⟩

lemma rl_d_ne (Q : Configuration) (i : Fin 4) : (Q.rl i).d ≠ 0 :=
  sub_ne_zero.2 (Q.anchors_distinct i).symm

lemma rl_line (Q : Configuration) (i : Fin 4) :
    line[ℝ, (Q.rl i).p, (Q.rl i).p + (Q.rl i).d] = Q.carrier i := by
  simp [rl, carrier]

lemma mem_rl (Q : Configuration) (i : Fin 4) (z : ℂ) : z ∈ (Q.rl i).carrier ↔ z ∈ Q.carrier i := by
  rw [QuadMiquel.carrier_eq_line _ (Q.rl_d_ne i), rl_line]; rfl

lemma rl_cr_ne (Q : Configuration) {i j : Fin 4} (hij : i ≠ j) :
    QuadMiquel.cr (Q.rl j).d (Q.rl i).d ≠ 0 := by
  intro h0
  have := (QuadMiquel.parallel_iff_cr (Q.rl_d_ne j) (Q.rl_d_ne i)).2 h0
  simp only [rl_line] at this
  exact Q.nonparallel j i (Ne.symm hij) this

lemma genPos (Q : Configuration) : QuadMiquel.GenPos (Q.rl 0) (Q.rl 1) (Q.rl 2) (Q.rl 3) := by
  rw [QuadMiquel.genPos_iff]
  simp only [rl_line, mem_rl]
  refine ⟨⟨Q.rl_d_ne 0, Q.rl_d_ne 1, Q.rl_d_ne 2, Q.rl_d_ne 3⟩,
    ⟨Q.nonparallel 0 1 (by decide), Q.nonparallel 0 2 (by decide), Q.nonparallel 0 3 (by decide),
     Q.nonparallel 1 2 (by decide), Q.nonparallel 1 3 (by decide), Q.nonparallel 2 3 (by decide)⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨z, h⟩; exact Q.noTriple 0 1 2 (by decide) (by decide) (by decide) z h
  · rintro ⟨z, h⟩; exact Q.noTriple 0 1 3 (by decide) (by decide) (by decide) z h
  · rintro ⟨z, h⟩; exact Q.noTriple 0 2 3 (by decide) (by decide) (by decide) z h
  · rintro ⟨z, h⟩; exact Q.noTriple 1 2 3 (by decide) (by decide) (by decide) z h

/-- CONSTRUCTION OBLIGATION: distinct, nonparallel planar lines meet uniquely.
This is derived from the configuration, not an extra input hypothesis. -/
theorem vertex_exists_unique (Q : Configuration) (i j : Fin 4) (hij : i ≠ j) :
    ∃! p : ℂ, p ∈ Q.carrier i ∧ p ∈ Q.carrier j := by
  refine ⟨QuadMiquel.meet (Q.rl i) (Q.rl j), ?_, fun p hp => ?_⟩
  · have := (QuadMiquel.meet_eq_iff (Q.rl_cr_ne hij) _).2 rfl
    exact ⟨(Q.mem_rl i _).1 this.1, (Q.mem_rl j _).1 this.2⟩
  · exact (QuadMiquel.meet_eq_iff (Q.rl_cr_ne hij) p).1 ⟨(Q.mem_rl i _).2 hp.1, (Q.mem_rl j _).2 hp.2⟩

/-- OWN DEFINITION: the vertex is specified by incidence, not coordinates. -/
noncomputable def vertex (Q : Configuration) (i j : Fin 4) (hij : i ≠ j) : ℂ :=
  Classical.choose (Q.vertex_exists_unique i j hij)

/-- OWN DEFINITION: the three opposite-vertex pairs, each partitioning {0,1,2,3}.
The proof terms only certify that the two labels defining a vertex differ. -/
noncomputable def diagonalEndpoints (Q : Configuration) : Fin 3 → ℂ × ℂ :=
  ![(Q.vertex 0 1 (by decide), Q.vertex 2 3 (by decide)),
    (Q.vertex 0 2 (by decide), Q.vertex 1 3 (by decide)),
    (Q.vertex 0 3 (by decide), Q.vertex 1 2 (by decide))]

/-- The standard midpoint of each of the three diagonal segments. -/
noncomputable def diagonalMidpoint (Q : Configuration) (d : Fin 3) : ℂ :=
  midpoint ℝ (Q.diagonalEndpoints d).1 (Q.diagonalEndpoints d).2

/-- OWN DEFINITION: triangle i uses exactly the three lines other than i. -/
noncomputable def triangleVertices (Q : Configuration) : Fin 4 → Fin 3 → ℂ :=
  ![![Q.vertex 1 2 (by decide), Q.vertex 1 3 (by decide), Q.vertex 2 3 (by decide)],
    ![Q.vertex 0 2 (by decide), Q.vertex 0 3 (by decide), Q.vertex 2 3 (by decide)],
    ![Q.vertex 0 1 (by decide), Q.vertex 0 3 (by decide), Q.vertex 1 3 (by decide)],
    ![Q.vertex 0 1 (by decide), Q.vertex 0 2 (by decide), Q.vertex 1 2 (by decide)]]

/-- (comparer bridge) The classical vertex is the repository `meet`. -/
lemma vertex_eq (Q : Configuration) (i j : Fin 4) (hij : i ≠ j) :
    Q.vertex i j hij = QuadMiquel.meet (Q.rl i) (Q.rl j) := by
  have h := Classical.choose_spec (Q.vertex_exists_unique i j hij)
  exact (QuadMiquel.meet_eq_iff (Q.rl_cr_ne hij) _).1 ⟨(Q.mem_rl i _).2 h.1.1, (Q.mem_rl j _).2 h.1.2⟩

lemma tv0 (Q : Configuration) : Q.triangleVertices 0 =
    ![QuadMiquel.meet (Q.rl 1) (Q.rl 2), QuadMiquel.meet (Q.rl 1) (Q.rl 3),
      QuadMiquel.meet (Q.rl 2) (Q.rl 3)] := by simp [triangleVertices, vertex_eq]
lemma tv1 (Q : Configuration) : Q.triangleVertices 1 =
    ![QuadMiquel.meet (Q.rl 0) (Q.rl 2), QuadMiquel.meet (Q.rl 0) (Q.rl 3),
      QuadMiquel.meet (Q.rl 2) (Q.rl 3)] := by simp [triangleVertices, vertex_eq]
lemma tv2 (Q : Configuration) : Q.triangleVertices 2 =
    ![QuadMiquel.meet (Q.rl 0) (Q.rl 1), QuadMiquel.meet (Q.rl 0) (Q.rl 3),
      QuadMiquel.meet (Q.rl 1) (Q.rl 3)] := by simp [triangleVertices, vertex_eq]
lemma tv3 (Q : Configuration) : Q.triangleVertices 3 =
    ![QuadMiquel.meet (Q.rl 0) (Q.rl 1), QuadMiquel.meet (Q.rl 0) (Q.rl 2),
      QuadMiquel.meet (Q.rl 1) (Q.rl 2)] := by simp [triangleVertices, vertex_eq]

/-- CONSTRUCTION OBLIGATION: no three configuration lines are concurrent, so
these triples are affinely independent. This is not an added hypothesis. -/
theorem triangle_independent (Q : Configuration) (i : Fin 4) :
    AffineIndependent ℝ (Q.triangleVertices i) := by
  obtain ⟨t4, t3, t2, t1⟩ := QuadMiquel.genPos_triangles Q.genPos
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, tv0]; exact affineIndependent_iff_not_collinear_set.2 t1
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, tv1]; exact affineIndependent_iff_not_collinear_set.2 t2
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, tv2]; exact affineIndependent_iff_not_collinear_set.2 t3
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, tv3]; exact affineIndependent_iff_not_collinear_set.2 t4

/-- Mathlib's genuine nondegenerate triangle. -/
noncomputable def triangle (Q : Configuration) (i : Fin 4) : Affine.Triangle ℝ ℂ :=
  ⟨Q.triangleVertices i, Q.triangle_independent i⟩

/-- Mathlib's orthocenter, with no substitute coordinate definition. -/
noncomputable def orthocenter (Q : Configuration) (i : Fin 4) : ℂ :=
  Affine.Triangle.orthocenter (Q.triangle i)

/-- Mathlib's circumcircle (a sphere in the two-dimensional real plane). -/
noncomputable def circumcircle (Q : Configuration) (i : Fin 4) :
    EuclideanGeometry.Sphere ℂ :=
  Affine.Simplex.circumsphere (Q.triangle i)

noncomputable def circumcenter (Q : Configuration) (i : Fin 4) : ℂ :=
  (Q.circumcircle i).center

/-- OWN DEFINITION: the circle with the diagonal as diameter. Its center is the
Mathlib midpoint and its radius is half the distance between its endpoints. -/
noncomputable def diameterCircle (Q : Configuration) (d : Fin 3) :
    EuclideanGeometry.Sphere ℂ :=
  { center := Q.diagonalMidpoint d
    radius := dist (Q.diagonalEndpoints d).1 (Q.diagonalEndpoints d).2 / 2 }

/-- OWN DEFINITION: a Miquel point means a point on all four circumcircles.
There is deliberately no formula or arbitrary preselected Miquel point. -/
def IsMiquelPoint (Q : Configuration) (M : ℂ) : Prop :=
  ∀ i : Fin 4, M ∈ Q.circumcircle i

/-- Perpendicular foot, using Mathlib's Euclidean orthogonal projection. -/
noncomputable def foot (Q : Configuration) (M : ℂ) (i : Fin 4) : ℂ :=
  by
    letI : Nonempty (Q.carrier i) := by
      unfold carrier
      infer_instance
    exact (EuclideanGeometry.orthogonalProjection (Q.carrier i) M).val

end Configuration

/-- OWN DEFINITION: signed power of a point with respect to a circle. -/
noncomputable def power (C : EuclideanGeometry.Sphere ℂ) (p : ℂ) : ℝ :=
  dist p C.center ^ 2 - C.radius ^ 2

/-- OWN DEFINITION: the radical locus is exactly the set of equal-power points.
It is not assumed to be a line as part of this definition. -/
def radicalLocus (C D : EuclideanGeometry.Sphere ℂ) : Set ℂ :=
  {p | power C p = power D p}

/-- OWN DEFINITION: affine lines are perpendicular when all their direction
vectors have zero real inner product. IsLine is separately required at uses. -/
def Perpendicular (s t : AffineSubspace ℝ ℂ) : Prop :=
  ∀ u ∈ s.direction, ∀ v ∈ t.direction, inner ℝ u v = 0

/-! ## L15 comparison theorems (comparer-written; statements of `cov_*` copied from `classical_*`) -/

lemma range4 {α : Type*} (f : Fin 4 → α) : Set.range f = {f 0, f 1, f 2, f 3} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

lemma proj_congr {s t : AffineSubspace ℝ ℂ} (h : s = t) [Nonempty s] [Nonempty t]
    [s.direction.HasOrthogonalProjection] [t.direction.HasOrthogonalProjection] (z : ℂ) :
    (EuclideanGeometry.orthogonalProjection s z : ℂ) = EuclideanGeometry.orthogonalProjection t z := by
  subst h; rfl

namespace Configuration

lemma triangle_eq (Q : Configuration) (i : Fin 4) {a b c : ℂ} (h : Q.triangleVertices i = ![a, b, c])
    (hc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    Q.triangle i = ⟨![a, b, c], affineIndependent_iff_not_collinear_set.2 hc⟩ := by
  unfold triangle; congr 1

lemma circumcenter_eq (Q : Configuration) (i : Fin 4) {a b c : ℂ} (h : Q.triangleVertices i = ![a, b, c])
    (hc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) : Q.circumcenter i = QuadMiquel.circ a b c := by
  rw [QuadMiquel.circ_eq_circumcenter hc, circumcenter, circumcircle, Q.triangle_eq i h hc,
    Affine.Simplex.circumsphere_center]

lemma mem_circumcircle_iff (Q : Configuration) (i : Fin 4) {a b c : ℂ} (h : Q.triangleVertices i = ![a, b, c])
    (hc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) (z : ℂ) :
    z ∈ Q.circumcircle i ↔ z ∈ Metric.sphere (QuadMiquel.circ a b c) (dist a (QuadMiquel.circ a b c)) := by
  rw [circumcircle, Q.triangle_eq i h hc, EuclideanGeometry.mem_sphere, Metric.mem_sphere,
    Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius,
    ← Affine.Simplex.dist_circumcenter_eq_circumradius _ 0, ← QuadMiquel.circ_eq_circumcenter hc]
  rfl

lemma orthocenter_eq (Q : Configuration) (i : Fin 4) {a b c : ℂ} (h : Q.triangleVertices i = ![a, b, c])
    (hc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) : Q.orthocenter i = QuadMiquel.ortho a b c := by
  rw [QuadMiquel.ortho_eq_orthocenter hc, orthocenter, Q.triangle_eq i h hc]

lemma foot_eq (Q : Configuration) (M : ℂ) (i : Fin 4) : Q.foot M i = QuadMiquel.foot M (Q.rl i) := by
  rw [QuadMiquel.foot_eq_orthogonalProjection _ _ (Q.rl_d_ne i)]
  have : Nonempty (Q.carrier i) := by unfold carrier; infer_instance
  unfold foot
  exact proj_congr (Q.rl_line i).symm M

lemma foot_mem (Q : Configuration) (M : ℂ) (i : Fin 4) : Q.foot M i ∈ Q.carrier i := by
  unfold foot
  exact Subtype.property _

lemma miquel_iff (Q : Configuration) (z : ℂ) : Q.IsMiquelPoint z ↔
    z ∈ Metric.sphere (QuadMiquel.circ (QuadMiquel.meet (Q.rl 1) (Q.rl 2)) (QuadMiquel.meet (Q.rl 1) (Q.rl 3)) (QuadMiquel.meet (Q.rl 2) (Q.rl 3)))
      (dist (QuadMiquel.meet (Q.rl 1) (Q.rl 2)) (QuadMiquel.circ (QuadMiquel.meet (Q.rl 1) (Q.rl 2)) (QuadMiquel.meet (Q.rl 1) (Q.rl 3)) (QuadMiquel.meet (Q.rl 2) (Q.rl 3)))) ∧
    z ∈ Metric.sphere (QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.meet (Q.rl 0) (Q.rl 3)) (QuadMiquel.meet (Q.rl 2) (Q.rl 3)))
      (dist (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.meet (Q.rl 0) (Q.rl 3)) (QuadMiquel.meet (Q.rl 2) (Q.rl 3)))) ∧
    z ∈ Metric.sphere (QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.meet (Q.rl 0) (Q.rl 3)) (QuadMiquel.meet (Q.rl 1) (Q.rl 3)))
      (dist (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.meet (Q.rl 0) (Q.rl 3)) (QuadMiquel.meet (Q.rl 1) (Q.rl 3)))) ∧
    z ∈ Metric.sphere (QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.meet (Q.rl 1) (Q.rl 2)))
      (dist (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.meet (Q.rl 1) (Q.rl 2)))) := by
  obtain ⟨t4, t3, t2, t1⟩ := QuadMiquel.genPos_triangles Q.genPos
  rw [← Q.mem_circumcircle_iff 0 Q.tv0 t1, ← Q.mem_circumcircle_iff 1 Q.tv1 t2,
    ← Q.mem_circumcircle_iff 2 Q.tv2 t3, ← Q.mem_circumcircle_iff 3 Q.tv3 t4]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i
    exacts [h0, h1, h2, h3]

/-- The repository's Miquel point is a classical Miquel point. -/
lemma miquelPt_isMiquel (Q : Configuration) :
    Q.IsMiquelPoint (QuadMiquel.miquelPt (Q.rl 0) (Q.rl 1) (Q.rl 2) (Q.rl 3)) :=
  (Q.miquel_iff _).2 (QuadMiquel.miquel Q.genPos)

/-- Every classical Miquel point is the repository's `miquelPt`. -/
lemma eq_miquelPt (Q : Configuration) {M : ℂ} (hM : Q.IsMiquelPoint M) :
    M = QuadMiquel.miquelPt (Q.rl 0) (Q.rl 1) (Q.rl 2) (Q.rl 3) := by
  obtain ⟨h1, -, h3, h4⟩ := (Q.miquel_iff M).1 hM
  exact QuadMiquel.miquelPt_unique Q.genPos h4 h3 h1

lemma range_O (Q : Configuration) : Set.range Q.circumcenter =
    {QuadMiquel.circ (QuadMiquel.meet (Q.rl 1) (Q.rl 2)) (QuadMiquel.meet (Q.rl 1) (Q.rl 3)) (QuadMiquel.meet (Q.rl 2) (Q.rl 3)),
     QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.meet (Q.rl 0) (Q.rl 3)) (QuadMiquel.meet (Q.rl 2) (Q.rl 3)),
     QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.meet (Q.rl 0) (Q.rl 3)) (QuadMiquel.meet (Q.rl 1) (Q.rl 3)),
     QuadMiquel.circ (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.meet (Q.rl 1) (Q.rl 2))} := by
  obtain ⟨t4, t3, t2, t1⟩ := QuadMiquel.genPos_triangles Q.genPos
  rw [range4, Q.circumcenter_eq 0 Q.tv0 t1, Q.circumcenter_eq 1 Q.tv1 t2, Q.circumcenter_eq 2 Q.tv2 t3,
    Q.circumcenter_eq 3 Q.tv3 t4]

lemma range_H (Q : Configuration) : Set.range Q.orthocenter =
    {QuadMiquel.ortho (QuadMiquel.meet (Q.rl 1) (Q.rl 2)) (QuadMiquel.meet (Q.rl 1) (Q.rl 3)) (QuadMiquel.meet (Q.rl 2) (Q.rl 3)),
     QuadMiquel.ortho (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.meet (Q.rl 0) (Q.rl 3)) (QuadMiquel.meet (Q.rl 2) (Q.rl 3)),
     QuadMiquel.ortho (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.meet (Q.rl 0) (Q.rl 3)) (QuadMiquel.meet (Q.rl 1) (Q.rl 3)),
     QuadMiquel.ortho (QuadMiquel.meet (Q.rl 0) (Q.rl 1)) (QuadMiquel.meet (Q.rl 0) (Q.rl 2)) (QuadMiquel.meet (Q.rl 1) (Q.rl 2))} := by
  obtain ⟨t4, t3, t2, t1⟩ := QuadMiquel.genPos_triangles Q.genPos
  rw [range4, Q.orthocenter_eq 0 Q.tv0 t1, Q.orthocenter_eq 1 Q.tv1 t2, Q.orthocenter_eq 2 Q.tv2 t3,
    Q.orthocenter_eq 3 Q.tv3 t4]

lemma range_F (Q : Configuration) (M : ℂ) : Set.range (Q.foot M) =
    {QuadMiquel.foot M (Q.rl 0), QuadMiquel.foot M (Q.rl 1), QuadMiquel.foot M (Q.rl 2),
      QuadMiquel.foot M (Q.rl 3)} := by
  rw [range4, Q.foot_eq, Q.foot_eq, Q.foot_eq, Q.foot_eq]

end Configuration

open QuadMiquel.Classical.Configuration

-- AMBIGUOUS: "one common point" could mean a unique common point (∃!).
-- E5 uses existence (∃), the literal shared-point assertion; subsequent results
-- quantify over every point satisfying the defining incidence property.
/-- E5, Miquel: there exists a point on all four circumcircles. -/
theorem cov_E5_a (Q : Configuration) :
    ∃ M : ℂ, Q.IsMiquelPoint M := ⟨_, Q.miquelPt_isMiquel⟩

/-- E5, stronger (∃!) reading, also covered by the repository (`miquelPt_unique`). -/
theorem cov_E5_a_unique (Q : Configuration) :
    ∃! M : ℂ, Q.IsMiquelPoint M :=
  ⟨_, Q.miquelPt_isMiquel, fun _ h => Q.eq_miquelPt h⟩

/-- E6, Steiner circle: the four circumcentres and any Miquel point are cospherical,
i.e. lie on one circle in the real Euclidean plane. -/
theorem cov_E6_a (Q : Configuration) (M : ℂ) (hM : Q.IsMiquelPoint M) :
    EuclideanGeometry.Cospherical (insert M (Set.range Q.circumcenter)) := by
  refine (QuadMiquel.steiner_circle Q.genPos).subset ?_
  rw [Q.range_O, Q.eq_miquelPt hM]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
  tauto

/-- E7: the perpendicular feet of a Miquel point onto all four lines are collinear. -/
theorem cov_E7_a (Q : Configuration) (M : ℂ) (hM : Q.IsMiquelPoint M) :
    Collinear ℝ (Set.range (Q.foot M)) := by
  rw [Q.range_F, Q.eq_miquelPt hM]; exact QuadMiquel.simson Q.genPos

/-- E7(b), repository part: for a Miquel point, the feet are distinct (`simson_feet_ne`). -/
theorem cov_E7_b_part (Q : Configuration) (M : ℂ) (hM : Q.IsMiquelPoint M) :
    ∃ i j : Fin 4, Q.foot M i ≠ Q.foot M j := by
  refine ⟨0, 1, ?_⟩
  rw [Q.foot_eq, Q.foot_eq, Q.eq_miquelPt hM]; exact (QuadMiquel.simson_feet_ne Q.genPos).1

/-- E7(b), full classical statement (any point `M`): NEW PROOF from `noTriple`. -/
theorem cov_E7_b (Q : Configuration) (M : ℂ) :
    ∃ i j : Fin 4, Q.foot M i ≠ Q.foot M j := by
  by_contra hc
  push Not at hc
  exact Q.noTriple 0 1 2 (by decide) (by decide) (by decide) (Q.foot M 0)
    ⟨Q.foot_mem M 0, hc 0 1 ▸ Q.foot_mem M 1, hc 0 2 ▸ Q.foot_mem M 2⟩

-- AMBIGUOUS: "parallel" is taken in Mathlib's affine-subspace sense, allowing
-- coincident lines; "strictly parallel" would additionally require distinctness.
/-- E8, Steiner: genuine Simson and orthocentre lines exist and are parallel.
Their existence is a conclusion, not an additional geometric hypothesis. -/
theorem cov_E8_a (Q : Configuration) (M : ℂ) (hM : Q.IsMiquelPoint M) :
    ∃ s o : AffineSubspace ℝ ℂ, IsLine s ∧ IsLine o ∧
      (∀ i : Fin 4, Q.foot M i ∈ s) ∧
      (∀ i : Fin 4, Q.orthocenter i ∈ o) ∧
      AffineSubspace.Parallel s o := by
  have hF : Q.foot M 0 ≠ Q.foot M 1 := by
    rw [Q.foot_eq, Q.foot_eq, Q.eq_miquelPt hM]; exact (QuadMiquel.simson_feet_ne Q.genPos).1
  have hHc : Collinear ℝ (Set.range Q.orthocenter) := by
    rw [Q.range_H]; exact QuadMiquel.orthocentres_collinear' Q.genPos
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 4, Q.orthocenter i ≠ Q.orthocenter j := by
    by_contra hc; push Not at hc
    apply QuadMiquel.orthocentres_not_all_eq' Q.genPos
    obtain ⟨t4, t3, t2, t1⟩ := QuadMiquel.genPos_triangles Q.genPos
    have h03 := hc 0 3
    have h13 := hc 1 3
    have h23 := hc 2 3
    simp only [Q.orthocenter_eq 0 Q.tv0 t1, Q.orthocenter_eq 1 Q.tv1 t2, Q.orthocenter_eq 2 Q.tv2 t3,
      Q.orthocenter_eq 3 Q.tv3 t4] at h03 h13 h23
    exact ⟨h03, h13, h23⟩
  have hFc := cov_E7_a Q M hM
  refine ⟨line[ℝ, Q.foot M 0, Q.foot M 1], line[ℝ, Q.orthocenter i, Q.orthocenter j],
    ⟨_, _, hF, rfl⟩, ⟨_, _, hij, rfl⟩, fun k => ?_, fun k => ?_, ?_⟩
  · exact hFc.mem_affineSpan_of_mem_of_ne (Set.mem_range_self 0) (Set.mem_range_self 1)
      (Set.mem_range_self k) hF
  · exact hHc.mem_affineSpan_of_mem_of_ne (Set.mem_range_self i) (Set.mem_range_self j)
      (Set.mem_range_self k) hij
  · rw [hHc.affineSpan_eq_of_ne (Set.mem_range_self i) (Set.mem_range_self j) hij, Q.range_H,
      Q.foot_eq, Q.foot_eq, Q.eq_miquelPt hM]
    exact QuadMiquel.steiner_parallel_line Q.genPos


end

end QuadMiquel.Classical
