import Mathlib

/-!
# Algebraic core for the circle side of the complete quadrilateral

Normalised frame: `A₁₂ = 0`, `A₁₃ = u`, `A₂₃ = v`, `A₁₄ = s u`, `A₂₄ = t v`. The conjugates of
`u v` are independent atoms `U V`, and the (real) parameters `s t` are complex numbers here, so
every lemma is an identity of rational functions over `ℂ`. The lemmas are instantiated in
`QuadMiquel.Miquel` with `U = conj u`, `V = conj v` and real `s t`.
-/

namespace QuadMiquel

noncomputable section

/-- The circumcentre formula of `circ`, with the conjugates as separate arguments. -/
def circC (a A b B c C : ℂ) : ℂ :=
  a + ((b - a) * (B - A) * (c - a) - (c - a) * (C - A) * (b - a)) /
    ((B - A) * (c - a) - (b - a) * (C - A))

/-- The foot of the perpendicular from `z` to the line `x y`, with conjugates as arguments. -/
def footC (z Z x X y Y : ℂ) : ℂ := x + ((z - x) + (y - x) * (Z - X) / (Y - X)) / 2

/-- The vertex `A₃₄` in the normalised frame. -/
def qA34 (u v s t : ℂ) : ℂ := (s * t * u - s * t * v - s * u + t * v) / (t - s)

/-- The Miquel point in the normalised frame. -/
def qM (u v s t : ℂ) : ℂ := u * v * (s - t) / (s * u - t * v - u + v)

/-- The circumcentre of `T₁` in the normalised frame. -/
def qO1 (u U v V s t : ℂ) : ℂ :=
  v * (U * s * t * u - U * s * t * v - U * s * u + U * t * v + V * s * u - V * t ^ 2 * u
    + V * t ^ 2 * v - V * t * v) / ((s - t) * (V * u - U * v))

/-- The circumcentre of `T₂` in the normalised frame. -/
def qO2 (u U v V s t : ℂ) : ℂ :=
  u * (U * s ^ 2 * u - U * s ^ 2 * v - U * s * u + U * t * v - V * s * t * u + V * s * t * v
    + V * s * u - V * t * v) / ((s - t) * (V * u - U * v))

/-- The circumcentre of `T₃` in the normalised frame. -/
def qO3 (u U v V s t : ℂ) : ℂ := -u * v * (U * s - V * t) / (V * u - U * v)

/-- The circumcentre of `T₄` in the normalised frame. -/
def qO4 (u U v V : ℂ) : ℂ := -u * v * (U - V) / (V * u - U * v)

/-- The centre of the Steiner circle in the normalised frame. -/
def qC (u U v V s t : ℂ) : ℂ :=
  -u * v * (U ^ 2 * s ^ 2 * u - U ^ 2 * s ^ 2 * v - U ^ 2 * s * u + U ^ 2 * t * v
    - 2 * U * V * s * t * u + 2 * U * V * s * t * v + 2 * U * V * s * u - 2 * U * V * t * v
    - V ^ 2 * s * u + V ^ 2 * t ^ 2 * u - V ^ 2 * t ^ 2 * v + V ^ 2 * t * v)
    / ((s - t) * (V * u - U * v) ^ 2)

/-- The common direction of the Simson line in the normalised frame. -/
def qW (u U v V s t : ℂ) : ℂ := (V * u - U * v) / (2 * (s * U - t * V - U + V))

theorem fr_one {p q n d x P Q N D X : ℂ} (hq : q ≠ 0) (hd : d ≠ 0) (hQ : Q ≠ 0) (hD : D ≠ 0)
    (h : (p * d - q * n) * (P * D - Q * N) = (x * d - n) * (X * D - N) * (q * Q)) :
    (p / q - n / d) * (P / Q - N / D) = (x - n / d) * (X - N / D) := by
  field_simp
  linear_combination h

theorem fr_zero {p q n d P Q N D : ℂ} (hq : q ≠ 0) (hd : d ≠ 0) (hQ : Q ≠ 0) (hD : D ≠ 0)
    (h : (p * d - q * n) * (P * D - Q * N) = n * N * (q * Q)) :
    (p / q - n / d) * (P / Q - N / D) = (0 - n / d) * (0 - N / D) := by
  field_simp
  linear_combination h

theorem fr_frac {p q n d x y P Q N D X Y : ℂ} (hq : q ≠ 0) (hd : d ≠ 0) (hy : y ≠ 0)
    (hQ : Q ≠ 0) (hD : D ≠ 0) (hY : Y ≠ 0)
    (h : (p * d - q * n) * (P * D - Q * N) * (y * Y) = (x * d - y * n) * (X * D - Y * N) * (q * Q)) :
    (p / q - n / d) * (P / Q - N / D) = (x / y - n / d) * (X / Y - N / D) := by
  field_simp
  linear_combination h

variable {u U v V s t : ℂ}

theorem neg_K (hK : V * u - U * v ≠ 0) : v * U - u * V ≠ 0 := fun h => hK (by linear_combination -h)

theorem circC_spec {a A b B c C : ℂ} (h : (B - A) * (c - a) - (b - a) * (C - A) ≠ 0)
    (h' : (b - a) * (C - A) - (B - A) * (c - a) ≠ 0) :
    (b - circC a A b B c C) * (B - circC A a B b C c) = (a - circC a A b B c C) * (A - circC A a B b C c) ∧
    (c - circC a A b B c C) * (C - circC A a B b C c) = (a - circC a A b B c C) * (A - circC A a B b C c) := by
  unfold circC
  constructor <;> (field_simp; ring)

theorem qA34_sub_u (hst : t - s ≠ 0) : qA34 u v s t - u = t * (s - 1) * (u - v) / (t - s) := by
  unfold qA34; field_simp; ring

theorem qA34_sub_v (hst : t - s ≠ 0) : qA34 u v s t - v = s * (t - 1) * (u - v) / (t - s) := by
  unfold qA34; field_simp; ring

/-- Solving for `A₃₄` from its incidences with `L₃` (through `u v`) and `L₄` (through `s u, t v`). -/
theorem solve_A34 {z Z : ℂ} (hK : V * u - U * v ≠ 0) (hs : s ≠ 0) (hs1 : s - 1 ≠ 0) (huv : u - v ≠ 0)
    (e1 : (V - U) * (z - u) = (v - u) * (Z - U))
    (e2 : (t * V - s * U) * (z - s * u) = (t * v - s * u) * (Z - s * U)) :
    t - s ≠ 0 ∧ z = qA34 u v s t := by
  have key : (t - s) * (V * u - U * v) * z - (V * u - U * v) * (s * t * u - s * t * v - s * u + t * v)
      = 0 := by linear_combination (t * v - s * u) * e1 - (v - u) * e2
  have hts : t - s ≠ 0 := by
    intro h0
    have h1 : (V * u - U * v) * (s * (s - 1) * (u - v)) = 0 := by
      linear_combination -key + ((V * u - U * v) * z - (V * u - U * v) * (s * u - s * v + v)) * h0
    simp_all
  refine ⟨hts, ?_⟩
  unfold qA34
  rw [eq_div_iff hts]
  apply mul_left_cancel₀ hK
  linear_combination key

theorem circC_T4 (hK : V * u - U * v ≠ 0) : circC 0 0 u U v V = qO4 u U v V := by
  have hd : (U - 0) * (v - 0) - (u - 0) * (V - 0) = -(V * u - U * v) := by ring
  unfold circC qO4; rw [hd]; field_simp; ring

theorem circC_T3 (hK : V * u - U * v ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    circC 0 0 (s * u) (s * U) (t * v) (t * V) = qO3 u U v V s t := by
  have hd : (s * U - 0) * (t * v - 0) - (s * u - 0) * (t * V - 0) = -(s * t * (V * u - U * v)) := by
    ring
  unfold circC qO3; rw [hd]; field_simp; ring

theorem circC_eq {a A b B c C o : ℂ} (hd : (B - A) * (c - a) - (b - a) * (C - A) ≠ 0)
    (h : (b - a) * (B - A) * (c - a) - (c - a) * (C - A) * (b - a) =
      (o - a) * ((B - A) * (c - a) - (b - a) * (C - A))) :
    circC a A b B c C = o := by
  unfold circC; rw [h, mul_div_assoc, div_self hd]; ring

/-- Circumcentre of `a, a + β, a + (p / q) γ` with conjugate data. -/
theorem circC_scaled {a A β B γ G p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hD : B * γ - β * G ≠ 0) :
    circC a A (a + β) (A + B) (a + p / q * γ) (A + p / q * G) =
      a + (β * B * γ * q - p * γ * G * β) / (q * (B * γ - β * G)) := by
  unfold circC
  have h1 : a + β - a = β := by ring
  have h2 : A + B - A = B := by ring
  have h3 : a + p / q * γ - a = p / q * γ := by ring
  have h4 : A + p / q * G - A = p / q * G := by ring
  rw [h1, h2, h3, h4]
  congr 1
  field_simp

theorem add_div_eq {a N D x y : ℂ} (hD : D ≠ 0) (hy : y ≠ 0) (h : (a * D + N) * y = x * D) :
    a + N / D = x / y := by
  have e : a + N / D = (a * D + N) / D := by field_simp
  rw [e, div_eq_div_iff hD hy]
  linear_combination h

theorem circC_T2 (hK : V * u - U * v ≠ 0) (ht : t ≠ 0) (hs1 : s - 1 ≠ 0) (hst : t - s ≠ 0) :
    circC u U (s * u) (s * U) (qA34 u v s t) (qA34 U V s t) = qO2 u U v V s t := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have e1 : s * u = u + (s - 1) * u := by ring
  have e2 : s * U = U + (s - 1) * U := by ring
  have e3 : qA34 u v s t = u + t * (s - 1) / (t - s) * (u - v) := by
    unfold qA34; field_simp; ring
  have e4 : qA34 U V s t = U + t * (s - 1) / (t - s) * (U - V) := by
    unfold qA34; field_simp; ring
  have hD : (s - 1) * U * (u - v) - (s - 1) * u * (U - V) ≠ 0 := by
    have : (s - 1) * U * (u - v) - (s - 1) * u * (U - V) = (s - 1) * (V * u - U * v) := by ring
    rw [this]; simp [*]
  rw [e1, e2, e3, e4, circC_scaled (by simp [*]) hst hD]
  unfold qO2
  exact add_div_eq (mul_ne_zero hst hD) (mul_ne_zero hts hK) (by ring)

theorem circC_T1 (hK : V * u - U * v ≠ 0) (hs : s ≠ 0) (ht1 : t - 1 ≠ 0) (hst : t - s ≠ 0) :
    circC v V (t * v) (t * V) (qA34 u v s t) (qA34 U V s t) = qO1 u U v V s t := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have e1 : t * v = v + (t - 1) * v := by ring
  have e2 : t * V = V + (t - 1) * V := by ring
  have e3 : qA34 u v s t = v + s * (t - 1) / (t - s) * (u - v) := by
    unfold qA34; field_simp; ring
  have e4 : qA34 U V s t = V + s * (t - 1) / (t - s) * (U - V) := by
    unfold qA34; field_simp; ring
  have hD : (t - 1) * V * (u - v) - (t - 1) * v * (U - V) ≠ 0 := by
    have : (t - 1) * V * (u - v) - (t - 1) * v * (U - V) = (t - 1) * (V * u - U * v) := by ring
    rw [this]; simp [*]
  rw [e1, e2, e3, e4, circC_scaled (by simp [*]) hst hD]
  unfold qO1
  exact add_div_eq (mul_ne_zero hst hD) (mul_ne_zero hts hK) (by ring)

/-! ### The Miquel point lies on the four circumcircles -/

theorem miq1 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) :
    (qM u v s t - qO1 u U v V s t) * (qM U V s t - qO1 U u V v s t) =
      (v - qO1 u U v V s t) * (V - qO1 U u V v s t) := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  exact fr_one hD (mul_ne_zero hts hK) hE (mul_ne_zero hts (neg_K hK)) (by ring)

theorem miq2 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) :
    (qM u v s t - qO2 u U v V s t) * (qM U V s t - qO2 U u V v s t) =
      (u - qO2 u U v V s t) * (U - qO2 U u V v s t) := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  exact fr_one hD (mul_ne_zero hts hK) hE (mul_ne_zero hts (neg_K hK)) (by ring)

theorem miq3 (hK : V * u - U * v ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) :
    (qM u v s t - qO3 u U v V s t) * (qM U V s t - qO3 U u V v s t) =
      (0 - qO3 u U v V s t) * (0 - qO3 U u V v s t) := by
  exact fr_zero hD hK hE (neg_K hK) (by ring)

theorem miq4 (hK : V * u - U * v ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) :
    (qM u v s t - qO4 u U v V) * (qM U V s t - qO4 U u V v) =
      (0 - qO4 u U v V) * (0 - qO4 U u V v) := by
  exact fr_zero hD hK hE (neg_K hK) (by ring)

/-! ### The Steiner circle -/

theorem stein1 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) :
    (qO1 u U v V s t - qC u U v V s t) * (qO1 U u V v s t - qC U u V v s t) =
      (qO4 u U v V - qC u U v V s t) * (qO4 U u V v - qC U u V v s t) := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have hK' := neg_K hK
  exact fr_frac (mul_ne_zero hts hK) (mul_ne_zero hts (pow_ne_zero 2 hK)) hK
    (mul_ne_zero hts hK') (mul_ne_zero hts (pow_ne_zero 2 hK')) hK' (by ring)

theorem stein2 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) :
    (qO2 u U v V s t - qC u U v V s t) * (qO2 U u V v s t - qC U u V v s t) =
      (qO4 u U v V - qC u U v V s t) * (qO4 U u V v - qC U u V v s t) := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have hK' := neg_K hK
  exact fr_frac (mul_ne_zero hts hK) (mul_ne_zero hts (pow_ne_zero 2 hK)) hK
    (mul_ne_zero hts hK') (mul_ne_zero hts (pow_ne_zero 2 hK')) hK' (by ring)

theorem stein3 (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) :
    (qO3 u U v V s t - qC u U v V s t) * (qO3 U u V v s t - qC U u V v s t) =
      (qO4 u U v V - qC u U v V s t) * (qO4 U u V v - qC U u V v s t) := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have hK' := neg_K hK
  exact fr_frac hK (mul_ne_zero hts (pow_ne_zero 2 hK)) hK
    hK' (mul_ne_zero hts (pow_ne_zero 2 hK')) hK' (by ring)

theorem steinM (hK : V * u - U * v ≠ 0) (hst : t - s ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) :
    (qM u v s t - qC u U v V s t) * (qM U V s t - qC U u V v s t) =
      (qO4 u U v V - qC u U v V s t) * (qO4 U u V v - qC U u V v s t) := by
  have hts : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have hK' := neg_K hK
  exact fr_frac hD (mul_ne_zero hts (pow_ne_zero 2 hK)) hK
    hE (mul_ne_zero hts (pow_ne_zero 2 hK')) hK' (by ring)

/-! ### The Simson line -/

theorem simF2 (hK : V * u - U * v ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) (hu : u ≠ 0) (hU : U ≠ 0) (hv : v ≠ 0) (hV : V ≠ 0) :
    footC (qM u v s t) (qM U V s t) 0 0 v V - footC (qM u v s t) (qM U V s t) 0 0 u U =
      -(s - t) * qW u U v V s t := by
  unfold footC qM qW
  field_simp
  ring

theorem simF3 (hK : V * u - U * v ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) (hu : u ≠ 0) (hU : U ≠ 0) (huv : v - u ≠ 0) (hUV : V - U ≠ 0) :
    footC (qM u v s t) (qM U V s t) u U v V - footC (qM u v s t) (qM U V s t) 0 0 u U =
      -(s - 1) * qW u U v V s t := by
  unfold footC qM qW
  field_simp
  ring

theorem simF4 (hK : V * u - U * v ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) (hu : u ≠ 0) (hU : U ≠ 0)
    (h4 : t * v - s * u ≠ 0) (h4' : t * V - s * U ≠ 0) :
    footC (qM u v s t) (qM U V s t) (s * u) (s * U) (t * v) (t * V) -
      footC (qM u v s t) (qM U V s t) 0 0 u U = -(t * (s - 1)) * qW u U v V s t := by
  unfold footC qM qW
  field_simp
  ring

/-! ### Steiner's parallel -/

theorem dH34 (hK : V * u - U * v ≠ 0) :
    (s * u + t * v - 2 * qO3 u U v V s t) - (u + v - 2 * qO4 u U v V) =
      (U * v + V * u) * (s * u - t * v - u + v) / (V * u - U * v) := by
  have h3 : qO3 u U v V s t * (V * u - U * v) = -u * v * (U * s - V * t) := by
    unfold qO3; exact div_mul_cancel₀ _ hK
  have h4 : qO4 u U v V * (V * u - U * v) = -u * v * (U - V) := by
    unfold qO4; exact div_mul_cancel₀ _ hK
  rw [eq_div_iff hK]
  linear_combination (-2) * h3 + 2 * h4

theorem par34 (hK : V * u - U * v ≠ 0) (hD : s * u - t * v - u + v ≠ 0)
    (hE : s * U - t * V - U + V ≠ 0) :
    qW U u V v s t * ((s * u + t * v - 2 * qO3 u U v V s t) - (u + v - 2 * qO4 u U v V)) -
      qW u U v V s t * ((s * U + t * V - 2 * qO3 U u V v s t) - (U + V - 2 * qO4 U u V v)) = 0 := by
  have hK' := neg_K hK
  rw [dH34 hK, dH34 hK']
  unfold qW
  rw [div_mul_div_comm, div_mul_div_comm, sub_eq_zero, div_eq_div_iff (by simp [*]) (by simp [*])]
  ring

end
end QuadMiquel
