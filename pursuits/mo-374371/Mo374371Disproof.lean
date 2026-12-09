import Mathlib

/-!
# Disproof of the self-duality conjecture for elementary symmetric cones

For `n = 4`, `k = 3`, no inner product of the form proposed in
MathOverflow 374371 makes the cone self-dual.
-/

namespace Mo374371

abbrev R4 := Fin 4 → ℝ

def e1 (x : R4) : ℝ := x 0 + x 1 + x 2 + x 3
def e2 (x : R4) : ℝ :=
  x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3
def e3 (x : R4) : ℝ :=
  x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3

def Gamma (x : R4) : Prop := 0 ≤ e1 x ∧ 0 ≤ e2 x ∧ 0 ≤ e3 x

def dot (x y : R4) : ℝ := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3
def pairing (α : ℝ) (x y : R4) : ℝ := dot x y + α * e1 x * e1 y
def InDual (α : ℝ) (z : R4) : Prop := ∀ x, Gamma x → 0 ≤ pairing α z x
def SelfDual (α : ℝ) : Prop := ∀ z, Gamma z ↔ InDual α z

lemma pair_sum_nonneg {a b c d : ℝ}
    (h1 : 0 ≤ a + b + c + d)
    (h2 : 0 ≤ a*b + a*c + a*d + b*c + b*d + c*d)
    (h3 : 0 ≤ a*b*c + a*b*d + a*c*d + b*c*d) :
    0 ≤ c + d := by
  by_contra hn
  have hB : c + d < 0 := lt_of_not_ge hn
  let A : ℝ := a + b
  let B : ℝ := c + d
  let p : ℝ := a * b
  let q : ℝ := c * d
  have hA : 0 < A := by
    dsimp [A, B] at *
    linarith
  have h2' : 0 ≤ p + q + A * B := by
    dsimp [p, q, A, B]
    nlinarith [h2]
  have h3' : 0 ≤ p * B + q * A := by
    dsimp [p, q, A, B]
    nlinarith [h3]
  have hp : -q - A * B ≤ p := by linarith [h2']
  have hpb : p * B ≤ (-q - A * B) * B :=
    mul_le_mul_of_nonpos_right hp (le_of_lt hB)
  have hnonneg : 0 ≤ q * (A - B) - A * B^2 := by
    nlinarith [h3', hpb]
  have hq : 4 * q ≤ B^2 := by
    dsimp [q, B]
    nlinarith [sq_nonneg (c - d)]
  have hAB : 0 ≤ A - B := by linarith
  have hqmul : 4 * q * (A - B) ≤ B^2 * (A - B) :=
    mul_le_mul_of_nonneg_right hq hAB
  have hthree : 0 < 3 * A + B := by linarith
  have hBsq : 0 < B^2 := sq_pos_of_neg hB
  have hprod : 0 < B^2 * (3 * A + B) := mul_pos hBsq hthree
  nlinarith [hnonneg, hqmul, hprod]

lemma gamma_pair_sum (x : R4) (hx : Gamma x) : 0 ≤ x 2 + x 3 := by
  rcases hx with ⟨h1, h2, h3⟩
  exact pair_sum_nonneg (a := x 0) (b := x 1) (c := x 2) (d := x 3)
    (by simpa [e1] using h1) (by simpa [e2] using h2) (by simpa [e3] using h3)

theorem no_self_dual_parameter : ¬ ∃ α : ℝ, SelfDual α := by
  rintro ⟨α, hself⟩
  let u : R4 := ![0, 0, 0, 1]
  let v : R4 := ![3/8, 3/8, 3/8, -1/8]
  have hu : Gamma u := by
    norm_num [Gamma, e1, e2, e3, u, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
  have hv : Gamma v := by
    norm_num [Gamma, e1, e2, e3, v, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
  have hαdual : InDual α u := (hself u).mp hu
  have hαeval := hαdual v hv
  have hα : (1 : ℝ) / 8 ≤ α := by
    norm_num [pairing, dot, e1, u, v, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hαeval
    linarith
  have hden : 0 < 1 + 4 * α := by linarith
  let c : ℝ := (2 * α) / (1 + 4 * α)
  have hc0 : 0 < c := by
    dsimp [c]
    positivity
  have hc2 : c < 1 / 2 := by
    dsimp [c]
    apply (div_lt_iff₀ hden).2
    nlinarith
  let z : R4 := ![-c, -c, 1-c, 1-c]
  have hzdual : InDual α z := by
    intro x hx
    have hpair := gamma_pair_sum x hx
    have hcEq : c * (1 + 4 * α) = 2 * α := by
      dsimp [c]
      field_simp
    have hcoef : -c + α * (2 - 4*c) = 0 := by nlinarith [hcEq]
    have hpairing : pairing α z x =
        (x 2 + x 3) + (-c + α * (2 - 4*c)) * (x 0 + x 1 + x 2 + x 3) := by
      change
        (-c) * x 0 + (-c) * x 1 + (1-c) * x 2 + (1-c) * x 3 +
            α * ((-c) + (-c) + (1-c) + (1-c)) *
              (x 0 + x 1 + x 2 + x 3) = _
      ring
    rw [hpairing, hcoef, zero_mul, add_zero]
    exact hpair
  have hz : Gamma z := (hself z).mpr hzdual
  have hz3 : 0 ≤ e3 z := hz.2.2
  have hc1 : 0 < 1 - c := by linarith
  have h2c : 2 * c - 1 < 0 := by linarith
  have hpos : 0 < 2 * c * (1-c) := mul_pos (mul_pos (by norm_num) hc0) hc1
  have hneg : 2 * c * (1-c) * (2*c-1) < 0 :=
    mul_neg_of_pos_of_neg hpos h2c
  have heq : e3 z = 2 * c * (1-c) * (2*c-1) := by
    simp [e3, z]
    ring
  rw [heq] at hz3
  linarith

#print axioms no_self_dual_parameter

end Mo374371
