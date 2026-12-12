import OMAStatements.S_oeis_a356491

namespace OMA.S_oeis_a356491

theorem permanent_four : (M 4).permanent = 4745 := by
  have mat : M 4 = !![(2 : ℤ), 3, 5, 7; 3, 2, 3, 5; 5, 3, 2, 3; 7, 5, 3, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, Matrix.of_apply, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Matrix.cons_val]
  rw [mat]
  decide +kernel

theorem four_composite : ¬ (M 4).permanent.natAbs.Prime := by
  rw [permanent_four]
  norm_num

theorem permanent_six : (M 6).permanent = 14998965 := by
  have nth5 : Nat.nth Nat.Prime 5 = 13 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 13) (by norm_num)
    norm_num [Nat.count] at h
    exact h
  have mat : M 6 =
      !![(2 : ℤ), 3, 5, 7, 11, 13;
         3, 2, 3, 5, 7, 11;
         5, 3, 2, 3, 5, 7;
         7, 5, 3, 2, 3, 5;
         11, 7, 5, 3, 2, 3;
         13, 11, 7, 5, 3, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, Matrix.of_apply, nth5, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Matrix.cons_val]
  rw [mat]
  decide +kernel

theorem six_composite : ¬ (M 6).permanent.natAbs.Prime := by
  rw [permanent_six]
  norm_num

#print axioms permanent_four
#print axioms four_composite
#print axioms permanent_six
#print axioms six_composite

end OMA.S_oeis_a356491
