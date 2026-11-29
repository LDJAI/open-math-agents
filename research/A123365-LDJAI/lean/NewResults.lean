import CubeCounts
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace CubicResidueProgress

open OMA.S_oeis_a123365 CubeCounts

/-- Every odd divisor of a square plus two has residue 1 or 3 modulo 8. -/
theorem odd_dvd_sq_add_two {d x : ℕ} (hd : Odd d) (hdiv : d ∣ x^2+2) :
    d % 8 = 1 ∨ d % 8 = 3 := by
  by_contra h
  have J : jacobiSym (-2) d = -1 := by
    rw [jacobiSym.at_neg_two hd, ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [Nat.odd_iff.mp hd,h]
  obtain ⟨k,hk⟩ := hdiv
  have z : (x : ZMod d)^2 + 2 = 0 := by
    have he := congrArg (fun t : ℕ => (t : ZMod d)) hk
    push_cast at he
    simpa using he
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one J
  refine ⟨(x : ZMod d), ?_⟩
  push_cast
  linear_combination -z

/-- Every power of two with exponent 4 mod 3 has ten cube residues mod 16. -/
theorem two_power_cubes_mod16 (j : ℕ) :
    cubes (2^(3*j+4)) % 16 = 10 := by
  induction j with
  | zero =>
    change cubes (2^(1+3)) % 16 = 10
    rw [inert_power_recurrence Nat.prime_two (by decide) 1,
      Nat.totient_prime_pow_succ Nat.prime_two]
    norm_num [cubes_inert_prime Nat.prime_two (by decide)]
  | succ j ih =>
    rw [show 3*(j+1)+4 = (3*j+4)+3 by omega,
      inert_power_recurrence Nat.prime_two (by decide) (3*j+4),
      Nat.totient_prime_pow_succ Nat.prime_two]
    have d : 16 ∣ 2^(3*j+4+2) := by
      exact pow_dvd_pow 2 (by omega : 4 ≤ 3*j+4+2)
    rw [show 2-1=1 by decide, mul_one, Nat.add_mod, Nat.mod_eq_zero_of_dvd d,
      zero_add, Nat.mod_mod, ih]

/-- A positive even square cannot satisfy the cubic residue equation. -/
theorem even_square_excluded {x : ℕ} (hx : 0 < x) (he : Even x) :
    3*cubes (x^2) ≠ x^2+2 := by
  intro hit
  have ev : 2 ∣ x^2 := dvd_pow (even_iff_two_dvd.mp he) (by decide)
  obtain ⟨j,r,odd,hr⟩ := even_solution_shape (pow_pos hx _) ev hit
  have cp : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨k,hk⟩ := odd
    omega)
  have cmul : cubes (x^2) = cubes (2^(3*j+4))*cubes r := by
    rw [hr, cubes_mul (cp.pow_left _)]
  let c := cubes (2^(3*j+4))
  let d := c / 2
  have hmod : c % 16 = 10 := two_power_cubes_mod16 j
  have dmod : d % 8 = 5 := by dsimp [d]; omega
  have dc : d ∣ c := ⟨2, by dsimp [d]; omega⟩
  have dn : d ∣ x^2+2 := by
    rw [←hit, cmul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dc _) _
  have bad := odd_dvd_sq_add_two (Nat.odd_iff.mpr (by omega : d % 2 = 1)) dn
  omega

/-- An inert prime divides its cube count when its exponent is 1 modulo 3. -/
theorem inert_one_mod_three_exponent {q : ℕ} (hq : q.Prime) (hm : q%3=2) (j : ℕ) :
    q ∣ cubes (q^(3*j+1)) := by
  induction j with
  | zero =>
    simpa [cubes_inert_prime hq hm]
  | succ j ih =>
    rw [show 3*(j+1)+1 = (3*j+1)+3 by omega,
      inert_power_recurrence hq hm, Nat.totient_prime_pow_succ hq]
    exact Nat.dvd_add (dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _) ih

/-- No odd inert prime can have exact exponent 1 modulo 3 in a solution. -/
theorem excludes_inert_exponent_one_mod_three {q r : ℕ} (hq : q.Prime)
    (hm : q%3=2) (hn : q ≠ 2) (cp : q.Coprime r) (j : ℕ) :
    3*cubes (q^(3*j+1)*r) ≠ q^(3*j+1)*r+2 := by
  intro hit
  rw [cubes_mul (cp.pow_left _)] at hit
  have hc := inert_one_mod_three_exponent hq hm j
  have h₂ : q ∣ q^(3*j+1)*r+2 := hit ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hc _) _
  have hd : q ∣ q^(3*j+1)*r := dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
  have htwo := (Nat.dvd_add_iff_right hd).mpr h₂
  exact (Nat.prime_two.eq_one_or_self_of_dvd q htwo).elim hq.ne_one hn

end CubicResidueProgress

#print axioms CubicResidueProgress.odd_dvd_sq_add_two
#print axioms CubicResidueProgress.even_square_excluded
#print axioms CubicResidueProgress.excludes_inert_exponent_one_mod_three

namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

/-- The ratio constraints give a bounded list of possible final prime bases. -/
theorem arithmetic_ratio_bounds {A B q s N c : ℕ}
    (ha : 2<A) (hb : B<A) (hq : 0<q) (hs : 0<s) (hN : 0<N)
    (hit : A*c=B*N+2)
    (lo : q*N+q ≤ q*c+N) (hi : s*c+N ≤ s*N) :
    q*(A-B)<A ∧ A<s*(A-B) := by
  have hsub : A-B+B=A := Nat.sub_add_cancel hb.le
  have hpos : q*2<q*A := Nat.mul_lt_mul_of_pos_left ha hq
  have mlo := Nat.mul_le_mul_left A lo
  have mhi := Nat.mul_le_mul_left A hi
  have l : (q*A)*N < (q*B+A)*N := by
    nlinarith [congrArg (fun t : ℕ => q*t) hit]
  have u : (s*B+A)*N < (s*A)*N := by
    nlinarith [congrArg (fun t : ℕ => s*t) hit]
  have ll := (Nat.mul_lt_mul_right hN).mp l
  have uu := (Nat.mul_lt_mul_right hN).mp u
  constructor
  · nlinarith [congrArg (fun t : ℕ => q*t) hsub]
  · nlinarith [congrArg (fun t : ℕ => s*t) hsub]

/-- If an inert prime-power is the last factor, only two consecutive prime bases are possible.
For exponents at least three the interval sharpens to one base. -/
theorem final_inert_prime_bounds {q A B : ℕ} (hq : q.Prime) (hm : q%3=2)
    (ha : 2<A) (a : ℕ) (ha2 : 2≤a)
    (hit : A*cubes (q^a)=B*q^a+2) :
    B<A ∧ q*(A-B)<A ∧ A<(q+2)*(A-B) ∧ (3≤a → A<(q+1)*(A-B)) := by
  have qpos := hq.pos
  have qtwo := hq.two_le
  have Npos := pow_pos qpos a
  have hb : B<A := by
    have z := Nat.mul_le_mul_left A (cubes_le Npos)
    by_contra! h
    have zz := Nat.mul_le_mul_right (q^a) h
    omega
  by_cases aa : a=2
  · subst a
    have hcount : cubes (q^2)+q=q^2+1 := by
      rw [cubes_inert_square hq hm]
      have z : q≤q^2 := by nlinarith
      omega
    have lo : q*q^2+q ≤ q*cubes (q^2)+q^2 := by
      nlinarith [congrArg (fun t : ℕ => q*t) hcount]
    have hi : (q+2)*cubes (q^2)+q^2 ≤ (q+2)*q^2 := by
      nlinarith [congrArg (fun t : ℕ => (q+2)*t) hcount]
    obtain ⟨l,u⟩ := arithmetic_ratio_bounds ha hb qpos (by omega : 0<q+2) Npos hit lo hi
    exact ⟨hb,l,u,by omega⟩
  · have hlarge : 3≤a := by omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hlarge
    have bounds := cubes_inert_power_bounds hq hm (show 3≤b+3 by omega)
    have sub : q^(b+3)-q^(b+3-1)+q^(b+3-1)=q^(b+3) := by
      apply Nat.sub_add_cancel
      exact Nat.pow_le_pow_right hq.pos (by omega)
    have lo : q*q^(b+3)+q ≤ q*cubes (q^(b+3))+q^(b+3) := by
      have sc := Nat.mul_le_mul_left q bounds.1
      have eq : q*q^(b+3-1)=q^(b+3) := by
        rw [show b+3-1=b+2 by omega, ← pow_succ']
      nlinarith [congrArg (fun t : ℕ => q*t) sub]
    have hi : (q+1)*cubes (q^(b+3))+q^(b+3) ≤ (q+1)*q^(b+3) := by
      have sc := Nat.mul_le_mul_left (q+1) bounds.2
      rw [show b+3-3=b by omega] at sc
      have eq₁ : q^(b+3) = q^b*q^3 := by rw [pow_add]
      have eq₂ : q^(b+3-1) = q^b*q^2 := by rw [show b+3-1=b+2 by omega,pow_add]
      have small : q+1≤q^2 := by nlinarith
      have sm := Nat.mul_le_mul_left (q^b) small
      nlinarith [congrArg (fun t : ℕ => (q+1)*t) sub]
    obtain ⟨l,u⟩ := arithmetic_ratio_bounds ha hb qpos (by omega : 0<q+1) Npos hit lo hi
    exact ⟨hb,l,u.trans_le (Nat.mul_le_mul_right _ (by omega)),fun _ => u⟩

end CubicResidueProgress

#print axioms CubicResidueProgress.final_inert_prime_bounds
