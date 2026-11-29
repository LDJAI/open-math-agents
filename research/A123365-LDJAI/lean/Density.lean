import CubeCounts

namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

def denominator (q : ℕ) := q^2+q+1
def correction (q a : ℕ) :=
  if a%3=0 then q+1 else if a%3=1 then q^2+q else q^2+1

/-- Exact cube count, valid at every exponent including zero. -/
theorem prime_power_formula {q : ℕ} (hq : q.Prime) (hs : q%3=2) (a : ℕ) :
    denominator q * cubes (q^a) = q^(a+2)+correction q a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases small : a<3
    · interval_cases a
      · simp [denominator,correction,cubes_one]; ring
      · simp [denominator,correction,cubes_inert_prime hq hs]; ring
      · rw [cubes_inert_square hq hs]
        have sub : q^2-q+q=q^2 := Nat.sub_add_cancel (Nat.le_self_pow (by decide) _)
        norm_num [denominator,correction]
        nlinarith [congrArg (fun t : ℕ => (q^2+q+1)*t) sub]
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤a by omega)
      have prev := ih b (by omega)
      have coeff : denominator q*(q^(b+2)*(q-1))+q^(b+2)=q^(b+3+2) := by
        obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
        simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one,denominator]
        ring
      have per : correction q (b+3)=correction q b := by simp [correction]
      rw [inert_power_recurrence hq hs, Nat.totient_prime_pow_succ hq,
        Nat.mul_add,prev,per]
      omega

/-- No prime 2 mod 3 can divide a denominator, including its own. -/
theorem inert_not_dvd_denominator {q : ℕ} (hq : q.Prime) (hs : q%3=2) (r : ℕ) :
    ¬q∣denominator r := by
  let : Fact q.Prime := ⟨hq⟩
  intro h
  have zz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  change ((r^2+r+1 : ℕ) : ZMod q) = 0 at zz
  push_cast at zz
  have z3 : (r : ZMod q)^3 = 1 := by linear_combination ((r:ZMod q)-1)*zz
  have powq := ZMod.pow_card (r:ZMod q)
  have ex : q=3*(q/3)+2 := by omega
  have fixedpow := congrArg (fun t : ℕ => (r : ZMod q)^t) ex
  change (r : ZMod q)^q = (r : ZMod q)^(3*(q/3)+2) at fixedpow
  rw [pow_add,pow_mul,z3,one_pow,one_mul] at fixedpow
  have powtwo := fixedpow.symm.trans powq
  have one : (r : ZMod q)=1 := by
    have nz : (r : ZMod q)≠0 := by intro h; simp [h] at z3
    have z : (r:ZMod q)*((r:ZMod q)-1)=0 := by linear_combination powtwo
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)
  rw [one] at zz
  have three : ((3:ℕ) : ZMod q)=0 := by norm_num at zz ⊢; exact zz
  have div := (ZMod.natCast_eq_zero_iff _ _).mp three
  rcases Nat.prime_three.eq_one_or_self_of_dvd _ div with h|h <;> omega

/-- The rational density of a nonempty collection of limiting prime-power factors
cannot equal the target density after multiplication by a fixed coprime cofactor. -/
theorem limiting_density_ne {m : ℕ} (hm : ¬3∣m) (S : Finset ℕ)
    (pr : ∀ q∈S, q.Prime ∧ q%3=2 ∧ ¬q∣m) :
    3*cubes m*(∏ q∈S,q^2) ≠ m*(∏ q∈S,denominator q) := by
  intro eq
  by_cases empty : S=∅
  · simp [empty] at eq
    exact hm (eq ▸ dvd_mul_right 3 _)
  · obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨prime,inert,absent⟩ := pr q hq
    have lhs : q∣3*cubes m*(∏ t∈S,t^2) :=
      dvd_mul_of_dvd_right ((dvd_pow_self q (by decide : 2≠0)).trans
        (Finset.dvd_prod_of_mem (fun t : ℕ => t^2) hq)) _
    rw [eq] at lhs
    have divides := (prime.dvd_mul.mp lhs).resolve_left absent
    obtain ⟨r,_,hr⟩ := (prime.prime.dvd_finsetProd_iff denominator).mp divides
    exact inert_not_dvd_denominator prime inert r hr

end CubicResidueProgress

#print axioms CubicResidueProgress.prime_power_formula
#print axioms CubicResidueProgress.inert_not_dvd_denominator
#print axioms CubicResidueProgress.limiting_density_ne
