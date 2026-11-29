import SmallSound
namespace CubicResidueProgress.SmallCheck

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem first_block : checkBlock 0=true := by decide +kernel

/-- A kernel-checked finite certificate rules out every mixed triple with smaller inert
prime below 32, without a bound on the split prime, largest prime or exponents. -/
theorem small_inert_prime_excluded {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (ord : q<r) (ge : 5≤q) (lt : q<32)
    (ha : 2≤a) (hb : 2≤b) :
    3*OMA.S_oeis_a123365.cubes (p*q^a*r^b)≠p*q^a*r^b+2 := by
  apply exclusion_of_block hp hq hr ps qs rs ord ge ha hb
  rw [Nat.div_eq_of_lt lt]
  exact first_block

end CubicResidueProgress.SmallCheck
#print axioms CubicResidueProgress.SmallCheck.small_inert_prime_excluded
