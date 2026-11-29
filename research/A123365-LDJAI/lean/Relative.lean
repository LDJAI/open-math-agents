import ExponentBox

namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

/-- Isolating the one unknown prime power also bounds its size as a function of the cofactor. -/
theorem one_power_refined {s A B a : ℕ} (hs : s.Prime) (sm : s%3=2)
    (notdvd : ¬s∣B) (ha : 2≤A) (eq : A*cubes (s^a)=B*s^a+2) :
    s^a ≤ max (A*correction s a) (2*denominator s) := by
  let D := denominator s
  let X := s^a
  let c := correction s a
  have neq : A*s^2≠B*D := by
    intro e
    have d := dvd_mul_of_dvd_right (dvd_pow_self s (by decide : 2≠0)) A
    rw [e] at d
    exact (hs.dvd_mul.mp d).elim notdvd (inert_not_dvd_denominator hs sm s)
  have combined : (A*s^2)*X+A*c=(B*D)*X+2*D := by
    have u := congrArg (fun t : ℕ => A*t) (prime_power_formula hs sm a)
    have v := congrArg (fun t : ℕ => denominator s*t) eq
    dsimp [X,D,c]
    rw [pow_add] at u
    nlinarith only [u,v]
  have cc : c≤2*s^2 := (corr_bounds hs.two_le a).2
  have ss := hs.two_le
  have dd : D≤2*s^2 := by dsimp [D,denominator]; nlinarith
  rcases lt_or_gt_of_ne neq with h|h
  · have mult := Nat.mul_le_mul_right X (show A*s^2+1≤B*D by omega)
    apply le_trans _ (le_max_left _ _)
    change X≤A*c
    nlinarith only [mult,combined,Nat.zero_le (2*D)]
  · have mult := Nat.mul_le_mul_right X (show B*D+1≤A*s^2 by omega)
    apply le_trans _ (le_max_right _ _)
    change X≤2*D
    nlinarith only [mult,combined,Nat.zero_le (A*c)]

theorem one_power_size {s A B a : ℕ} (hs : s.Prime) (sm : s%3=2)
    (notdvd : ¬s∣B) (ha : 2≤A) (eq : A*cubes (s^a)=B*s^a+2) :
    s^a ≤ A*(2*s^2) := by
  apply (one_power_refined hs sm notdvd ha eq).trans
  apply max_le
  · exact Nat.mul_le_mul_left A (corr_bounds hs.two_le a).2
  · have ss := hs.two_le
    have bound : denominator s ≤ 2*s^2 := by dsimp [denominator]; nlinarith
    exact Nat.mul_le_mul ha bound

def remaining_exponents : Finset (ℕ × ℕ) :=
  candidate_exponents.filter (fun e => e.1≤2*e.2+3 ∧ e.2≤e.1+3)

theorem remaining_exponents_card : remaining_exponents.card=11 := by decide

theorem mixed_triple_eleven_pairs {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r)
    (large : 1344<q) (ha : 2≤a) (hb : 2≤b)
    (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) : (a,b)∈remaining_exponents := by
  have previous := mixed_triple_exponent_list hp hq hr ps qs rs qr large ha hb hit
  have bounds := mixed_triple_bounded_exponents hp hq hr ps qs rs qr large ha hb hit
  have pq := (Nat.coprime_primes hp hq).mpr (show p≠q by omega)
  have pr := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have co := (Nat.coprime_primes hq hr).mpr qr.ne
  have red := hit
  rw [cubes_mul ((Nat.Coprime.mul_left pr (co.pow_left _)).pow_right _),
    cubes_mul (pq.pow_right _), ←Nat.mul_assoc, ←Nat.mul_assoc, split_prime_count hp ps] at red
  have pp := hp.pos
  have qq := hq.pos
  have rr := hr.pos
  have pn : p∣p*q^a*r^b := dvd_mul_of_dvd_left (dvd_mul_right p (q^a)) (r^b)
  have qn : q^2∣p*q^a*r^b :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q ha) _) _
  have psize := split_size (by positivity) hp hq ps qs pn qn hit
  have rsize := last_prime_size hq hr qs rs hb psize hp.pos red
  have qabs : ¬q∣p*r^b := hq.coprime_iff_not_dvd.mp (pq.symm.mul_right (co.pow_right _))
  have rabs : ¬r∣p*q^a := hr.coprime_iff_not_dvd.mp (pr.symm.mul_right (co.symm.pow_right _))
  have posC {v : ℕ} (h : 0<v) : 0<cubes v := by
    have : Nonempty (Set.range (fun x : ZMod v => x^3)) := ⟨⟨0,0,by simp⟩⟩
    let : NeZero v := ⟨h.ne'⟩
    exact Nat.card_pos
  have qlo := posC (pow_pos qq a)
  have rlo := posC (pow_pos rr b)
  have qeq : (p+2)*cubes (r^b)*cubes (q^a)=(p*r^b)*q^a+2 := by simpa only [Nat.mul_right_comm] using red
  have x := one_power_size hq qs qabs (by nlinarith : 2≤(p+2)*cubes (r^b)) qeq
  have y := one_power_size hr rs rabs (by nlinarith : 2≤(p+2)*cubes (q^a)) red
  have bigX : q^a ≤ 4*q^3*r^b := by
    have z := Nat.mul_le_mul_right (2*q^2) (Nat.mul_le_mul (show p+2≤2*q by omega) (cubes_le (pow_pos rr b)))
    nlinarith only [x,z]
  have bigY : r^b ≤ 4*q^(a+1)*r^2 := by
    have z := Nat.mul_le_mul_right (2*r^2) (Nat.mul_le_mul (show p+2≤2*q by omega) (cubes_le (pow_pos qq a)))
    rw [pow_succ]
    nlinarith only [y,z]
  have ab : a≤2*b+3 := by
    by_contra! bad
    have pwr := Nat.pow_le_pow_right qq (show 2*b+4≤a by omega)
    have rb := Nat.pow_le_pow_left rsize.le b
    rw [mul_pow,←pow_mul] at rb
    have two := Nat.pow_le_pow_right (by decide : 0<2) (show b≤5 by omega)
    have strict := Nat.mul_lt_mul_of_pos_right (show 4*2^b<q by omega) (pow_pos qq (2*b+3))
    rw [show 2*b+4=2*b+3+1 by omega,pow_succ] at pwr
    rw [pow_add q (2*b) 3] at strict pwr
    nlinarith only [bigX,Nat.mul_le_mul_left (4*q^3) rb,strict,pwr]
  have ba : b≤a+3 := by
    by_contra! bad
    have epoch := Nat.pow_le_pow_right rr (show a+1+3≤b by omega)
    have base := Nat.pow_le_pow_left qr.le (a+1)
    have strict := Nat.mul_lt_mul_of_pos_right (show 4<r by omega) (show 0<r^(a+1)*r^2 by positivity)
    rw [pow_add r (a+1) 3] at epoch
    nlinarith only [bigY,epoch,strict,Nat.mul_le_mul_right (4*r^2) base]
  exact Finset.mem_filter.mpr ⟨previous,ab,ba⟩

end CubicResidueProgress
#print axioms CubicResidueProgress.mixed_triple_eleven_pairs
#print axioms CubicResidueProgress.remaining_exponents_card
