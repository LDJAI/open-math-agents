import MixedBounds
import Box
namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

private theorem other_does_not_divide {s p q r t : ℕ} (hs : s.Prime) (sm : s%3=2)
    (hp : p.Prime) (pm : p%3=1) (ht : t.Prime) (ne : s≠t) (a : ℕ) :
    ¬s∣p*denominator q*denominator r*t^a := by
  intro div
  rcases hs.dvd_mul.mp div with left|right
  · rcases hs.dvd_mul.mp left with left|right
    · rcases hs.dvd_mul.mp left with wrong|right
      · rcases hp.eq_one_or_self_of_dvd s wrong with z|z <;> omega
      · exact inert_not_dvd_denominator hs sm q right
    · exact inert_not_dvd_denominator hs sm r right
  · have divides := hs.dvd_of_dvd_pow right
    rcases ht.eq_one_or_self_of_dvd s divides with z|z
    · exact hs.ne_one z
    · exact ne z

/-- Both exponents in a mixed triple are absolutely bounded once the smaller inert prime
exceeds 1344. The bound has no dependence on the largest prime or on the modulus. -/
theorem mixed_triple_bounded_exponents {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r)
    (large : 1344<q) (ha : 2≤a) (hb : 2≤b)
    (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) : a≤14 ∧ b≤10 := by
  have pq := (Nat.coprime_primes hp hq).mpr (show p≠q by omega)
  have pr := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have co := (Nat.coprime_primes hq hr).mpr qr.ne
  have red := hit
  rw [cubes_mul ((Nat.Coprime.mul_left pr (co.pow_left _)).pow_right _),
    cubes_mul (pq.pow_right _), ←Nat.mul_assoc, ←Nat.mul_assoc, split_prime_count hp ps] at red
  have ppositive := hp.pos
  have qpositive := hq.pos
  have rpositive := hr.pos
  have pn : p∣p*q^a*r^b := dvd_mul_of_dvd_left (dvd_mul_right p (q^a)) (r^b)
  have qn : q^2∣p*q^a*r^b :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q ha) _) _
  have psize := split_size (by positivity) hp hq ps qs pn qn hit
  have rsize := last_prime_size hq hr qs rs hb psize hp.pos red
  let X := q^a
  let Y := r^b
  let c := correction q a
  let d := correction r b
  let D := denominator q
  let E := denominator r
  let P := p+2
  let Z := q^3*r^2
  let U := P*q^2*r^2
  let V := p*D*E
  let L := P*q^2*d
  let M := P*r^2*c
  have cp : c≤2*q^2 := (corr_bounds hq.two_le a).2
  have dp : d≤2*r^2 := (corr_bounds hr.two_le b).2
  have Db : D≤2*q^2 := by dsimp [D,denominator]; nlinarith
  have Eb : E≤2*r^2 := by dsimp [E,denominator]; nlinarith
  have Psize : P≤2*q := by dsimp [P]; omega
  have ZZ : 1≤Z := by change 0<q^3*r^2; positivity
  have ud : r∣U := dvd_mul_of_dvd_right (dvd_pow_self r (by decide : 2≠0)) _
  have uq : q∣U := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2≠0)) _) _
  have absentR : ¬r∣V*X := other_does_not_divide hr rs hp ps hq qr.ne' a
  have absentQ : ¬q∣V*Y := other_does_not_divide hq qs hp ps hr qr.ne b
  have h₀ : U≠V := by
    intro e
    apply absentR
    rw [←e]
    exact dvd_mul_of_dvd_left ud _
  have fx : U*X+M≠V*X := by
    intro e
    apply absentR
    rw [←e]
    exact dvd_add (dvd_mul_of_dvd_left ud _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self r (by decide : 2≠0)) _) _)
  have fy : U*Y+L≠V*Y := by
    intro e
    apply absentQ
    rw [←e]
    exact dvd_add (dvd_mul_of_dvd_left uq _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2≠0)) _) _)
  have eqn : U*(X*Y)+L*X+M*Y+P*c*d=V*(X*Y)+2*D*E := by
    have scaled := congrArg (fun t : ℕ => D*E*t) red
    have combined := congrArg₂ (fun x y : ℕ => P*x*y) (prime_power_formula hq qs a)
        (prime_power_formula hr rs b)
    dsimp [U,V,L,M,X,Y,D,E,P,c,d] at *
    rw [pow_add q a 2,pow_add r b 2] at combined
    nlinarith only [scaled,combined]
  have hu : U≤8*Z := by
    dsimp [U,Z]
    nlinarith only [Nat.mul_le_mul_right (q^2*r^2) Psize,Nat.zero_le (q^3*r^2)]
  have hv : V≤8*Z := by
    dsimp [V,Z]
    have bound := Nat.mul_le_mul (Nat.mul_le_mul (show p≤2*q by omega) Db) Eb
    nlinarith only [bound]
  have hl : L≤4*Z := by
    dsimp [L,Z]
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul_right (q^2) Psize) dp]
  have hm : M≤4*Z := by
    dsimp [M,Z]
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul_right (r^2) Psize) cp]
  have ht : P*c*d≤8*Z := by
    dsimp [Z]
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul Psize cp) dp]
  have hj : 2*D*E≤8*Z := by
    dsimp [Z]
    nlinarith only [Nat.mul_le_mul Db Eb, Nat.mul_le_mul_right (q^2*r^2) (show 1≤q by omega)]
  obtain ⟨xb,yb⟩ := bilinear_box ZZ h₀ fx fy eqn hu hv hl hm ht hj
  dsimp [Z,X,Y] at xb yb
  constructor
  · by_contra! big
    have lo := Nat.pow_le_pow_right hq.pos (show 15≤a by omega)
    have rb := Nat.pow_le_pow_left rsize.le 4
    have scale := Nat.mul_le_mul_left (84*q^6) rb
    have strict := Nat.mul_lt_mul_of_pos_right large (show 0<q^14 by positivity)
    nlinarith only [lo,xb,scale,strict]
  · by_contra! big
    have lo := Nat.pow_le_pow_right hr.pos (show 11≤b by omega)
    have scale := Nat.mul_le_mul_right (84*r^4) (Nat.pow_le_pow_left qr.le 6)
    have strict := Nat.mul_lt_mul_of_pos_right (show 84<r by omega) (show 0<r^10 by positivity)
    nlinarith only [lo,yb,scale,strict]

private theorem inert_power_mod_three {t : ℕ} (ht : t%3=2) (e : ℕ) :
    t^e % 3 = if e%2=0 then 1 else 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod,ih,ht]
    split <;> rename_i h
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega)]

/-- Finite list of exponent pairs left by the size, divisibility and parity obstructions. -/
def candidate_exponents : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 14) ×ˢ (Finset.Icc 2 10)).filter
    (fun e => e.1%3≠1 ∧ e.2%3≠1 ∧ (e.1<8 ∨ e.2<6) ∧ (e.1+e.2)%2=0)

theorem candidate_exponents_card : candidate_exponents.card=19 := by decide

/-- Every large-base three-prime mixed solution belongs to the certified 19-pair list. -/
theorem mixed_triple_exponent_list {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r)
    (large : 1344<q) (ha : 2≤a) (hb : 2≤b)
    (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) : (a,b)∈candidate_exponents := by
  have bounds := mixed_triple_bounded_exponents hp hq hr ps qs rs qr large ha hb hit
  have small := mixed_triple_small_exponent hp hq hr ps qs rs qr (by omega) hit
  have pq := (Nat.coprime_primes hp hq).mpr (show p≠q by omega)
  have pr := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have co := (Nat.coprime_primes hq hr).mpr qr.ne
  have ax : a%3≠1 := by
    intro h
    have z := excludes_inert_exponent_one_mod_three hq qs (by omega)
      (pq.symm.mul_right (co.pow_right b)) (a/3)
    rw [show 3*(a/3)+1=a by omega] at z
    exact z (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hit)
  have bx : b%3≠1 := by
    intro h
    have z := excludes_inert_exponent_one_mod_three hr rs (by omega)
      (pr.symm.mul_right (co.symm.pow_right a)) (b/3)
    rw [show 3*(b/3)+1=b by omega] at z
    exact z (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hit)
  have parity : (a+b)%2=0 := by
    have z : p*q^a*r^b%3=1 := by omega
    rw [Nat.mul_mod,Nat.mul_mod p,ps,inert_power_mod_three qs,inert_power_mod_three rs] at z
    split at z <;> split at z <;> norm_num at z <;> omega
  simpa [candidate_exponents] using And.intro (And.intro (And.intro ha bounds.1)
    (And.intro hb bounds.2)) (And.intro ax (And.intro bx (And.intro small parity)))

end CubicResidueProgress
#print axioms CubicResidueProgress.mixed_triple_bounded_exponents

#print axioms CubicResidueProgress.candidate_exponents_card
#print axioms CubicResidueProgress.mixed_triple_exponent_list
