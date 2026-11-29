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

/-- Both exponents in an odd mixed triple are absolutely bounded. The bound has no dependence on the largest prime or on the modulus. -/
theorem mixed_triple_all_base_bounds {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r)
    (large : 5≤q) (ha : 2≤a) (hb : 2≤b)
    (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) : a≤18 ∧ b≤12 := by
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
    have lo := Nat.pow_le_pow_right hq.pos (show 19≤a by omega)
    have rb := Nat.pow_le_pow_left rsize.le 4
    have scale := Nat.mul_le_mul_left (84*q^6) rb
    have q5 : 1344<q^5 := by have h := Nat.pow_le_pow_left large 5; omega
    have strict := Nat.mul_lt_mul_of_pos_right q5 (show 0<q^14 by positivity)
    nlinarith only [lo,xb,scale,strict]
  · by_contra! big
    have lo := Nat.pow_le_pow_right hr.pos (show 13≤b by omega)
    have scale := Nat.mul_le_mul_right (84*r^4) (Nat.pow_le_pow_left qr.le 6)
    have r3 : 84<r^3 := by have h := Nat.pow_le_pow_left (show 5≤r by omega) 3; omega
    have strict := Nat.mul_lt_mul_of_pos_right r3 (show 0<r^10 by positivity)
    nlinarith only [lo,yb,scale,strict]


end CubicResidueProgress
#print axioms CubicResidueProgress.mixed_triple_all_base_bounds
