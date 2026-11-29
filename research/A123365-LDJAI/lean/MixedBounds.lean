import Density
import NewResults

namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

theorem corr_bounds {q : ℕ} (hq : 2≤q) (a : ℕ) :
    0 < correction q a ∧ correction q a ≤ 2*q^2 := by
  unfold correction
  split
  · constructor <;> nlinarith
  · split <;> constructor <;> nlinarith

theorem last_prime_size {p q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qs : q%3=2) (rs : r%3=2) (hb : 2≤b) (psize : p+3≤2*q)
    (pbig : 0<p) (hit : (p+2)*cubes (q^a)*cubes (r^b)=p*q^a*r^b+2) :
    r < 2*q^2 := by
  let X := q^a
  let C := cubes (q^a)
  have qpos := hq.pos
  have xpositive : 0<X := pow_pos qpos a
  have form := prime_power_formula hq qs a
  rw [pow_add] at form
  change denominator q*C=q^a*q^2+correction q a at form
  have posc : 0<C := by
    by_contra! he
    simp [show C=0 by omega] at form
    have hh := (corr_bounds hq.two_le a).1
    omega
  have ha : 2<(p+2)*C := by nlinarith
  obtain ⟨lt,lower,_,_⟩ := final_inert_prime_bounds hr rs ha b hb hit
  have undo := Nat.sub_add_cancel lt.le
  have rel : r*((p+2)*C)<(p+2)*C+r*(p*X) := by
    dsimp only [X]
    nlinarith only [lower,congrArg (fun t : ℕ => r*t) undo]
  have ds : 0<denominator q := by unfold denominator; positivity
  have big := Nat.mul_lt_mul_of_pos_right rel ds
  have neg : r*(p+2)*q^2*X < ((p+2)*q^2+r*p*(q^2+q+1))*X := by
    have eq₁ := congrArg (fun t : ℕ => r*(p+2)*t) form
    have eq₂ := congrArg (fun t : ℕ => (p+2)*t) form
    have ge := Nat.mul_le_mul_right ((p+2)*correction q a) (show 1≤r from hr.pos)
    dsimp [X] at *
    unfold denominator at big eq₁ eq₂
    nlinarith only [big,eq₁,eq₂,ge]
  have less := (Nat.mul_lt_mul_right xpositive).mp neg
  have bound : p*(q^2+q+1)+q ≤ (p+2)*q^2 := by
    have scaled := Nat.mul_le_mul_right (q+1) psize
    nlinarith only [scaled]
  have ss : r*q < (p+2)*q^2 := by
    nlinarith only [less,Nat.mul_le_mul_left r bound]
  have last : r*q < (2*q^2)*q := by
    nlinarith only [ss,Nat.mul_le_mul_right (q^2) psize]
  exact (Nat.mul_lt_mul_right qpos).mp last

/-- For sufficiently large inert bases a mixed triple cannot have both exponents large. -/
theorem mixed_triple_small_exponent {p q r a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r) (large : 100≤q)
    (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) : a<8 ∨ b<6 := by
  by_contra! both
  obtain ⟨ha,hb⟩ := both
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
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _) _
  have psize := split_size (by positivity) hp hq ps qs pn qn hit
  have rsize := last_prime_size hq hr qs rs (by omega) psize hp.pos red
  let X := q^a
  let Y := r^b
  let c := correction q a
  let d := correction r b
  let D := denominator q
  let E := denominator r
  let P := p+2
  have cp : c≤2*q^2 := (corr_bounds hq.two_le a).2
  have dp : d≤2*r^2 := (corr_bounds hr.two_le b).2
  have Db : D≤2*q^2 := by dsimp [D,denominator]; nlinarith
  have Eb : E≤2*r^2 := by dsimp [E,denominator]; nlinarith
  have Psize : P≤2*q := by dsimp [P]; omega
  have Xsize : q^8≤X := Nat.pow_le_pow_right hq.pos ha
  have Ysize : r^6≤Y := Nat.pow_le_pow_right hr.pos hb
  have rge : q^3≤r^3 := Nat.pow_le_pow_left qr.le _
  have rle : r^2≤4*q^4 := by
    calc r^2 ≤ (2*q^2)^2 := Nat.pow_le_pow_left rsize.le _
         _ = _ := by ring
  have L : 4*(P*q^2*d) ≤ Y := by
    have hi := Nat.mul_le_mul (Nat.mul_le_mul_right (q^2) Psize) dp
    have step := Nat.mul_le_mul_right (r^2) rge
    have stop := Nat.mul_le_mul_right (r^5) (show 16≤r by omega)
    nlinarith only [hi,step,stop,Ysize]
  have M : 4*(P*r^2*c) ≤ X := by
    have hi := Nat.mul_le_mul (Nat.mul_le_mul Psize rle) cp
    have stop := Nat.mul_le_mul_right (q^7) (show 64≤q by omega)
    nlinarith only [hi,stop,Xsize]
  have Xtwo : 2≤X := by
    have ge := Nat.le_self_pow (by decide : 8≠0) q
    omega
  have XYpos : 0<X*Y := Nat.mul_pos (by omega) (pow_pos hr.pos b)
  let U := P*q^2*r^2
  let V := p*D*E
  have unequal : U≠V := by
    intro e
    have div : q∣U := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2≠0)) _) _
    rw [e] at div
    rcases hq.dvd_mul.mp div with left|right
    · rcases hq.dvd_mul.mp left with wrong|h
      · rcases hp.eq_one_or_self_of_dvd q wrong with z|z <;> omega
      · exact inert_not_dvd_denominator hq qs q h
    · exact inert_not_dvd_denominator hq qs r right
  have formq := prime_power_formula hq qs a
  have formr := prime_power_formula hr rs b
  have eqn : U*(X*Y)+(P*q^2*d)*X+(P*r^2*c)*Y+P*c*d=V*(X*Y)+2*D*E := by
    have scaled := congrArg (fun t : ℕ => D*E*t) red
    have combined := congrArg₂ (fun x y : ℕ => P*x*y) formq formr
    dsimp [U,V,X,Y,D,E,P,c,d] at *
    rw [pow_add q a 2,pow_add r b 2] at combined
    nlinarith only [scaled,combined]
  have tail : (P*q^2*d)*X+(P*r^2*c)*Y+P*c*d < X*Y := by
    have small : P*c*d ≤ (P*q^2*d)*X := by
      have u := Nat.mul_le_mul_right (P*d) cp
      have v := Nat.mul_le_mul_left (P*q^2*d) Xtwo
      nlinarith only [u,v]
    nlinarith only [small, Nat.mul_le_mul_right X L,Nat.mul_le_mul_right Y M,XYpos]
  have tail₂ : 2*D*E<X*Y := by
    have u := Nat.mul_le_mul Db Eb
    have v := Nat.mul_le_mul Xsize Ysize
    have g₁ : 9*q^2≤q^8 := by
      have g := Nat.mul_le_mul_right (q^2) (show 9≤q by omega)
      have f := Nat.pow_le_pow_right hq.pos (by decide : 3≤8)
      nlinarith only [g,f]
    have g₂ := Nat.pow_le_pow_right hr.pos (by decide : 2≤6)
    have g := Nat.mul_le_mul g₁ g₂
    have pos : 0<q^2*r^2 := by positivity
    nlinarith only [u,v,g,pos]
  rcases lt_or_gt_of_ne unequal with h|h
  · have h₁ := Nat.mul_le_mul_right (X*Y) (show U+1≤V by omega)
    nlinarith only [eqn,tail,h₁,Nat.zero_le (2*D*E)]
  · have h₁ := Nat.mul_le_mul_right (X*Y) (show V+1≤U by omega)
    nlinarith only [eqn,tail₂,h₁,Nat.zero_le ((P*q^2*d)*X+(P*r^2*c)*Y+P*c*d)]

end CubicResidueProgress

#print axioms CubicResidueProgress.mixed_triple_small_exponent
