import SpecialPairs
import Cancellation
namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

private theorem last_prime_ratio {p q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qs : q%3=2) (rs : r%3=2) (hb : 2≤b) (psize : p+3≤2*q)
    (pbig : 0<p) (hit : (p+2)*cubes (q^a)*cubes (r^b)=p*q^a*r^b+2) :
    r*(p+2)*q^2 < (p+2)*q^2+r*p*(q^2+q+1) := by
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
  exact less

private theorem coefficient_interval {Q R G : ℤ} (large : 1344<Q) (qr : Q<R)
    (rsize : R<2*Q^2) (identity : G*Q^6=2*(Q^2+Q+1)-(2*Q-1)*(Q+1)*(R^2-R+1)) :
    -16≤G ∧ G<0 := by
  have Gsmall : -16≤G := by
    have HH : (2*Q-1)*(Q+1)*(R^2-R+1)≤16*Q^6 := by
      have a : (2*Q-1)*(Q+1)≤(2*Q)*(2*Q) := by
        apply mul_le_mul  <;> first | omega | positivity
      have b : R^2-R+1≤(2*Q^2)^2 := by
        have t : R^2≤(2*Q^2)^2 := by
          exact pow_le_pow_left₀ (by omega) rsize.le 2
        linarith only [t,qr,large]
      have bounds := mul_le_mul a b (show 0≤R^2-R+1 by nlinarith only [sq_nonneg (R-1),qr,large])
        (show 0≤(2*Q)*(2*Q) by positivity)
      nlinarith only [bounds]
    by_contra! no
    have qpos : 0<Q := by omega
    have m := mul_lt_mul_of_pos_right no (show 0<Q^6 by positivity)
    nlinarith only [m,HH,identity,sq_nonneg Q,qpos]
  have Gneg : G<0 := by
    have rge : 4*Q≤R^2-R+1 := by
      have h : Q<R := by exact qr
      have g : 0≤(R-6)*R := by apply mul_nonneg <;>  first | omega | positivity
      nlinarith only [g,h,large]
    have bound := mul_le_mul_of_nonneg_left rge (show 0≤(2*Q-1)*(Q+1) by
      apply mul_nonneg  <;> omega)
    by_contra! bad
    have prod := mul_nonneg bad (show 0≤Q^6 by positivity)
    have pp' : 0<Q := by omega
    have s := mul_nonneg (show 0≤Q^2 by positivity) (show 0≤Q-2 by omega)
    nlinarith only [prod,bound,identity,s,pp',large]
  exact ⟨Gsmall,Gneg⟩

set_option maxHeartbeats 800000 in
private theorem six_two {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r) (large : 1344<q)
    (hit : 3*cubes (p*q^6*r^2)=p*q^6*r^2+2) : False := by
  have pq := (Nat.coprime_primes hp hq).mpr (show p≠q by omega)
  have pr := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have co := (Nat.coprime_primes hq hr).mpr qr.ne
  have red := hit
  rw [cubes_mul ((Nat.Coprime.mul_left pr (co.pow_left _)).pow_right _),
    cubes_mul (pq.pow_right _), ←Nat.mul_assoc, ←Nat.mul_assoc, split_prime_count hp ps] at red
  have ppositive := hp.pos
  have qpositive := hq.pos
  have rpositive := hr.pos
  have pn : p∣p*q^6*r^2 := dvd_mul_of_dvd_left (dvd_mul_right p (q^6)) (r^2)
  have qn : q^2∣p*q^6*r^2 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q (by decide)) _) _
  have psize := split_size (by positivity) hp hq ps qs pn qn hit

  have ratio := last_prime_ratio hq hr qs rs (by decide) psize hp.pos red
  obtain ⟨rsize,x,_,_⟩ := special_constraints hp hq hr ps qs rs qr large (by decide) (by decide) hit
  have c : correction q 6=q+1 := by simp [correction]
  rw [c,le_max_iff] at x
  have small : q^2≤2*r := by
    rcases x with x|x
    · by_contra! bad
      have sq := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left bad (by decide : 2≠0))
        (show 0<q^2 by positivity)
      have u := Nat.mul_le_mul_right (2*q*r^2) (show q+1≤2*q by omega)
      nlinarith only [sq,u,x]
    · have gt := Nat.mul_lt_mul_of_pos_right (show 4<q by omega) (show 0<q^2 by positivity)
      nlinarith only [gt,x,Nat.pow_le_pow_right qpositive (by decide : 3≤6)]
  have exactp : p+3=2*q := by
    have near : p+6>2*q := by
      by_contra! bad
      have low : p*(q^2+q+1)+4*q ≤ (p+2)*q^2 := by
        nlinarith only [Nat.mul_le_mul_right (q+1) bad,Nat.zero_le q]
      have mid := Nat.mul_le_mul_left r low
      have high := Nat.mul_le_mul_right (2*q) small
      nlinarith only [ratio,mid,high,Nat.mul_le_mul_right (q^2) psize,Nat.zero_le (q^2)]
    omega
  have forq := prime_power_formula hq qs 6
  rw [c] at forq
  have forr := cubes_inert_square hr rs
  have add : r^2-r+r=r^2 := Nat.sub_add_cancel (Nat.le_self_pow (by decide) r)
  have rr : cubes (r^2)+r=r^2+1 := by omega
  have sc := congrArg (fun t : ℕ => denominator q*t) red
  have cq := congrArg (fun t : ℕ => (p+2)*t*cubes (r^2)) forq
  have qodd := hq.odd_of_ne_two (by omega)
  have rodd := hr.odd_of_ne_two (by omega)
  have oddQ : Odd (q:ℤ) := by exact_mod_cast qodd
  have oddR : Odd (r:ℤ) := by exact_mod_cast rodd
  zify at sc cq rr exactp rsize small large
  let Q := (q:ℤ)
  let R := (r:ℤ)
  let G := (Q+3)*R^2-(2*Q-1)*Q^2*R+(2*Q-1)*Q^2
  have pp : (p:ℤ)=2*Q-3 := by dsimp [Q]; linarith
  unfold denominator at sc cq
  push_cast at sc cq
  rw [pp] at sc cq
  have rc : (cubes (r^2):ℤ)=R^2-R+1 := by dsimp [R]; linarith
  rw [rc] at sc cq
  have identity : G*Q^6=2*(Q^2+Q+1)-(2*Q-1)*(Q+1)*(R^2-R+1) := by
    dsimp [G,Q,R] at *
    nlinarith only [sc,cq]
  exact quadratic_gap large small oddQ oddR (coefficient_interval large (by exact_mod_cast qr) rsize identity)

def five_exponents : Finset (ℕ × ℕ) := {(2,2),(3,3),(3,5),(5,3),(5,5)}

theorem mixed_triple_five_pairs {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r)
    (large : 1344<q) (ha : 2≤a) (hb : 2≤b)
    (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) : (a,b)∈five_exponents := by
  have s := mixed_triple_six_pairs hp hq hr ps qs rs qr large ha hb hit
  have eq : six_exponents=insert (6,2) five_exponents := by decide
  rw [eq,Finset.mem_insert] at s
  rcases s with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact (six_two hp hq hr ps qs rs qr large hit).elim
  · exact h

end CubicResidueProgress
#print axioms CubicResidueProgress.mixed_triple_five_pairs
