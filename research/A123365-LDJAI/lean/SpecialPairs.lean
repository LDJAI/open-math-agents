import Relative
namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

theorem special_constraints {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r)
    (large : 1344<q) (ha : 6≤a) (hb : 2≤b)
    (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) :
    r<2*q^2 ∧ q^a≤max (2*q*r^b*correction q a) (4*q^2) ∧
    r^b≤4*q^(a+1)*r^2 ∧ (r^b<16*q^3*r^2 ∨ q^a<8*q*r^2*correction q a) := by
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

  have qabs := hq.coprime_iff_not_dvd.mp (pq.symm.mul_right (co.pow_right b))
  have rabs := hr.coprime_iff_not_dvd.mp (pr.symm.mul_right (co.symm.pow_right a))
  have posC {v : ℕ} (h : 0<v) : 0<cubes v := by
    have : Nonempty (Set.range (fun x : ZMod v => x^3)) := ⟨⟨0,0,by simp⟩⟩
    let : NeZero v := ⟨h.ne'⟩
    exact Nat.card_pos
  have qlo := posC (pow_pos qpositive a)
  have rlo := posC (pow_pos rpositive b)
  have qeq : (p+2)*cubes (r^b)*cubes (q^a)=(p*r^b)*q^a+2 := by simpa only [Nat.mul_right_comm] using red
  have x := one_power_refined hq qs qabs (by nlinarith : 2≤(p+2)*cubes (r^b)) qeq
  have y := one_power_size hr rs rabs (by nlinarith : 2≤(p+2)*cubes (q^a)) red
  refine ⟨rsize,x.trans (max_le_max ?_ ?_), ?_, ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul Psize (cubes_le (pow_pos rpositive b)))
  · change 2*D≤4*q^2
    omega
  · have z := Nat.mul_le_mul_right (2*r^2) (Nat.mul_le_mul Psize (cubes_le (pow_pos qpositive a)))
    dsimp [P] at z
    rw [pow_succ]
    nlinarith only [y,z]
  by_contra! both
  obtain ⟨byy,bxx⟩ := both
  have hl : 4*L≤Y := by
    dsimp [L,Y]
    nlinarith only [byy,Nat.mul_le_mul (Nat.mul_le_mul_right (q^2) Psize) dp]
  have hm : 4*M≤X := by
    dsimp [M,X,c] at *
    nlinarith only [bxx,Nat.mul_le_mul_right (r^2*correction q a) Psize]
  have uq : q∣U := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2≠0)) _) _
  have h₀ : U≠V := by
    intro e
    rw [e] at uq
    rcases hq.dvd_mul.mp uq with left|right
    · rcases hq.dvd_mul.mp left with wrong|right
      · rcases hp.eq_one_or_self_of_dvd q wrong with z|z <;> omega
      · exact inert_not_dvd_denominator hq qs q right
    · exact inert_not_dvd_denominator hq qs r right
  have eqn : U*(X*Y)+L*X+M*Y+P*c*d=V*(X*Y)+2*D*E := by
    have scaled := congrArg (fun t : ℕ => D*E*t) red
    have combined := congrArg₂ (fun x y : ℕ => P*x*y) (prime_power_formula hq qs a)
        (prime_power_formula hr rs b)
    dsimp [U,V,L,M,X,Y,D,E,P,c,d] at *
    rw [pow_add q a 2,pow_add r b 2] at combined
    nlinarith only [scaled,combined]

  have Xtwo : 2≤X := (show 2≤q by omega).trans (Nat.le_self_pow (by omega) q)
  have XYpos : 0<X*Y := Nat.mul_pos (by omega) (pow_pos rpositive b)
  have tail : L*X+M*Y+P*c*d<X*Y := by
    have small : P*c*d ≤ L*X := by
      dsimp [L]
      nlinarith only [Nat.mul_le_mul_right (P*d) cp,Nat.mul_le_mul_left (P*q^2*d) Xtwo]
    nlinarith only [small, Nat.mul_le_mul_right X hl,Nat.mul_le_mul_right Y hm,XYpos]
  have tail₂ : 2*D*E<X*Y := by
    have g := Nat.mul_le_mul (Nat.pow_le_pow_right qpositive (show 3≤a by omega))
      (Nat.pow_le_pow_right rpositive hb)
    have strict := Nat.mul_lt_mul_of_pos_right (show 8<q by omega) (show 0<q^2*r^2 by positivity)
    dsimp [X,Y]
    nlinarith only [g,strict,Nat.mul_le_mul Db Eb]
  rcases lt_or_gt_of_ne h₀ with h|h
  · have step := Nat.mul_le_mul_right (X*Y) (show U+1≤V by omega)
    nlinarith only [eqn,tail,step,Nat.zero_le (2*D*E)]
  · have step := Nat.mul_le_mul_right (X*Y) (show V+1≤U by omega)
    nlinarith only [eqn,tail₂,step,Nat.zero_le (L*X+M*Y+P*c*d)]

private theorem nine_three {q r : ℕ} (large : 1344<q) (bound : r<2*q^2)
    (x : q^9≤max (2*q*r^3*correction q 9) (4*q^2)) : False := by
  have c : correction q 9=q+1 := by simp [correction]
  rw [c,le_max_iff] at x
  have power := Nat.pow_le_pow_left bound.le 3
  have small := Nat.mul_le_mul (Nat.mul_le_mul_left (2*q) power) (show q+1≤2*q by omega)
  rcases x with h|h
  · have step := Nat.mul_lt_mul_of_pos_right (show 32<q by omega) (show 0<q^8 by positivity)
    nlinarith only [step,small,h]
  · have step := Nat.mul_lt_mul_of_pos_right (show 4<q by omega) (show 0<q^2 by positivity)
    nlinarith only [step,h,Nat.pow_le_pow_right (by omega : 0<q) (by decide : 3≤9)]

private theorem high_five {q r a : ℕ} (large : 1344<q) (ge : 9≤a) (bound : r<2*q^2)
    (x : q^a≤max (2*q*r^5*correction q a) (4*q^2))
    (gap : r^5<16*q^3*r^2 ∨ q^a<8*q*r^2*correction q a) : False := by
  have cp := (corr_bounds (by omega : 2≤q) a).2
  have low := Nat.pow_le_pow_right (by omega : 0<q) ge
  by_cases small : r≤3*q
  · rw [le_max_iff] at x
    rcases x with h|h
    · have hi := Nat.mul_le_mul (Nat.mul_le_mul_left (2*q) (Nat.pow_le_pow_left small 5)) cp
      have big := Nat.mul_lt_mul_of_pos_right (show 972<q by omega) (show 0<q^8 by positivity)
      nlinarith only [low,hi,big,h]
    · have big := Nat.mul_lt_mul_of_pos_right (show 4<q by omega) (show 0<q^2 by positivity)
      nlinarith only [big,h,low,Nat.pow_le_pow_right (by omega : 0<q) (by decide : 3≤9)]
  · rcases gap with h|h
    · have power := Nat.pow_le_pow_left (show 3*q≤r by omega) 3
      nlinarith only [h,Nat.mul_le_mul_right (r^2) power,Nat.zero_le (q^3*r^2)]
    · have hi := Nat.mul_le_mul (Nat.mul_le_mul_left (8*q) (Nat.pow_le_pow_left bound.le 2)) cp
      have big := Nat.mul_lt_mul_of_pos_right (show 64<q by omega) (show 0<q^7 by positivity)
      nlinarith only [big,h,hi,low,Nat.pow_le_pow_right (by omega : 0<q) (by decide : 8≤9)]

private theorem six_high {q r b : ℕ} (large : 1344<q) (qr : q<r) (ge : 6≤b)
    (y : r^b≤4*q^(6+1)*r^2) (gap : r^b<16*q^3*r^2 ∨ q^6<8*q*r^2*correction q 6) : False := by
  have rr : 0<r := by omega
  have low := Nat.pow_le_pow_right rr ge
  change r^b≤4*q^7*r^2 at y
  have short : r^4≤4*q^7 := by
    apply Nat.le_of_mul_le_mul_right (c := r^2) _ (show 0<r^2 by positivity)
    nlinarith only [low,y]
  rcases gap with h|h
  · have scale := Nat.mul_le_mul_right (r^2) (Nat.pow_le_pow_left qr.le 4)
    have big := Nat.mul_lt_mul_of_pos_right (show 16<q by omega) (show 0<q^3*r^2 by positivity)
    nlinarith only [big,scale,h,low]
  · have c : correction q 6=q+1 := by simp [correction]
    rw [c] at h
    have u : q^4<16*r^2 := by
      apply (Nat.mul_lt_mul_right (show 0<q^2 by positivity)).mp
      nlinarith only [h,Nat.mul_le_mul_right (8*q*r^2) (show q+1≤2*q by omega)]
    have sq := Nat.pow_le_pow_left u.le 2
    have big := Nat.mul_lt_mul_of_pos_right (show 1024<q by omega) (show 0<q^7 by positivity)
    nlinarith only [big,sq,short]

def six_exponents : Finset (ℕ × ℕ) := {(2,2),(3,3),(3,5),(5,3),(5,5),(6,2)}

theorem mixed_triple_six_pairs {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r)
    (large : 1344<q) (ha : 2≤a) (hb : 2≤b)
    (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) : (a,b)∈six_exponents := by
  have prev := mixed_triple_eleven_pairs hp hq hr ps qs rs qr large ha hb hit
  have seteq : remaining_exponents = six_exponents ∪ {(6,6),(6,8),(9,3),(9,5),(11,5)} := by decide
  rw [seteq,Finset.mem_union] at prev
  rcases prev with done|rest
  · exact done
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at rest
    rcases rest with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      obtain ⟨sz,x,y,gap⟩ := special_constraints hp hq hr ps qs rs qr large (by decide) hb hit
    · exact (six_high large qr (by decide) y gap).elim
    · exact (six_high large qr (by decide) y gap).elim
    · exact (nine_three large sz x).elim
    · exact (high_five large (by decide) sz x gap).elim
    · exact (high_five large (by decide) sz x gap).elim

end CubicResidueProgress
#print axioms CubicResidueProgress.mixed_triple_six_pairs
