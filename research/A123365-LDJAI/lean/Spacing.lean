import FivePairs

namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

private def localPoly (x : ℤ) (e : ℕ) : ℤ :=
  if e=2 then x^2-x+1 else if e=3 then x^3-x^2+1 else x^5-x^4+x^2-x+1

private def difference (p q r : ℤ) (a b : ℕ) :=
  (p+2)*localPoly q a*localPoly r b-p*q^a*r^b-2

private theorem localPoly_eq {s e : ℕ} (hs : s.Prime) (sm : s%3=2) (shape : e=2 ∨ e=3 ∨ e=5) :
    (cubes (s^e) : ℤ) = localPoly s e := by
  have form := prime_power_formula hs sm e
  have h : (0:ℤ)<(s:ℤ)^2+s+1 := by positivity
  rcases shape with rfl|rfl|rfl <;> apply mul_left_cancel₀ h.ne' <;>
    dsimp [denominator,correction] at form <;> zify at form <;>
    rw [form] <;> norm_num [localPoly] <;> ring

private theorem integer_gap {u v k p : ℤ} (lo : 0<k*u+v) (hi : (k+1)*u+v<0) :
    p*u+v≠0 := by
  have slope : u<0 := by nlinarith only [lo,hi]
  rcases le_or_gt p k with le|gt
  · have h := mul_le_mul_of_nonpos_right le slope.le
    omega
  · have h := mul_le_mul_of_nonpos_right (show k+1≤p by omega) slope.le
    omega

set_option maxHeartbeats 3000000 in
private theorem gap_2_2 (u t : ℤ) (hu : 0≤u) (ht : 0≤t) :
    let d := u+3
    let q := 2*d^2+t
    let r := q+2*d
    let k := q+d-1
    0<difference k q r 2 2 ∧ 0< -difference (k+1) q r 2 2 := by
  dsimp [difference,localPoly]
  constructor <;> ring_nf <;> positivity

set_option maxHeartbeats 3000000 in
private theorem gap_3_3 (u t : ℤ) (hu : 0≤u) (ht : 0≤t) :
    let d := u+3
    let q := 2*d^2+t
    let r := q+2*d
    let k := q+d-2
    0<difference k q r 3 3 ∧ 0< -difference (k+1) q r 3 3 := by
  dsimp [difference,localPoly]
  constructor <;> ring_nf <;> positivity

set_option maxHeartbeats 3000000 in
private theorem gap_3_5 (u t : ℤ) (hu : 0≤u) (ht : 0≤t) :
    let d := u+3
    let q := 2*d^2+t
    let r := q+2*d
    let k := q+d-2
    0<difference k q r 3 5 ∧ 0< -difference (k+1) q r 3 5 := by
  dsimp [difference,localPoly]
  constructor <;> ring_nf <;> positivity

set_option maxHeartbeats 3000000 in
private theorem gap_5_3 (u t : ℤ) (hu : 0≤u) (ht : 0≤t) :
    let d := u+3
    let q := 2*d^2+t
    let r := q+2*d
    let k := q+d-2
    0<difference k q r 5 3 ∧ 0< -difference (k+1) q r 5 3 := by
  dsimp [difference,localPoly]
  constructor <;> ring_nf <;> positivity

set_option maxHeartbeats 3000000 in
private theorem gap_5_5 (u t : ℤ) (hu : 0≤u) (ht : 0≤t) :
    let d := u+3
    let q := 2*d^2+t
    let r := q+2*d
    let k := q+d-2
    0<difference k q r 5 5 ∧ 0< -difference (k+1) q r 5 5 := by
  dsimp [difference,localPoly]
  constructor <;> ring_nf <;> positivity


/-- In every surviving exponent pattern, the two inert primes must be separated by more
than the square root of twice the smaller prime. -/
theorem mixed_triple_spacing {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (qr : q<r) (large : 1344<q)
    (ha : 2≤a) (hb : 2≤b) (hit : 3*cubes (p*q^a*r^b)=p*q^a*r^b+2) :
    2*q < (r-q)^2 := by
  have pairs := mixed_triple_five_pairs hp hq hr ps qs rs qr large ha hb hit
  have pq := (Nat.coprime_primes hp hq).mpr (show p≠q by omega)
  have pr := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have co := (Nat.coprime_primes hq hr).mpr qr.ne
  rw [cubes_mul ((Nat.Coprime.mul_left pr (co.pow_left _)).pow_right _),
    cubes_mul (pq.pow_right _), ←Nat.mul_assoc, ←Nat.mul_assoc, split_prime_count hp ps] at hit
  have qa : a=2 ∨ a=3 ∨ a=5 := by
    simp only [five_exponents,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at pairs
    tauto
  have rb : b=2 ∨ b=3 ∨ b=5 := by
    simp only [five_exponents,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at pairs
    tauto
  zify at hit
  rw [localPoly_eq hq qs qa,localPoly_eq hr rs rb] at hit
  let Q := (q:ℤ)
  let R := (r:ℤ)
  let P := (p:ℤ)
  have vanish : difference P Q R a b=0 := by
    dsimp [difference,P,Q,R]; linarith only [hit]
  by_contra! short
  obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨w,hw⟩ := hr.odd_of_ne_two (by omega)
  let u : ℤ := (w:ℤ)-v-3
  have hu : 0≤u := by dsimp [u]; omega
  have formR : R=Q+2*(u+3) := by dsimp [R,Q,u]; omega
  have natdiff : ((r-q:ℕ):ℤ)=R-Q := by dsimp [R,Q]; omega
  zify at short
  rw [natdiff] at short
  let t := Q-2*(u+3)^2
  have ht : 0≤t := by dsimp [t]; change (R-Q)^2≤2*Q at short; rw [formR] at short; nlinarith only [short]
  have formQ : 2*(u+3)^2+t=Q := by dsimp [t]; ring
  have excludes (a b : ℕ) (k : ℤ) (sign : 0<difference k Q R a b ∧ 0< -difference (k+1) Q R a b) :
      difference P Q R a b≠0 := by
    have rewrite (z : ℤ) : difference z Q R a b =
        z*(localPoly Q a*localPoly R b-Q^a*R^b)+(2*localPoly Q a*localPoly R b-2) := by
      dsimp [difference]; ring
    rw [rewrite,rewrite] at sign
    rw [rewrite]
    exact integer_gap sign.1 (by linarith only [sign.2])
  simp only [five_exponents,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at pairs
  rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have sign := gap_2_2 u t hu ht
    dsimp only at sign
    rw [formQ,←formR] at sign
    exact excludes 2 2 (Q+(u+3)-1) sign vanish
  · have sign := gap_3_3 u t hu ht
    dsimp only at sign
    rw [formQ,←formR] at sign
    exact excludes 3 3 (Q+(u+3)-2) sign vanish
  · have sign := gap_3_5 u t hu ht
    dsimp only at sign
    rw [formQ,←formR] at sign
    exact excludes 3 5 (Q+(u+3)-2) sign vanish
  · have sign := gap_5_3 u t hu ht
    dsimp only at sign
    rw [formQ,←formR] at sign
    exact excludes 5 3 (Q+(u+3)-2) sign vanish
  · have sign := gap_5_5 u t hu ht
    dsimp only at sign
    rw [formQ,←formR] at sign
    exact excludes 5 5 (Q+(u+3)-2) sign vanish

end CubicResidueProgress
#print axioms CubicResidueProgress.mixed_triple_spacing
