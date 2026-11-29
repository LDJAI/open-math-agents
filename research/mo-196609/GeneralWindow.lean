import A2Core

namespace SixSquare.Window
open SixSquare.A2

private structure Term where
  coef : ℤ
  i : ℕ
  j : ℕ

private def Term.eval (t : Term) (r s : ℤ) := t.coef * r^t.i * s^t.j
private def val (ts : List Term) (r s : ℤ) := (ts.map (·.eval r s)).sum
private def budget (ts : List Term) := (ts.map (fun t => |t.coef|)).sum
private def deg : List ℕ := [12,9,10,8,4]
private def good (t : Term) : Bool := decide (t.j<5 ∧ t.i≤deg[t.j]?.getD 0)

private theorem monomial {K r s : ℤ} (kp : 1≤K) (hr : K≤r) (lower : K*r≤s)
    (upper : K*s≤r^5) {t : Term} (ok : good t) : K*r^t.i*s^t.j ≤ r^9*s^3 := by
  have r1 : 1≤r := by omega
  have rp : 0≤r := by omega
  have rs : r≤s := by nlinarith only [lower,mul_nonneg (by omega : 0≤K-1) rp]
  have sp : 0≤s := by omega
  have ks : K≤s := by omega
  obtain ⟨c,i,j⟩ := t
  change decide _ = true at ok
  obtain ⟨j5,ij⟩ := of_decide_eq_true ok
  change j<5 at j5
  change i≤deg[j]?.getD 0 at ij
  change K*r^i*s^j ≤ r^9*s^3
  have step (m : ℕ) (hm : i≤m) : K*r^i*s^j ≤ K*r^m*s^j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 hm) (by omega)) (pow_nonneg sp _)
  interval_cases j <;> simp [deg] at ij
  · apply (step 12 ij).trans
    calc
      _ = (K*r)*r^2*r^9 := by ring
      _ ≤ s*s^2*r^9 := mul_le_mul_of_nonneg_right (mul_le_mul lower (pow_le_pow_left₀ rp rs _) (by positivity) sp) (by positivity)
      _ = _ := by ring
  · apply (step 9 ij).trans
    have kss : K≤s^2 := by nlinarith only [ks,mul_nonneg sp (by omega : 0≤s-1)]
    calc
      _ = K*(r^9*s) := by ring
      _ ≤ s^2*(r^9*s) := mul_le_mul_of_nonneg_right kss (by positivity)
      _ = _ := by ring
  · apply (step 10 ij).trans
    calc
      _ = (K*r)*(r^9*s^2) := by ring
      _ ≤ s*(r^9*s^2) := mul_le_mul_of_nonneg_right lower (by positivity)
      _ = _ := by ring
  · apply (step 8 ij).trans
    calc
      _ = K*(r^8*s^3) := by ring
      _ ≤ r*(r^8*s^3) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by ring
  · apply (step 4 ij).trans
    calc
      _ = (K*s)*(r^4*s^3) := by ring
      _ ≤ r^5*(r^4*s^3) := mul_le_mul_of_nonneg_right upper (by positivity)
      _ = _ := by ring

private theorem error_bound (ts : List Term) {K r s : ℤ} (kp : 1≤K) (hr : K≤r)
    (hl : K*r≤s) (hu : K*s≤r^5) (ok : ts.all good) :
    K*|val ts r s|≤budget ts*(r^9*s^3) := by
  have rp : 0≤r := by omega
  have sp : 0≤s := le_trans (mul_nonneg (by omega) rp) hl
  induction ts with
  | nil => simp [val,budget]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have mono := monomial kp hr hl hu ok.1
    have I := ih ok.2
    have one : K*|t.eval r s| ≤ |t.coef| *(r^9*s^3) := by
      unfold Term.eval
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg rp _),abs_of_nonneg (pow_nonneg sp _)]
      nlinarith only [mul_le_mul_of_nonneg_left mono (abs_nonneg t.coef)]
    change K*|t.eval r s+val ts r s|≤(|t.coef|+budget ts)*(r^9*s^3)
    have tri := mul_le_mul_of_nonneg_left (abs_add_le (t.eval r s) (val ts r s)) (by omega : 0≤K)
    nlinarith only [tri,one,I]

private theorem sign_bound (ts : List Term) {k K r s : ℤ} (hk : 1≤k) (kp : 1≤K) (hr : K≤r)
    (hl : K*r≤s) (hu : K*s≤r^5) (ok : ts.all good) (hK : budget ts<K) :
    0<512*k*(k+1)*r^9*s^3 + val ts r s := by
  have rp : 0<r := by omega
  have sp : 0<s := lt_of_lt_of_le (mul_pos (by omega) rp) hl
  have M : 0<r^9*s^3 := by positivity
  have err := lt_of_le_of_lt (error_bound ts kp hr hl hu ok) (mul_lt_mul_of_pos_right hK M)
  have E := (mul_lt_mul_iff_right₀ (by omega : 0<K)).mp err
  have E' := (abs_lt.mp E).1
  have coeff : 1≤512*k*(k+1) := by nlinarith only [hk,sq_nonneg k]
  nlinarith only [E',mul_le_mul_of_nonneg_right coeff M.le]

private def l (k r : ℤ) := r^2+1-(k+1)^2
private def m (k r : ℤ) := -k*r^2+(k+1)^3-2*(k+1)+1
private def A (k r : ℤ) := 4*k*r^2+k*(2-k)
private def B (k r : ℤ) := 4*r^2+1-2*k
private def C (k r : ℤ) := r*(4*(k+1)*r^2+1-k^2)
private def W (k r : ℤ) := 3*r^3+(k^2+3)*r
private def delta (k r : ℤ) := (k^2+7*k+1)*r^2-(k^4+k^3+3*k^2-2*k+1)

private theorem int_zero {a b c x y : ℤ}
    (h : norm4 a b (c-1) (x^2) (y^2)*norm4 a b (c+1) (x^2) (y^2)<0) :
    norm4 a b c (x^2) (y^2)=0 := by
  have gap (v : ℤ) (nz : v≠0) : 0≤v^2-1 := by
    rcases lt_or_gt_of_ne nz with vneg|vpos
    · nlinarith only [mul_nonneg (by omega : 0≤ -v-1) (by omega : 0≤ -v+1)]
    · nlinarith only [mul_nonneg (by omega : 0≤v-1) (by omega : 0≤v+1)]
  by_contra nz
  have Z : (c+a*x+b*y)*(c+a*x-b*y)*(c-a*x+b*y)*(c-a*x-b*y)≠0 := by
    convert nz using 1; unfold norm4; ring
  simp only [mul_ne_zero_iff] at Z
  have P := mul_nonneg (mul_nonneg (mul_nonneg (gap _ Z.1.1.1) (gap _ Z.1.1.2))
    (gap _ Z.1.2)) (gap _ Z.2)
  exact h.not_ge (by convert P using 1; unfold norm4; ring)

private def upperTerms (k : ℤ) : List Term := [
  ⟨16 * k^6 + 48 * k^5 + 64 * k^4 + 48 * k^3 + 16 * k^2, 4, 4⟩,
  ⟨-8 * k^7 - 12 * k^6 - 4 * k^5 + 4 * k^4 + 12 * k^3 + 8 * k^2, 2, 4⟩,
  ⟨k^8 + 2 * k^5 + k^2, 0, 4⟩,
  ⟨-768 * k^3 + 768 * k, 7, 3⟩,
  ⟨352 * k^4 - 640 * k^3 - 640 * k^2 + 352 * k, 5, 3⟩,
  ⟨-64 * k^5 + 280 * k^4 - 280 * k^2 + 64 * k, 3, 3⟩,
  ⟨4 * k^6 - 32 * k^5 + 28 * k^4 + 28 * k^3 - 32 * k^2 + 4 * k, 1, 3⟩,
  ⟨-768 * k^4 - 1536 * k^3 - 768 * k^2, 10, 2⟩,
  ⟨-256 * k^6 + 256 * k^5 - 256 * k^4 - 2304 * k^3 - 1536 * k^2, 8, 2⟩,
  ⟨256 * k^7 + 48 * k^6 + 912 * k^5 + 1728 * k^4 - 368 * k^3 - 912 * k^2 + 192 * k + 64, 6, 2⟩,
  ⟨-112 * k^8 - 136 * k^7 - 684 * k^6 - 676 * k^5 + 436 * k^4 + 140 * k^3 - 392 * k^2 + 112 * k + 32, 4, 2⟩,
  ⟨24 * k^9 + 46 * k^8 + 140 * k^7 + 32 * k^6 - 172 * k^5 + 68 * k^3 - 130 * k^2 + 24 * k + 4, 2, 2⟩,
  ⟨-2 * k^10 - 4 * k^9 - 8 * k^8 - 4 * k^7 - 2 * k^6 - 10 * k^5 - 4 * k^4 + 18 * k^3 - 18 * k^2 + 2 * k, 0, 2⟩,
  ⟨-256 * k^3 + 256 * k, 9, 1⟩,
  ⟨256 * k^5 + 704 * k^4 - 960 * k^3 - 1472 * k^2 - 64 * k, 7, 1⟩,
  ⟨-192 * k^6 + 16 * k^5 + 1904 * k^4 + 1152 * k^3 - 688 * k^2 - 144 * k, 5, 1⟩,
  ⟨48 * k^7 - 140 * k^6 - 640 * k^5 + 172 * k^4 + 604 * k^3 - 64 * k^2 - 28 * k + 16, 3, 1⟩,
  ⟨-4 * k^8 + 24 * k^7 + 52 * k^6 - 84 * k^5 - 52 * k^4 + 64 * k^3 - 4 * k + 4, 1, 1⟩,
  ⟨256 * k^4 + 512 * k^3 + 256 * k^2, 12, 0⟩,
  ⟨-512 * k^6 - 2304 * k^5 - 3328 * k^4 - 1792 * k^3 - 256 * k^2, 10, 0⟩,
  ⟨256 * k^8 + 2048 * k^7 + 5472 * k^6 + 6432 * k^5 + 3200 * k^4 + 288 * k^3 - 160 * k^2, 8, 0⟩,
  ⟨-256 * k^9 - 1472 * k^8 - 3024 * k^7 - 2592 * k^6 - 80 * k^5 + 1424 * k^4 + 800 * k^3 + 48 * k^2 + 32 * k, 6, 0⟩,
  ⟨96 * k^10 + 448 * k^9 + 865 * k^8 + 832 * k^7 + 176 * k^6 - 286 * k^5 + 16 * k^4 + 240 * k^3 - 95 * k^2 - 16 * k, 4, 0⟩,
  ⟨-16 * k^11 - 66 * k^10 - 148 * k^9 - 168 * k^8 - 36 * k^7 + 94 * k^6 + 38 * k^5 + 12 * k^4 + 162 * k^3 - 18 * k^2 - 14 * k, 2, 0⟩,
  ⟨k^12 + 4 * k^11 + 12 * k^10 + 18 * k^9 + 18 * k^8 + 6 * k^7 - k^6 - 6 * k^5 - 21 * k^4 + 28 * k^3 + 3 * k^2 - 2 * k + 1, 0, 0⟩]

private theorem upperTerms_eval (k r s : ℤ) :
    norm4 (A k r) (B k r) (C k r*s+1)
      ((r^2+1)*s^2+l k r) ((r^2-k)*s^2+m k r)
      = 512*k*(k+1)*r^9*s^3 + val (upperTerms k) r s := by
  simp only [A,B,C,l,m,norm4,upperTerms,val,Term.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private def lowerTerms (k : ℤ) : List Term := [
  ⟨-16 * k^6 - 48 * k^5 - 64 * k^4 - 48 * k^3 - 16 * k^2, 4, 4⟩,
  ⟨8 * k^7 + 12 * k^6 + 4 * k^5 - 4 * k^4 - 12 * k^3 - 8 * k^2, 2, 4⟩,
  ⟨-k^8 - 2 * k^5 - k^2, 0, 4⟩,
  ⟨-768 * k^3 + 768 * k, 7, 3⟩,
  ⟨352 * k^4 - 640 * k^3 - 640 * k^2 + 352 * k, 5, 3⟩,
  ⟨-64 * k^5 + 280 * k^4 - 280 * k^2 + 64 * k, 3, 3⟩,
  ⟨4 * k^6 - 32 * k^5 + 28 * k^4 + 28 * k^3 - 32 * k^2 + 4 * k, 1, 3⟩,
  ⟨768 * k^4 + 1536 * k^3 + 768 * k^2, 10, 2⟩,
  ⟨256 * k^6 - 256 * k^5 + 256 * k^4 + 2304 * k^3 + 1536 * k^2, 8, 2⟩,
  ⟨-256 * k^7 - 48 * k^6 - 912 * k^5 - 1728 * k^4 + 368 * k^3 + 912 * k^2 - 192 * k - 64, 6, 2⟩,
  ⟨112 * k^8 + 136 * k^7 + 684 * k^6 + 676 * k^5 - 436 * k^4 - 140 * k^3 + 392 * k^2 - 112 * k - 32, 4, 2⟩,
  ⟨-24 * k^9 - 46 * k^8 - 140 * k^7 - 32 * k^6 + 172 * k^5 - 68 * k^3 + 130 * k^2 - 24 * k - 4, 2, 2⟩,
  ⟨2 * k^10 + 4 * k^9 + 8 * k^8 + 4 * k^7 + 2 * k^6 + 10 * k^5 + 4 * k^4 - 18 * k^3 + 18 * k^2 - 2 * k, 0, 2⟩,
  ⟨-256 * k^3 + 256 * k, 9, 1⟩,
  ⟨256 * k^5 + 704 * k^4 - 960 * k^3 - 1472 * k^2 - 64 * k, 7, 1⟩,
  ⟨-192 * k^6 + 16 * k^5 + 1904 * k^4 + 1152 * k^3 - 688 * k^2 - 144 * k, 5, 1⟩,
  ⟨48 * k^7 - 140 * k^6 - 640 * k^5 + 172 * k^4 + 604 * k^3 - 64 * k^2 - 28 * k + 16, 3, 1⟩,
  ⟨-4 * k^8 + 24 * k^7 + 52 * k^6 - 84 * k^5 - 52 * k^4 + 64 * k^3 - 4 * k + 4, 1, 1⟩,
  ⟨-256 * k^4 - 512 * k^3 - 256 * k^2, 12, 0⟩,
  ⟨512 * k^6 + 2304 * k^5 + 3328 * k^4 + 1792 * k^3 + 256 * k^2, 10, 0⟩,
  ⟨-256 * k^8 - 2048 * k^7 - 5472 * k^6 - 6432 * k^5 - 3200 * k^4 - 288 * k^3 + 160 * k^2, 8, 0⟩,
  ⟨256 * k^9 + 1472 * k^8 + 3024 * k^7 + 2592 * k^6 + 80 * k^5 - 1424 * k^4 - 800 * k^3 - 48 * k^2 - 32 * k, 6, 0⟩,
  ⟨-96 * k^10 - 448 * k^9 - 865 * k^8 - 832 * k^7 - 176 * k^6 + 286 * k^5 - 16 * k^4 - 240 * k^3 + 95 * k^2 + 16 * k, 4, 0⟩,
  ⟨16 * k^11 + 66 * k^10 + 148 * k^9 + 168 * k^8 + 36 * k^7 - 94 * k^6 - 38 * k^5 - 12 * k^4 - 162 * k^3 + 18 * k^2 + 14 * k, 2, 0⟩,
  ⟨-k^12 - 4 * k^11 - 12 * k^10 - 18 * k^9 - 18 * k^8 - 6 * k^7 + k^6 + 6 * k^5 + 21 * k^4 - 28 * k^3 - 3 * k^2 + 2 * k - 1, 0, 0⟩]

private theorem lowerTerms_eval (k r s : ℤ) :
    -norm4 (A k r) (B k r) (C k r*s-1)
      ((r^2+1)*s^2+l k r) ((r^2-k)*s^2+m k r)
      = 512*k*(k+1)*r^9*s^3 + val (lowerTerms k) r s := by
  simp only [A,B,C,l,m,norm4,lowerTerms,val,Term.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem between {k r : ℤ} (hk : 1≤k) (hr : 10*(k+1)^2≤r) :
    0<delta k r ∧ delta k r<2*W k r-1 := by
  obtain ⟨v, hv⟩ := Int.le.dest hk
  have hpv : 0≤(v:ℤ) := by positivity
  obtain ⟨t, ht⟩ := Int.le.dest hr
  have hpt : 0≤(t:ℤ) := by positivity
  have ek : k=1+(v:ℤ) := by omega
  have er : r=10*(k+1)^2+(t:ℤ) := by omega
  rw [er,ek]
  constructor
  · unfold delta
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold delta W
    ring_nf
    positivity


private theorem line_impossible {k r s x y : ℤ} (hk : 1≤k) (hr : 10*(k+1)^2≤r)
    (hs : 0<s) (X : x^2=(r^2+1)*s^2+l k r) (Y : y^2=(r^2-k)*s^2+m k r)
    (line : A k r*x + B k r*y=C k r*s) : False := by
  let L := l k r
  let M := m k r
  let V := M*(r^2+1)-L*(r^2-k)
  have conic : M*x^2-L*y^2=V*s^2 := by rw [X,Y]; dsimp [V,L,M]; ring
  let T := M*B k r*x+L*A k r*y
  have identity : T^2 =
      (k*(k+1)*s)^2*((W k r)^2-delta k r) := by
    calc
      _ = (M*(B k r)^2-L*(A k r)^2)*(M*x^2-L*y^2)+
            L*M*(A k r*x+B k r*y)^2 := by dsimp [T]; ring
      _ = _ := by rw [conic,line]; dsimp [V,L,M,l,m,A,B,C,W,delta]; ring
  have kp : 0<k := by omega
  have den : (k*(k+1)*s:ℤ)≠0 := by positivity
  have I : IsSquare ((W k r)^2-delta k r) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(T:ℚ)/((k*(k+1)*s:ℤ):ℚ), ?_⟩
    have den' : ((k*(k+1)*s:ℤ):ℚ)≠0 := by exact_mod_cast den
    rw [← sq,div_pow]
    apply (eq_div_iff (pow_ne_zero _ den')).2
    exact_mod_cast (by nlinarith only [identity] :
      ((W k r)^2-delta k r)*(k*(k+1)*s)^2 = T^2)
  obtain ⟨w, hw⟩ := I
  have E : |w|^2=(W k r)^2-delta k r := by rw [sq_abs,pow_two,←hw]
  obtain ⟨dl,dh⟩ := between hk hr
  have rpos : 0<r := by nlinarith only [hr,hk,sq_nonneg k]
  have wpos : 0<W k r := by unfold W; positivity
  have wsmall : |w|<W k r := by
    by_contra! z
    nlinarith only [pow_le_pow_left₀ wpos.le z 2,E,dl]
  have ws : |w|≤W k r-1 := by omega
  nlinarith only [pow_le_pow_left₀ (abs_nonneg w) ws 2,E,dh]

/-- An explicit parameter-dependent integer window for the two product roots.
Both quantifiers are effective, since K is constructed from polynomial coefficients. -/
theorem root_window (k : ℤ) (hk : 1≤k) :
    ∃ K : ℤ, 1≤K ∧ ∀ r s x y : ℤ, K≤r → K*r≤s → K*s≤r^5 →
      x^2=(r^2+1)*s^2+(r^2+1-(k+1)^2) →
      y^2=(r^2-k)*s^2+(-k*r^2+(k+1)^3-2*(k+1)+1) → False := by
  let K := max (10*(k+1)^2) (1+max (budget (upperTerms k)) (budget (lowerTerms k)))
  have hK : 10*(k+1)^2 ≤ K := le_max_left _ _
  have kp : 1≤K := by nlinarith only [hK,hk,sq_nonneg k]
  refine ⟨K,kp,?_⟩
  intro r s x y hr hl hu X Y
  have sp : 0<s := lt_of_lt_of_le (mul_pos (by omega : 0<K) (by omega : 0<r)) hl
  have up : budget (upperTerms k)<K := by
    dsimp [K]; omega
  have low : budget (lowerTerms k)<K := by
    dsimp [K]; omega
  have p := sign_bound (upperTerms k) hk kp hr hl hu (by rfl) up
  have q := sign_bound (lowerTerms k) hk kp hr hl hu (by rfl) low
  rw [← upperTerms_eval] at p
  rw [← lowerTerms_eval] at q
  change x^2=(r^2+1)*s^2+l k r at X
  change y^2=(r^2-k)*s^2+m k r at Y
  rw [← X,← Y] at p q
  have line := signs (int_zero (mul_neg_of_neg_of_pos (neg_pos.mp q) p))
  have R := hK.trans hr
  rcases line with h|h|h|h
  · exact line_impossible hk R sp X Y h
  · exact line_impossible (x:=x) (y:=-y) hk R sp X (by simpa using Y) (by linarith only [h])
  · exact line_impossible (x:=-x) (y:=y) hk R sp (by simpa using X) Y (by linarith only [h])
  · exact line_impossible (x:=-x) (y:=-y) hk R sp (by simpa using X) (by simpa using Y) (by linarith only [h])

end SixSquare.Window
