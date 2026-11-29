import A2Bounds

namespace SixSquare.A2
open Real

/-- Fujita, Theorem 2.9, with the smaller radical listed first. -/
def FujitaEstimate : Prop :=
  ∀ N p m q : ℤ, 26 ≤ N → 0 < q →
    (181*(N:ℝ))⁻¹ * (q:ℝ)^(-1 -
      log (12*√3*(N:ℝ)+24) / log (27*((N:ℝ)^2-1)/32)) <
    max |√(1-1/(N:ℝ))-(p:ℝ)/(q:ℝ)| |√(1+1/(N:ℝ))-(m:ℝ)/(q:ℝ)|

/-- Rickert's simultaneous √2 and √3 bound as quoted in Bennett (1.3). -/
def RickertEstimate : Prop :=
  ∀ p m q : ℤ, 0<p → 0<m → 0<q →
    (10^7:ℝ)⁻¹ * (q:ℝ)^(-(1913/1000:ℝ)) <
    max |√2-(p:ℝ)/(q:ℝ)| |√3-(m:ℝ)/(q:ℝ)|

private theorem sq_error {t p q K : ℝ} (ht : 1/2<t) (hp : 0≤p) (hq : 0<q)
    (hk : 0<K) (h : |(t*q)^2-p^2|≤K) : |t-p/q| < 2*K/q^2 := by
  have diff : |t*q-p| * (t*q+p)=|(t*q)^2-p^2| := by
    have ht0 : 0 < t := by linarith
    rw [← abs_of_nonneg (show 0≤t*q+p by positivity), ← abs_mul]
    congr 1; ring
  have fac : q/2<t*q+p := by nlinarith only [mul_lt_mul_of_pos_right ht hq,hp]
  rw [← mul_div_cancel_right₀ t hq.ne', ← sub_div,abs_div, abs_of_pos hq]
  apply (div_lt_div_iff₀ hq (sq_pos_of_pos hq)).2
  have e := mul_le_mul_of_nonneg_left fac.le (abs_nonneg (t*q-p))
  rw [diff] at e
  by_cases z : |t*q-p|=0
  · rw [z,zero_mul]; exact mul_pos (mul_pos (by norm_num) hk) hq
  have J := mul_lt_mul_of_pos_left fac (lt_of_le_of_ne (abs_nonneg _) (Ne.symm z))
  rw [diff] at J
  nlinarith only [mul_lt_mul_of_pos_right (lt_of_lt_of_le J h) hq]

private theorem log_bound {q D U e : ℝ} (hq : 0<q) (hd : 0<D) (hu : 0<U)
    (h : D⁻¹*q^e<U/q^2) : (e+2)*log q < log (D*U) := by
  have g : q^e*q^2 < D*U := by
    have g' := (lt_div_iff₀ (sq_pos_of_pos hq)).mp h
    calc
      _ = D*(D⁻¹*q^e*q^2) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left g' hd
  have L := log_lt_log (mul_pos (rpow_pos_of_pos hq _) (sq_pos_of_pos hq)) g
  rw [log_mul (rpow_pos_of_pos hq _).ne' (sq_pos_of_pos hq).ne', log_rpow hq,log_pow] at L
  norm_num at L
  nlinarith only [L]

private theorem sqrt_half {x : ℝ} (h : 1/4<x) : 1/2<√x := by
  have s := Real.sq_sqrt (by linarith : 0≤x)
  nlinarith only [s,h, Real.sqrt_nonneg x]

theorem sqrt23_ceiling (R : RickertEstimate) : Sqrt23Ceiling := by
  intro u s v hu hs hv eqs eqv
  have sp : 0<s := by
    by_contra! h
    have e : s=0 := by omega
    rw [e] at eqs
    omega
  have vp : 0<v := by
    by_contra! h
    have e : v=0 := by omega
    rw [e] at eqv
    omega
  let q : ℝ := 2*(u:ℝ)
  have qp : 0<q := by dsimp [q]; positivity
  have es : (s:ℝ)^2=2*(u:ℝ)^2-23 := by exact_mod_cast eqs
  have ev : (v:ℝ)^2=12*(u:ℝ)^2-143 := by exact_mod_cast eqv
  have err1 := sq_error (p:=2*(s:ℝ)) (q:=q) (K:=143) (sqrt_half (by norm_num : (1/4:ℝ)<2))
    (by positivity) qp (by norm_num) (by
      dsimp [q]; rw [mul_pow (√2), Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      apply abs_le.mpr; constructor <;> nlinarith only [es])
  have err2 := sq_error (p:=(v:ℝ)) (q:=q) (K:=143) (sqrt_half (by norm_num : (1/4:ℝ)<3))
    (by exact_mod_cast hv) qp (by norm_num) (by
      dsimp [q]; rw [mul_pow (√3), Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
      apply abs_le.mpr; constructor <;> nlinarith only [ev])
  have J := R (2*s) v (2*u) (by omega) vp (by omega)
  push_cast at J
  change _ < max |√2-2*(s:ℝ)/q| |√3-(v:ℝ)/q| at J
  have Z := log_bound (D:=10^7) (U:=2*143) qp (by norm_num) (by norm_num)
    (lt_trans J (max_lt err1 err2))
  have numC : ((10^7:ℝ)*(2*143))^1000 < ((10:ℝ)^115)^87 := by
    calc
      _ < ((10:ℝ)^10)^1000 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
      _ < _ := by
        rw [← pow_mul,← pow_mul]
        apply pow_lt_pow_right₀ (by norm_num : (1:ℝ)<10)
        decide
  have C := log_lt_log (by positivity) numC
  rw [log_pow,log_pow] at C
  have Z' : (87:ℝ)*log q < 1000*log ((10:ℝ)^7*(2*143)) := by
    calc
      _ = 1000*((-(1913/1000:ℝ)+2)*log q) := by ring
      _ < _ := mul_lt_mul_of_pos_left Z (by norm_num)
  have CZ : (87:ℝ)*log q < 87*log ((10:ℝ)^115) := lt_trans Z' C
  have Q : q < (10:ℝ)^115 := (log_lt_log_iff qp (by positivity)).mp
    ((mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<87)).mp CZ)
  have sqs : (s:ℝ)<q := by
    by_contra! h
    have sq := pow_le_pow_left₀ qp.le h 2
    dsimp [q] at sq
    nlinarith only [sq,es,sq_nonneg (u:ℝ)]
  exact_mod_cast (le_of_lt (lt_trans sqs Q))

private theorem near_log_ratio {N : ℝ} {d : ℕ} (hN : 49 ≤ N)
    (h : (22*N)^100*(5:ℝ)^d < (4*N^2)^d) :
    log (12*√3*N+24) / log (27*(N^2-1)/32) < (d:ℝ)/100 := by
  let T := 12*√3*N+24
  let V := 27*(N^2-1)/32
  have np : 0<N := by linarith
  have tpos : 0<T := by dsimp [T]; positivity
  have vbig : 1<V := by dsimp [V]; nlinarith only [sq_nonneg (N-49),hN]
  have t22 : T<22*N := by
    have sq3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hrt : √3<7/4 := by nlinarith only [sq3, Real.sqrt_nonneg 3]
    dsimp [T]
    nlinarith only [mul_lt_mul_of_pos_right hrt np,hN]
  have v4 : 4*N^2/5≤V := by dsimp [V]; nlinarith only [sq_nonneg (N-49),hN]
  have frac : (22*N)^100 < (4*N^2/5)^d := by
    rw [div_pow]
    exact (lt_div_iff₀ (by positivity)).mpr h
  have lt : T^100 < V^d := lt_of_lt_of_le (lt_trans
    (pow_lt_pow_left₀ t22 tpos.le (by decide)) frac)
    (pow_le_pow_left₀ (by positivity) v4 _)
  have L := log_lt_log (pow_pos tpos _) lt
  rw [log_pow,log_pow] at L
  change log T / log V < (d:ℝ)/100
  apply (div_lt_iff₀ (log_pos vbig)).2
  push_cast at L
  linarith only [L]

theorem near_unit_ceiling (F : FujitaEstimate) : NearUnitCeiling := by
  intro r s x y d hr hs hx hy xp yp hd cert
  let N : ℝ := (r:ℝ)^2
  let q : ℝ := (r:ℝ)*(s:ℝ)
  have hrr : (7:ℝ)≤r := by exact_mod_cast hr
  have hss : (1:ℝ)≤s := by exact_mod_cast (show (1:ℤ)≤s by omega)
  have hN : 49≤N := by dsimp [N]; nlinarith only [sq_nonneg ((r:ℝ)-7),hrr]
  have np : 0<N := by linarith
  have qlarge : 1<q := by dsimp [q]; nlinarith only [mul_nonneg (by linarith : 0≤(r:ℝ)-7) (by linarith : 0≤(s:ℝ)-1),hrr,hss]
  have qp : 0<q := by linarith
  have qc : q^2=N*(s:ℝ)^2 := by dsimp [q,N]; ring
  have mx : (x:ℝ)^2=(N+1)*(s:ℝ)^2+N-3 := by dsimp [N]; exact_mod_cast xp
  have my : (y:ℝ)^2=(N-1)*(s:ℝ)^2+5-N := by dsimp [N]; exact_mod_cast yp
  have inv : 1/N<1/2 := (div_lt_iff₀ np).2 (by linarith)
  have pl : 1/4 < 1+1/N := by
    have hpos : 0<1/N := by positivity
    linarith
  have mi : 1/4 < 1-1/N := by linarith
  have eu := sq_error (p:=(x:ℝ)) (q:=q) (K:=N) (sqrt_half pl)
    (by exact_mod_cast hx) qp np (by
      rw [mul_pow,Real.sq_sqrt (by linarith : 0≤1+1/N),qc,mx]
      have eq : (1+1/N)*(N*(s:ℝ)^2)-((N+1)*(s:ℝ)^2+N-3)=3-N := by field_simp; ring
      rw [eq]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have el := sq_error (p:=(y:ℝ)) (q:=q) (K:=N) (sqrt_half mi)
    (by exact_mod_cast hy) qp np (by
      rw [mul_pow,Real.sq_sqrt (by linarith : 0≤1-1/N),qc,my]
      have eq : (1-1/N)*(N*(s:ℝ)^2)-((N-1)*(s:ℝ)^2+5-N)=N-5 := by field_simp; ring
      rw [eq]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have h26 : (26:ℤ)≤r^2 := by exact_mod_cast (show (26:ℝ)≤(r:ℝ)^2 by change 26≤N; linarith)
  have F' := F (r^2) y x (r*s) h26 (mul_pos (by omega) hs)
  push_cast at F'
  let lam := log (12*√3*N+24) / log (27*(N^2-1)/32)
  change (181*N)⁻¹ * q^(-1-lam) < max |√(1-1/N)-(y:ℝ)/q| |√(1+1/N)-(x:ℝ)/q| at F'
  have J := log_bound (D:=181*N) (U:=2*N) qp (by positivity) (by positivity)
    (lt_trans F' (max_lt el eu))
  have J' : (1-lam)*log q < log (362*N^2) := by
    convert J using 2 <;> ring
  have E : lam < (d:ℝ)/100 := near_log_ratio hN (by dsimp [N]; exact_mod_cast cert)
  have L := mul_lt_mul_of_pos_right E (log_pos qlarge)
  have T : (100-(d:ℝ))*log q < 100*log (362*N^2) := by nlinarith only [J',L]
  have Z : q^(100-d)<(362*N^2)^100 := by
    apply (log_lt_log_iff (pow_pos qp _) (by positivity)).mp
    rw [log_pow,log_pow,Nat.cast_sub (by omega : d≤100)]
    push_cast
    exact T
  dsimp [q,N] at Z
  exact_mod_cast Z

end SixSquare.A2
