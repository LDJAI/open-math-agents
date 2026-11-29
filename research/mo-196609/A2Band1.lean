import A2Core

namespace SixSquare.A2

private theorem sign_1_P_0 {r s : ℤ} (hr : 5 ≤ r)
    (hlu : 4 * r^3 < 8 * r^5) (hl : 4 * r^3 ≤ s) (hu : s ≤ 8 * r^5) :
    0 < norm4 (4 * r^2 + 1) (4 * r^2 - 1) ((8 * r^3)*s+(2)) ((r^2+1)*s^2+r^2-3) ((r^2-1)*s^2+5-r^2) := by
  have h0 := (cert_pos [131072,0,0,0,-139264,0,48128,0,-40960,0,32768,0,-5120,0,1988,0,224,0,64] hr (by decide))
  have h1 := (cert_pos [786432,0,327680,0,-802816,0,-12288,0,-10240,0,-82432,0,115968,0,-19968,0,7952,0,896,0,256] hr (by decide))
  have h2 := (cert_pos [1572864,0,1769472,0,-1540096,0,-806912,0,221184,0,-189952,0,-19456,0,152192,0,-29696,0,11928,0,1344,0,384] hr (by decide))
  have h3 := (cert_pos [1048576,0,3145728,0,-983040,0,-1572864,0,106496,0,20480,0,-160768,0,44544,0,87552,0,-19968,0,7952,0,896,0,256] hr (by decide))
  have h4 := (cert_pos [1835008,0,0,0,-770048,0,-262144,0,184320,0,-81920,0,-28160,0,22528,0,18560,0,-5120,0,1988,0,224,0,64] hr (by decide))
  apply bern4 hlu hl hu h0 h1 h2 h3 h4
  simp only [horner,List.foldl_cons,List.foldl_nil,norm4]
  ring

private theorem sign_1_P_1 {r s : ℤ} (hr : 5 ≤ r)
    (hlu : 4 * r^3 < 8 * r^5) (hl : 4 * r^3 ≤ s) (hu : s ≤ 8 * r^5) :
    0 < -norm4 (4 * r^2 + 1) (4 * r^2 - 1) ((8 * r^3)*s+(-2)) ((r^2+1)*s^2+r^2-3) ((r^2-1)*s^2+5-r^2) := by
  have h0 := (cert_pos [131072,0,0,0,-8192,0,-48128,0,16384,0,0,0,6144,0,-1988,0,-224,0,-64] hr (by decide))
  have h1 := (cert_pos [786432,0,-65536,0,-81920,0,-135168,0,-38912,0,74240,0,-15616,0,23040,0,-7952,0,-896,0,-256] hr (by decide))
  have h2 := (cert_pos [1572864,0,-196608,0,-229376,0,-77824,0,-221184,0,42496,0,142336,0,-47744,0,32768,0,-11928,0,-1344,0,-384] hr (by decide))
  have h3 := (cert_pos [1048576,0,0,0,-196608,0,-196608,0,-106496,0,-20480,0,13312,0,127488,0,-48640,0,20992,0,-7952,0,-896,0,-256] hr (by decide))
  have h4 := (cert_pos [262144,0,0,0,-409600,0,262144,0,-184320,0,81920,0,-20992,0,43008,0,-16512,0,5120,0,-1988,0,-224,0,-64] hr (by decide))
  apply bern4 hlu hl hu h0 h1 h2 h3 h4
  simp only [horner,List.foldl_cons,List.foldl_nil,norm4]
  ring

private theorem sign_1_Q_0 {r s : ℤ} (hr : 5 ≤ r)
    (hlu : 4 * r^3 < 8 * r^5) (hl : 4 * r^3 ≤ s) (hu : s ≤ 8 * r^5) :
    0 < -norm4 (2 * r^2 + 1) (1 - 2 * r^2) ((4 * r)*s+(2)) ((r^2+1)*s^2+r^2-3) ((r^2-1)*s^2+5-r^2) := by
  have h0 := (cert_pos [12288,0,16384,0,-9792,0,-9728,0,-3616,0,-2816,0,-740,0,-96,0,-64] hr (by decide))
  have h1 := (cert_pos [81920,0,73728,0,-34816,0,-46336,0,-32256,0,-13696,0,-8704,0,-2704,0,-384,0,-256] hr (by decide))
  have h2 := (cert_pos [180224,0,131072,0,-30720,0,-69632,0,-96640,0,-28672,0,-25920,0,-8704,0,-3672,0,-576,0,-384] hr (by decide))
  have h3 := (cert_pos [131072,0,163840,0,-16384,0,-53248,0,-67584,0,-77056,0,512,0,-25216,0,-2560,0,-2192,0,-384,0,-256] hr (by decide))
  have h4 := (cert_pos [131072,0,-32768,0,-32768,0,14336,0,-40960,0,-17984,0,6656,0,-9376,0,256,0,-484,0,-96,0,-64] hr (by decide))
  apply bern4 hlu hl hu h0 h1 h2 h3 h4
  simp only [horner,List.foldl_cons,List.foldl_nil,norm4]
  ring

private theorem sign_1_Q_1 {r s : ℤ} (hr : 5 ≤ r)
    (hlu : 4 * r^3 < 8 * r^5) (hl : 4 * r^3 ≤ s) (hu : s ≤ 8 * r^5) :
    0 < norm4 (2 * r^2 + 1) (1 - 2 * r^2) ((4 * r)*s+(-2)) ((r^2+1)*s^2+r^2-3) ((r^2-1)*s^2+5-r^2) := by
  have h0 := (cert_pos [20480,0,-16384,0,-14784,0,9728,0,7712,0,-5376,0,228,0,96,0,64] hr (by decide))
  have h1 := (cert_pos [114688,0,-40960,0,-112640,0,21760,0,40448,0,9600,0,-16896,0,1168,0,384,0,256] hr (by decide))
  have h2 := (cert_pos [212992,0,65536,0,-264192,0,-77824,0,96640,0,53248,0,-10944,0,-18944,0,2136,0,576,0,384] hr (by decide))
  have h3 := (cert_pos [131072,0,229376,0,-180224,0,-241664,0,67584,0,77056,0,24064,0,-19840,0,-8704,0,1680,0,384,0,256] hr (by decide))
  have h4 := (cert_pos [131072,0,32768,0,-163840,0,-14336,0,40960,0,17984,0,1536,0,-7008,0,-1280,0,484,0,96,0,64] hr (by decide))
  apply bern4 hlu hl hu h0 h1 h2 h3 h4
  simp only [horner,List.foldl_cons,List.foldl_nil,norm4]
  ring

private theorem o_1_0 {r : ℤ} (hr : 5 ≤ r) :
    obst r (4 * r^2 + 1) (4 * r^2 - 1) (8 * r^3) (2 * r^2 + 1) (1 - 2 * r^2) (4 * r) ≠ 0 := by
  have H := (cert_pos [24,0,-96,0,8] hr (by decide))
  intro hz
  apply H.ne'
  simp only [horner,List.foldl_cons,List.foldl_nil]
  unfold obst at hz
  linear_combination hz

private theorem o_1_1 {r : ℤ} (hr : 5 ≤ r) :
    obst r (4 * r^2 + 1) (4 * r^2 - 1) (8 * r^3) (2 * r^2 + 1) (-(1 - 2 * r^2)) (4 * r) ≠ 0 := by
  have H := (cert_pos [512,0,-3072,0,5216,0,-3328,0,832,0,-128,0,0] hr (by decide))
  intro hz
  apply H.ne'
  simp only [horner,List.foldl_cons,List.foldl_nil]
  unfold obst at hz
  linear_combination hz

private theorem o_1_2 {r : ℤ} (hr : 5 ≤ r) :
    obst r (4 * r^2 + 1) (4 * r^2 - 1) (8 * r^3) (-(2 * r^2 + 1)) (1 - 2 * r^2) (4 * r) ≠ 0 := by
  have H := (cert_pos [512,0,-1024,0,-2976,0,-1536,0,-192,0,-128,0,0] hr (by decide))
  intro hz
  apply H.ne'
  simp only [horner,List.foldl_cons,List.foldl_nil]
  unfold obst at hz
  linear_combination hz

private theorem o_1_3 {r : ℤ} (hr : 5 ≤ r) :
    obst r (4 * r^2 + 1) (4 * r^2 - 1) (8 * r^3) (-(2 * r^2 + 1)) (-(1 - 2 * r^2)) (4 * r) ≠ 0 := by
  have H := (cert_pos [3584,0,-6144,0,280,0,-96,0,8] hr (by decide))
  intro hz
  apply H.ne'
  simp only [horner,List.foldl_cons,List.foldl_nil]
  unfold obst at hz
  linear_combination hz

theorem strip1 {r s x y : ℤ} (hr : 5 ≤ r)
    (hl : 4 * r^3 ≤ s) (hu : s ≤ 8 * r^5)
    (hx : Even x) (hy : Even y) (xp : x^2=(r^2+1)*s^2+r^2-3)
    (yp : y^2=(r^2-1)*s^2+5-r^2) : False := by
  have rp : 0 < r := by omega
  have hsu : s ≠ 0 := by
    have low : 0 < 4 * r^3 := by positivity
    omega
  have hlu : 4 * r^3 < 8 * r^5 := by
    have hr2 : 16 ≤ r^2 := by nlinarith only [mul_nonneg (show 0 ≤ r-4 by omega) (show 0 ≤ r+4 by omega)]
    exact sub_pos.mp (by first | positivity | nlinarith only [mul_pos (show 0 < 8*r^2-4 by omega) (pow_pos rp 3)])
  have hP : norm4 (4 * r^2 + 1) (4 * r^2 - 1) ((8 * r^3)*s) (x^2) (y^2) = 0 := by
    apply signed_zero hx hy (show Even ((8 * r^3)*s) from ⟨(4 * r^3)*s,by ring⟩)
    rw [xp,yp]
    have p := sign_1_P_0 hr hlu hl hu
    have q := sign_1_P_1 hr hlu hl hu
    have H := mul_neg_of_neg_of_pos (neg_pos.mp q) p
    simp only [sub_eq_add_neg] at *
    first | exact H | rwa [mul_comm]
  have hQ : norm4 (2 * r^2 + 1) (1 - 2 * r^2) ((4 * r)*s) (x^2) (y^2) = 0 := by
    apply signed_zero hx hy (show Even ((4 * r)*s) from ⟨(2 * r)*s,by ring⟩)
    rw [xp,yp]
    have p := sign_1_Q_0 hr hlu hl hu
    have q := sign_1_Q_1 hr hlu hl hu
    have H := mul_neg_of_neg_of_pos (neg_pos.mp p) q
    simp only [sub_eq_add_neg] at *
    first | exact H | rwa [mul_comm]
  exact strip_logic hsu xp yp hP hQ (o_1_0 hr) (o_1_1 hr) (o_1_2 hr) (o_1_3 hr)


end SixSquare.A2
