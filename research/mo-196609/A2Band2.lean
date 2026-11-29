import A2Core

namespace SixSquare.A2

private theorem sign_2_Q_0 {r s : ℤ} (hr : 5 ≤ r)
    (hlu : 8 * r^5 < 32 * r^5) (hl : 8 * r^5 ≤ s) (hu : s ≤ 32 * r^5) :
    0 < -norm4 (2 * r^2 + 1) (1 - 2 * r^2) ((4 * r)*s+(2)) ((r^2+1)*s^2+r^2-3) ((r^2-1)*s^2+5-r^2) := by
  have h0 := (cert_pos [131072,0,-32768,0,-32768,0,14336,0,-40960,0,-17984,0,6656,0,-9376,0,256,0,-484,0,-96,0,-64] hr (by decide))
  have h1 := (cert_pos [1703936,0,-425984,0,-622592,0,143360,0,-409600,0,-179456,0,51200,0,-62080,0,-512,0,-1936,0,-384,0,-256] hr (by decide))
  have h2 := (cert_pos [7864320,0,-2113536,0,-3735552,0,473088,0,-1351680,0,-591744,0,132096,0,-129984,0,-3072,0,-2904,0,-576,0,-384] hr (by decide))
  have h3 := (cert_pos [14680064,0,-4849664,0,-8388608,0,573440,0,-1638400,0,-717056,0,137216,0,-111232,0,-3584,0,-1936,0,-384,0,-256] hr (by decide))
  have h4 := (cert_pos [8388608,0,-4456448,0,-5242880,0,229376,0,-655360,0,-286784,0,49664,0,-33952,0,-1280,0,-484,0,-96,0,-64] hr (by decide))
  apply bern4 hlu hl hu h0 h1 h2 h3 h4
  simp only [horner,List.foldl_cons,List.foldl_nil,norm4]
  ring

private theorem sign_2_Q_1 {r s : ℤ} (hr : 5 ≤ r)
    (hlu : 8 * r^5 < 32 * r^5) (hl : 8 * r^5 ≤ s) (hu : s ≤ 32 * r^5) :
    0 < norm4 (2 * r^2 + 1) (1 - 2 * r^2) ((4 * r)*s+(-2)) ((r^2+1)*s^2+r^2-3) ((r^2-1)*s^2+5-r^2) := by
  have h0 := (cert_pos [131072,0,32768,0,-163840,0,-14336,0,40960,0,17984,0,1536,0,-7008,0,-1280,0,484,0,96,0,64] hr (by decide))
  have h1 := (cert_pos [1703936,0,425984,0,-1933312,0,-143360,0,409600,0,179456,0,6144,0,-52608,0,-6656,0,1936,0,384,0,256] hr (by decide))
  have h2 := (cert_pos [7864320,0,2113536,0,-8060928,0,-473088,0,1351680,0,591744,0,-9216,0,-115776,0,-12288,0,2904,0,576,0,384] hr (by decide))
  have h3 := (cert_pos [14680064,0,4849664,0,-13631488,0,-573440,0,1638400,0,717056,0,-30720,0,-101760,0,-9728,0,1936,0,384,0,256] hr (by decide))
  have h4 := (cert_pos [8388608,0,4456448,0,-7340032,0,-229376,0,655360,0,286784,0,-16896,0,-31584,0,-2816,0,484,0,96,0,64] hr (by decide))
  apply bern4 hlu hl hu h0 h1 h2 h3 h4
  simp only [horner,List.foldl_cons,List.foldl_nil,norm4]
  ring

private theorem sign_2_R_0 {r s : ℤ} (hr : 5 ≤ r)
    (hlu : 8 * r^5 < 32 * r^5) (hl : 8 * r^5 ≤ s) (hu : s ≤ 32 * r^5) :
    0 < -norm4 (12 * r^4 + 10 * r^2 + 1) (-12 * r^4 + 10 * r^2 - 1) ((32 * r^3)*s+(2)) ((r^2+1)*s^2+r^2-3) ((r^2-1)*s^2+5-r^2) := by
  have h0 := (cert_pos [9437184,0,113246208,0,-25034752,0,-111673344,0,12262400,0,17342464,0,-2846208,0,-1134592,0,-2239168,0,1220096,0,-1061600,0,79616,0,-15332,0,-608,0,-64] hr (by decide))
  have h1 := (cert_pos [207618048,0,1132462080,0,-395051008,0,-1116733440,0,139538432,0,169443328,0,-22702080,0,-13041664,0,-7122688,0,3909632,0,-4258688,0,318464,0,-61328,0,-2432,0,-256] hr (by decide))
  have h2 := (cert_pos [1330642944,0,3737124864,0,-2170945536,0,-3685220352,0,554502144,0,554385408,0,-75082752,0,-27377664,0,-7836288,0,4426752,0,-6406464,0,477696,0,-91992,0,-3648,0,-384] hr (by decide))
  have h3 := (cert_pos [3095396352,0,4529848320,0,-4814012416,0,-4466933760,0,886304768,0,669810688,0,-93444096,0,-20168704,0,-3261184,0,2004992,0,-4283264,0,318464,0,-61328,0,-2432,0,-256] hr (by decide))
  have h4 := (cert_pos [1962934272,0,1811939328,0,-3395289088,0,-1786773504,0,457751552,0,267526144,0,-38217216,0,-4698112,0,-308416,0,267776,0,-1073888,0,79616,0,-15332,0,-608,0,-64] hr (by decide))
  apply bern4 hlu hl hu h0 h1 h2 h3 h4
  simp only [horner,List.foldl_cons,List.foldl_nil,norm4]
  ring

private theorem sign_2_R_1 {r s : ℤ} (hr : 5 ≤ r)
    (hlu : 8 * r^5 < 32 * r^5) (hl : 8 * r^5 ≤ s) (hu : s ≤ 32 * r^5) :
    0 < norm4 (12 * r^4 + 10 * r^2 + 1) (-12 * r^4 + 10 * r^2 - 1) ((32 * r^3)*s+(-2)) ((r^2+1)*s^2+r^2-3) ((r^2-1)*s^2+5-r^2) := by
  have h0 := (cert_pos [66060288,0,-113246208,0,-52559872,0,111673344,0,-1252352,0,-17342464,0,5991936,0,-6729728,0,3418816,0,-1875456,0,1053408,0,-79616,0,15332,0,608,0,64] hr (by decide))
  have h1 := (cert_pos [773849088,0,-1132462080,0,-613679104,0,1116733440,0,3592192,0,-169443328,0,44722176,0,-42008576,0,15380224,0,-8497152,0,4201344,0,-318464,0,61328,0,2432,0,256] hr (by decide))
  have h2 := (cert_pos [3199205376,0,-3737124864,0,-2484731904,0,3685220352,0,106100736,0,-554385408,0,122268672,0,-90587136,0,25531008,0,-14257152,0,6283584,0,-477696,0,91992,0,3648,0,384] hr (by decide))
  have h3 := (cert_pos [5360320512,0,-4529848320,0,-3876585472,0,4466933760,0,346820608,0,-669810688,0,134338560,0,-82067456,0,18596608,0,-10524672,0,4176768,0,-318464,0,61328,0,2432,0,256] hr (by decide))
  have h4 := (cert_pos [2868903936,0,-1811939328,0,-1570766848,0,1786773504,0,246891520,0,-267526144,0,50800128,0,-26759168,0,5027008,0,-2889216,0,1041120,0,-79616,0,15332,0,608,0,64] hr (by decide))
  apply bern4 hlu hl hu h0 h1 h2 h3 h4
  simp only [horner,List.foldl_cons,List.foldl_nil,norm4]
  ring

private theorem o_2_0 {r : ℤ} (hr : 5 ≤ r) :
    obst r (2 * r^2 + 1) (1 - 2 * r^2) (4 * r) (12 * r^4 + 10 * r^2 + 1) (-12 * r^4 + 10 * r^2 - 1) (32 * r^3) ≠ 0 := by
  have H := (cert_pos [24,0,-96,0,8] hr (by decide))
  intro hz
  apply H.ne'
  simp only [horner,List.foldl_cons,List.foldl_nil]
  unfold obst at hz
  linear_combination hz

private theorem o_2_1 {r : ℤ} (hr : 5 ≤ r) :
    obst r (2 * r^2 + 1) (1 - 2 * r^2) (4 * r) (12 * r^4 + 10 * r^2 + 1) (-(-12 * r^4 + 10 * r^2 - 1)) (32 * r^3) ≠ 0 := by
  have H := (cert_pos [4608,0,-18432,0,-20480,0,92160,0,-83840,0,28672,0,-3232,0,128,0,0] hr (by decide))
  intro hz
  apply H.ne'
  simp only [horner,List.foldl_cons,List.foldl_nil]
  unfold obst at hz
  linear_combination -hz

private theorem o_2_2 {r : ℤ} (hr : 5 ≤ r) :
    obst r (2 * r^2 + 1) (1 - 2 * r^2) (4 * r) (-(12 * r^4 + 10 * r^2 + 1)) (-12 * r^4 + 10 * r^2 - 1) (32 * r^3) ≠ 0 := by
  have H := (cert_pos [4608,0,-18432,0,-20480,0,34816,0,47232,0,15360,0,864,0,128,0,0] hr (by decide))
  intro hz
  apply H.ne'
  simp only [horner,List.foldl_cons,List.foldl_nil]
  unfold obst at hz
  linear_combination -hz

private theorem o_2_3 {r : ℤ} (hr : 5 ≤ r) :
    obst r (2 * r^2 + 1) (1 - 2 * r^2) (4 * r) (-(12 * r^4 + 10 * r^2 + 1)) (-(-12 * r^4 + 10 * r^2 - 1)) (32 * r^3) ≠ 0 := by
  have H := (cert_pos [24576,0,-98304,0,45056,0,-49152,0,1048,0,-96,0,8] hr (by decide))
  intro hz
  apply H.ne'
  simp only [horner,List.foldl_cons,List.foldl_nil]
  unfold obst at hz
  linear_combination hz

theorem strip2 {r s x y : ℤ} (hr : 5 ≤ r)
    (hl : 8 * r^5 ≤ s) (hu : s ≤ 32 * r^5)
    (hx : Even x) (hy : Even y) (xp : x^2=(r^2+1)*s^2+r^2-3)
    (yp : y^2=(r^2-1)*s^2+5-r^2) : False := by
  have rp : 0 < r := by omega
  have hsu : s ≠ 0 := by
    have low : 0 < 8 * r^5 := by positivity
    omega
  have hlu : 8 * r^5 < 32 * r^5 := by
    have hr2 : 16 ≤ r^2 := by nlinarith only [mul_nonneg (show 0 ≤ r-4 by omega) (show 0 ≤ r+4 by omega)]
    exact sub_pos.mp (by first | positivity | nlinarith only [pow_pos rp 5])
  have hQ : norm4 (2 * r^2 + 1) (1 - 2 * r^2) ((4 * r)*s) (x^2) (y^2) = 0 := by
    apply signed_zero hx hy (show Even ((4 * r)*s) from ⟨(2 * r)*s,by ring⟩)
    rw [xp,yp]
    have p := sign_2_Q_0 hr hlu hl hu
    have q := sign_2_Q_1 hr hlu hl hu
    have H := mul_neg_of_neg_of_pos (neg_pos.mp p) q
    simp only [sub_eq_add_neg] at *
    first | exact H | rwa [mul_comm]
  have hR : norm4 (12 * r^4 + 10 * r^2 + 1) (-12 * r^4 + 10 * r^2 - 1) ((32 * r^3)*s) (x^2) (y^2) = 0 := by
    apply signed_zero hx hy (show Even ((32 * r^3)*s) from ⟨(16 * r^3)*s,by ring⟩)
    rw [xp,yp]
    have p := sign_2_R_0 hr hlu hl hu
    have q := sign_2_R_1 hr hlu hl hu
    have H := mul_neg_of_neg_of_pos (neg_pos.mp p) q
    simp only [sub_eq_add_neg] at *
    first | exact H | rwa [mul_comm]
  exact strip_logic hsu xp yp hQ hR (o_2_0 hr) (o_2_1 hr) (o_2_2 hr) (o_2_3 hr)


end SixSquare.A2
