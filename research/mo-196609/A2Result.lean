import SixSquare
import A2Gap
import A2Fixed
import A2Bounds

namespace SixSquare.A2

set_option linter.unusedVariables false

private theorem ceiling {r s U K : ℤ} {n : ℕ} (hr : 0 ≤ r) (hu : 0 ≤ U)
    (hw : (r*s)^n<K) (hk : K≤(r*U)^n) : s ≤ U := by
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ (mul_nonneg hr hu) (mul_le_mul_of_nonneg_left h.le hr) n))
    (lt_of_lt_of_le hw hk)

private theorem high {r s x y : ℤ} (B : NearUnitCeiling) (hr : 101≤r) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (xp : x^2=(r^2+1)*s^2+r^2-3) (yp : y^2=(r^2-1)*s^2+5-r^2) :
    s ≤ r^19 := by
  have rp : 0<r := by omega
  have pow80 := pow_le_pow_left₀ (by decide : (0:ℤ)≤101) hr 80
  have k : (22*r^2)^100 * (5:ℤ)^70 < (4*(r^2)^2)^70 := by
    calc
      _ = r^200*(22^100*5^70) := by ring
      _ < r^200*(4^70*r^80) := by
        apply mul_lt_mul_of_pos_left _ (pow_pos rp _)
        exact lt_of_lt_of_le (by decide : (22:ℤ)^100*5^70<4^70*101^80)
          (mul_le_mul_of_nonneg_left pow80 (by decide))
      _ = _ := by ring
  have w := B r s x y 70 (by omega) hs hx hy xp yp (by decide) k
  apply ceiling rp.le (pow_nonneg rp.le _) w
  have h362 : (362:ℤ) ≤ r^2 :=
    le_trans (by decide : (362:ℤ)≤101^2) (pow_le_pow_left₀ (by decide) hr _)
  calc
    _ ≤ (r^2*(r^2)^2)^100 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h362 (by positivity)) _
    _ = _ := by norm_num; ring

private theorem case7 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (7:ℤ)^19<s)
    (xp : x^2=(7^2+1)*s^2+7^2-3) (yp : y^2=(7^2-1)*s^2+5-7^2) : False := by
  have w := B 7 s x y 93 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_7 hl bound ex ey xp yp

private theorem case9 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (9:ℤ)^19<s)
    (xp : x^2=(9^2+1)*s^2+9^2-3) (yp : y^2=(9^2-1)*s^2+5-9^2) : False := by
  have w := B 9 s x y 88 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_9 hl bound ex ey xp yp

private theorem case11 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (11:ℤ)^19<s)
    (xp : x^2=(11^2+1)*s^2+11^2-3) (yp : y^2=(11^2-1)*s^2+5-11^2) : False := by
  have w := B 11 s x y 85 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_11 hl bound ex ey xp yp

private theorem case13 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (13:ℤ)^19<s)
    (xp : x^2=(13^2+1)*s^2+13^2-3) (yp : y^2=(13^2-1)*s^2+5-13^2) : False := by
  have w := B 13 s x y 82 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_13 hl bound ex ey xp yp

private theorem case15 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (15:ℤ)^19<s)
    (xp : x^2=(15^2+1)*s^2+15^2-3) (yp : y^2=(15^2-1)*s^2+5-15^2) : False := by
  have w := B 15 s x y 81 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_15 hl bound ex ey xp yp

private theorem case17 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (17:ℤ)^19<s)
    (xp : x^2=(17^2+1)*s^2+17^2-3) (yp : y^2=(17^2-1)*s^2+5-17^2) : False := by
  have w := B 17 s x y 79 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_17 hl bound ex ey xp yp

private theorem case19 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (19:ℤ)^19<s)
    (xp : x^2=(19^2+1)*s^2+19^2-3) (yp : y^2=(19^2-1)*s^2+5-19^2) : False := by
  have w := B 19 s x y 78 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤10000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_19 hl bound ex ey xp yp

private theorem case21 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (21:ℤ)^19<s)
    (xp : x^2=(21^2+1)*s^2+21^2-3) (yp : y^2=(21^2-1)*s^2+5-21^2) : False := by
  have w := B 21 s x y 77 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤1000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_21 hl bound ex ey xp yp

private theorem case23 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (23:ℤ)^19<s)
    (xp : x^2=(23^2+1)*s^2+23^2-3) (yp : y^2=(23^2-1)*s^2+5-23^2) : False := by
  have w := B 23 s x y 76 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_23 hl bound ex ey xp yp

private theorem case25 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (25:ℤ)^19<s)
    (xp : x^2=(25^2+1)*s^2+25^2-3) (yp : y^2=(25^2-1)*s^2+5-25^2) : False := by
  have w := B 25 s x y 76 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤1000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_25 hl bound ex ey xp yp

private theorem case27 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (27:ℤ)^19<s)
    (xp : x^2=(27^2+1)*s^2+27^2-3) (yp : y^2=(27^2-1)*s^2+5-27^2) : False := by
  have w := B 27 s x y 75 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_27 hl bound ex ey xp yp

private theorem case29 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (29:ℤ)^19<s)
    (xp : x^2=(29^2+1)*s^2+29^2-3) (yp : y^2=(29^2-1)*s^2+5-29^2) : False := by
  have w := B 29 s x y 75 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤1000000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_29 hl bound ex ey xp yp

private theorem case31 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (31:ℤ)^19<s)
    (xp : x^2=(31^2+1)*s^2+31^2-3) (yp : y^2=(31^2-1)*s^2+5-31^2) : False := by
  have w := B 31 s x y 74 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_31 hl bound ex ey xp yp

private theorem case33 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (33:ℤ)^19<s)
    (xp : x^2=(33^2+1)*s^2+33^2-3) (yp : y^2=(33^2-1)*s^2+5-33^2) : False := by
  have w := B 33 s x y 74 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_33 hl bound ex ey xp yp

private theorem case35 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (35:ℤ)^19<s)
    (xp : x^2=(35^2+1)*s^2+35^2-3) (yp : y^2=(35^2-1)*s^2+5-35^2) : False := by
  have w := B 35 s x y 73 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤10000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_35 hl bound ex ey xp yp

private theorem case37 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (37:ℤ)^19<s)
    (xp : x^2=(37^2+1)*s^2+37^2-3) (yp : y^2=(37^2-1)*s^2+5-37^2) : False := by
  have w := B 37 s x y 73 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_37 hl bound ex ey xp yp

private theorem case39 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (39:ℤ)^19<s)
    (xp : x^2=(39^2+1)*s^2+39^2-3) (yp : y^2=(39^2-1)*s^2+5-39^2) : False := by
  have w := B 39 s x y 73 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤100000000000000000000000000000000 := ceiling (by decide) (by decide) w (by decide)
  exact fixed_39 hl bound ex ey xp yp

private theorem case41 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (41:ℤ)^19<s)
    (xp : x^2=(41^2+1)*s^2+41^2-3) (yp : y^2=(41^2-1)*s^2+5-41^2) : False := by
  have w := B 41 s x y 72 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤4394336169668803158610484050361 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(41:ℤ)^19 from bound)) hl

private theorem case43 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (43:ℤ)^19<s)
    (xp : x^2=(43^2+1)*s^2+43^2-3) (yp : y^2=(43^2-1)*s^2+5-43^2) : False := by
  have w := B 43 s x y 72 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤10861771343660416614908294685907 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(43:ℤ)^19 from bound)) hl

private theorem case45 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (45:ℤ)^19<s)
    (xp : x^2=(45^2+1)*s^2+45^2-3) (yp : y^2=(45^2-1)*s^2+5-45^2) : False := by
  have w := B 45 s x y 72 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤25765451768359987049102783203125 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(45:ℤ)^19 from bound)) hl

private theorem case47 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (47:ℤ)^19<s)
    (xp : x^2=(47^2+1)*s^2+47^2-3) (yp : y^2=(47^2-1)*s^2+5-47^2) : False := by
  have w := B 47 s x y 72 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤58865291743879485307462723645583 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(47:ℤ)^19 from bound)) hl

private theorem case49 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (49:ℤ)^19<s)
    (xp : x^2=(49^2+1)*s^2+49^2-3) (yp : y^2=(49^2-1)*s^2+5-49^2) : False := by
  have w := B 49 s x y 71 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤129934811447123020117172145698449 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(49:ℤ)^19 from bound)) hl

private theorem case51 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (51:ℤ)^19<s)
    (xp : x^2=(51^2+1)*s^2+51^2-3) (yp : y^2=(51^2-1)*s^2+5-51^2) : False := by
  have w := B 51 s x y 71 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤277864679818687128933845596553451 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(51:ℤ)^19 from bound)) hl

private theorem case53 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (53:ℤ)^19<s)
    (xp : x^2=(53^2+1)*s^2+53^2-3) (yp : y^2=(53^2-1)*s^2+5-53^2) : False := by
  have w := B 53 s x y 71 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤577087307374494432392299037533517 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(53:ℤ)^19 from bound)) hl

private theorem case55 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (55:ℤ)^19<s)
    (xp : x^2=(55^2+1)*s^2+55^2-3) (yp : y^2=(55^2-1)*s^2+5-55^2) : False := by
  have w := B 55 s x y 71 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤1166517075508395124263763427734375 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(55:ℤ)^19 from bound)) hl

private theorem case57 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (57:ℤ)^19<s)
    (xp : x^2=(57^2+1)*s^2+57^2-3) (yp : y^2=(57^2-1)*s^2+5-57^2) : False := by
  have w := B 57 s x y 71 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤2299440931329390925775271077417193 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(57:ℤ)^19 from bound)) hl

private theorem case59 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (59:ℤ)^19<s)
    (xp : x^2=(59^2+1)*s^2+59^2-3) (yp : y^2=(59^2-1)*s^2+5-59^2) : False := by
  have w := B 59 s x y 70 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤4427802296687944448870629796529539 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(59:ℤ)^19 from bound)) hl

private theorem case61 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (61:ℤ)^19<s)
    (xp : x^2=(61^2+1)*s^2+61^2-3) (yp : y^2=(61^2-1)*s^2+5-61^2) : False := by
  have w := B 61 s x y 70 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤8341936223273428359616333847680741 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(61:ℤ)^19 from bound)) hl

private theorem case63 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (63:ℤ)^19<s)
    (xp : x^2=(63^2+1)*s^2+63^2-3) (yp : y^2=(63^2-1)*s^2+5-63^2) : False := by
  have w := B 63 s x y 70 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤15398217140735709790332844752065727 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(63:ℤ)^19 from bound)) hl

private theorem case65 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (65:ℤ)^19<s)
    (xp : x^2=(65^2+1)*s^2+65^2-3) (yp : y^2=(65^2-1)*s^2+5-65^2) : False := by
  have w := B 65 s x y 70 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤27883916671284601415195465087890625 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(65:ℤ)^19 from bound)) hl

private theorem case67 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (67:ℤ)^19<s)
    (xp : x^2=(67^2+1)*s^2+67^2-3) (yp : y^2=(67^2-1)*s^2+5-67^2) : False := by
  have w := B 67 s x y 70 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤49593099428404263766544428188098203 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(67:ℤ)^19 from bound)) hl

private theorem case69 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (69:ℤ)^19<s)
    (xp : x^2=(69^2+1)*s^2+69^2-3) (yp : y^2=(69^2-1)*s^2+5-69^2) : False := by
  have w := B 69 s x y 70 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤86722686701197430033256152420370429 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(69:ℤ)^19 from bound)) hl

private theorem case71 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (71:ℤ)^19<s)
    (xp : x^2=(71^2+1)*s^2+71^2-3) (yp : y^2=(71^2-1)*s^2+5-71^2) : False := by
  have w := B 71 s x y 70 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤149248036287203113136096720283566231 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(71:ℤ)^19 from bound)) hl

private theorem case73 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (73:ℤ)^19<s)
    (xp : x^2=(73^2+1)*s^2+73^2-3) (yp : y^2=(73^2-1)*s^2+5-73^2) : False := by
  have w := B 73 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤253008051673084825898093498732416537 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(73:ℤ)^19 from bound)) hl

private theorem case75 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (75:ℤ)^19<s)
    (xp : x^2=(75^2+1)*s^2+75^2-3) (yp : y^2=(75^2-1)*s^2+5-75^2) : False := by
  have w := B 75 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤422828258524532429873943328857421875 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(75:ℤ)^19 from bound)) hl

private theorem case77 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (77:ℤ)^19<s)
    (xp : x^2=(77^2+1)*s^2+77^2-3) (yp : y^2=(77^2-1)*s^2+5-77^2) : False := by
  have w := B 77 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤697146061654233149087632257881662613 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(77:ℤ)^19 from bound)) hl

private theorem case79 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (79:ℤ)^19<s)
    (xp : x^2=(79^2+1)*s^2+79^2-3) (yp : y^2=(79^2-1)*s^2+5-79^2) : False := by
  have w := B 79 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤1134787999706880954999833295916475119 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(79:ℤ)^19 from bound)) hl

private theorem case81 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (81:ℤ)^19<s)
    (xp : x^2=(81^2+1)*s^2+81^2-3) (yp : y^2=(81^2-1)*s^2+5-81^2) : False := by
  have w := B 81 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤1824800363140073127359051977856583921 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(81:ℤ)^19 from bound)) hl

private theorem case83 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (83:ℤ)^19<s)
    (xp : x^2=(83^2+1)*s^2+83^2-3) (yp : y^2=(83^2-1)*s^2+5-83^2) : False := by
  have w := B 83 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤2900572700277932893438341970704399947 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(83:ℤ)^19 from bound)) hl

private theorem case85 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (85:ℤ)^19<s)
    (xp : x^2=(85^2+1)*s^2+85^2-3) (yp : y^2=(85^2-1)*s^2+5-85^2) : False := by
  have w := B 85 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤4559944833472277161543903350830078125 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(85:ℤ)^19 from bound)) hl

private theorem case87 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (87:ℤ)^19<s)
    (xp : x^2=(87^2+1)*s^2+87^2-3) (yp : y^2=(87^2-1)*s^2+5-87^2) : False := by
  have w := B 87 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤7093585369945932256195429028464404423 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(87:ℤ)^19 from bound)) hl

private theorem case89 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (89:ℤ)^19<s)
    (xp : x^2=(89^2+1)*s^2+89^2-3) (yp : y^2=(89^2-1)*s^2+5-89^2) : False := by
  have w := B 89 s x y 69 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤10924715256076969639715537970885857609 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(89:ℤ)^19 from bound)) hl

private theorem case91 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (91:ℤ)^19<s)
    (xp : x^2=(91^2+1)*s^2+91^2-3) (yp : y^2=(91^2-1)*s^2+5-91^2) : False := by
  have w := B 91 s x y 68 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤16664276159359979836134597478321347811 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(91:ℤ)^19 from bound)) hl

private theorem case93 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (93:ℤ)^19<s)
    (xp : x^2=(93^2+1)*s^2+93^2-3) (yp : y^2=(93^2-1)*s^2+5-93^2) : False := by
  have w := B 93 s x y 68 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤25186975662644269377839833779289509957 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(93:ℤ)^19 from bound)) hl

private theorem case95 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (95:ℤ)^19<s)
    (xp : x^2=(95^2+1)*s^2+95^2-3) (yp : y^2=(95^2-1)*s^2+5-95^2) : False := by
  have w := B 95 s x y 68 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤37735360253530761511306362152099609375 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(95:ℤ)^19 from bound)) hl

private theorem case97 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (97:ℤ)^19<s)
    (xp : x^2=(97^2+1)*s^2+97^2-3) (yp : y^2=(97^2-1)*s^2+5-97^2) : False := by
  have w := B 97 s x y 68 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤56061272466674974994842655144706937633 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(97:ℤ)^19 from bound)) hl

private theorem case99 {s x y : ℤ} (B : NearUnitCeiling) (hs : 0<s)
    (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y) (hl : (99:ℤ)^19<s)
    (xp : x^2=(99^2+1)*s^2+99^2-3) (yp : y^2=(99^2-1)*s^2+5-99^2) : False := by
  have w := B 99 s x y 68 (by decide) hs hx hy xp yp (by decide) (by decide)
  have bound : s≤82616862383558673827191783893367291899 := ceiling (by decide) (by decide) w (by decide)
  exact (not_lt_of_ge (show s≤(99:ℤ)^19 from bound)) hl

private theorem middle {r s x y : ℤ} (B : NearUnitCeiling) (hr : 7≤r) (hr' : r≤100)
    (odd : r%2=1) (hs : 0<s) (hx : 0≤x) (hy : 0≤y) (ex : Even x) (ey : Even y)
    (hl : r^19<s) (xp : x^2=(r^2+1)*s^2+r^2-3) (yp : y^2=(r^2-1)*s^2+5-r^2) : False := by
  by_cases eq7 : r=7
  · subst r; exact case7 B hs hx hy ex ey hl xp yp
  by_cases eq9 : r=9
  · subst r; exact case9 B hs hx hy ex ey hl xp yp
  by_cases eq11 : r=11
  · subst r; exact case11 B hs hx hy ex ey hl xp yp
  by_cases eq13 : r=13
  · subst r; exact case13 B hs hx hy ex ey hl xp yp
  by_cases eq15 : r=15
  · subst r; exact case15 B hs hx hy ex ey hl xp yp
  by_cases eq17 : r=17
  · subst r; exact case17 B hs hx hy ex ey hl xp yp
  by_cases eq19 : r=19
  · subst r; exact case19 B hs hx hy ex ey hl xp yp
  by_cases eq21 : r=21
  · subst r; exact case21 B hs hx hy ex ey hl xp yp
  by_cases eq23 : r=23
  · subst r; exact case23 B hs hx hy ex ey hl xp yp
  by_cases eq25 : r=25
  · subst r; exact case25 B hs hx hy ex ey hl xp yp
  by_cases eq27 : r=27
  · subst r; exact case27 B hs hx hy ex ey hl xp yp
  by_cases eq29 : r=29
  · subst r; exact case29 B hs hx hy ex ey hl xp yp
  by_cases eq31 : r=31
  · subst r; exact case31 B hs hx hy ex ey hl xp yp
  by_cases eq33 : r=33
  · subst r; exact case33 B hs hx hy ex ey hl xp yp
  by_cases eq35 : r=35
  · subst r; exact case35 B hs hx hy ex ey hl xp yp
  by_cases eq37 : r=37
  · subst r; exact case37 B hs hx hy ex ey hl xp yp
  by_cases eq39 : r=39
  · subst r; exact case39 B hs hx hy ex ey hl xp yp
  by_cases eq41 : r=41
  · subst r; exact case41 B hs hx hy ex ey hl xp yp
  by_cases eq43 : r=43
  · subst r; exact case43 B hs hx hy ex ey hl xp yp
  by_cases eq45 : r=45
  · subst r; exact case45 B hs hx hy ex ey hl xp yp
  by_cases eq47 : r=47
  · subst r; exact case47 B hs hx hy ex ey hl xp yp
  by_cases eq49 : r=49
  · subst r; exact case49 B hs hx hy ex ey hl xp yp
  by_cases eq51 : r=51
  · subst r; exact case51 B hs hx hy ex ey hl xp yp
  by_cases eq53 : r=53
  · subst r; exact case53 B hs hx hy ex ey hl xp yp
  by_cases eq55 : r=55
  · subst r; exact case55 B hs hx hy ex ey hl xp yp
  by_cases eq57 : r=57
  · subst r; exact case57 B hs hx hy ex ey hl xp yp
  by_cases eq59 : r=59
  · subst r; exact case59 B hs hx hy ex ey hl xp yp
  by_cases eq61 : r=61
  · subst r; exact case61 B hs hx hy ex ey hl xp yp
  by_cases eq63 : r=63
  · subst r; exact case63 B hs hx hy ex ey hl xp yp
  by_cases eq65 : r=65
  · subst r; exact case65 B hs hx hy ex ey hl xp yp
  by_cases eq67 : r=67
  · subst r; exact case67 B hs hx hy ex ey hl xp yp
  by_cases eq69 : r=69
  · subst r; exact case69 B hs hx hy ex ey hl xp yp
  by_cases eq71 : r=71
  · subst r; exact case71 B hs hx hy ex ey hl xp yp
  by_cases eq73 : r=73
  · subst r; exact case73 B hs hx hy ex ey hl xp yp
  by_cases eq75 : r=75
  · subst r; exact case75 B hs hx hy ex ey hl xp yp
  by_cases eq77 : r=77
  · subst r; exact case77 B hs hx hy ex ey hl xp yp
  by_cases eq79 : r=79
  · subst r; exact case79 B hs hx hy ex ey hl xp yp
  by_cases eq81 : r=81
  · subst r; exact case81 B hs hx hy ex ey hl xp yp
  by_cases eq83 : r=83
  · subst r; exact case83 B hs hx hy ex ey hl xp yp
  by_cases eq85 : r=85
  · subst r; exact case85 B hs hx hy ex ey hl xp yp
  by_cases eq87 : r=87
  · subst r; exact case87 B hs hx hy ex ey hl xp yp
  by_cases eq89 : r=89
  · subst r; exact case89 B hs hx hy ex ey hl xp yp
  by_cases eq91 : r=91
  · subst r; exact case91 B hs hx hy ex ey hl xp yp
  by_cases eq93 : r=93
  · subst r; exact case93 B hs hx hy ex ey hl xp yp
  by_cases eq95 : r=95
  · subst r; exact case95 B hs hx hy ex ey hl xp yp
  by_cases eq97 : r=97
  · subst r; exact case97 B hs hx hy ex ey hl xp yp
  by_cases eq99 : r=99
  · subst r; exact case99 B hs hx hy ex ey hl xp yp
  omega

private theorem nzroot {n : ℤ} (h : IsSquare n) : ∃ r : ℤ, 0 ≤ r ∧ r^2 = n := by
  obtain ⟨r,hr⟩ := h
  exact ⟨|r|, abs_nonneg _, by rw [sq_abs,pow_two,← hr]⟩

/-- All counterexamples with first entry two would lie above the nineteenth power bound. -/
theorem two_or_large_roots {b c : ℤ} (hab : 2<b) (hbc : b<c) (H : Six 2 b c) :
    Three 2 b c ∨ ∃ r s t v : ℤ, 5≤r ∧ r%2=1 ∧ 0<s ∧ 0≤t ∧ 0≤v ∧
      r^2=2*b-1 ∧ s^2=c*2-1 ∧ v^2=b*c-b-c+2 ∧ r^19<s ∧
      (2*t)^2=(r^2+1)*s^2+r^2-3 ∧ (2*v)^2=(r^2-1)*s^2+5-r^2 := by
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := (show Six 2 b c from H)
  rcases regular_or_large (by decide : (2:ℤ)≤2) hab hbc h1 h2 h3 h5 with ⟨w,hw,hw'⟩ | large
  · exact Or.inl (regular hw hw')
  obtain ⟨r,r0,hr⟩ := nzroot h1
  obtain ⟨s,s0,hs⟩ := nzroot h3
  obtain ⟨t,t0,ht⟩ := nzroot h2
  obtain ⟨v,v0,hv⟩ := nzroot h5
  have r3 : 3≤r := by
    by_contra! h; interval_cases r <;> omega
  have odd : r%2=1 := by
    have hm := Int.emod_add_mul_ediv r 2
    have hmod := Int.emod_nonneg r (by decide : (2:ℤ)≠0)
    have hlt := Int.emod_lt_of_pos r (by decide : (0:ℤ)<2)
    by_contra! h
    have he : r=2*(r/2) := by omega
    have hr' := hr
    conv at hr' => lhs; rw [he]
    have : 2*(2*(r/2)^2-b) = -1 := by nlinarith only [hr']
    omega
  by_cases eq3 : r=3
  · have b5 : b=5 := by subst r; omega
    subst b
    exact Or.inl (conclusion_for_second_coefficient (by decide) (by decide) hab hbc H (Or.inr ⟨2,by decide⟩))
  have r5 : 5≤r := by omega
  have sp : 0<s := by
    by_contra! h
    have eq : s=0 := by omega
    rw [eq] at hs
    omega
  have xp : (2*t)^2=(r^2+1)*s^2+r^2-3 := by rw [hr,hs]; nlinarith only [ht]
  have yp : (2*v)^2=(r^2-1)*s^2+5-r^2 := by rw [hr,hs]; nlinarith only [hv]
  have ex : Even (2*t) := ⟨t,by ring⟩
  have ey : Even (2*v) := ⟨v,by ring⟩
  have lg : 4*r^3 ≤ s := by
    by_contra! h
    have l := pow_le_pow_left₀ s0 h.le 2
    have e : 128*b^3 = 16*(r^2+1)^3 := by rw [hr]; ring
    nlinarith only [l,hs,large,e,sq_nonneg r,sq_nonneg (r^2)]
  right
  exact ⟨r,s,t,v,r5,odd,sp,t0,v0,hr,hs,hv,
    lt_of_not_ge (fun z => a2_root_gap r5 lg z ex ey xp yp),xp,yp⟩

theorem two_below_nineteenth_power {b c : ℤ} (hab : 2<b) (hbc : b<c) (H : Six 2 b c)
    (bound : 2*c-1≤(2*b-1)^19) : Three 2 b c := by
  rcases two_or_large_roots hab hbc H with h|⟨r,s,t,v,r5,_,_,_,_,hr,hs,_,big,_,_⟩
  · exact h
  have g := pow_lt_pow_left₀ big (pow_nonneg (by omega : 0≤r) 19) (by decide : 2≠0)
  have e : (r^19)^2=(2*b-1)^19 := by rw [←hr]; ring
  rw [e,hs] at g
  omega

theorem two_of_ceilings (B : NearUnitCeiling) (P : Sqrt23Ceiling) {b c : ℤ}
    (hab : 2<b) (hbc : b<c) (H : Six 2 b c) : Three 2 b c := by
  rcases two_or_large_roots hab hbc H with h|⟨r,s,t,v,r5,odd,sp,t0,v0,hr,hs,hv,above,xp,yp⟩
  · exact h
  obtain ⟨_,_,_,h4,_,_⟩ := H
  have ex : Even (2*t) := ⟨t,by ring⟩
  have ey : Even (2*v) := ⟨v,by ring⟩
  have s0 := sp.le
  exfalso
  by_cases eq5 : r=5
  · subst r
    have b13 : b=13 := by omega
    subst b
    obtain ⟨u,u0,hu⟩ := nzroot h4
    have up : 0<u := by
      by_contra! h
      have eq : u=0 := by omega
      rw [eq] at hu
      omega
    have cap := P u s v up s0 v0 (by nlinarith only [hu,hs]) (by nlinarith only [hu,hv])
    exact fixed_5 above cap ex ey xp yp
  by_cases top : 101≤r
  · exact (not_le_of_gt above) (high B top sp (by omega) (by omega) xp yp)
  exact middle B (by omega) (by omega) odd sp (by omega) (by omega) ex ey above xp yp

private theorem exclude_first (p : ℕ) [NeZero p] {a b : ℤ}
    (h : IsSquare (a*b-1)) (div : (a : ZMod p) = 0)
    (ob : ∀ k : ZMod p, k*k ≠ -1) : False := by
  obtain ⟨r,eq⟩ := h
  have e := congrArg (fun n : ℤ => (n : ZMod p)) eq
  push_cast at e
  rw [div] at e
  exact ob (r : ZMod p) (by simpa using e.symm)

theorem up_to_twelve_of_ceilings (B : NearUnitCeiling) (P : Sqrt23Ceiling)
    {a b c : ℤ} (ha : 2≤a) (ha' : a≤12) (hab : a<b) (hbc : b<c) (H : Six a b c) :
    Three a b c := by
  interval_cases a
  · exact two_of_ceilings B P hab hbc H
  · exact False.elim (exclude_first 3 H.1 (by decide) (by decide))
  · exact False.elim (exclude_first 4 H.1 (by decide) (by decide))
  · exact conclusion_for_five_or_ten (Or.inl rfl) hab hbc H
  · exact False.elim (exclude_first 3 H.1 (by decide) (by decide))
  · exact False.elim (exclude_first 7 H.1 (by decide) (by decide))
  · exact False.elim (exclude_first 4 H.1 (by decide) (by decide))
  · exact False.elim (exclude_first 3 H.1 (by decide) (by decide))
  · exact conclusion_for_five_or_ten (Or.inr rfl) hab hbc H
  · exact False.elim (exclude_first 11 H.1 (by decide) (by decide))
  · exact False.elim (exclude_first 3 H.1 (by decide) (by decide))

end SixSquare.A2
