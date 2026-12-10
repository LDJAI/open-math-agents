module

public import FormalConjectures.ErdosProblems.«282»

public section

/-! Finite terminating approximations for the distinct-denominator greedy algorithm.
The original conjecture is not assumed. -/
namespace LDJAI.OddGreedy
open Erdos282 Set Filter
open scoped BigOperators

private def available (A : Set ℕ) (x : ℚ) := {n : ℕ | n ∈ A ∧ 1 / x ≤ n}

private lemma freeze {A : Set ℕ} {x y : ℚ} {n : ℕ}
    (hy : 0 < y) (hyx : y ≤ x) (hn : IsLeast (available A x) n)
    (hf : 1 / y ≤ n) : sInf (available A y) = n := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hn.1.1,hf⟩, ?_⟩
  intro m hm
  exact hn.2 ⟨hm.1,(one_div_le_one_div_of_le hy hyx).trans hm.2⟩

private def reserve (m s : ℕ) : ℚ :=
  ∑ i ∈ Finset.range s, 1 / ((m:ℚ) + 2*i)

private lemma reserve_add (m a b : ℕ) :
    reserve m (a+b) = reserve m a + reserve (m+2*a) b := by
  simp only [reserve, Finset.sum_range_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring_nf

private lemma reserve_succ (m s : ℕ) :
    reserve m (s+1) = 1 / (m:ℚ) + reserve (m+2) s := by
  rw [Nat.add_comm s 1,reserve_add]
  simp [reserve]

private lemma reserve_block {m : ℕ} (hm : 0 < m) : 1/3 ≤ reserve m m := by
  have M : 0 < (m:ℚ) := by exact_mod_cast hm
  calc
    (1/3:ℚ) = ∑ _ ∈ Finset.range m, 1 / (3*(m:ℚ)) := by
      simp [nsmul_eq_mul]; field_simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : (i:ℚ) < m := by exact_mod_cast Finset.mem_range.mp hi
      apply one_div_le_one_div_of_le (by positivity)
      linarith

private lemma reserve_large {m : ℕ} (hm : 0 < m) : 1 ≤ reserve m (13*m) := by
  rw [show 13*m = m + (3*m + 9*m) by omega, reserve_add,
    show m+2*m=3*m by omega,reserve_add,show 3*m+2*(3*m)=9*m by omega]
  linarith [reserve_block hm,reserve_block (m:=3*m) (by omega),
    reserve_block (m:=9*m) (by omega)]

private lemma zero_rem (A : Set ℕ) (t : ℕ) : greedyUnitFractionRem A 0 t = 0 := by
  rw [greedyUnitFractionRem]; simp

private lemma odd_recip {n : ℕ} (hn : Odd n) : Odd (1/(n:ℚ)).den := by
  have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  simpa only [one_div, Rat.inv_natCast_den_of_pos hp] using hn

/-- A finite unused supply of odd denominators bounds the number of greedy
steps needed to find a terminating input in the prescribed one-sided interval. -/
private theorem approximate (s : ℕ) (A : Set ℕ) (m : ℕ) (x ε : ℚ)
    (hm : Odd m) (ha : ∀ n ∈ A, Odd n)
    (hsupply : ∀ d, m ≤ d → Odd d → d ∈ A)
    (hx : 0 ≤ x) (hε : 0 < ε) (hmε : 1 / ε ≤ m) (hbudget : x ≤ reserve m s) :
    ∃ y : ℚ, 0 ≤ y ∧ y ≤ x ∧ x-ε < y ∧ Odd y.den ∧
      ∀ t, s ≤ t → greedyUnitFractionRem A y t = 0 := by
  induction s generalizing A m x with
  | zero =>
    have he : x = 0 := by simpa [reserve] using le_antisymm hbudget (by simpa [reserve] using hx)
    subst x
    exact ⟨0,le_rfl,le_rfl,by linarith,by decide,fun t _ => zero_rem A t⟩
  | succ s ih =>
    by_cases hsmall : x < ε
    · exact ⟨0,le_rfl,hx,by linarith,by decide,fun t _ => zero_rem A t⟩
    have hxe : ε ≤ x := le_of_not_gt hsmall
    have xp := hε.trans_le hxe
    have hmA : m ∈ available A x :=
      ⟨hsupply m le_rfl hm, (one_div_le_one_div_of_le hε hxe).trans hmε⟩
    let n := sInf (available A x)
    have hn : IsLeast (available A x) n :=
      ⟨Nat.sInf_mem ⟨m,hmA⟩,fun _ h => Nat.sInf_le h⟩
    have hnm := hn.2 hmA
    have np : 0 < (n:ℚ) := (one_div_pos.mpr xp).trans_le hn.1.2
    have hrecip : 1 / (n:ℚ) ≤ x := (div_le_iff₀ np).mpr (by
      simpa [mul_comm] using (div_le_iff₀ xp).mp hn.1.2)
    have oddNext : Odd (m+2) := by obtain ⟨k,hk⟩ := hm; exact ⟨k+1,by omega⟩
    have nextSupply : ∀ d, m+2 ≤ d → Odd d → d ∈ A \ {n} := by
      intro d hd hodd
      refine ⟨hsupply d (by omega) hodd, ?_⟩
      simpa using (show d ≠ n by omega)
    rw [reserve_succ] at hbudget
    have invle := one_div_le_one_div_of_le np (show (n:ℚ) ≤ m by exact_mod_cast hnm)
    obtain ⟨z,hz,hzr,hnear,hodd,hstop⟩ := ih (A \ {n}) (m+2) (x-1/n)
      oddNext (fun d hd => ha d hd.1) nextSupply (by linarith) (by push_cast; linarith)
      (by linarith)
    let y : ℚ := 1/n+z
    have yp : 0 < y := add_pos_of_pos_of_nonneg (one_div_pos.mpr np) hz
    have yx : y ≤ x := by dsimp [y]; linarith
    have yn : sInf (available A y) = n := by
      apply freeze yp yx hn
      apply (div_le_iff₀ yp).mpr
      have := (div_le_iff₀ np).mp (show 1/(n:ℚ) ≤ y by dsimp [y]; linarith)
      linarith [mul_comm (n:ℚ) y]
    refine ⟨y,yp.le,yx,by dsimp [y]; linarith,?_,?_⟩
    · exact Odd.of_dvd_nat ((odd_recip (ha n hn.1.1)).mul hodd) (Rat.add_den_dvd _ _)
    · intro t ht
      cases t with
      | zero => omega
      | succ t =>
        rw [greedyUnitFractionRem, if_neg (not_le.mpr yp)]
        change greedyUnitFractionRem (A \ {sInf (available A y)})
          (y-1/(sInf (available A y):ℕ)) t = 0
        rw [yn,show y-1/(n:ℚ)=z by dsimp [y]; ring]
        exact hstop t (by omega)

/-- For every input x in [0,1], a terminating odd-denominator input lies
within ε below x. Every odd m ≥ 1/ε gives a certificate with cutoff 13m. -/
theorem quantitative_density (x ε : ℚ) (hx : x ∈ Icc 0 1) (hε : 0 < ε)
    (m : ℕ) (hm : Odd m) (hmε : 1/ε ≤ m) :
    ∃ y : ℚ, 0 ≤ y ∧ y ≤ x ∧ x-ε < y ∧ Odd y.den ∧
      ∀ t ≥ 13*m, greedyUnitFractionRem {d | Odd d} y t = 0 := by
  have hp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  exact approximate (13*m) _ m x ε hm (fun _ h => h) (fun _ _ h => h)
    hx.1 hε hmε (hx.2.trans (reserve_large hp))

theorem dense_terminating {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ y ∈ Ioo a b, Odd y.den ∧
      greedyUnitFractionRem {d | Odd d} y =ᶠ[atTop] 0 := by
  let x := (a+b)/2
  let ε := (b-a)/2
  have ep : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨k,hk⟩ := exists_nat_ge (1/ε)
  obtain ⟨y,_,hy,hy',ho,hs⟩ := quantitative_density x ε
    ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩ ep (2*k+1) ⟨k,rfl⟩
    (by push_cast; linarith)
  refine ⟨y,⟨?_,?_⟩,ho,eventually_atTop.2 ⟨_,hs⟩⟩ <;> dsimp [x,ε] at * <;> linarith

#print axioms quantitative_density
#print axioms dense_terminating

private lemma den_add_odd {x y : ℚ} (hx : Odd x.den) (hy : Odd y.den) :
    Odd (x+y).den :=
  Odd.of_dvd_nat (hx.mul hy) (Rat.add_den_dvd x y)

/-- An even-denominator trajectory has a one-sided neighbourhood on which
the specified finite remainder is positive, even with prior exclusions. -/
private theorem left_positive (t : ℕ) (A : Set ℕ) (x : ℚ)
    (hA : ∀ n ∈ A, Odd n) (hlarge : ∀ M : ℕ, ∃ n ∈ A, M ≤ n)
    (hx : 0 < x) (he : ¬ Odd x.den) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ y, x-δ < y → y ≤ x → 0 < greedyUnitFractionRem A y t := by
  obtain ⟨M,hM⟩ := exists_nat_ge (1/x)
  obtain ⟨d,hdA,hMd⟩ := hlarge M
  have hd : d ∈ available A x := ⟨hdA,hM.trans (by exact_mod_cast hMd)⟩
  let n := sInf (available A x)
  have hn : IsLeast (available A x) n := ⟨Nat.sInf_mem ⟨d,hd⟩,fun _ h => Nat.sInf_le h⟩
  have np : 0 < (n:ℚ) := (one_div_pos.mpr hx).trans_le hn.1.2
  have hq : 1/(n:ℚ) ≤ x := (div_le_iff₀ np).mpr (by
    simpa [mul_comm] using (div_le_iff₀ hx).mp hn.1.2)
  let r := x-1/n
  have re : ¬Odd r.den := by
    intro hr
    apply he
    rw [show x = r + 1/n by dsimp [r]; ring]
    exact den_add_odd hr (odd_recip (hA n hn.1.1))
  have rp : 0 < r := lt_of_le_of_ne (sub_nonneg.mpr hq) (by
    intro eq; apply re; rw [← eq]; decide)
  have first (y : ℚ) (h : x-r < y) (hy : y ≤ x) :
      0 < y ∧ sInf (available A y) = n := by
    have hu : 1/(n:ℚ) < y := by dsimp [r] at h; linarith
    have yp := (one_div_pos.mpr np).trans hu
    refine ⟨yp,freeze yp hy hn ((div_le_iff₀ yp).mpr ?_)⟩
    simpa [mul_comm] using (div_le_iff₀ np).mp hu.le
  cases t with
  | zero =>
    refine ⟨r,rp,fun y h hy => ?_⟩
    obtain ⟨yp,eq⟩ := first y h hy
    rw [greedyUnitFractionRem,if_neg (not_le.mpr yp)]
    change 0 < y - 1/(sInf (available A y):ℕ)
    rw [eq]
    dsimp [r] at h
    linarith
  | succ t =>
    have large' : ∀ M : ℕ, ∃ d ∈ A \ {n}, M ≤ d := by
      intro M
      obtain ⟨d,hd,h⟩ := hlarge (max M (n+1))
      refine ⟨d,⟨hd,?_⟩,le_trans (le_max_left ..) h⟩
      have := (le_max_right M (n+1)).trans h
      simpa using (show d ≠ n by omega)
    obtain ⟨δ,hδ,H⟩ := left_positive t (A \ {n}) r (fun d hd => hA d hd.1) large' rp re
    refine ⟨min δ r,lt_min hδ rp,fun y hy hyx => ?_⟩
    obtain ⟨yp,eq⟩ := first y (by linarith [min_le_right δ r]) hyx
    rw [greedyUnitFractionRem,if_neg (not_le.mpr yp)]
    change 0 < greedyUnitFractionRem (A \ {sInf (available A y)})
      (y-1/(sInf (available A y):ℕ)) t
    rw [eq]
    apply H <;> dsimp [r] <;> linarith [min_le_left δ r]
termination_by t

/-- Every rational interval inside [0,1] contains odd-denominator inputs
which are still positive at any prescribed time but subsequently terminate. -/
theorem unbounded_stopping_in_every_interval {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) (t : ℕ) :
    ∃ y ∈ Ioo a b, Odd y.den ∧
      0 < greedyUnitFractionRem {d | Odd d} y t ∧
      greedyUnitFractionRem {d | Odd d} y =ᶠ[atTop] 0 := by
  obtain ⟨u,hu,hou,_⟩ := dense_terminating ha hb hab
  obtain ⟨k,hk⟩ := exists_nat_ge (1/(b-u))
  let N := 2*(k+1)
  have Np : (0:ℚ) < N := by dsimp [N]; positivity
  have hu' : 1/(N:ℚ) < b-u := by
    apply (div_lt_iff₀ Np).mpr
    have h : 1 / (b-u) < (N:ℚ) := by dsimp [N]; push_cast; linarith
    simpa [mul_comm] using (div_lt_iff₀ (sub_pos.mpr hu.2)).mp h
  let x := u+1/(N:ℚ)
  have xp : 0 < x := by dsimp [x]; linarith [hu.1,one_div_pos.mpr Np]
  have xe : ¬Odd x.den := by
    intro h
    have hodd := Odd.of_dvd_nat (h.mul hou) (Rat.sub_den_dvd x u)
    rw [show x-u=1/(N:ℚ) by dsimp [x]; ring] at hodd
    have he : ¬Odd N := by simp [N]
    apply he
    simpa only [one_div,Rat.inv_natCast_den_of_pos (show 0 < N by dsimp [N]; omega)] using hodd
  have cofinal (M : ℕ) : ∃ n ∈ {d : ℕ | Odd d}, M ≤ n :=
    ⟨2*M+1,⟨M,rfl⟩,by omega⟩
  obtain ⟨δ,hδ,H⟩ := left_positive t _ x (fun _ h => h) cofinal xp xe
  have ax : a < x := by dsimp [x]; linarith [hu.1,one_div_pos.mpr Np]
  have xb : x < b := by dsimp [x]; linarith
  obtain ⟨y,hy,ho,hend⟩ := dense_terminating (ha.trans (le_max_left a (x-δ)))
    (xb.le.trans hb) (max_lt ax (by linarith : x-δ < x))
  exact ⟨y,⟨(le_max_left ..).trans_lt hy.1,hy.2.trans xb⟩,ho,
    H y ((le_max_right ..).trans_lt hy.1) hy.2.le,hend⟩

#print axioms unbounded_stopping_in_every_interval

end LDJAI.OddGreedy
