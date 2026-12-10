module

public import FormalConjectures.ErdosProblems.«282»

public section

/-! An obstruction to monotonically growing, bounded-jump trajectories in
the ordinary least-odd-denominator regime of Erdős 282. -/
namespace LDJAI.OddGreedy

/-- One exact positive subtraction between reduced fractions a/b and c/e.
The common multiplier is the factor cancelled from the raw remainder. -/
structure OddStep (a b d c e : ℕ) : Prop where
  denom_gt : 1 < d
  odd : Odd d
  fits : b ≤ a*d
  least : ∀ j, Odd j → b ≤ a*j → d ≤ j
  reduced : Nat.Coprime c e
  cancel : ∃ g, 0 < g ∧ a*d = b+g*c ∧ b*d = g*e

private lemma no_cancel {a b d c e : ℕ} (h : OddStep a b d c e) (grow : a < c) :
    e = b*d ∧ Nat.Coprime b d := by
  have hd := h.denom_gt
  have hod : Odd (d-2) := by obtain ⟨k,hk⟩ := h.odd; exact ⟨k-1,by omega⟩
  have miss : a*(d-2) < b := by
    by_contra! hm
    have := h.least (d-2) hod hm
    omega
  have split : a*d = a*(d-2)+2*a := by
    calc a*d = a*((d-2)+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ d)]
         _ = _ := by ring
  obtain ⟨g,hg,hraw,hden⟩ := h.cancel
  have hg1 : g = 1 := by
    by_contra hg1
    have := Nat.mul_le_mul_right c (show 2 ≤ g by omega)
    omega
  subst g
  simp only [one_mul] at hraw hden
  refine ⟨hden.symm, ?_⟩
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have gd := Nat.gcd_dvd_right b d
  have gb := Nat.gcd_dvd_left b d
  have gc : b.gcd d ∣ c := by
    have hh : b.gcd d ∣ b+c := hraw ▸ dvd_mul_of_dvd_right gd a
    exact (Nat.dvd_add_iff_right gb).mpr hh
  exact Nat.eq_one_of_dvd_coprimes h.reduced gc (hden ▸ dvd_mul_of_dvd_left gb d)

/-- In an infinite strictly increasing reduced-numerator orbit, the jumps
cannot be bounded. This is a theorem about exact rational subtraction,
under the hypothesis that each chosen odd denominator is the least feasible. -/
theorem unbounded_numerator_jumps (a b d : ℕ → ℕ)
    (hb : ∀ t, 0 < b t)
    (hs : ∀ t, OddStep (a t) (b t) (d t) (a (t+1)) (b (t+1)))
    (hg : ∀ t, a t < a (t+1)) (K : ℕ) :
    ∃ t, a t + K < a (t+1) := by
  classical
  by_contra! bounded
  have H (t : ℕ) := no_cancel (hs t) (hg t)
  have chain {i j : ℕ} (h : i ≤ j) : b i ∣ b j := by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact (H j).1 ▸ dvd_mul_of_dvd_left ih (d j)
  have old {i j : ℕ} (h : i < j) : d i ∣ b j := by
    apply dvd_trans _ (chain (show i+1 ≤ j by omega))
    rw [(H i).1]
    exact dvd_mul_left _ _
  have pair {i j : ℕ} (h : i < j) : Nat.Coprime (d i) (d j) :=
    (H j).2.of_dvd_left (old h)
  let F := Finset.range K
  have nonzero (i : ℕ) (_ : i ∈ F) : d i ≠ 0 := by have := (hs i).denom_gt; omega
  have pairwise : Set.Pairwise (F : Set ℕ) (fun i j => Nat.Coprime (d i) (d j)) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with lt | gt
    · exact pair lt
    · exact (pair gt).symm
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset id d F nonzero pairwise
  let X := z + b K * (a K + K + 1)
  have Xlarge : a K + K ≤ X := by
    have := Nat.mul_le_mul_right (a K+K+1) (show 1 ≤ b K from hb K)
    dsimp [X]; omega
  have forbidden {t : ℕ} (ht : K ≤ t) (hlo : X < a t + K) (hhi : a t ≤ X)
      (cop : Nat.Coprime (a t) (b t)) : False := by
    let i := X - a t
    have hi : i < K := by dsimp [i]; omega
    have diK := old hi
    have hz' := hz i (Finset.mem_range.mpr hi)
    have mult : d i ∣ b K * (a K+K+1) := dvd_mul_of_dvd_left diK _
    have eq : X ≡ i [MOD d i] := by
      simpa [X] using hz'.add (Nat.modEq_zero_iff_dvd.mpr mult)
    have da := eq.symm.dvd'
    rw [show X-i=a t by dsimp [i]; omega] at da
    exact (Nat.not_coprime_of_dvd_of_dvd (hs i).denom_gt da (diK.trans (chain ht))) cop
  have lower (t : ℕ) (ht : K ≤ t) : a t + K ≤ X := by
    induction t, ht using Nat.le_induction with
    | base => exact Xlarge
    | succ j hj ih =>
      by_contra! bad
      exact forbidden (by omega : K ≤ j+1) bad ((bounded j).trans (by omega))
        (hs j).reduced
  have sm := strictMono_nat_of_lt_succ hg
  have hh := lower (X+K+1) (by omega)
  have htN : X+K+1 ≤ a (X+K+1) := sm.id_le _
  omega

#print axioms unbounded_numerator_jumps

/-- At a positive rational a/b below one, if all eligible odd denominators
are still available, the LTS step produces precisely the reduced integer
transition used in the obstruction theorem. -/
theorem source_step {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (A : Set ℕ) (onlyOdd : ∀ d ∈ A, Odd d)
    (unused : ∀ d, Odd d → b ≤ a*d → d ∈ A) :
    ∃ d c e : ℕ, OddStep a b d c e ∧
      Erdos282.greedyUnitFractionRem A ((a:ℚ)/b) 0 = (c:ℚ)/e := by
  let x : ℚ := (a:ℚ)/b
  have aq : 0 < (a:ℚ) := by exact_mod_cast ha
  have bp : 0 < b := by omega
  have bq : 0 < (b:ℚ) := by exact_mod_cast bp
  have xp : 0 < x := div_pos aq bq
  have elig (j : ℕ) : 1/x ≤ j ↔ b ≤ a*j := by
    have h : 1/x = (b:ℚ)/a := by dsimp [x]; field_simp
    rw [h,div_le_iff₀ aq,mul_comm]
    exact_mod_cast Iff.rfl
  let S := {j : ℕ | j ∈ A ∧ 1/x ≤ j}
  have big : b ≤ a*(2*b+1) := by
    have h := Nat.mul_le_mul_right (2*b+1) (show 1 ≤ a from ha)
    omega
  have mem : 2*b+1 ∈ S := ⟨unused _ ⟨b,rfl⟩ big,(elig _).mpr big⟩
  let d := sInf S
  have least : IsLeast S d := ⟨Nat.sInf_mem ⟨_,mem⟩, fun _ h => Nat.sInf_le h⟩
  have fit := (elig d).mp least.1.2
  have dp : 1 < d := by
    by_contra! H
    have := Nat.mul_le_mul_left a H
    omega
  let n := a*d-b
  let D := b*d
  let g := n.gcd D
  have Dp : 0 < D := Nat.mul_pos bp (by omega)
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ Dp
  have hn : n/g*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hD : D/g*g = D := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨d,n/g,D/g,⟨dp,onlyOdd _ least.1.1, fit,fun j hj h =>
    least.2 ⟨unused _ hj h,(elig j).mpr h⟩,Nat.coprime_div_gcd_div_gcd gp,
    ⟨g,gp,?_,?_⟩⟩,?_⟩
  · rw [mul_comm g,hn]; dsimp [n]; omega
  · rw [mul_comm g,hD]
  · rw [Erdos282.greedyUnitFractionRem,if_neg (not_le.mpr xp)]
    change (a:ℚ)/b-1/(d:ℚ) = ((n/g:ℕ):ℚ)/((D/g:ℕ):ℚ)
    have dn : 0 < (d:ℚ) := by exact_mod_cast (show 0 < d by omega)
    have gd : 0 < D/g := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hD; omega
    have G : 0 < (g:ℚ) := by exact_mod_cast gp
    have hdg : 0 < ((D/g:ℕ):ℚ) := by exact_mod_cast gd
    have eqn : ((n/g:ℕ):ℚ)*g = n := by exact_mod_cast hn
    have eqD : ((D/g:ℕ):ℚ)*g = (b:ℚ)*d := by exact_mod_cast hD
    have val : (n:ℚ) = (a:ℚ)*d-b := by simp [n,Nat.cast_sub fit]
    calc
      (a:ℚ)/b-1/(d:ℚ) = (n:ℚ)/((b:ℚ)*d) := by rw [val]; field_simp
      _ = ((n/g:ℕ):ℚ)/((D/g:ℕ):ℚ) := by
        rw [← eqn,← eqD]; field_simp

#print axioms source_step


/-- Below 1/2, the next positive remainder makes the selected denominator
ineligible. Hence deletion preserves availability of every feasible odd. -/
theorem availability_preserved {x : ℚ} (hx : 0 < x) (small : x ≤ 1/2)
    (A : Set ℕ) {d : ℕ} (hd : Odd d)
    (hfit : 1/x ≤ d)
    (hmin : ∀ j ∈ A, 1/x ≤ j → d ≤ j)
    (avail : ∀ j : ℕ, Odd j → 1/x ≤ j → j ∈ A)
    (positive : 0 < x-1/(d:ℚ)) :
    (x-1/(d:ℚ) < 1/2) ∧
    ∀ j : ℕ, Odd j → 1/(x-1/(d:ℚ)) ≤ j → j ∈ A \ {d} := by
  have dp : 0 < (d:ℚ) := (one_div_pos.mpr hx).trans_le hfit
  have d2 : 2 ≤ d := by
    by_contra! bad
    have h : (d:ℚ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    have hx1 := (div_le_iff₀ hx).mp (hfit.trans h)
    linarith
  have hm : Odd (d-2) := by obtain ⟨k,hk⟩ := hd; exact ⟨k-1,by omega⟩
  have miss : ((d-2:ℕ):ℚ) < 1/x := by
    by_contra! fits
    have := hmin (d-2) (avail _ hm fits) fits
    omega
  rw [Nat.cast_sub d2,Nat.cast_ofNat] at miss
  have hmul := (lt_div_iff₀ hx).mp miss
  have below : x < 2/(d:ℚ) := (lt_div_iff₀ dp).mpr (by nlinarith)
  have rem_lt : x-1/(d:ℚ) < 1/(d:ℚ) := by linarith [show (2:ℚ)/d=1/d+1/d by ring]
  have rem_x : x-1/(d:ℚ) < x := sub_lt_self _ (one_div_pos.mpr dp)
  refine ⟨rem_x.trans_le small,fun j hj hge => ⟨avail j hj
    ((one_div_le_one_div_of_le positive rem_x.le).trans hge),?_⟩⟩
  intro hjd
  have eq : j = d := hjd
  subst j
  have hbad := (div_le_iff₀ positive).mp hge
  have hgood := (lt_div_iff₀ dp).mp rem_lt
  linarith [mul_comm (d:ℚ) (x-1/d)]

#print axioms availability_preserved


/-- Uniformly bounded positive jumps in an infinite odd-denominator trace
force infinitely many strict drops of the reduced numerator. -/
theorem bounded_jumps_force_drops (a b d : ℕ → ℕ) (ho : ∀ t, Odd (b t))
    (hs : ∀ t, OddStep (a t) (b t) (d t) (a (t+1)) (b (t+1)))
    (K : ℕ) (bound : ∀ t, a (t+1) ≤ a t + K) (N : ℕ) :
    ∃ t ≥ N, a (t+1) < a t := by
  by_contra! up
  have ne (t : ℕ) : a t ≠ a (t+1) := by
    intro same
    obtain ⟨g,_,h1,h2⟩ := (hs t).cancel
    have hg := Odd.of_dvd_nat ((ho t).mul (hs t).odd) (show g ∣ b t*d t from ⟨_,h2⟩)
    rw [← same] at h1
    obtain ⟨u,hu⟩ := (hs t).odd
    obtain ⟨v,hv⟩ := ho t
    obtain ⟨w,hw⟩ := hg
    rw [hu,hv,hw] at h1
    have eq : 2*(a t*u) = 2*(v+w*a t)+1 := by linarith only [h1]
    omega
  have strict (j : ℕ) : a (N+j) < a (N+(j+1)) :=
    lt_of_le_of_ne (up (N+j) (by omega)) (ne (N+j))
  have bp (t : ℕ) : 0 < b t := by
    obtain ⟨k,h⟩ := ho t
    omega
  obtain ⟨j,hj⟩ := unbounded_numerator_jumps (fun j => a (N+j)) (fun j => b (N+j))
    (fun j => d (N+j)) (fun j => bp _) (fun j => hs _) strict K
  exact (not_lt_of_ge (bound (N+j))) hj

#print axioms bounded_jumps_force_drops

end LDJAI.OddGreedy
