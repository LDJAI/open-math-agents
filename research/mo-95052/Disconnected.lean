import GeneralPosition

/-!
# Incidence of active supports

In general position two distinct supports meeting at a point are transverse,
and no three meet. In particular every inequality outside the defining pair
is strict at a switch, including inequalities from the four original walls.
-/

noncomputable section
namespace RandomChords.Model

variable {n : ℕ} {ω : Sample}

private def oldIndex : Index n → Index (n+1)
  | .inl j => .inl j
  | .inr j => .inr j.castSucc

private def newIndex (n : ℕ) : Index (n+1) := .inr (Fin.last n)

private theorem index_cases (i : Index (n+1)) :
    i = newIndex n ∨ ∃ j : Index n, i = oldIndex j := by
  rcases i with j|j
  · exact Or.inr ⟨.inl j, rfl⟩
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · exact Or.inl rfl
    · exact Or.inr ⟨.inr k, rfl⟩

private theorem plane_old (σ : Address (n+1)) (i : Index n) :
    plane σ (oldIndex i) ω = plane (σ ∘ Fin.castSucc) i ω := by
  cases i <;> rfl

private theorem new_support (σ : Address (n+1)) (p : Point)
    (hp : slack (plane σ (newIndex n) ω) p = 0) :
    slack (support (ω n)) p = 0 := by
  simp only [newIndex, plane, Fin.val_last, slack, support] at hp ⊢
  split at hp <;> linarith

private theorem new_transverse (hg : generalPosition ω)
    (σ : Address (n+1)) (i : Index n) :
    det (plane σ (newIndex n) ω) (plane σ (oldIndex i) ω) ≠ 0 := by
  rw [plane_old]
  have h := (hg n).2.2 (σ ∘ Fin.castSucc) i
  simp only [newIndex, plane, Fin.val_last, det, support] at h ⊢
  split <;> intro he <;> exact h (by linarith)

private theorem unique_intersection {l r : Plane} {p : Point}
    (hd : det l r ≠ 0) (hl : slack l p = 0) (hr : slack r p = 0) :
    cross l r = p := by
  unfold slack at hl hr
  apply Prod.ext
  · apply (div_eq_iff hd).mpr
    unfold det
    linear_combination r.2.1 * hl - l.2.1 * hr
  · apply (div_eq_iff hd).mpr
    unfold det
    linear_combination l.1 * hr - r.1 * hl

theorem meeting_transverse (hg : generalPosition ω)
    (σ : Address n) (i j : Index n) (hij : i ≠ j) (p : Point)
    (hi : slack (plane σ i ω) p = 0) (hj : slack (plane σ j ω) p = 0) :
    det (plane σ i ω) (plane σ j ω) ≠ 0 := by
  induction n with
  | zero =>
    rcases i with i|i
    · rcases j with j|j
      · fin_cases i <;> fin_cases j <;>
          (first | exact (hij rfl).elim | norm_num [slack, plane, det] at hi hj ⊢ <;> linarith)
      · exact Fin.elim0 j
    · exact Fin.elim0 i
  | succ n ih =>
    rcases index_cases i with rfl|⟨a,rfl⟩ <;>
      rcases index_cases j with rfl|⟨b,rfl⟩
    · exact (hij rfl).elim
    · exact new_transverse hg σ b
    · have h := new_transverse hg σ a
      unfold det at h ⊢
      intro he
      exact h (by linarith)
    · rw [plane_old] at hi hj
      rw [plane_old, plane_old]
      exact ih _ a b (fun e => hij (congrArg oldIndex e)) hi hj

private theorem misses_old_pair (hg : generalPosition ω)
    (σ : Address (n+1)) (a b : Index n) (hab : oldIndex a ≠ oldIndex b)
    (p : Point) (ha : slack (plane σ (oldIndex a) ω) p = 0)
    (hb : slack (plane σ (oldIndex b) ω) p = 0)
    (hc : slack (plane σ (newIndex n) ω) p = 0) : False := by
  rw [plane_old] at ha hb
  have hd := meeting_transverse hg (σ ∘ Fin.castSucc) a b
    (fun e => hab (congrArg oldIndex e)) p ha hb
  have hv : vertex (σ ∘ Fin.castSucc) (a,b) ω = p := unique_intersection hd ha hb
  have ht := (hg n).2.1 (σ ∘ Fin.castSucc) (a,b)
  rw [hv] at ht
  exact ht (new_support σ p hc)

theorem no_three_active (hg : generalPosition ω)
    (σ : Address n) (i j k : Index n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : Point) (hi : slack (plane σ i ω) p = 0) (hj : slack (plane σ j ω) p = 0)
    (hk : slack (plane σ k ω) p = 0) : False := by
  induction n with
  | zero =>
    rcases i with i|i
    · rcases j with j|j
      · rcases k with k|k
        · fin_cases i <;> fin_cases j <;> fin_cases k <;>
            (first | exact hij rfl | exact hik rfl | exact hjk rfl | norm_num [plane, slack] at hi hj hk; linarith)
        · exact Fin.elim0 k
      · exact Fin.elim0 j
    · exact Fin.elim0 i
  | succ n ih =>
    rcases index_cases i with rfl|⟨a,rfl⟩ <;>
      rcases index_cases j with rfl|⟨b,rfl⟩ <;>
      rcases index_cases k with rfl|⟨c,rfl⟩
    · exact hij rfl
    · exact hij rfl
    · exact hik rfl
    · exact misses_old_pair hg σ b c hjk p hj hk hi
    · exact hjk rfl
    · exact misses_old_pair hg σ a c hik p hi hk hj
    · exact misses_old_pair hg σ a b hij p hi hj hk
    · rw [plane_old] at hi hj hk
      exact ih _ a b c (fun e => hij (congrArg oldIndex e))
        (fun e => hik (congrArg oldIndex e)) (fun e => hjk (congrArg oldIndex e))
        hi hj hk

theorem only_two_active {ω : Sample} (hg : generalPosition ω) {n : ℕ}
    (σ : Address n) (a : Pair n) (ha : isSwitch σ a ω) (i : Index n)
    (hi : i ≠ a.1) (hj : i ≠ a.2) :
    0 < slack (plane σ i ω) (vertex σ a ω) := by
  have ht := cross_on_both _ _ ha.2.1
  have hn : a.1 ≠ a.2 := fun e => ha.1 (congrArg (fun j => color j ω) e)
  exact lt_of_le_of_ne (ha.2.2 i) fun h =>
    no_three_active hg σ i a.1 a.2 hi hj hn (vertex σ a ω) h.symm ht.1 ht.2

#print axioms meeting_transverse
#print axioms no_three_active
#print axioms only_two_active

end RandomChords.Model

end

/-!
# A diagonal through two switches

The sum of the two defining slacks exposes each switch. Evaluating three
exposing forms on their three switches gives a matrix with zero diagonal
and strictly positive off-diagonal entries. Its determinant is positive,
so no three switches are collinear. The orientation signs based at a
fourth switch then give a tournament on three vertices.
-/

noncomputable section
namespace RandomChords.Model

def orient (p q r : Point) : ℝ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

variable {n : ℕ} {σ : Address n} {ω : Sample}

theorem switch_exposing_form {p : Point} (hp : p ∈ switches σ ω) :
    ∃ l : Plane, slack l p = 0 ∧
        ∀ q ∈ switches σ ω, q ≠ p → 0 < slack l q := by
  obtain ⟨a, ha, rfl⟩ := hp
  let l := plane σ a.1 ω
  let r := plane σ a.2 ω
  have hd : det l r ≠ 0 := ha.2.1
  let f : Plane := (l.1 + r.1, l.2.1 + r.2.1, l.2.2 + r.2.2)
  have hf (x : Point) : slack f x = slack l x + slack r x := by
    simp only [slack, f]
    ring
  refine ⟨f, ?_, ?_⟩
  · change slack f (cross l r) = 0
    rw [hf, (cross_on_both l r hd).1, (cross_on_both l r hd).2, add_zero]
  · rintro q ⟨b, hb, rfl⟩ hne
    rw [hf]
    have hl : 0 ≤ slack l (vertex σ b ω) := hb.2.2 _
    have hr : 0 ≤ slack r (vertex σ b ω) := hb.2.2 _
    by_contra! h
    exact hne (unique_intersection hd (by linarith) (by linarith)).symm

set_option maxHeartbeats 1000000 in
private theorem eval_det (l m k : Plane) (p q r : Point) :
    slack l p * (slack m q * slack k r - slack m r * slack k q) +
    slack l q * (slack m r * slack k p - slack m p * slack k r) +
    slack l r * (slack m p * slack k q - slack m q * slack k p) =
    (l.2.2 * det m k + m.2.2 * det k l + k.2.2 * det l m) * orient p q r := by
  unfold slack det orient
  ring

theorem orient_ne_zero_of_switches {p q r : Point}
    (hp : p ∈ switches σ ω) (hq : q ∈ switches σ ω) (hr : r ∈ switches σ ω)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : orient p q r ≠ 0 := by
  obtain ⟨l, hl, hl'⟩ := switch_exposing_form hp
  obtain ⟨m, hm, hm'⟩ := switch_exposing_form hq
  obtain ⟨k, hk, hk'⟩ := switch_exposing_form hr
  intro hz
  have h := eval_det l m k p q r
  simp only [hl, hm, hk, hz, zero_mul, mul_zero, zero_add, sub_zero] at h
  exact (add_pos (mul_pos (hl' q hq hpq.symm)
      (mul_pos (hm' r hr hqr.symm) (hk' p hp hpr)))
    (mul_pos (hl' r hr hpr.symm) (mul_pos (hm' p hp hpq) (hk' q hq hqr)))).ne' h

private theorem orient_swap_last (p q r : Point) : orient p q r = -orient p r q := by
  unfold orient
  ring

theorem switch_median (σ : Address n) (ω : Sample) (h4 : 4 ≤ (switches σ ω).ncard) :
    ∃ p ∈ switches σ ω, ∃ q ∈ switches σ ω, ∃ r ∈ switches σ ω,
      ∃ s ∈ switches σ ω, orient p q r < 0 ∧ 0 < orient p q s := by
  obtain ⟨a, ha, hd⟩ := (four_switches_iff σ ω).mp h4
  let p := vertex σ (a 0) ω
  let q := vertex σ (a 1) ω
  let r := vertex σ (a 2) ω
  let s := vertex σ (a 3) ω
  have hp : p ∈ switches σ ω := ⟨a 0, ha 0, rfl⟩
  have hq : q ∈ switches σ ω := ⟨a 1, ha 1, rfl⟩
  have hr : r ∈ switches σ ω := ⟨a 2, ha 2, rfl⟩
  have hs : s ∈ switches σ ω := ⟨a 3, ha 3, rfl⟩
  have A := orient_ne_zero_of_switches hp hq hr
    (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide))
  have B := orient_ne_zero_of_switches hp hr hs
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 2 3 (by decide))
  have C := orient_ne_zero_of_switches hp hs hq
    (hd 0 3 (by decide)) (hd 0 1 (by decide)) (hd 3 1 (by decide))
  refine ⟨p, hp, ?_⟩
  rcases lt_or_gt_of_ne A with a' | a' <;> rcases lt_or_gt_of_ne B with b' | b'
  · exact ⟨r, hr, s, hs, q, hq, b', by rw [orient_swap_last]; exact neg_pos.mpr a'⟩
  · rcases lt_or_gt_of_ne C with c' | c'
    · exact ⟨q, hq, r, hr, s, hs, a', by rw [orient_swap_last]; exact neg_pos.mpr c'⟩
    · exact ⟨s, hs, r, hr, q, hq, by rw [orient_swap_last]; exact neg_lt_zero.mpr b', c'⟩
  · rcases lt_or_gt_of_ne C with c' | c'
    · exact ⟨s, hs, q, hq, r, hr, c', by rw [orient_swap_last]; exact neg_pos.mpr b'⟩
    · exact ⟨q, hq, s, hs, r, hr, by rw [orient_swap_last]; exact neg_lt_zero.mpr c', a'⟩
  · exact ⟨r, hr, q, hq, s, hs, by rw [orient_swap_last]; exact neg_lt_zero.mpr a', b'⟩

#print axioms switch_median

end RandomChords.Model

end

/-!
# A line avoiding every black edge
-/

noncomputable section
namespace RandomChords.Model

/-- Differences of affine slacks on the same line are proportional. -/
private theorem proportional_slacks (p q x : Point) (l r : Plane) (h : orient p q x = 0) :
    (slack l x - slack l p) * (slack r q - slack r p) =
    (slack r x - slack r p) * (slack l q - slack l p) := by
  apply sub_eq_zero.mp
  calc
    _ = -(det l r) * orient p q x := by unfold slack det orient; ring
    _ = 0 := by rw [h, mul_zero]

/-- The line through points in the relative interiors of two white sides
cannot meet a black side, even at a vertex. -/
theorem white_separator {n : ℕ} (σ : Address n) (ω : Sample) (p q x : Point)
    (i j k : Index n) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hp : slack (plane σ i ω) p = 0) (hq : slack (plane σ j ω) q = 0)
    (hp' : ∀ l, l ≠ i → 0 < slack (plane σ l ω) p)
    (hq' : ∀ l, l ≠ j → 0 < slack (plane σ l ω) q)
    (hx : ∀ l, 0 ≤ slack (plane σ l ω) x) (hk : slack (plane σ k ω) x = 0) :
    orient p q x ≠ 0 := by
  intro he
  have hs := proportional_slacks p q x (plane σ i ω) (plane σ j ω) he
  have ht := proportional_slacks p q x (plane σ i ω) (plane σ k ω) he
  rw [hp, hq] at hs
  rw [hp, hk] at ht
  have hi := hq' i hij
  have hj := hp' j hij.symm
  have hkp := hp' k hki
  have hkq := hq' k hkj
  have hb : slack (plane σ i ω) x ≤ slack (plane σ i ω) q := by
    apply le_of_mul_le_mul_right _ hj
    linarith only [hs, mul_nonneg (hx j) hi.le]
  have hzero : slack (plane σ i ω) x = 0 := by
    apply le_antisymm _ (hx i)
    apply le_of_mul_le_mul_right _ hkq
    linarith only [ht, mul_le_mul_of_nonneg_right hb hkp.le]
  rw [hzero] at ht
  linarith only [ht, mul_pos hkp hi]

/-- Two points whose line splits the polygon cannot belong to one supporting side. -/
theorem different_white_edges (l : Plane) (p q r s : Point) (hl : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hp : slack l p = 0) (hq : slack l q = 0) (hr : 0 ≤ slack l r) (hs : 0 ≤ slack l s)
    (hor : orient p q r < 0) (hos : 0 < orient p q s) : False := by
  have aux (a b : ℝ) (ha : a ≠ 0) (h : ∀ x, a * orient p q x = b * slack l x) : False := by
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) (mul_neg_of_neg_of_pos hor hos)
    have hnonneg := mul_nonneg (sq_nonneg b) (mul_nonneg hr hs)
    have heq : a ^ 2 * (orient p q r * orient p q s) = b ^ 2 * (slack l r * slack l s) := by
      calc
        _ = (a * orient p q r) * (a * orient p q s) := by ring
        _ = _ := by rw [h r, h s]; ring
    rw [heq] at hneg
    exact not_lt_of_ge hnonneg hneg
  rcases hl with ha | hb
  · refine aux _ (q.2 - p.2) ha (fun x => ?_)
    unfold slack orient at *
    linear_combination (x.2 - q.2) * hp - (x.2 - p.2) * hq
  · refine aux _ (p.1 - q.1) hb (fun x => ?_)
    unfold slack orient at *
    linear_combination (q.1 - x.1) * hp + (x.1 - p.1) * hq

end RandomChords.Model

end

/-!
# Four switches force a disconnected black boundary

Choose switch points r and s separated by a line through two other switches.
Move each of these latter switches slightly along its incident white side,
retaining strict separation. The resulting line misses every black edge, so
the intermediate value property fails on the set of black boundary points.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace RandomChords.Model

variable {n : ℕ} {ω : Sample}

/-- The union of the closed black edges. -/
def blackBoundary (σ : Address n) (ω : Sample) : Set Point :=
  {x | (∀ i, 0 ≤ slack (plane σ i ω) x) ∧
    ∃ i, color i ω = true ∧ slack (plane σ i ω) x = 0}

private theorem ordered_switch {p : Point} (σ : Address n) (hp : p ∈ switches σ ω) :
    ∃ i j : Index n, color i ω = false ∧ color j ω = true ∧
      isSwitch σ (i,j) ω ∧ vertex σ (i,j) ω = p := by
  obtain ⟨⟨i,j⟩, h, rfl⟩ := hp
  have hi : color i ω ≠ color j ω := h.1
  cases hci : color i ω with
  | false =>
    have hcj : color j ω = true := by cases hj : color j ω <;> simp_all
    exact ⟨i,j,hci,hcj,h,rfl⟩
  | true =>
    have hcj : color j ω = false := by cases hj : color j ω <;> simp_all
    have hv : vertex σ (j,i) ω = vertex σ (i,j) ω := by
      unfold vertex cross det
      dsimp only
      ext <;> dsimp only <;> rw [← neg_div_neg_eq] <;> congr 1 <;> ring
    refine ⟨j,i,hcj,hci,⟨hi.symm, ?_, ?_⟩,hv⟩
    · have hd : det (plane σ i ω) (plane σ j ω) ≠ 0 := h.2.1
      change det (plane σ j ω) (plane σ i ω) ≠ 0
      unfold det at *
      intro he
      exact hd (by linarith)
    · rw [hv]
      exact h.2.2

theorem switches_subset_blackBoundary (σ : Address n) (ω : Sample) :
    switches σ ω ⊆ blackBoundary σ ω := by
  intro p hp
  obtain ⟨i,j,_,hj,h,rfl⟩ := ordered_switch σ hp
  exact ⟨h.2.2, j, hj, (cross_on_both _ _ h.2.1).2⟩

private theorem nearby_white (hg : generalPosition ω) (σ : Address n)
    {p : Point} (hp : p ∈ switches σ ω) (U : Set Point) (ho : IsOpen U) (hu : p ∈ U) :
    ∃ i : Index n, color i ω = false ∧
      ((plane σ i ω).1 ≠ 0 ∨ (plane σ i ω).2.1 ≠ 0) ∧
      slack (plane σ i ω) p = 0 ∧
      ∃ x ∈ U, slack (plane σ i ω) x = 0 ∧ ∀ l, l ≠ i → 0 < slack (plane σ l ω) x := by
  obtain ⟨i,j,hi,_,h,rfl⟩ := ordered_switch σ hp
  let a := plane σ i ω
  let b := plane σ j ω
  let y := vertex σ (i,j) ω
  have hd : det a b ≠ 0 := h.2.1
  have ha : slack a y = 0 := (cross_on_both a b hd).1
  have hb : slack b y = 0 := (cross_on_both a b hd).2
  have hn : a.1 ≠ 0 ∨ a.2.1 ≠ 0 := by
    by_contra! hz
    exact hd (by simp [det, hz.1, hz.2])
  refine ⟨i, hi, hn, ha, ?_⟩
  let γ (t : ℝ) : Point :=
    (y.1 + t * det a b * a.2.1, y.2 - t * det a b * a.1)
  have hγ : Continuous γ := by unfold γ; fun_prop
  have h0 : γ 0 = y := by simp [γ]
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ U :=
    (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (ho.eventually_mem (show γ 0 ∈ U by rw [h0]; exact hu))
  have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l, l ≠ i → 0 < slack (plane σ l ω) (γ t) := by
    apply eventually_all.mpr
    intro l
    apply eventually_all.mpr
    intro hli
    by_cases hlj : l = j
    · subst l
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      change 0 < slack b (γ t)
      have heq : slack b (γ t) = slack b y + t * det a b ^ 2 := by
        unfold slack γ det
        dsimp only
        ring
      rw [heq, hb, zero_add]
      exact mul_pos ht' (sq_pos_of_ne_zero hd)
    · have hx := only_two_active hg σ (i,j) h l hli hlj
      have hc : Continuous (fun t => slack (plane σ l ω) (γ t)) := by
        unfold slack
        fun_prop
      have hx0 : 0 < slack (plane σ l ω) (γ 0) := by rw [h0]; exact hx
      exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds hx0)
  obtain ⟨t, ht, ht'⟩ := (he.and hv).exists
  refine ⟨γ t, ht, ?_, ht'⟩
  change slack a (γ t) = 0
  rw [← ha]
  unfold slack γ
  dsimp only
  ring

theorem not_preconnected_blackBoundary (hg : generalPosition ω) (σ : Address n)
    (h4 : 4 ≤ (switches σ ω).ncard) : ¬ IsPreconnected (blackBoundary σ ω) := by
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hr',hs'⟩ := switch_median σ ω h4
  have hrb := switches_subset_blackBoundary σ ω hr
  have hsb := switches_subset_blackBoundary σ ω hs
  let U := {x : Point | orient x q r < 0 ∧ 0 < orient x q s}
  have hU : IsOpen U := by
    unfold U orient
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨i,hi,hn,hpi,x,⟨hrx,hsx⟩,hxi,hx⟩ := nearby_white hg σ hp U hU ⟨hr',hs'⟩
  let V := {y : Point | orient x y r < 0 ∧ 0 < orient x y s}
  have hV : IsOpen V := by
    unfold V orient
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨j,hj,_,hqj,y,⟨hry,hsy⟩,hyj,hy⟩ := nearby_white hg σ hq V hV ⟨hrx,hsx⟩
  have hij : i ≠ j := by
    intro e
    subst j
    exact different_white_edges _ p q r s hn hpi hqj (hrb.1 i) (hsb.1 i) hr' hs'
  intro hpre
  have hc : Continuous (orient x y) := by unfold orient; fun_prop
  obtain ⟨z, ⟨hz, k, hk, hzk⟩, he⟩ := hpre.intermediate_value hrb hsb hc.continuousOn
    (show (0 : ℝ) ∈ Icc (orient x y r) (orient x y s) from ⟨hry.le, hsy.le⟩)
  have hki : k ≠ i := by rintro rfl; simp [hk] at hi
  have hkj : k ≠ j := by rintro rfl; simp [hk] at hj
  exact white_separator σ ω x y z i j k hij hki hkj hxi hyj hx hy hz hzk he

theorem ae_live_black_disconnected :
    ∀ᵐ ω ∂law, ∀ n (σ : Address n), live σ ω → ¬ IsConnected (blackBoundary σ ω) := by
  filter_upwards [ae_generalPosition] with ω hg
  exact fun _ σ h hc => not_preconnected_blackBoundary hg σ h.2 hc.isPreconnected

#print axioms white_separator
#print axioms different_white_edges
#print axioms not_preconnected_blackBoundary
#print axioms ae_live_black_disconnected

/-- Direct boundary formulation. Here the empty black set is treated as connected
for pruning, since it is preconnected. Four switches in fact guarantee a nonempty
black set with a topological separation, so the convention has no bearing on
the implication below. -/
def blackSurvives (n : ℕ) : Set Sample :=
  {ω | ∃ σ : Address n, ∀ k (h : k ≤ n),
    (∃ p : Point, ∀ i, 0 < slack (plane (σ ∘ Fin.castLE h) i ω) p) ∧
    ¬ IsPreconnected (blackBoundary (σ ∘ Fin.castLE h) ω)}

def blackTerminatesAS : Prop := ∀ᵐ ω ∂law, ∃ n, ω ∉ blackSurvives n

theorem survives_implies_blackSurvives (hg : generalPosition ω) (hs : ω ∈ survives n) :
    ω ∈ blackSurvives n := by
  obtain ⟨σ, hσ⟩ := hs
  exact ⟨σ, fun k h => ⟨(hσ k h).1,
    not_preconnected_blackBoundary hg _ (hσ k h).2⟩⟩

theorem not_blackTerminatesAS (h : ¬ terminatesAS) : ¬ blackTerminatesAS := by
  intro he
  apply h
  unfold blackTerminatesAS at he
  unfold terminatesAS
  filter_upwards [ae_generalPosition, he] with ω hg hw
  obtain ⟨n, hn⟩ := hw
  exact ⟨n, fun hs => hn (survives_implies_blackSurvives hg hs)⟩

#print axioms not_blackTerminatesAS

end RandomChords.Model

end
