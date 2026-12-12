import OMAStatements.S_oeis_a251413

/- Prefix through the end of theorem main adapted from KoaOkano,
   reductions/oeis-a251413.R1.lean (upstream PR 115242), changing only
   the namespace. New results start at Cover. This is partial research. -/

namespace LDJAI.Odd

open OMA.S_oeis_a251413

private noncomputable def value : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | k+4 => next (terms k)

private theorem terms_length (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem reverse_value (k i : ℕ) (hi : i < k+3) :
    (terms k).reverse.getD i 0 = value (i+1) := by
  induction k with
  | zero =>
    interval_cases i <;> rfl
  | succ k ih =>
    rw [terms, List.reverse_cons]
    by_cases old : i < k+3
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [terms_length] using old),
        ← List.getD_eq_getElem?_getD]
      exact ih old
    · have last : i = k+3 := by omega
      subst i
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [terms_length])]
      simp [terms_length, value]

private theorem eq_value {i : ℕ} (hi : 1 ≤ i) : a i = value i := by
  rw [a, if_neg (by omega : i ≠ 0), reverse_value i (i-1) (by omega)]
  rw [Nat.sub_add_cancel hi]

private theorem head_value (k : ℕ) : (terms k).headD 0 = value (k+3) := by
  cases k
  · rfl
  · rfl

private theorem second_value (k : ℕ) : (terms k).getD 1 0 = value (k+2) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms, List.getD_cons_succ, ← List.headD_eq_getD]
    exact head_value k

private def candidate (l : List ℕ) : Set ℕ :=
  {m | Odd m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.Coprime m (l.headD 0)}

private def Valid (l : List ℕ) : Prop :=
  Odd (l.getD 1 0) ∧ 1 < l.getD 1 0 ∧ Odd (l.headD 0) ∧ 1 < l.headD 0 ∧
    Nat.Coprime (l.getD 1 0) (l.headD 0)

private theorem gcd_large {p m n : ℕ} (hp : 1 < p) (hm : 0 < m)
    (pm : p ∣ m) (pn : p ∣ n) : 1 < Nat.gcd m n :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hm) (Nat.dvd_gcd pm pn))

private theorem candidate_exists {l : List ℕ} (h : Valid l) : (candidate l).Nonempty := by
  let d := l.getD 1 0
  let b := l.headD 0
  obtain ⟨p, lower, pp⟩ := Nat.exists_infinite_primes (l.sum + b + 3)
  have small : b < p := by omega
  have pOdd := pp.odd_of_ne_two (by omega)
  have prod : l.sum < d*p := calc
    l.sum < p := by omega
    _ = 1*p := (one_mul p).symm
    _ ≤ d*p := Nat.mul_le_mul_right p (by have := h.2.1; omega)
  refine ⟨d*p, h.1.mul pOdd, ?_, ?_, ?_⟩
  · intro mem
    exact prod.not_ge (List.le_sum_of_mem mem)
  · exact gcd_large h.2.1 (Nat.mul_pos (by have := h.2.1; omega) pp.pos) (dvd_mul_right d p) dvd_rfl
  · exact Nat.coprime_mul_iff_left.mpr ⟨h.2.2.2.2,
      pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by have := h.2.2.2.1; omega) small)⟩

private theorem history (k : ℕ) : Valid (terms k) := by
  induction k with
  | zero =>
    change Odd (3 : ℕ) ∧ 1 < 3 ∧ Odd (5 : ℕ) ∧ 1 < 5 ∧ Nat.Coprime 3 5
    decide
  | succ k ih =>
    have h : next (terms k) ∈ candidate (terms k) := Nat.sInf_mem (candidate_exists ih)
    have gt : 1 < next (terms k) :=
      h.2.2.1.trans_le (Nat.le_of_dvd h.1.pos (Nat.gcd_dvd_left _ _))
    change Valid (next (terms k) :: terms k)
    simp only [Valid, List.getD_cons_succ, List.headD_cons, ← List.headD_eq_getD]
    exact ⟨ih.2.2.1, ih.2.2.2.1, h.1, gt, h.2.2.2.symm⟩

private theorem chosen (k : ℕ) : value (k+4) ∈ candidate (terms k) :=
  Nat.sInf_mem (candidate_exists (history k))

private theorem chosen_le {k m : ℕ} (hm : m ∈ candidate (terms k)) :
    value (k+4) ≤ m := Nat.sInf_le hm

private theorem occurrence {m k : ℕ} :
    m ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+3 ∧ value i = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with e | e | e
      · exact ⟨3, by decide, by decide, e.symm⟩
      · exact ⟨2, by decide, by decide, e.symm⟩
      · exact ⟨1, by decide, by decide, e.symm⟩
    · rintro ⟨i, il, ih, eq⟩
      interval_cases i <;> simp_all [value, terms]
  | succ k ih =>
    change m ∈ value (k+4) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (eq | ⟨i, hi, hk, eq⟩)
      · exact ⟨k+4, by omega, by omega, eq.symm⟩
      · exact ⟨i, hi, by omega, eq⟩
    · rintro ⟨i, hi, hk, eq⟩
      by_cases atEnd : i = k+4
      · exact Or.inl (by simpa [atEnd] using eq.symm)
      · exact Or.inr ⟨i, hi, by omega, eq⟩

private theorem distinct_of_lt {i j : ℕ} (hi : 1 ≤ i) (lt : i < j) :
    value i ≠ value j := by
  by_cases short : j ≤ 3
  · interval_cases j <;> interval_cases i <;> decide
  · let k := j-4
    have eq : j = k+4 := by dsimp [k]; omega
    intro same
    have mem : value (k+4) ∈ terms k :=
      occurrence.mpr ⟨i, hi, by omega, same.trans (congrArg value eq)⟩
    exact (chosen k).2.1 mem

private theorem odd_term {i : ℕ} (hi : 1 ≤ i) : Odd (value i) := by
  by_cases short : i ≤ 3
  · interval_cases i <;> decide
  · have eq : i-4+4=i := Nat.sub_add_cancel (by omega)
    rw [← eq]
    exact (chosen (i-4)).1

private theorem odd_prime_divisor {p m : ℕ} (pp : p.Prime) (odd : Odd m) (d : p ∣ m) :
    Odd p := by
  apply pp.odd_of_ne_two
  intro eq
  subst p
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)

private def FirstMultiple (p s : ℕ) : Prop :=
  1 ≤ s ∧ p ∣ value s ∧ ∀ i : ℕ, 1 ≤ i → i < s → ¬p ∣ value i

private theorem first_exists {p i : ℕ} (hi : 1 ≤ i) (d : p ∣ value i) :
    ∃ s ≤ i, FirstMultiple p s := by
  let E : ℕ → Prop := fun s => 1 ≤ s ∧ p ∣ value s
  classical
  have e : ∃ s, E s := ⟨i, hi, d⟩
  refine ⟨Nat.find e, Nat.find_min' e ⟨hi,d⟩, (Nat.find_spec e).1, (Nat.find_spec e).2, ?_⟩
  intro j hj js jd
  exact (not_le_of_gt js) (Nat.find_min' e ⟨hj,jd⟩)

private theorem first_large {p s : ℕ} (pgt : 5 < p) (h : FirstMultiple p s) : 4 ≤ s := by
  by_contra! small
  have lower := h.1
  have d := h.2.1
  interval_cases s
  · have := Nat.le_of_dvd (by decide : 0 < 1) d
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) d
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) d
    omega

private theorem first_product {p s : ℕ} (pp : p.Prime) (pgt : 5 < p)
    (h : FirstMultiple p s) : ∃ q, q.Prime ∧ Odd q ∧ q ∣ value (s-2) ∧ value s = p*q := by
  let k := s-4
  have hs : s = k+4 := by have := first_large pgt h; dsimp [k]; omega
  have hgood := chosen k
  obtain ⟨q, qp, qg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hgood.2.2.1)
  have qv : q ∣ value (k+4) := qg.trans (Nat.gcd_dvd_left _ _)
  have qprev : q ∣ value (k+2) := by simpa only [second_value] using qg.trans (Nat.gcd_dvd_right _ _)
  have pv : p ∣ value (k+4) := hs ▸ h.2.1
  have pq : p ≠ q := by
    intro eq
    exact h.2.2 (k+2) (by omega) (by omega) (eq ▸ qprev)
  have cop : Nat.Coprime p q := pp.coprime_iff_not_dvd.mpr
    (fun d => pq ((qp.eq_one_or_self_of_dvd p d).resolve_left pp.ne_one))
  have dv : p*q ∣ value (k+4) := cop.mul_dvd_of_dvd_of_dvd pv qv
  have oddP := pp.odd_of_ne_two (by omega)
  have oddQ := odd_prime_divisor qp hgood.1 qv
  have cand : p*q ∈ candidate (terms k) := by
    refine ⟨oddP.mul oddQ, ?_, ?_, hgood.2.2.2.of_dvd_left dv⟩
    · intro earlier
      obtain ⟨i, hi, before, eq⟩ := occurrence.mp earlier
      exact h.2.2 i hi (by omega) (eq ▸ dvd_mul_right p q)
    · exact gcd_large qp.one_lt (Nat.mul_pos pp.pos qp.pos) (dvd_mul_left q p)
        (by simpa only [second_value] using qprev)
  have v_eq := le_antisymm (chosen_le cand) (Nat.le_of_dvd hgood.1.pos dv)
  exact ⟨q, qp, oddQ, by rwa [show s-2=k+2 by omega], hs.symm ▸ v_eq⟩

private theorem first_order {p r s t : ℕ} (pp : p.Prime) (rp : r.Prime)
    (pgt : 5 < p) (pr : p < r) (hp : FirstMultiple p s) (hr : FirstMultiple r t) : s < t := by
  by_contra! late
  obtain ⟨q, qp, qodd, q2, tq⟩ := first_product rp (pgt.trans pr) hr
  let k := t-4
  have ht : t = k+4 := by have := first_large (pgt.trans pr) hr; dsimp [k]; omega
  have rGood := chosen k
  have qd : q ∣ value (k+4) := by rw [← ht, tq]; exact dvd_mul_left q r
  have prev := rGood.2.2.2
  have pPrev : Nat.Coprime p ((terms k).headD 0) :=
    pp.coprime_iff_not_dvd.mpr (by
      rw [head_value]
      exact hp.2.2 (k+3) (by omega) (by omega))
  have qPrev : Nat.Coprime q ((terms k).headD 0) := prev.of_dvd_left qd
  have pqGood : p*q ∈ candidate (terms k) := by
    refine ⟨(pp.odd_of_ne_two (by omega)).mul qodd, ?_, ?_, Nat.coprime_mul_iff_left.mpr ⟨pPrev,qPrev⟩⟩
    · intro earlier
      obtain ⟨i, hi, before, eq⟩ := occurrence.mp earlier
      exact hp.2.2 i hi (by omega) (eq ▸ dvd_mul_right p q)
    · apply gcd_large qp.one_lt (Nat.mul_pos pp.pos qp.pos) (dvd_mul_left q p)
      rwa [second_value, show k+2=t-2 by omega]
  have le := chosen_le pqGood
  rw [← ht, tq] at le
  exact (Nat.mul_lt_mul_of_pos_right pr qp.pos).not_ge le

private def Blocked (p s q : ℕ) : Prop :=
  value (s+2) < p ∧ q ∣ value (s+2) ∧
    ¬Nat.Coprime (value (s+2)) (value (s-1)) ∧ Nat.Coprime (value (s+2)) (value (s+1))

private theorem delayed {p q s i : ℕ} (pp : p.Prime) (qp : q.Prime) (pgt : 5 < p)
    (h : FirstMultiple p s) (v : value s = p*q) (qprev : q ∣ value (s-2))
    (atP : value i = p) (late : s+2 < i) : Blocked p s q := by
  let k := s-4
  have hs : s = k+4 := by have := first_large pgt h; dsimp [k]; omega
  have pGood : p ∈ candidate (terms (k+2)) := by
    refine ⟨pp.odd_of_ne_two (by omega), ?_, ?_, ?_⟩
    · intro found
      obtain ⟨j, hj, old, eq⟩ := occurrence.mp found
      exact distinct_of_lt hj (by omega : j < i) (eq.trans atP.symm)
    · exact gcd_large pp.one_lt pp.pos dvd_rfl (by
        rw [second_value, show k+2+2 = s by omega]
        exact h.2.1)
    · have ok := (chosen (k+1)).2.2.2
      rw [head_value, show k+1+3 = s by omega] at ok
      rw [head_value]
      simpa only [Nat.add_assoc] using ok.symm.of_dvd_left h.2.1
  have le := chosen_le pGood
  have xEq : k+2+4 = s+2 := by omega
  rw [xEq] at le
  have lt : value (s+2) < p := by
    refine lt_of_le_of_ne le ?_
    intro eq
    exact distinct_of_lt (by omega : 1 ≤ s+2) late (eq.trans atP.symm)
  have xgood := chosen (k+2)
  have g : 1 < Nat.gcd (value (s+2)) (p*q) := by
    have he := xgood.2.2.1
    rwa [xEq, second_value, show k+2+2 = s by omega, v] at he
  obtain ⟨d, dp, dg⟩ := Nat.exists_prime_and_dvd (ne_of_gt g)
  have dx : d ∣ value (s+2) := dg.trans (Nat.gcd_dvd_left _ _)
  have dxPos : 0 < value (s+2) := (odd_term (by omega : 1 ≤ s+2)).pos
  have qx : q ∣ value (s+2) := by
    rcases dp.dvd_mul.mp (dg.trans (Nat.gcd_dvd_right _ _)) with dl | dr
    · have eq := (pp.eq_one_or_self_of_dvd d dl).resolve_left dp.ne_one
      exact False.elim (lt.not_ge (Nat.le_of_dvd dxPos (eq ▸ dx)))
    · have eq := (qp.eq_one_or_self_of_dvd d dr).resolve_left dp.ne_one
      exact eq ▸ dx
  have xP : Nat.Coprime (value (s+2)) (value (s+1)) := by
    have e := xgood.2.2.2
    rwa [xEq, head_value, show k+2+3 = s+1 by omega] at e
  refine ⟨lt,qx,?_,xP⟩
  intro cop
  have earlier : value (s+2) ∈ candidate (terms k) := by
    refine ⟨odd_term (by omega), ?_, ?_, ?_⟩
    · intro hit
      obtain ⟨j,hj, old, eq⟩ := occurrence.mp hit
      exact distinct_of_lt hj (by omega : j < s+2) eq
    · apply gcd_large qp.one_lt dxPos qx
      rwa [second_value, show k+2=s-2 by omega]
    · rwa [head_value, show k+3=s-1 by omega]
  have z := chosen_le earlier
  rw [← hs, v] at z
  exact lt.not_ge ((Nat.le_mul_of_pos_right _ qp.pos).trans z)

/-! Sloane's first-multiple properties follow from the least admissible choice.
An inversion requires a smaller unused multiple of the partner prime to be
admissible two steps later and blocked by the earlier intervening term.
These are the remaining cases according to whether the partner is three. -/

def H1 : Prop :=
  ∀ p s : ℕ, p.Prime → 5 < p → FirstMultiple p s → value s = p*3 →
    3 ∣ value (s-2) → ¬Blocked p s 3

def H2 : Prop :=
  ∀ p s q : ℕ, p.Prime → 5 < p → FirstMultiple p s → q.Prime → 5 ≤ q →
    value s = p*q → q ∣ value (s-2) → ¬Blocked p s q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251413.main := by
  intro h1 h2 i j hi hj
  rw [eq_value hi, eq_value hj]
  intro pp rp gt order
  let p := value i
  let r := value j
  change p.Prime at pp
  change r.Prime at rp
  change 2 < p at gt
  change p < r at order
  by_cases small : p ≤ 5
  · have notFour : p ≠ 4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ pp)
    have pCase : p = 3 ∨ p = 5 := by omega
    have iCase : (p = 3 → i = 2) ∧ (p = 5 → i = 3) := by
      refine ⟨fun eq => ?_, fun eq => ?_⟩
      · by_contra different
        rcases lt_or_gt_of_ne different with lt | lt
        · exact distinct_of_lt hi lt eq
        · exact distinct_of_lt (by decide : 1 ≤ 2) lt eq.symm
      · by_contra different
        rcases lt_or_gt_of_ne different with lt | lt
        · exact distinct_of_lt hi lt eq
        · exact distinct_of_lt (by decide : 1 ≤ 3) lt eq.symm
    by_contra! other
    rcases pCase with eq | eq
    · have ie := iCase.1 eq
      have j2 : j ≤ 2 := by omega
      have smallR : r ≤ 3 := by
        change value j ≤ 3
        interval_cases j <;> decide
      omega
    · have ie := iCase.2 eq
      have j3 : j ≤ 3 := by omega
      have smallR : r ≤ 5 := by
        change value j ≤ 5
        interval_cases j <;> decide
      omega
  · have pgt : 5 < p := by omega
    obtain ⟨s, si, fs⟩ := first_exists hi (dvd_rfl : p ∣ value i)
    obtain ⟨t, tj, ft⟩ := first_exists hj (dvd_rfl : r ∣ value j)
    have st := first_order pp rp pgt order fs ft
    obtain ⟨u, up, _, _, vt⟩ := first_product rp (pgt.trans order) ft
    have tj' : t < j := by
      by_contra! no
      have eq : t = j := by omega
      have impossible : r < r*u := by
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left up.one_lt rp.pos
      have eqn : r = r*u := by rw [← vt, eq]
      exact (ne_of_lt impossible) eqn
    obtain ⟨q, qp, qOdd, qprev, vs⟩ := first_product pp pgt fs
    have no : ¬Blocked p s q := by
      by_cases three : q = 3
      · subst q
        exact h1 p s pp pgt fs vs qprev
      · have five : 5 ≤ q := by obtain ⟨k, hk⟩ := qOdd; have := qp.two_le; omega
        exact h2 p s q pp pgt fs qp five vs qprev
    have soon : i ≤ s+2 := by
      by_contra! late
      exact no (delayed pp qp pgt fs vs qprev rfl late)
    have ij : i ≤ j := by omega
    refine lt_of_le_of_ne ij ?_
    intro eq
    subst j
    exact (lt_irrefl (value i)) order


/-- A certificate at d is a finite tree. Each internal node looks back at
one earlier large greedy choice, then branches over prime factors of the
preceding term. At every branch the forced divisor strictly increases. -/
inductive Cover (p s : ℕ) : ℕ → Prop where
 | large {d} : p ≤ d → Cover p s d
 | step {d k} :
    k+4 ≤ s → p ≤ value (k+4) →
    1 < Nat.gcd d (value (k+2)) → Nat.Coprime d (value (k+3)) →
    (∀ r : ℕ, r.Prime → r ∣ value (k+3) → Cover p s (d*r)) →
    Cover p s d

/-- If a later, smaller term has a factor in common with the source of
a greedy step, an intervening factor must have excluded it. -/
theorem forced {i k : ℕ} (hi : k+4 < i) (small : value i < value (k+4))
    (common : 1 < Nat.gcd (value i) (value (k+2))) :
    ∃ r : ℕ, r.Prime ∧ r ∣ value i ∧ r ∣ value (k+3) := by
  have bad : Nat.gcd (value i) (value (k+3)) ≠ 1 := by
    intro cop
    apply small.not_ge
    apply chosen_le
    refine ⟨odd_term (by omega), ?_, by rwa [second_value], ?_⟩
    · intro prev
      obtain ⟨j,hj,hlt,e⟩ := occurrence.mp prev
      exact distinct_of_lt hj (by omega : j < i) e
    · rwa [head_value]
  obtain ⟨r,pr,hr⟩ := Nat.exists_prime_and_dvd bad
  exact ⟨r,pr,hr.trans (Nat.gcd_dvd_left _ _),hr.trans (Nat.gcd_dvd_right _ _)⟩

theorem Cover.sound {p s d : ℕ} (c : Cover p s d) {i : ℕ}
    (later : s < i) (div : d ∣ value i) : p ≤ value i := by
  have pos := (odd_term (by omega : 1 ≤ i)).pos
  induction c with
  | large h => exact h.trans (Nat.le_of_dvd pos div)
  | @step d k hk big shares cop _ ih =>
    by_contra! small
    have common := gcd_large shares pos ((Nat.gcd_dvd_left _ _).trans div)
      (Nat.gcd_dvd_right _ _)
    obtain ⟨r,pr,dr,dy⟩ := forced (hk.trans_lt later) (small.trans_le big) common
    exact small.not_ge (ih r pr dy ((cop.of_dvd_right dy).mul_dvd_of_dvd_of_dvd div dr))

def PrefixTest : Prop :=
  ∀ p s q : ℕ, p.Prime → 5 < p → FirstMultiple p s → q.Prime →
    value s = p*q → q ∣ value (s-2) → Cover p s q

theorem by_prefix (test : PrefixTest) : type_of% @OMA.S_oeis_a251413.main := by
  apply main
  · intro p s pp big h v dv blocked
    exact blocked.1.not_ge ((test p s 3 pp big h (by decide) v dv).sound
      (by omega : s < s+2) blocked.2.1)
  · intro p s q pp big h qp _ v dv blocked
    exact blocked.1.not_ge ((test p s q pp big h qp v dv).sound
      (by omega : s < s+2) blocked.2.1)
#print axioms Cover.sound
#print axioms by_prefix

/-- A single consecutive stretch of choices can replace the entire tree.
h records the product of the terms retained, b a lower bound for the
divisor accumulated so far. No factorization of a hypothetical inversion
is needed to specify this witness. -/
inductive Window (p s : ℕ) : ℕ → ℕ → ℕ → Prop where
 | done {k h b} : p ≤ b → Window p s k h b
 | skip {k h b} : k+4 ≤ s → p ≤ value (k+4) →
     Window p s (k+1) h b → Window p s k h b
 | take {k h b} : k+4 ≤ s → p ≤ value (k+4) →
     Nat.Coprime h (value (k+3)) →
     Window p s (k+1) (h * value (k+3)) (b * (value (k+3)).minFac) →
     Window p s k h b

theorem Window.sound {p s k h b : ℕ} (w : Window p s k h b)
    {i : ℕ} (later : s < i)
    (shares : 1 < Nat.gcd (value i) (value (k+2))) {d : ℕ}
    (div : d ∣ value i) (tracking : d ∣ h) (lower : b ≤ d) :
    p ≤ value i := by
  by_contra! small
  induction w generalizing d with
  | done ok =>
    exact small.not_ge (ok.trans (lower.trans (Nat.le_of_dvd
      (odd_term (by omega : 1 ≤ i)).pos div)))
  | @skip k h b hk big _ ih =>
    obtain ⟨r,pr,dr,dy⟩ := forced (hk.trans_lt later) (small.trans_le big) shares
    exact ih (gcd_large pr.one_lt (odd_term (by omega : 1 ≤ i)).pos dr dy) div tracking lower
  | @take k h b hk big cop _ ih =>
    obtain ⟨r,pr,dr,dy⟩ := forced (hk.trans_lt later) (small.trans_le big) shares
    have avoid := (cop.of_dvd_left tracking).of_dvd_right dy
    exact ih (gcd_large pr.one_lt (odd_term (by omega : 1 ≤ i)).pos dr dy)
      (avoid.mul_dvd_of_dvd_of_dvd div dr) (Nat.mul_dvd_mul tracking dy)
      (Nat.mul_le_mul lower (Nat.minFac_le_of_dvd pr.two_le dy))

def Stretch (p s q : ℕ) : Prop :=
  ∃ k, q ∣ value (k+2) ∧ Window p s k q q

theorem no_delay {p s q : ℕ} (qp : q.Prime) (w : Stretch p s q)
    {i : ℕ} (later : s < i) (div : q ∣ value i) : p ≤ value i := by
  obtain ⟨k, dk, cert⟩ := w
  exact cert.sound later (gcd_large qp.one_lt (odd_term (by omega : 1 ≤ i)).pos div dk)
    div dvd_rfl le_rfl

def WindowTest : Prop :=
  ∀ p s q : ℕ, p.Prime → 5 < p → FirstMultiple p s → q.Prime →
    value s = p*q → q ∣ value (s-2) → Stretch p s q

theorem by_windows (test : WindowTest) : type_of% @OMA.S_oeis_a251413.main := by
  apply main
  · intro p s pp big h v dv blocked
    exact blocked.1.not_ge (no_delay (by decide : Nat.Prime 3)
      (test p s 3 pp big h (by decide) v dv) (by omega : s < s+2) blocked.2.1)
  · intro p s q pp big h qp _ v dv blocked
    exact blocked.1.not_ge (no_delay qp (test p s q pp big h qp v dv)
      (by omega : s < s+2) blocked.2.1)

#print axioms Window.sound
#print axioms no_delay
#print axioms by_windows

/-- A partner q necessarily supplies an earlier large choice, without
any distributional hypothesis on the sequence. -/
theorem power_between {p q : ℕ} (pgt : 5 < p) (qp : q.Prime) :
    ∃ n, p ≤ q^n ∧ q^n < p*q := by
  have ex : ∃ n : ℕ, p ≤ q^n :=
    ⟨p, Nat.le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left qp.two_le p)⟩
  obtain ⟨n,hn⟩ : ∃ n, Nat.find ex = n+1 := by
    have hf := Nat.find_spec ex
    cases e : Nat.find ex with
    | zero => rw [e,pow_zero] at hf; omega
    | succ n => exact ⟨n,rfl⟩
  have h := Nat.find_spec ex
  rw [hn] at h
  refine ⟨n+1,h,?_⟩
  rw [pow_succ]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_not_ge (Nat.find_min ex (by omega : n < Nat.find ex))) qp.pos

theorem earlier_power {p s q n : ℕ} (pgt : 5 < p) (qp : q.Prime)
    (h : FirstMultiple p s) (v : value s = p*q)
    (prev : q ∣ value (s-2)) (big : p ≤ q^n) (small : q^n < p*q) :
    ∃ k, k+4 < s ∧ value (k+4) = q^n ∧ q ∣ value (k+2) := by
  let t := s-4
  have ht : s = t+4 := by have := first_large pgt h; dsimp [t]; omega
  have qc : Nat.Coprime q ((terms t).headD 0) :=
    (chosen t).2.2.2.of_dvd_left (by rw [← ht,v]; exact dvd_mul_left _ _)
  have nz : n ≠ 0 := by intro e; rw [e,pow_zero] at big; omega
  have present : q^n ∈ terms t := by
    by_contra new
    have oq : Odd q := odd_prime_divisor qp (odd_term h.1) (by rw [v]; exact dvd_mul_left _ _)
    have dv : q ∣ q^n := by
      cases n with
      | zero => contradiction
      | succ n => rw [pow_succ]; exact dvd_mul_left _ _
    have ok : q^n ∈ candidate (terms t) := by
      refine ⟨oq.pow, new, gcd_large qp.one_lt (by omega) dv ?_, qc.pow_left n⟩
      rwa [second_value, show t+2=s-2 by omega]
    have le := chosen_le ok
    rw [← ht,v] at le
    exact small.not_ge le
  obtain ⟨j,hj,hbefore,eq⟩ := occurrence.mp present
  have hj4 : 4 ≤ j := by
    by_contra! early
    have hlow : value j ≤ 5 := by interval_cases j <;> decide
    omega
  let k := j-4
  have jk : j = k+4 := by dsimp [k]; omega
  rw [jk] at eq
  obtain ⟨d,dp,dg⟩ := Nat.exists_prime_and_dvd (ne_of_gt (chosen k).2.2.1)
  have dd : d ∣ value (k+4) := dg.trans (Nat.gcd_dvd_left _ _)
  rw [eq] at dd
  have same := (qp.eq_one_or_self_of_dvd _ (dp.dvd_of_dvd_pow dd)).resolve_left dp.ne_one
  refine ⟨k,by omega,eq,?_⟩
  simpa only [second_value,same] using dg.trans (Nat.gcd_dvd_right _ _)

/-- A late small multiple has to meet two *different positions*.
The two prime witnesses are allowed to coincide. -/
theorem double_obstruction {p s q i : ℕ} (pgt : 5 < p) (qp : q.Prime)
    (h : FirstMultiple p s) (v : value s = p*q) (prev : q ∣ value (s-2))
    (late : s < i) (dv : q ∣ value i) (small : value i < p) :
    ∃ k n r u, k+4 < s ∧ value (k+4) = q^n ∧ p ≤ q^n ∧
      Nat.Prime r ∧ r ∣ value (k+3) ∧ r ∣ value i ∧
      Nat.Prime u ∧ u ∣ value (s-1) ∧ u ∣ value i ∧
      (r = u ∨ q*r*u < p) := by
  have pos := (odd_term (by omega : 1 ≤ i)).pos
  obtain ⟨n,big,low⟩ := power_between pgt qp
  obtain ⟨k,hk,eq,dx⟩ := earlier_power pgt qp h v prev big low
  obtain ⟨r,pr,ri,ry⟩ := forced (hk.trans late) (by omega) (gcd_large qp.one_lt pos dv dx)
  let t := s-4
  have ht : s = t+4 := by have := first_large pgt h; dsimp [t]; omega
  have qb : p ≤ value (t+4) := by rw [← ht,v]; exact Nat.le_mul_of_pos_right _ qp.pos
  obtain ⟨u,pu,ui,uy⟩ := forced (by omega : t+4 < i) (small.trans_le qb)
    (gcd_large qp.one_lt pos dv (by rwa [show t+2=s-2 by omega]))
  refine ⟨k,n,r,u,hk,eq,big,pr,ry,ri,pu,by rwa [show s-1=t+3 by omega],ui,?_⟩
  by_cases same : r = u
  · exact Or.inl same
  right
  have qr : Nat.Coprime q r := by
    have a := (chosen k).2.2.2
    rw [head_value,eq] at a
    have nz : n ≠ 0 := by intro e; rw [e,pow_zero] at big; omega
    have d : q ∣ q^n := by
      cases n with
      | zero => contradiction
      | succ n => rw [pow_succ]; exact dvd_mul_left _ _
    exact (a.of_dvd_left d).of_dvd_right ry
  have qu : Nat.Coprime q u := by
    have a := (chosen t).2.2.2
    rw [head_value,← ht,v] at a
    exact (a.of_dvd_left (dvd_mul_left q p)).of_dvd_right uy
  have ru : Nat.Coprime r u := pr.coprime_iff_not_dvd.mpr (fun e =>
    same ((pu.eq_one_or_self_of_dvd _ e).resolve_left pr.ne_one))
  exact (Nat.le_of_dvd pos ((qu.mul_left ru).mul_dvd_of_dvd_of_dvd
    (qr.mul_dvd_of_dvd_of_dvd dv ri) ui)).trans_lt small
#print axioms earlier_power
#print axioms double_obstruction

/-- Check a proposed prefix by testing precisely the smaller candidates. -/
def fits (l : List ℕ) (m : ℕ) : Bool :=
  m%2 == 1 && 1 < Nat.gcd m (l.getD 1 0) && Nat.gcd m (l.headD 0) == 1 &&
  !(l.contains m)

theorem fits_iff {l : List ℕ} {m : ℕ} : fits l m = true ↔ m ∈ candidate l := by
  simp [fits, candidate, Nat.odd_iff, Nat.Coprime, and_left_comm, and_comm]

def checkStep (l : List ℕ) (m : ℕ) : Bool :=
  fits l m && (List.range m).all (fun r => !(fits l r))

theorem checkStep_ok {l : List ℕ} {m : ℕ} (ok : checkStep l m = true) :
    next l = m := by
  obtain ⟨hm,sm⟩ := Bool.and_eq_true_iff.mp ok
  have mem := fits_iff.mp hm
  change sInf (candidate l) = m
  refine le_antisymm (Nat.sInf_le mem) (le_of_not_gt ?_)
  intro lt
  have no := List.all_eq_true.mp sm _ (List.mem_range.mpr lt)
  have yes := fits_iff.mpr (Nat.sInf_mem (show (candidate l).Nonempty from ⟨m,mem⟩))
  simp [yes] at no

def replay (l : List ℕ) : List ℕ → Bool
 | [] => true
 | m :: ms => checkStep l m && replay (m::l) ms

noncomputable def evolve (l : List ℕ) : ℕ → List ℕ
 | 0 => l
 | k+1 => next (evolve l k) :: evolve l k

theorem evolve_shift (l : List ℕ) (n : ℕ) :
    evolve l (n+1) = evolve (next l :: l) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve, ih, ← evolve]

theorem replay_ok {l xs : List ℕ} (ok : replay l xs = true) :
    evolve l xs.length = xs.reverse ++ l := by
  induction xs generalizing l with
  | nil => rfl
  | cons m ms ih =>
    rw [replay, Bool.and_eq_true_iff] at ok
    rw [List.length_cons, evolve_shift, checkStep_ok ok.1, ih ok.2]
    simp

theorem from_three (n : ℕ) : terms n = evolve [5,3,1] n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms, ih, ← evolve]

def before12 : List ℕ := [33,35,11,7,55,21,25,9,5,3,1]

theorem one_change :
    terms 8 = before12 ∧ next before12 = 49 ∧ 125 ∈ candidate before12 ∧
    evolve (125::before12) 14 =
      [17,19,119,57,77,39,49,45,91,15,13,51,65,27,125] ++ before12 := by
  have e := replay_ok (l := [5,3,1]) (xs := [9,25,21,55,7,11,35,33]) (by decide +kernel)
  refine ⟨(from_three 8).trans e,checkStep_ok (by decide +kernel),
    fits_iff.mp (by decide +kernel),?_⟩
  exact replay_ok (l := 125::before12) (xs := [27,65,51,13,15,91,45,49,39,77,57,119,19,17])
    (by decide +kernel)

#print axioms one_change
def sample : List ℕ := [1, 3, 5, 9, 25, 21, 55, 7, 11, 35, 33, 49, 15, 77, 27, 91, 45, 13, 51, 65, 17, 39, 85, 57, 115, 19, 23, 95, 69, 125, 63, 145, 81, 29, 75, 203, 93, 119, 31, 105, 341, 87, 121, 111, 143, 37, 99, 185, 117, 155, 123, 175, 41, 133, 205, 147, 215, 141, 43, 47, 129, 235, 153, 245, 159, 161, 53, 189, 265, 171, 275, 177, 187, 59, 165, 413, 135, 217, 183, 259, 61, 231, 305, 201, 295, 67, 195, 469, 169, 287, 221, 301, 247, 315, 209, 207, 319, 213, 253, 71, 297, 355, 219, 325, 73, 225, 511, 237, 329, 79, 273, 395, 243, 335, 249, 365, 83, 255, 581, 261, 343, 267, 371, 89, 357, 445, 279, 385, 291, 407, 97] 
def more : List ℕ := [9, 25, 21, 55, 7, 11, 35, 33, 49, 15, 77, 27, 91, 45, 13, 51, 65, 17, 39, 85, 57, 115, 19, 23, 95, 69, 125, 63, 145, 81, 29, 75, 203, 93, 119, 31, 105, 341, 87, 121, 111, 143, 37, 99, 185, 117, 155, 123, 175, 41, 133, 205, 147, 215, 141, 43, 47, 129, 235, 153, 245, 159, 161, 53, 189, 265, 171, 275, 177, 187, 59, 165, 413, 135, 217, 183, 259, 61, 231, 305, 201, 295, 67, 195, 469, 169, 287, 221, 301, 247, 315, 209, 207, 319, 213, 253, 71, 297, 355, 219, 325, 73, 225, 511, 237, 329, 79, 273, 395, 243, 335, 249, 365, 83, 255, 581, 261, 343, 267, 371, 89, 357, 445, 279, 385, 291, 407, 97]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem sample_eq : (terms 128).reverse = sample := by
  have e := replay_ok (l := [5,3,1]) (xs := more) (by decide +kernel)
  rw [from_three]
  exact (congrArg List.reverse e).trans (by rfl)

def idx (p : ℕ) : ℕ := sample.idxOf p
set_option maxHeartbeats 2000000 in
theorem prefix_bounds (p : Fin 98) (hp : p.val.Prime) (gt : 2 < p.val) :
    idx p < 131 ∧ sample.getD (idx p) 0 = p.val ∧
    ∀ j : Fin 131, j.val < idx p → (sample.getD j.val 0).Prime →
      sample.getD j.val 0 ≤ p.val := by
  revert gt hp p
  decide +kernel

theorem through97 (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (pp : (a i).Prime)
    (rp : (a j).Prime) (gt : 2 < a i) (lt : a i < a j) (cap : a i ≤ 97) : i < j := by
  rw [eq_value hi] at pp gt lt cap
  rw [eq_value hj] at rp lt
  obtain ⟨small, lookup, earlier⟩ := prefix_bounds ⟨value i,by omega⟩ pp gt
  change idx (value i) < 131 at small
  change sample.getD (idx (value i)) 0 = value i at lookup
  rw [← sample_eq, reverse_value _ _ small] at lookup
  have pos : i = idx (value i)+1 := by
    rcases lt_trichotomy i (idx (value i)+1) with h|h|h
    · exact False.elim (distinct_of_lt hi h lookup.symm)
    · exact h
    · exact False.elim (distinct_of_lt (by omega) h lookup)
  by_contra! le
  have ne : j ≠ i := by rintro rfl; exact (lt_irrefl _) lt
  have e : sample.getD (j-1) 0 = value j := by
    rw [← sample_eq, reverse_value _ _ (by omega),Nat.sub_add_cancel hj]
  have f := earlier ⟨j-1,by omega⟩ (by change j-1 < idx (value i); omega)
  change (sample.getD (j-1) 0).Prime → sample.getD (j-1) 0 ≤ value i at f
  rw [e] at f
  exact lt.not_ge (f rp)
#print axioms through97
end LDJAI.Odd
