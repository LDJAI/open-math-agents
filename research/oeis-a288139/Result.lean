import OMAReductions.R_oeis_a288139_R1

/-!
# A288139. A binary synchronization criterion for the greedy sequence
Original problem by Rémy Sigrist (OEIS, 2017). Statement by Sudharsan Rajendiran.
Research by LDJAI with OpenAI Codex, 2026-12-12 UTC.
Uses the reduction by zangetsu787. The head identity follows xor2k's H1 proof.
Related omission arguments by caochengQwQ are discussed in README.md.
This file proves a criterion, leaving the modular hitting condition open.
-/
namespace Sigrist
open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1

def Hit (x : ℕ) := ∃ n : ℕ, 1 ≤ n ∧ a n = x

lemma head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  have hk : k < (terms k).length := by simp [terms_length]
  rw [a, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, List.getD_reverse k hk,
    terms_length, Nat.add_sub_cancel, Nat.sub_self, List.headD_eq_getD]

lemma used {x k : ℕ} (h : x ∈ terms k) : Hit x := by
  induction k with
  | zero =>
    have hx : x = 1 := by simpa [terms] using h
    exact ⟨1, by decide, hx.symm⟩
  | succ k ih =>
    rcases List.mem_cons.mp (show x ∈ next (terms k) :: terms k by simpa [terms] using h) with e | e
    · exact ⟨k+1+1, by omega, by rw [head, terms, List.headD_cons, e]⟩
    · exact ih e

lemma force {x y : ℕ} (hx : Hit x) (hy : 0 < y) (hw : wt (x+y) ≤ 4)
    (gap : ∀ z, 0 < z → z < y → 4 < wt (x+z)) : Hit y := by
  obtain ⟨n,hn,he⟩ := hx
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rw [head] at he
  by_cases h : y ∈ terms k
  · exact used h
  let A := {u : ℕ | 0 < u ∧ u ∉ terms k ∧ wt ((terms k).headD 0 + u) ≤ 4}
  have ha : y ∈ A := ⟨hy,h,by rw [he]; exact hw⟩
  have hb : next (terms k) ∈ A := Nat.sInf_mem ⟨y, ha⟩
  have hl : next (terms k) ≤ y := Nat.sInf_le ha
  refine ⟨k+1+1, by omega, ?_⟩
  rw [head, terms, List.headD_cons]
  exact le_antisymm hl (le_of_not_gt fun hh => (gap _ hb.1 hh).not_ge (by rw [← he]; exact hb.2.2))

lemma bit (n b : ℕ) (hb : b < 2) : wt (2*n+b) = wt n + b := by
  by_cases h : 2*n+b = 0
  · have : n = 0 := by omega
    have : b = 0 := by omega
    simp_all
  rw [wt, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, List.sum_cons]
  rw [show (2*n+b)%2 = b by omega, show (2*n+b)/2 = n by omega, add_comm]
  rfl

lemma merge (p k v : ℕ) (hv : v < 2^k) : wt (p*2^k+v) = wt p + wt v := by
  induction k generalizing v with
  | zero => simp [show v = 0 by simpa using hv,wt]
  | succ k ih =>
    rw [pow_succ] at hv ⊢
    have e : p*(2^k*2)+v = 2*(p*2^k+v/2)+v%2 := by
      rw [mul_add, add_assoc, show 2*(p*2^k) = p*(2^k*2) by ring]; omega
    rw [e, bit _ _ (by omega), ih _ (by omega), add_assoc, ← bit (v/2) (v%2) (by omega),
      show 2*(v/2)+v%2 = v by omega]

lemma wtpos {n : ℕ} (h : 0 < n) : 0 < wt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := bit (n/2) (n%2) (by omega)
    rw [show 2*(n/2)+n%2 = n by omega] at e
    by_cases hn : n = 1
    · omega
    have := ih (n/2) (by omega) (by omega)
    omega

lemma carry (n : ℕ) : wt (n+1) ≤ wt n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := bit (n/2) (n%2) (by omega)
    rw [show 2*(n/2)+n%2 = n by omega] at e
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have t := bit (n/2) 1 (by decide)
      rw [show 2*(n/2)+1 = n+1 by omega] at t
      omega
    · have t := bit (n/2+1) 0 (by decide)
      rw [show 2*(n/2+1)+0 = n+1 by omega] at t
      have := ih (n/2) (by omega)
      omega

lemma flip {p k x : ℕ} (hp : wt p = 3) (hx : 0 < x) (hl : x < 2^k)
    (h : Hit ((2*p+1)*2^k+x)) : Hit (2^k-x) := by
  apply force h (by omega)
  · rw [add_assoc, Nat.add_sub_of_le hl.le, ← add_one_mul,
        show 2*p+1+1 = 2*(p+1)+0 by ring, ← Nat.add_zero ((2*(p+1)+0)*2^k),
        merge _ _ _ (by positivity), bit _ _ (by decide)]
    have := carry p
    simp only [show wt 0 = 0 by rfl]
    omega
  · intro z hz hzx
    rw [add_assoc, merge _ _ _ (by omega), bit _ _ (by decide)]
    have := wtpos (show 0 < x+z by omega)
    omega

def State (m k x c : ℕ) : Prop :=
  ∀ p, wt p = c → Hit (p*2^k+x) → Hit m

lemma low {m k x c : ℕ} (h : State m k x c) : State m (k+1) x c := by
  intro p hp he
  apply h (2*p+0) (by rw [bit _ _ (by decide), hp, Nat.add_zero])
  rwa [show (2*p+0)*2^k+x = p*2^(k+1)+x by ring]

lemma high {m k x c : ℕ} (h : State m k x (c+1)) :
    State m (k+1) (2^k+x) c := by
  intro p hp he
  apply h (2*p+1) (by rw [bit _ _ (by decide), hp])
  rwa [show (2*p+1)*2^k+x = p*2^(k+1)+(2^k+x) by ring]

lemma reset {m k x : ℕ} (hx : 0 < x) (hl : x < 2^k) (h : Hit (2^k-x) → Hit m) :
    State m (k+1) (2^k+x) 3 := by
  intro p hp he
  apply h
  apply flip hp hx hl
  rwa [show (2*p+1)*2^k+x = p*2^(k+1)+(2^k+x) by ring]

lemma block {m k x : ℕ} (hx : 0 < x) (hl : x < 2^k) (h : Hit x → Hit m) :
    ∀ c, c ≤ 3 → State m (k+4) (2^(k+4)-x) c := by
  have aux (j : ℕ) (hj : k ≤ j) : State m (j+1) (2^(j+1)-x) 3 := by
    have lt := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    rw [show 2^(j+1)-x = 2^j+(2^j-x) by rw [pow_succ]; omega]
    apply reset (by omega) (by omega)
    rwa [Nat.sub_sub_self lt.le]
  have step (j c : ℕ) (hj : k ≤ j) (hh : State m j (2^j-x) (c+1)) :
      State m (j+1) (2^(j+1)-x) c := by
    have lt := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    rw [show 2^(j+1)-x = 2^j+(2^j-x) by rw [pow_succ]; omega]
    exact high hh
  intro c hc
  interval_cases c
  · exact step (k+3) 0 (by omega) (step (k+2) 1 (by omega) (step (k+1) 2 (by omega) (aux k le_rfl)))
  · exact step (k+3) 1 (by omega) (step (k+2) 2 (by omega) (aux (k+1) (by omega)))
  · exact step (k+3) 2 (by omega) (aux (k+2) (by omega))
  · exact aux (k+3) (by omega)

def Locked (m k x : ℕ) : Prop :=
  0 < x ∧ x < 2^k ∧ (∀ c, c ≤ 3 → State m k x c) ∧
    (∀ c, c ≤ 3 → State m k (2^k-x) c)

lemma extend {m k x : ℕ} (h : Locked m k x) : Locked m (k+1) x := by
  obtain ⟨hx,hl,A,B⟩ := h
  refine ⟨hx, by rw [pow_succ]; omega, fun c hc => low (A c hc), ?_⟩
  intro c hc
  rw [show 2^(k+1)-x = 2^k+(2^k-x) by rw [pow_succ]; omega]
  by_cases h3 : c = 3
  · subst c
    apply reset (by omega) (by omega)
    rw [Nat.sub_sub_self hl.le]
    intro hh
    exact A 0 (by decide) 0 rfl (by simpa)
  · exact high (B _ (by omega))

lemma mirror {m k x : ℕ} (h : Locked m k x) : Locked m k (2^k-x) := by
  obtain ⟨hx,hl,A,B⟩ := h
  exact ⟨by omega,by omega,B,by rwa [Nat.sub_sub_self hl.le]⟩

lemma upper {m k x : ℕ} (h : Locked m k x) : Locked m (k+1) (2^k+x) := by
  have e := mirror (extend (mirror h))
  have := h.2.1
  rwa [show 2^(k+1)-(2^k-x) = 2^k+x by rw [pow_succ]; omega] at e

lemma allPrefixes {m k x : ℕ} (h : Locked m k x) (p : ℕ) :
    Hit (p*2^k+x) → Hit m := by
  induction p using Nat.strong_induction_on generalizing k x with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact h.2.2.1 0 (by decide) 0 rfl
    have lt : p/2 < p := by omega
    rcases Nat.mod_two_eq_zero_or_one p with e | e
    · rw [show p*2^k+x = p/2*2^(k+1)+x by
            calc
              _ = (2*(p/2))*2^k+x := by nth_rw 1 [show p = 2*(p/2) by omega]
              _ = _ := by ring]
      exact ih _ lt (extend h)
    · rw [show p*2^k+x = p/2*2^(k+1)+(2^k+x) by
            calc
              _ = (2*(p/2)+1)*2^k+x := by nth_rw 1 [show p = 2*(p/2)+1 by omega]
              _ = _ := by ring]
      exact ih _ lt (upper h)

theorem lock {m k : ℕ} (hm : 0 < m) (hl : m < 2^k) :
    Locked m (k+8) (240*2^k+m) := by
  have A := block hm hl (fun h => h)
  have B : Hit (2^(k+4)-m) → Hit m := by
    simpa using A 0 (by decide) 0 rfl
  have h4 : 2^(k+4) = 16*2^k := by ring
  have h8 : 2^(k+8) = 256*2^k := by ring
  have C := block (show 0 < 2^(k+4)-m by omega) (show 2^(k+4)-m < 2^(k+4) by omega) B
  rw [show 2^(k+4+4)-(2^(k+4)-m) = 240*2^k+m by change 2^(k+8)-_ = _; omega] at C
  refine ⟨by omega,by omega,C,?_⟩
  rw [show 2^(k+8)-(240*2^k+m) = 2^(k+4)-m by omega]
  exact fun c hc => low (low (low (low (A c hc))))

theorem forcedResidue {m k : ℕ} (hm : 0 < m) (hl : m < 2^k) (p : ℕ) :
    Hit (p*2^(k+8)+(240*2^k+m)) → Hit m :=
  allPrefixes (lock hm hl) p

theorem criterion :
    (∀ m : ℕ, 0 < m → Hit m) ↔
    (∀ k r : ℕ, 0 < r → r < 2^k → ∃ p : ℕ, Hit (p*2^k+r)) := by
  constructor
  · exact fun H k r hr _ => ⟨0,H _ (by omega)⟩
  · intro H m hm
    have hl := Nat.lt_two_pow_self (n := m)
    have h := lock hm hl
    obtain ⟨p,hp⟩ := H _ _ h.1 h.2.1
    exact forcedResidue hm hl p hp


lemma fresh (l : List ℕ) : next l ∉ l := by
  let A := {u : ℕ | 0 < u ∧ u ∉ l ∧ wt (l.headD 0 + u) ≤ 4}
  have hp : 0 < sInf A := next_pos l
  exact (Nat.sInf_mem (Nat.nonempty_of_pos_sInf hp)).2.1

lemma inj (i j : ℕ) (h : a (i+1) = a (j+1)) : i = j := by
  have before {s t : ℕ} (hst : s < t) : a (s+1) ≠ a (t+1) := by
    obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1, by omega⟩
    have mem (v : ℕ) (hv : s ≤ v) : a (s+1) ∈ terms v := by
      rw [head]
      induction v, hv using Nat.le_induction with
      | base => cases s <;> simp [terms]
      | succ v _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih
    intro e
    have hm := mem u (by omega)
    rw [e, head (u+1), terms, List.headD_cons] at hm
    exact fresh _ hm
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (before h' h).elim
  · exact h'
  · exact (before h' h.symm).elim

lemma preempt {x y : ℕ} (hx : Hit x) (miss : ¬Hit (y+1))
    (hw : wt (x+(y+1)) ≤ 4) (gap : ∀ z, 0 < z → z < y → 4 < wt (x+z)) :
    ∃ n, a (n+1) = x ∧ a (n+2) = y := by
  obtain ⟨n,hn,he⟩ := hx
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  refine ⟨k,he,?_⟩
  rw [head] at he
  let A := {u : ℕ | 0 < u ∧ u ∉ terms k ∧ wt ((terms k).headD 0 + u) ≤ 4}
  have ha : y+1 ∈ A := ⟨by omega,fun h => miss (used h),by rw [he]; exact hw⟩
  have hb : next (terms k) ∈ A := Nat.sInf_mem ⟨y+1, ha⟩
  have hl : next (terms k) ≤ y+1 := Nat.sInf_le ha
  have hn : next (terms k) ≠ y+1 := by
    intro e
    apply miss
    exact ⟨k+1+1,by omega,by rw [head,terms,List.headD_cons,e]⟩
  have hg : ¬ next (terms k) < y := fun hh =>
    (gap _ hb.1 hh).not_ge (by rw [← he]; exact hb.2.2)
  rw [head (k+1),terms,List.headD_cons]
  omega

lemma pair {k y : ℕ} (hy : 0 < y) (hl : y < 2^k)
    (ha : Hit (16*2^k-y)) (hb : Hit (24*2^k-y)) : Hit (y+1) := by
  by_contra miss
  have aux (p : ℕ) (hp : wt p = 4) (hs : wt (p+1) ≤ 3)
      (h : Hit ((p+1)*2^k-y)) :
      ∃ n, a (n+1) = (p+1)*2^k-y ∧ a (n+2) = y := by
    have e : (p+1)*2^k = p*2^k+2^k := by ring
    apply preempt h miss
    · rw [show (p+1)*2^k-y+(y+1) = (p+1)*2^k+1 by omega, merge _ _ _ (by omega)]
      have : wt 1 = 1 := by decide
      omega
    · intro z hz hzy
      rw [show (p+1)*2^k-y+z = p*2^k+(2^k-y+z) by omega, merge _ _ _ (by omega),hp]
      have := wtpos (show 0 < 2^k-y+z by omega)
      omega
  obtain ⟨i,hi,ei⟩ := aux 15 (by decide) (by decide) ha
  obtain ⟨j,hj,ej⟩ := aux 23 (by decide) (by decide) hb
  have e := inj (i+1) (j+1) (ei.trans ej.symm)
  have : i = j := by omega
  subst j
  omega

def Thick (k y : ℕ) : Prop :=
  ∀ j p : ℕ, ∃ t : ℕ, Hit (t*2^(k+j)+(p*2^k+y))

lemma restrict {k y : ℕ} (h : Thick k y) (j p : ℕ) : Thick (k+j) (p*2^k+y) := by
  intro l q
  obtain ⟨t,ht⟩ := h (j+l) (q*2^j+p)
  exact ⟨t,by rw [show t*2^(k+j+l)+(q*2^(k+j)+(p*2^k+y)) =
    t*2^(k+(j+l))+((q*2^j+p)*2^k+y) by ring]; exact ht⟩

lemma large {k y : ℕ} (h : Thick k y) (j : ℕ) : Thick (k+j) y := by
  simpa using restrict h j 0

lemma copiesFinite {k y : ℕ} (h : ∀ q : ℕ, q < 8192 → ∃ t, Hit (t*2^(k+13)+(q*2^k+y))) (hy : 0 < y) (hl : y < 2^k) :
    Hit (y+1) := by
  have aux (p : ℕ) (pl : 1 ≤ p) (pu : p ≤ 24) : Hit (p*2^k-y) := by
    have hp : 2^k ≤ p*2^k := by simpa using Nat.mul_le_mul_right (2^k) pl
    have hq := Nat.mul_le_mul_right (2^k) pu
    have e : 2^(k+5) = 32*2^k := by ring
    have L := lock (show 0 < p*2^k-y by omega) (show p*2^k-y < 2^(k+5) by omega)
    obtain ⟨t,ht⟩ := h (512-p) (by omega)
    apply allPrefixes (mirror L) t
    have e' : 2^(k+5+8) = 8192*2^k := by ring
    have eq : (512-p)*2^k = 512*2^k-p*2^k := Nat.sub_mul _ _ _
    rw [show 2^(k+5+8)-(240*2^(k+5)+(p*2^k-y)) = (512-p)*2^k+y by omega]
    exact ht
  exact pair hy hl (aux 16 (by decide) (by decide)) (aux 24 (by decide) (by decide))

lemma advance {k y : ℕ} (h : Thick k y) (hy : 0 < y) : Hit (y+1) := by
  apply copiesFinite (fun q _ => large h y 13 q) hy
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma shift {k y : ℕ} (h : Thick k y) (hy : 0 < y) : Thick k (y+1) := by
  intro j p
  exact ⟨0,by simpa [add_assoc] using advance (restrict h j p) (by omega)⟩

theorem interior :
    (∀ m : ℕ, 0 < m → Hit m) ↔ ∃ k y : ℕ, 0 < y ∧ Thick k y := by
  constructor
  · intro H
    exact ⟨0,1,by decide,fun j p => ⟨0,H _ (by omega)⟩⟩
  · rintro ⟨k,y,hy,h⟩ m hm
    have tail (n : ℕ) (hn : y ≤ n) : Thick k n := by
      induction n, hn using Nat.le_induction with
      | base => exact h
      | succ n _ ih => exact shift ih (by omega)
    have hl : m < 2^m := Nat.lt_two_pow_self
    apply forcedResidue hm hl y
    have hu : y ≤ y*2^(m+8) := Nat.le_mul_of_pos_right y (by positivity)
    let v := y*2^(m+8)+(240*2^m+m)
    have hv : y < v := by dsimp [v]; omega
    have H := advance (tail (v-1) (by omega)) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ v)] at H

theorem exactCriterion :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∃ k y : ℕ, 0 < y ∧ Thick k y := by
  rw [← interior]
  constructor
  · intro H m hm
    obtain ⟨n,hn,he⟩ := @H.2.2 m hm
    exact ⟨n,hn,he⟩
  · intro H
    refine ⟨maps_to,?_,?_⟩
    case refine_2 =>
      intro m hm
      obtain ⟨n,hn,he⟩ := H m hm
      exact ⟨n,hn,he⟩
    intro i hi j hj e
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨u,rfl⟩ : ∃ u, i = u+1 := ⟨i-1, by omega⟩
    obtain ⟨v,rfl⟩ : ∃ v, j = v+1 := ⟨j-1, by omega⟩
    rw [inj u v e]

def Full (k l y : ℕ) : Prop :=
  ∀ p : ℕ, p < 2^l → ∃ t, Hit (t*2^(k+l)+(p*2^k+y))

lemma push {k l y : ℕ} (h : Full k (l+15) y) (hy : 0 < y) (hb : y ≤ 2*2^k) :
    Full k l (y+1) := by
  intro p hp
  have w : p*2^k < 2^l*2^k := Nat.mul_lt_mul_of_pos_right hp (by positivity)
  have v : 2^k ≤ 2^l*2^k := Nat.le_mul_of_pos_left _ (by positivity)
  have he : 2^(k+l+2) = 4*(2^l*2^k) := by ring
  have ht : p*2^k+y < 2^(k+l+2) := by omega
  refine ⟨0,?_⟩
  rw [zero_mul,zero_add,← add_assoc]
  apply copiesFinite _ (by omega) ht
  intro q hq
  have hr : q*4+1 ≤ 32768 := by omega
  have hmul := Nat.mul_le_mul_right (2^l) hr
  rw [add_mul,one_mul] at hmul
  have hr' : q*4*2^l+p < 2^(l+15) := by
    rw [show 2^(l+15) = 32768*2^l by ring]
    omega
  obtain ⟨t,ht'⟩ := h _ hr'
  refine ⟨t,?_⟩
  rwa [show t*2^(k+l+2+13)+(q*2^(k+l+2)+(p*2^k+y)) =
    t*2^(k+(l+15))+((q*4*2^l+p)*2^k+y) by ring]

lemma walk {k d y : ℕ} (h : Full k (15*d) y) (hy : 0 < y) (hb : y+d ≤ 2*2^k) :
    ∃ t, Hit (t*2^k+(y+d)) := by
  induction d generalizing y with
  | zero => simpa using h 0 (by decide)
  | succ d ih =>
    rw [Nat.mul_succ] at h
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (push h hy (by omega)) (by omega) (by omega)

lemma truncateFull {k l j y : ℕ} (h : Full k l y) (hle : j ≤ l) : Full k j y := by
  intro p hp
  obtain ⟨t,ht⟩ := h p (hp.trans_le (Nat.pow_le_pow_right (by decide) hle))
  refine ⟨t*2^(l-j),?_⟩
  rwa [mul_assoc, ← pow_add, show l-j+(k+j) = k+l by omega]

theorem uniformHole {m b : ℕ} (hm : 0 < m) (hl : m < 2^b) (miss : ¬Hit m)
    (k y : ℕ) (hk : b+8 ≤ k) (hy : 0 < y) (hu : y ≤ 2^k) :
    ¬ Full k (15*2^(b+8)) y := by
  intro F
  let D := 2^(b+8)
  let r := 240*2^b+m
  have hr : r < D := by dsimp [D,r]; rw [show 2^(b+8) = 256*2^b by ring]; omega
  have hD : 0 < D := by positivity
  have hB : D ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have rem := Nat.mod_lt y hD
  have dec := Nat.mod_add_div y D
  obtain ⟨d,q,hd,eq⟩ : ∃ d q : ℕ, d ≤ D ∧ y+d = q*D+r := by
    by_cases c : y%D ≤ r
    · exact ⟨r-y%D,y/D,by omega,by rw [Nat.mul_comm (y/D)]; omega⟩
    · exact ⟨D+r-y%D,y/D+1,by omega,by rw [Nat.add_mul,one_mul,Nat.mul_comm (y/D)]; omega⟩
  have G : Full k (15*d) y := truncateFull F (Nat.mul_le_mul_left 15 hd)
  obtain ⟨t,ht⟩ := walk G hy (by omega)
  apply miss
  apply forcedResidue hm hl (t*2^(k-(b+8))+q)
  rw [add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hk, add_assoc]
  rwa [eq] at ht

open Finset
open scoped Classical

noncomputable def occupied (k : ℕ) : Finset ℕ :=
  (range (2^k)).filter fun x => ∃ t, Hit (t*2^k+(x+1))

noncomputable def children (k l x : ℕ) : Finset ℕ :=
  (range (2^l)).filter fun p => ∃ t, Hit (t*2^(k+l)+(p*2^k+(x+1)))

lemma treeBound {k l : ℕ} (hole : ∀ y, 0 < y → y ≤ 2^k → ¬ Full k l y) :
    (occupied (k+l)).card ≤ (occupied k).card * (2^l-1) := by
  let f := fun x => (children k l x).image fun p => p*2^k+x
  have hs : occupied (k+l) ⊆ (occupied k).biUnion f := by
    intro n hn
    obtain ⟨hn,t,ht⟩ := mem_filter.mp hn
    have hn' := mem_range.mp hn
    have hp : n/2^k < 2^l := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add]
      exact hn'
    have hr := Nat.mod_lt n (show 0 < 2^k by positivity)
    have he : n/2^k*2^k+n%2^k = n := Nat.div_add_mod' n _
    apply mem_biUnion.mpr
    refine ⟨n%2^k,mem_filter.mpr ⟨mem_range.mpr hr, t*2^l+n/2^k, ?_⟩,?_⟩
    · rw [add_mul,mul_assoc, mul_comm (2^l) (2^k),← pow_add,add_assoc,← add_assoc _ (n%2^k) 1, he]
      exact ht
    · apply mem_image.mpr
      refine ⟨n/2^k,mem_filter.mpr ⟨mem_range.mpr hp,t,?_⟩,he⟩
      rwa [← add_assoc _ (n%2^k) 1,he]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have hx' := mem_range.mp (mem_filter.mp hx).1
  have ht : children k l x ⊂ range (2^l) := by
    refine ⟨filter_subset _ _,fun h => hole (x+1) (by omega) (by omega) ?_⟩
    intro p hp
    exact (mem_filter.mp (h (mem_range.mpr hp))).2
  have lt := card_lt_card ht
  rw [card_range] at lt
  exact card_image_le.trans (by omega)

theorem countBlocks {s l : ℕ}
    (H : ∀ k y, s ≤ k → 0 < y → y ≤ 2^k → ¬ Full k l y) (n : ℕ) :
    (occupied (s+n*l)).card ≤ 2^s * (2^l-1)^n := by
  induction n with
  | zero =>
    rw [zero_mul,add_zero,pow_zero,mul_one]
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc,pow_succ _ n,← mul_assoc]
    exact (treeBound (k := s+n*l) (l := l) (fun y => H _ y (by omega))).trans
      (Nat.mul_le_mul_right _ ih)

theorem sparse {m b : ℕ} (hm : 0 < m) (hl : m < 2^b) (miss : ¬Hit m)
    (n : ℕ) :
    (occupied (b+8+n*(15*2^(b+8)))).card ≤
      2^(b+8) * (2^(15*2^(b+8))-1)^n :=
  countBlocks (s := b+8) (l := 15*2^(b+8)) (uniformHole hm hl miss) n
end Sigrist
#print axioms Sigrist.forcedResidue
#print axioms Sigrist.criterion
#print axioms Sigrist.interior
#print axioms Sigrist.exactCriterion
#print axioms Sigrist.uniformHole
#print axioms Sigrist.sparse
