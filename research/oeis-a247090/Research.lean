import OMAStatements.S_oeis_a247090

namespace LDJAI.Rowland
open OMA.S_oeis_a247090

variable {s k v : ℕ}

lemma step (s : ℕ) (hk : 1 ≤ k) :
    b s (k+1) = b s k + Nat.gcd (k+1) (b s k) := by
  cases k with
  | zero => omega
  | succ k => rw [b]

/-- v is the deficit from three times the NEXT index.
Keep the lower bound on all nontrivial divisors of the constant
difference, including between successive jumps. -/
def Safe (s k v : ℕ) : Prop :=
  1 ≤ k ∧ k+1 < b s k ∧ b s k + v = 3*(k+1) ∧ 3 ≤ v ∧
    ∀ d : ℕ, 2 ≤ d → d ∣ b s k - (k+1) → v ≤ d

lemma aligned (hk : 1 ≤ k) (eq : b s k = 3*k) : Safe s k 3 := by
  refine ⟨hk, by omega, by omega, le_rfl, ?_⟩
  intro d hd dv
  by_contra! lo
  have : d = 2 := by omega
  subst d
  omega

theorem advance (state : Safe s k v) :
    (A s k = 1 ∨ (A s k).Prime) ∧ ∃ w, Safe s (k+1) w := by
  obtain ⟨hk, hbig, eq, hv, inv⟩ := state
  let g := Nat.gcd (k+1) (b s k)
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have l : g ∣ k+1 := Nat.gcd_dvd_left _ _
  have r : g ∣ b s k := Nat.gcd_dvd_right _ _
  have dh := Nat.dvd_sub r l
  have dv : g ∣ v := by
    have := Nat.dvd_sub (dvd_mul_of_dvd_right l 3) r
    rwa [show 3*(k+1) - b s k = v by omega] at this
  have update : b s (k+1) = b s k + g := step s hk
  have inc : A s k = g := by unfold A; omega
  rw [inc]
  by_cases one : g = 1
  · refine ⟨Or.inl one, v+2, by omega, by omega, by omega, by omega, ?_⟩
    intro d hd dd
    rw [show b s (k+1) - (k+1+1) = b s k - (k+1) by omega] at dd
    have lower := inv d hd dd
    have odd : ¬2 ∣ b s k - (k+1) := by
      intro he
      have := inv 2 le_rfl he
      omega
    have od : ¬2 ∣ d := fun h => odd (dvd_trans h dd)
    have ne : d ≠ v := by
      intro ed
      have dhv : d ∣ 2*(k+1) := by
        rw [show 2*(k+1) = (b s k - (k+1)) + d by omega]
        exact dvd_add dd dvd_rfl
      have dc : d ∣ k+1 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr od).symm.dvd_of_dvd_mul_left dhv
      have db : d ∣ b s k := by
        have := dvd_add dd dc
        rwa [Nat.sub_add_cancel hbig.le] at this
      have dg : d ∣ g := Nat.dvd_gcd dc db
      rw [one] at dg
      have := Nat.eq_one_of_dvd_one dg
      omega
    omega
  · have ge : 2 ≤ g := by omega
    have same := le_antisymm (Nat.le_of_dvd (by omega : 0 < v) dv) (inv g ge dh)
    refine ⟨Or.inr (Nat.prime_def_lt'.mpr ⟨ge, ?_⟩), 3, aligned (by omega) (by omega)⟩
    intro d hd lt dd
    have := inv d hd (dvd_trans dd dh)
    omega

def Tail (s : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℕ, N < j → A s j = 1 ∨ (A s j).Prime

theorem safe_tail (state : Safe s k v) : Tail s := by
  refine ⟨k, state.1, ?_⟩
  intro j hj
  have follow : ∀ t ≥ k, ∃ w, Safe s t w := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨v,state⟩
    | succ t _ ih =>
      obtain ⟨w, sw⟩ := ih
      exact (advance sw).2
  obtain ⟨w, sw⟩ := follow j hj.le
  exact (advance sw).1

#print axioms advance
#print axioms safe_tail

lemma parity (s : ℕ) {t : ℕ} (ht : 2 ≤ t) : b s t % 2 = t % 2 := by
  have aux (m : ℕ) (hm : 1 ≤ m) (hyp : m = 1 ∨ b s m % 2 = m % 2) :
      b s (m+1) % 2 = (m+1) % 2 := by
    rw [step s hm]
    have lp := Nat.gcd_dvd_left (m+1) (b s m)
    have rp := Nat.gcd_dvd_right (m+1) (b s m)
    by_cases e : 2 ∣ Nat.gcd (m+1) (b s m)
    · have := dvd_trans e lp
      have := dvd_trans e rp
      omega
    · have bad (a : 2 ∣ m+1) (c : 2 ∣ b s m) := e (Nat.dvd_gcd a c)
      rcases hyp with h | h
      · have no : ¬ 2 ∣ b s m := bad (by omega)
        omega
      · omega
  induction t, ht using Nat.le_induction with
  | base => exact aux 1 le_rfl (Or.inl rfl)
  | succ t _ ih => exact aux t (by omega) (Or.inr ih)

lemma cross (hk : 2 ≤ k) (hk' : 3*k < b s k)
    (le : b s (k+1) ≤ 3*(k+1)) : b s (k+1) = 3*(k+1) := by
  have := parity s hk
  have := step s (by omega : 1 ≤ k)
  have : 0 < Nat.gcd (k+1) (b s k) := Nat.gcd_pos_of_pos_left _ (by omega)
  omega

lemma tiny (hs : 1 ≤ s) (bound : b s 2 < 6) : Tail s := by
  have alt : b s 2 = 2 ∨ b s 2 = 4 := by
    have := parity s (by decide : 2 ≤ 2)
    have a := step s (by decide : 1 ≤ 1)
    rw [show b s 1 = s from rfl] at a
    change b s 2 = _ at a
    omega
  have f : ∀ j ≥ 2, b s j = j ∨ b s j = j+2 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact alt
    | succ k hk ih =>
      have pos : 0 < Nat.gcd (k+1) (b s k) := Nat.gcd_pos_of_pos_left _ (by omega)
      have dl := Nat.gcd_dvd_left (k+1) (b s k)
      have dr := Nat.gcd_dvd_right (k+1) (b s k)
      have one : Nat.gcd (k+1) (b s k) = 1 := by
        apply Nat.eq_one_of_dvd_one
        rcases ih with e | e
        · have h := Nat.dvd_sub dl dr
          rwa [show k+1 - b s k = 1 by omega] at h
        · have h := Nat.dvd_sub dr dl
          rwa [show b s k - (k+1) = 1 by omega] at h
      rw [step s (by omega : 1 ≤ k), one]
      omega
  refine ⟨2, by omega, ?_⟩
  intro j hj
  left
  have eq := f j hj.le
  unfold A
  rw [step s (by omega : 1 ≤ j), Nat.add_sub_cancel_left]
  apply Nat.eq_one_of_dvd_one
  have dl := Nat.gcd_dvd_left (j+1) (b s j)
  have dr := Nat.gcd_dvd_right (j+1) (b s j)
  rcases eq with e | e
  · have h := Nat.dvd_sub dl dr
    rwa [show j+1 - b s j = 1 by omega] at h
  · have h := Nat.dvd_sub dr dl
    rwa [show b s j - (j+1) = 1 by omega] at h

theorem entry (hs : 1 ≤ s) {t : ℕ} (ht : 2 ≤ t) (le : b s t ≤ 3*t) : Tail s := by
  induction t, ht using Nat.le_induction with
  | base =>
    rcases lt_or_eq_of_le le with h | h
    · exact tiny hs h
    · exact safe_tail (aligned (k := 2) (by omega) h)
  | succ t ht ih =>
    by_cases h : b s t ≤ 3*t
    · exact ih h
    exact safe_tail (aligned (by omega) (cross ht (by omega) le))

/-- A finite interval certificate. The modulus can vary from one row to the next. -/
def Bridge (s k t : ℕ) : Prop :=
  1 ≤ k ∧ k < t ∧ b s k ≤ k + 2*t ∧ ∀ j, k ≤ j → j < t → A s j ∣ 2*t

theorem bridge_bound {t : ℕ} (H : Bridge s k t) : b s t ≤ 3*t := by
  obtain ⟨hk, kt, lo, all⟩ := H
  have f : ∀ j ≥ k, j ≤ t → b s j ≤ j + 2*t := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => lo
    | succ j hj ih =>
      intro ht
      have h := ih (by omega)
      have d := all j hj (by omega)
      unfold A at d
      rw [step s (by omega : 1 ≤ j), Nat.add_sub_cancel_left] at d
      have c := Nat.dvd_sub (dvd_add (Nat.gcd_dvd_left (j+1) (b s j)) d)
        (Nat.gcd_dvd_right (j+1) (b s j))
      have u := Nat.le_of_dvd (by omega : 0 < j+1+2*t-b s j) c
      rw [step s (by omega : 1 ≤ j)]
      omega
  have := f t kt.le le_rfl
  omega

theorem bounded_jumps (hs : 1 ≤ s) {B : ℕ} (hk : 1 ≤ k)
    (H : ∀ j ≥ k, A s j ≤ B) : Tail s := by
  let t := (B+k+b s k+1).factorial
  have low : B+k+b s k+1 ≤ t := Nat.self_le_factorial _
  apply entry hs (by omega : 2 ≤ t)
  apply bridge_bound (k := k)
  refine ⟨hk, by omega, by omega, ?_⟩
  intro j hj _
  have pos : 0 < A s j := by
    unfold A
    rw [step s (by omega : 1 ≤ j), Nat.add_sub_cancel_left]
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial pos ((H j hj).trans (by omega))) _

#print axioms entry
#print axioms bridge_bound
#print axioms bounded_jumps

/-- Before a prime offset p is hit by its index, no intervening step
can change it. The exact hit puts the row at 3p. -/
theorem prime_offset {p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (lt : k < p)
    (eq : b s k = k + 1 + p) : Tail s := by
  have keep : ∀ j ≥ k, j < p → b s j = j+1+p := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro; exact eq
    | succ j hk' ih =>
      intro small
      have co : p.Coprime (j+1) := hp.coprime_iff_not_dvd.mpr
        (fun dv => (not_le.mpr small) (Nat.le_of_dvd (by omega) dv))
      rw [step s (by omega : 1 ≤ j), ih (by omega)]
      have : Nat.gcd (j+1) (j+1+p) = 1 := by
        rw [Nat.add_comm (j+1) p, Nat.gcd_add_self_right]
        exact co.symm
      omega
  have last := keep (p-1) (by omega) (by omega)
  have hd : p ∣ b s (p-1) := by rw [last, Nat.sub_add_cancel (by omega)]; exact dvd_add dvd_rfl dvd_rfl
  have h := step s (by omega : 1 ≤ p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.gcd_eq_left hd] at h
  exact safe_tail (aligned (k := p) (by omega) (by omega))

/-- On a non-entering orbit all offsets are composite, and each multiplier
of the form k+1 produces a divisor of the offset at that step. -/
theorem obstruction (hs : 1 ≤ s) (bad : ¬ Tail s) (hk : 2 ≤ k) :
    2*k-1 < b s k - (k+1) ∧ ¬ (b s k - (k+1)).Prime := by
  have hi : 3*k < b s k := lt_of_not_ge (fun le => bad (entry hs hk le))
  exact ⟨by omega, fun pr => bad (prime_offset pr (by omega : 1 ≤ k) (by omega) (by omega))⟩

/-- The first two starts give constant unit increments, as does 3.
For every other row it suffices to hit a prime offset or enter the strip. -/
theorem reduction (hit : ∀ s : ℕ, 6 ≤ s → ∃ k ≥ 2,
    b s k ≤ 3*k ∨ (b s k - (k+1)).Prime) : type_of% @OMA.S_oeis_a247090.main := by
  intro s hs
  change Tail s
  by_cases big : 6 ≤ s
  · obtain ⟨k,hk,d⟩ := hit s big
    by_contra bad
    obtain ⟨low,np⟩ := obstruction hs bad hk
    rcases d with h | p
    · exact bad (entry hs hk h)
    · exact np p
  · have le : b s 2 ≤ 3*2 := by
      interval_cases s <;> decide
    exact entry hs (by omega) le

#print axioms prime_offset
#print axioms reduction

/-- A single finite interval works even if the jumps are not bounded by
a fixed constant. Here d may be composite and the base need not be prime. -/
theorem power_ladder {d P : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hd : 0 < d) (base : 2 ≤ P) (small : d < 2*P)
    (cover : ∀ j ≥ k, ∃ e : ℕ, P^e ∣ A s j ∧ A s j ∣ d * P^e) : Tail s := by
  let m := 2*(k+b s k+3)
  let t := d * P^m / 2
  have low : m < d * P^m := by
    have l := (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left base m)
    exact l.trans_le (by simpa using Nat.mul_le_mul_right (P^m) hd)
  have mid : k + b s k + 2 < t := by unfold t; unfold m at *; omega
  have bar : ∀ j ≥ k, j ≤ t → b s j ≤ j + d * P^m := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro; unfold m at low; omega
    | succ j hj ih =>
      intro jt
      have prev := ih (by omega)
      obtain ⟨e,div,mult⟩ := cover j hj
      have ax : A s j = Nat.gcd (j+1) (b s j) := by
        unfold A
        rw [step s (by omega : 1 ≤ j), Nat.add_sub_cancel_left]
      have lp := Nat.gcd_dvd_left (j+1) (b s j)
      have em : e ≤ m := by
        by_contra! gt
        rw [ax] at div
        have a := Nat.le_of_dvd (by omega : 0 < j+1) (dvd_trans div lp)
        have c := Nat.pow_le_pow_right (by omega : 0 < P) (by omega : m+1 ≤ e)
        rw [pow_succ] at c
        have z := Nat.mul_lt_mul_of_pos_right small (by positivity : 0 < P^m)
        rw [mul_assoc, mul_comm P (P^m)] at z
        unfold t at jt
        omega
      rw [ax] at mult
      have dm := dvd_trans mult (Nat.mul_dvd_mul (dvd_refl d) (pow_dvd_pow P em))
      have c := Nat.dvd_sub (dvd_add lp dm) (Nat.gcd_dvd_right (j+1) (b s j))
      have u := Nat.le_of_dvd (by omega : 0 < j+1+d*P^m-b s j) c
      rw [step s (by omega : 1 ≤ j)]
      omega
  have h := bar t (by omega) le_rfl
  by_cases le : b s t ≤ 3*t
  · exact entry hs (by omega) le
  have par := parity s (by omega : 2 ≤ t)
  unfold t at *
  omega

#print axioms power_ladder
#check @reduction

/- Consecutive nonunit increments. We use j for the STEP, so the
   corresponding divisor is a divisor of j+1. -/
def Next (s i j : ℕ) : Prop :=
  2 ≤ i ∧ i < j ∧ 1 < A s i ∧ 1 < A s j ∧ ∀ l, i < l → l < j → A s l = 1

def offset (s j : ℕ) := b s j - (j+1)

variable {i j l p q : ℕ}

lemma inc (s : ℕ) (hi : 1 ≤ i) : A s i = Nat.gcd (i+1) (b s i) := by
  unfold A
  rw [step s hi, Nat.add_sub_cancel_left]

lemma divides (hs : 6 ≤ s) (hi : 2 ≤ i) :
    p ∣ A s i ↔ p ∣ i+1 ∧ p ∣ offset s i := by
  have big : i+1 ≤ b s i := by
    induction i,hi using Nat.le_induction with
    | base =>
      have h := step s (by decide : 1 ≤ 1)
      rw [show b s 1 = s from rfl] at h
      change b s 2 = _ at h
      omega
    | succ n hn ih =>
      rw [step s (by omega : 1 ≤ n)]
      have := Nat.gcd_pos_of_pos_left (b s n) (by omega : 0 < n+1)
      omega
  rw [inc s (by omega : 1 ≤ i)]
  unfold offset
  constructor
  · intro d
    have a := dvd_trans d (Nat.gcd_dvd_left _ _)
    exact ⟨a,Nat.dvd_sub (dvd_trans d (Nat.gcd_dvd_right _ _)) a⟩
  · rintro ⟨d,e⟩
    apply Nat.dvd_gcd d
    have := dvd_add e d
    rwa [Nat.sub_add_cancel big] at this

lemma offset_between (hs : 6 ≤ s) (h : Next s i j) (il : i < l) (lj : l ≤ j) :
    offset s l + 1 = offset s i + A s i := by
  obtain ⟨hi,hj,_,_,all⟩ := h
  have big : ∀ n ≥ 1, n+1 ≤ b s n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [b]; omega
    | succ n hn ih =>
      rw [step s hn]
      have := Nat.gcd_pos_of_pos_left (b s n) (by omega : 0 < n+1)
      omega
  have aux (m : ℕ) (hm : 1 ≤ m) : offset s (m+1) + 1 = offset s m + A s m := by
    have := big m hm
    have := big (m+1) (by omega)
    have := step s hm
    unfold offset A
    omega
  induction l, il using Nat.le_induction with
  | base => exact aux i (by omega)
  | succ l hl ih =>
    have a := aux l (by omega)
    rw [all l hl (by omega)] at a
    have := ih (by omega)
    omega

lemma jump_gap (hs : 6 ≤ s) (h : Next s i j) (hp : 1 < p) (pj : p ∣ A s j) :
    j ≤ i + p := by
  have hi := h.1
  have ij := h.2.1
  obtain ⟨d,e⟩ := (divides hs (by omega : 2 ≤ j)).mp pj
  by_contra! far
  have u := offset_between hs h (by omega : i < j-p) (by omega)
  have v := offset_between hs h ij le_rfl
  have hit : p ∣ A s (j-p) := by
    apply (divides hs (by omega : 2 ≤ j-p)).mpr
    rw [show offset s (j-p) = offset s j by omega, show j-p+1 = j+1-p by omega]
    exact ⟨Nat.dvd_sub d dvd_rfl,e⟩
  rw [h.2.2.2.2 _ (by omega) (by omega)] at hit
  have := Nat.eq_one_of_dvd_one hit
  omega

lemma excludes (hs : 6 ≤ s) (h : Next s i j) (hp : 1 < p) (pi : p ∣ A s i) :
    ¬p ∣ A s j := by
  intro pj
  have hi := h.1
  have ij := h.2.1
  have a := (divides hs hi).mp pi
  have b := (divides hs (by omega : 2 ≤ j)).mp pj
  have e := offset_between hs h ij le_rfl
  have d := dvd_add a.2 pi
  rw [← e] at d
  have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right b.2).mpr d)
  omega

lemma sandwich (hs : 6 ≤ s) (x : Next s i j) (y : Next s j l)
    (pi : p ∣ A s i) (pl : p ∣ A s l) : p ∣ A s j - 2 := by
  have e := offset_between hs x x.2.1 le_rfl
  have f := offset_between hs y y.2.1 le_rfl
  have a := dvd_add ((divides hs x.1).mp pi).2 pi
  have b := ((divides hs (le_trans y.1 y.2.1.le)).mp pl).2
  have d := Nat.dvd_sub b a
  rwa [show offset s l - (offset s i + A s i) = A s j - 2 by omega] at d

def Ladder (p x : ℕ) : Prop := ∃ r : ℕ, 0 < r ∧ x = p^r

lemma factor {x : ℕ} (h : Ladder p x) : p ∣ x := by
  obtain ⟨r,hr,rfl⟩ := h
  exact dvd_pow_self _ (by omega : r ≠ 0)

lemma smaller {x y : ℕ} (a : Ladder p x) (b : Ladder p y) :
    x ∣ y ∨ y ∣ x := by
  obtain ⟨u,_,rfl⟩ := a
  obtain ⟨v,_,rfl⟩ := b
  rcases le_total u v with h | h
  · exact Or.inl (pow_dvd_pow p h)
  · exact Or.inr (pow_dvd_pow p h)

lemma pair_bound (hs : 6 ≤ s) (x : Next s i j) (y : Next s j l)
    (hp : 2 < p) (hq : 2 < q)
    (u : Ladder p (A s i)) (v : Ladder q (A s j)) (w : Ladder p (A s l)) :
    A s i ≤ p+q ∨ A s l ≤ p+q := by
  have hi := x.1
  have ij := x.2.1
  have jl := y.2.1
  have g := jump_gap hs x (by omega : 1 < q) (factor v)
  have f := jump_gap hs y (by omega : 1 < p) (factor w)
  have d : A s i ∣ i+1 := by rw [inc s (by omega : 1 ≤ i)]; exact Nat.gcd_dvd_left _ _
  have e : A s l ∣ l+1 := by rw [inc s (by omega : 1 ≤ l)]; exact Nat.gcd_dvd_left _ _
  rcases smaller u w with dv | dv
  · have := Nat.le_of_dvd (by omega : 0 < l+1-(i+1)) (Nat.dvd_sub (dvd_trans dv e) d)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < l+1-(i+1)) (Nat.dvd_sub e (dvd_trans dv d))
    omega

lemma offset_large (hs : 6 ≤ s) (hi : 1 ≤ i) : i+3 ≤ b s i := by
  induction i, hi using Nat.le_induction with
  | base => rw [b]; omega
  | succ k hk ih =>
    rw [step s hk]
    have := Nat.gcd_pos_of_pos_left (b s k) (by omega : 0 < k+1)
    omega

lemma offset_move (hs : 6 ≤ s) (hi : 1 ≤ i) :
    offset s (i+1)+1 = offset s i + A s i := by
  have := offset_large hs hi
  have := offset_large hs (by omega : 1 ≤ i+1)
  have := step s hi
  unfold offset A
  omega

lemma offset_mono (hs : 6 ≤ s) (hi : 1 ≤ i) (ij : i ≤ j) : offset s i ≤ offset s j := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have h := offset_move hs (by omega : 1 ≤ j)
    rw [inc s (by omega : 1 ≤ j)] at h
    have := Nat.gcd_pos_of_pos_left (b s j) (by omega : 0 < j+1)
    omega

/-- An active row always has another nonunit increment. -/
lemma ongoing (hs : 6 ≤ s) (i : ℕ) (hi : 2 ≤ i) : ∃ j > i, 1 < A s j := by
  by_contra! stop
  let d := offset s (i+1)
  have hd : 2 ≤ d := by
    have := offset_large hs (by omega : 1 ≤ i+1)
    unfold d offset; omega
  have eq : ∀ j ≥ i+1, offset s j = d := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have h := offset_move hs (by omega : 1 ≤ j)
      have h' := stop j hj
      have : offset s j ≤ offset s (j+1) := offset_mono hs (by omega : 1 ≤ j) (Nat.le_succ j)
      omega
  let j := (i+2)*d - 1
  have large : i+1 ≤ j := by
    have := Nat.mul_le_mul_left (i+2) hd
    unfold j; omega
  have dv : d ∣ j+1 := by
    unfold j
    rw [Nat.sub_add_cancel (by have := Nat.mul_le_mul_left (i+2) hd; omega : 1 ≤ (i+2)*d)]
    exact dvd_mul_left _ _
  have hit : d ∣ A s j := (divides hs (by omega : 2 ≤ j)).mpr
    ⟨dv,by rw [eq j large]⟩
  have pos : 0 < A s j := by
    rw [inc s (by omega : 1 ≤ j)]
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  have := Nat.le_of_dvd pos hit
  have := stop j large
  omega

/-- The LCM of a finite run must exceed the increase of the offset.
This version works with any positive common multiple. -/
theorem common_bound (hs : 6 ≤ s) (hi : 2 ≤ i) (ij : i ≤ j)
    {D : ℕ} (pos : 0 < D) (all : ∀ k, i ≤ k → k < j → A s k ∣ D) :
    offset s j < offset s i + D := by
  let u := (offset s i / D + 1)*D
  have du : D ∣ u := dvd_mul_left _ _
  have lo : offset s i < u := by
    have := Nat.mod_add_div (offset s i) D
    have := Nat.mod_lt (offset s i) pos
    unfold u; rw [add_mul,one_mul,mul_comm _ D]; omega
  have high : u ≤ offset s i + D := by
    have := Nat.mod_add_div (offset s i) D
    unfold u; rw [add_mul,one_mul,mul_comm _ D]; omega
  suffices offset s j < u from lt_of_lt_of_le this high
  induction j, ij using Nat.le_induction with
  | base => exact lo
  | succ k hk ih =>
    have prev := ih (fun m hm ml => all m hm (by omega))
    have dvd := dvd_trans (all k hk (Nat.lt_succ_self k)) du
    have dv := ((divides hs (le_trans hi hk)).mp (dvd_refl (A s k))).2
    have bound := Nat.le_of_dvd (by omega : 0 < u-offset s k) (Nat.dvd_sub dvd dv)
    have := offset_move hs (by omega : 1 ≤ k)
    omega

theorem unbounded (hs : 6 ≤ s) (N B : ℕ) : ∃ j ≥ N, B < A s j := by
  by_contra! bound
  let i := N+2
  have hi : 2 ≤ i := by unfold i; omega
  have grow : ∀ r : ℕ, ∃ j ≥ i, offset s i + r ≤ offset s j := by
    intro r
    induction r with
    | zero => exact ⟨i,le_rfl,by omega⟩
    | succ r ih =>
      obtain ⟨k,hk,low⟩ := ih
      obtain ⟨l,kl,gt⟩ := ongoing hs k (by omega)
      have := offset_mono hs (by omega : 1 ≤ k) kl.le
      have := offset_move hs (by omega : 1 ≤ l)
      exact ⟨l+1, by omega, by omega⟩
  obtain ⟨j,hj,jl⟩ := grow B.factorial
  apply (not_lt_of_ge jl)
  apply common_bound hs hi hj (Nat.factorial_pos _)
  intro k hk _
  apply Nat.dvd_factorial _ (bound k (by unfold i at hk; omega))
  rw [inc s (by omega : 1 ≤ k)]
  exact Nat.gcd_pos_of_pos_left _ (by omega)

#print axioms unbounded
#print axioms common_bound

lemma single {d z : ℕ} (_hd : 0 < d) (lo : 0 < z) (ub : z < 2*d) (dv : d ∣ z) : z = d := by
  obtain ⟨m,hm⟩ := dv
  have h : m < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  interval_cases m <;> simp_all

/-- Six consecutive nonunit jumps cannot be powers of q,p,q,p,q,p
with 2 < p < q. -/
theorem six {a b' c d e f : ℕ} (hs : 6 ≤ s)
    (hp : 2 < p) (pr : p.Prime) (lt : p < q)
    (ab : Next s a b') (bc : Next s b' c) (cd : Next s c d)
    (de : Next s d e) (ef : Next s e f)
    (u : Ladder q (A s a)) (v : Ladder p (A s b')) (w : Ladder q (A s c))
    (x : Ladder p (A s d)) (y : Ladder q (A s e)) (z : Ladder p (A s f)) :
    False := by
  have hq : 2 < q := by omega
  have h₁ : p ∣ q+2 := by
    have aux {m : ℕ} (h : Ladder p m) (d0 : q ∣ m-2) (lo : 1 < m) (le : m ≤ p+q) :
        p ∣ q+2 := by
      have dp := factor h
      have := Nat.le_of_dvd (by omega : 0 < m) dp
      have e0 := single (by omega : 0 < q) (by omega : 0 < m-2) (by omega) d0
      rwa [show q+2 = m by omega]
    rcases pair_bound hs bc cd hp hq v w x with hb | hd
    · exact aux v (sandwich hs ab bc (factor u) (factor w)) bc.2.2.1 hb
    · exact aux x (sandwich hs cd de (factor w) (factor y)) de.2.2.1 hd
  have h₂ : p ∣ q-2 := by
    rcases pair_bound hs cd de hq hp w x y with hc | he
    · have := cd.2.2.1
      have eq := single (by omega : 0 < q) (by omega : 0 < A s c) (by omega) (factor w)
      rw [← eq]
      exact sandwich hs bc cd (factor v) (factor x)
    · have := ef.2.2.1
      have eq := single (by omega : 0 < q) (by omega : 0 < A s e) (by omega) (factor y)
      rw [← eq]
      exact sandwich hs de ef (factor x) (factor z)
  have h := Nat.dvd_sub h₁ h₂
  rw [show q+2-(q-2) = 2*2 by omega] at h
  have d2 : p ∣ 2 := (pr.dvd_mul.mp h).elim id id
  have := Nat.le_of_dvd (by decide : 0 < 2) d2
  omega

lemma successor (big : 6 ≤ s) (hi : 2 ≤ i) (a : 1 < A s i) : ∃ j, Next s i j := by
  have ex := ongoing big i hi
  refine ⟨Nat.find ex, hi, (Nat.find_spec ex).1, a, (Nat.find_spec ex).2, ?_⟩
  intro l il lj
  have h : ¬ 1 < A s l := fun big => Nat.find_min ex lj ⟨il,big⟩
  rw [inc s (by omega : 1 ≤ l)] at h ⊢
  have := Nat.gcd_pos_of_pos_left (b s l) (by omega : 0 < l+1)
  omega

theorem two_ladders (big : 6 ≤ s) (hp : 2 < p) (pr : p.Prime) (lt : p < q)
    (cover : ∀ j ≥ k, 1 < A s j → Ladder p (A s j) ∨ Ladder q (A s j)) : False := by
  have go {u v t : ℕ} (ht : 1 < u) (uv : u = p ∧ v = q ∨ u = q ∧ v = p)
      (tk : k ≤ t) (tt : 2 ≤ t) (it : 1 < A s t) (h : Ladder u (A s t)) :
      ∃ m, Next s t m ∧ Ladder v (A s m) := by
    obtain ⟨m,n⟩ := successor big tt it
    refine ⟨m,n,?_⟩
    have no := excludes big n ht (factor h)
    have o := cover m (le_trans tk n.2.1.le) n.2.2.2.1
    rcases uv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact o.resolve_left (fun y => no (factor y))
    · exact o.resolve_right (fun y => no (factor y))
  have first : ∃ a ≥ k, 2 ≤ a ∧ 1 < A s a ∧ Ladder q (A s a) := by
    obtain ⟨t,ht,hi⟩ := ongoing big (k+2) (by omega)
    rcases cover t (by omega) hi with v | v
    · obtain ⟨a,x,y⟩ := go (v := q) (by omega : 1 < p) (Or.inl ⟨rfl,rfl⟩) (by omega) (by omega) hi v
      have := x.2.1
      exact ⟨a, by omega, by omega, x.2.2.2.1, y⟩
    · exact ⟨t, by omega, by omega, hi, v⟩
  obtain ⟨a,ka,ta,ia,u⟩ := first
  have qp := @go q p
  have pq := @go p q
  obtain ⟨b, ab, v⟩ := qp (by omega) (Or.inr ⟨rfl,rfl⟩) ka ta ia u
  have kb := le_trans ka ab.2.1.le
  have tb := le_trans ta ab.2.1.le
  have ib := ab.2.2.2.1
  obtain ⟨c, bc, w⟩ := pq (by omega) (Or.inl ⟨rfl,rfl⟩) kb tb ib v
  have kc := le_trans kb bc.2.1.le
  have tc := le_trans tb bc.2.1.le
  have ic := bc.2.2.2.1
  obtain ⟨d, cd, x⟩ := qp (by omega) (Or.inr ⟨rfl,rfl⟩) kc tc ic w
  have kd := le_trans kc cd.2.1.le
  have td := le_trans tc cd.2.1.le
  have id := cd.2.2.2.1
  obtain ⟨e, de, y⟩ := pq (by omega) (Or.inl ⟨rfl,rfl⟩) kd td id x
  have ke := le_trans kd de.2.1.le
  have te := le_trans td de.2.1.le
  have ie := de.2.2.2.1
  obtain ⟨f, ef, z⟩ := qp (by omega) (Or.inr ⟨rfl,rfl⟩) ke te ie y
  exact six big hp pr lt ab bc cd de ef u v w x y z

#print axioms six
#print axioms two_ladders

lemma sole_factor {x : ℕ} (hp : 1 < p) (hx : 1 < x)
    (only : ∀ r : ℕ, r.Prime → r ∣ x → r = p) : Ladder p x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    obtain ⟨r,hr,div⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    obtain rfl := only r hr div
    obtain ⟨u,rfl⟩ := div
    by_cases hu : u = 1
    · exact ⟨1,by decide,by simp [hu]⟩
    have pos : 0 < u := by
      by_contra! hh
      have hu0 : u = 0 := by omega
      simp [hu0] at hx
    have low : u < r*u := by have := Nat.mul_le_mul_right u hp; omega
    obtain ⟨e,he,eq⟩ := ih u low (by omega) (fun t ht dv =>
      only t ht (dvd_mul_of_dvd_right dv r))
    exact ⟨e+1, by omega, by rw [eq,pow_succ,mul_comm]⟩

/-- In every tail some increment has a prime factor outside any two
specified odd primes. Mixed products are excluded using the next jump. -/
theorem escape_pair (hs : 6 ≤ s) (hp : 2 < p) (pr : p.Prime) (lt : p < q) (N : ℕ) :
    ∃ j ≥ N, ∃ r : ℕ, r.Prime ∧ r ∣ A s j ∧ r ≠ p ∧ r ≠ q := by
  by_contra! no
  have choose {j r : ℕ} (hj : N ≤ j) (hr : r.Prime) (d : r ∣ A s j) :
      r = p ∨ r = q := or_iff_not_imp_left.mpr (no j hj r hr d)
  apply two_ladders (k := N+2) hs hp pr lt
  intro j hj big
  obtain ⟨m,h⟩ := successor hs (by omega : 2 ≤ j) big
  have jm := h.2.1
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt h.2.2.2.1)
  have deny : ¬ r ∣ A s j := fun dv => excludes hs h hr.one_lt dv d
  rcases choose (by omega : N ≤ m) hr d with e | e
  · right
    apply sole_factor (by omega) big
    intro t ht dt
    exact (choose (by omega : N ≤ j) ht dt).resolve_left (fun et => deny (by rwa [e,← et]))
  · left
    apply sole_factor (by omega) big
    intro t ht dt
    exact (choose (by omega : N ≤ j) ht dt).resolve_right (fun et => deny (by rwa [e,← et]))

/-- On a putative counterexample, every nonunit jump must be followed
by another within the square root of its new offset. -/
theorem short_gap (hs : 6 ≤ s) (bad : ¬ Tail s) (h : Next s i j) :
    (j-i)^2 ≤ offset s (i+1) := by
  have hi := h.1
  have ij := h.2.1
  obtain ⟨high,np⟩ := obstruction (by omega : 1 ≤ s) bad (by omega : 2 ≤ i+1)
  change 2*(i+1)-1 < offset s (i+1) at high
  let d := (offset s (i+1)).minFac
  have big : 1 < d := (Nat.minFac_prime (by omega : offset s (i+1) ≠ 1)).one_lt
  have sq : d^2 ≤ offset s (i+1) := Nat.minFac_sq_le_self (by omega) np
  suffices j-i ≤ d from le_trans (Nat.pow_le_pow_left this 2) sq
  by_contra! far
  let l := ((i+1)/d+1)*d-1
  have dl : d ∣ l+1 := by
    unfold l
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (by omega : 0 < d))]
    exact dvd_mul_left _ _
  have ll : i < l ∧ l < j := by
    have := Nat.mod_add_div (i+1) d
    have := Nat.mod_lt (i+1) (by omega : 0 < d)
    unfold l; rw [add_mul,one_mul,mul_comm _ d]; omega
  have u := offset_between hs h ll.1 ll.2.le
  have v := offset_between hs h (by omega : i < i+1) (by omega)
  have hit : d ∣ A s l := (divides hs (by omega : 2 ≤ l)).mpr
    ⟨dl,by rw [show offset s l = offset s (i+1) by omega]; exact Nat.minFac_dvd _⟩
  rw [h.2.2.2.2 _ ll.1 ll.2] at hit
  have := Nat.eq_one_of_dvd_one hit
  omega

#print axioms escape_pair
#print axioms short_gap

/-- An exact converse to a uniform bound on exceptions. For each prescribed
odd m at least 3, there are arbitrarily late occurrences across varying rows. -/
theorem prescribe (m : ℕ) (hm : 3 ≤ m) (odd : Odd m) (B : ℕ) :
    ∃ s > B, ∃ t > B, A s t = m := by
  have co₁ : Nat.Coprime (m-1) m := by
    rw [show m = m-1+1 from (Nat.sub_add_cancel (by omega)).symm] -- use consecutive numbers
    simp
  have co₂ : Nat.Coprime (m-1) (m-2) := by
    rw [show m-1 = m-2+1 by omega]
    simp
  have pos : 0 < m*(m-2) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨t,ht,tp,te⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2) pos.ne' (co₁.mul_right co₂)
  have me : t+1 ≡ m [MOD m] := by
    have e := (te.of_dvd (dvd_mul_right m (m-2))).add_right 1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at e
  have div : m ∣ t+1 := Nat.modEq_zero_iff_dvd.mp
    (me.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have cop : Nat.Coprime (m-2) (t+1) := by
    have e := (te.of_dvd (dvd_mul_left (m-2) m)).add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at e
    apply Nat.Coprime.symm
    change Nat.gcd (t+1) (m-2) = 1
    rw [e.gcd_eq, show m = 2 + (m-2) by omega]
    have o : Odd (m-2) := by obtain ⟨u,h⟩ := odd; exact ⟨u-1, by omega⟩
    simpa using (Nat.coprime_two_right.mpr o).symm.gcd_eq_one
  obtain ⟨u,tu,up,ue⟩ := Nat.forall_exists_prime_gt_and_modEq t (by omega : t+1 ≠ 0) cop
  let seed := t*u+2
  have keep : ∀ j ≥ 1, j < t → b seed j = j+1+t*u := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => intro; rw [b]; unfold seed; omega
    | succ j hj ih =>
      intro small
      have c : (j+1).Coprime (t*u) := by
        apply Nat.Coprime.symm
        exact (tp.coprime_iff_not_dvd.mpr (fun d => (not_le.mpr small)
          (Nat.le_of_dvd (by omega) d))).mul_left
          (up.coprime_iff_not_dvd.mpr (fun d => (not_le.mpr (by omega : j+1 < u))
            (Nat.le_of_dvd (by omega) d)))
      rw [step seed hj, ih (by omega)]
      have g : Nat.gcd (j+1) (j+1+t*u) = 1 := by
        rw [Nat.add_comm (j+1) (t*u), Nat.gcd_add_self_right]; exact c
      omega
  have h := keep (t-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h
  have hit := step seed (by omega : 1 ≤ t-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t),h,
    Nat.gcd_eq_left (dvd_add (dvd_refl t) (dvd_mul_right t u))] at hit
  have eq : b seed t = t*(u+2) := by rw [hit]; ring
  have ue' := ue.add_right 2
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at ue'
  refine ⟨seed, ?_, t, by omega, ?_⟩
  · have := Nat.mul_le_mul_left t (by omega : 1 ≤ u)
    unfold seed; omega
  rw [inc seed (by omega), eq, Nat.gcd_comm, (ue'.mul_left t).gcd_eq]
  apply Nat.dvd_antisymm
  · have d := Nat.gcd_dvd_left (t*m) (t+1)
    have e := Nat.gcd_dvd_right (t*m) (t+1)
    have z := Nat.dvd_sub (dvd_mul_of_dvd_left e m) d
    rwa [add_mul,one_mul,Nat.add_sub_cancel_left] at z
  · exact Nat.dvd_gcd (dvd_mul_left _ _) div

theorem no_uniform_cutoff : ¬ ∃ N : ℕ, ∀ s ≥ 1, ∀ j > N, A s j = 1 ∨ (A s j).Prime := by
  rintro ⟨N,h⟩
  obtain ⟨s,hs,j,hj,eq⟩ := prescribe 9 (by decide) (by decide) N
  have a := h s (by omega) j hj
  rw [eq] at a
  exact (by decide : ¬ (9 = 1 ∨ Nat.Prime 9)) a

#print axioms prescribe
#print axioms no_uniform_cutoff
end LDJAI.Rowland
