import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Exclusion by a packet of four cuts

The four bits record disagreement of the marks with a chosen local majority
color. This convention makes the forbidden word independent of the history.
No independence of these bits is assumed. The input for each step is the
one-half bound on a specified mark together with retaining contact.
-/

namespace RandomChords.Packet

open MeasureTheory Set Finset

def mismatch (x y : Bool) : ℕ := if x = y then 0 else 1

/-- Changes along the path from x through the list and back to y. -/
def changes (y : Bool) : Bool → List Bool → ℕ
  | x, [] => mismatch x y
  | x, z :: l => mismatch x z + changes y z l

/-- Number of changes in a cyclic list of colors. -/
def switches : List Bool → ℕ
  | [] => 0
  | x :: l => changes x x l

private theorem mismatch_le (x y c : Bool) :
    mismatch x y ≤ mismatch x c + mismatch y c := by
  cases x <;> cases y <;> cases c <;> decide

private theorem changes_le (x y c : Bool) (l : List Bool) :
    changes y x l ≤ mismatch x c + 2 * l.count (!c) + mismatch y c := by
  induction l generalizing x with
  | nil => simpa [changes] using mismatch_le x y c
  | cons z l ih =>
    have hc : (z :: l).count (!c) = l.count (!c) + mismatch z c := by
      cases c <;> cases z <;> simp [mismatch]
    rw [changes, hc]
    have := mismatch_le x z c
    specialize ih z
    omega

theorem switches_le (l : List Bool) (c : Bool) :
    switches l ≤ 2 * l.count (!c) := by
  cases l with
  | nil => simp [switches]
  | cons x l =>
    have hc : (x :: l).count (!c) = l.count (!c) + mismatch x c := by
      cases c <;> cases x <;> simp [mismatch]
    rw [switches, hc]
    have := changes_le x x c l
    omega

def majority (l : List Bool) : Bool := if l.count false ≤ l.count true then true else false

theorem majority_bound {l : List Bool} (hl : l.length ≤ 3) :
    l.count (!(majority l)) ≤ 1 := by
  have hc : l.count false + l.count true = l.length := by
    clear hl
    induction l with
    | nil => simp
    | cons x l ih => cases x <;> simp <;> omega
  unfold majority
  split_ifs <;> simp <;> omega

abbrev Word := Fin 4 → Bool

def zeroWord : Word := fun _ => false

/-- Decode the four bits, including dummy marks for misses. -/
def palette (old : List Bool) (w : Word) : List Bool :=
  let c := majority old
  [if w 0 then !c else c, if w 1 then !c else c,
   if w 2 then !c else c, if w 3 then !c else c]

/-- Each final edge must be supplied by a distinct old side or guard line.
They need not occur in their original order, and some can be absent. -/
theorem forbidden_word {old final : List Bool} {w : Word}
    (hsize : old.length ≤ 3) (hedges : final.Subperm (old ++ palette old w))
    (hretained : 4 ≤ switches final) : w ≠ zeroWord := by
  intro hw
  subst w
  have h := hedges.count_le (!(majority old))
  have hc : (palette old zeroWord).count (!(majority old)) = 0 := by
    unfold palette
    cases majority old <;> simp [zeroWord]
  rw [List.count_append, hc] at h
  have := majority_bound hsize
  have := switches_le final (majority old)
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The event of contact after j guards and agreement on the first j bits.
The initial event may already encode a restriction on the history and the
occurrence of the prescribed uncolored packet. -/
def prefixEvent (A : ℕ → Set Ω) (marks : Ω → Word) (w : Word) (j : ℕ) : Set Ω :=
  {x | x ∈ A j ∧ ∀ i : Fin 4, i.val < j → marks x i = w i}

/-- The one-step probability bound only concerns a mark AND continuing contact.
The marginal law of a mark need not be fair. -/
def HalfStep (μ : Measure Ω) (A : ℕ → Set Ω) (marks : Ω → Word) : Prop :=
  ∀ w j, j < 4 → μ.real (prefixEvent A marks w (j+1)) ≤ μ.real (prefixEvent A marks w j) / 2

theorem word_bound {A : ℕ → Set Ω} {marks : Ω → Word} (h : HalfStep μ A marks)
    (w : Word) : μ.real (prefixEvent A marks w 4) ≤ μ.real (A 0) / 16 := by
  have h0 : prefixEvent A marks w 0 = A 0 := by ext; simp [prefixEvent]
  have ha := h w 0 (by decide)
  rw [h0] at ha
  linarith [h w 1 (by decide), h w 2 (by decide), h w 3 (by decide)]

variable [IsFiniteMeasure μ]

/-- There are only fifteen possible words on contact, each carrying at most
one sixteenth of the initial mass. -/
theorem packet_bound {A : ℕ → Set Ω} {marks : Ω → Word} (h : HalfStep μ A marks)
    (old final : Ω → List Bool)
    (hsize : ∀ x ∈ A 4, (old x).length ≤ 3)
    (hedges : ∀ x ∈ A 4, (final x).Subperm (old x ++ palette (old x) (marks x)))
    (hretained : ∀ x ∈ A 4, 4 ≤ switches (final x)) :
    μ.real (A 4) ≤ 15/16 * μ.real (A 0) := by
  classical
  let words := (Finset.univ : Finset Word).erase zeroWord
  have hcard : words.card = 15 := by
    unfold words
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    norm_num [Word, Fintype.card_fun]
  have cover : A 4 ⊆ ⋃ w ∈ words, prefixEvent A marks w 4 := by
    intro x hx
    have hn := forbidden_word (hsize x hx) (hedges x hx) (hretained x hx)
    have hm : marks x ∈ words := Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩
    exact mem_iUnion₂.mpr ⟨marks x, hm, hx, fun _ _ => rfl⟩
  apply (measureReal_mono cover (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le words (fun w => prefixEvent A marks w 4)).trans
  apply (Finset.sum_le_card_nsmul words _ (μ.real (A 0) / 16)
    (fun w _ => word_bound h w)).trans_eq
  rw [hcard, nsmul_eq_mul]
  ring

/-- An attempt starts on the clean part of the preceding contact event.
The environment determines whether the geometric packet occurs, with
conditional probability at least p. The events at indices 0 and 4 respectively
describe entry to the packet and survival through it. -/
structure Trial (μ : Measure Ω) (p : ℝ) (prior bad future : Set Ω) where
  A : ℕ → Set Ω
  marks : Ω → Word
  old : Ω → List Bool
  final : Ω → List Bool
  entry : A 0 ⊆ prior \ bad
  measurable : MeasurableSet (A 0)
  chance : p * μ.real (prior \ bad) ≤ μ.real (A 0)
  cover : future ⊆ ((prior \ bad) \ A 0) ∪ A 4 ∪ bad
  half : HalfStep μ A marks
  size : ∀ x ∈ A 4, (old x).length ≤ 3
  edges : ∀ x ∈ A 4, (final x).Subperm (old x ++ palette (old x) (marks x))
  retained : ∀ x ∈ A 4, 4 ≤ switches (final x)

theorem trial_bound {prior bad future : Set Ω} {p : ℝ}
    (T : Trial μ p prior bad future) (hp : p ≤ 1) :
    μ.real future ≤ (1 - p / 16) * μ.real prior + μ.real bad := by
  have hpart : μ.real (prior \ bad) ≤ μ.real prior :=
    measureReal_mono sdiff_subset (measure_ne_top μ _)
  have hclean : (1 - p / 16) * μ.real (prior \ bad) ≤ (1 - p / 16) * μ.real prior :=
    mul_le_mul_of_nonneg_left hpart (by linarith)
  have hpacket := packet_bound T.half T.old T.final T.size T.edges T.retained
  refine (measureReal_mono T.cover (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  refine add_le_add_left ?_ _
  apply (measureReal_union_le _ _).trans
  rw [measureReal_sdiff T.entry T.measurable (measure_ne_top μ _)]
  linarith [T.chance]

/-- A geometric sequence of test radii. The sum is over the durations
of all previous tests, starting from the time of birth. -/
theorem earlier_duration {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hstep : ∀ i, r (i+1) = r i * δ) (h : ℕ) :
    r h * (∑ i ∈ range h, 1 / r i) ≤ 2 * δ := by
  induction h with
  | zero => simp; positivity
  | succ h ih =>
    rw [sum_range_succ, hstep]
    calc
      _ = δ * (r h * (∑ i ∈ range h, 1 / r i) + 1) := by
        have hne := (hr h).ne'
        field_simp
      _ ≤ δ * 2 := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = _ := mul_comm _ _

omit [IsFiniteMeasure μ] in
/-- The probability of prior contamination is bounded by the expected
number of old arrivals through the disk, whose line rate is 2πr. -/
theorem contamination_bound {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hstep : ∀ i, r (i+1) = r i * δ) (h : ℕ) (bad : Set Ω)
    (hrate : μ.real bad ≤ 2 * Real.pi * r h * (∑ i ∈ range h, 1 / r i)) :
    μ.real bad ≤ 4 * Real.pi * δ := by
  apply hrate.trans
  rw [mul_assoc (2 * Real.pi)]
  apply (mul_le_mul_of_nonneg_left (earlier_duration hd hd' r hr hstep h)
    (show 0 ≤ 2 * Real.pi by positivity)).trans_eq
  ring

/-- No independence between trials or contamination events is required. -/
theorem iterate_trials {p δ : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hstep : ∀ i, r (i+1) = r i * δ)
    (contact bad : ℕ → Set Ω) (hstart : μ.real (contact 0) ≤ 1)
    (H : ℕ)
    (tests : ∀ h, h < H → Trial μ p (contact h) (bad h) (contact (h+1)))
    (hrate : ∀ h, h < H →
      μ.real (bad h) ≤ 2 * Real.pi * r h * (∑ i ∈ range h, 1 / r i)) :
    μ.real (contact H) ≤ (1 - p / 16)^H + 4 * Real.pi * H * δ := by
  induction H with
  | zero => simpa
  | succ H ih =>
    have hs := trial_bound (tests H (by omega)) hp'
    have hc := contamination_bound hd hd' r hr hstep H (bad H) (hrate H (by omega))
    specialize ih (fun h hh => tests h (by omega)) (fun h hh => hrate h (by omega))
    have hprev := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - p / 16 by linarith)
    rw [pow_succ]
    push_cast
    have hn : 0 ≤ p * Real.pi * H * δ := by positivity
    linarith

open Real Filter

/-- The number of attempts used at lag k, or equivalently
the floor of k divided by 200 times the base-two logarithm of k. -/
noncomputable def attempts (k : ℝ) : ℕ := ⌊k * log 2 / (200 * log k)⌋₊

/-- Quantitative form of the O(k⁻²⁵) estimate with contamination ratio k⁻³⁰. -/
theorem packet_decay {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ k : ℝ in atTop, (1 - η)^(attempts k) + 4 * Real.pi * attempts k * (k^30)⁻¹
      ≤ (1 + 4 * Real.pi) * (k^25)⁻¹ := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (31200 / (η * log 2)))] with k hk hl hd
  have hk' : 0 < k := by linarith
  have hl' : 0 < log k := by linarith
  have ha : 31200 ≤ log k * (η * log 2) := (div_le_iff₀ (by positivity)).mp hd
  have hb := pow_div_factorial_le_exp (log k) hl'.le 3
  rw [exp_log hk'] at hb
  norm_num [Nat.factorial] at hb
  have hsmall : (attempts k : ℝ) ≤ k := by
    apply (Nat.floor_le (by positivity : 0 ≤ k * log 2 / (200 * log k))).trans
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hk'.le
  have hlarge : 25 * log k ≤ (attempts k : ℝ) * η := by
    have hc : 5200 * (log k)^2 ≤ k * η * log 2 := by
      linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (log k)),
        mul_le_mul_of_nonneg_right hb (show 0 ≤ η * log 2 by positivity)]
    have hd' : 26 * log k ≤ (k * log 2 / (200 * log k)) * η := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have he : k * log 2 / (200 * log k) < (attempts k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith [mul_le_mul_of_nonneg_right he.le hη.le]
  have he : (1 - η)^(attempts k) ≤ (k^25)⁻¹ := by
    calc
      _ ≤ (Real.exp (-η))^(attempts k) := pow_le_pow_left₀ (by linarith)
        (by linarith [Real.add_one_le_exp (-η)]) _
      _ = Real.exp (↑(attempts k) * (-η)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-((25 : ℕ) * log k)) := by
        rw [Real.exp_le_exp]
        push_cast
        linarith
      _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hk']
  have hc : (attempts k : ℝ) * (k^30)⁻¹ ≤ (k^25)⁻¹ := by
    have hs : (attempts k : ℝ) ≤ k^5 := hsmall.trans (by
      simpa using (pow_le_pow_right₀ hk (by decide : 1 ≤ 5)))
    exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (k^30)⁻¹)).trans_eq
      (by field_simp)
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * Real.pi by positivity)]

#print axioms packet_decay
#print axioms switches_le
#print axioms forbidden_word
#print axioms word_bound
#print axioms packet_bound
#print axioms trial_bound
#print axioms earlier_duration
#print axioms contamination_bound
#print axioms iterate_trials

end RandomChords.Packet
