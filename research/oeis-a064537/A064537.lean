import OMAStatements.S_oeis_a064537

/-!
# A064537 · Restrictions on omitted labels, partial results
LDJAI with OpenAI Codex. Conjecture by Klaus Strassburger, OEIS A064537.
Statement by @jsnider3. Based on the following upstream Lean sources
at lefttosolve2/open-math-agents commit 26f3666d4833d07288b0b4b0cdb682abc6872c5b.
* @RoaringRagnar, reductions/oeis-a064537.R1.lean, PR 78239
  (row lemmas, seed construction, small cases and final bijection assembly).
* @Kay0k1, proofs/oeis-a064537.R1.H1.lean, PR 101568
  (RacerSwap.next, label and lemmas through reach).
See also @czm111111 on the seed parametrization and residue prefixes.
New arguments begin with rigid. No unconditional permutation claim.
-/

/-!
# Block swaps and an arithmetic stopping problem
At stage k follow the label at the left-block position k+d. Two ordinary
swaps change (k,d) to (k+2,d-3), preserving 3k+2d. At the boundary d=1
or 2, three swaps change it to (k+3,k+d-4). Thus the new scalar is 5z
when the old one was 3z+1, and 5z+3 when it was 3z+2. An offset of three
delivers the label to a fixed position.
-/
namespace OMA.R_oeis_a064537_R1
open OMA.S_oeis_a064537

lemma swap_involutive (k n : ℕ) : P k (P k n) = n := by
  unfold P
  split <;> split_ifs <;> omega

lemma row_injective (k : ℕ) : Function.Injective (B k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro x y h
    have he := ih h
    simpa only [swap_involutive] using congrArg (P (k+1)) he

lemma row_positive (k n : ℕ) (hn : 0 < n) : 0 < B k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold P
    split_ifs <;> omega

lemma stabilized (k n : ℕ) (h : n ≤ k) : B k n = a n := by
  induction k with
  | zero => simp_all [a]
  | succ k ih =>
    by_cases hn : n ≤ k
    · rw [B, show P (k+1) n = n by simp [P,show ¬(k+1+1 ≤ n) by omega,show ¬(2*(k+1)+1 ≤ n) by omega]]
      exact ih hn
    · have : n=k+1 := by omega
      subst n
      rfl

lemma untouched (k n : ℕ) (h : 3*k < n) : B k n = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [B, show P (k+1) n=n by
      unfold P; split_ifs <;> omega]
    exact ih (by omega)


end OMA.R_oeis_a064537_R1
namespace RacerSwap
open OMA.S_oeis_a064537 OMA.R_oeis_a064537_R1

def next (n : ℕ) := if n%3=1 then 5*(n/3) else 5*(n/3)+3
def label (k d : ℕ) := B (k-1) (k+d)

theorem first (k d : ℕ) (hk : 4≤k) (hd : 0 < d) (hu : d≤k) :
    B k (2*k+d) = label k d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  simp only [label,Nat.succ_sub_one,B]
  congr 1
  unfold P
  split_ifs <;> omega

theorem ordinary (k d : ℕ) (hk : 4≤k) (hd : 3≤d) (hu : d≤k) :
    label (k+2) (d-3) = label k d := by
  change B (k+1) ((k+2)+(d-3)) = _
  rw [B,←first k d hk (by omega) hu]
  congr 1
  unfold P
  split_ifs <;> omega

theorem boundary (k d : ℕ) (hk : 4≤k) (hd : 0 < d) (hu : d≤2) :
    label (k+3) (k+d-4) = label k d := by
  change B (k+2) ((k+3)+(k+d-4)) = _
  rw [B,B,←first k d hk hd (by omega)]
  congr 1
  unfold P
  split_ifs <;> omega

theorem fixed (k : ℕ) : a (k+2)=label (k+2) 0 := by
  change B (k+2) (k+2) = B (k+1) (k+2+0)
  rw [B, Nat.add_zero, show P (k+2) (k+2)=k+2 by unfold P; split_ifs <;> omega]

theorem reach (j k d : ℕ) (hk : 4≤k) (hd : 0 < d) (hu : d≤k)
    (stop : next^[j] (3*k+2*d)%3=0) : ∃ i, 0 < i ∧ a i=label k d := by
  induction j generalizing k d with
  | zero =>
    change (3*k+2*d)%3=0 at stop
    induction d using Nat.strong_induction_on generalizing k with
    | h d ih =>
      have h3 : 3≤d := by omega
      rw [←ordinary k d hk h3 hu]
      by_cases eq : d=3
      · subst d
        exact ⟨k+2,by omega,fixed k⟩
      · apply ih (d-3) (by omega) (k+2) (by omega) (by omega) (by omega)
        omega
  | succ j prev =>
    induction d using Nat.strong_induction_on generalizing k with
    | h d ih =>
      by_cases h3 : 3≤d
      · rw [←ordinary k d hk h3 hu]
        by_cases eq : d=3
        · subst d
          exact ⟨k+2,by omega,fixed k⟩
        · apply ih (d-3) (by omega) (k+2) (by omega) (by omega) (by omega)
          rwa [show 3*(k+2)+2*(d-3)=3*k+2*d by omega]
      · rw [←boundary k d hk hd (by omega)]
        apply prev (k+3) (k+d-4) (by omega) (by omega) (by omega)
        rw [Function.iterate_succ_apply] at stop
        have he : next (3*k+2*d)=3*(k+3)+2*(k+d-4) := by
          unfold next
          split_ifs <;> omega
        rwa [←he]

end RacerSwap


namespace Miss
open OMA.S_oeis_a064537 OMA.R_oeis_a064537_R1 RacerSwap

def seen (n : ℕ) := ∃ i, 0 < i ∧ a i = n
def seed (n : ℕ) := 2*n+1-(n+2)/3
def live (n : ℕ) := ∀ j : ℕ, next^[j] n % 3 ≠ 0

set_option maxRecDepth 4096 in
theorem avoid (n : ℕ) (hn : 0 < n) (miss : ¬ seen n) : live (seed n) := by
  intro j hj
  apply miss
  by_cases small : n ≤ 11
  · unfold seen
    interval_cases n <;> first
        | contradiction
        | exact ⟨1,by decide,by decide⟩
        | exact ⟨11,by decide,by decide⟩
        | exact ⟨2,by decide,by decide⟩
        | exact ⟨5,by decide,by decide⟩
        | exact ⟨3,by decide,by decide⟩
        | exact ⟨6,by decide,by decide⟩
        | exact ⟨4,by decide,by decide⟩
        | exact ⟨21,by decide,by decide⟩
        | exact ⟨36,by decide,by decide⟩
        | exact ⟨15,by decide,by decide⟩
        | exact ⟨10,by decide,by decide⟩
  · let s := (n+2)/3
    let d := n-2*s-1
    have hs : 4 ≤ s := by dsimp [s]; omega
    have h1 : 3*(s-1) < n := by dsimp [s]; omega
    have h2 : n ≤ 3*s := by dsimp [s]; omega
    have hd : 0 < d := by dsimp [d]; omega
    have hdu : d ≤ s+1 := by dsimp [d]; omega
    rw [show seed n = 3*(s+1)+2*d by unfold seed; dsimp [s,d]; omega] at hj
    obtain ⟨i,hi,eq⟩ := reach j (s+1) d (by omega) hd hdu hj
    have hsuc : s-1+1=s := by omega
    have swap : P s (s+1+d)=n := by
      unfold P; dsimp [d]; split_ifs <;> omega
    have he : B s (s+1+d)=n := by
      calc B s (s+1+d) = B (s-1) (P s (s+1+d)) := by
              conv_lhs => rw [← hsuc]; unfold B
              simp only [hsuc]
           _ = n := by rw [swap,untouched _ _ h1]
    exact ⟨i,hi,eq.trans (by simpa [label] using he)⟩

end Miss
namespace Miss
open OMA.S_oeis_a064537 OMA.R_oeis_a064537_R1 RacerSwap

lemma nz {x : ℕ} (h : live x) : x%3 ≠ 0 := h 0
lemma tailLive {x : ℕ} (h : live x) : live (next x) :=
  fun j => by simpa only [Function.iterate_succ_apply] using h (j+1)

/-- An integer quantity multiplied by 5/3 forever must be zero. -/
lemma rigid (u : ℕ → ℕ) (hu : ∀ i, 3*u (i+1) = 5*u i) : u 0 = 0 := by
  have div (k i : ℕ) : 3^k ∣ u i := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      have hc : Nat.Coprime (3^(k+1)) 5 := (by decide : Nat.Coprime 3 5).pow_left _
      apply hc.dvd_of_dvd_mul_left
      rw [← hu i, pow_succ']
      exact Nat.mul_dvd_mul_left _ (ih (i+1))
  by_contra h
  exact (Nat.lt_pow_self (by decide : 1 < 3) (n := u 0)).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (div (u 0) 0))

lemma no_three (x y z : ℕ) (hx : live x) (hy : live y) (hz : live z)
    (lt : x < y) (ap : x+z = 2*y) : False := by
  have step (a b c : ℕ) (ha : live a) (hb : live b) (hc : live c)
      (h : a < b ∧ a+c = 2*b) :
      (next a < next b ∧ next a + next c = 2*next b) ∧
        3*(next b-next a) = 5*(b-a) := by
    have := nz ha
    have := nz hb
    have := nz hc
    unfold next
    split_ifs <;> omega
  let X := fun n => next^[n] x
  let Y := fun n => next^[n] y
  let Z := fun n => next^[n] z
  have chain (n : ℕ) : live (X n) ∧ live (Y n) ∧ live (Z n) ∧
      X n < Y n ∧ X n + Z n = 2*Y n := by
    induction n with
    | zero => exact ⟨hx,hy,hz,lt,ap⟩
    | succ n ih =>
      obtain ⟨a,b,c,d⟩ := ih
      simp only [X,Y,Z,Function.iterate_succ_apply']
      exact ⟨tailLive a,tailLive b,tailLive c,(step _ _ _ a b c d).1⟩
  have eq := rigid (fun i => Y i - X i) (by
    intro i
    obtain ⟨a,b,c,d⟩ := chain i
    simp only [X,Y,Function.iterate_succ_apply']
    exact (step _ _ _ a b c d).2)
  change y-x=0 at eq
  omega

lemma no_two (x : ℕ) (hx : live x) (hy : live (x+2)) : False := by
  have step (b : ℕ) (h : live b ∧ live (b+2)) :
      (live (next b) ∧ live (next b+2)) ∧ 3*(2*next b-1) = 5*(2*b-1) := by
    have u := nz h.1
    have v := nz h.2
    refine ⟨⟨tailLive h.1, ?_⟩,?_⟩
    · rw [show next b+2 = next (b+2) by unfold next; split_ifs <;> omega]
      exact tailLive h.2
    · unfold next; split_ifs <;> omega
  have chain (n : ℕ) : live (next^[n] x) ∧ live (next^[n] x+2) := by
    induction n with
    | zero => exact ⟨hx,hy⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step _ ih).1
  have eq := rigid (fun i => 2*next^[i] x-1) (by
    intro i
    rw [Function.iterate_succ_apply']
    exact (step _ (chain i)).2)
  change 2*x-1=0 at eq
  have := nz hx
  omega

lemma triple (x d : ℕ) (hx : 0 < x) (hd : 0 < d)
    (aligned : d % 3 = 0 ∨ x % 3 + d % 3 = 2) :
    seen x ∨ seen (x+d) ∨ seen (x+2*d) := by
  by_contra! h
  apply no_three _ _ _ (avoid x hx h.1) (avoid (x+d) (by omega) h.2.1)
    (avoid (x+2*d) (by omega) h.2.2)
  · unfold seed; omega
  · unfold seed; omega

/-- Every arithmetic progression of five positive labels meets the range. -/
theorem five (x d : ℕ) (hx : 0 < x) (hd : 0 < d) :
    seen x ∨ seen (x+d) ∨ seen (x+2*d) ∨ seen (x+3*d) ∨ seen (x+4*d) := by
  by_cases h : d%3 = 0 ∨ x%3 + d%3 = 2
  · rcases triple x d hx hd h with e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
  by_cases h' : (x+d)%3 + d%3 = 2
  · have t := triple (x+d) d (by omega) hd (.inr h')
    rw [show x+d+d=x+2*d by omega,show x+d+2*d=x+3*d by omega] at t
    exact .inr (t.imp_right (fun k => k.imp_right Or.inl))
  have t := triple (x+2*d) d (by omega) hd (.inr (by omega))
  rw [show x+2*d+d=x+3*d by omega,show x+2*d+2*d=x+4*d by omega] at t
  exact .inr (.inr t)

/-- A local restriction on gaps in the range. -/
theorem adjacent (x : ℕ) (h : x % 3 ≠ 0) : seen x ∨ seen (x+1) := by
  by_contra! m
  have z := avoid (x+1) (by omega) m.2
  rw [show seed (x+1) = seed x + 2 by unfold seed; omega] at z
  exact no_two _ (avoid x (by omega) m.1) z

theorem bounded_gaps (x : ℕ) :
    seen x ∨ seen (x+1) ∨ seen (x+2) := by
  by_cases h : x%3=0
  · exact .inr (adjacent (x+1) (by omega))
  · exact (adjacent x h).imp_right Or.inl

#print axioms five
#print axioms adjacent
#print axioms bounded_gaps

/-- Matching residue words force divisibility of the initial difference. -/
theorem match_div (t u v : ℕ) (h : ∀ k < t, next^[k] u % 3 = next^[k] v % 3) :
    3^t ∣ v-u := by
  induction t generalizing u v with
  | zero => simp
  | succ t ih =>
    have base : u%3 = v%3 := h 0 (by omega)
    have b := ih (next u) (next v) (by
      intro k hk
      simpa only [Function.iterate_succ_apply] using h (k+1) (by omega))
    have eq : 3*(next v-next u) = 5*(v-u) := by unfold next; split_ifs <;> omega
    apply ((by decide : Nat.Coprime 3 5).pow_left (t+1)).dvd_of_dvd_mul_left
    rw [← eq, pow_succ']
    exact Nat.mul_dvd_mul_left _ b

lemma orbit_live {x : ℕ} (h : live x) (i : ℕ) : live (next^[i] x) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact tailLive ih

lemma step_up {x : ℕ} (h : live x) : x < next x ∧ 3*next x < 5*x := by
  have a := nz h
  have b := nz (tailLive h)
  unfold next at *
  split_ifs at * <;> omega

/-- A forbidden region for repetitions, starting anywhere in the residue word. -/
theorem delay (x : ℕ) (h : live x) (i j t : ℕ) (lt : i < j)
    (same : ∀ k < t, next^[i+k] x % 3 = next^[j+k] x % 3) :
    3^(t+j) < 5^j*x := by
  have inc : StrictMono (fun n => next^[n] x) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact (step_up (orbit_live h n)).1
  have rise : next^[i] x < next^[j] x := inc lt
  have bound (n : ℕ) : 3^n*next^[n] x ≤ 5^n*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ',Function.iterate_succ_apply',Nat.mul_assoc, Nat.mul_assoc]
      calc
        _ ≤ 3^n*(5*next^[n] x) := Nat.mul_le_mul_left _ (step_up (orbit_live h n)).2.le
        _ = 5*(3^n*next^[n] x) := Nat.mul_left_comm _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ ih
  have div := match_div t (next^[i] x) (next^[j] x) (by
    intro k hk
    simpa only [Nat.add_comm i k,Nat.add_comm j k,Function.iterate_add_apply] using same k hk)
  have low := Nat.le_of_dvd (Nat.sub_pos_of_lt rise) div
  have pos := nz (orbit_live h i)
  rw [pow_add,Nat.mul_comm]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show 3^t < next^[j] x by omega)
    (Nat.pow_pos (by decide : 0 < 3))) (bound j)

/-- Pad the residue word with zero from the first stopping time. -/
def symbol (x i : ℕ) : ℕ :=
  if ∀ l < i, next^[l] x % 3 ≠ 0 then next^[i] x % 3 else 0

def early (x : ℕ) : Prop :=
  ∃ i j t : ℕ, i < j ∧ 5^j*x ≤ 3^(t+j) ∧
    ∀ k < t, symbol x (i+k) = symbol x (j+k)

theorem early_iff (x : ℕ) : early x ↔ ¬ live x := by
  constructor
  · rintro ⟨i,j,t,lt,b,s⟩ h
    apply (delay x h i j t lt ?_).not_ge b
    intro k hk
    have a (m : ℕ) : symbol x m = next^[m] x % 3 :=
      if_pos (fun l _ => h l)
    simpa only [a] using s k hk
  · intro h
    unfold live at h
    push Not at h
    obtain ⟨r,hr⟩ := h
    let t := 5^(r+2)*x
    refine ⟨r+1,r+2,t,by omega,?_,?_⟩
    · have u := Nat.lt_pow_self (by decide : 1 < 3) (n := t+(r+2))
      change t ≤ _
      omega
    · intro k hk
      have z (m : ℕ) (hm : r < m) : symbol x m = 0 :=
        if_neg (fun p => p r hm hr)
      rw [z _ (by omega),z _ (by omega)]

theorem from_repetition (hyp : ∀ n : ℕ, 0 < n → early (seed n)) :
    type_of% @OMA.S_oeis_a064537.main := by
  refine ⟨fun n hn => row_positive n n hn, ?_, ?_⟩
  · intro i _ j _ he
    apply row_injective (max i j)
    rwa [stabilized _ _ (le_max_left i j), stabilized _ _ (le_max_right i j)]
  · intro n hn
    change seen n
    by_contra miss
    exact (early_iff _).mp (hyp n hn) (avoid n hn miss)

#print axioms early_iff
#print axioms delay
#print axioms from_repetition
end Miss
