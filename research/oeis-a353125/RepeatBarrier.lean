import Reduction
namespace OMA.S_oeis_a353125
open Set

def rankAt (i : ℕ) := (prev i).count (v i) + 1

theorem large_rank {m r : ℕ} (h : (r : ℕ∞) < (reps m).encard) :
    ∃ i ∈ reps m, r+2 ≤ rankAt i := by
  by_contra! neg
  have lo (i : ℕ) (hi : i ∈ reps m) : 2 ≤ rankAt i := by
    have := List.count_pos_iff.mpr hi.1
    unfold rankAt
    omega
  let f := fun i => rankAt i - 2
  have hf : MapsTo f (reps m) (Finset.range r : Set ℕ) := by
    intro i hi
    have := neg i hi
    have := lo i hi
    apply Finset.mem_range.mpr
    unfold f
    omega
  have fi : InjOn f (reps m) := by
    intro i hi j hj he
    have he' : rankAt i = rankAt j := by
      have := lo i hi
      have := lo j hj
      unfold f at he
      omega
    have eq : rankAt i * v i = rankAt j * v j := (rep_eq hi).trans (rep_eq hj).symm
    rw [he'] at eq
    exact reps_inj m hi hj (Nat.mul_left_cancel (by have := lo j hj;omega) eq)
  apply (not_le.mpr h)
  simpa only [Set.encard_coe_eq_coe_finsetCard,Finset.card_range] using
    Set.encard_le_encard_of_injOn hf fi

theorem parent {n r : ℕ} (h : (r : ℕ∞) < (reps (2^n)).encard) :
    ∃ j < n, ∃ s : ℕ, (s : ℕ∞) < M (2^j) ∧ n+r*r ≤ j+s*s := by
  obtain ⟨i,hi,hr⟩ := large_rank h
  have he : rankAt i * v i = 2^n := rep_eq hi
  have hd : v i ∣ 2^n := ⟨rankAt i,he.symm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨j,hj,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have lt := rep_lt hi
  rw [eq] at lt he
  have hj' : j < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
  have e : rankAt i = 2^(n-j) := by
    apply Nat.mul_right_cancel (show 0 < 2^j by exact Nat.pow_pos (by decide))
    rw [he,← pow_add,Nat.sub_add_cancel hj]
  refine ⟨j,hj',rankAt i - 1,?_,?_⟩
  · have hv : (rankAt i : ℕ∞) ≤ M (v i) := visits_le i
    rw [eq] at hv
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hv
  · have h1 := Nat.lt_two_pow_self (n:=n-j)
    let s := rankAt i - 1
    have h2 : r+1 ≤ s := by unfold s;omega
    have h3 : r*r ≤ r*s := Nat.mul_le_mul_left _ (by omega)
    have h4 := Nat.mul_le_mul_right s h2
    rw [Nat.succ_mul] at h4
    change n + r*r ≤ j+s*s
    have : n-j ≤ s := by unfold s;omega
    omega

theorem cutoff (b : ℕ) (h : ∀ n ≥ b, news (2^n) = ∅) :
    ∃ c : ℕ, ∀ n > c, ¬∃ i, v i = 2^n := by
  let B := b+2
  let F (n : ℕ) := A000607 (2^n) + 2^n
  let C := (Finset.range B).sup (fun n => n + F n * F n)
  have bound (n r : ℕ) (hr : (r : ℕ∞) < M (2^n)) : n + r*r ≤ C := by
    induction n using Nat.strong_induction_on generalizing r with
    | h n ih =>
      by_cases e : n < B
      · have hc : M (2^n) ≤ (F n : ℕ∞) := by
          unfold F
          rw [Nat.cast_add]
          by_cases eq : 2^n = 2
          · rw [eq]
            exact seed_bound.trans (add_le_add le_rfl (by decide +kernel))
          · exact finite_bound eq
        have le : r ≤ F n := (Nat.cast_lt.mp (hr.trans_le hc)).le
        exact (Nat.add_le_add_left (Nat.mul_le_mul le le) n).trans
          (Finset.le_sup (f:=fun n => n + F n * F n) (Finset.mem_range.mpr e))
      · have nn : 2^n ≠ 2 := by have := Nat.lt_two_pow_self (n:=n);unfold B at e;omega
        rw [balance nn,← novel_card,h n (by unfold B at e;omega),Set.encard_empty,zero_add] at hr
        obtain ⟨j,hj,s,hs,hp⟩ := parent hr
        exact hp.trans (ih j hj s hs)
  refine ⟨C,?_⟩
  rintro n hn ⟨i,hi⟩
  have pos : 0 < M (2^n) := Set.encard_pos.mpr ⟨i+1,Nat.succ_pos _,hi⟩
  have hb := bound n 0 (by simpa using pos)
  omega

theorem infinitely_many_novel_returns (h : Claim) :
    ∀ b : ℕ, ∃ n ≥ b, (news (2^n)).Nonempty := by
  intro b
  by_contra! he
  obtain ⟨c,hc⟩ := cutoff b he
  exact hc (c+2) (by omega) (powers_iff.mp h _ (by omega))
#print axioms cutoff
#print axioms infinitely_many_novel_returns
end OMA.S_oeis_a353125
