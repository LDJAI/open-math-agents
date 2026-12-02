import OMAStatements.S_arxiv_2210_11184

/-!
# Nonexistence of the three-layer Johnson code with quotient spectrum 0, 2, 3

Credit: @LDJAI. Source: Mogilnykh and Vorob'ev, Theorem 8(3) and Section 5
of arXiv:2210.11184. The numbers in the heading are eigenvalue indices.

A second eigenfunction of the layer space is a sum of harmonic pair weights.
Its square still belongs to that space. The through-point sums of the square
are constant, forcing equal row energies. Its degree-four coefficient H is
an up-lift from triples. Incidence gives (n-6)||H||² ≤ ||DH||², whereas
the quartic identity and equal row energies give ||DH||² < 4||H||² for
n ≥ 11. The three smaller orders are eliminated by intersection numbers.

The identities are proved for arbitrary ground sets by grouping polynomial
terms by their support. The final finite enumeration is checked by the kernel.
-/

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

def monomial (t s : Finset α) : ℚ := if t ⊆ s then 1 else 0

/-- A statistic of the restriction to s is a sum of terms involving at most d points. -/
def Local (d : ℕ) (f : Finset α → ℚ) : Prop :=
  ∃ c : Finset α → ℚ, (∀ t, d < t.card → c t = 0) ∧
    ∀ s, f s = ∑ t, c t * monomial t s

theorem local_atom (d : ℕ) (t : Finset α) (h : t.card ≤ d) (r : ℚ) :
    Local d (fun s => r * monomial t s) := by
  classical
  refine ⟨fun u => if u = t then r else 0, ?_, ?_⟩
  · intro u hu
    simp [show u ≠ t by intro e; subst u; omega]
  · intro s
    simp [ite_mul, Finset.sum_ite_eq']

theorem local_sum {ι : Type*} (a : Finset ι) (d : ℕ) (f : ι → Finset α → ℚ)
    (h : ∀ i ∈ a, Local d (f i)) : Local d (fun s => ∑ i ∈ a, f i s) := by
  classical
  have hex (i : ↥a) := (h i i.property : Local d (f i))
  unfold Local at hex
  choose c hs he using hex
  refine ⟨fun t => ∑ i : ↥a, c i t, ?_, ?_⟩
  · intro t ht
    simp [fun i => hs i t ht]
  · intro s
    dsimp only
    rw [← a.sum_coe_sort]
    simp_rw [fun i : ↥a => he i s, sum_mul]
    exact sum_comm

theorem local_add {d : ℕ} {f g : Finset α → ℚ} (hf : Local d f) (hg : Local d g) :
    Local d (fun s => f s + g s) := by
  obtain ⟨c,hc,ec⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨fun t => c t+b t, fun t ht => by simp [hc t ht,hb t ht], ?_⟩
  intro s
  simp [ec,eb,add_mul,sum_add_distrib]

theorem local_scale {d : ℕ} {f : Finset α → ℚ} (r : ℚ) (hf : Local d f) :
    Local d (fun s => r * f s) := by
  obtain ⟨c,hc,ec⟩ := hf
  refine ⟨fun t => r*c t, fun t ht => by simp [hc t ht], ?_⟩
  intro s
  simp [ec,mul_sum,mul_assoc]

theorem local_zero_of_small {d : ℕ} {f : Finset α → ℚ} (hf : Local d f)
    (hz : ∀ s, s.card ≤ d → f s = 0) (s : Finset α) : f s = 0 := by
  classical
  obtain ⟨c,hc,ec⟩ := hf
  have z : ∀ t : Finset α, c t = 0 := by
    intro t
    induction t using Finset.strongInductionOn
    rename_i t ih
    
    by_cases ht : d < t.card
    · exact hc t ht
    · have h0 := hz t (by omega)
      rw [ec] at h0
      rw [Finset.sum_eq_single t] at h0
      · simpa [monomial] using h0
      · intro u _ hne
        by_cases hsub : u ⊆ t
        · rw [ih u (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩), zero_mul]
        · simp [monomial,hsub]
      · simp
  simp [ec,z]
theorem local_mono {d e : ℕ} {f : Finset α → ℚ} (h : d ≤ e) (hf : Local d f) :
    Local e f := by
  obtain ⟨c,hc,ec⟩ := hf
  exact ⟨c, fun t ht => hc t (lt_of_le_of_lt h ht), ec⟩

theorem local_const (r : ℚ) : Local (α := α) 0 (fun _ => r) := by
  simpa [monomial] using local_atom (α := α) 0 ∅ (by simp) r

theorem local_guard {d : ℕ} {f : Finset α → ℚ} (a : α) (hf : Local d f) :
    Local (d+1) (fun s => if a ∈ s then f s else 0) := by
  classical
  obtain ⟨c,hc,ec⟩ := hf
  let g (t s : Finset α) := c t * monomial (insert a t) s
  have hg (t : Finset α) : Local (d+1) (g t) := by
    by_cases ht : t.card ≤ d
    · apply local_atom
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ht)
    · simpa [g, hc t (by omega)] using local_mono (Nat.zero_le (d+1)) (local_const (α := α) 0)
  have h := local_sum univ (d+1) g (fun t _ => hg t)
  convert h using 1
  funext s
  by_cases ha : a ∈ s <;> simp [g,monomial,ec,Finset.insert_subset_iff,ha]

theorem local_index {d : ℕ} (f : α → Finset α → ℚ) (hf : ∀ i, Local d (f i)) :
    Local (d+1) (fun s => ∑ i ∈ s, f i s) := by
  classical
  have h := local_sum univ (d+1) (fun i s => if i ∈ s then f i s else 0)
    (fun i _ => local_guard i (hf i))
  simpa [Finset.sum_ite_mem] using h

theorem local_product {d e : ℕ} {f g : Finset α → ℚ} (hf : Local d f) (hg : Local e g) :
    Local (d+e) (fun s => f s*g s) := by
  classical
  obtain ⟨c,hc,ec⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  let v (t u s : Finset α) := (c t*b u)*monomial (t ∪ u) s
  have hv (t u : Finset α) : Local (d+e) (v t u) := by
    by_cases ht : t.card ≤ d
    · by_cases hu : u.card ≤ e
      · apply local_atom
        exact (card_union_le t u).trans (Nat.add_le_add ht hu)
      · simpa [v,hb u (by omega)] using local_mono (Nat.zero_le (d+e)) (local_const (α := α) 0)
    · simpa [v,hc t (by omega)] using local_mono (Nat.zero_le (d+e)) (local_const (α := α) 0)
  have h := local_sum univ (d+e) (fun t s => ∑ u, v t u s)
    (fun t _ => local_sum univ (d+e) (v t) (fun u _ => hv t u))
  convert h using 1
  funext s
  rw [ec,eb,sum_mul]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  by_cases ht : t ⊆ s <;> by_cases hu : u ⊆ s <;>
    simp [v,monomial,Finset.union_subset_iff,ht,hu]

def sliceSum (k : ℕ) (g : Finset α → ℚ) (s : Finset α) : ℚ :=
  ∑ t ∈ s.powersetCard k, g t

theorem local_sliceSum (k : ℕ) (g : Finset α → ℚ) : Local k (sliceSum k g) := by
  classical
  refine ⟨fun t => if t.card = k then g t else 0, ?_, ?_⟩
  · intro t ht; simp [show t.card ≠ k by omega]
  · intro s
    change (∑ t ∈ s.powersetCard k, g t) = _
    rw [← Fintype.sum_ite_mem (s.powersetCard k)]
    apply sum_congr rfl
    intro t _
    by_cases h : t.card = k <;> by_cases hu : t ⊆ s <;> simp [monomial, h, hu, mem_powersetCard]

end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]
abbrev Fn (α : Type*) := Finset α → ℚ
def up (f : Fn α) (s : Finset α) : ℚ := ∑ i ∈ s, f (s.erase i)
def down (f : Fn α) (s : Finset α) : ℚ := ∑ i ∈ sᶜ, f (insert i s)
def swapSum (f : Fn α) (s : Finset α) : ℚ :=
  ∑ i ∈ s, ∑ j ∈ sᶜ, f (insert j (s.erase i))

theorem down_up (f : Fn α) (s : Finset α) :
    down (up f) s = (sᶜ.card : ℚ)*f s + swapSum f s := by
  classical
  unfold down up swapSum
  calc
    _ = ∑ j ∈ sᶜ, (f s + ∑ i ∈ s, f (insert j (s.erase i))) := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_compl.mp hj
      rw [sum_insert hj',erase_insert hj']
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [erase_insert_of_ne (show j ≠ i by grind)]
    _ = _ := by rw [sum_add_distrib, sum_comm (s := sᶜ) (t := s)]; simp

theorem up_down (f : Fn α) (s : Finset α) :
    up (down f) s = (s.card : ℚ)*f s + swapSum f s := by
  classical
  unfold down up swapSum
  calc
    _ = ∑ i ∈ s, (f s + ∑ j ∈ sᶜ, f (insert j (s.erase i))) := by
      apply sum_congr rfl
      intro i hi
      have he : (s.erase i)ᶜ = insert i sᶜ := by ext x; by_cases hx : x = i <;> simp [hx]
      dsimp only
      rw [he,sum_insert (by simpa using hi),insert_erase hi]
    _ = _ := by simp [sum_add_distrib]

theorem incidenceComm (f : Fn α) (s : Finset α) :
    down (up f) s = up (down f) s + ((Fintype.card α : ℚ)-2*(s.card : ℚ))*f s := by
  rw [down_up,up_down]
  have h : sᶜ.card + s.card = Fintype.card α := Finset.card_compl_add_card s
  have hr : (sᶜ.card : ℚ) + (s.card : ℚ) = Fintype.card α := by exact_mod_cast h
  linear_combination hr * f s

def level (k : ℕ) : Finset (Finset α) := univ.powersetCard k

@[simp] theorem mem_level {k : ℕ} {s : Finset α} : s ∈ level k ↔ s.card = k := by
  simp [level]

def inner (k : ℕ) (f g : Fn α) : ℚ := ∑ s ∈ level k, f s*g s

theorem inner_self_nonneg (k : ℕ) (f : Fn α) : 0 ≤ inner k f f := by
  apply Finset.sum_nonneg
  intro s _
  exact mul_self_nonneg _

theorem adjoint (k : ℕ) (f g : Fn α) :
    inner (k+1) (up f) g = inner k f (down g) := by
  classical
  unfold inner up down
  simp_rw [sum_mul, mul_sum]
  let hi : Finset (Finset α × α) := ((level (k+1)) ×ˢ univ).filter (fun p => p.2 ∈ p.1)
  let lo : Finset (Finset α × α) := ((level k) ×ˢ univ).filter (fun p => p.2 ∉ p.1)
  have mhi (p : Finset α × α) : p ∈ hi ↔ p.1.card = k+1 ∧ p.2 ∈ p.1 := by simp [hi]
  have mlo (p : Finset α × α) : p ∈ lo ↔ p.1.card = k ∧ p.2 ∉ p.1 := by simp [lo]
  calc
    _ = ∑ p ∈ hi, f (p.1.erase p.2)*g p.1 := by
      exact (sum_finset_product' hi (level (k+1)) (fun s => s) (fun p => by simp [hi])).symm
    _ = ∑ p ∈ lo, f p.1 * g (insert p.2 p.1) := by
      refine sum_bij' (fun p _ => (p.1.erase p.2,p.2)) (fun p _ => (insert p.2 p.1,p.2)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hc,hm⟩ := (mhi p).mp hp
        apply (mlo _).mpr
        simp [card_erase_of_mem hm,hc]
      · intro p hp
        obtain ⟨hc,hm⟩ := (mlo p).mp hp
        apply (mhi _).mpr
        simp [card_insert_of_notMem hm,hc]
      · intro p hp
        simp [insert_erase ((mhi p).mp hp).2]
      · intro p hp
        simp [erase_insert ((mlo p).mp hp).2]
      · intro p hp
        simp [insert_erase ((mhi p).mp hp).2]
    _ = _ := by
      exact sum_finset_product' (f := fun t i => f t * g (insert i t)) lo (level k) (fun s => sᶜ) (fun p => by simp [lo])

theorem inner_comm (k : ℕ) (f g : Fn α) : inner k f g = inner k g f := by
  simp only [inner,mul_comm]

theorem inner_congr_r {k : ℕ} (f : Fn α) {g h : Fn α}
    (he : ∀ s, s.card = k → g s = h s) : inner k f g = inner k f h := by
  apply sum_congr rfl
  intro s hs
  rw [he s (mem_level.mp hs)]

theorem lowerBound (a : Fn α) (hn : 6 ≤ Fintype.card α) :
    ((Fintype.card α : ℚ)-6)*inner 4 (up a) (up a) ≤
      inner 3 (down (up a)) (down (up a)) := by
  let N : ℚ := (Fintype.card α : ℚ)-6
  have hn' : 0 ≤ N := by dsimp [N]; exact_mod_cast (Int.sub_nonneg.mpr (by exact_mod_cast hn) : 0 ≤ (Fintype.card α : ℤ)-6)
  let b := up (down a)
  have eq3 (s : Finset α) (hs : s.card = 3) :
      down (up a) s = b s + N*a s := by
    rw [incidenceComm,hs]
    dsimp [N,b]; norm_num
  have en : inner 4 (up a) (up a) = inner 3 a (down (up a)) := adjoint 3 a (up a)
  have eb : inner 3 b a = inner 2 (down a) (down a) := adjoint 2 (down a) a
  have hl : inner 3 (down (up a)) (down (up a)) - N*inner 3 a (down (up a)) =
      inner 3 b b + N*inner 3 b a := by
    unfold inner
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    rw [eq3 s (mem_level.mp hs)]
    ring
  rw [en]
  change N * _ ≤ _
  have hba : 0 ≤ inner 3 b a := eb.symm ▸ inner_self_nonneg 2 (down a)
  linarith [inner_self_nonneg 3 b, mul_nonneg hn' hba]

end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

def haf (w : α → α → ℚ) (i j k l : α) : ℚ :=
  w i j * w k l + w i k * w j l + w i l * w j k

def wedge (w : α → α → ℚ) (i j k : α) : ℚ :=
  w i j * w i k + w i j * w j k + w i k * w j k

end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem slice3_0 (g : Finset α → ℚ)  :
    sliceSum 3 g (∅ : Finset α) = 0 := by
  have he : ((∅ : Finset α) : Finset α).powersetCard 3 = ∅ := powersetCard_eq_empty.mpr (by simp [])
  simp [sliceSum,he]

theorem slice4_0 (g : Finset α → ℚ)  :
    sliceSum 4 g (∅ : Finset α) = 0 := by
  have he : ((∅ : Finset α) : Finset α).powersetCard 4 = ∅ := powersetCard_eq_empty.mpr (by simp [])
  simp [sliceSum,he]

theorem slice3_1 (g : Finset α → ℚ) {a : α}  :
    sliceSum 3 g {a} = 0 := by
  have he : ({a} : Finset α).powersetCard 3 = ∅ := powersetCard_eq_empty.mpr (by simp [])
  simp [sliceSum,he]

theorem slice4_1 (g : Finset α → ℚ) {a : α}  :
    sliceSum 4 g {a} = 0 := by
  have he : ({a} : Finset α).powersetCard 4 = ∅ := powersetCard_eq_empty.mpr (by simp [])
  simp [sliceSum,he]

theorem slice3_2 (g : Finset α → ℚ) {a b : α} (hab : a ≠ b) :
    sliceSum 3 g {a,b} = 0 := by
  have he : ({a,b} : Finset α).powersetCard 3 = ∅ := powersetCard_eq_empty.mpr (by simp [hab, hab.symm])
  simp [sliceSum,he]

theorem slice4_2 (g : Finset α → ℚ) {a b : α} (hab : a ≠ b) :
    sliceSum 4 g {a,b} = 0 := by
  have he : ({a,b} : Finset α).powersetCard 4 = ∅ := powersetCard_eq_empty.mpr (by simp [hab, hab.symm])
  simp [sliceSum,he]

theorem slice3_3 (g : Finset α → ℚ) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sliceSum 3 g {a,b,c} = g {a,b,c} := by
  have he : ({a,b,c} : Finset α).card = 3 := by simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  have hp := powersetCard_self ({a,b,c} : Finset α)
  rw [he] at hp
  simp [sliceSum,hp]

theorem slice4_3 (g : Finset α → ℚ) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sliceSum 4 g {a,b,c} = 0 := by
  have he : ({a,b,c} : Finset α).powersetCard 4 = ∅ := powersetCard_eq_empty.mpr (by simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm])
  simp [sliceSum,he]

theorem slice3_4 (g : Finset α → ℚ) {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sliceSum 3 g {a,b,c,d} = g {a,b,c} + g {a,b,d} + g {a,c,d} + g {b,c,d} := by
  have hset0 : ({a,b,c} : Finset α) ≠ {a,b,d} := by
    intro e
    have he : c ∈ ({a,b,c} : Finset α) := by simp
    rw [e] at he
    simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at he
  have hset1 : ({a,b,c} : Finset α) ≠ {a,c,d} := by
    intro e
    have he : b ∈ ({a,b,c} : Finset α) := by simp
    rw [e] at he
    simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at he
  have hset2 : ({a,b,c} : Finset α) ≠ {b,c,d} := by
    intro e
    have he : a ∈ ({a,b,c} : Finset α) := by simp
    rw [e] at he
    simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at he
  have hset3 : ({a,b,d} : Finset α) ≠ {a,c,d} := by
    intro e
    have he : b ∈ ({a,b,d} : Finset α) := by simp
    rw [e] at he
    simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at he
  have hset4 : ({a,b,d} : Finset α) ≠ {b,c,d} := by
    intro e
    have he : a ∈ ({a,b,d} : Finset α) := by simp
    rw [e] at he
    simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at he
  have hset5 : ({a,c,d} : Finset α) ≠ {b,c,d} := by
    intro e
    have he : a ∈ ({a,c,d} : Finset α) := by simp
    rw [e] at he
    simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at he
  have hp : ({a,b,c,d} : Finset α).powersetCard 3 = {{a,b,c},{a,b,d},{a,c,d},{b,c,d}} := by
    symm
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm, mem_powersetCard, Finset.insert_subset_iff]
    · simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm, Finset.card_powersetCard, hset0, hset0.symm, hset1, hset1.symm, hset2, hset2.symm, hset3, hset3.symm, hset4, hset4.symm, hset5, hset5.symm]
  simp [add_assoc, hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm, sliceSum, hp, hset0, hset0.symm, hset1, hset1.symm, hset2, hset2.symm, hset3, hset3.symm, hset4, hset4.symm, hset5, hset5.symm]

theorem slice4_4 (g : Finset α → ℚ) {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sliceSum 4 g {a,b,c,d} = g {a,b,c,d} := by
  have he : ({a,b,c,d} : Finset α).card = 4 := by simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm]
  have hp := powersetCard_self ({a,b,c,d} : Finset α)
  rw [he] at hp
  simp [sliceSum,hp]
end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

def edgeSum (w : α → α → ℚ) (s : Finset α) : ℚ :=
  (∑ i ∈ s, ∑ j ∈ s, w i j)/2
def sqEdge (w : α → α → ℚ) (s : Finset α) : ℚ :=
  edgeSum (fun i j => (w i j)^2) s
def wedgeSet (w : α → α → ℚ) (s : Finset α) : ℚ :=
  ((edgeSum w s)^2-sqEdge w s)/2
def hSet (w : α → α → ℚ) (s : Finset α) : ℚ :=
  ((edgeSum w s)^2-up (fun t => sqEdge w t / 2 + 2*wedgeSet w t) s)/2

theorem wedgeTriple (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) {i j k : α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wedgeSet w {i,j,k} = wedge w i j k := by
  simp [wedgeSet,edgeSum,sqEdge,wedge,hz,hij,hik,hjk,hs j i,hs k i,hs k j]
  ring

theorem hafFour (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) {i j k l : α} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    hSet w {i,j,k,l} = haf w i j k l := by
  have ne := And.intro hij.symm (And.intro hik.symm (And.intro hil.symm (And.intro hjk.symm (And.intro hjl.symm hkl.symm))))
  simp [hSet,up,wedgeSet,edgeSum,sqEdge,haf,hz,hij,hik,hil,hjk,hjl,hkl,ne.1,ne.2.1,
    ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2.1,ne.2.2.2.2.2,Finset.erase_insert_of_ne,
    hs j i,hs k i,hs l i,hs k j,hs l j,hs l k]
  ring

theorem row3 (w : α → α → ℚ) (hz : ∀ i, w i i = 0) (hrow : ∀ i, ∑ j, w i j = 0)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ x ∈ ({a,b,c} : Finset α)ᶜ, w a x) = -(w a b + w a c) := by
  have h := sum_add_sum_compl ({a,b,c} : Finset α) (w a)
  have hh : (∑ x ∈ ({a,b,c} : Finset α), w a x) = w a b+w a c := by simp [hab,hac,hbc,hz]
  rw [hh,hrow] at h
  linarith

theorem downH (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) (hrow : ∀ i, ∑ j, w i j = 0) (s : Finset α) (hc : s.card = 3) :
    down (hSet w) s = -2*wedgeSet w s := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
  rw [wedgeTriple w hs hz hab hac hbc]
  let t : Finset α := {a,b,c}
  have eq (x : α) (hx : x ∈ tᶜ) : hSet w (insert x t) =
      w a b*w c x + w a c*w b x + w b c*w a x := by
    have hh : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [t, not_or] using hx
    rw [show insert x t = {x,a,b,c} by rfl, hafFour w hs hz hh.1 hh.2.1 hh.2.2 hab hac hbc]
    simp only [haf,hs x a,hs x b,hs x c]
    ring
  change (∑ x ∈ tᶜ, hSet w (insert x t)) = _
  rw [sum_congr rfl eq]
  simp only [sum_add_distrib,← mul_sum]
  have ea := row3 w hz hrow hab hac hbc
  have eb := row3 w hz hrow hab.symm hbc hac
  have ec := row3 w hz hrow hac.symm hbc.symm hab
  have tb : ({b,a,c} : Finset α) = t := by ext x; simp [t,or_comm,or_left_comm]
  have tc : ({c,a,b} : Finset α) = t := by ext x; simp [t,or_comm,or_left_comm]
  rw [tb,hs b a] at eb
  rw [tc,hs c a,hs c b] at ec
  rw [ec,eb,ea]
  unfold wedge
  ring

end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

def rowEnergy (w : α → α → ℚ) (i : α) (s : Finset α) : ℚ := ∑ j ∈ s, (w i j)^2
def cross (w : α → α → ℚ) (i j : α) (s : Finset α) : ℚ :=
  (∑ k ∈ s, w i k*w j k)-2*(w i j)^2
def defect (w : α → α → ℚ) (s : Finset α) : ℚ :=
  8*sliceSum 4 (fun t => (hSet w t)^2) s + (-8)*sliceSum 3 (fun t => (wedgeSet w t)^2) s +
  (-1)*(∑ i ∈ s, rowEnergy w i s)^2 + 10*(∑ i ∈ s, (rowEnergy w i s)^2) +
  (-2)*(∑ i ∈ s, ∑ j ∈ s, if i=j then 0 else (cross w i j s)^2)

theorem localSq {d : ℕ} {f : Finset α → ℚ} (h : Local d f) :
    Local (d+d) (fun s => (f s)^2) := by simpa only [pow_two] using local_product h h

theorem localRow (w : α → α → ℚ) (i : α) : Local 1 (rowEnergy w i) :=
  local_index _ (fun j => local_const _)

private theorem localDefect (w : α → α → ℚ) : Local 4 (defect w) := by
  have lcross (i j : α) : Local 1 (cross w i j) := by
    unfold cross
    simp only [sub_eq_add_neg]
    exact local_add (local_index _ (fun k => local_const _)) (local_mono (by decide : 0 ≤ 1) (local_const _))
  unfold defect
  refine local_add (local_add (local_add (local_add ?_ ?_) ?_) ?_) ?_
  · exact local_scale _ (local_sliceSum _ _)
  · exact local_scale _ (local_mono (by decide : 3 ≤ 4) (local_sliceSum _ _))
  · exact local_scale _ (localSq (local_index _ (localRow w)))
  · exact local_scale _ (local_mono (by decide : 3 ≤ 4) (local_index _ (fun i => localSq (localRow w i))))
  · apply local_scale
    apply local_index; intro i; apply local_index; intro j
    by_cases h : i=j
    · simpa [h] using local_mono (by decide : 0 ≤ 2) (local_const (α := α) 0)
    · simpa [h] using localSq (lcross i j)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem normIdentity (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) (s : Finset α) : defect w s = 0 := by
  classical
  apply local_zero_of_small (localDefect w)
  intro u hu
  have sizes : u.card = 0 ∨ u.card = 1 ∨ u.card = 2 ∨ u.card = 3 ∨ u.card = 4 := by omega
  rcases sizes with h|h|h|h|h
  · rw [card_eq_zero.mp h]
    simp [defect,slice4_0,slice3_0]
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    unfold defect
    rw [slice3_1 _ ,slice4_1 _ ]
    simp [rowEnergy,cross,hSet,up,wedgeSet,edgeSum,sqEdge,hz,erase_insert_of_ne] <;> ring
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
    unfold defect
    rw [slice3_2 _ hab,slice4_2 _ hab]
    simp [rowEnergy,cross,hSet,up,wedgeSet,edgeSum,sqEdge,hz,erase_insert_of_ne,hab,hab.symm,hs b a] <;> ring
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp h
    unfold defect
    rw [slice3_3 _ hab hac hbc,slice4_3 _ hab hac hbc]
    simp [rowEnergy,cross,hSet,up,wedgeSet,edgeSum,sqEdge,hz,erase_insert_of_ne,hab,hac,hbc,hab.symm,hac.symm,hbc.symm,hs b a,hs c a,hs c b] <;> ring
  · obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp h
    unfold defect
    rw [slice3_4 _ hab hac had hbc hbd hcd,slice4_4 _ hab hac had hbc hbd hcd]
    simp [rowEnergy,cross,hSet,up,wedgeSet,edgeSum,sqEdge,hz,erase_insert_of_ne,hab,hac,had,hbc,hbd,hcd,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm,hs b a,hs c a,hs d a,hs c b,hs d b,hs d c] <;> ring

end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Core exclusion in the Johnson graph, in terms of the harmonic pair weights. -/
theorem noUniformLift (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) (hrow : ∀ i, ∑ j, w i j = 0)
    (hn : 11 ≤ Fintype.card α) (r : ℚ) (hr : 0 < r) (hu : ∀ i, rowEnergy w i univ = r)
    (a : Fn α) (ha : ∀ s, s.card = 4 → hSet w s = up a s) : False := by
  classical
  let H := hSet w
  have h4 : inner 4 (up a) (up a) = sliceSum 4 (fun t => (H t)^2) univ := by
    unfold inner sliceSum level
    apply sum_congr rfl
    intro t ht
    rw [← ha t (mem_powersetCard.mp ht).2]
    simp [H,pow_two]
  have hd (s : Finset α) (hs3 : s.card = 3) : down (up a) s = -2*wedgeSet w s := by
    rw [← downH w hs hz hrow s hs3]
    unfold down
    apply sum_congr rfl
    intro i hi
    exact (ha _ (by rw [card_insert_of_notMem (mem_compl.mp hi), hs3])).symm
  have h3 : inner 3 (down (up a)) (down (up a)) =
      4*sliceSum 3 (fun t => (wedgeSet w t)^2) univ := by
    unfold inner sliceSum level
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [hd t (mem_powersetCard.mp ht).2]
    ring
  have e := lowerBound a (by omega : 6 ≤ Fintype.card α)
  rw [h3,h4] at e
  have z := normIdentity w hs hz univ
  let k : ℚ := Fintype.card α
  have k11 : (11 : ℚ) ≤ k := by dsimp [k]; exact_mod_cast hn
  unfold defect at z
  simp only [hu,sum_const,card_univ,nsmul_eq_mul] at z
  have pos : 0 < k*(k-10)*r^2 := by
    have hk : 0 < k := by linarith
    have hk' : 0 < k-10 := by linarith
    exact mul_pos (mul_pos hk hk') (sq_pos_of_pos hr)
  have nn : 0 ≤ ∑ i, ∑ j, (if i=j then (0 : ℚ) else (cross w i j univ)^2) := by
    apply sum_nonneg; intro i _; apply sum_nonneg; intro j _; split <;> positivity
  have hh : 0 ≤ sliceSum 4 (fun t => (hSet w t)^2) univ := by
    apply sum_nonneg; intro t _; positivity
  change (k-6)*sliceSum 4 (fun t => (hSet w t)^2) univ ≤ _ at e
  change 8*_ + -8*_ + -1*(k*r)^2 + 10*(k*r^2) + -2*_ = 0 at z
  nlinarith [mul_nonneg (show 0 ≤ k-10 by linarith) hh]
end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

def linSum (g : α → ℚ) (s : Finset α) := ∑ a ∈ s, g a
def msize (s : Finset α) : ℚ := s.card
def incident (w : α → α → ℚ) (d : α → ℚ) (s : Finset α) : ℚ :=
  ∑ a ∈ s, ∑ b ∈ s, w a b*d a
def val3 (w : α → α → ℚ) (d v : α → ℚ) (t : Finset α) : ℚ :=
  (2*edgeSum w t + linSum v t)*linSum d t
def momentResidue (w : α → α → ℚ) (d v : α → ℚ) (s : Finset α) : ℚ :=
  2*sliceSum 3 (val3 w d v) s +
  (-2)*(msize s-2)*(linSum d s*linSum v s) +
  (-1)*((msize s-2)*(msize s-3))*linSum (fun a => d a*v a) s +
  (-4)*(msize s-3)*incident w d s + (-4)*edgeSum w s*linSum d s

theorem localLin (f : α → ℚ) : Local 1 (linSum f) := local_index _ (fun _ => local_const _)
theorem local_card_sub (c : ℚ) : Local 1 (fun s : Finset α => msize s-c) := by
  have h := local_add (localLin (fun (_ : α) => (1 : ℚ))) (local_mono (by decide : 0 ≤ 1) (local_const (-c)))
  simpa [msize,linSum,sub_eq_add_neg] using h

theorem localEdge (w : α → α → ℚ) : Local 2 (edgeSum w) := by
  unfold edgeSum
  have h := local_scale (1/2 : ℚ) (local_index _ (fun (i : α) => localLin (w i)))
  simpa [edgeSum,linSum,div_eq_mul_inv,mul_comm] using h

private theorem localMoment (w : α → α → ℚ) (d v : α → ℚ) : Local 3 (momentResidue w d v) := by
  unfold momentResidue
  simp only [mul_assoc]
  refine local_add (local_add (local_add (local_add ?_ ?_) ?_) ?_) ?_
  · exact local_scale _ (local_sliceSum _ _)
  · exact local_scale _ (local_product (local_card_sub _) (local_product (localLin d) (localLin v)))
  · exact local_scale _ (local_product (local_card_sub _) (local_product (local_card_sub _) (localLin _)))
  · exact local_scale _ (local_product (local_card_sub _) (local_index _ (fun i => localLin (fun j => w i j*d i))))
  · exact local_scale _ (local_product (localEdge w) (localLin d))

theorem tripleMoment (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) (d v : α → ℚ) (s : Finset α) : momentResidue w d v s = 0 := by
  classical
  apply local_zero_of_small (localMoment w d v)
  intro u hu
  have sizes : u.card = 0 ∨ u.card = 1 ∨ u.card = 2 ∨ u.card = 3 := by omega
  rcases sizes with h|h|h|h
  · rw [card_eq_zero.mp h]; simp [momentResidue,slice3_0,incident,linSum,edgeSum]
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    unfold momentResidue
    rw [slice3_1 _ ]
    simp [msize,val3,linSum,edgeSum,incident,hz] <;> ring
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
    unfold momentResidue
    rw [slice3_2 _ hab]
    simp [msize,val3,linSum,edgeSum,incident,hz,hab,hab.symm,hs b a] <;> ring
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp h
    unfold momentResidue
    rw [slice3_3 _ hab hac hbc]
    simp [msize,val3,linSum,edgeSum,incident,hz,hab,hac,hbc,hab.symm,hac.symm,hbc.symm,hs b a,hs c a,hs c b] <;> ring

end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]
def pointMass (g : Fn α) (i : α) : ℚ := ∑ s ∈ level 4, if i ∈ s then g s else 0
def pt (i : α) (s : Finset α) : ℚ := if s = {i} then 1 else 0

set_option maxRecDepth 5000 in
theorem up3_pt (i : α) (s : Finset α) (h : s.card = 4) :
    up (up (up (pt i))) s = if i ∈ s then 6 else 0 := by
  classical
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp h
  by_cases ha : i = a
  · subst i
    simp [up,erase_insert_of_ne,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm]
    simp [pt,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm] <;> norm_num
  by_cases hb : i = b
  · subst i
    simp [up,erase_insert_of_ne,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm]
    simp [pt,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm] <;> norm_num
  by_cases hc : i = c
  · subst i
    simp [up,erase_insert_of_ne,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm]
    simp [pt,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm] <;> norm_num
  by_cases hd : i = d
  · subst i
    simp [up,erase_insert_of_ne,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm]
    simp [pt,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm] <;> norm_num
  simp [up,erase_insert_of_ne,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm,ha,hb,hc,hd,Ne.symm ha,Ne.symm hb,Ne.symm hc,Ne.symm hd]
  simp [pt,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hcd,hcd.symm,ha,hb,hc,hd,Ne.symm ha,Ne.symm hb,Ne.symm hc,Ne.symm hd] <;> norm_num

set_option maxRecDepth 5000 in
theorem down3_mass (g : Fn α) (i : α) : down (down (down g)) {i} = 6*pointMass g i := by
  classical
  have e := adjoint 3 (up (up (pt i))) g
  rw [adjoint 2,adjoint 1] at e
  have one : inner 1 (pt i) (down (down (down g))) = down (down (down g)) {i} := by
    simp [inner,pt,ite_mul,sum_ite_eq',mem_level]
  rw [one] at e
  rw [← e]
  unfold inner pointMass
  rw [mul_sum]; apply sum_congr rfl; intro s hs
  rw [up3_pt i s (mem_level.mp hs)]
  split <;> simp_all

set_option maxRecDepth 5000 in
def rest (i j : α) : Finset α := ({i,j} : Finset α)ᶜ
set_option maxRecDepth 5000 in
def exclusive (g : Fn α) (i j : α) := ∑ s ∈ (level 4).filter (fun s => i ∈ s ∧ j ∉ s), g s

set_option maxRecDepth 5000 in
theorem exclusive_eq (g : Fn α) {i j : α} (hij : i ≠ j) :
    exclusive g i j = ∑ t ∈ (rest i j).powersetCard 3, g (insert i t) := by
  classical
  symm
  refine sum_bij (fun t _ => insert i t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    have ⟨hh,hc⟩ := mem_powersetCard.mp ht
    have hi : i ∉ t := fun h => (mem_compl.mp (hh h)) (by simp)
    have hj : j ∉ t := fun h => (mem_compl.mp (hh h)) (by simp)
    simp [hc,hi,hj,hij.symm]
  · intro u hu v hv he
    have huu : i ∉ u := fun h => (mem_compl.mp ((mem_powersetCard.mp hu).1 h)) (by simp)
    have hvv : i ∉ v := fun h => (mem_compl.mp ((mem_powersetCard.mp hv).1 h)) (by simp)
    simpa [erase_insert huu,erase_insert hvv] using congrArg (fun t : Finset α => t.erase i) he
  · intro q hq
    have ⟨h4,hi,hj⟩ := mem_filter.mp hq
    refine ⟨q.erase i,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase hi⟩
    · intro x hx
      have hx' := mem_erase.mp hx
      simp [rest,hx'.1,show x ≠ j by intro e; subst x; exact hj hx'.2]
    · rw [card_erase_of_mem hi,mem_level.mp h4]

set_option maxRecDepth 5000 in
theorem mass_diff (g : Fn α) {i j : α} (hij : i ≠ j) :
    pointMass g i - pointMass g j =
      ∑ t ∈ (rest i j).powersetCard 3, (g (insert i t)-g (insert j t)) := by
  classical
  have a : pointMass g i - pointMass g j = exclusive g i j - exclusive g j i := by
    unfold pointMass exclusive
    simp only [sum_filter,← sum_sub_distrib]
    apply sum_congr rfl; intro s _
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj]
  rw [a,exclusive_eq g hij,exclusive_eq g hij.symm,show rest j i = rest i j by simp [rest,pair_comm],sum_sub_distrib]

end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem edge_insert (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) {i : α} {s : Finset α} (hi : i ∉ s) :
    edgeSum w (insert i s) = edgeSum w s + linSum (w i) s := by
  unfold edgeSum linSum
  simp only [sum_insert hi,hz,zero_add,sum_add_distrib,hs _ i]
  ring

theorem rest_sum (f : α → ℚ) {i j : α} (h : i ≠ j) :
    (∑ a ∈ rest i j, f a) = (∑ a, f a)-f i-f j := by
  have e := sum_add_sum_compl ({i,j} : Finset α) f
  have he : (∑ a ∈ ({i,j} : Finset α), f a) = f i+f j := by simp [h]
  rw [he] at e
  dsimp [rest]
  linarith

theorem regularRows (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) (hrow : ∀ i, ∑ j, w i j = 0) (hn : 9 ≤ Fintype.card α)
    (hm : ∀ i j, pointMass (fun s => (edgeSum w s)^2) i = pointMass (fun s => (edgeSum w s)^2) j)
    (i j : α) : rowEnergy w i univ = rowEnergy w j univ := by
  classical
  by_cases hij : i=j
  · subst j; rfl
  let d (a : α) := w i a-w j a
  let v (a : α) := w i a+w j a
  let s := rest i j
  have D : linSum d s = 0 := by
    dsimp [linSum,s]
    rw [rest_sum d hij]
    simp [d,sum_sub_distrib,hrow,hz,hs j i]
  have K : incident w d s = -(linSum (fun a => d a*v a) s) := by
    unfold incident linSum
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_mul,rest_sum _ hij,hrow]
    simp only [v,hs a i,hs a j]
    ring
  have E : linSum (fun a => d a*v a) s = rowEnergy w i univ - rowEnergy w j univ := by
    unfold linSum rowEnergy
    rw [rest_sum _ hij,← sum_sub_distrib]
    dsimp only [d,v]
    have e (a : α) : (w i a-w j a)*(w i a+w j a) = w i a^2-w j a^2 := by ring
    simp only [e,hz,hs j i]
    ring
  have dz (t : Finset α) (ht : t ∈ s.powersetCard 3) :
      (edgeSum w (insert i t))^2 - (edgeSum w (insert j t))^2 = val3 w d v t := by
    have ht' := (mem_powersetCard.mp ht).1
    have ni : i ∉ t := fun h => (mem_compl.mp (ht' h)) (by simp)
    have nj : j ∉ t := fun h => (mem_compl.mp (ht' h)) (by simp)
    rw [edge_insert w hs hz ni,edge_insert w hs hz nj]
    simp only [val3,d,v,linSum,sum_add_distrib,sum_sub_distrib]
    ring
  have dm := mass_diff (fun t => (edgeSum w t)^2) hij
  rw [hm i j,sub_self] at dm
  have A : sliceSum 3 (val3 w d v) s = 0 := by
    change (∑ t ∈ s.powersetCard 3, val3 w d v t) = _
    rw [← sum_congr rfl dz]
    exact dm.symm
  have mcard : s.card + 2 = Fintype.card α := by
    simpa [s,rest,hij] using card_compl_add_card ({i,j} : Finset α)
  have hcast : (s.card : ℚ) + 2 = Fintype.card α := by exact_mod_cast mcard
  have m : 7 ≤ msize s := by unfold msize; exact_mod_cast (show 7 ≤ s.card by omega)
  have z := tripleMoment w hs hz d v s
  unfold momentResidue at z
  rw [A,D,K,E] at z
  have prod : (msize s-3)*(msize s-6)*(rowEnergy w i univ-rowEnergy w j univ) = 0 := by
    linarith only [z]
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero (by linarith) (by linarith)))
end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

def EigenAt (k : ℕ) (t : ℚ) (f : Fn α) := ∀ s, s.card = k → swapSum f s = t*f s

theorem down_scalar {k : ℕ} {f g : Fn α} {t : ℚ}
    (h : ∀ s, s.card = k+1 → f s = t*g s) (s : Finset α) (hs : s.card = k) :
    down f s = t*down g s := by
  unfold down
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  apply h
  simp [card_insert_of_notMem (mem_compl.mp hi),hs]

theorem spectral_up {k : ℕ} {t : ℚ} {f : Fn α} (h : EigenAt k t f)
    (s : Finset α) (hs : s.card = k) :
    up (down f) s = (t + k)*f s := by
  rw [up_down,h s hs,hs]; ring

theorem descend {k : ℕ} {t : ℚ} {f : Fn α} (h : EigenAt (k+1) t f) :
    EigenAt k (t - ((Fintype.card α : ℚ)-2*k-1)) (down f) := by
  intro s hs
  have e := down_scalar (t := t + ((k+1 : ℕ) : ℚ)) (spectral_up h) s hs
  rw [down_up] at e
  have he := card_compl_add_card s
  rw [hs] at he
  have cast : (sᶜ.card : ℚ)+(k : ℚ)=Fintype.card α := by exact_mod_cast he
  push_cast at e
  linear_combination e - cast * down f s

theorem singleton_swap (f : Fn α) (i : α) :
    swapSum f {i} = (∑ j, f {j}) - f {i} := by
  classical
  simp only [swapSum,sum_singleton,erase_singleton,insert_empty_eq]
  have h : ({i} : Finset α)ᶜ = univ.erase i := by ext x; simp
  rw [h,eq_sub_iff_add_eq]
  exact sum_erase_add _ _ (mem_univ i)

theorem singleton_zero {t : ℚ} {f : Fn α} (h : EigenAt 1 t f)
    (hneg : t ≠ -1) (hconst : t ≠ (Fintype.card α : ℚ)-1) (i : α) : f {i} = 0 := by
  classical
  have he (j : α) : (t+1)*f {j} = ∑ x, f {x} := by
    have hj := h {j} (by simp)
    rw [singleton_swap] at hj
    linarith
  have hval (j : α) : f {j} = f {i} := by
    exact mul_left_cancel₀ (show t+1 ≠ 0 by intro hz; apply hneg; linarith) ((he j).trans (he i).symm)
  have e := he i
  simp_rw [hval] at e
  simp at e
  rcases e with e|e
  · exfalso; apply hconst; linarith
  · exact e

theorem descend3_zero {t : ℚ} {f : Fn α} (h : EigenAt 4 t f)
    (hn : 8 ≤ Fintype.card α)
    (ht : t = 2*(Fintype.card α : ℚ)-14 ∨ t = (Fintype.card α : ℚ)-10) (i : α) :
    down (down (down f)) {i} = 0 := by
  have n8 : (8 : ℚ) ≤ Fintype.card α := by exact_mod_cast hn
  apply singleton_zero (descend (descend (descend h))) <;> rcases ht with rfl|rfl <;> norm_num <;> linarith

/-- Lowering the second eigenfunction twice reconstructs its value on all four-sets. -/
theorem reconstruct {f : Fn α} (h : EigenAt 4 (2*(Fintype.card α : ℚ)-14) f)
    (s : Finset α) (hs : s.card = 4) :
    up (up (down (down f))) s = (Fintype.card α - (4 : ℚ))*(2*Fintype.card α-10)*f s := by
  have h3 : EigenAt 3 ((Fintype.card α : ℚ)-7) (down f) := by
    convert descend h using 1 <;> norm_num <;> ring
  have e1 := spectral_up h s hs
  have e2 : up (up (down (down f))) s = ((Fintype.card α : ℚ)-4)*up (down f) s := by
    unfold up at *
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hsi : (s.erase i).card = 3 := by simp [card_erase_of_mem hi,hs]
    have e := spectral_up h3 (s.erase i) hsi
    dsimp [up] at e
    linarith
  rw [e2,e1]
  push_cast
  ring
end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]
def shifted (t : ℚ) (f : Fn α) (s : Finset α) := swapSum f s-t*f s

theorem downCongr {k : ℕ} {f g : Fn α} (he : ∀ s, s.card = k+1 → f s = g s)
    (s : Finset α) (hc : s.card = k) : down f s = down g s := by
  simpa using down_scalar (t := (1 : ℚ)) (f := f) (g := g) (by simpa using he) s hc

theorem down_shift (k : ℕ) (t : ℚ) (f : Fn α) (s : Finset α) (hc : s.card = k) :
    down (shifted t f) s =
      shifted (t-((Fintype.card α : ℚ)-2*k-1)) (down f) s := by
  have hh (x : Finset α) (hx : x.card = k+1) :
      shifted t f x = up (down f) x - ((k+1 : ℕ)+t)*f x := by
    rw [shifted,up_down,hx]
    push_cast
    ring
  have e := downCongr hh s hc
  have dist (F G : Fn α) (u : ℚ) : down (fun x => F x - u*G x) s = down F s-u*down G s := by
    simp [down,sum_sub_distrib,mul_sum]
  rw [dist,down_up] at e
  have hcc := card_compl_add_card s
  rw [hc] at hcc
  have hr : (sᶜ.card : ℚ)+k = Fintype.card α := by exact_mod_cast hcc
  push_cast at e
  rw [e]
  unfold shifted
  linear_combination hr * down f s

theorem shifted_balanced (f : Fn α) (i j : α) :
    down (down (down (shifted (3*(Fintype.card α : ℚ)-16) f))) {i} =
    down (down (down (shifted (3*(Fintype.card α : ℚ)-16) f))) {j} := by
  let n : ℚ := Fintype.card α
  have e3 (s : Finset α) (h : s.card = 3) :
      down (shifted (3*n-16) f) s = shifted (2*n-9) (down f) s := by
    rw [down_shift 3 _ f _ h]
    apply congrArg (fun z => shifted z (down f) s); dsimp [n]; ring
  have e2 (s : Finset α) (h : s.card = 2) :
      down (down (shifted (3*n-16) f)) s = shifted (n-4) (down (down f)) s := by
    rw [downCongr e3 s h,down_shift 2 _ _ _ h]
    apply congrArg (fun z => shifted z (down (down f)) s); dsimp [n]; ring
  have e1 (x : α) : down (down (down (shifted (3*n-16) f))) {x} = ∑ a, down (down (down f)) {a} := by
    rw [downCongr e2 {x} (by simp),down_shift 1 _ _ _ (by simp),shifted,singleton_swap]
    dsimp [n]; ring
  exact (e1 i).trans (e1 j).symm
end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem neighbor_sum (f : Fn α) (s : Finset α) (hs : s.card = 4) :
    swapSum f s = ∑ t ∈ (level 4).filter (fun t => (s ∩ t).card = 3), f t := by
  classical
  let swap (p : α × α) := insert p.2 (s.erase p.1)
  have parts (p : α × α) (hp : p ∈ s ×ˢ sᶜ) :
      s \ swap p = {p.1} ∧ swap p \ s = {p.2} ∧ s ∩ swap p = s.erase p.1 := by
    have h := mem_product.mp hp
    have h1 := h.1
    have h2 := mem_compl.mp h.2
    have ne : p.1 ≠ p.2 := by grind
    dsimp [swap]
    refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton,mem_inter] <;> grind
  unfold swapSum
  rw [← sum_product s sᶜ (fun p => f (swap p))]
  refine sum_bij (fun p _ => swap p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have h := mem_product.mp hp
    have hx : p.2 ∉ s.erase p.1 := fun he => (mem_compl.mp h.2) (mem_of_mem_erase he)
    simp [swap,card_insert_of_notMem hx,card_erase_of_mem h.1,hs,
      show s ∩ insert p.2 (s.erase p.1) = s.erase p.1 from (parts p hp).2.2]
  · intro p hp q hq he
    have e := (parts p hp).1
    have e' := (parts p hp).2.1
    rw [he,(parts q hq).1] at e
    rw [he,(parts q hq).2.1] at e'
    exact Prod.ext (singleton_injective e.symm) (singleton_injective e'.symm)
  · intro t ht
    obtain ⟨h4,h3⟩ := mem_filter.mp ht
    replace h4 := mem_level.mp h4
    have cs := card_sdiff_add_card_inter s t
    have ct := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at ct
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (s \ t).card = 1 by omega)
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (t \ s).card = 1 by omega)
    have memi : i ∈ s \ t := hi.symm ▸ mem_singleton_self i
    have memj : j ∈ t \ s := hj.symm ▸ mem_singleton_self j
    refine ⟨(i,j),mem_product.mpr ⟨(mem_sdiff.mp memi).1,mem_compl.mpr (mem_sdiff.mp memj).2⟩,?_⟩
    ext x
    have hi' : x ∈ s ∧ x ∉ t ↔ x = i := by simpa [← mem_sdiff,hi]
    have hj' : x ∈ t ∧ x ∉ s ↔ x = j := by simpa [← mem_sdiff,hj]
    simp only [swap,mem_insert,mem_erase]
    grind

end JohnsonCertificate
end

section
open Matrix Polynomial
namespace JohnsonCertificate
abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ
abbrev Vec := Fin 3 → ℚ

theorem scalarMinus_apply (M : Mat) (t : ℚ) (v : Vec) (i : Fin 3) :
    ((Matrix.scalar (Fin 3) t - M) *ᵥ v) i = t*v i-(M *ᵥ v) i := by
  simp [Matrix.sub_mulVec,Matrix.scalar_apply]

theorem eigen_witness (A : Mat) {t : ℚ} (h : A.charpoly.eval t = 0) :
    ∃ v : Vec, v ≠ 0 ∧ ∀ i, (A *ᵥ v) i = t*v i := by
  rw [Matrix.eval_charpoly] at h
  obtain ⟨v,hv,e⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h
  refine ⟨v,hv,fun i => ?_⟩
  have ei := congrFun e i
  rw [scalarMinus_apply] at ei
  simpa using (sub_eq_zero.mp ei).symm

theorem shifted_surjective (A : Mat) {t : ℚ} (h : A.charpoly.eval t ≠ 0) (v : Vec) :
    ∃ u : Vec, ∀ i, (A *ᵥ u) i-t*u i = v i := by
  rw [Matrix.eval_charpoly] at h
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨u,he⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr unit) (-v)
  refine ⟨u,fun i => ?_⟩
  have ei := congrFun he i
  rw [scalarMinus_apply] at ei
  simp only [Pi.neg_apply] at ei
  linarith

end JohnsonCertificate
end

section
open Finset
open OMA.S_arxiv_2210_11184
namespace JohnsonCertificate
noncomputable section

def liftLayer {n : ℕ} (layer : Vertex n → Fin 3) (v : Fin 3 → ℚ) (s : Finset (Fin n)) : ℚ :=
  if h : s.card = 4 then v (layer ⟨s,h⟩) else 0

theorem quotient_action {n : ℕ} {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : HasQuotient layer M) (v : Fin 3 → ℚ) (s : Finset (Fin n)) (hs : s.card = 4) :
    swapSum (liftLayer layer v) s = ∑ j, (M (layer ⟨s,hs⟩) j : ℚ)*v j := by
  classical
  let x : Vertex n := ⟨s,hs⟩
  let P (t : Finset (Fin n)) := (s ∩ t).card = 3
  have equiv (y : Vertex n) : johnsonDist x y = 1 ↔ P y.val := by
    have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := s) (s₂ := y.val))
    dsimp [johnsonDist,x,P]
    omega
  have sums : (∑ t ∈ (level 4).filter P, liftLayer layer v t) =
      ∑ y : Vertex n, if P y.val then v (layer y) else 0 := by
    rw [Finset.sum_filter]
    have eq := Finset.sum_subtype (level (α := Fin n) 4) (F := (inferInstance : Fintype (Vertex n))) (p := fun (u : Finset (Fin n)) => u.card = 4)
      (fun _ => mem_level) (fun u => if P u then liftLayer layer v u else 0)
    change _ = ∑ y : {t : Finset (Fin n) // t.card = 4}, _
    rw [eq]
    apply sum_congr rfl
    intro y _
    simp [liftLayer,y.property]
  rw [neighbor_sum _ _ hs,sums]
  calc
    _ = ∑ y : Vertex n, ∑ j : Fin 3, if P y.val ∧ layer y = j then v j else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases hy : P y.val <;> simp [hy,Finset.sum_ite_eq]
    _ = ∑ j : Fin 3, ∑ y : Vertex n, if P y.val ∧ layer y = j then v j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      have e := hM x j
      rw [e]
      push_cast
      rw [← sum_filter]
      simp [equiv,x]
end
end JohnsonCertificate
end

section
open Finset OMA.S_arxiv_2210_11184 Polynomial Matrix
namespace JohnsonCertificate
noncomputable section
def targetPoly (n : ℕ) : ℤ[X] :=
  (X-C (theta n 0))*(X-C (theta n 2))*(X-C (theta n 3))
def ratM (M : Matrix (Fin 3) (Fin 3) ℤ) : Mat := M.map (Int.castRingHom ℚ)

theorem charAt {n : ℕ} {M : Matrix (Fin 3) (Fin 3) ℤ} (hc : M.charpoly = targetPoly n) (t : ℚ) :
    (ratM M).charpoly.eval t = (t-(4*n-16))*(t-(2*n-14))*(t-(n-10)) := by
  rw [ratM,Matrix.charpoly_map,hc]
  simp [targetPoly,theta]
  ring

theorem shiftedLift {n : ℕ} {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hm : HasQuotient layer M) {t : ℚ} (hn : (ratM M).charpoly.eval t ≠ 0) (v : Vec) :
    ∃ u : Fn (Fin n), ∀ s, s.card = 4 → shifted t u s = liftLayer layer v s := by
  obtain ⟨u,hu⟩ := shifted_surjective (ratM M) hn v
  refine ⟨liftLayer layer u,fun s hs => ?_⟩
  rw [shifted,quotient_action hm u s hs]
  simpa [liftLayer,hs,ratM,Matrix.mulVec,dotProduct] using hu (layer ⟨s,hs⟩)

theorem massCongr {α : Type*} [Fintype α] [DecidableEq α] {f g : Fn α}
    (h : ∀ s, s.card = 4 → f s = g s) (i : α) : pointMass f i = pointMass g i := by
  apply sum_congr rfl; intro s hs
  rw [h s (mem_level.mp hs)]

theorem layerBalanced {n : ℕ} {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hn : 8 ≤ n) (hm : HasQuotient layer M) (hc : M.charpoly = targetPoly n) (v : Vec) (i j : Fin n) :
    pointMass (liftLayer layer v) i = pointMass (liftLayer layer v) j := by
  have n8 : (8 : ℚ) ≤ n := by exact_mod_cast hn
  let T := 3*(n : ℚ)-16
  have nz : (ratM M).charpoly.eval T ≠ 0 := by
    rw [charAt hc]; dsimp [T]
    apply mul_ne_zero (mul_ne_zero _ _) _ <;> linarith
  obtain ⟨u,hu⟩ := shiftedLift hm nz v
  have e := shifted_balanced u i j
  rw [down3_mass,down3_mass] at e
  simp only [Fintype.card_fin] at e
  rw [← massCongr hu i,← massCongr hu j]
  dsimp [T]
  linarith only [e]

theorem layerUp {n : ℕ} {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hn : 8 ≤ n) (hm : HasQuotient layer M) (hc : M.charpoly = targetPoly n) (v : Vec) :
    ∃ u : Fn (Fin n), ∀ s, s.card=4 → up u s = liftLayer layer v s := by
  have n8 : (8 : ℚ) ≤ n := by exact_mod_cast hn
  have nz : (ratM M).charpoly.eval (-4) ≠ 0 := by
    rw [charAt hc]
    apply mul_ne_zero (mul_ne_zero _ _) _ <;> linarith
  obtain ⟨u,hu⟩ := shiftedLift hm nz v
  refine ⟨down u, fun s hs => ?_⟩
  rw [← hu s hs,shifted,up_down,hs]
  push_cast; ring

theorem layerEigen {n : ℕ} {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (sur : Function.Surjective layer) (hm : HasQuotient layer M) (hc : M.charpoly = targetPoly n) :
    ∃ v : Vec, EigenAt 4 (2*(n : ℚ)-14) (liftLayer layer v) ∧
      ∃ s, s.card=4 ∧ liftLayer layer v s ≠ 0 := by
  have root : (ratM M).charpoly.eval (2*(n : ℚ)-14) = 0 := by rw [charAt hc]; ring
  obtain ⟨v,vne,ev⟩ := eigen_witness (ratM M) root
  refine ⟨v,?_,?_⟩
  · intro s hs
    rw [quotient_action hm v s hs]
    simpa [liftLayer,hs,ratM,Matrix.mulVec,dotProduct] using ev (layer ⟨s,hs⟩)
  · obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by contrapose! vne; funext j; exact vne j
    obtain ⟨s,hs⟩ := sur j
    refine ⟨s.val,s.property,?_⟩
    rw [liftLayer,dif_pos s.property]
    change v (layer s) ≠ 0
    rw [hs]; exact hj
end
end JohnsonCertificate
end

section
open Finset
namespace JohnsonCertificate
variable {α : Type*} [DecidableEq α] [Fintype α]

def pairWeight (g : Fn α) (i j : α) : ℚ := if i=j then 0 else g {i,j}

theorem pairSymm (g : Fn α) (i j : α) : pairWeight g i j = pairWeight g j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [pairWeight,h,Ne.symm h,pair_comm]

theorem pairRow (g : Fn α) (i : α) : ∑ j, pairWeight g i j = down g {i} := by
  classical
  unfold pairWeight down
  rw [← Fintype.sum_ite_mem ({i} : Finset α)ᶜ]
  apply sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h,pair_comm]

theorem pairUp (g : Fn α) (s : Finset α) (hc : s.card = 4) :
    up (up g) s = 2*edgeSum (pairWeight g) s := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hc
  simp [up,edgeSum,pairWeight,erase_insert_of_ne,hab,hac,had,hbc,hbd,hcd,
    hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm, pair_comm]
  ring

theorem largeExclusion (hn : 11 ≤ Fintype.card α) (f : Fn α)
    (hf : EigenAt 4 (2*(Fintype.card α : ℚ)-14) f) (hne : ∃ s, s.card = 4 ∧ f s ≠ 0)
    (hbal : ∀ i j, pointMass (fun s => (f s)^2) i = pointMass (fun s => (f s)^2) j)
    (u : Fn α) (hu : ∀ s, s.card = 4 → up u s = (f s)^2) : False := by
  classical
  obtain ⟨s0,h4,hnz⟩ := hne
  let w := pairWeight (down (down f))
  have hs := pairSymm (down (down f))
  have hz (a : α) : w a a = 0 := by simp [w,pairWeight]
  have hrow (i : α) : ∑ j, w i j = 0 := by
    rw [show (∑ j, w i j) = _ from pairRow _ i]
    exact descend3_zero hf (by omega) (Or.inl rfl) i
  let K := ((Fintype.card α : ℚ)-4)*(2*Fintype.card α-10)/2
  have kpos : 0 < K := by
    have hh : (11 : ℚ) ≤ Fintype.card α := by exact_mod_cast hn
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have erep (s : Finset α) (h4 : s.card = 4) : edgeSum w s = K*f s := by
    have e := reconstruct hf s h4
    rw [pairUp _ s h4] at e
    dsimp [K,w]; linarith only [e]
  have scaleMass (i : α) : pointMass (fun s => (edgeSum w s)^2) i = K^2*pointMass (fun s => (f s)^2) i := by
    unfold pointMass
    rw [mul_sum]
    apply sum_congr rfl; intro s hs'
    dsimp only
    rw [erep s (mem_level.mp hs')]
    by_cases hi : i ∈ s <;> simp [hi,mul_pow]
  have hreg := regularRows w hs hz hrow (by omega) (fun i j => by rw [scaleMass,scaleMass,hbal i j])
  obtain ⟨i0,hi0⟩ := Finset.card_pos.mp (show 0 < s0.card by omega)
  let r := rowEnergy w i0 univ
  have hpos : 0 < r := by
    by_contra! hle
    have nonneg : 0 ≤ r := by apply sum_nonneg; intro a _; positivity
    have he : r=0 := le_antisymm hle nonneg
    have zero (i j : α) : w i j = 0 := by
      have h0 : rowEnergy w i univ = 0 := (hreg i i0).trans he
      have h := (sum_eq_zero_iff_of_nonneg (fun (b : α) (_ : b ∈ univ) => sq_nonneg (w i b))).mp h0 j (mem_univ j)
      by_contra hnz
      exact (pow_ne_zero 2 hnz) h
    have ez := erep s0 h4
    simp [edgeSum, zero] at ez
    exact ez.elim kpos.ne' hnz
  let corr (s : Finset α) := sqEdge w s/2 + 2*wedgeSet w s
  let a (s : Finset α) := (K^2*u s-corr s)/2
  apply noUniformLift w hs hz hrow hn r hpos (fun i => hreg i i0) a
  intro s hs4
  have ea : up a s = (K^2*up u s-up corr s)/2 := by
    simp [a,up,div_eq_mul_inv,sum_sub_distrib,← sum_mul,← mul_sum,sub_mul]
  rw [ea,hu s hs4,hSet,erep s hs4]
  change ((K*f s)^2-up corr s)/2 = _
  ring

end JohnsonCertificate
end

section
open Finset OMA.S_arxiv_2210_11184
namespace JohnsonCertificate
theorem excludesLargePartition {n : ℕ} {l : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hn : 11 ≤ n) (sur : Function.Surjective l) (hm : HasQuotient l M) (hc : M.charpoly = targetPoly n) : False := by
  obtain ⟨v,hf,hne⟩ := layerEigen sur hm hc
  let f := liftLayer l v
  let sq : Vec := fun j => (v j)^2
  have eq (s : Finset (Fin n)) (hs : s.card=4) : (f s)^2 = liftLayer l sq s := by
    simp [f,sq,liftLayer,hs]
  obtain ⟨u,hu⟩ := layerUp (by omega : 8 ≤ n) hm hc sq
  apply largeExclusion (f := f) (by simpa using hn) _ hne _ u _
  · simpa [f] using hf
  · intro i j
    rw [massCongr eq i,massCongr eq j]
    exact layerBalanced (by omega) hm hc sq i j
  · intro s hs; rw [hu s hs,eq s hs]
end JohnsonCertificate
end

section
open Finset OMA.S_arxiv_2210_11184
namespace JohnsonCertificate
noncomputable section
def cell {n : ℕ} (l : Vertex n → Fin 3) (i : Fin 3) : Finset (Vertex n) :=
  univ.filter (fun x => l x = i)

theorem cellPos {n : ℕ} {l : Vertex n → Fin 3} (h : Function.Surjective l) (i : Fin 3) :
    0 < (cell l i).card := by
  obtain ⟨x,hx⟩ := h i
  exact card_pos.mpr ⟨x,by simp [cell,hx]⟩

theorem vertexLevelSum {n : ℕ} {β : Type*} [AddCommMonoid β] (f : Finset (Fin n) → β) :
    (∑ s ∈ level 4, f s) = ∑ x : Vertex n, f x.val :=
  Finset.sum_subtype (p := fun s : Finset (Fin n) => s.card = 4)
    (F := (inferInstance : Fintype (Vertex n))) _ (fun _ => mem_level) _

theorem cellTotal {n : ℕ} (l : Vertex n → Fin 3) : ∑ i, (cell l i).card = n.choose 4 := by
  classical
  have et := sum_card_fiberwise_eq_card_filter (univ : Finset (Vertex n)) (univ : Finset (Fin 3)) l
  have ev := vertexLevelSum (n := n) (fun _ => (1 : ℕ))
  simpa [cell,level] using et.trans (by simpa [level] using ev.symm)

theorem rowSum {n : ℕ} {l : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hn : 8 ≤ n) (sur : Function.Surjective l) (hm : HasQuotient l M) (i : Fin 3) :
    ∑ j, M i j = 4*(n : ℤ)-16 := by
  classical
  obtain ⟨x,hx⟩ := sur i
  have e := quotient_action hm (fun _ => 1) x.val x.property
  have hs := x.property
  have hcomp := card_compl_add_card x.val
  rw [hs,Fintype.card_fin] at hcomp
  have hdeg : swapSum (liftLayer l (fun _ => (1 : ℚ))) x.val = 4*(n : ℚ)-16 := by
    unfold swapSum
    have v (a : Fin n) (ha : a ∈ x.val) (b : Fin n) (hb : b ∈ x.valᶜ) :
        liftLayer l (fun _ => (1 : ℚ)) (insert b (x.val.erase a)) = 1 := by
      have hba : b ∉ x.val.erase a := fun h => mem_compl.mp hb (mem_of_mem_erase h)
      simp [liftLayer,card_insert_of_notMem hba,card_erase_of_mem ha,hs]
    calc
      _ = ∑ a ∈ x.val, ∑ b ∈ x.valᶜ, (1 : ℚ) := by
        apply sum_congr rfl; intro a ha; exact sum_congr rfl (v a ha)
      _ = _ := by
        simp [hs]
        have he : (x.valᶜ.card : ℚ)+4 = n := by exact_mod_cast hcomp
        linarith
  rw [hdeg] at e
  change 4*(n : ℚ)-16 = ∑ j, (M (l x) j : ℚ)*1 at e
  simp only [hx,mul_one] at e
  exact_mod_cast e.symm

theorem entries_nat {n : ℕ} {l : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (sur : Function.Surjective l) (hm : HasQuotient l M) (i j : Fin 3) : 0 ≤ M i j := by
  obtain ⟨x,rfl⟩ := sur i
  rw [hm x j]
  positivity

theorem detailedBalance {n : ℕ} {l : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hm : HasQuotient l M) (i j : Fin 3) :
    ((cell l i).card : ℤ)*M i j = ((cell l j).card : ℤ)*M j i := by
  classical
  have hs (a b : Fin 3) : ((cell l a).card : ℤ)*M a b =
      ∑ x ∈ cell l a, ∑ y ∈ cell l b, if johnsonDist x y = 1 then (1 : ℤ) else 0 := by
    calc
      _ = ∑ x ∈ cell l a, M a b := by simp
      _ = _ := by
        apply sum_congr rfl; intro x hx
        have hxa : l x=a := (mem_filter.mp hx).2
        rw [← hxa,hm x b]
        simp only [sum_boole,cell,filter_filter]
        congr 2
        ext y
        simp [and_comm]
  rw [hs,hs,sum_comm]
  apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
  by_cases h : johnsonDist x y = 1
  · have h' : johnsonDist y x = 1 := by simpa only [johnsonDist,inter_comm] using h
    simp [h,h']
  · have h' : johnsonDist y x ≠ 1 := by simpa only [johnsonDist,inter_comm] using h
    simp [h,h']

theorem separated {n : ℕ} {l : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    {C : Finset (Vertex n)} (hp : IsDistancePartition C l) (hm : HasQuotient l M) :
    M 2 0 = 0 ∧ M 0 2 = 0 := by
  classical
  obtain ⟨x,hx⟩ := hp.1 (2 : Fin 3)
  have empty : (univ.filter fun y => johnsonDist x y = 1 ∧ l y = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hxy,hy0⟩ := (mem_filter.mp hy).2
    obtain ⟨z,hz,hyz⟩ := (hp.2 y).1
    rw [hy0] at hyz
    have hc := card_le_card (inter_subset_left : y.val ∩ z.val ⊆ y.val)
    have ey := y.property
    have ez := z.property
    have hij : (y.val ∩ z.val).card = 4 := by
      change 4 - (y.val ∩ z.val).card = 0 at hyz; omega
    have ey' : y.val ∩ z.val = y.val := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ez' : y.val ∩ z.val = z.val := eq_of_subset_of_card_le inter_subset_right (by omega)
    have yz : y=z := Subtype.ext (ey'.symm.trans ez')
    have impossible := (hp.2 x).2 z hz
    rw [hx,← yz,hxy] at impossible
    exact (by decide : ¬ (2 : ℕ) ≤ 1) impossible
  have m20 := hm x 0
  rw [empty,hx] at m20
  simp only [card_empty,Nat.cast_zero] at m20
  have eq := detailedBalance hm 0 2
  rw [m20,mul_zero] at eq
  exact ⟨m20,(mul_eq_zero.mp eq).resolve_left (by exact_mod_cast (cellPos hp.1 0).ne')⟩
def ptCount {n : ℕ} (l : Vertex n → Fin 3) (i : Fin 3) (a : Fin n) : ℕ :=
  ∑ x ∈ cell l i, if a ∈ x.val then 1 else 0

theorem pointCount_cast {n : ℕ} (l : Vertex n → Fin 3) (i : Fin 3) (a : Fin n) :
    (ptCount l i a : ℚ) = pointMass (liftLayer l (fun j => if j=i then 1 else 0)) a := by
  classical
  unfold pointMass ptCount cell
  rw [vertexLevelSum,Finset.sum_filter]
  push_cast
  apply sum_congr rfl
  intro x _
  have he : liftLayer l (fun j => if j=i then 1 else 0) x.val =
      (if l x=i then (1 : ℚ) else 0) := by
    rw [liftLayer,dif_pos x.property]
    cases x; rfl
  rw [he]
  by_cases h : l x = i <;> by_cases h' : a ∈ x.val <;> simp [h,h']

theorem cellDiv {n : ℕ} {l : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hn : 8 ≤ n) (hm : HasQuotient l M) (hc : M.charpoly = targetPoly n) (i : Fin 3) :
    n ∣ 4*(cell l i).card := by
  classical
  let o : Fin n := ⟨0,by omega⟩
  have same (a : Fin n) : ptCount l i a = ptCount l i o := by
    have h := layerBalanced hn hm hc (fun j => if j=i then 1 else 0) a o
    rw [← pointCount_cast,← pointCount_cast] at h
    exact_mod_cast h
  refine ⟨ptCount l i o,?_⟩
  calc
    4*(cell l i).card = ∑ x ∈ cell l i, ∑ a : Fin n, if a ∈ x.val then 1 else (0 : ℕ) := by
      symm
      calc
        _ = ∑ _x ∈ cell l i, (4 : ℕ) := by
          apply sum_congr rfl; intro x _
          simpa using x.property
        _ = _ := by simp [mul_comm]
    _ = ∑ a : Fin n, ptCount l i a := sum_comm
    _ = n * ptCount l i o := by simp [same]

end
end JohnsonCertificate
end

section
open Finset OMA.S_arxiv_2210_11184 Polynomial Matrix
namespace JohnsonCertificate
set_option maxRecDepth 10000 in
theorem parameterEqs {n : ℕ} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hr : ∀ i, ∑ j, M i j = 4*(n : ℤ)-16) (h02 : M 0 2 = 0) (h20 : M 2 0 = 0)
    (hc : M.charpoly = targetPoly n) :
    M 0 1 + M 1 0 + M 2 1 + M 1 2 = 5*(n : ℤ)-8 ∧
    M 0 1 * M 1 2 + M 0 1 * M 2 1 + M 1 0 * M 2 1 = (2*(n : ℤ)-2)*(3*n-6) := by
  let k := 4*(n : ℤ)-16
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  simp [Fin.sum_univ_succ,h20,h02] at r0 r1 r2
  have h00 : M 0 0 = k-M 0 1 := by dsimp [k]; linarith
  have h11 : M 1 1 = k-M 1 0-M 1 2 := by dsimp [k]; linarith
  have h22 : M 2 2 = k-M 2 1 := by dsimp [k]; linarith
  let tr := M 0 1 + M 1 0 + M 2 1 + M 1 2
  let de := M 0 1*M 1 2 + M 0 1*M 2 1 + M 1 0*M 2 1
  have ce (x : ℤ) : M.charpoly.eval (k+x) = x*(x^2+tr*x+de) := by
    rw [Matrix.eval_charpoly, Matrix.det_fin_three]
    have sm (a b : Fin 3) : Matrix.scalar (Fin 3) (k+x) a b = if a=b then k+x else 0 := by
      simp only [Matrix.scalar_apply,Matrix.diagonal_apply]
    simp only [Matrix.sub_apply,sm,h00,h11,h22,h20,h02]
    norm_num
    dsimp [tr,de]
    ring
  have ce' (x : ℤ) : M.charpoly.eval (k+x) = x*(x+(2*n-2))*(x+(3*n-6)) := by
    rw [hc]
    simp [targetPoly,theta,k]
    ring
  have ep := (ce 1).symm.trans (ce' 1)
  have em := (ce (-1)).symm.trans (ce' (-1))
  change tr = _ ∧ de = _
  constructor <;> linarith only [ep,em]
end JohnsonCertificate
end

section
namespace JohnsonCertificate

/-- Size of the set of four-subsets for the three orders covered here. -/
def smallTotal (n : Nat) : Nat := if n = 8 then 70 else if n = 9 then 126 else 210

/-- Necessary feasibility conditions for a three-layer intersection matrix.
The two upper entries are b,e; the two lower entries are c,d. -/
abbrev feasible (n b c d : Nat) : Prop :=
  let k := 4*n - 16
  let e := 5*n - 8 - b - c - d
  let D := (2*n-2)*(3*n-6)
  let v := smallTotal n
  0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
  b ≤ k ∧ d ≤ k ∧ c+e ≤ k ∧ b+c+d+e = 5*n-8 ∧
  b*e+b*d+c*d = D ∧
  v*(c*d) % D = 0 ∧ v*(b*d) % D = 0 ∧ v*(b*e) % D = 0 ∧
  (4*v)*(c*d) % (n*D) = 0 ∧ (4*v)*(b*d) % (n*D) = 0 ∧
  (4*v)*(b*e) % (n*D) = 0


-- Explicit Boolean enumeration avoids the linear recursion depth of nested finite quantifiers.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def checkRow (n b c : Nat) : Bool :=
  ((List.range 25).all fun d => decide (¬feasible n b c d))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def checkPlane (n b : Nat) : Bool := ((List.range 25).all fun c => checkRow n b c)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Split the kernel computation by first intersection number, bounding temporary memory. -/
private theorem plane8_0 : checkPlane 8 0 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_1 : checkPlane 8 1 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_2 : checkPlane 8 2 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_3 : checkPlane 8 3 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_4 : checkPlane 8 4 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_5 : checkPlane 8 5 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_6 : checkPlane 8 6 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_7 : checkPlane 8 7 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_8 : checkPlane 8 8 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_9 : checkPlane 8 9 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_10 : checkPlane 8 10 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_11 : checkPlane 8 11 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_12 : checkPlane 8 12 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_13 : checkPlane 8 13 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_14 : checkPlane 8 14 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_15 : checkPlane 8 15 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_16 : checkPlane 8 16 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_17 : checkPlane 8 17 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_18 : checkPlane 8 18 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_19 : checkPlane 8 19 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_20 : checkPlane 8 20 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_21 : checkPlane 8 21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_22 : checkPlane 8 22 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_23 : checkPlane 8 23 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane8_24 : checkPlane 8 24 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem planes8 (b : Nat) (hb : b < 25) : checkPlane 8 b = true := by
  have hb' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 ∨ b=20 ∨ b=21 ∨ b=22 ∨ b=23 ∨ b=24 := by omega
  rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact plane8_0
  · exact plane8_1
  · exact plane8_2
  · exact plane8_3
  · exact plane8_4
  · exact plane8_5
  · exact plane8_6
  · exact plane8_7
  · exact plane8_8
  · exact plane8_9
  · exact plane8_10
  · exact plane8_11
  · exact plane8_12
  · exact plane8_13
  · exact plane8_14
  · exact plane8_15
  · exact plane8_16
  · exact plane8_17
  · exact plane8_18
  · exact plane8_19
  · exact plane8_20
  · exact plane8_21
  · exact plane8_22
  · exact plane8_23
  · exact plane8_24
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_0 : checkPlane 9 0 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_1 : checkPlane 9 1 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_2 : checkPlane 9 2 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_3 : checkPlane 9 3 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_4 : checkPlane 9 4 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_5 : checkPlane 9 5 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_6 : checkPlane 9 6 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_7 : checkPlane 9 7 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_8 : checkPlane 9 8 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_9 : checkPlane 9 9 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_10 : checkPlane 9 10 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_11 : checkPlane 9 11 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_12 : checkPlane 9 12 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_13 : checkPlane 9 13 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_14 : checkPlane 9 14 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_15 : checkPlane 9 15 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_16 : checkPlane 9 16 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_17 : checkPlane 9 17 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_18 : checkPlane 9 18 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_19 : checkPlane 9 19 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_20 : checkPlane 9 20 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_21 : checkPlane 9 21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_22 : checkPlane 9 22 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_23 : checkPlane 9 23 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane9_24 : checkPlane 9 24 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem planes9 (b : Nat) (hb : b < 25) : checkPlane 9 b = true := by
  have hb' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 ∨ b=20 ∨ b=21 ∨ b=22 ∨ b=23 ∨ b=24 := by omega
  rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact plane9_0
  · exact plane9_1
  · exact plane9_2
  · exact plane9_3
  · exact plane9_4
  · exact plane9_5
  · exact plane9_6
  · exact plane9_7
  · exact plane9_8
  · exact plane9_9
  · exact plane9_10
  · exact plane9_11
  · exact plane9_12
  · exact plane9_13
  · exact plane9_14
  · exact plane9_15
  · exact plane9_16
  · exact plane9_17
  · exact plane9_18
  · exact plane9_19
  · exact plane9_20
  · exact plane9_21
  · exact plane9_22
  · exact plane9_23
  · exact plane9_24
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_0 : checkPlane 10 0 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_1 : checkPlane 10 1 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_2 : checkPlane 10 2 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_3 : checkPlane 10 3 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_4 : checkPlane 10 4 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_5 : checkPlane 10 5 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_6 : checkPlane 10 6 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_7 : checkPlane 10 7 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_8 : checkPlane 10 8 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_9 : checkPlane 10 9 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_10 : checkPlane 10 10 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_11 : checkPlane 10 11 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_12 : checkPlane 10 12 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_13 : checkPlane 10 13 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_14 : checkPlane 10 14 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_15 : checkPlane 10 15 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_16 : checkPlane 10 16 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_17 : checkPlane 10 17 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_18 : checkPlane 10 18 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_19 : checkPlane 10 19 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_20 : checkPlane 10 20 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_21 : checkPlane 10 21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_22 : checkPlane 10 22 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_23 : checkPlane 10 23 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane10_24 : checkPlane 10 24 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem planes10 (b : Nat) (hb : b < 25) : checkPlane 10 b = true := by
  have hb' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 ∨ b=20 ∨ b=21 ∨ b=22 ∨ b=23 ∨ b=24 := by omega
  rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact plane10_0
  · exact plane10_1
  · exact plane10_2
  · exact plane10_3
  · exact plane10_4
  · exact plane10_5
  · exact plane10_6
  · exact plane10_7
  · exact plane10_8
  · exact plane10_9
  · exact plane10_10
  · exact plane10_11
  · exact plane10_12
  · exact plane10_13
  · exact plane10_14
  · exact plane10_15
  · exact plane10_16
  · exact plane10_17
  · exact plane10_18
  · exact plane10_19
  · exact plane10_20
  · exact plane10_21
  · exact plane10_22
  · exact plane10_23
  · exact plane10_24

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem noSmallParameters {n b c d : Nat} (hn : n = 8 ∨ n = 9 ∨ n = 10)
    (hb : b < 25) (hc : c < 25) (hd : d < 25) : ¬feasible n b c d := by
  have h' : checkPlane n b = true := by
    rcases hn with rfl|rfl|rfl
    · exact planes8 b hb
    · exact planes9 b hb
    · exact planes10 b hb
  have h'' := List.all_eq_true.mp h' c (List.mem_range.mpr hc)
  exact of_decide_eq_true (List.all_eq_true.mp h'' d (List.mem_range.mpr hd))

end JohnsonCertificate
end

section
namespace JohnsonCertificate

theorem smallContradiction {n b c d e x y z : ℕ} (hn : n=8 ∨ n=9 ∨ n=10)
    (hv : x+y+z = smallTotal n) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hr0 : b ≤ 4*n-16) (hr1 : c+e ≤ 4*n-16) (hr2 : d ≤ 4*n-16)
    (tr : b+c+d+e = 5*n-8) (de : b*e+b*d+c*d = (2*n-2)*(3*n-6))
    (bc : x*b=y*c) (ed : y*e=z*d) (nx : n ∣ 4*x) (ny : n ∣ 4*y) (nz : n ∣ 4*z) : False := by
  let D := (2*n-2)*(3*n-6)
  have hD : D>0 := by rcases hn with h|h|h <;> subst n <;> decide
  have xD : smallTotal n *(c*d) = D*x := by
    dsimp [D]; rw [← de,← hv]
    nlinarith only [congrArg (fun a => a*d) bc,congrArg (fun a => a*e) bc,congrArg (fun a => a*c) ed]
  have yD : smallTotal n *(b*d) = D*y := by
    dsimp [D]; rw [← de,← hv]
    nlinarith only [congrArg (fun a => a*d) bc,congrArg (fun a => a*b) ed]
  have zD : smallTotal n *(b*e) = D*z := by
    dsimp [D]; rw [← de,← hv]
    nlinarith only [congrArg (fun a => a*e) bc,congrArg (fun a => a*b) ed,congrArg (fun a => a*c) ed]
  have nonzero {a b u : ℕ} (eq : smallTotal n*(a*b) = D*u) (hu : 0<u) : 0<a ∧ 0<b := by
    have hh := Nat.mul_pos hD hu
    rw [← eq] at hh
    constructor
    · by_contra! ha; have ez : a=0 := by omega
      simp [ez] at hh
    · by_contra! hb; have ez : b=0 := by omega
      simp [ez] at hh
  obtain ⟨hc,hd⟩ := nonzero xD hx
  obtain ⟨hb,he⟩ := nonzero zD hz
  have ec : 5*n-8-b-c-d = e := by omega
  have den (p u : ℕ) (eq : smallTotal n*p=D*u) (div : n ∣ 4*u) :
      smallTotal n*p % D = 0 ∧ 4*smallTotal n*p % (n*D) = 0 := by
    constructor
    · exact Nat.mod_eq_zero_of_dvd ⟨u,eq⟩
    · obtain ⟨a,ha⟩ := div
      apply Nat.mod_eq_zero_of_dvd
      refine ⟨a,?_⟩
      calc
        4*smallTotal n*p = 4*(D*u) := by rw [← eq]; ring
        _ = D*(4*u) := by ring
        _ = n*D*a := by rw [ha]; ring
  have d1 := den _ _ xD nx
  have d2 := den _ _ yD ny
  have d3 := den _ _ zD nz
  apply noSmallParameters hn (by omega : b < 25) (by omega : c < 25) (by omega : d < 25)
  unfold feasible
  rw [ec]
  exact ⟨hb,hc,hd,he,hr0,hr2,hr1,tr,de,d1.1,d2.1,d3.1,d1.2,d2.2,d3.2⟩

end JohnsonCertificate
end

section
open Finset OMA.S_arxiv_2210_11184
namespace JohnsonCertificate

theorem excludesSmallPartition {n : ℕ} {l : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    {C : Finset (Vertex n)} (hn : 8 ≤ n) (hn' : n < 11) (hp : IsDistancePartition C l)
    (hm : HasQuotient l M) (hc : M.charpoly = targetPoly n) : False := by
  classical
  have cases : n=8 ∨ n=9 ∨ n=10 := by omega
  have rs := rowSum hn hp.1 hm
  have sep := separated hp hm
  have spec := parameterEqs rs sep.2 sep.1 hc
  let A (i j : Fin 3) := (M i j).toNat
  have ea (i j : Fin 3) : (A i j : ℤ) = M i j := Int.toNat_of_nonneg (entries_nat hp.1 hm i j)
  have pos := cellPos hp.1
  have divs := cellDiv hn hm hc
  have num : n.choose 4 = smallTotal n := by rcases cases with h|h|h <;> subst n <;> decide
  have total := (cellTotal l).trans num
  simp [Fin.sum_univ_succ] at total
  have rc (i : Fin 3) : A i 0 + A i 1 + A i 2 = 4*n-16 := by
    have z := rs i
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,Finset.univ_unique,
      Fin.default_eq_zero,Finset.sum_singleton,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at z
    zify [show 16 ≤ 4*n by omega]
    simp only [ea]
    linarith
  have bound0 := rc 0
  have bound1 := rc 1
  have bound2 := rc 2
  have tr : A 0 1+A 1 0+A 2 1+A 1 2=5*n-8 := by
    zify [show 8 ≤ 5*n by omega]; simp only [ea]; exact spec.1
  have de : A 0 1*A 1 2+A 0 1*A 2 1+A 1 0*A 2 1=(2*n-2)*(3*n-6) := by
    zify [show 2 ≤ 2*n by omega, show 6 ≤ 3*n by omega]; simp only [ea]; exact spec.2
  have edge (i j : Fin 3) : (cell l i).card*A i j = (cell l j).card*A j i := by
    zify
    simp only [ea]
    exact detailedBalance hm i j
  exact smallContradiction (b := A 0 1) (c := A 1 0) (d := A 2 1) (e := A 1 2)
    cases (by omega) (pos 0) (pos 1) (pos 2) (by omega) (by omega) (by omega) tr de
    (edge 0 1) (edge 1 2) (divs 0) (divs 1) (divs 2)
end JohnsonCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_11184.main) := by
  rintro ⟨n,C,l,M,hn,_,_,hp,hm,hc⟩
  by_cases h : 11 ≤ n
  · exact JohnsonCertificate.excludesLargePartition h hp.1 hm hc
  · exact JohnsonCertificate.excludesSmallPartition hn (by omega) hp hm hc
end
