module
public import FormalConjectures.ErdosProblems.«412»
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.Algebra.BigOperators.ModEq

@[expose] public section
open ArithmeticFunction ArithmeticFunction.sigma Finset
namespace LDJAI.E412

def Meets (a b : ℕ) : Prop := ∃ i j : ℕ, (σ 1)^[i] a = (σ 1)^[j] b

theorem Meets.refl (a : ℕ) : Meets a a := ⟨0,0,rfl⟩
theorem Meets.symm {a b} : Meets a b → Meets b a :=
  fun ⟨i,j,h⟩ => ⟨j,i,h.symm⟩

theorem Meets.trans {a b c} : Meets a b → Meets b c → Meets a c := by
  rintro ⟨i,j,h⟩ ⟨k,l,e⟩
  refine ⟨k+i,j+l,?_⟩
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.add_comm k j,
    Function.iterate_add_apply, e, Function.iterate_add_apply]

def PrimeEdges : Prop := ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → Meets (k*p) (k*(p+1))

private theorem four (h : PrimeEdges) {k : ℕ} (hk : 0 < k) : Meets (k*4) (k*2) :=
  ((h 3 (by decide) k hk).symm).trans (h 2 (by decide) k hk).symm

private theorem collapse (h : PrimeEdges) (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 0 < k) :
    Meets (k*n) (k*2) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h2 : n = 2
    · subst n; exact Meets.refl _
    by_cases hp : n.Prime
    · have odd := hp.eq_two_or_odd.resolve_left h2
      let m := n/2
      have hm : n=2*m+1 := by dsimp [m]; omega
      have hd : n+1 = 2*(m+1) := by omega
      have step := ih (m+1) (by omega) (by omega) (k*2) (by positivity)
      apply (h n hp k hk).trans
      rw [hd,← Nat.mul_assoc]
      apply step.trans
      simpa [Nat.mul_assoc] using four h hk
    · obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
      have ha' : 2 ≤ a := by by_contra! he; interval_cases a <;> simp_all
      have hb' : 2 ≤ b := by by_contra! he; interval_cases b <;> simp_all
      have s := ih a ha ha' (k*b) (by positivity)
      have t := ih b hb hb' (k*2) (by positivity)
      have f := four h hk
      convert s.trans ((show Meets (k*b*2) (k*4) by convert t using 1 <;> ring).trans f) using 1
      rw [← hab]; ring

theorem prime_edges_iff : PrimeEdges ↔ type_of% Erdos412.erdos_412 := by
  constructor
  · intro h m hm n hn
    change Meets m n
    simpa using (collapse h m hm 1 (by decide)).trans (collapse h n hn 1 (by decide)).symm
  · intro h p hp k hk
    exact h _ (by nlinarith [hp.two_le]) _ (by nlinarith [hp.two_le])

/-- Any positive residue representative can be multiplied by a number congruent to one,
forcing its divisor sum into the zero class. -/
theorem force_zero {d a : ℕ} (hd : d ≠ 0) (ha : 0 < a) :
    ∃ n, a ≤ n ∧ n ≡ a [MOD d] ∧ d ∣ σ 1 n := by
  obtain ⟨p,hp,hbig,he⟩ := Nat.exists_prime_gt_modEq_one a hd
  let e := d-1
  have hcop : a.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd ha h).not_gt hbig)).symm
  have s : (∑ j ∈ range (e+1), p^j) ≡ ∑ _j ∈ range (e+1), 1 [MOD d] :=
    Nat.ModEq.sum (fun j _ => by simpa using he.pow j)
  have he' : e+1=d := by dsimp [e]; omega
  have hz : d ∣ σ 1 (p^e) := by
    rw [sigma_one_apply_prime_pow hp]
    apply Nat.modEq_zero_iff_dvd.mp
    exact s.trans (by simp [he', Nat.ModEq])
  refine ⟨a*p^e, Nat.le_mul_of_pos_right _ (pow_pos hp.pos _), ?_, ?_⟩
  · simpa using (he.pow e).mul_left a
  · rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
    exact dvd_mul_of_dvd_right hz _

private theorem sigma_growth {a : ℕ} (ha : 2 ≤ a) : a < σ 1 a := by
  rw [sigma_one_apply]
  have hx : ({a} : Finset ℕ) ⊆ a.divisors := by simp [Nat.mem_divisors,show a≠0 by omega]
  have hi : 1 ∈ a.divisors := by simp [Nat.mem_divisors,show a≠0 by omega]
  simpa using (Finset.sum_lt_sum_of_subset (f:=id) hx hi
    (by simp [show 1 ≠ a by omega]) (by decide : 0 < id 1) (fun _ _ _ => Nat.zero_le _))

/-- Membership past a threshold depends only on the residue modulo d. -/
def PeriodicTail (S : Set ℕ) (d B : ℕ) : Prop :=
  ∀ x y, B ≤ x → B ≤ y → x ≡ y [MOD d] → (x ∈ S ↔ y ∈ S)

theorem tail_multiples {S : Set ℕ} {a d B : ℕ} (ha : 2 ≤ a) (hs : a ∈ S)
    (hf : ∀ x ∈ S, 2 ≤ x → σ 1 x ∈ S) (hd : d ≠ 0) (ht : PeriodicTail S d B) :
    ∀ y, B ≤ y → d ∣ y → y ∈ S := by
  have grows (j : ℕ) : ∃ z ∈ S, a+j ≤ z := by
    induction j with
    | zero => exact ⟨a,hs,by omega⟩
    | succ j ih =>
      obtain ⟨z,hz,hbig⟩ := ih
      exact ⟨_,hf _ hz (by omega),by have := sigma_growth (a:=z) (by omega); omega⟩
  obtain ⟨z,hz,hbig⟩ := grows B
  obtain ⟨n,hn,he,hdiv⟩ := force_zero hd (by omega : 0 < z)
  have hnS := (ht n z (by omega) (by omega) he).mpr hz
  intro y hy hdy
  exact (ht _ _ (by have := sigma_growth (a:=n) (by omega); omega) hy
    (hdiv.modEq_zero_nat.trans hdy.modEq_zero_nat.symm)).mp (hf _ hnS (by omega))

/-- Forward-closed ultimately periodic sets, each containing a legal starting value,
cannot give disjoint barriers for two orbits. -/
theorem barriers_intersect {S T : Set ℕ} {a b d e B C : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a ∈ S) (ht : b ∈ T)
    (hf : ∀ x ∈ S, 2 ≤ x → σ 1 x ∈ S) (hg : ∀ x ∈ T, 2 ≤ x → σ 1 x ∈ T)
    (hd : d ≠ 0) (he : e ≠ 0) (hS : PeriodicTail S d B) (hT : PeriodicTail T e C) :
    ∀ N : ℕ, ∃ y ≥ N, y ∈ S ∧ y ∈ T := by
  intro N
  let k := max N (max B C)
  have h : k ≤ k*(d*e) := Nat.le_mul_of_pos_right _ (by positivity)
  have hk : max B C ≤ k := le_max_right _ _
  refine ⟨k*(d*e), (le_max_left _ _).trans h, ?_, ?_⟩
  · exact tail_multiples ha hs hf hd hS _ (((le_max_left _ _).trans hk).trans h)
      (dvd_mul_of_dvd_right (dvd_mul_right d e) k)
  · exact tail_multiples hb ht hg he hT _ (((le_max_right _ _).trans hk).trans h)
      (dvd_mul_of_dvd_right (dvd_mul_left e d) k)

private theorem scaled_sum (k m : ℕ) (hm : 0 < m) :
    (∑ d ∈ k.divisors.image (m*·), d) = m*σ 1 k := by
  rw [sigma_one_apply, Finset.mul_sum, Finset.sum_image]
  intro a ha b hb he
  exact Nat.eq_of_mul_eq_mul_left hm he

private theorem strict_lower (k m : ℕ) (hk : 0 < k) (hm : 1 < m) :
    m*σ 1 k < σ 1 (k*m) := by
  rw [← scaled_sum k m (by omega),sigma_one_apply]
  have hn : k*m ≠ 0 := by positivity
  have hs : k.divisors.image (m*·) ⊆ (k*m).divisors := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    apply Nat.mem_divisors.mpr
    exact ⟨by simpa [mul_comm] using Nat.mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hz),hn⟩
  apply Finset.sum_lt_sum_of_subset hs (i:=1) (by simp [Nat.mem_divisors,hn]) _ (by decide) (fun _ _ _ => Nat.zero_le _)
  intro hy
  obtain ⟨z,_,hz⟩ := mem_image.mp hy
  have := Nat.le_of_dvd (by decide : 0 < 1) (show m ∣ 1 from ⟨z,hz.symm⟩)
  omega

theorem prime_edge_first_images {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    σ 1 (k*p) < σ 1 (k*(p+1)) := by
  have hs : (k*p).divisors ⊆ k.divisors ∪ k.divisors.image (p*·) := by
    intro y hy
    have hd := Nat.dvd_of_mem_divisors hy
    by_cases h : p ∣ y
    · obtain ⟨z,rfl⟩ := h
      apply mem_union_right
      refine mem_image.mpr ⟨z,Nat.mem_divisors.mpr ⟨?_,hk.ne'⟩,rfl⟩
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [mul_comm] using hd)
    · exact mem_union_left _ (Nat.mem_divisors.mpr
        ⟨((hp.coprime_iff_not_dvd.mpr h).symm).dvd_of_dvd_mul_right hd,hk.ne'⟩)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) hs (fun _ _ _ => Nat.zero_le _)
  have hu := Finset.sum_union_inter (s₁:=k.divisors) (s₂:=k.divisors.image (p*·)) (f:=id)
  change _ + _ = (∑ i ∈ k.divisors, i) + ∑ i ∈ k.divisors.image (p*·), i at hu
  rw [scaled_sum k p hp.pos, ← sigma_one_apply] at hu
  have hg := strict_lower k (p+1) hk (by have := hp.pos; omega)
  rw [sigma_one_apply (k*p)]
  change (∑ i ∈ (k*p).divisors, i) ≤ _ at hsum
  rw [add_one_mul] at hg
  omega

private theorem step (a : ℕ) : Meets a (σ 1 a) := ⟨1,0,rfl⟩

/-- The first nontrivial dilation includes the classical 2-versus-5 test. -/
theorem first_edge_iff : Meets (2*2) (2*(2+1)) ↔ Meets 2 5 := by
  have hp {p : ℕ} (h : p.Prime) : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) h
  have h2 := step 2
  have h3 := step 3
  have h5 := step 5
  rw [hp (by decide : Nat.Prime 2)] at h2
  rw [hp (by decide : Nat.Prime 3)] at h3
  rw [hp (by decide : Nat.Prime 5)] at h5
  constructor
  · intro h; exact (h2.trans h3).trans (h.trans h5.symm)
  · intro h; exact (h2.trans h3).symm.trans (h.trans h5)

/-- Eventual periodicity of just the basin of 2 is already equivalent to the
full conjecture. It is enough to know that a period exists. -/
theorem basin_periodic_iff :
    (∃ d B : ℕ, d ≠ 0 ∧ PeriodicTail {n | Meets 2 n} d B) ↔ type_of% Erdos412.erdos_412 := by
  constructor
  · rintro ⟨d,B,hd,ht⟩
    have all (b : ℕ) (hb : 2 ≤ b) : Meets 2 b := by
      by_contra h
      let S : Set ℕ := {n | Meets 2 n}
      have hpos : 2 ∈ S := Meets.refl 2
      have hneg : b ∈ Sᶜ := h
      have f : ∀ x ∈ S, 2 ≤ x → σ 1 x ∈ S :=
        fun x hx _ => Meets.trans hx (step x)
      have g : ∀ x ∈ Sᶜ, 2 ≤ x → σ 1 x ∈ Sᶜ :=
        fun x hx _ hy => hx (Meets.trans hy (step x).symm)
      have hg : PeriodicTail Sᶜ d B :=
        fun x y hx hy he => not_congr (ht x y hx hy he)
      obtain ⟨y,_,h₁,h₂⟩ := barriers_intersect (by decide : 2 ≤ 2) hb hpos hneg
        f g hd hd ht hg B
      exact h₂ h₁
    intro m hm n hn
    exact (all m hm).symm.trans (all n hn)
  · intro h
    refine ⟨1,2,by decide,?_⟩
    intro x y hx hy _
    exact ⟨fun _ => h 2 (by decide) y hy, fun _ => h 2 (by decide) x hx⟩

#print axioms basin_periodic_iff
#print axioms prime_edges_iff
#print axioms barriers_intersect
#print axioms prime_edge_first_images
#print axioms first_edge_iff
end LDJAI.E412
