import Variational
open OMA.S_mo_364543 Set Filter Topology
namespace RopeResearch

/-- A segment endpoint is either a marked original vertex or a free joint.
Repeated edges record multiple traversals. -/
abbrev Pattern (n : ℕ) := Σ m : ℕ, List ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m))

noncomputable def edgeLength {n m : ℕ} (p : (Fin n ⊕ Fin m) × (Fin n ⊕ Fin m))
    (x : Fin n → E) (y : Fin m → E) : ℝ :=
  dist (Sum.elim x y p.1) (Sum.elim x y p.2)

noncomputable def total {n : ℕ} (P : Pattern n) (x : Fin n → E) (y : Fin P.1 → E) : ℝ :=
  (P.2.map (fun p => edgeLength p x y)).sum

noncomputable def envelope {n : ℕ} (P : Pattern n) (x : Fin n → E) : ℝ :=
  ⨅ y : Fin P.1 → E, total P x y

private theorem endpoint_bound {n m : ℕ} (i : Fin n ⊕ Fin m)
    (x x' : Fin n → E) (y : Fin m → E) :
    dist (Sum.elim x y i) (Sum.elim x' y i) ≤ dist x x' := by
  cases i with
  | inl i => exact dist_le_pi_dist x x' i
  | inr i => simpa using (dist_nonneg : 0 ≤ dist x x')

private theorem total_bound {n : ℕ} (P : Pattern n) (x x' : Fin n → E) (y : Fin P.1 → E) :
    total P x y ≤ total P x' y + 2 * P.2.length * dist x x' := by
  rcases P with ⟨m,l⟩
  change (l.map (fun p => edgeLength p x y)).sum ≤ (l.map (fun p => edgeLength p x' y)).sum + _
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := dist_triangle4 (Sum.elim x y a.1) (Sum.elim x' y a.1)
      (Sum.elim x' y a.2) (Sum.elim x y a.2)
    have h₁ := endpoint_bound a.1 x x' y
    have h₂ := endpoint_bound a.2 x x' y
    rw [dist_comm (Sum.elim x' y a.2)] at ht
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    dsimp [edgeLength] at *
    linarith [ih y]

private theorem total_nonneg {n : ℕ} (P : Pattern n) (x : Fin n → E) (y : Fin P.1 → E) :
    0 ≤ total P x y := by
  unfold total
  apply List.sum_nonneg
  intro v hv
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  exact dist_nonneg

theorem envelope_le {n : ℕ} (P : Pattern n) (x : Fin n → E) (y : Fin P.1 → E) :
    envelope P x ≤ total P x y := by
  exact ciInf_le ⟨0, by rintro _ ⟨y,rfl⟩; exact total_nonneg P x y⟩ y

theorem envelope_lipschitz {n : ℕ} (P : Pattern n) :
    LipschitzWith (2 * P.2.length) (envelope P) := by
  apply LipschitzWith.of_dist_le_mul
  have bound (x x' : Fin n → E) : envelope P x - 2 * P.2.length * dist x x' ≤ envelope P x' := by
    apply le_ciInf
    intro y
    linarith [envelope_le P x y, total_bound P x x' y]
  intro x x'
  have h₁ := bound x x'
  have h₂ := bound x' x
  rw [dist_comm x' x] at h₂
  rw [Real.dist_eq, abs_le]
  push_cast
  constructor <;> linarith

/-- The countable family consists of actual rope incidence patterns, with unrestricted free joints. -/
theorem stable_anchors (n : ℕ) (L : (Fin n → E) → ℝ) (hL : Continuous L) :
    Dense {x | ∀ P : Pattern n, L x = envelope P x →
      ∀ᶠ x' in 𝓝 x, L x' = envelope P x'} :=
  dense_stability L envelope hL (fun P => (envelope_lipschitz P).continuous)

#print axioms stable_anchors
end RopeResearch
