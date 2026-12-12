import Result

namespace Quasi
universe u
/-- The family formulation in the ambient Lean universe. This declaration makes
no assertion about the formal consistency predicate for first-order ZF. -/
theorem noFamily :
    ¬ ∃ (X : Type u) (_ : Infinite X) (S : Set (Set X)), Nonempty (Set X ≃ ↥S) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (s ∩ t).Subsingleton := by
  rintro ⟨X,hX,S,⟨e⟩,small⟩
  let : Infinite X := hX
  have inj : Function.Injective (fun a => (e a).val) :=
    fun _ _ eq => e.injective (Subtype.ext eq)
  exact noPacking X ⟨_,inj,fun a b ne =>
    small _ (e a).property _ (e b).property (fun h => ne (inj h))⟩
end Quasi
#print axioms Quasi.obstruction
#print axioms Quasi.impossible
#print axioms Quasi.schemeSpec
#print axioms Quasi.noFamily
