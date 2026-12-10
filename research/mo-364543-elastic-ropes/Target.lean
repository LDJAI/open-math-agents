import Literal
import StableRopes
import Touching
import Averaging
import Axial
import Strands

namespace RopeResearch
open OMA.S_mo_364543

/-- The source's first question as literally written, including all its quantifiers. -/
def LiteralQuestion : Prop := ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    force γ = force γ' → IsGeneric γ'

/-- Question′, with the ordinary product topology on the vertex positions at every rope length.
The largest admissible good set is itself specified explicitly by this set comprehension. -/
def DenseLoopQuestion : Prop := ∀ n : ℕ,
  Dense {x : Fin n → E | IsRope (List.ofFn x) ∧
    ∀ η : List E, IsRope η → force (List.ofFn x) = force η → NoSelfIntersection η}

theorem literal_answer : ¬ LiteralQuestion := literal_disproof

#print axioms literal_answer
#print axioms dense_local_domination
#print axioms force_eq_of_touching
#print axioms axis_average_rigidity
#print axioms recover_parallel_force
#print axioms count_eq_of_charge_eq
#print axioms dense_equal_strands
end RopeResearch
