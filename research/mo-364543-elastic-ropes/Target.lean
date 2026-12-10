import Literal
import StableRopes
import Touching
import Averaging
import Axial
import SimpleDegrees
import Embedded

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

/-- An explicit good set, independent of the competing rope and its force. -/
def goodRopes (n : ℕ) := regularSet n ∩ stablePlacements n

theorem goodRopes_dense (n : ℕ) : Dense (goodRopes n) :=
  (regular_dense n).inter_of_isOpen_left (stablePlacements_dense n) (regular_open n)

theorem goodRopes_safe {n : ℕ} {x : Fin n → E} (hx : x ∈ goodRopes n) :
    IsRope (List.ofFn x) ∧ ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → NoSelfIntersection η := by
  have hr := regular_isRope hx.1
  refine ⟨hr,fun η he H => ?_⟩
  exact simple_transfers hr he (regular_simple hx.1) (stable_equal_degrees n hx.2 hr η he H)

theorem dense_loop_answer : DenseLoopQuestion :=
  fun n => (goodRopes_dense n).mono (fun _ h => goodRopes_safe h)

#print axioms goodRopes_dense
#print axioms goodRopes_safe
#print axioms dense_loop_answer
#print axioms literal_answer
#print axioms dense_local_domination
#print axioms force_eq_of_touching
#print axioms axis_average_rigidity
#print axioms recover_parallel_force
#print axioms count_eq_of_charge_eq
#print axioms dense_equal_strands
end RopeResearch
