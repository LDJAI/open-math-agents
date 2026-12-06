import OMAStatements.S_oeis_a345257

open MeasureTheory
open OMA.S_oeis_a345257

namespace HatBlocks

theorem measurable_blockCode (n : Nat) : Measurable (fun h => blockCode h n) := by
  have hb (i k : Nat) : Measurable (fun h : Hats => if h i then k else 0) :=
    (measurable_of_finite (fun t : Bool => if t then k else 0)).comp (measurable_pi_apply i)
  exact ((hb _ 1).add (hb _ 2)).add (hb _ 4)

theorem measurableSet_mixed (n : Nat) : MeasurableSet {h | mixedBlock h n} := by
  change MeasurableSet ({h | blockCode h n = 0}ᶜ ∩ {h | blockCode h n = 7}ᶜ)
  exact ((measurable_blockCode n) (measurableSet_singleton 0)).compl.inter
    ((measurable_blockCode n) (measurableSet_singleton 7)).compl

theorem measurable_tiefenbruck : Measurable tiefenbruck := by
  classical
  let S : Set Hats := {h | ∃ n, mixedBlock h n}
  have hS : MeasurableSet S := by
    change MeasurableSet {h | ∃ n, mixedBlock h n}
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion measurableSet_mixed
  have onS : Measurable (fun h : S =>
      let n := Nat.find h.property
      3 * n + positionInBlock (blockCode h.val n)) := by
    refine Measurable.find
      (f := fun n (h : S) => 3*n + positionInBlock (blockCode h.val n))
      (p := fun n (h : S) => mixedBlock h.val n) ?_ ?_ (fun h => h.property)
    · intro n
      exact measurable_const.add ((measurable_of_countable positionInBlock).comp
        ((measurable_blockCode n).comp measurable_subtype_coe))
    · intro n
      exact measurable_subtype_coe (measurableSet_mixed n)
  exact onS.dite (measurable_const (a := (0 : Nat))) hS

end HatBlocks

#print axioms HatBlocks.measurable_tiefenbruck
