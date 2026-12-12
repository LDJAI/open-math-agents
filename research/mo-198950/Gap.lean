import Core
namespace Quasi
universe u v
/-- Abstract Hartogs step. No choice even for the well-ordered data here.
The frame and its size bound are explicit inputs. -/
theorem impossible {X : Type u} {I : Type v}
    (em : ∀ p : Prop, p ∨ ¬p) (F : Frame I)
    (bound : ¬ ∃ a : I → PredS X, ∀ i j, a i = a j → i = j)
    (six : ∃ e : Fin 6 → X, ∀ i j, e i = e j → i = j)
    (ext : ∀ p q : PredS X, (∀ x, p x ↔ q x) → p = q) :
    ¬ ∃ f : PredS X → PredS X, (∀ a b, f a = f b → a = b) ∧
      ∀ a b, a ≠ b → ∀ x y, f a x → f b x → f a y → f b y → x = y := by
  rintro ⟨f,inj,small⟩
  obtain ⟨e,h⟩ := six
  have p : Packing X :=
    ⟨f, fun a b eq => inj a b (ext _ _ eq), fun a b x y u v w z =>
      (em (a = b)).elim Or.inr (fun ne => Or.inl (small a b ne x y u v w z))⟩
  exact bound (obstruction em F p e h)
end Quasi
#print axioms Quasi.impossible
