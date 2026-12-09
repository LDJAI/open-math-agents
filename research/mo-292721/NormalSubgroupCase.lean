import OMAStatements.S_mo_292721

/-!
# mo-292721: verified normal-subgroup boundary case

This is partial progress on the exact open target, not a full solution and not a
submission as `proofs/mo-292721.lean`.

If `H` is normal, conjugation preserves `H`. Mapping
`H ⊔ zpowers x = ⊤` through the inner automorphism induced by `g`
therefore proves that every conjugate of `x` remains an `H`-generator.

Checked with Lean 4.33.1 and the repository-pinned Mathlib. The theorem's
reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The unresolved original case allows nonnormal `H`; the current desk history
reduces its hard residue to multiple maximal overgroups with equal normal core.
-/

namespace OMA.S_mo_292721

theorem strongGenerator_of_normal
    (G : Type) [Group G] (H : Subgroup G) [H.Normal]
    {x : G} (hx : H ⊔ Subgroup.zpowers x = ⊤) :
    ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤ := by
  intro g
  have hm := congrArg
    (fun K : Subgroup G => K.map (MulAut.conj g).toMonoidHom) hx
  simpa [Subgroup.map_sup, Subgroup.Normal.map_conj_eq,
    MonoidHom.map_zpowers] using hm

end OMA.S_mo_292721

#print axioms OMA.S_mo_292721.strongGenerator_of_normal
