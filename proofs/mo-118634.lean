import OMAStatements.S_mo_118634

open OMA.S_mo_118634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118634.main) := by
  intro hUnique
  let m₁ : Split := ⟨16, 0, 14, 0⟩
  let m₂ : Split := ⟨0, 16, 0, 14⟩
  have hm₁ : ∀ h : C3h, lifted m₁ (inclusion h) = observed h := by
    intro h
    have hs : Equiv.Perm.sign h.1.val = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp h.1.property
    simp [m₁, lifted, inclusion, observed, hs]
  have hm₂ : ∀ h : C3h, lifted m₂ (inclusion h) = observed h := by
    intro h
    have hs : Equiv.Perm.sign h.1.val = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp h.1.property
    simp [m₂, lifted, inclusion, observed, hs]
  obtain ⟨m, hm, huniq⟩ := hUnique
  have h₁ : m₁ = m := huniq m₁ hm₁
  have h₂ : m₂ = m := huniq m₂ hm₂
  have hEq : m₁ = m₂ := h₁.trans h₂.symm
  have hne : m₁ ≠ m₂ := by
    intro h
    have hc := congrArg Split.a1p h
    simp [m₁, m₂] at hc
  exact hne hEq
