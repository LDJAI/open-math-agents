/-
MO 198950. The recursion, separated from the well-ordered coding lemma.
Only Init is needed. In particular, no Classical.choice is used here.
-/
namespace Quasi
universe u v
abbrev PredS (X : Type u) := X → Prop

structure Selector (A : Type u) where
  first : PredS A → Option A
  mem : ∀ p x, first p = some x → p x
  empty : ∀ p, first p = none → ∀ x, ¬p x

variable {A : Type u}
def signature (s : Selector A) (p : PredS A) : Option A × Option A :=
  (s.first p, s.first (fun a => p a ∧ s.first p ≠ some a))

theorem sameSig (em : ∀ p : Prop, p ∨ ¬p) (s : Selector A) {p q : PredS A}
    (h : signature s p = signature s q)
    (thin : ∀ a b, p a → q a → p b → q b → a = b) :
    ∀ a, p a → q a := by
  have e := congrArg Prod.fst h
  change s.first p = s.first q at e
  have d := congrArg Prod.snd h
  change s.first (fun a => p a ∧ s.first p ≠ some a) =
    s.first (fun a => q a ∧ s.first q ≠ some a) at d
  intro a ha
  cases hp : s.first p with
  | none => exact False.elim (s.empty p hp a ha)
  | some b =>
    have hb := s.mem p b hp
    have hq := s.mem q b (e.symm.trans hp)
    cases ht : s.first (fun a => p a ∧ s.first p ≠ some a) with
    | none =>
      have neg := s.empty _ ht a
      have he : s.first p = some a := by
        exact (em _).elim id (fun hn => False.elim (neg ⟨ha, hn⟩))
      have eq := Option.some.inj (hp.symm.trans he)
      exact eq ▸ hq
    | some c =>
      have u := s.mem _ _ ht
      have v := s.mem _ _ (d.symm.trans ht)
      have bc := thin b c hb hq u.1 v.1
      exact False.elim (u.2 (hp.trans (congrArg some bc)))

abbrev Tags (I : Type v) := Option (Fin 6 ⊕ I) × Option (Fin 6 ⊕ I)
abbrev Code (I : Type v) := Option (Tags I) × Option (Tags I)

/-- The diagonal procedure operates only on subsets of a well-ordered domain.
Its input rows need only be single-valued on occupied tags. -/
def inside {I : Type v} (T : PredS (Tags I)) (c : Code I) : Prop :=
  (∀ t, c.1 = some t → T t) ∧ (∀ t, c.2 = some t → T t)

structure Frame (I : Type v) where
  lt : I → I → Prop
  wf : WellFounded lt
  cmp : ∀ i j, i = j ∨ lt i j ∨ lt j i
  sel : Selector (Fin 6 ⊕ I)
  selT : Selector (Tags I)
  avoid : PredS (Tags I) → (Code I → PredS (Tags I)) → PredS (Tags I)
  escape : ∀ T rows, (∃ e : Fin 6 → Tags I, (∀ k, T (e k)) ∧
    ∀ i j, e i = e j → i = j) → ∀ c, inside T c → ¬ ∀ t, T t → (avoid T rows t ↔ rows c t)

variable {X : Type u} {I : Type v}
structure Packing (X : Type u) where
  block : PredS X → PredS X
  inj : ∀ a b, (∀ x, block a x ↔ block b x) → a = b
  sparse : ∀ a b x y, block a x → block b x → block a y → block b y → x = y ∨ a = b

def pattern (F : Frame I) (P : Packing X) (seed : Fin 6 → X)
    (i : I) (past : ∀ j, F.lt j i → PredS X) (x : X) : PredS (Fin 6 ⊕ I)
  | .inl k => seed k = x
  | .inr j => ∃ h, P.block (past j h) x

def extend (F : Frame I) (P : Packing X) (seed : Fin 6 → X)
    (i : I) (past : ∀ j, F.lt j i → PredS X) : PredS X :=
  let tag := fun x => signature F.sel (pattern F P seed i past x)
  let T := fun t => ∃ x, tag x = t
  let support := fun a t => ∃ x, tag x = t ∧ P.block a x
  let code := fun a => signature F.selT (support a)
  let rows := fun c t => ∃ j h, code (past j h) = c ∧ ∀ x, tag x = t → past j h x
  fun x => F.avoid T rows (tag x)

theorem fresh (em : ∀ p : Prop, p ∨ ¬p) (F : Frame I) (P : Packing X)
    (seed : Fin 6 → X) (hs : ∀ i j, seed i = seed j → i = j)
    (i : I) (past : ∀ j, F.lt j i → PredS X)
    (nd : ∀ j k h g, past j h = past k g → j = k)
    (j : I) (h : F.lt j i) : extend F P seed i past ≠ past j h := by
  let pat := pattern F P seed i past
  let tag := fun x => signature F.sel (pat x)
  let T := fun t => ∃ x, tag x = t
  let support := fun a t => ∃ x, tag x = t ∧ P.block a x
  let code := fun a => signature F.selT (support a)
  let rows := fun c t => ∃ j h, code (past j h) = c ∧ ∀ x, tag x = t → past j h x
  have transfer : ∀ x y, tag x = tag y → ∀ a, pat x a → pat y a := by
    intro x y eq
    rcases em (x = y) with e | ne
    · subst y; exact fun _ h => h
    apply sameSig em F.sel eq
    intro a b ax ay bx by'
    cases a with
    | inl k => exact False.elim (ne (Eq.trans (Eq.symm ax) ay))
    | inr k =>
      cases b with
      | inl l => exact False.elim (ne (Eq.trans (Eq.symm bx) by'))
      | inr l =>
        obtain ⟨g,u⟩ := ax
        obtain ⟨_,v⟩ := ay
        obtain ⟨r,w⟩ := bx
        obtain ⟨_,z⟩ := by'
        exact congrArg Sum.inr (nd k l g r ((P.sparse _ _ x y u w v z).resolve_left ne))
  have rich : ∃ e : Fin 6 → Tags I, (∀ k, T (e k)) ∧ ∀ k l, e k = e l → k = l := by
    refine ⟨fun k => tag (seed k), fun k => ⟨_, rfl⟩, ?_⟩
    intro k l eq
    exact hs k l (transfer _ _ eq (.inl k) rfl)
  have back : ∀ k g x, support (past k g) (tag x) → P.block (past k g) x := by
    rintro k g x ⟨y,e,hy⟩
    obtain ⟨_,u⟩ := transfer y x e (.inr k) ⟨g,hy⟩
    exact u
  have decode : ∀ k l g r, code (past k g) = code (past l r) → past k g = past l r := by
    intro k l g r eq
    rcases em (past k g = past l r) with e | ne
    · exact e
    have thin : ∀ a b, support (past k g) a → support (past l r) a →
        support (past k g) b → support (past l r) b → a = b := by
      rintro a b ⟨x,rfl,ux⟩ vx ⟨y,rfl,uy⟩ vy
      exact congrArg tag ((P.sparse _ _ x y ux (back _ _ _ vx) uy (back _ _ _ vy)).resolve_right ne)
    apply P.inj
    intro x
    exact ⟨fun u => back _ _ x (sameSig em F.selT eq thin (tag x) ⟨x,rfl,u⟩),
      fun u => back _ _ x (sameSig em F.selT eq.symm
        (fun a b v w z t => thin a b w v t z) (tag x) ⟨x,rfl,u⟩)⟩
  intro eq
  apply F.escape T rows rich (code (past j h))
  · constructor
    · intro t et
      obtain ⟨x,ex,_⟩ := F.selT.mem (support (past j h)) t et
      exact ⟨x,ex⟩
    · intro t et
      obtain ⟨⟨x,ex,_⟩,_⟩ := F.selT.mem
        (fun t => support (past j h) t ∧ F.selT.first (support (past j h)) ≠ some t) t et
      exact ⟨x,ex⟩
  rintro _ ⟨x,rfl⟩
  constructor
  · intro u
    refine ⟨j,h,rfl,?_⟩
    intro y e
    rw [← eq]
    change F.avoid T rows (tag y)
    rw [e]
    exact u
  · rintro ⟨k,g,c,w⟩
    have z := w x rfl
    rw [decode k j g h c, ← eq] at z
    exact z

theorem obstruction (em : ∀ p : Prop, p ∨ ¬p) (F : Frame I) (P : Packing X)
    (seed : Fin 6 → X) (hs : ∀ i j, seed i = seed j → i = j) :
    ∃ a : I → PredS X, ∀ i j, a i = a j → i = j := by
  let a : I → PredS X := F.wf.fix (extend F P seed)
  have step : ∀ i j, F.lt j i → a i ≠ a j := by
    intro i
    induction i using F.wf.induction with
    | h i ih =>
      intro j g
      have e : a i = extend F P seed i (fun k _ => a k) := F.wf.fix_eq _ _
      rw [e]
      apply fresh em F P seed hs i (fun k _ => a k) _ j g
      intro k l u v eq
      rcases F.cmp k l with c|c|c
      · exact c
      · exact False.elim (ih l v k c eq.symm)
      · exact False.elim (ih k u l c eq)
  refine ⟨a, ?_⟩
  intro i j e
  rcases F.cmp i j with c|c|c
  · exact c
  · exact False.elim (step j i c e.symm)
  · exact False.elim (step i j c e)
end Quasi
#print axioms Quasi.obstruction
