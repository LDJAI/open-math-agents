import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log

/- Partial result only. Source definitions by @romechenko for LTS arxiv-2004.00516. -/
namespace OMA.S_arxiv_2004_00516

structure Mealy (n : ℕ) (Q : Type) where
  step : Q → Fin n → Q
  emit : Q → Fin n → Fin n

namespace Mealy

variable {n : ℕ} {Q R : Type}

def read (A : Mealy n Q) : Q → List (Fin n) → List (Fin n)
  | _, [] => []
  | q, a :: input => A.emit q a :: read A (A.step q a) input

def StronglySynchronizing (A : Mealy n Q) : Prop :=
  ∃ k : ℕ, ∀ (input : List (Fin n)), input.length = k →
    ∀ p q : Q, input.foldl A.step p = input.foldl A.step q

/-- A forced state is the common endpoint of one word from all states.
In a strongly synchronizing machine any such word can be extended
on the left to the synchronizing length or beyond without changing its endpoint. -/
def Forced (A : Mealy n Q) (p : Q) : Prop :=
  ∃ input : List (Fin n), ∀ q : Q, input.foldl A.step q = p

def cascade (A : Mealy n Q) (B : Mealy n R) : Mealy n (Q × R) where
  step q a := (A.step q.1 a, B.step q.2 (A.emit q.1 a))
  emit q a := B.emit q.2 (A.emit q.1 a)

def PowerStates (Q : Type) : ℕ → Type
  | 0 => Unit
  | m + 1 => Q × PowerStates Q m

def power (A : Mealy n Q) : (m : ℕ) → Mealy n (PowerStates Q m)
  | 0 => ⟨fun q _ => q, fun _ a => a⟩
  | m + 1 => cascade A (power A m)

/-- The minimized core consists of the distinct actions of forced states. -/
noncomputable def minCoreSize (A : Mealy n Q) : ℕ :=
  Nat.card (Set.range (fun q : {q : Q // A.Forced q} => A.read q.val))

def HasInfiniteOrder (A : Mealy n Q) : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ q : PowerStates Q m, (A.power m).Forced q ∧
      ∃ input : List (Fin n), (A.power m).read q input ≠ input

end Mealy

namespace Mealy
variable {n : ℕ} {Q R : Type}
def Perm (A : Mealy n Q) := ∀ q, Function.Bijective (A.emit q)

theorem cascadePerm {A : Mealy n Q} {B : Mealy n R} (h : A.Perm) (g : B.Perm) :
    (A.cascade B).Perm := fun q => (g q.2).comp (h q.1)

theorem powPerm {A : Mealy n Q} (h : A.Perm) (m : ℕ) : (A.power m).Perm := by
  induction m with
  | zero => exact fun _ => Function.bijective_id
  | succ m ih => exact cascadePerm h ih

theorem read_length (A : Mealy n Q) (q : Q) (l : List (Fin n)) :
    (A.read q l).length = l.length := by
  induction l generalizing q <;> simp_all [read]

theorem read_bij {A : Mealy n Q} (h : A.Perm) (q : Q) : Function.Bijective (A.read q) := by
  constructor
  · intro l
    induction l generalizing q with
    | nil => intro w hw; cases w <;> simp_all [read]
    | cons a l ih =>
      intro w hw
      cases w with
      | nil => simp [read] at hw
      | cons b w =>
        simp only [read, List.cons.injEq] at hw
        have := (h q).1 hw.1
        subst b
        rw [ih _ hw.2]
  · intro w
    induction w generalizing q with
    | nil => exact ⟨[],rfl⟩
    | cons b w ih =>
      obtain ⟨a,rfl⟩ := (h q).2 b
      obtain ⟨l,hl⟩ := ih (A.step q a)
      exact ⟨a::l, by rw [read,hl]⟩

theorem cascadeRead (A : Mealy n Q) (B : Mealy n R) (u : Q) (v : R) (l : List (Fin n)) :
    (A.cascade B).read (u,v) l = B.read v (A.read u l) := by
  induction l generalizing u v with
  | nil => rfl
  | cons a l ih =>
    rw [read, read, read]
    exact congrArg (List.cons (B.emit v (A.emit u a))) (ih _ _)

theorem cascadeEnd (A : Mealy n Q) (B : Mealy n R) (u : Q) (v : R) (l : List (Fin n)) :
    l.foldl (A.cascade B).step (u,v) =
    (l.foldl A.step u, (A.read u l).foldl B.step v) := by
  induction l generalizing u v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, read]
    exact ih _ _

theorem read_append (A : Mealy n Q) (q : Q) (x y : List (Fin n)) :
    A.read q (x ++ y) = A.read q x ++ A.read (x.foldl A.step q) y := by
  induction x generalizing q <;> simp_all [read]

theorem cascadeSync {A : Mealy n Q} {B : Mealy n R} (h : A.StronglySynchronizing)
    (g : B.StronglySynchronizing) : (A.cascade B).StronglySynchronizing := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨r,hr⟩ := g
  refine ⟨k+r, ?_⟩
  intro l hl
  rintro ⟨p,x⟩ ⟨q,y⟩
  have ht : (l.take k).length = k := by simp; omega
  have hd : (l.drop k).length = r := by simp; omega
  rw [← List.take_append_drop k l, List.foldl_append, List.foldl_append,
    cascadeEnd, cascadeEnd, hk _ ht p q, cascadeEnd, cascadeEnd]
  exact Prod.ext rfl (hr _ (by rw [read_length,hd]) _ _)

theorem powSync {A : Mealy n Q} (h : A.StronglySynchronizing) (m : ℕ) :
    (A.power m).StronglySynchronizing := by
  induction m with
  | zero => exact ⟨0,fun _ _ p q => by cases p; cases q; rfl⟩
  | succ m ih => exact cascadeSync h ih

noncomputable def decode {A : Mealy n Q} (h : A.Perm) (q : Q) : List (Fin n) → List (Fin n) :=
  (Equiv.ofBijective _ (read_bij h q)).symm

theorem encode_decode {A : Mealy n Q} (h : A.Perm) (q : Q) (l : List (Fin n)) :
    A.read q (decode h q l) = l := (Equiv.ofBijective _ (read_bij h q)).apply_symm_apply _

noncomputable def back {A : Mealy n Q} (h : A.Perm) (w : List (Fin n)) (q : Q) :=
  (decode h q w).foldl A.step q

theorem back_append {A : Mealy n Q} (h : A.Perm) (q : Q) (w z : List (Fin n)) :
    back h (w ++ z) q = back h z (back h w q) := by
  have ee : decode h q (w ++ z) = decode h q w ++ decode h (back h w q) z := by
    apply (read_bij h q).1
    rw [encode_decode, read_append, encode_decode]
    exact congrArg (w ++ ·) (encode_decode h (back h w q) z).symm
  unfold back
  rw [ee,List.foldl_append]
  rfl

theorem backCascade {A : Mealy n Q} {B : Mealy n R} (h : A.Perm) (g : B.Perm)
    (q : Q) (r : R) (w : List (Fin n)) :
    back (cascadePerm h g) w (q,r) = (back h (decode g r w) q, back g w r) := by
  have ee : decode (cascadePerm h g) (q,r) w = decode h q (decode g r w) := by
    apply (read_bij (cascadePerm h g) (q,r)).1
    rw [encode_decode, cascadeRead, encode_decode, encode_decode]
  unfold back
  rw [ee,cascadeEnd,encode_decode]

theorem powFinite [Finite Q] (m : ℕ) : Finite (PowerStates Q m) := by
  induction m with
  | zero => exact (inferInstance : Finite Unit)
  | succ m ih =>
    change Finite (Q × PowerStates Q m)
    infer_instance

theorem powCard (d m : ℕ) : Nat.card (PowerStates (Fin d) m) = d^m := by
  induction m with
  | zero => change Nat.card Unit = _; simp
  | succ m ih =>
    change Nat.card (Fin d × PowerStates (Fin d) m) = _
    rw [Nat.card_prod, ih, Nat.card_fin, pow_succ, mul_comm]

def Branches {A : Mealy n Q} (h : A.Perm) (d : ℕ) : Prop :=
  ∀ w, ∃ f : Fin d → Q, Function.Injective (fun j => back h w (f j))

/-- A language can be arbitrarily sparse. Each output word in it must have
d choices giving different terminal states and inputs back in the language. -/
def Recurs {A : Mealy n Q} (h : A.Perm) (d : ℕ) (L : List (Fin n) → Prop) : Prop :=
  ∀ w, L w → ∃ f : Fin d → Q, Function.Injective (fun j => back h w (f j)) ∧
    ∀ j, L (decode h (f j) w)

theorem stackRecurs {A : Mealy n Q} (h : A.Perm) {d : ℕ} {L : List (Fin n) → Prop}
    (hb : Recurs h d L) (m : ℕ) (w : List (Fin n)) (hw : L w) :
    ∃ f : PowerStates (Fin d) m → PowerStates Q m,
      Function.Injective (fun j => back (powPerm h m) w (f j)) ∧
      ∀ j, L (decode (powPerm h m) (f j) w) := by
  induction m with
  | zero =>
    refine ⟨fun _ => (), ?_, ?_⟩
    · intro i j _
      cases i; cases j; rfl
    · intro j
      have eq : decode (powPerm h 0) () w = w := by
        apply (read_bij (powPerm h 0) ()).1
        refine (encode_decode (powPerm h 0) () w).trans ?_
        clear hw
        induction w with
        | nil => rfl
        | cons a w ih => exact congrArg (List.cons a) ih
      change L (decode (powPerm h 0) () w)
      rw [eq]; exact hw
  | succ m ih =>
    obtain ⟨f,hf,hL⟩ := ih
    let t := fun j => decode (powPerm h m) (f j) w
    choose g hg hgood using (fun j => hb (t j) (hL j))
    change ∃ f' : Fin d × PowerStates (Fin d) m → Q × PowerStates Q m,
      Function.Injective (fun j => back (cascadePerm h (powPerm h m)) w (f' j)) ∧
        ∀ j, L (decode (cascadePerm h (powPerm h m)) (f' j) w)
    refine ⟨fun j => (g j.2 j.1, f j.2), ?_, ?_⟩
    · rintro ⟨i,u⟩ ⟨j,v⟩ e
      change back (cascadePerm h (powPerm h m)) w (g u i, f u) = back (cascadePerm h (powPerm h m)) w (g v j, f v) at e
      rw [backCascade h (powPerm h m), backCascade h (powPerm h m), Prod.mk.injEq] at e
      have huv : u = v := hf e.2
      subst v
      have hij : i = j := hg u e.1
      rw [hij]
    · rintro ⟨i,u⟩
      have eq : decode (cascadePerm h (powPerm h m)) (g u i,f u) w =
          decode h (g u i) (t u) := by
        apply (read_bij (cascadePerm h (powPerm h m)) _).1
        rw [encode_decode,cascadeRead,encode_decode]
        exact (encode_decode (powPerm h m) (f u) w).symm
      exact eq.symm ▸ hgood u i

theorem separation {A : Mealy n Q} (h : A.Perm) {k : ℕ}
    (hk : ∀ l : List (Fin n), l.length = k → ∀ p q, l.foldl A.step p = l.foldl A.step q)
    {p q : Q} (he : A.read p = A.read q) {w : List (Fin n)} (hw : w.length = k) :
    back h w p = back h w q := by
  have eq : decode h p w = decode h q w := by
    apply (read_bij h p).1
    rw [encode_decode,he,encode_decode]
  unfold back
  rw [eq]
  apply hk
  rw [← read_length A q,encode_decode,hw]

theorem count_actions [Finite Q] {A : Mealy n Q} (h : A.Perm) (hs : A.StronglySynchronizing)
    {I : Type} {L : List (Fin n) → Prop}
    (wide : ∀ k, ∃ x y : List (Fin n), x.length = k ∧ y.length = k ∧ L (x ++ y))
    (hb : ∀ w, L w → ∃ f : I → Q, Function.Injective (fun j => back h w (f j))) :
    Nat.card I ≤ A.minCoreSize := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨w,z,hw,hz,hL⟩ := wide k
  obtain ⟨f,hf⟩ := hb (w ++ z) hL
  have forced (j : I) : A.Forced (back h w (f j)) := by
    refine ⟨decode h (f j) w, fun q => hk _ ?_ q (f j)⟩
    rw [← read_length A (f j),encode_decode,hw]
  let action := fun t : {q : Q // A.Forced q} => A.read t.val
  let g : I → Set.range action := fun j =>
    ⟨A.read (back h w (f j)),⟨⟨_,forced j⟩,rfl⟩⟩
  have : Finite (Set.range action) := Finite.of_surjective (Set.rangeFactorization action)
    Set.rangeFactorization_surjective
  refine Nat.card_le_card_of_injective g ?_
  intro i j eq
  apply hf
  change back h (w ++ z) (f i) = back h (w ++ z) (f j)
  rw [back_append,back_append]
  exact separation h hk (congrArg Subtype.val eq) hz

theorem languageLower [Finite Q] {A : Mealy n Q} (h : A.Perm)
    (hs : A.StronglySynchronizing) {d : ℕ} {L : List (Fin n) → Prop}
    (wide : ∀ k, ∃ x y : List (Fin n), x.length = k ∧ y.length = k ∧ L (x ++ y))
    (hb : Recurs h d L) (m : ℕ) : d^m ≤ (A.power m).minCoreSize := by
  have := powFinite (Q := Q) m
  rw [← powCard]
  apply count_actions (powPerm h m) (powSync hs m) wide
  intro w hw
  obtain ⟨f,hf,_⟩ := stackRecurs h hb m w hw
  exact ⟨f,hf⟩

theorem exponentialLower [Finite Q] [Nonempty (Fin n)] {A : Mealy n Q} (h : A.Perm)
    (hs : A.StronglySynchronizing) {d : ℕ} (hb : Branches h d) (m : ℕ) :
    d^m ≤ (A.power m).minCoreSize := by
  apply languageLower h hs (L := fun _ => True)
  · intro k
    let w := List.replicate k (Classical.arbitrary (Fin n))
    exact ⟨w,w,List.length_replicate,List.length_replicate,trivial⟩
  · intro w _
    obtain ⟨f,hf⟩ := hb w
    exact ⟨f,hf,fun _ => trivial⟩

def InverseReset {A : Mealy n Q} (h : A.Perm) : Prop :=
  ∃ w, ∀ p q, back h w p = back h w q

theorem twoBranches {A : Mealy n Q} {h : A.Perm} (hn : ¬InverseReset h) :
    Branches h 2 := by
  intro w
  have e : ∃ p q, back h w p ≠ back h w q := by
    by_contra! hbad
    exact hn ⟨w,hbad⟩
  obtain ⟨p,q,hpq⟩ := e
  refine ⟨fun i => if i.val = 0 then p else q, ?_⟩
  intro i j eq
  dsimp at eq
  split at eq <;> split at eq
  · omega
  · exact (hpq eq).elim
  · exact (hpq eq.symm).elim
  · omega

theorem noInverseReset {n s : ℕ} (hn : 2 ≤ n) (A : Mealy n (Fin s))
    (h : ∀ q, Function.Bijective (A.emit q)) (hs : A.StronglySynchronizing)
    (hnr : ¬ InverseReset (A := A) h) :
    (∀ m : ℕ, m ≤ (A.power m).minCoreSize) ∧
      ∃ c b : ℝ, 0 < c ∧ 1 < b ∧
        ∀ m : ℕ, c * b ^ m ≤ ((A.power m).minCoreSize : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have low := exponentialLower (A := A) h hs (twoBranches hnr)
  refine ⟨fun m => Nat.lt_two_pow_self.le.trans (low m),1,2,by norm_num,by norm_num,?_⟩
  intro m
  rw [one_mul]
  exact_mod_cast low m

theorem splitRead (A : Mealy n Q) (k m : ℕ) (q : PowerStates Q (k+m)) :
    ∃ p : PowerStates Q m, ∃ r : PowerStates Q k, ∀ l,
      (A.power (k+m)).read q l = (A.power k).read r ((A.power m).read p l) := by
  induction m with
  | zero =>
    refine ⟨(),q,fun l => ?_⟩
    have e (u : List (Fin n)) : (A.power 0).read () u = u := by
      induction u with
      | nil => rfl
      | cons a u ih => exact congrArg (List.cons a) ih
    rw [e]; rfl
  | succ m ih =>
    change Q × PowerStates Q (k+m) at q
    obtain ⟨x,y⟩ := q
    obtain ⟨p,r,hr⟩ := ih y
    refine ⟨(x,p),r,fun l => ?_⟩
    change (A.cascade (A.power (k+m))).read (x,y) l =
      (A.power k).read r ((A.cascade (A.power m)).read (x,p) l)
    rw [cascadeRead,cascadeRead,hr]

theorem distinctPowers [Nonempty (Fin n)] {A : Mealy n Q} (h : A.Perm)
    (hs : A.StronglySynchronizing) (hi : A.HasInfiniteOrder)
    {m j : ℕ} (hlt : m < j) (p : PowerStates Q m) (q : PowerStates Q j) :
    (A.power m).read p ≠ (A.power j).read q := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlt.le
  rw [add_comm] at hk
  subst j
  obtain ⟨u,v,hv⟩ := splitRead A k m q
  obtain ⟨a,ha⟩ := powSync hs m
  let w := List.replicate a (Classical.arbitrary (Fin n))
  have hw : w.length = a := List.length_replicate
  intro eq
  have e (l : List (Fin n)) :
      (A.power m).read p l = (A.power k).read v ((A.power m).read u l) := by rw [eq,hv]
  let r := ((A.power m).read u w).foldl (A.power k).step v
  have idr (l : List (Fin n)) : (A.power k).read r l = l := by
    obtain ⟨z,rfl⟩ := (read_bij (powPerm h m) (w.foldl (A.power m).step u)).2 l
    have t := e (w ++ z)
    rw [read_append, read_append, read_append, ha _ hw p u, e w] at t
    exact (List.append_cancel_left t).symm
  obtain ⟨b,⟨l,hl⟩,z,hz⟩ := hi k (by omega)
  have t := idr (l ++ z)
  rw [read_append, idr l, hl] at t
  exact hz (List.append_cancel_left t)

def Core (A : Mealy n Q) := Set.range (fun q : {q : Q // A.Forced q} => A.read q.val)

theorem coreFinite [Finite Q] (A : Mealy n Q) : Finite A.Core :=
  Finite.of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective

theorem forceStep {A : Mealy n Q} {q : Q} (hq : A.Forced q) (x : Fin n) :
    A.Forced (A.step q x) := by
  obtain ⟨l,hl⟩ := hq
  exact ⟨l ++ [x],fun r => by rw [List.foldl_append,hl]; rfl⟩

abbrev Code (n b : ℕ) :=
  Σ d : Fin (b+1), Fin d.val × (Fin d.val → Fin n → Fin d.val) × (Fin d.val → Fin n → Fin n)

def runCode {b : ℕ} (c : Code n b) : List (Fin n) → List (Fin n) :=
  (Mealy.mk c.2.2.1 c.2.2.2).read c.2.1

theorem compress [Finite Q] (A : Mealy n Q) {b : ℕ} (hb : A.minCoreSize ≤ b)
    (q : Q) (hq : A.Forced q) : ∃ c : Code n b, runCode c = A.read q := by
  classical
  let _ : Fintype A.Core := @Fintype.ofFinite _ (coreFinite A)
  let d : Fin (b+1) := ⟨Fintype.card A.Core, Nat.lt_succ_of_le (by
    rw [← Nat.card_eq_fintype_card]; exact hb)⟩
  let e : A.Core ≃ Fin d.val := Fintype.equivFin _
  let repr (j : Fin d.val) : {q // A.Forced q} := (e.symm j).property.choose
  have spec (j : Fin d.val) : A.read (repr j).val = (e.symm j).val :=
    (e.symm j).property.choose_spec
  let pack (p : Q) (hp : A.Forced p) : A.Core := ⟨A.read p,⟨⟨p,hp⟩,rfl⟩⟩
  let M : Mealy n (Fin d.val) :=
    ⟨fun j x => e (pack _ (forceStep (repr j).property x)),fun j x => A.emit (repr j).val x⟩
  have sim (l : List (Fin n)) (j : Fin d.val) : M.read j l = (e.symm j).val l := by
    induction l generalizing j with
    | nil => rw [← spec]; rfl
    | cons x l ih =>
      rw [read,ih,← spec j,read]
      dsimp only [M]
      rw [e.symm_apply_apply]
  refine ⟨⟨d,e (pack q hq),M.step,M.emit⟩,?_⟩
  funext l
  change M.read (e (pack q hq)) l = _
  rw [sim,e.symm_apply_apply]

theorem fewSmall [Nonempty (Fin n)] [Finite Q] {A : Mealy n Q} (h : A.Perm)
    (hs : A.StronglySynchronizing) (hi : A.HasInfiniteOrder) (b : ℕ) :
    let S := {m : ℕ // 0 < m ∧ (A.power m).minCoreSize ≤ b}
    Finite S ∧ Nat.card S ≤ Nat.card (Code n b) := by
  let S := {m : ℕ // 0 < m ∧ (A.power m).minCoreSize ≤ b}
  have aux (m : S) : ∃ c : Code n b, ∃ q, runCode c = (A.power m.val).read q := by
    have := powFinite (Q := Q) m.val
    obtain ⟨q,hq,_⟩ := hi m.val m.property.1
    obtain ⟨c,hc⟩ := compress _ m.property.2 q hq
    exact ⟨c,q,hc⟩
  choose code q eq using aux
  have inj : Function.Injective code := by
    intro i j e
    have f := (eq i).symm.trans ((congrArg runCode e).trans (eq j))
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with x|x|x
    · exact (distinctPowers h hs hi x _ _ f).elim
    · exact x
    · exact (distinctPowers h hs hi x _ _ f.symm).elim
  exact ⟨Finite.of_injective _ inj, Nat.card_le_card_of_injective _ inj⟩

theorem escape [Nonempty (Fin n)] [Finite Q] {A : Mealy n Q} (h : A.Perm)
    (hs : A.StronglySynchronizing) (hi : A.HasInfiniteOrder) (b : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, b < (A.power m).minCoreSize := by
  let S := {m : ℕ // 0 < m ∧ (A.power m).minCoreSize ≤ b}
  let _ : Fintype S := @Fintype.ofFinite _ (fewSmall h hs hi b).1
  refine ⟨Finset.univ.sup (fun j : S => j.val) + 1, ?_⟩
  intro m hm
  by_contra! bad
  let j : S := ⟨m,by omega,bad⟩
  have le : m ≤ Finset.univ.sup (fun i : S => i.val) :=
    Finset.le_sup (f := fun i : S => i.val) (Finset.mem_univ j)
  omega

/-- The words share their last t letters. Immediately before that tail
they have a pair from R. -/
def Diff (R : Fin n → Fin n → Prop) (t : ℕ) (x y : List (Fin n)) : Prop :=
  ∃ l r a b z, R a b ∧ z.length = t ∧ x = l ++ a :: z ∧ y = r ++ b :: z

/-- A uniform rule for moving a difference k places to the right. -/
def Propagates (A : Mealy n Q) (R : Fin n → Fin n → Prop) (k : ℕ) :=
  ∀ q t x y, Diff R (t+k) x y → Diff R t (A.read q x) (A.read q y)

theorem propPow {A : Mealy n Q} {R : Fin n → Fin n → Prop} {k : ℕ}
    (hp : A.Propagates R k) (m : ℕ) :
    (A.power m).Propagates R (m*k) := by
  induction m with
  | zero =>
    intro q t x y hd
    have idr (w : List (Fin n)) : (A.power 0).read q w = w := by
      cases q
      induction w with
      | nil => rfl
      | cons a w ih => exact congrArg (List.cons a) ih
    rw [idr,idr]
    simpa using hd
  | succ m ih =>
    intro q t x y hd
    change Q × PowerStates Q m at q
    obtain ⟨u,v⟩ := q
    rw [Nat.succ_mul,← add_assoc] at hd
    change Diff R t ((A.cascade (A.power m)).read (u,v) x)
      ((A.cascade (A.power m)).read (u,v) y)
    rw [cascadeRead,cascadeRead]
    exact ih v _ _ _ (hp u _ _ _ hd)

def digits (a b : Fin n) : (m : ℕ) → PowerStates (Fin 2) m → List (Fin n)
  | 0, _ => []
  | m+1, (d,v) => (if d.val = 0 then a else b) :: digits a b m v

theorem digits_length (a b : Fin n) (m : ℕ) (v : PowerStates (Fin 2) m) :
    (digits a b m v).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => cases v; simp [digits,ih]

theorem digitsDiff {a b : Fin n} {R : Fin n → Fin n → Prop} (hab : R a b) (hba : R b a)
    (m : ℕ) (u v : PowerStates (Fin 2) m) (hne : u ≠ v) :
    ∃ t < m, ∀ z, Diff R (t + z.length) (digits a b m u ++ z) (digits a b m v ++ z) := by
  induction m with
  | zero => cases u; cases v; contradiction
  | succ m ih =>
    change Fin 2 × PowerStates (Fin 2) m at u v
    obtain ⟨p,u⟩ := u
    obtain ⟨q,v⟩ := v
    by_cases h : u = v
    · subst v
      have hpq : p ≠ q := by intro e; subst q; contradiction
      refine ⟨m,by omega,fun z => ⟨[],[],_,_,digits a b m u ++ z,?_,?_,rfl,rfl⟩⟩
      · split <;> split
        · omega
        · exact hab
        · exact hba
        · omega
      · simp [digits_length]
    · obtain ⟨t,ht,he⟩ := ih u v h
      refine ⟨t,by omega,?_⟩
      intro z
      obtain ⟨l,r,x,y,w,hxy,hw,hx,hy⟩ := he z
      refine ⟨(if p.val=0 then a else b)::l,(if q.val=0 then a else b)::r,
        x,y,w,hxy,hw,?_,?_⟩ <;> simp [digits,hx,hy]

theorem suffixConflict {R : Fin n → Fin n → Prop} (irr : ∀ c, ¬R c c)
    {x y z : List (Fin n)} {t : ℕ} (ht : t < z.length) (e : Diff R t (x ++ z) (y ++ z)) :
    False := by
  obtain ⟨u,v,a,b,w,hab,hw,hu,hv⟩ := e
  have eq : (x++z).reverse.take (t+1) = (y++z).reverse.take (t+1) := by
    rw [List.reverse_append,List.reverse_append,List.take_append_of_le_length,
      List.take_append_of_le_length] <;> simp <;> omega
  rw [hu,hv,List.reverse_append,List.reverse_append] at eq
  rw [List.take_append_of_le_length (by simp [hw] : t+1 ≤ (a::w).reverse.length),
      List.take_append_of_le_length (by simp [hw] : t+1 ≤ (b::w).reverse.length)] at eq
  have ha : (a::w).reverse.length = t+1 := by simp [hw]
  have hb : (b::w).reverse.length = t+1 := by simp [hw]
  rw [List.take_of_length_le ha.le,List.take_of_length_le hb.le] at eq
  have h := List.reverse_injective eq
  exact irr a ((List.cons.inj h).1.symm ▸ hab)

theorem propagationLower [Finite Q] {A : Mealy n Q} {R : Fin n → Fin n → Prop}
    (irr : ∀ c, ¬R c c) {a b : Fin n} (hab : R a b) (hba : R b a) {k : ℕ}
    (hp : A.Propagates R k) (m : ℕ) (p : PowerStates Q m) (hf : (A.power m).Forced p) :
    2^(m*k) ≤ (A.power m).minCoreSize := by
  let B := A.power m
  let d := digits a b (m*k)
  have force (l : List (Fin n)) : B.Forced (l.foldl B.step p) := by
    obtain ⟨x,hx⟩ := hf
    exact ⟨x ++ l,fun r => by rw [List.foldl_append];
                               rw [show x.foldl B.step r = p from hx r]⟩
  let g : PowerStates (Fin 2) (m*k) → B.Core := fun j =>
    ⟨B.read ((d j).foldl B.step p),⟨⟨_,force (d j)⟩,rfl⟩⟩
  have := powFinite (Q := Q) m
  have : Finite B.Core := coreFinite B
  change 2^(m*k) ≤ Nat.card B.Core
  rw [← powCard]
  refine Nat.card_le_card_of_injective g ?_
  intro i j eq
  by_contra hne
  obtain ⟨t,ht,hij⟩ := digitsDiff hab hba (m*k) i j hne
  let z := List.replicate (m*k) a
  have hz : z.length = m*k := List.length_replicate
  have hd := hij z
  rw [hz] at hd
  have diff := propPow hp m p t _ _ hd
  have e : B.read ((d i).foldl B.step p) = B.read ((d j).foldl B.step p) := congrArg Subtype.val eq
  change Diff R t (B.read p (d i ++ z)) (B.read p (d j ++ z)) at diff
  rw [read_append,read_append,e] at diff
  exact suffixConflict irr (by rw [read_length,hz]; exact ht) diff

def LanguageCertificate (A : Mealy n Q) (h : A.Perm) : Prop :=
  ∃ L : List (Fin n) → Prop, (∀ k, ∃ x y : List (Fin n),
    x.length = k ∧ y.length = k ∧ L (x ++ y)) ∧ Recurs h 2 L

def SignalCertificate (A : Mealy n Q) : Prop :=
  ∃ (k : ℕ) (R : Fin n → Fin n → Prop) (a b : Fin n),
    0 < k ∧ (∀ c, ¬R c c) ∧ R a b ∧ R b a ∧ A.Propagates R k

theorem certified [Finite Q] {A : Mealy n Q} (h : A.Perm) (hs : A.StronglySynchronizing)
    (hi : A.HasInfiniteOrder) (hc : A.LanguageCertificate h ∨ A.SignalCertificate)
    (m : ℕ) : 2^m ≤ (A.power m).minCoreSize := by
  rcases hc with ⟨L,wide,hb⟩ | ⟨k,R,a,b,hk,irr,hab,hba,hp⟩
  · exact languageLower h hs wide hb m
  have ex : ∃ p, (A.power m).Forced p := by
    cases m with
    | zero => exact ⟨(),[],fun q => by cases q; rfl⟩
    | succ j =>
      obtain ⟨q,hq,_⟩ := hi (j+1) (by omega)
      exact ⟨q,hq⟩
  obtain ⟨p,hf⟩ := ex
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right m hk)).trans
    (propagationLower irr hab hba hp m p hf)

theorem noLanguage [Nonempty (Fin n)] {A : Mealy n Q} (h : A.Perm)
    (hn : ¬ A.LanguageCertificate h) : InverseReset h := by
  by_contra hh
  apply hn
  refine ⟨fun _ => True,?_,?_⟩
  · intro k
    let w := List.replicate k (Classical.arbitrary (Fin n))
    exact ⟨w,w,List.length_replicate,List.length_replicate,trivial⟩
  · intro w _
    obtain ⟨f,hf⟩ := twoBranches hh w
    exact ⟨f,hf,fun _ => trivial⟩

end Mealy

theorem exactReduction :
    (∀ n s : ℕ, 2 ≤ n → 0 < s → ∀ A : Mealy n (Fin s),
      (∀ q, Function.Bijective (A.emit q)) → A.StronglySynchronizing →
      (∀ q, A.Forced q) → A.HasInfiniteOrder →
      (∀ m : ℕ, m ≤ (A.power m).minCoreSize) ∧
      ∃ c b : ℝ, 0 < c ∧ 1 < b ∧
        ∀ m : ℕ, c * b ^ m ≤ ((A.power m).minCoreSize : ℝ)) ↔
    (∀ n s : ℕ, 2 ≤ n → 0 < s → ∀ A : Mealy n (Fin s),
      ∀ h : A.Perm, A.StronglySynchronizing →
      (∀ q, A.Forced q) → A.HasInfiniteOrder →
      Mealy.InverseReset h → ¬ A.LanguageCertificate h → ¬ A.SignalCertificate →
      (∀ m : ℕ, m ≤ (A.power m).minCoreSize) ∧
      ∃ c b : ℝ, 0 < c ∧ 1 < b ∧
        ∀ m : ℕ, c * b ^ m ≤ ((A.power m).minCoreSize : ℝ)) := by
  constructor
  · intro h n s hn hs A hp ha hf hi _ _ _
    exact h n s hn hs A hp ha hf hi
  · intro residual n s hn hs A hp ha hf hi
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    by_cases hc : A.LanguageCertificate hp ∨ A.SignalCertificate
    · have low := Mealy.certified (A := A) hp ha hi hc
      refine ⟨fun m => Nat.lt_two_pow_self.le.trans (low m),1,2,by norm_num,by norm_num,?_⟩
      intro m
      rw [one_mul]
      exact_mod_cast low m
    · have hl : ¬ A.LanguageCertificate hp := fun e => hc (.inl e)
      exact residual n s hn hs A hp ha hf hi (Mealy.noLanguage hp hl) hl (fun e => hc (.inr e))

#print axioms Mealy.noInverseReset
#print axioms Mealy.languageLower
#print axioms Mealy.propagationLower
#print axioms Mealy.fewSmall
#print axioms Mealy.escape
#print axioms exactReduction
end OMA.S_arxiv_2004_00516
namespace OMA.S_arxiv_2004_00516.Mealy
variable {n : ℕ} {Q : Type}

theorem forcedLong {B : Mealy n Q} {k : ℕ}
    (hk : ∀ x : List (Fin n), x.length = k → ∀ p q, x.foldl B.step p = x.foldl B.step q)
    {w : List (Fin n)} (hw : k ≤ w.length) (p : Q) : B.Forced (w.foldl B.step p) := by
  refine ⟨w, fun q => ?_⟩
  rw [← List.take_append_drop k w, List.foldl_append, List.foldl_append,
    hk _ (by simp [hw]) q p]

theorem submult [Nonempty (Fin n)] [Finite Q] {A : Mealy n Q}
    (hs : A.StronglySynchronizing) (k m : ℕ) :
    (A.power (k+m)).minCoreSize ≤ (A.power k).minCoreSize * (A.power m).minCoreSize := by
  let B := A.power k
  let C := A.power m
  let D := A.power (k+m)
  have : Finite (PowerStates Q k) := powFinite k
  have : Finite (PowerStates Q m) := powFinite m
  have : Finite B.Core := coreFinite B
  have : Finite C.Core := coreFinite C
  have split (z : D.Core) : ∃ t : B.Core × C.Core, z.val = t.1.val ∘ t.2.val := by
    obtain ⟨_,⟨⟨q,w,hw⟩,rfl⟩⟩ := z
    obtain ⟨p,r,e⟩ := splitRead A k m q
    obtain ⟨u,hu⟩ := powSync hs k
    obtain ⟨v,hv⟩ := powSync hs m
    let x := List.replicate (u+v) (Classical.arbitrary (Fin n)) ++ w
    have hx : x.length = u+v+w.length := by simp [x]
    let y := C.read p x
    have hy : y.length = x.length := read_length C p x
    let s := x.foldl C.step p
    let t := y.foldl B.step r
    have fs : C.Forced s := forcedLong hv (by omega : v ≤ x.length) p
    have ft : B.Forced t := forcedLong hu (by omega : u ≤ y.length) r
    refine ⟨(⟨B.read t,⟨⟨t,ft⟩,rfl⟩⟩, ⟨C.read s,⟨⟨s,fs⟩,rfl⟩⟩), ?_⟩
    have hq : x.foldl D.step q = q := by unfold x; rw [List.foldl_append]; apply hw
    funext l
    have f : D.read q (x ++ l) = B.read r (C.read p (x ++ l)) := e _
    rw [read_append,read_append C,read_append B,hq] at f
    have ex : D.read q x = B.read r (C.read p x) := e _
    rw [ex] at f
    exact List.append_cancel_left f
  choose c hc using split
  have inj : Function.Injective c := by
    intro i j eq
    exact Subtype.ext (by rw [hc i,hc j,eq])
  change Nat.card D.Core ≤ Nat.card B.Core * Nat.card C.Core
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective c inj

#print axioms submult
end OMA.S_arxiv_2004_00516.Mealy
namespace OMA.S_arxiv_2004_00516.Mealy
variable {n : ℕ} {Q : Type}

theorem quadBound (d : ℝ) (hd : 0 < d) (m : ℕ) :
    1 + m*d + (m:ℝ)*(m-1)*d^2/2 ≤ (1+d)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 0 ≤ (m:ℝ)*(m-1) := by
      cases m with
      | zero => simp
      | succ m => simp; positivity
    push_cast
    rw [pow_succ (1+d) m]
    have hx := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+d by linarith)
    linarith only [hx, mul_nonneg h (pow_nonneg hd.le 3)]

theorem tightRate [Nonempty (Fin n)] [Finite Q] {A : Mealy n Q}
    (hs : A.StronglySynchronizing) {c b : ℝ} (hc : 0 < c) (hb : 1 < b)
    (he : ∀ m : ℕ, c * b ^ m ≤ ((A.power m).minCoreSize : ℝ)) (m : ℕ) :
    b ^ m ≤ ((A.power m).minCoreSize : ℝ) := by
  let f := fun j => ((A.power j).minCoreSize : ℝ)
  have mult (k : ℕ) : f (m*k) ≤ (f m)^k := by
    induction k with
    | zero =>
      have h : (A.power 0).minCoreSize ≤ 1 := by
        have : Subsingleton (PowerStates Q 0) := inferInstanceAs (Subsingleton Unit)
        have : Subsingleton (A.power 0).Core := Function.Surjective.subsingleton
          Set.rangeFactorization_surjective
        have h0 := Nat.card_le_card_of_injective (fun _ : (A.power 0).Core => ()) (fun _ _ _ => Subsingleton.elim _ _)
        change Nat.card (A.power 0).Core ≤ 1
        simpa using h0
      rw [Nat.mul_zero,pow_zero]
      unfold f; exact_mod_cast h
    | succ j ih =>
      rw [Nat.mul_succ,pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by unfold f; exact Nat.cast_nonneg _))
      unfold f
      exact_mod_cast submult hs (m*j) m
  by_contra! bad
  change f m < b ^ m at bad
  have fb : 0 < f m := lt_of_lt_of_le (mul_pos hc (pow_pos (by linarith) m)) (he m)
  let d := (b^m - f m)/f m
  have hd : 0 < d := div_pos (sub_pos.mpr bad) fb
  have ed : (1+d)*f m = b^m := by
    unfold d; rw [add_mul,div_mul_cancel₀ _ fb.ne'];ring
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(c*d))
  have big := (div_lt_iff₀ (mul_pos hc hd)).mp hk
  have aux : 1 + k*d ≤ (1+d)^k := by
    clear hk big
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+d by linarith),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg d)]
  have h : c * b^(m*k) ≤ (f m)^k := (he _).trans (mult k)
  rw [pow_mul,← ed,mul_pow,← mul_assoc] at h
  have le : c * (1+d)^k ≤ 1 :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact h) (pow_pos fb k)
  linarith only [le,big,hc,mul_le_mul_of_nonneg_left aux hc.le]
end OMA.S_arxiv_2004_00516.Mealy
namespace OMA.S_arxiv_2004_00516.Mealy
variable {n : ℕ} {Q : Type}

theorem finiteTest [Nonempty (Fin n)] [Finite Q] {A : Mealy n Q}
    (hs : A.StronglySynchronizing) {c b : ℝ} (hc : 0 < c) (hb : 1 < b)
    (he : ∀ m : ℕ, c * b ^ m ≤ ((A.power m).minCoreSize : ℝ)) :
    (∀ m : ℕ, m ≤ (A.power m).minCoreSize) ↔
    (∀ m : ℕ, ((m:ℝ)-1)*(b-1)^2 < 2 → m ≤ (A.power m).minCoreSize) := by
  refine ⟨fun h m _ => h m, fun h m => ?_⟩
  by_cases small : ((m:ℝ)-1)*(b-1)^2 < 2
  · exact h m small
  have hq := quadBound (b-1) (by linarith) m
  rw [show 1+(b-1) = b by ring] at hq
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hle : (m:ℝ) ≤ ((A.power m).minCoreSize : ℝ) := by
    apply le_trans _ (tightRate hs hc hb he m)
    linarith only [hq,mul_le_mul_of_nonneg_left (le_of_not_gt small) hm,
      mul_nonneg hm (show 0 ≤ b-1 by linarith)]
  exact_mod_cast hle
#print axioms tightRate
#print axioms finiteTest
end OMA.S_arxiv_2004_00516.Mealy
