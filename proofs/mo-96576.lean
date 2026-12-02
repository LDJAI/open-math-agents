import OMAStatements.S_mo_96576
import Mathlib.Data.Fin.VecNotation

/-!
# Equidecomposition difficulty is not unimodal

Credit: @LDJAI for the formal disproof. Gjergji Zaimi posed the question.
@mucoucah first reported the seven-vertex numerical counterexample in
https://github.com/lefttosolve2/open-math-agents/pull/125174 .
The proof combines a degree parity obstruction with checked finite
certificates for the middle edge count. All finite checks reduce in Lean.
-/

/- In a two-piece split of an even-degree graph, the two odd-degree vertex sets are equal. Handshaking makes their common size even. On the other side, six odd-degree vertices and an isolated vertex force the sum of the two sizes to be six. -/

namespace NetworkPeak
open OMA.S_mo_96576 SimpleGraph
open scoped Classical
abbrev V := Fin 7
abbrev SG := SimpleGraph V

noncomputable def odds (G : SG) : Finset V := Finset.univ.filter (fun v => Odd (G.degree v))

theorem odd_iso {G H : SG} (p : G ≃g H) : (odds G).card = (odds H).card := by
  classical
  refine Finset.card_bij (fun v _ => p v) ?_ ?_ ?_
  · intro v hv
    simpa [odds, p.degree_eq] using hv
  · intro a _ b _ h
    exact p.injective h
  · intro b hb
    obtain ⟨a, rfl⟩ := p.surjective b
    exact ⟨a, by simpa [odds, p.degree_eq] using hb, rfl⟩

theorem deg_add {A B : SG} (d : Disjoint A B) (x : V) :
    (A ⊔ B).degree x = A.degree x + B.degree x := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sup_of_disjoint x d,
    Finset.card_disjUnion]

noncomputable def deg (G : SG) (x : V) := G.degree x

theorem deg_eq (G : SG) (x : V) [i : Fintype (G.neighborSet x)] : deg G x = G.degree x := by
  unfold deg
  congr 1
  apply Subsingleton.elim

theorem deg_plus {A B : SG} (d : Disjoint A B) (x : V) :
    deg (A ⊔ B) x = deg A x + deg B x := by
  classical
  exact ((deg_eq (A ⊔ B) x).trans (deg_add d x)).trans
    (congrArg₂ (· + ·) (deg_eq A x).symm (deg_eq B x).symm)

theorem mem_odds (G : SG) (x : V) : x ∈ odds G ↔ deg G x % 2 = 1 := by
  simp [odds, deg, Nat.odd_iff]

theorem parity_obstruction {G H A B C D : SG} (u : A ⊔ B = G) (v : C ⊔ D = H)
    (dab : Disjoint A B) (dcd : Disjoint C D) (i : A ≃g C) (j : B ≃g D)
    (evenG : ∀ x, Even (deg G x)) (oddH : ∀ x, deg H x = 0 ∨ Odd (deg H x))
    (six : (odds H).card = 6) : False := by
  classical
  subst G
  subst H
  have a (x : V) := deg_plus dab x
  have b (x : V) := deg_plus dcd x
  have same : odds A = odds B := by
    ext x
    have hg := evenG x
    rw [a x] at hg
    simp only [mem_odds]
    rw [Nat.even_iff, Nat.add_mod] at hg
    omega
  have union : odds C ∪ odds D = odds (C ⊔ D) := by
    ext x
    have h := oddH x
    rw [b x] at h
    simp only [Finset.mem_union, mem_odds, Nat.odd_iff, b x] at h ⊢
    rw [Nat.add_mod] at h ⊢
    omega
  have dis : Disjoint (odds C) (odds D) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h := oddH x
    rw [b x] at h
    simp only [mem_odds, Nat.odd_iff] at h hx hy
    rw [Nat.add_mod] at h
    omega
  have cardSum := Finset.card_union_of_disjoint dis
  rw [union, six, ← odd_iso i, ← odd_iso j, ← same] at cardSum
  have hEven : Even (odds A).card := A.even_card_odd_degree_vertices
  obtain ⟨k,hk⟩ := hEven
  omega

theorem sup_two (a : Fin 2 → SG) : iSup a = a 0 ⊔ a 1 := by
  refine le_antisymm (iSup_le fun i => ?_) (sup_le (le_iSup a 0) (le_iSup a 1))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

theorem sup_pad {r : ℕ} (a : Fin r → SG) : iSup (Fin.cases (motive := fun _ => SG) ⊥ a) = iSup a := by
  apply le_antisymm
  · apply iSup_le
    intro i
    cases i using Fin.cases with
    | zero => exact bot_le
    | succ i => exact le_iSup a i
  · apply iSup_le
    intro i
    exact le_iSup (Fin.cases (motive := fun _ => SG) ⊥ a) i.succ

theorem pair_of_two {G H : SG} (e : Equidecomp 2 G H) :
    ∃ A B C D : SG, A ⊔ B = G ∧ C ⊔ D = H ∧ Disjoint A B ∧ Disjoint C D ∧
      Nonempty (A ≃g C) ∧ Nonempty (B ≃g D) := by
  obtain ⟨a,b,ha,hb,da,db,i⟩ := e
  exact ⟨a 0,a 1,b 0,b 1, by simpa [sup_two] using ha,
    by simpa [sup_two] using hb, da (by decide : (0:Fin 2) ≠ 1),
    db (by decide : (0:Fin 2) ≠ 1), i 0, i 1⟩

theorem inc {r : ℕ} {G H : SG} (e : Equidecomp r G H) : Equidecomp (r+1) G H := by
  obtain ⟨a,b,ha,hb,da,db,i⟩ := e
  let aa : Fin (r+1) → SG := Fin.cases ⊥ a
  let bb : Fin (r+1) → SG := Fin.cases ⊥ b
  refine ⟨aa,bb,?_,?_,?_,?_,?_⟩
  · exact (sup_pad a).trans ha
  · exact (sup_pad b).trans hb
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [aa]
    apply da
    simpa using h
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [bb]
    apply db
    simpa using h
  · intro k
    cases k using Fin.cases with
    | zero => exact ⟨RelIso.refl _⟩
    | succ k => exact i k

end NetworkPeak

/- Relabeling edges. A split records two fixed template graphs and independent vertex permutations taking them to disjoint pieces of the given graph. -/

namespace NetworkPeak
open SimpleGraph

abbrev Vertex := Fin 7
abbrev ESet := Finset (Sym2 Vertex)
abbrev P := Equiv.Perm Vertex

def ren (p : P) (s : ESet) : ESet := s.map p.toEmbedding.sym2Map

theorem ren_comp (p q : P) (s : ESet) : ren q (ren p s) = ren (p.trans q) s := by
  rw [ren, ren, ren, Finset.map_map]
  congr 1
  ext e
  induction e using Sym2.inductionOn
  rfl

theorem ren_self (s : ESet) : ren (Equiv.refl _) s = s := by
  change Finset.map _ s = s
  have eq : (Equiv.refl Vertex).toEmbedding.sym2Map = Function.Embedding.refl _ := by
    ext e
    induction e using Sym2.inductionOn
    rfl
  rw [eq, Finset.map_refl]

theorem ren_invert (p : P) (s : ESet) : ren p.symm (ren p s) = s := by
  simpa [ren_comp] using ren_self s

theorem ren_union (p : P) (s t : ESet) : ren p (s ∪ t) = ren p s ∪ ren p t := Finset.map_union _ _
theorem ren_diff (p : P) (s t : ESet) : ren p (s \ t) = ren p s \ ren p t := Finset.map_sdiff _ _

def Orbit (s t : ESet) := ∃ p : P, ren p s = t

theorem orb_refl (s : ESet) : Orbit s s := ⟨_, ren_self s⟩
theorem orb_symm {s t : ESet} : Orbit s t → Orbit t s := by
  rintro ⟨p,rfl⟩
  exact ⟨_, ren_invert p s⟩
theorem orb_trans {s t u : ESet} : Orbit s t → Orbit t u → Orbit s u := by
  rintro ⟨p,rfl⟩ ⟨q,rfl⟩
  exact ⟨_, (ren_comp p q s).symm⟩

def graphOf (s : ESet) : SimpleGraph Vertex := SimpleGraph.fromEdgeSet (s : Set (Sym2 Vertex))

theorem ren_iso (p : P) (s : ESet) : Nonempty (graphOf s ≃g graphOf (ren p s)) := by
  refine ⟨{ toEquiv := p, map_rel_iff' := ?_ }⟩
  intro x y
  change ((s(p x, p y) ∈ ren p s) ∧ p x ≠ p y) ↔ ((s(x,y) ∈ s) ∧ x ≠ y)
  have h : s(p x,p y) = p.toEmbedding.sym2Map s(x,y) := rfl
  rw [h]
  simp only [ren, Finset.mem_map', EmbeddingLike.apply_eq_iff_eq, ne_eq]

def Split (s t u : ESet) := ∃ p q : P,
  s = ren p t ∪ ren q u ∧ Disjoint (ren p t) (ren q u)

theorem split_move {s s' t u : ESet} : Orbit s s' → Split s t u → Split s' t u := by
  rintro ⟨r,rfl⟩ ⟨p,q,rfl,d⟩
  refine ⟨p.trans r, q.trans r, ?_, ?_⟩
  · simp only [ren_union, ren_comp]
  · rw [← ren_comp, ← ren_comp]
    exact (Finset.disjoint_map _).mpr d

theorem graph_union (s t : ESet) : graphOf (s ∪ t) = graphOf s ⊔ graphOf t := by
  simp [graphOf, SimpleGraph.fromEdgeSet_union]

theorem graph_dis {s t : ESet} (h : Disjoint s t) : Disjoint (graphOf s) (graphOf t) := by
  apply SimpleGraph.disjoint_left.mpr
  intro x y hx hy
  exact Finset.disjoint_left.mp h hx.1 hy.1

theorem shared {s h t u : ESet} : Split s t u → Split h t u →
    OMA.S_mo_96576.Equidecomp 2 (graphOf s) (graphOf h) := by
  rintro ⟨p,q,rfl,d⟩ ⟨r,w,rfl,d'⟩
  let a (i : Fin 2) := if i = 0 then graphOf (ren p t) else graphOf (ren q u)
  let b (i : Fin 2) := if i = 0 then graphOf (ren r t) else graphOf (ren w u)
  have supPair (f : Fin 2 → SimpleGraph Vertex) : iSup f = f 0 ⊔ f 1 := by
    refine le_antisymm (iSup_le fun i => ?_) (sup_le (le_iSup f 0) (le_iSup f 1))
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  refine ⟨a,b,by simp [supPair, a, graph_union],by simp [supPair, b, graph_union],?_,?_,?_⟩
  · intro i j ne
    fin_cases i <;> fin_cases j <;> simp_all [a, graph_dis d, (graph_dis d).symm]
  · intro i j ne
    fin_cases i <;> fin_cases j <;> simp_all [b, graph_dis d', (graph_dis d').symm]
  · intro i
    fin_cases i
    · exact ⟨(ren_iso p t).some.symm.trans (ren_iso r t).some⟩
    · exact ⟨(ren_iso q u).some.symm.trans (ren_iso w u).some⟩

end NetworkPeak

/- The 21 unordered pairs are numbered in lexicographic order. A set bit means the corresponding edge is present. A list covers k if every k-edge set is isomorphic to one of its listed masks. -/

namespace NetworkPeak
open SimpleGraph

def edgeAt : Fin 21 → Sym2 Vertex := ![s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,3), s(1,4), s(1,5), s(1,6), s(2,3), s(2,4), s(2,5), s(2,6), s(3,4), s(3,5), s(3,6), s(4,5), s(4,6), s(5,6)]

def es (m : Nat) : ESet :=
  (((List.finRange 21).filter (fun i => m.testBit i.val)).map edgeAt).toFinset

def whole := es 2097151
theorem all_edges : ∀ e : Sym2 Vertex, e ∈ whole ↔ ¬ e.IsDiag := by decide
theorem whole_size : whole.card = 21 := by decide
theorem edgeIndex : ∀ e ∈ whole, ∃ i : Fin 21, edgeAt i = e := by decide

theorem ren_whole (p : P) : ren p whole = whole := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨x,rfl⟩ := p.surjective x
    obtain ⟨y,rfl⟩ := p.surjective y
    change p.toEmbedding.sym2Map s(x,y) ∈ whole.map p.toEmbedding.sym2Map ↔ _
    rw [Finset.mem_map', all_edges, all_edges]
    simp

def Listed (s : ESet) (l : List Nat) := ∃ a ∈ l, Orbit s (es a)
def Covers (k : Nat) (l : List Nat) := ∀ s : ESet, s ⊆ whole → s.card = k → Listed s l

def point (n : Nat) (i : Vertex) : Vertex := Fin.ofNat 7 ((n >>> (3*i.val)) % 8)
def permOK (n : Nat) : Bool := decide (∀ i j : Vertex, point n i = point n j → i = j)
noncomputable def asPerm (n : Nat) (h : permOK n = true) : P :=
  Equiv.ofBijective (point n) (Finite.injective_iff_bijective.mp (by
    have hh : ∀ i j : Vertex, point n i = point n j → i = j := of_decide_eq_true h
    exact fun {i j} => hh i j))

def imageE (p : Nat) (s : ESet) : ESet := s.image (Sym2.map (point p))
theorem ren_asPerm (p : Nat) (h : permOK p = true) (s : ESet) :
    ren (asPerm p h) s = imageE p s := by
  rw [ren, Finset.map_eq_image]
  rfl

abbrev Row := Nat × List (Nat × Nat)

theorem cover_zero : Covers 0 [0] := by
  intro s _ hc
  have hz : es 0 = ∅ := by decide
  rw [Finset.card_eq_zero.mp hc]
  exact ⟨0, by simp, hz ▸ orb_refl _⟩

end NetworkPeak

namespace NetworkPeak
abbrev PaletteRow := Nat × List (Nat × Nat × Nat)

def template (l : List (Nat × Nat)) (i : Nat) := l[i]?.getD (0,0)

def overlap (r s : PaletteRow) := r.2.any fun c => s.2.any fun d => c.1 == d.1

theorem orbit_diff {s t : ESet} (h : Orbit s t) : Orbit (whole \ s) (whole \ t) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨p, by rw [ren_diff, ren_whole]⟩

end NetworkPeak

namespace NetworkPeak

def edgeNum : Sym2 Vertex → Nat := Sym2.lift ⟨fun x y =>
  let a := min x.val y.val
  let b := max x.val y.val
  a*(13-a)/2+b-a-1, by intro x y; simp only [min_comm y.val x.val, max_comm y.val x.val]⟩

theorem num_at : ∀ i : Fin 21, edgeNum (edgeAt i) = i.val := by decide +kernel
theorem edgeAt_inj : Function.Injective edgeAt := fun i j h =>
  Fin.ext ((num_at i).symm.trans ((congrArg edgeNum h).trans (num_at j)))

theorem mem_es_at (m : Nat) (i : Fin 21) : edgeAt i ∈ es m ↔ m.testBit i.val = true := by
  simp only [es, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨fun ⟨_,h,e⟩ => edgeAt_inj e ▸ h, fun h => ⟨i,h,rfl⟩⟩

theorem subset_whole (m : Nat) : es m ⊆ whole := by
  intro e h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact (by decide +kernel : ∀ i : Fin 21, edgeAt i ∈ whole) i

theorem sets_by_bits {a b : ESet} (ha : a ⊆ whole) (hb : b ⊆ whole)
    (h : ∀ i, edgeAt i ∈ a ↔ edgeAt i ∈ b) : a = b := by
  ext e
  by_cases he : e ∈ whole
  · obtain ⟨i,rfl⟩ := edgeIndex e he
    exact h i
  · exact ⟨fun h => False.elim (he (ha h)), fun h => False.elim (he (hb h))⟩

theorem es_or (m n : Nat) : es (m ||| n) = es m ∪ es n := by
  apply sets_by_bits (subset_whole _) (Finset.union_subset (subset_whole _) (subset_whole _))
  intro i
  simp [mem_es_at]

theorem es_and (m n : Nat) : es (m &&& n) = es m ∩ es n := by
  apply sets_by_bits (subset_whole _) (fun _ h => subset_whole m (Finset.mem_inter.mp h).1)
  intro i
  simp [mem_es_at]

theorem es_compl (m : Nat) : es (2097151 ^^^ m) = whole \ es m := by
  apply sets_by_bits (subset_whole _) Finset.sdiff_subset
  intro i
  have h : (2097151 : Nat).testBit i.val = true :=
    (by decide +kernel : ∀ j : Fin 21, (2097151 : Nat).testBit j.val = true) i
  simp [whole, mem_es_at, h]

theorem es_bit (i : Fin 21) : es (2^i.val) = {edgeAt i} := by
  exact (by decide +kernel : ∀ i : Fin 21, es (2^i.val) = {edgeAt i}) i

end NetworkPeak

/- An adjacent vertex swap moves the 21 edge bits in groups with the same shift. Each lane stores a destination mask and two shifts. Check the source position of all 21 outputs for each of the six swaps. An octal word then describes a composition of at most 21 adjacent swaps, least significant digit first. -/

namespace NetworkPeak
abbrev Lane := Nat × Nat × Nat

def route : List Lane → Nat → Nat
  | [], _ => 0
  | (mask,r,l) :: xs, m => (mask &&& ((m >>> r) <<< l)) ||| route xs m

def origins (rs : List Lane) (j : Nat) := rs.filterMap fun c =>
  if c.1.testBit j && decide (c.2.2 ≤ j) then some (j-c.2.2+c.2.1) else none

theorem routed_bit (rs : List Lane) (m j : Nat) :
    (route rs m).testBit j = (origins rs j).any (m.testBit ·) := by
  induction rs with
  | nil => simp [route,origins]
  | cons v vs ih =>
    obtain ⟨mask,r,l⟩ := v
    by_cases h : mask.testBit j = true <;> by_cases hl : l ≤ j <;>
      simp [route, origins, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h, hl, ih,
        Nat.add_comm]

def lanes : Fin 6 → List Lane := ![[(62, 5, 0), (2095105, 0, 0), (1984, 0, 5)], [(1920, 4, 0), (1, 1, 0), (2064508, 0, 0), (2, 0, 1), (30720, 0, 4)], [(28672, 3, 0), (66, 1, 0), (1838905, 0, 0), (132, 0, 1), (229376, 0, 3)], [(196608, 2, 0), (2180, 1, 0), (1107571, 0, 0), (4360, 0, 1), (786432, 0, 2)], [(561416, 1, 0), (412903, 0, 0), (1122832, 0, 1)], [(336400, 1, 0), (1087951, 0, 0), (672800, 0, 1)]]
def swapV : Fin 6 → P := ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 2 3,
  Equiv.swap 3 4, Equiv.swap 4 5, Equiv.swap 5 6]

theorem lane_origins : ∀ g : Fin 6, ∀ i : Fin 21, origins (lanes g) i.val =
    [edgeNum (Sym2.map (swapV g) (edgeAt i))] := by decide +kernel

theorem swap_invol (g : Fin 6) (v : Vertex) : swapV g (swapV g v) = v := by
  exact (by decide +kernel : ∀ g : Fin 6, ∀ v : Vertex, swapV g (swapV g v) = v) g v

theorem ren_sw (g : Fin 6) (m : Nat) : ren (swapV g) (es m) = es (route (lanes g) m) := by
  apply sets_by_bits (by rw [← ren_whole (swapV g)]; exact Finset.map_subset_map.mpr (subset_whole m))
    (subset_whole _)
  intro i
  let p := swapV g
  let e := p.toEmbedding.sym2Map (edgeAt i)
  have he : e ∈ whole := by
    rw [← ren_whole p]
    exact Finset.mem_map_of_mem _ ((by decide +kernel : ∀ i : Fin 21, edgeAt i ∈ whole) i)
  obtain ⟨j,hj⟩ := edgeIndex e he
  have hinv (z : Sym2 Vertex) : p.toEmbedding.sym2Map (p.toEmbedding.sym2Map z) = z := by
    induction z using Sym2.inductionOn with
    | _ a b => change s(p (p a),p (p b)) = s(a,b); rw [swap_invol,swap_invol]
  have hh : p.toEmbedding.sym2Map (edgeAt j) = edgeAt i := by rw [hj]; exact hinv _
  have hnum : edgeNum e = j.val := hj ▸ num_at j
  rw [mem_es_at,routed_bit,lane_origins]
  change _ ↔ (m.testBit (edgeNum e) || false) = true
  rw [hnum, Bool.or_false, ← mem_es_at, ← hh]
  exact Finset.mem_map' _

def applyWord : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | k+1, w, m => if w = 0 then m else
      applyWord k (w / 8) (route (lanes (Fin.ofNat 6 (w % 8 - 1))) m)

theorem word_orbit (k w m : Nat) : Orbit (es m) (es (applyWord k w m)) := by
  induction k generalizing m w with
  | zero => exact orb_refl _
  | succ k ih =>
    rw [applyWord]
    split
    · exact orb_refl _
    · exact orb_trans ⟨_, ren_sw _ _⟩ (ih _ _)

def wordStep (kids : List Nat) (row : Row) : Bool := (List.finRange 21).all fun i =>
  let c := row.2[i.val]?.getD (0,0)
  row.1.testBit i.val || (kids.contains c.1 && (applyWord 21 c.2 (2^i.val ||| row.1) == c.1))

theorem word_extension {kids : List Nat} {row : Row} (h : wordStep kids row = true)
    {e : Sym2 Vertex} (he : e ∈ whole) (hn : e ∉ es row.1) :
    Listed (insert e (es row.1)) kids := by
  obtain ⟨i,rfl⟩ := edgeIndex e he
  let c := row.2[i.val]?.getD (0,0)
  have cp := List.all_eq_true.mp h i (List.mem_finRange i)
  change (_ || (kids.contains c.1 && (_ == c.1))) = true at cp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at cp
  obtain ⟨hm,heq⟩ := cp.resolve_left (fun h => hn ((mem_es_at _ _).mpr h))
  refine ⟨_,hm,?_⟩
  have ho := word_orbit 21 c.2 (2^i.val ||| row.1)
  rwa [heq, es_or, es_bit, Finset.singleton_union] at ho

def wordPalette (l : List (Nat × Nat)) (r : PaletteRow) : Bool := r.2.all fun c =>
  let ab := template l c.1
  let x := applyWord 21 c.2.1 ab.1
  let y := applyWord 21 c.2.2 ab.2
  ((2097151 ^^^ r.1) == (x ||| y)) && ((x &&& y) == 0)

theorem word_palette_sound {l} {r : PaletteRow} (ok : wordPalette l r = true)
    {c} (hc : c ∈ r.2) : Split (whole \ es r.1) (es (template l c.1).1) (es (template l c.1).2) := by
  have h := List.all_eq_true.mp ok c hc
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p,hp⟩ := word_orbit 21 c.2.1 (template l c.1).1
  obtain ⟨q,hq⟩ := word_orbit 21 c.2.2 (template l c.1).2
  refine ⟨p,q,?_,?_⟩
  · rw [hp,hq,← es_or, ← es_compl, h.1]
  · rw [hp,hq, Finset.disjoint_iff_inter_eq_empty, ← es_and, h.2]
    decide

theorem word_cover_succ {k : Nat} {rows : List Row} {kids : List Nat}
    (prev : Covers k (rows.map Prod.fst)) (ok : rows.all (wordStep kids) = true) :
    Covers (k+1) kids := by
  intro s hs hc
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨a,ha,p,hp⟩ := prev (s.erase e) (fun _ h => hs (Finset.mem_of_mem_erase h))
    (by rw [Finset.card_erase_of_mem he]; omega)
  obtain ⟨row,hm,rfl⟩ := List.mem_map.mp ha
  let v := p.toEmbedding.sym2Map e
  have hv : v ∈ whole := by
    rw [← ren_whole p]
    exact Finset.mem_map_of_mem _ (hs he)
  have hn : v ∉ es row.1 := by
    rw [← hp]
    exact fun h => Finset.notMem_erase e s ((Finset.mem_map' _).mp h)
  have orb : Orbit s (insert v (es row.1)) := by
    refine ⟨p, ?_⟩
    rw [← hp]
    change s.map _ = insert (p.toEmbedding.sym2Map e) ((s.erase e).map _)
    rw [← Finset.map_insert, Finset.insert_erase he]
  obtain ⟨b,hb,hb'⟩ := word_extension (List.all_eq_true.mp ok row hm) hv hn
  exact ⟨_,hb,orb_trans orb hb'⟩

theorem word_palette_bound (l : List (Nat × Nat)) (rows : List PaletteRow)
    (cover : Covers 7 (rows.map Prod.fst)) (ok : rows.all (wordPalette l) = true)
    (inter : rows.all (fun r => rows.all (overlap r)) = true)
    (s t : ESet) (hs : s ⊆ whole) (ht : t ⊆ whole) (cs : s.card = 14) (ct : t.card = 14) :
    OMA.S_mo_96576.Equidecomp 2 (graphOf s) (graphOf t) := by
  have lift (u : ESet) (sub : u ⊆ whole) (cu : u.card = 14) :
      ∃ r ∈ rows, Orbit (whole \ es r.1) u := by
    obtain ⟨a, ha, h⟩ := cover (whole \ u) Finset.sdiff_subset
      (by rw [Finset.card_sdiff_of_subset sub, whole_size, cu])
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    refine ⟨r, hr, ?_⟩
    have h' := orb_symm (orbit_diff h)
    have ident : whole \ (whole \ u) = u := by
      ext e
      simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨he,h⟩ => Classical.byContradiction (fun hn => h ⟨he,hn⟩),
        fun he => ⟨sub he, fun h => h.2 he⟩⟩
    rwa [ident] at h'
  obtain ⟨r, hr, or⟩ := lift s hs cs
  obtain ⟨w, hw, ow⟩ := lift t ht ct
  have meet := List.all_eq_true.mp (List.all_eq_true.mp inter r hr) w hw
  obtain ⟨c,hc,eq⟩ := List.any_eq_true.mp meet
  obtain ⟨d,hd,eq'⟩ := List.any_eq_true.mp eq
  have same : c.1 = d.1 := beq_iff_eq.mp eq'
  have p := split_move or (word_palette_sound (List.all_eq_true.mp ok r hr) hc)
  have q := split_move ow (word_palette_sound (List.all_eq_true.mp ok w hw) hd)
  rw [same] at p
  exact shared p q

end NetworkPeak

/- A matching versus a triangle witnesses the lower bound at three edges. At fifteen edges use K6 plus an isolated vertex versus K7 with the edges of a six-cycle removed. -/

namespace NetworkPeak
open OMA.S_mo_96576 SimpleGraph

def neighbours (s : ESet) (x : Vertex) : Finset Vertex :=
  Finset.univ.filter fun y => s(x,y) ∈ s ∧ x ≠ y

theorem deg_edges (s : ESet) (x : Vertex) : deg (graphOf s) x = (neighbours s x).card := by
  classical
  rw [deg_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  exact ((graphOf s).mem_neighborFinset x y).trans (by simp [neighbours, graphOf, SimpleGraph.fromEdgeSet_adj])

def oddEdges (s : ESet) : Finset Vertex := Finset.univ.filter fun x => (neighbours s x).card % 2 = 1

theorem odd_edges (s : ESet) : odds (graphOf s) = oddEdges s := by
  ext x
  simp [mem_odds, oddEdges, deg_edges]

theorem whole_sub (G : SG) [Fintype G.edgeSet] : G.edgeFinset ⊆ whole :=
  fun e h => (all_edges e).2 (G.not_isDiag_of_mem_edgeFinset h)

theorem graph_back (G : SG) [Fintype G.edgeSet] : graphOf G.edgeFinset = G := by
  simp [graphOf]

theorem edge_ncard {s : ESet} (hs : s ⊆ whole) : (graphOf s).edgeSet.ncard = s.card := by
  have h : (graphOf s).edgeSet = (s : Set (Sym2 Vertex)) := by
    ext e
    simp only [graphOf, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
      Sym2.mem_diagSet]
    exact ⟨And.left, fun he => ⟨he,(all_edges e).1 (hs he)⟩⟩
  rw [h, Set.ncard_coe_finset]

def singlePerm : Fin 21 → Nat := ![1754760,1754704,1754200,1750112,1717352,1455216,1754641,1754137,1750049,1717289,1455153,1753626,1749538,1716778,1454642,1745443,1712683,1450547,1679916,1417780,1155637]

theorem single_orb {e : Sym2 Vertex} (he : e ∈ whole) : Orbit {edgeAt 0} {e} := by
  obtain ⟨i,rfl⟩ := edgeIndex e he
  have data : ∀ j : Fin 21, permOK (singlePerm j) = true ∧
      imageE (singlePerm j) {edgeAt 0} = {edgeAt j} := by decide +kernel
  obtain ⟨hp,hh⟩ := data i
  exact ⟨asPerm _ hp, (ren_asPerm _ hp _).trans hh⟩

theorem single_iso {e f : Sym2 Vertex} (he : e ∈ whole) (hf : f ∈ whole) :
    Nonempty (graphOf {e} ≃g graphOf {f}) := by
  obtain ⟨p,hp⟩ := orb_trans (orb_symm (single_orb he)) (single_orb hf)
  rw [← hp]
  exact ren_iso p _

theorem single_cover {s : ESet} {m : Nat} (p : Fin m ≃ ↥s) :
    (⨆ i, graphOf {(p i).val}) = graphOf s := by
  ext x y
  simp only [SimpleGraph.iSup_adj, graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i,h,d⟩
    exact ⟨h ▸ (p i).property,d⟩
  · rintro ⟨h,d⟩
    obtain ⟨i,hi⟩ := p.surjective ⟨s(x,y),h⟩
    exact ⟨i, by rw [hi], d⟩

theorem singleton_parts {s t : ESet} {m : Nat} (hs : s ⊆ whole) (ht : t ⊆ whole)
    (cs : s.card = m) (ct : t.card = m) : Equidecomp m (graphOf s) (graphOf t) := by
  let a := (Finset.equivFinOfCardEq cs).symm
  let b := (Finset.equivFinOfCardEq ct).symm
  have dis {u : ESet} (x : Fin m ≃ ↥u) :
      Pairwise (fun i j => Disjoint (graphOf {(x i).val}) (graphOf {(x j).val})) := by
    intro i j hij
    apply graph_dis
    simpa using (show (x i).val ≠ (x j).val from fun h => hij (x.injective (Subtype.ext h)))
  exact ⟨_, _, single_cover a, single_cover b, dis a, dis b, fun i =>
    single_iso (hs (a i).property) (ht (b i).property)⟩

theorem witness {m g h : Nat} (cg : (es g).card = m) (ch : (es h).card = m)
    (hg : ∀ x, (neighbours (es g) x).card % 2 = 0)
    (hh : ∀ x, (neighbours (es h) x).card = 0 ∨ (neighbours (es h) x).card % 2 = 1)
    (hsix : (oddEdges (es h)).card = 6) : 3 ≤ f 7 m := by
  classical
  let G := graphOf (es g)
  let H := graphOf (es h)
  have hex : Equidecomp m G H := singleton_parts (subset_whole g) (subset_whole h) cg ch
  have hem : Equidecomp (eps G H) G H :=
    Nat.sInf_mem (s := {r | Equidecomp r G H}) ⟨m,hex⟩
  have lb : 3 ≤ eps G H := by
    by_contra! hn
    have two : Equidecomp 2 G H := by
      generalize hr : eps G H = r at hem hn
      interval_cases r
      · exact inc (inc hem)
      · exact inc hem
      · exact hem
    obtain ⟨a,b,c,d,u,v,i,j,⟨k⟩,⟨l⟩⟩ := pair_of_two two
    apply parity_obstruction u v i j k l
    · intro x
      simpa [G, Nat.even_iff, deg_edges] using hg x
    · intro x
      simpa [H, Nat.odd_iff, deg_edges] using hh x
    · simpa [H,odd_edges] using hsix
  apply lb.trans
  apply le_csSup
  · apply (Set.finite_range (fun p : SG × SG => eps p.1 p.2)).bddAbove.mono
    rintro n ⟨s,t,_,_,rfl⟩
    exact ⟨(s,t),rfl⟩
  · exact ⟨G,H,(edge_ncard (subset_whole g)).trans cg,(edge_ncard (subset_whole h)).trans ch,rfl⟩

theorem left_bound : 3 ≤ f 7 3 := witness (g := 67) (h := 264193)
  (by decide) (by decide) (by decide) (by decide) (by decide)
theorem right_bound : 3 ≤ f 7 15 := witness (g := 1800110) (h := 375775)
  (by decide) (by decide) (by decide) (by decide) (by decide)

end NetworkPeak

/- All relabeling classes of missing-edge sets of sizes zero through seven. At each stage and each missing-edge mask, the 21 certificates give the next representative and a relabeling word for adjoining that edge. Entries for edges already present are unused. -/

namespace NetworkPeak
def level0 : List Nat := [0]

def level1 : List Nat := [1]

def level2 : List Nat := [3,68]

def level3 : List Nat := [7,67,69,76,2320]

def level4 : List Nat := [15,71,77,92,198,202,216,2248,2321,2352]

def level5 : List Nat := [31,79,93,124,199,203,206,217,218,248,2249,2264,2323,2326,2353,2380,2388,2416,2840,2856,39456]

def level6 : List Nat := [63,95,125,207,219,222,249,250,462,470,498,2247,2251,2265,2296,2319,2327,2355,2358,2381,2387,2389,2390,2396,2417,2420,2520,2544,2841,2842,2857,2858,2872,6576,6808,6820,6824,39441,39457,39458,42096]

def level7 : List Nat := [127,223,251,254,463,471,478,499,502,2255,2267,2297,2335,2359,2383,2391,2397,2419,2421,2422,2428,2510,2518,2521,2522,2545,2546,2552,2843,2846,2859,2862,2873,2874,2906,2908,2922,2924,2936,3896,6549,6577,6612,6640,6809,6812,6821,6825,6826,6828,6840,7088,39376,39443,39459,39462,39473,39522,39524,39536,40496,41952,42097,42100,44336]

end NetworkPeak

namespace NetworkPeak
def rows0Entry0 : Row := (0,[(1,0),(1,2),(1,19),(1,156),(1,1253),(1,10030),(1,17),(1,139),(1,1116),(1,8933),(1,71470),(1,1114),(1,8916),(1,71333),(1,570670),(1,71331),(1,570653),(1,4565230),(1,4565228),(1,36521830),(1,292174645)])
def rows0 : List Row := [rows0Entry0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows0Part0 : (wordStep level1) rows0Entry0 = true := by decide +kernel
theorem checkRows0 : rows0.all (wordStep level1) = true := by
  simp only [rows0, List.all_cons, List.all_nil, checkRows0Part0, Bool.true_and]

theorem cover1 : Covers 1 level1 := word_cover_succ (rows := rows0) cover_zero checkRows0

end NetworkPeak

namespace NetworkPeak
def rows1Entry0 : Row := (1,[(0,0),(3,0),(3,3),(3,28),(3,229),(3,1838),(3,1),(3,11),(3,92),(3,741),(3,5934),(68,26),(68,212),(68,1701),(68,13614),(68,1699),(68,13597),(68,108782),(68,108780),(68,870246),(68,6961973)])
def rows1 : List Row := [rows1Entry0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows1Part0 : (wordStep level2) rows1Entry0 = true := by decide +kernel
theorem checkRows1 : rows1.all (wordStep level2) = true := by
  simp only [rows1, List.all_cons, List.all_nil, checkRows1Part0, Bool.true_and]

theorem cover2 : Covers 2 level2 := word_cover_succ (rows := rows1) cover1 checkRows1

end NetworkPeak

namespace NetworkPeak
def rows2Entry0 : Row := (3,[(0,0),(0,0),(7,0),(7,4),(7,37),(7,302),(67,0),(69,3),(69,28),(69,229),(69,1838),(69,26),(69,212),(69,1701),(69,13614),(76,1699),(76,13597),(76,108782),(76,108780),(76,870246),(76,6961973)])
def rows2Entry1 : Row := (68,[(69,0),(69,2),(0,0),(76,0),(76,5),(76,46),(0,0),(69,139),(76,11),(76,93),(76,750),(69,1114),(76,90),(76,725),(76,5806),(76,13395),(76,107165),(76,857326),(2320,2284),(2320,18278),(2320,146229)])
def rows2 : List Row := [rows2Entry0,rows2Entry1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows2Part0 : (wordStep level3) rows2Entry0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows2Part1 : (wordStep level3) rows2Entry1 = true := by decide +kernel
theorem checkRows2 : rows2.all (wordStep level3) = true := by
  simp only [rows2, List.all_cons, List.all_nil, checkRows2Part0, checkRows2Part1, Bool.true_and]

theorem cover3 : Covers 3 level3 := word_cover_succ (rows := rows2) cover2 checkRows2

end NetworkPeak

namespace NetworkPeak
def rows3Entry0 : Row := (7,[(0,0),(0,0),(0,0),(15,0),(15,5),(15,46),(71,0),(71,3),(77,28),(77,229),(77,1838),(71,26),(77,212),(77,1701),(77,13614),(77,1699),(77,13597),(77,108782),(92,108780),(92,870246),(92,6961973)])
def rows3Entry1 : Row := (67,[(0,0),(0,0),(71,0),(71,4),(71,37),(71,302),(0,0),(71,1),(71,12),(71,101),(71,814),(71,10),(71,84),(71,677),(71,5422),(2248,83),(2248,669),(2248,5358),(2248,5356),(2248,42854),(2248,342837)])
def rows3Entry2 : Row := (69,[(0,0),(71,0),(0,0),(77,0),(77,5),(77,46),(0,0),(71,11),(77,11),(77,93),(77,750),(198,2),(202,20),(202,165),(202,1326),(202,1123),(202,8989),(202,71918),(2321,2284),(2321,18278),(2321,146229)])
def rows3Entry3 : Row := (76,[(77,0),(77,2),(0,0),(0,0),(92,0),(92,6),(0,0),(202,3),(202,28),(216,37),(216,302),(202,26),(202,212),(216,165),(216,1326),(2248,99),(2321,157),(2321,1262),(2321,1260),(2321,10086),(2352,146229)])
def rows3Entry4 : Row := (2320,[(2321,0),(2321,20),(2321,163),(2321,18076),(0,0),(2352,0),(2321,1125),(2321,8989),(0,0),(2321,1155813),(2352,13),(0,0),(2321,575148),(2321,73971045),(2352,684),(2321,4601187),(2321,591768349),(2352,5475),(2321,37877819628),(2352,444060),(2352,93132005)])
def rows3 : List Row := [rows3Entry0,rows3Entry1,rows3Entry2,rows3Entry3,rows3Entry4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows3Part0 : (wordStep level4) rows3Entry0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows3Part1 : (wordStep level4) rows3Entry1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows3Part2 : (wordStep level4) rows3Entry2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows3Part3 : (wordStep level4) rows3Entry3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows3Part4 : (wordStep level4) rows3Entry4 = true := by decide +kernel
theorem checkRows3 : rows3.all (wordStep level4) = true := by
  simp only [rows3, List.all_cons, List.all_nil, checkRows3Part0, checkRows3Part1, checkRows3Part2, checkRows3Part3, checkRows3Part4, Bool.true_and]

theorem cover4 : Covers 4 level4 := word_cover_succ (rows := rows3) cover3 checkRows3

end NetworkPeak

namespace NetworkPeak
def rows4Entry0 : Row := (15,[(0,0),(0,0),(0,0),(0,0),(31,0),(31,6),(79,0),(79,3),(79,28),(93,229),(93,1838),(79,26),(79,212),(93,1701),(93,13614),(79,1699),(93,13597),(93,108782),(93,108780),(93,870246),(124,6961973)])
def rows4Entry1 : Row := (71,[(0,0),(0,0),(0,0),(79,0),(79,5),(79,46),(0,0),(199,0),(203,4),(203,37),(203,302),(199,2),(203,20),(203,165),(203,1326),(2249,83),(2249,669),(2249,5358),(2326,1260),(2326,10086),(2326,80693)])
def rows4Entry2 : Row := (77,[(0,0),(79,0),(0,0),(0,0),(93,0),(93,6),(0,0),(203,3),(203,28),(217,37),(217,302),(206,2),(206,20),(218,165),(218,1326),(2249,99),(2323,285),(2323,2286),(2323,2284),(2323,18278),(2353,146229)])
def rows4Entry3 : Row := (92,[(93,0),(93,2),(0,0),(0,0),(0,0),(124,0),(0,0),(218,3),(218,28),(218,229),(248,302),(218,26),(218,212),(218,1701),(248,1326),(2326,35),(2326,285),(2353,1262),(2326,2284),(2353,10086),(2353,80693)])
def rows4Entry4 : Row := (198,[(199,0),(0,0),(0,0),(206,0),(206,5),(206,46),(0,0),(0,0),(206,1),(206,13),(206,110),(199,1114),(206,1114),(206,8917),(206,71342),(206,8915),(206,71325),(206,570606),(2840,2284),(2840,18278),(2840,146229)])
def rows4Entry5 : Row := (202,[(203,0),(0,0),(206,0),(0,0),(218,0),(218,6),(0,0),(0,0),(206,12),(218,12),(218,102),(2249,2),(2249,140),(2323,10),(2323,86),(2380,35),(2388,157),(2388,1262),(2388,8940),(2388,71526),(2856,146229)])
def rows4Entry6 : Row := (216,[(217,0),(218,0),(218,3),(0,0),(0,0),(248,0),(0,0),(0,0),(218,6380),(218,51045),(248,6380),(2264,0),(2388,4),(2388,37),(2416,302),(2388,35),(2388,285),(2416,2286),(2264,6380),(2416,3554662),(2416,28437301)])
def rows4Entry7 : Row := (2248,[(2249,0),(2249,2),(2249,19),(0,0),(2264,0),(2264,6),(0,0),(0,0),(2249,1155740),(2326,1),(2326,14),(0,0),(2249,9246364),(2326,10),(2326,86),(2249,73970972),(2326,83),(2326,670),(2264,1155740),(2264,9245926),(39456,10037)])
def rows4Entry8 : Row := (2321,[(0,0),(2323,0),(2323,3),(2326,20),(0,0),(2353,0),(2323,13),(2323,93),(0,0),(2326,1125),(2353,13),(0,0),(2388,212),(2388,13413),(2416,684),(2388,1699),(2388,107293),(2416,5475),(2840,18076),(2856,144614),(2856,9246517)])
def rows4Entry9 : Row := (2352,[(2353,0),(2353,20),(2353,163),(2353,18076),(0,0),(0,0),(2416,0),(2416,3),(0,0),(2856,5),(2856,46),(0,0),(2416,212),(2856,172),(2856,1382),(2416,1699),(2856,1379),(2856,11038),(2856,181916),(2856,1455334),(39456,72501)])
def rows4 : List Row := [rows4Entry0,rows4Entry1,rows4Entry2,rows4Entry3,rows4Entry4,rows4Entry5,rows4Entry6,rows4Entry7,rows4Entry8,rows4Entry9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part0 : (wordStep level5) rows4Entry0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part1 : (wordStep level5) rows4Entry1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part2 : (wordStep level5) rows4Entry2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part3 : (wordStep level5) rows4Entry3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part4 : (wordStep level5) rows4Entry4 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part5 : (wordStep level5) rows4Entry5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part6 : (wordStep level5) rows4Entry6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part7 : (wordStep level5) rows4Entry7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part8 : (wordStep level5) rows4Entry8 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows4Part9 : (wordStep level5) rows4Entry9 = true := by decide +kernel
theorem checkRows4 : rows4.all (wordStep level5) = true := by
  simp only [rows4, List.all_cons, List.all_nil, checkRows4Part0, checkRows4Part1, checkRows4Part2, checkRows4Part3, checkRows4Part4, checkRows4Part5, checkRows4Part6, checkRows4Part7, checkRows4Part8, checkRows4Part9, Bool.true_and]

theorem cover5 : Covers 5 level5 := word_cover_succ (rows := rows4) cover4 checkRows4

end NetworkPeak

namespace NetworkPeak
def rows5Entry0 : Row := (31,[(0,0),(0,0),(0,0),(0,0),(0,0),(63,0),(95,0),(95,3),(95,28),(95,229),(125,1838),(95,26),(95,212),(95,1701),(125,13614),(95,1699),(95,13597),(125,108782),(95,108780),(125,870246),(125,6961973)])
def rows5Entry1 : Row := (79,[(0,0),(0,0),(0,0),(0,0),(95,0),(95,6),(0,0),(207,0),(207,4),(219,37),(219,302),(207,2),(207,20),(219,165),(219,1326),(2319,35),(2327,157),(2327,1262),(2327,1260),(2327,10086),(2358,80693)])
def rows5Entry2 : Row := (93,[(0,0),(95,0),(0,0),(0,0),(0,0),(125,0),(0,0),(219,3),(219,28),(219,229),(249,302),(222,2),(222,20),(222,165),(250,1326),(2327,35),(2327,285),(2355,2286),(2327,2284),(2355,18278),(2355,146229)])
def rows5Entry3 : Row := (124,[(125,0),(125,2),(0,0),(0,0),(0,0),(0,0),(0,0),(250,3),(250,28),(250,229),(250,1838),(250,26),(250,212),(250,1701),(250,13614),(2358,35),(2358,285),(2358,2286),(2358,2284),(2358,18278),(2358,146229)])
def rows5Entry4 : Row := (199,[(0,0),(0,0),(0,0),(207,0),(207,5),(207,46),(0,0),(0,0),(207,1),(207,13),(207,110),(2247,0),(2251,10),(2251,85),(2251,686),(2251,83),(2251,669),(2251,5358),(2841,2284),(2841,18278),(2841,146229)])
def rows5Entry5 : Row := (203,[(0,0),(0,0),(207,0),(0,0),(219,0),(219,6),(0,0),(0,0),(207,12),(219,12),(219,102),(2251,0),(2251,12),(2387,37),(2387,302),(2381,35),(2390,157),(2390,1262),(2390,8940),(2390,71526),(2857,146229)])
def rows5Entry6 : Row := (206,[(207,0),(0,0),(0,0),(0,0),(222,0),(222,6),(0,0),(0,0),(462,0),(470,5),(470,46),(2251,26),(2381,2),(2389,21),(2389,174),(2381,19),(2389,157),(2389,1262),(2842,2284),(2842,18278),(2872,146229)])
def rows5Entry7 : Row := (217,[(0,0),(219,0),(219,3),(0,0),(0,0),(249,0),(0,0),(0,0),(219,6380),(219,51045),(249,6380),(2265,0),(2389,4),(2389,37),(2417,302),(2389,35),(2389,285),(2417,2286),(2265,6380),(2417,3554662),(2417,28437301)])
def rows5Entry8 : Row := (218,[(219,0),(0,0),(222,0),(0,0),(0,0),(250,0),(0,0),(0,0),(470,4),(470,37),(498,46),(2265,2),(2390,4),(2390,37),(2417,174),(2396,35),(2396,285),(2420,1262),(2520,6380),(2858,18278),(2858,146229)])
def rows5Entry9 : Row := (248,[(249,0),(250,0),(250,3),(0,0),(0,0),(0,0),(0,0),(0,0),(498,28),(498,229),(498,1838),(2296,0),(2420,4),(2420,37),(2420,302),(2420,35),(2420,285),(2420,2286),(2544,444332),(2544,3554662),(2544,28437301)])
def rows5Entry10 : Row := (2249,[(0,0),(2251,0),(2251,3),(0,0),(2265,0),(2265,6),(0,0),(0,0),(2319,1),(2327,1),(2327,14),(0,0),(2381,1676),(2390,10),(2390,86),(2381,13411),(2390,83),(2390,670),(2520,1155740),(2520,9245926),(39458,10037)])
def rows5Entry11 : Row := (2264,[(2265,0),(2265,2),(2265,19),(0,0),(0,0),(2296,0),(0,0),(0,0),(2520,0),(2520,5),(2544,46),(0,0),(2520,2),(2520,21),(2544,174),(2520,19),(2520,157),(2544,1262),(39441,156),(39457,1254),(39457,10037)])
def rows5Entry12 : Row := (2323,[(0,0),(0,0),(2327,0),(2327,20),(0,0),(2355,0),(2387,0),(2389,3),(0,0),(2390,1125),(2417,13),(0,0),(2389,212),(2390,71013),(2417,684),(2396,1699),(2842,163),(2858,1310),(2842,18076),(2858,144614),(6820,858933)])
def rows5Entry13 : Row := (2326,[(2327,0),(0,0),(0,0),(2327,18076),(0,0),(2358,0),(2390,0),(2390,3),(0,0),(2520,13),(2544,13),(0,0),(2390,18076),(2841,20),(2857,166),(2390,144668),(2841,163),(2857,1310),(2520,444060),(2544,444060),(39458,70885)])
def rows5Entry14 : Row := (2353,[(0,0),(2355,0),(2355,3),(2358,20),(0,0),(0,0),(2417,0),(2417,3),(0,0),(2857,5),(2857,46),(0,0),(2420,212),(2858,172),(2858,1382),(2420,1699),(2858,1379),(2858,11038),(2872,18076),(2872,144614),(39458,72501)])
def rows5Entry15 : Row := (2380,[(2381,0),(2381,20),(0,0),(0,0),(2396,0),(2396,6),(0,0),(2381,1123),(0,0),(2396,11),(2396,94),(0,0),(2381,71892),(2396,724),(2396,5798),(2381,9246371),(2396,107171),(2396,857374),(2396,6866588),(2396,54932710),(42096,2869)])
def rows5Entry16 : Row := (2388,[(2389,0),(2390,0),(0,0),(2396,0),(0,0),(2420,0),(0,0),(2390,93),(0,0),(2396,93),(2420,93),(0,0),(2520,20),(2842,84),(2858,84),(2842,70941),(2520,8989),(2858,70941),(6808,1708),(6824,13542),(6824,6866741)])
def rows5Entry17 : Row := (2416,[(2417,0),(2417,20),(2420,0),(2420,20),(0,0),(0,0),(0,0),(2544,0),(0,0),(2858,117),(2858,942),(0,0),(2544,20),(2858,5548),(2858,44390),(6576,3),(6824,29),(6824,238),(6824,1708),(6824,13670),(39457,72501)])
def rows5Entry18 : Row := (2840,[(2841,0),(2842,0),(2842,3),(0,0),(0,0),(2872,0),(2842,1),(2842,11),(0,0),(0,0),(2872,1),(0,0),(2842,37877819628),(2842,303022557029),(6576,684),(2842,303022561516),(2842,2424180492133),(6576,5475),(2841,37877819628),(2872,37877819628),(2872,303022557029)])
def rows5Entry19 : Row := (2856,[(2857,0),(2858,0),(2858,3),(0,0),(2872,0),(0,0),(2858,14),(2858,94),(0,0),(0,0),(2872,14),(0,0),(6820,4),(6824,1381),(6824,72494),(6820,35),(6824,11037),(6824,579822),(39458,1708),(39458,107366),(42096,1845)])
def rows5Entry20 : Row := (39456,[(39457,0),(39458,0),(39458,3),(39458,28),(39457,1455333),(0,0),(39458,14),(39458,94),(39458,742),(0,0),(39457,93132590),(0,0),(0,0),(39458,30815461),(39458,7187506990),(0,0),(39458,246524133),(39458,57500059438),(39458,1972193125),(39458,460000475950),(39457,195316530428725)])
def rows5 : List Row := [rows5Entry0,rows5Entry1,rows5Entry2,rows5Entry3,rows5Entry4,rows5Entry5,rows5Entry6,rows5Entry7,rows5Entry8,rows5Entry9,rows5Entry10,rows5Entry11,rows5Entry12,rows5Entry13,rows5Entry14,rows5Entry15,rows5Entry16,rows5Entry17,rows5Entry18,rows5Entry19,rows5Entry20]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part0 : (wordStep level6) rows5Entry0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part1 : (wordStep level6) rows5Entry1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part2 : (wordStep level6) rows5Entry2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part3 : (wordStep level6) rows5Entry3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part4 : (wordStep level6) rows5Entry4 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part5 : (wordStep level6) rows5Entry5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part6 : (wordStep level6) rows5Entry6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part7 : (wordStep level6) rows5Entry7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part8 : (wordStep level6) rows5Entry8 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part9 : (wordStep level6) rows5Entry9 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part10 : (wordStep level6) rows5Entry10 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part11 : (wordStep level6) rows5Entry11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part12 : (wordStep level6) rows5Entry12 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part13 : (wordStep level6) rows5Entry13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part14 : (wordStep level6) rows5Entry14 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part15 : (wordStep level6) rows5Entry15 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part16 : (wordStep level6) rows5Entry16 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part17 : (wordStep level6) rows5Entry17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part18 : (wordStep level6) rows5Entry18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part19 : (wordStep level6) rows5Entry19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows5Part20 : (wordStep level6) rows5Entry20 = true := by decide +kernel
theorem checkRows5 : rows5.all (wordStep level6) = true := by
  simp only [rows5, List.all_cons, List.all_nil, checkRows5Part0, checkRows5Part1, checkRows5Part2, checkRows5Part3, checkRows5Part4, checkRows5Part5, checkRows5Part6, checkRows5Part7, checkRows5Part8, checkRows5Part9, checkRows5Part10, checkRows5Part11, checkRows5Part12, checkRows5Part13, checkRows5Part14, checkRows5Part15, checkRows5Part16, checkRows5Part17, checkRows5Part18, checkRows5Part19, checkRows5Part20, Bool.true_and]

theorem cover6 : Covers 6 level6 := word_cover_succ (rows := rows5) cover5 checkRows5

end NetworkPeak

namespace NetworkPeak
def rows6Entry0 : Row := (63,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(127,0),(127,3),(127,28),(127,229),(127,1838),(127,26),(127,212),(127,1701),(127,13614),(127,1699),(127,13597),(127,108782),(127,108780),(127,870246),(127,6961973)])
def rows6Entry1 : Row := (95,[(0,0),(0,0),(0,0),(0,0),(0,0),(127,0),(0,0),(223,0),(223,4),(223,37),(251,302),(223,2),(223,20),(223,165),(251,1326),(2335,35),(2335,285),(2359,1262),(2335,2284),(2359,10086),(2359,80693)])
def rows6Entry2 : Row := (125,[(0,0),(127,0),(0,0),(0,0),(0,0),(0,0),(0,0),(251,3),(251,28),(251,229),(251,1838),(254,2),(254,20),(254,165),(254,1326),(2359,35),(2359,285),(2359,2286),(2359,2284),(2359,18278),(2359,146229)])
def rows6Entry3 : Row := (207,[(0,0),(0,0),(0,0),(0,0),(223,0),(223,6),(0,0),(0,0),(463,0),(471,5),(471,46),(2255,0),(2383,4),(2391,21),(2391,174),(2383,35),(2391,157),(2391,1262),(2843,2284),(2843,18278),(2873,146229)])
def rows6Entry4 : Row := (219,[(0,0),(0,0),(223,0),(0,0),(0,0),(251,0),(0,0),(0,0),(471,4),(471,37),(499,46),(2267,0),(2391,4),(2391,37),(2419,302),(2397,35),(2397,285),(2422,1262),(2521,6380),(2859,18278),(2859,146229)])
def rows6Entry5 : Row := (222,[(223,0),(0,0),(0,0),(0,0),(0,0),(254,0),(0,0),(0,0),(478,0),(478,5),(502,46),(2267,26),(2397,2),(2397,21),(2421,174),(2397,19),(2397,157),(2421,1262),(2846,2284),(2874,18278),(2874,146229)])
def rows6Entry6 : Row := (249,[(0,0),(251,0),(251,3),(0,0),(0,0),(0,0),(0,0),(0,0),(499,28),(499,229),(499,1838),(2297,0),(2421,4),(2421,37),(2421,302),(2421,35),(2421,285),(2421,2286),(2545,444332),(2545,3554662),(2545,28437301)])
def rows6Entry7 : Row := (250,[(251,0),(0,0),(254,0),(0,0),(0,0),(0,0),(0,0),(0,0),(502,4),(502,37),(502,302),(2297,2),(2422,4),(2422,37),(2422,302),(2428,35),(2428,285),(2428,2286),(2862,2284),(2862,18278),(2862,146229)])
def rows6Entry8 : Row := (462,[(463,0),(0,0),(0,0),(0,0),(478,0),(478,6),(0,0),(0,0),(0,0),(478,1),(478,14),(2510,0),(2510,4),(2906,37),(2906,302),(2510,35),(2906,285),(2906,2286),(2906,2284),(2906,18278),(3896,146229)])
def rows6Entry9 : Row := (470,[(471,0),(0,0),(0,0),(478,0),(0,0),(502,0),(0,0),(0,0),(0,0),(478,13),(502,13),(2518,0),(2522,4),(2522,101),(2922,302),(2522,35),(2522,797),(2922,2286),(2908,2284),(2936,18278),(2936,408373)])
def rows6Entry10 : Row := (498,[(499,0),(0,0),(502,0),(502,4),(0,0),(0,0),(0,0),(0,0),(0,0),(502,6965),(502,55726),(2546,0),(2546,4),(2546,6965),(2546,55726),(2552,35),(2924,285),(2924,2286),(2924,2284),(2924,18278),(2552,408373)])
def rows6Entry11 : Row := (2247,[(0,0),(0,0),(0,0),(2255,0),(2255,5),(2255,46),(0,0),(0,0),(2255,1),(2255,13),(2255,110),(0,0),(2255,10),(2255,85),(2255,686),(2255,83),(2255,669),(2255,5358),(39376,668),(39376,5350),(39376,42805)])
def rows6Entry12 : Row := (2251,[(0,0),(0,0),(2255,0),(0,0),(2267,0),(2267,6),(0,0),(0,0),(2383,1),(2391,1),(2391,14),(0,0),(2383,10),(2391,10),(2391,86),(2510,19),(2518,157),(2518,1262),(6612,107164),(6612,857318),(39462,10037)])
def rows6Entry13 : Row := (2265,[(0,0),(2267,0),(2267,3),(0,0),(0,0),(2297,0),(0,0),(0,0),(2521,0),(2521,5),(2545,46),(0,0),(2522,2),(2522,21),(2546,174),(2522,19),(2522,157),(2546,1262),(39443,156),(39459,1254),(39459,10037)])
def rows6Entry14 : Row := (2296,[(2297,0),(2297,2),(2297,19),(0,0),(0,0),(0,0),(0,0),(0,0),(2552,0),(2552,5),(2552,46),(0,0),(2552,2),(2552,21),(2552,174),(2552,19),(2552,157),(2552,1262),(39473,156),(39473,1254),(39473,10037)])
def rows6Entry15 : Row := (2319,[(0,0),(0,0),(0,0),(0,0),(2335,0),(2335,6),(2383,0),(2383,3),(0,0),(2521,1),(2521,14),(0,0),(2383,212),(2521,84),(2521,678),(2383,1699),(2521,675),(2521,5406),(2521,50844),(2521,406758),(41952,5349)])
def rows6Entry16 : Row := (2327,[(0,0),(0,0),(0,0),(2335,0),(0,0),(2359,0),(2391,0),(2391,3),(0,0),(2521,13),(2545,13),(0,0),(2397,212),(2843,20),(2859,166),(2397,1699),(2843,163),(2859,1310),(2846,18076),(2862,144614),(39522,71477)])
def rows6Entry17 : Row := (2355,[(0,0),(0,0),(2359,0),(2359,20),(0,0),(0,0),(2419,0),(2421,3),(0,0),(2859,5),(2859,46),(0,0),(2421,212),(2859,172),(2859,1382),(2428,1699),(2874,163),(2874,1310),(2874,18076),(2874,144614),(39522,72501)])
def rows6Entry18 : Row := (2358,[(2359,0),(0,0),(0,0),(2359,18076),(0,0),(0,0),(2422,0),(2422,3),(0,0),(2862,5),(2862,46),(0,0),(2422,18076),(2873,20),(2873,166),(2422,144668),(2873,163),(2873,1310),(2862,181916),(2862,1455334),(41952,6965)])
def rows6Entry19 : Row := (2381,[(0,0),(2383,0),(0,0),(0,0),(2397,0),(2397,6),(0,0),(2383,11),(0,0),(2397,11),(2397,94),(0,0),(2510,20),(2522,84),(2522,678),(2510,1123),(2522,8867),(2522,70942),(6549,5788),(6549,46310),(42097,2869)])
def rows6Entry20 : Row := (2387,[(0,0),(0,0),(2391,0),(2391,20),(0,0),(2419,0),(0,0),(2391,13),(0,0),(2391,1125),(2419,13),(0,0),(2391,684),(2391,71013),(2419,684),(6549,3),(6549,93),(6821,238),(6549,5804),(6821,13670),(6821,858933)])
def rows6Entry21 : Row := (2389,[(0,0),(2391,0),(0,0),(2397,0),(0,0),(2421,0),(0,0),(2391,93),(0,0),(2397,93),(2421,93),(0,0),(2522,20),(2906,20),(2922,166),(2906,8989),(2522,8989),(2922,71925),(6812,1708),(6828,13542),(6828,6866741)])
def rows6Entry22 : Row := (2390,[(2391,0),(0,0),(0,0),(2397,20),(0,0),(2422,0),(0,0),(2518,0),(0,0),(2522,13),(2546,13),(0,0),(2521,20),(2843,84),(2859,84),(6549,2260),(6612,93),(6821,158),(6809,1708),(6826,13542),(39524,71477)])
def rows6Entry23 : Row := (2396,[(2397,0),(2397,20),(0,0),(0,0),(0,0),(2428,0),(0,0),(2522,3),(0,0),(2908,0),(2924,6),(0,0),(2522,212),(2908,20),(2924,166),(6549,163),(6809,19),(6825,158),(6809,1692),(6825,13542),(42100,2869)])
def rows6Entry24 : Row := (2417,[(0,0),(2419,0),(2421,0),(2422,20),(0,0),(0,0),(0,0),(2545,0),(0,0),(2859,117),(2859,942),(0,0),(2546,20),(2922,172),(2922,1382),(6577,3),(6825,29),(6825,238),(6828,1708),(6828,13670),(39459,72501)])
def rows6Entry25 : Row := (2420,[(2421,0),(2422,0),(0,0),(2428,0),(0,0),(0,0),(0,0),(2546,3),(0,0),(2924,5),(2924,46),(0,0),(2552,20),(2936,20),(2936,166),(6577,19),(6826,29),(6826,238),(6840,1708),(6840,13670),(39536,579829)])
def rows6Entry26 : Row := (2520,[(2521,0),(2522,0),(2522,3),(0,0),(0,0),(2552,0),(0,0),(0,0),(0,0),(2846,1),(2862,1),(0,0),(6612,4),(6809,9061),(6826,84),(6612,35),(6809,72477),(6826,675),(39443,13420),(39459,668),(39536,47683815269)])
def rows6Entry27 : Row := (2544,[(2545,0),(2546,0),(2546,3),(2552,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2862,117),(2862,942),(0,0),(6640,0),(6826,821),(6826,6574),(6640,3),(6826,6389),(6826,51118),(39536,156),(39536,1254),(39473,72501)])
def rows6Entry28 : Row := (2841,[(0,0),(2843,0),(2843,3),(0,0),(0,0),(2873,0),(2843,1),(2843,11),(0,0),(0,0),(2873,1),(0,0),(6612,684),(6612,5477),(6640,684),(6612,5475),(6612,43805),(6640,5475),(39376,684),(39462,570604),(39462,4564837)])
def rows6Entry29 : Row := (2842,[(2843,0),(0,0),(2846,0),(0,0),(0,0),(2874,0),(2906,0),(2908,3),(0,0),(0,0),(2936,1),(0,0),(6549,684),(6549,5477),(6577,684),(6812,35),(6812,285),(7088,5475),(6612,6866604),(6828,54932716),(6828,439461733)])
def rows6Entry30 : Row := (2857,[(0,0),(2859,0),(2859,3),(0,0),(2873,0),(0,0),(2859,14),(2859,94),(0,0),(0,0),(2873,14),(0,0),(6821,4),(6826,1381),(6826,72494),(6821,35),(6826,11037),(6826,579822),(39462,172),(39462,9062),(42097,1845)])
def rows6Entry31 : Row := (2858,[(2859,0),(0,0),(2862,0),(0,0),(2874,0),(0,0),(2922,0),(2924,3),(0,0),(0,0),(2936,14),(0,0),(6821,172),(6825,1381),(6826,568678),(6828,35),(6840,285),(7088,750),(39459,1708),(39524,9062),(42100,1845)])
def rows6Entry32 : Row := (2872,[(2873,0),(2874,0),(2874,3),(0,0),(0,0),(0,0),(2936,0),(2936,3),(0,0),(0,0),(3896,0),(0,0),(6828,172),(6828,1381),(7088,5548),(6828,1379),(6828,11037),(7088,44387),(39462,18092),(42097,156),(42097,1253)])
def rows6Entry33 : Row := (6576,[(6577,0),(6577,2),(6577,1699),(6577,13596),(0,0),(0,0),(6640,0),(0,0),(0,0),(7088,0),(7088,6),(0,0),(0,0),(7088,2),(7088,22),(6640,1699),(7088,1699),(7088,13598),(7088,13596),(7088,108774),(40496,72501)])
def rows6Entry34 : Row := (6808,[(6809,0),(6809,21),(6812,0),(0,0),(0,0),(6840,0),(6809,1132),(0,0),(6812,12),(0,0),(6840,12),(0,0),(0,0),(6812,677),(6840,677),(6809,54932835),(6809,3518081821),(6840,54932835),(6809,381472823532),(6840,4734429980),(6840,303022561509)])
def rows6Entry35 : Row := (6820,[(6821,0),(6821,21),(0,0),(6828,0),(6828,21),(0,0),(6821,1134),(0,0),(6828,14),(0,0),(6828,1134),(0,0),(0,0),(6828,693),(6828,71086),(39522,3),(39522,213),(39522,13422),(42100,3518082403),(42100,381472828190),(42100,24414566308085)])
def rows6Entry36 : Row := (6824,[(6825,0),(6826,0),(6828,0),(0,0),(6840,0),(0,0),(6826,102),(0,0),(6828,102),(0,0),(6840,102),(0,0),(0,0),(7088,21),(7088,9062),(39524,35),(39536,213),(42100,46435),(42100,54876390),(39536,107366),(44336,13621)])
def rows6Entry37 : Row := (39441,[(0,0),(39443,0),(39443,3),(39443,28),(0,0),(39473,0),(39443,1),(39443,11),(39443,92),(0,0),(39473,1),(0,0),(0,0),(39443,858325),(39473,8917),(0,0),(39443,6866589),(39473,71325),(39443,54932716),(39473,570604),(39473,3552485)])
def rows6Entry38 : Row := (39457,[(0,0),(39459,0),(39459,3),(39459,28),(39473,0),(0,0),(39459,14),(39459,94),(39459,742),(0,0),(39473,14),(0,0),(0,0),(39536,1455333),(39536,93132590),(0,0),(39536,11643109),(39536,745064238),(39536,93144933),(39536,5960514350),(40496,1455333)])
def rows6Entry39 : Row := (39458,[(39459,0),(0,0),(39462,0),(39462,4),(39459,1455333),(0,0),(39522,0),(39524,3),(39524,28),(0,0),(39536,14),(0,0),(0,0),(39522,1455333),(41952,142),(0,0),(39524,11643109),(42097,5960512942),(39524,93144933),(42097,47684103526),(39536,30815461)])
def rows6Entry40 : Row := (42096,[(42097,0),(42097,22),(42100,0),(42100,4),(0,0),(0,0),(0,0),(42100,55525),(42100,444261),(42097,4675813),(0,0),(42100,3552558),(42100,28420910),(0,0),(42097,299250990),(0,0),(42100,3051756075829),(42100,195316530403758),(42100,24414048611125),(42100,1562532243265966),(42097,235520350632757)])
def rows6 : List Row := [rows6Entry0,rows6Entry1,rows6Entry2,rows6Entry3,rows6Entry4,rows6Entry5,rows6Entry6,rows6Entry7,rows6Entry8,rows6Entry9,rows6Entry10,rows6Entry11,rows6Entry12,rows6Entry13,rows6Entry14,rows6Entry15,rows6Entry16,rows6Entry17,rows6Entry18,rows6Entry19,rows6Entry20,rows6Entry21,rows6Entry22,rows6Entry23,rows6Entry24,rows6Entry25,rows6Entry26,rows6Entry27,rows6Entry28,rows6Entry29,rows6Entry30,rows6Entry31,rows6Entry32,rows6Entry33,rows6Entry34,rows6Entry35,rows6Entry36,rows6Entry37,rows6Entry38,rows6Entry39,rows6Entry40]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part0 : (wordStep level7) rows6Entry0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part1 : (wordStep level7) rows6Entry1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part2 : (wordStep level7) rows6Entry2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part3 : (wordStep level7) rows6Entry3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part4 : (wordStep level7) rows6Entry4 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part5 : (wordStep level7) rows6Entry5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part6 : (wordStep level7) rows6Entry6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part7 : (wordStep level7) rows6Entry7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part8 : (wordStep level7) rows6Entry8 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part9 : (wordStep level7) rows6Entry9 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part10 : (wordStep level7) rows6Entry10 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part11 : (wordStep level7) rows6Entry11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part12 : (wordStep level7) rows6Entry12 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part13 : (wordStep level7) rows6Entry13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part14 : (wordStep level7) rows6Entry14 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part15 : (wordStep level7) rows6Entry15 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part16 : (wordStep level7) rows6Entry16 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part17 : (wordStep level7) rows6Entry17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part18 : (wordStep level7) rows6Entry18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part19 : (wordStep level7) rows6Entry19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part20 : (wordStep level7) rows6Entry20 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part21 : (wordStep level7) rows6Entry21 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part22 : (wordStep level7) rows6Entry22 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part23 : (wordStep level7) rows6Entry23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part24 : (wordStep level7) rows6Entry24 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part25 : (wordStep level7) rows6Entry25 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part26 : (wordStep level7) rows6Entry26 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part27 : (wordStep level7) rows6Entry27 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part28 : (wordStep level7) rows6Entry28 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part29 : (wordStep level7) rows6Entry29 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part30 : (wordStep level7) rows6Entry30 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part31 : (wordStep level7) rows6Entry31 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part32 : (wordStep level7) rows6Entry32 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part33 : (wordStep level7) rows6Entry33 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part34 : (wordStep level7) rows6Entry34 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part35 : (wordStep level7) rows6Entry35 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part36 : (wordStep level7) rows6Entry36 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part37 : (wordStep level7) rows6Entry37 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part38 : (wordStep level7) rows6Entry38 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part39 : (wordStep level7) rows6Entry39 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checkRows6Part40 : (wordStep level7) rows6Entry40 = true := by decide +kernel
theorem checkRows6 : rows6.all (wordStep level7) = true := by
  simp only [rows6, List.all_cons, List.all_nil, checkRows6Part0, checkRows6Part1, checkRows6Part2, checkRows6Part3, checkRows6Part4, checkRows6Part5, checkRows6Part6, checkRows6Part7, checkRows6Part8, checkRows6Part9, checkRows6Part10, checkRows6Part11, checkRows6Part12, checkRows6Part13, checkRows6Part14, checkRows6Part15, checkRows6Part16, checkRows6Part17, checkRows6Part18, checkRows6Part19, checkRows6Part20, checkRows6Part21, checkRows6Part22, checkRows6Part23, checkRows6Part24, checkRows6Part25, checkRows6Part26, checkRows6Part27, checkRows6Part28, checkRows6Part29, checkRows6Part30, checkRows6Part31, checkRows6Part32, checkRows6Part33, checkRows6Part34, checkRows6Part35, checkRows6Part36, checkRows6Part37, checkRows6Part38, checkRows6Part39, checkRows6Part40, Bool.true_and]

theorem cover7 : Covers 7 level7 := word_cover_succ (rows := rows6) cover6 checkRows6

end NetworkPeak

/- The six pairs below are the common decomposition types. Each following row gives a missing-edge mask and certified realizations of types for its complement. Each realization gives a type index and one permutation word for each piece. -/

namespace NetworkPeak
def templates : List (Nat × Nat) := [(2390,6829),(2391,2391),(2391,2397),(2391,2522),(2390,2926),(2390,6827)]
def paletteRowsEntry0 : PaletteRow := (127,[(2,2424028150190,3680005405102),(1,3515693870,15073302440532398)])
def paletteRowsEntry1 : PaletteRow := (223,[(1,153216498478,195316530501862),(0,155157359881006,235520492788142),(5,235520492951982,12500257952120165)])
def paletteRowsEntry2 : PaletteRow := (251,[(1,302974622126,29440061619558),(4,2424027863470,235520493537077),(0,19394669984558,24414260706661)])
def paletteRowsEntry3 : PaletteRow := (254,[(1,2355772206,29440035143014),(0,302985107886,460000455477),(5,19394669984558,24414048611125)])
def paletteRowsEntry4 : PaletteRow := (463,[(3,1225732573030,12500257952120165),(1,18998771046,1884165164943157),(4,1884166390692661,1562522437433774)])
def paletteRowsEntry5 : PaletteRow := (471,[(2,1225732274990,24414566312757),(5,29440061618997,1562522437434725),(4,235520645544757,195315304679221)])
def paletteRowsEntry6 : PaletteRow := (478,[(1,19152062310,3051756076390),(2,153216498478,381477598638)])
def paletteRowsEntry7 : PaletteRow := (499,[(2,18998770478,3680010087221),(0,18998770478,1884166390765998),(4,303003482933,235520493537077)])
def paletteRowsEntry8 : PaletteRow := (502,[(3,18846465382,1523989301),(0,18998770478,3680012481964),(2,18998770478,460001260974)])
def paletteRowsEntry9 : PaletteRow := (2255,[(1,37877819308,1884163948297013),(5,24414118099374,19393444235182),(0,24414566312732,964693192072096565)])
def paletteRowsEntry10 : PaletteRow := (2267,[(2,3680004094382,3051782625710),(4,3680007706854,1562532243434293),(5,29440043530670,195316530464686)])
def paletteRowsEntry11 : PaletteRow := (2297,[(3,2424180435758,18703859046),(2,37871827374,460000962990),(0,1225732275557,14419871357358)])
def paletteRowsEntry12 : PaletteRow := (2335,[(1,18998749998,235520493239653),(0,224862288302,195316530429285),(4,24414566300462,235520348248494)])
def paletteRowsEntry13 : PaletteRow := (2359,[(1,18998749998,19392227589477),(0,47683590574,29440080689973),(5,24414566300462,155128674867630)])
def paletteRowsEntry14 : PaletteRow := (2383,[(5,195316530464558,1884165164943206),(1,225157236652,29440043829045),(0,12500257949739829,3680003643822)])
def paletteRowsEntry15 : PaletteRow := (2391,[(5,3680003807662,24414566312733),(0,1241258881313589,3680003643822),(1,460000475957,24414413012326)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart0 : (wordPalette templates) paletteRowsEntry0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart1 : (wordPalette templates) paletteRowsEntry1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart2 : (wordPalette templates) paletteRowsEntry2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart3 : (wordPalette templates) paletteRowsEntry3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart4 : (wordPalette templates) paletteRowsEntry4 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart5 : (wordPalette templates) paletteRowsEntry5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart6 : (wordPalette templates) paletteRowsEntry6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart7 : (wordPalette templates) paletteRowsEntry7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart8 : (wordPalette templates) paletteRowsEntry8 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart9 : (wordPalette templates) paletteRowsEntry9 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart10 : (wordPalette templates) paletteRowsEntry10 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart11 : (wordPalette templates) paletteRowsEntry11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart12 : (wordPalette templates) paletteRowsEntry12 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart13 : (wordPalette templates) paletteRowsEntry13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart14 : (wordPalette templates) paletteRowsEntry14 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart15 : (wordPalette templates) paletteRowsEntry15 = true := by decide +kernel
end NetworkPeak

namespace NetworkPeak
def paletteRowsEntry16 : PaletteRow := (2397,[(0,28107786030,3051801635630),(4,1562532243716526,29440080693166),(1,1225732275557,1802484013286)])
def paletteRowsEntry17 : PaletteRow := (2419,[(2,381468924334,3680010087214),(5,3051782625510,2424027863470),(4,2424028150581,29440061598517)])
def paletteRowsEntry18 : PaletteRow := (2421,[(0,37871540654,3680012481845),(1,37877819630,235520492788142),(5,28125611822,29440080693166)])
def paletteRowsEntry19 : PaletteRow := (2422,[(2,24414115715502,7187508014),(1,439011174,29440080693164)])
def paletteRowsEntry20 : PaletteRow := (2428,[(4,2337684837,302977006389),(2,28125611822,7187510702),(5,116414364469,1215923607982)])
def paletteRowsEntry21 : PaletteRow := (2510,[(3,3051764762542,13335149365),(2,745073436,155157359712686),(0,195316530501868,460000963942)])
def paletteRowsEntry22 : PaletteRow := (2518,[(4,302977005998,381477600053),(1,302985693102,381469509478),(0,235520493239093,381477598638)])
def paletteRowsEntry23 : PaletteRow := (2521,[(4,115358974470965,3680005478630),(1,2355845358,3051782625510),(0,15073331126126437,225310492588)])
def paletteRowsEntry24 : PaletteRow := (2522,[(4,2423816051118,5960587493),(0,235520645580718,381469212005),(1,57500120494,1562522432788910)])
def paletteRowsEntry25 : PaletteRow := (2545,[(0,47683951022,303003462453),(1,73972526,1884163948296622),(5,303041718510,195314088033637)])
def paletteRowsEntry26 : PaletteRow := (2546,[(0,3513400117,460001560245),(4,37871827374,460000979765),(1,73975654,235520350632366)])
def paletteRowsEntry27 : PaletteRow := (2552,[(2,151990451557,28163811246),(5,745061166,3680003812149),(4,37871827374,57500122469)])
def paletteRowsEntry28 : PaletteRow := (2843,[(2,3680010087197,47683811758),(4,115358974470965,460000672174),(5,235520798836526,1800041545062)])
def paletteRowsEntry29 : PaletteRow := (2846,[(1,898438813,195314085653294),(3,155157359881006,1972193196),(4,155157359881006,57500059564)])
def paletteRowsEntry30 : PaletteRow := (2859,[(5,3513400117,3680012481765),(1,3515701486,460000455470),(0,37871540654,57500085605)])
def paletteRowsEntry31 : PaletteRow := (2862,[(0,591739694,460000963942),(5,292174638,57500068637),(1,18998806444,28099100006)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart16 : (wordPalette templates) paletteRowsEntry16 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart17 : (wordPalette templates) paletteRowsEntry17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart18 : (wordPalette templates) paletteRowsEntry18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart19 : (wordPalette templates) paletteRowsEntry19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart20 : (wordPalette templates) paletteRowsEntry20 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart21 : (wordPalette templates) paletteRowsEntry21 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart22 : (wordPalette templates) paletteRowsEntry22 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart23 : (wordPalette templates) paletteRowsEntry23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart24 : (wordPalette templates) paletteRowsEntry24 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart25 : (wordPalette templates) paletteRowsEntry25 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart26 : (wordPalette templates) paletteRowsEntry26 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart27 : (wordPalette templates) paletteRowsEntry27 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart28 : (wordPalette templates) paletteRowsEntry28 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart29 : (wordPalette templates) paletteRowsEntry29 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart30 : (wordPalette templates) paletteRowsEntry30 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart31 : (wordPalette templates) paletteRowsEntry31 = true := by decide +kernel
end NetworkPeak

namespace NetworkPeak
def paletteRowsEntry32 : PaletteRow := (2873,[(0,292175205,381472816485),(1,898438812,3051782588262),(5,3680007706860,47683815221)])
def paletteRowsEntry33 : PaletteRow := (2874,[(1,2840805,24414260706662),(4,3680007706860,47683616101),(0,4733922094,3518080940)])
def paletteRowsEntry34 : PaletteRow := (2906,[(1,6875930,12500257952119598),(0,591805798,29440043248430),(5,591878380,3051782625509)])
def paletteRowsEntry35 : PaletteRow := (2908,[(4,922871795767726,7187510702),(2,112304876,24414260255150),(5,155157359881006,898439413)])
def paletteRowsEntry36 : PaletteRow := (2922,[(2,303003518822,7187508581),(1,54970030,15073321314900398)])
def paletteRowsEntry37 : PaletteRow := (2924,[(1,294476014,460000476518),(2,1225732275557,439760302)])
def paletteRowsEntry38 : PaletteRow := (2936,[(1,55007443,3051764464998),(0,73975724,47683812709),(5,4734015724,47684102389)])
def paletteRowsEntry39 : PaletteRow := (3896,[(2,302985395558,54869350),(4,302985395558,6862069),(5,73972526,3512387381)])
def paletteRowsEntry40 : PaletteRow := (6549,[(2,47684699804,303041718510),(1,7187507118,195315304381798)])
def paletteRowsEntry41 : PaletteRow := (6577,[(3,3051756075822,36809134),(4,292210478,29440080828846),(1,28144654574,460000673126)])
def paletteRowsEntry42 : PaletteRow := (6612,[(2,3680007706869,745059758),(5,93154077,1241180431047086),(4,1562532244015020,7187512678)])
def paletteRowsEntry43 : PaletteRow := (6640,[(1,6866790,3680005478630),(4,3512089397,57500101429),(0,3518081822,57500195028)])
def paletteRowsEntry44 : PaletteRow := (6809,[(2,7187515045,3051801622958),(4,29440099855133,2423885544805),(0,292247781,3051801635637)])
def paletteRowsEntry45 : PaletteRow := (6812,[(2,208361701,381477598510),(0,23812325,381475204453),(4,294480669,3051756075829)])
def paletteRowsEntry46 : PaletteRow := (6821,[(1,47683819950,3680004094766),(5,745057054,29440043248437),(0,3051820787950,2423797012910)])
def paletteRowsEntry47 : PaletteRow := (6825,[(1,5960477102,3680004094766),(5,18998843621,2424180492206),(0,24414413047726,3680005441333)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart32 : (wordPalette templates) paletteRowsEntry32 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart33 : (wordPalette templates) paletteRowsEntry33 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart34 : (wordPalette templates) paletteRowsEntry34 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart35 : (wordPalette templates) paletteRowsEntry35 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart36 : (wordPalette templates) paletteRowsEntry36 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart37 : (wordPalette templates) paletteRowsEntry37 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart38 : (wordPalette templates) paletteRowsEntry38 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart39 : (wordPalette templates) paletteRowsEntry39 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart40 : (wordPalette templates) paletteRowsEntry40 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart41 : (wordPalette templates) paletteRowsEntry41 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart42 : (wordPalette templates) paletteRowsEntry42 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart43 : (wordPalette templates) paletteRowsEntry43 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart44 : (wordPalette templates) paletteRowsEntry44 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart45 : (wordPalette templates) paletteRowsEntry45 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart46 : (wordPalette templates) paletteRowsEntry46 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart47 : (wordPalette templates) paletteRowsEntry47 = true := by decide +kernel
end NetworkPeak

namespace NetworkPeak
def paletteRowsEntry48 : PaletteRow := (6826,[(1,439462686,57500056934),(5,381477598563,37872125749),(0,29440080689582,47684401973)])
def paletteRowsEntry49 : PaletteRow := (6828,[(4,120586649009012070,3552501),(3,15073311586376110,144494),(1,299250926,195315304381797)])
def paletteRowsEntry50 : PaletteRow := (6840,[(4,438975278,898439084),(2,208361701,47684102574),(0,189918005,18998771046)])
def paletteRowsEntry51 : PaletteRow := (7088,[(4,292247781,381475220277),(1,54934318,57500056934),(0,5961275822,3680004392757)])
def paletteRowsEntry52 : PaletteRow := (39376,[(2,112304821,3051801631150),(1,219381,1562522437434726)])
def paletteRowsEntry53 : PaletteRow := (39443,[(3,460000963381,14551046574),(2,112304925,3051801622958),(0,460000962357,19393443937638)])
def paletteRowsEntry54 : PaletteRow := (39459,[(1,1523988910,3051801762222),(5,381477598563,302977005998),(0,28125555509,381470558124)])
def paletteRowsEntry55 : PaletteRow := (39462,[(0,28420894,29440099854181),(1,181811630,47684402534),(5,112305070,24414413047605)])
def paletteRowsEntry56 : PaletteRow := (39473,[(3,181811630,381540063662),(2,355100,3051801631150),(0,292154165,19393443937638)])
def paletteRowsEntry57 : PaletteRow := (39522,[(4,93145006,1884166390765797),(2,93145006,15073321319545646),(5,28420334,29440080702237)])
def paletteRowsEntry58 : PaletteRow := (39524,[(1,146229,1884163948297006),(0,28420894,460000963941),(5,93132206,235520645580597)])
def paletteRowsEntry59 : PaletteRow := (39536,[(1,46382,235520350633318),(0,440059550,19394669985126),(4,355100,381475220277)])
def paletteRowsEntry60 : PaletteRow := (40496,[(1,21,120586570556369710),(5,22739,29440061654837),(0,71342,155147551501102)])
def paletteRowsEntry61 : PaletteRow := (41952,[(2,570670,3680012481966),(1,71596,24414566312734)])
def paletteRowsEntry62 : PaletteRow := (42097,[(5,591803677,235520493537077),(1,54913838,2423797012910),(0,6866595,235520645524277)])
def paletteRowsEntry63 : PaletteRow := (42100,[(1,18058,15073331125828398),(2,208324453,57500085038)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart48 : (wordPalette templates) paletteRowsEntry48 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart49 : (wordPalette templates) paletteRowsEntry49 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart50 : (wordPalette templates) paletteRowsEntry50 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart51 : (wordPalette templates) paletteRowsEntry51 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart52 : (wordPalette templates) paletteRowsEntry52 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart53 : (wordPalette templates) paletteRowsEntry53 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart54 : (wordPalette templates) paletteRowsEntry54 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart55 : (wordPalette templates) paletteRowsEntry55 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart56 : (wordPalette templates) paletteRowsEntry56 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart57 : (wordPalette templates) paletteRowsEntry57 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart58 : (wordPalette templates) paletteRowsEntry58 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart59 : (wordPalette templates) paletteRowsEntry59 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart60 : (wordPalette templates) paletteRowsEntry60 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart61 : (wordPalette templates) paletteRowsEntry61 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart62 : (wordPalette templates) paletteRowsEntry62 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart63 : (wordPalette templates) paletteRowsEntry63 = true := by decide +kernel
end NetworkPeak

namespace NetworkPeak
def paletteRowsEntry64 : PaletteRow := (44336,[(1,37,15073311586380590),(0,8917,235520645524277),(5,107290,29440043829045)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem goodSplitsPart64 : (wordPalette templates) paletteRowsEntry64 = true := by decide +kernel
end NetworkPeak

/- Every pair of the 65 representatives has a shared certified type. -/

namespace NetworkPeak
def paletteRows : List PaletteRow := [paletteRowsEntry0,paletteRowsEntry1,paletteRowsEntry2,paletteRowsEntry3,paletteRowsEntry4,paletteRowsEntry5,paletteRowsEntry6,paletteRowsEntry7,paletteRowsEntry8,paletteRowsEntry9,paletteRowsEntry10,paletteRowsEntry11,paletteRowsEntry12,paletteRowsEntry13,paletteRowsEntry14,paletteRowsEntry15,paletteRowsEntry16,paletteRowsEntry17,paletteRowsEntry18,paletteRowsEntry19,paletteRowsEntry20,paletteRowsEntry21,paletteRowsEntry22,paletteRowsEntry23,paletteRowsEntry24,paletteRowsEntry25,paletteRowsEntry26,paletteRowsEntry27,paletteRowsEntry28,paletteRowsEntry29,paletteRowsEntry30,paletteRowsEntry31,paletteRowsEntry32,paletteRowsEntry33,paletteRowsEntry34,paletteRowsEntry35,paletteRowsEntry36,paletteRowsEntry37,paletteRowsEntry38,paletteRowsEntry39,paletteRowsEntry40,paletteRowsEntry41,paletteRowsEntry42,paletteRowsEntry43,paletteRowsEntry44,paletteRowsEntry45,paletteRowsEntry46,paletteRowsEntry47,paletteRowsEntry48,paletteRowsEntry49,paletteRowsEntry50,paletteRowsEntry51,paletteRowsEntry52,paletteRowsEntry53,paletteRowsEntry54,paletteRowsEntry55,paletteRowsEntry56,paletteRowsEntry57,paletteRowsEntry58,paletteRowsEntry59,paletteRowsEntry60,paletteRowsEntry61,paletteRowsEntry62,paletteRowsEntry63,paletteRowsEntry64]
theorem goodSplits : paletteRows.all (wordPalette templates) = true := by
  simp only [paletteRows, List.all_cons, List.all_nil, goodSplitsPart0, goodSplitsPart1, goodSplitsPart2, goodSplitsPart3, goodSplitsPart4, goodSplitsPart5, goodSplitsPart6, goodSplitsPart7, goodSplitsPart8, goodSplitsPart9, goodSplitsPart10, goodSplitsPart11, goodSplitsPart12, goodSplitsPart13, goodSplitsPart14, goodSplitsPart15, goodSplitsPart16, goodSplitsPart17, goodSplitsPart18, goodSplitsPart19, goodSplitsPart20, goodSplitsPart21, goodSplitsPart22, goodSplitsPart23, goodSplitsPart24, goodSplitsPart25, goodSplitsPart26, goodSplitsPart27, goodSplitsPart28, goodSplitsPart29, goodSplitsPart30, goodSplitsPart31, goodSplitsPart32, goodSplitsPart33, goodSplitsPart34, goodSplitsPart35, goodSplitsPart36, goodSplitsPart37, goodSplitsPart38, goodSplitsPart39, goodSplitsPart40, goodSplitsPart41, goodSplitsPart42, goodSplitsPart43, goodSplitsPart44, goodSplitsPart45, goodSplitsPart46, goodSplitsPart47, goodSplitsPart48, goodSplitsPart49, goodSplitsPart50, goodSplitsPart51, goodSplitsPart52, goodSplitsPart53, goodSplitsPart54, goodSplitsPart55, goodSplitsPart56, goodSplitsPart57, goodSplitsPart58, goodSplitsPart59, goodSplitsPart60, goodSplitsPart61, goodSplitsPart62, goodSplitsPart63, goodSplitsPart64, Bool.true_and]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
theorem goodInter : paletteRows.all (fun r => paletteRows.all (overlap r)) = true := by decide +kernel

end NetworkPeak

/- The maximum is at most two at fourteen edges, and at least three on either side. No peak can obey both monotonicity conditions. -/

namespace NetworkPeak
open OMA.S_mo_96576 SimpleGraph

theorem middle_bound : f 7 14 ≤ 2 := by
  classical
  apply csSup_le'
  rintro z ⟨G,H,hG,hH,rfl⟩
  apply Nat.sInf_le (s := {r | Equidecomp r G H})
  have e : Equidecomp 2 (graphOf G.edgeFinset) (graphOf H.edgeFinset) :=
    word_palette_bound templates paletteRows cover7 goodSplits goodInter _ _ (whole_sub G) (whole_sub H)
      ((Set.ncard_eq_toFinset_card' G.edgeSet).symm.trans hG)
      ((Set.ncard_eq_toFinset_card' H.edgeSet).symm.trans hH)
  change Equidecomp 2 G H
  simpa only [graph_back] using e

end NetworkPeak

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96576.main) := by
  intro unimodal
  obtain ⟨k, _, up, down⟩ := unimodal 7
  have l := NetworkPeak.left_bound
  have m := NetworkPeak.middle_bound
  have r := NetworkPeak.right_bound
  by_cases hk : k ≤ 14
  · have bad := down (show 14 ∈ Set.Icc k (Nat.choose 7 2) from ⟨hk, by decide⟩)
      (show 15 ∈ Set.Icc k (Nat.choose 7 2) from ⟨by omega, by decide⟩) (by decide : 14 ≤ 15)
    omega
  · have bad := up (show 3 ∈ Set.Icc 0 k from ⟨by decide, by omega⟩)
      (show 14 ∈ Set.Icc 0 k from ⟨by decide, by omega⟩) (by decide : 3 ≤ 14)
    omega
