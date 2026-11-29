import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset

-- Supporting Lean proofs, mo-26890. Credit @LDJAI.



namespace TrailOrdering

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A complete graph with some disjoint edges removed can accommodate any ordered
list of distinct vertices as long as one spare vertex is available. -/
theorem spare_vertex_trail (hub : V)
    (uniqueMissing : ∀ x y z : V, x ≠ y → x ≠ z → ¬ G.Adj x y →
      ¬ G.Adj x z → y = z)
    (rest : List V) :
    ∀ a : V, (a :: rest).Nodup → hub ∉ a :: rest →
      ∃ (b : V) (w : G.Walk a b), w.IsTrail ∧ (a :: rest).Sublist w.support ∧
        ∀ x y : V, s(x, y) ∈ w.edges →
          (x ∈ a :: rest ∧ y ∈ a :: rest) ∨
          (x = hub ∧ y ∈ a :: rest ∧
            ∃ z ∈ a :: rest, y ≠ z ∧ ¬ G.Adj y z) ∨
          (y = hub ∧ x ∈ a :: rest ∧
            ∃ z ∈ a :: rest, x ≠ z ∧ ¬ G.Adj x z) := by
  classical
  induction rest with
  | nil =>
    intro a _ _
    refine ⟨a, .nil, by simp, by simp, ?_⟩
    simp
  | cons b rest ih =>
    intro a hn hh
    rw [List.nodup_cons] at hn
    have hat : a ∉ b :: rest := hn.1
    have hhb : hub ∉ b :: rest := fun h => hh (List.mem_cons_of_mem _ h)
    have hab : a ≠ b := by
      intro h
      subst a
      exact hat (by simp)
    have hah : a ≠ hub := by
      intro h
      subst a
      exact hh (by simp)
    have hbh : b ≠ hub := by
      intro h
      subst b
      exact hhb (by simp)
    obtain ⟨c, w, hw, hs, he⟩ := ih b hn.2 hhb
    have hloc : ∀ x y : V, s(x,y) ∈ w.edges →
          (x ∈ a :: b :: rest ∧ y ∈ a :: b :: rest) ∨
          (x = hub ∧ y ∈ a :: b :: rest ∧
            ∃ z ∈ a :: b :: rest, y ≠ z ∧ ¬ G.Adj y z) ∨
          (y = hub ∧ x ∈ a :: b :: rest ∧
            ∃ z ∈ a :: b :: rest, x ≠ z ∧ ¬ G.Adj x z) := by
      intro x y h
      rcases he x y h with h | h | h
      · exact Or.inl ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
      · obtain ⟨rfl, hy, z, hz, hyz, hnadj⟩ := h
        exact Or.inr (Or.inl ⟨rfl, List.mem_cons_of_mem _ hy, z,
          List.mem_cons_of_mem _ hz, hyz, hnadj⟩)
      · obtain ⟨rfl, hx, z, hz, hxz, hnadj⟩ := h
        exact Or.inr (Or.inr ⟨rfl, List.mem_cons_of_mem _ hx, z,
          List.mem_cons_of_mem _ hz, hxz, hnadj⟩)
    have haedge : ∀ y : V, s(a,y) ∉ w.edges := by
      intro y h
      rcases he a y h with h | h | h
      · exact hat h.1
      · exact hah h.1
      · exact hat h.2.1
    by_cases h : G.Adj a b
    · refine ⟨c, .cons h w, hw.cons h (haedge b), ?_, ?_⟩
      · exact hs.cons_cons a
      · intro x y hxy
        simp only [Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hxy | hxy
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact Or.inl ⟨by simp, by simp⟩
        · exact hloc x y hxy
    · have h1 : G.Adj a hub := by
        by_contra hh'
        exact hbh (uniqueMissing a b hub hab hah h hh')
      have h2 : G.Adj hub b := by
        by_contra hh'
        exact hah (uniqueMissing b a hub hab.symm hbh
          (fun hb => h hb.symm) (fun hb => hh' hb.symm))
      have hhbe : s(hub,b) ∉ w.edges := by
        intro hhbe
        rcases he hub b hhbe with h' | h' | h'
        · exact hhb h'.1
        · obtain ⟨_, _, z, hz, hbz, hbn⟩ := h'
          have haz : a = z := uniqueMissing b a z hab.symm hbz
            (fun hb => h hb.symm) hbn
          exact hat (haz.symm ▸ hz)
        · exact hbh h'.1
      have hahe : s(a,hub) ∉ (Walk.cons h2 w).edges := by
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, haedge hub⟩
        simp [hab, hah]
      refine ⟨c, .cons h1 (.cons h2 w), (hw.cons h2 hhbe).cons h1 hahe, ?_, ?_⟩
      · exact (hs.cons hub).cons_cons a
      · intro x y hxy
        simp only [Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hxy | hxy | hxy
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, by simp, b, by simp, hab, h⟩)
          · exact Or.inr (Or.inl ⟨rfl, by simp, b, by simp, hab, h⟩)
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, by simp, a, by simp, hab.symm, fun h' => h h'.symm⟩)
          · exact Or.inr (Or.inr ⟨rfl, by simp, a, by simp, hab.symm, fun h' => h h'.symm⟩)
        · exact hloc x y hxy


/-- The exact conjecture holds when the graph has at most one more vertex than
the number of requested terminals. -/
theorem small_order (k n : ℕ) (hk : 0 < k) (hn : n ≤ k + 2)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected k)
    (terminals : Fin (k + 1) ↪ Fin n) :
    ∃ (a b : Fin n) (walk : G.Walk a b), walk.IsTrail ∧
      (List.ofFn (fun i : Fin (k + 1) => terminals i)).Sublist walk.support := by
  classical
  have hnk : k + 1 ≤ n := by
    simpa using Fintype.card_le_of_injective terminals terminals.injective
  let L := List.ofFn (fun i : Fin (k + 1) => terminals i)
  have hL : L.Nodup := List.nodup_ofFn.mpr terminals.injective
  have hlen : L.length = k + 1 := by simp [L]
  have hne : L ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
  have hd (x : Fin n) : k ≤ G.degree x := by
    let z : Fin (k + 1) := ⟨0, by omega⟩
    let o : Fin (k + 1) := ⟨1, by omega⟩
    have hzo : z ≠ o := by
      intro h
      have := congrArg Fin.val h
      simp [z, o] at this
    by_cases hx : x = terminals z
    · apply (hc x (terminals o)).le_degree
      intro he
      exact hzo (terminals.injective (hx.symm.trans he))
    · exact (hc x (terminals z)).le_degree hx
  have hcompl (x : Fin n) : Gᶜ.degree x ≤ 1 := by
    rw [G.degree_compl]
    simp only [Fintype.card_fin]
    have := hd x
    omega
  have huniq (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z)
      (hyn : ¬G.Adj x y) (hzn : ¬G.Adj x z) : y = z := by
    apply Finset.card_le_one.mp (hcompl x) y ?_ z ?_
    · exact ((Gᶜ).mem_neighborFinset x y).mpr ((G.compl_adj x y).mpr ⟨hxy, hyn⟩)
    · exact ((Gᶜ).mem_neighborFinset x z).mpr ((G.compl_adj x z).mpr ⟨hxz, hzn⟩)
  by_cases hsame : n = k + 1
  · have hfull (x y : Fin n) (hxy : x ≠ y) : G.Adj x y := by
      by_contra hnadj
      have hzero : Gᶜ.degree x = 0 := by
        rw [G.degree_compl]
        simp only [Fintype.card_fin]
        have := hd x
        omega
      have hm : y ∈ Gᶜ.neighborFinset x :=
        ((Gᶜ).mem_neighborFinset x y).mpr ((G.compl_adj x y).mpr ⟨hxy, hnadj⟩)
      have hh : (Gᶜ.neighborFinset x).card = 0 := hzero
      rw [Finset.card_eq_zero.mp hh] at hm
      exact Finset.notMem_empty y hm
    have hchain : L.IsChain G.Adj :=
      (hL.imp (fun h => hfull _ _ h)).isChain
    let w := Walk.ofSupport L hne hchain
    have hw : w.support = L := Walk.support_ofSupport hne hchain
    refine ⟨_, _, w, ?_, ?_⟩
    · apply Walk.IsPath.isTrail
      rw [Walk.isPath_def, hw]
      exact hL
    · change L.Sublist w.support
      rw [hw]
  · have hcard : L.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
      rw [List.toFinset_card_of_nodup hL, hlen, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨hub, _, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hh' : hub ∉ L := by simpa using hh
    cases hlist : L with
    | nil => exact False.elim (hne hlist)
    | cons a rest =>
      obtain ⟨b, w, hw, hs, _⟩ :=
        spare_vertex_trail G hub huniq rest a (hlist ▸ hL) (hlist ▸ hh')
      refine ⟨a, b, w, hw, ?_⟩
      change L.Sublist w.support
      rw [hlist]
      exact hs


/-- Trim a trail at the first requested terminal without losing the ordered list. -/
theorem trim_start {u v : V} (p : G.Walk u v) (a : V) (rest : List V) :
    p.IsTrail → (a :: rest).Sublist p.support →
      ∃ q : G.Walk a v, q.IsTrail ∧ (a :: rest).Sublist q.support := by
  induction p with
  | nil =>
    intro ht hs
    have ha := hs.subset (by simp : a ∈ a :: rest)
    simp at ha
    subst a
    exact ⟨.nil, ht, hs⟩
  | @cons u v w h p ih =>
    intro ht hs
    by_cases hu : a = u
    · subst a
      exact ⟨.cons h p, ht, hs⟩
    · rw [Walk.support_cons, List.cons_sublist_cons'] at hs
      rcases hs with hs | ⟨hh, _⟩
      · exact ih ht.of_cons hs
      · exact False.elim (hu hh)

/-- A successful routing of the suffix avoiding its initial edge can be
extended by that edge. -/
theorem prepend_edge (a b : V) (rest : List V) (hab : G.Adj a b)
    (h : ∃ (u v : V) (p : (G.deleteEdges {s(a,b)}).Walk u v),
      p.IsTrail ∧ (b :: rest).Sublist p.support) :
    ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧
      (a :: b :: rest).Sublist p.support := by
  classical
  obtain ⟨u, v, p, ht, hs⟩ := h
  let H := G.deleteEdges {s(a,b)}
  obtain ⟨q, hq, hqs⟩ := trim_start H p b rest ht hs
  let r := q.mapLe (G.deleteEdges_le {s(a,b)})
  have hr : r.IsTrail := hq.mapLe _
  have hre : s(a,b) ∉ r.edges := by
    intro hm
    have hm' : s(a,b) ∈ q.edges := by
      simpa [r, Walk.edges_mapLe_eq_edges] using hm
    have he := q.edges_subset_edgeSet hm'
    change s(a,b) ∈ (G.deleteEdges {s(a,b)}).edgeSet at he
    simp [edgeSet_deleteEdges] at he
  refine ⟨a, v, .cons hab r, hr.cons hab hre, ?_⟩
  simp only [Walk.support_cons, List.cons_sublist_cons]
  simpa [r, Walk.support_mapLe_eq_support] using hqs

/-- If the conjecture holds at k, it holds at k+1 for sequences whose first
requested transition is an edge. In particular the known even case reduces
the odd case to nonadjacent end pairs. -/
theorem successor_front (k n : ℕ) (hk : 0 < k)
    (H : ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => t i)).Sublist p.support)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k + 1))
    (t : Fin (k + 2) ↪ Fin n) (hadj : G.Adj (t 0) (t (Fin.succ 0))) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  classical
  let t' : Fin (k + 1) ↪ Fin n :=
    ⟨fun i => t i.succ, fun _ _ h => Fin.succ_injective _ (t.injective h)⟩
  have hc' : (G.deleteEdges {s(t 0,t (Fin.succ 0))}).IsEdgeConnected k :=
    (SimpleGraph.isEdgeConnected_add_one (G := G) (Nat.ne_of_gt hk)).mp hc _
  obtain ⟨u, v, q, hq, hqs⟩ := H _ hc' t'
  rw [List.ofFn_succ] at hqs
  rw [List.ofFn_succ, List.ofFn_succ]
  exact prepend_edge G (t 0) (t (Fin.succ 0))
    (List.ofFn (fun i : Fin k => t i.succ.succ)) hadj ⟨u, v, q, hq, hqs⟩


/-- The first and last vertices of a nonclosed walk occur in that order. -/
theorem endpoints_sublist {a b : V} (p : G.Walk a b) (hne : a ≠ b) :
    [a,b].Sublist p.support := by
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons h q =>
    exact (List.singleton_sublist.mpr q.end_mem_support).cons_cons _

theorem base_one (n : ℕ) (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected 1)
    (t : Fin (1 + 1) ↪ Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  classical
  have hne : t 0 ≠ t (Fin.succ 0) := by
    intro he
    have h := t.injective he
    exact (by decide : (0 : Fin 2) ≠ Fin.succ 0) h
  obtain ⟨p,hp⟩ := ((hc (t 0) (t (Fin.succ 0))).reachable (by decide)).exists_isPath
  refine ⟨_, _, p, hp.isTrail, ?_⟩
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact endpoints_sublist G p hne

/-- Reversing an indexed vertex sequence reverses its list representation. -/
theorem ofFn_rev {m : ℕ} (t : Fin m → V) :
    List.ofFn (fun i => t i.rev) = (List.ofFn t).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.rev]
    omega

/-- The last-edge variant follows by reversing the terminal order and trail. -/
theorem successor_back (k n : ℕ) (hk : 0 < k)
    (H : ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => t i)).Sublist p.support)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k + 1))
    (t : Fin (k + 2) ↪ Fin n)
    (hadj : G.Adj (t ((0 : Fin (k+2)).rev)) (t ((Fin.succ 0).rev))) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  let tr : Fin (k + 2) ↪ Fin n :=
    ⟨fun i => t i.rev, fun _ _ h => Fin.rev_injective (t.injective h)⟩
  obtain ⟨a,b,p,hp,hs⟩ := successor_front k n hk H G hc tr hadj
  refine ⟨b,a,p.reverse,hp.reverse p,?_⟩
  have hrev : List.ofFn (fun i => tr i) = (List.ofFn (fun i => t i)).reverse :=
    ofFn_rev (fun i => t i)
  rw [hrev] at hs
  rw [Walk.support_reverse]
  simpa using hs.reverse

end TrailOrdering


namespace OMA.R_mo_26890_R1

open SimpleGraph

/-- Known even case, restricted to graph orders not covered by small_order. -/
def H1 : Prop :=
  ∀ (k n : ℕ), 0 < k → k % 2 = 0 → k + 2 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => t i)).Sublist p.support

/-- Known k=3 case; only nonadjacent end pairs on larger graphs remain. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected 3 →
      ∀ t : Fin 4 ↪ Fin n,
        ¬ G.Adj (t 0) (t (Fin.succ 0)) →
        ¬ G.Adj (t ((0 : Fin 4).rev)) (t ((Fin.succ 0).rev)) →
          ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
            (List.ofFn (fun i => t i)).Sublist p.support

/-- Known k=5 case; only nonadjacent end pairs on larger graphs remain. -/
def H3 : Prop :=
  ∀ (n : ℕ), 7 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected 5 →
      ∀ t : Fin 6 ↪ Fin n,
        ¬ G.Adj (t 0) (t (Fin.succ 0)) →
        ¬ G.Adj (t ((0 : Fin 6).rev)) (t ((Fin.succ 0).rev)) →
          ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
            (List.ofFn (fun i => t i)).Sublist p.support

/-- Genuinely open odd k >= 7 case, narrowed by the proved lemmas. -/
def H4 : Prop :=
  ∀ (k n : ℕ), (hk : 7 ≤ k) → k % 2 = 1 → k + 2 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ¬ G.Adj (t 0) (t ⟨1, by omega⟩) →
        ¬ G.Adj (t ((0 : Fin (k+1)).rev)) (t ((⟨1, by omega⟩ : Fin (k+1)).rev)) →
          ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
            (List.ofFn (fun i => t i)).Sublist p.support

theorem main : H1 → H2 → H3 → H4 →
    ∀ (k n : ℕ), 0 < k →
      ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
        ∀ terminals : Fin (k + 1) ↪ Fin n,
          ∃ (a b : Fin n) (walk : G.Walk a b),
            walk.IsTrail ∧
              (List.ofFn (fun i : Fin (k + 1) => terminals i)).Sublist walk.support := by
  intro h1 h2 h3 h4 k n hk G hc t
  by_cases hn : n ≤ k+2
  · exact TrailOrdering.small_order k n hk hn G hc t
  by_cases heven : k % 2 = 0
  · exact h1 k n hk heven (by omega) G hc t
  cases k with
  | zero => omega
  | succ k =>
    by_cases hz : k = 0
    · subst k
      exact TrailOrdering.base_one n G hc t
    have hprev : ∀ F : SimpleGraph (Fin n), F.IsEdgeConnected k →
      ∀ u : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : F.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => u i)).Sublist p.support := by
      intro F hf u
      exact h1 k n (by omega) (by omega) (by omega) F hf u
    by_cases hf : G.Adj (t 0) (t (Fin.succ 0))
    · exact TrailOrdering.successor_front k n (by omega) hprev G hc t hf
    by_cases hb : G.Adj (t ((0 : Fin (k+2)).rev)) (t ((Fin.succ 0).rev))
    · exact TrailOrdering.successor_back k n (by omega) hprev G hc t hb
    by_cases hthree : k = 2
    · subst k
      exact h2 n (by omega) G hc t hf hb
    by_cases hfive : k = 4
    · subst k
      exact h3 n (by omega) G hc t hf hb
    exact h4 (k+1) n (by omega) (by omega) (by omega) G hc t hf hb

end OMA.R_mo_26890_R1

#print axioms TrailOrdering.small_order
#print axioms TrailOrdering.successor_front
#print axioms TrailOrdering.successor_back
#print axioms TrailOrdering.base_one
#print axioms OMA.R_mo_26890_R1.main


namespace TrailOrdering.Dense

open SimpleGraph

/-- Consecutive terminals have a shared outneighbor different from the last
intermediate vertex used. Asymmetry makes each edge's source unambiguous. -/
theorem routed {V : Type*} (G : SimpleGraph V) (A : V → V → Prop)
    (edge : ∀ x y, A x y → G.Adj x y)
    (asym : ∀ x y, A x y → ¬ A y x) (rest : List V) :
    ∀ a prev, (a :: rest).Nodup →
      (a :: rest).IsChain (fun x y => ∀ old, ∃ h, h ≠ old ∧ A x h ∧ A y h) →
      ∃ (z : V) (w : G.Walk a z), w.IsTrail ∧ (a :: rest).Sublist w.support ∧
        ∀ x y, A x y → s(x,y) ∈ w.edges →
          x ∈ a :: rest ∧ (x = a → y ≠ prev) := by
  induction rest with
  | nil =>
    intro a prev _ _
    exact ⟨a, .nil, by simp, by simp, by simp⟩
  | cons b rest ih =>
    intro a prev hn chain
    have ha := (List.nodup_cons.mp hn).1
    have hab : a ≠ b := fun h => ha (by simp [h])
    obtain ⟨c, hprev, hac, hbc⟩ := chain.rel prev
    obtain ⟨z,w,ht,hs,hw⟩ := ih b c (List.nodup_cons.mp hn).2 chain.of_cons
    have freshA : s(a,c) ∉ w.edges := fun he => ha (hw a c hac he).1
    have freshB : s(c,b) ∉ w.edges := by
      intro he
      exact (hw b c hbc (Sym2.eq_swap ▸ he)).2 rfl rfl
    have step := (edge b c hbc).symm
    have fresh : s(a,c) ∉ (Walk.cons step w).edges := by
      simp [hab, freshA]
      exact fun h h' => hab (h.trans h')
    refine ⟨z, .cons (edge _ _ hac) (.cons step w),
      (ht.cons step freshB).cons _ fresh, (hs.cons c).cons_cons a, ?_⟩
    intro x y hxy he
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨by simp, fun _ => hprev⟩
      · exact False.elim (asym _ _ hac hxy)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact False.elim (asym _ _ hbc hxy)
      · exact ⟨by simp, fun h => False.elim (hab h.symm)⟩
    · have hx := (hw x y hxy he).1
      exact ⟨List.mem_cons_of_mem _ hx, fun h => False.elim (ha (h ▸ hx))⟩

/-- In circular label order, move forward by strictly less than half a turn. -/
def forward (n a b : ℕ) : Prop :=
  (a < b ∧ 2*b < 2*a+n) ∨ (b < a ∧ n+2*b < 2*a)

theorem forward_asymm {n a b : ℕ} (h : forward n a b) : ¬ forward n b a := by
  unfold forward at *
  omega

/-- Wrap the offset j+2 into the circle of n labels. -/
def window {n : ℕ} (a : Fin n) (j : Fin ((n-1)/2-1)) : Fin n :=
  ⟨if a.val+j.val+2 < n then a.val+j.val+2 else a.val+j.val+2-n, by
    have := j.isLt
    have := a.isLt
    split <;> omega⟩

theorem window_inj {n : ℕ} (a : Fin n) : Function.Injective (window a) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [window] at he
  have := i.isLt
  have := j.isLt
  apply Fin.ext
  split at he <;> split at he <;> omega

theorem window_forward {n : ℕ} (a b : Fin n) (hb : b.val = a.val+1)
    (j : Fin ((n-1)/2-1)) :
    forward n a.val (window a j).val ∧ forward n b.val (window a j).val := by
  have := j.isLt
  have := a.isLt
  have := b.isLt
  simp only [forward,window]
  split <;> omega

/-- A uniform order bound for every sequence of distinct terminals. -/
theorem dense_order (k n : ℕ) (hk : 0 < k) (bound : 3*n + 3 ≤ 4*k)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected k)
    (t : Fin (k+1) ↪ Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  classical
  have hkn : k+1 ≤ n := by simpa using Fintype.card_le_of_injective t t.injective
  let inc (i : Fin (k+1)) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  have hi : Function.Injective inc := fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair inc t hi t.injective
  let A (x y : Fin n) := G.Adj x y ∧ forward n (σ.symm x).val (σ.symm y).val
  let L := List.ofFn (fun i => t i)
  let R (x y : Fin n) := ∀ old : Fin n, ∃ h, h ≠ old ∧ A x h ∧ A y h
  have deg (x : Fin n) : k ≤ G.degree x := by
    let y : Fin n := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
    apply (hc x y).le_degree
    intro h
    have h' := congrArg Fin.val h
    simp only [y] at h'
    split at h' <;> omega
  have bad (x : Fin n) : (Gᶜ.neighborFinset x).card ≤ n-1-k := by
    rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin]
    have := deg x
    omega
  have chain : L.IsChain R := by
    rw [List.isChain_iff_getElem]
    intro i hlen
    have hh : i+1 < k+1 := by simpa [L] using hlen
    let u : Fin (k+1) := ⟨i, by omega⟩
    let v : Fin (k+1) := ⟨i+1, hh⟩
    change R (L[i]) (L[i+1])
    simp only [L, List.getElem_ofFn]
    change R (t u) (t v)
    intro old
    let f := fun j => σ (window (inc u) j)
    let W := Finset.univ.image f
    have size : W.card = (n-1)/2-1 := by
      have hf : Function.Injective f := σ.injective.comp (window_inj (inc u))
      unfold W
      rw [Finset.card_image_of_injective _ hf]
      simp
    let B := insert old (Gᶜ.neighborFinset (t u) ∪ Gᶜ.neighborFinset (t v))
    have small : B.card < W.card := by
      have h₁ := Finset.card_insert_le old (Gᶜ.neighborFinset (t u) ∪ Gᶜ.neighborFinset (t v))
      have h₂ := Finset.card_union_le (Gᶜ.neighborFinset (t u)) (Gᶜ.neighborFinset (t v))
      have := bad (t u)
      have := bad (t v)
      unfold B
      rw [size]
      omega
    obtain ⟨c, hwin, hcgood⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hwin
    have hfw := window_forward (inc u) (inc v) rfl j
    have hpos (i : Fin (k+1)) : σ.symm (t i) = inc i := by rw [← hσ]; simp
    have fu : forward n (σ.symm (t u)).val (σ.symm (f j)).val := by
      simpa [hpos, f] using hfw.1
    have fv : forward n (σ.symm (t v)).val (σ.symm (f j)).val := by
      simpa [hpos, f] using hfw.2
    have hhne (x y : Fin n) (h : forward n (σ.symm x).val (σ.symm y).val) : x ≠ y := by
      intro he
      subst y
      exact forward_asymm h h
    have hout : f j ≠ old ∧ (f j ∉ Gᶜ.neighborFinset (t u) ∧ f j ∉ Gᶜ.neighborFinset (t v)) := by
      simpa [B] using hcgood
    refine ⟨f j, hout.1, ⟨?_,fu⟩, ⟨?_,fv⟩⟩
    · by_contra h
      exact hout.2.1 ((Gᶜ.mem_neighborFinset _ _).mpr
        ((G.compl_adj _ _).mpr ⟨hhne _ _ fu, h⟩))
    · by_contra h
      exact hout.2.2 ((Gᶜ.mem_neighborFinset _ _).mpr
        ((G.compl_adj _ _).mpr ⟨hhne _ _ fv, h⟩))
  have hn : L.Nodup := List.nodup_ofFn.mpr t.injective
  have hlen : L.length = k+1 := List.length_ofFn
  cases he : L with
  | nil => simp [he] at hlen
  | cons a rest =>
    obtain ⟨b,p,ht,hs,_⟩ := routed G A (fun _ _ h => h.1)
      (fun _ _ h h' => forward_asymm h.2 h'.2) rest a a (he ▸ hn) (he ▸ chain)
    refine ⟨a,b,p,ht,?_⟩
    change L.Sublist p.support
    rwa [he]

#print axioms dense_order
end TrailOrdering.Dense


namespace TrailOrdering.Template
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Plan (V : Type*) := List (V × List V)

def options (a b : V) (hs : List V) : List (Sym2 V) :=
  s(a,b) :: hs.flatMap (fun c => [s(a,c),s(c,b)])

def supply (a : V) : Plan V → List (Sym2 V)
  | [] => []
  | (b,hs) :: r => options a b hs ++ supply b r

def known (M : Finset (Sym2 V)) (a : V) := Finset.univ.filter (fun b => s(a,b) ∈ M)

def admissible (d : ℕ) (M P : Finset (Sym2 V)) (a : V) (plan : Plan V) : Bool :=
  match plan with
  | [] => true
  | (b,hs)::r =>
    let U := hs.toFinset
    decide (a ≠ b ∧ s(a,b) ∈ P ∧ (s(a,b) ∉ M ∨
      (a ∉ U ∧ b ∉ U ∧
      d - ((known M a) \ U).card + (d - ((known M b) \ U).card) < U.card))) &&
      admissible d M P b r

theorem realize (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (deg : ∀ x, (Gᶜ.neighborFinset x).card ≤ d)
    (P : Finset (Sym2 V)) (M : Finset (Sym2 V))
    (missing : M = P.filter (· ∈ Gᶜ.edgeSet)) (plan : Plan V) :
    ∀ a, (supply a plan).Nodup → admissible d M P a plan = true →
      ∃ (z : V) (w : G.Walk a z), w.IsTrail ∧ (a :: plan.map Prod.fst).Sublist w.support ∧
        ∀ e ∈ w.edges, e ∈ supply a plan := by
  induction plan with
  | nil => intro a _ _; exact ⟨a,.nil,by simp,by simp,by simp⟩
  | cons item rest ih =>
    obtain ⟨b,hs⟩ := item
    intro a hnod hok
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hab, hp, hlocal⟩, hrest⟩ := hok
    obtain ⟨_,hr,dis⟩ := List.nodup_append'.mp hnod
    obtain ⟨z,w,ht,hsup,hw⟩ := ih b hr hrest
    have fresh (e) (he : e ∈ options a b hs) : e ∉ w.edges :=
      fun hm => List.disjoint_left.mp dis he (hw e hm)
    have tailmem (e) (he : e ∈ w.edges) : e ∈ supply a ((b,hs)::rest) :=
      List.mem_append_right _ (hw e he)
    have headmem (e) (he : e ∈ options a b hs) : e ∈ supply a ((b,hs)::rest) :=
      List.mem_append_left _ he
    rcases hlocal with h | ⟨ha,hb,hsize⟩
    · have ag : G.Adj a b := by
        by_contra h'
        apply h
        rw [missing,Finset.mem_filter]
        exact ⟨hp, (G.compl_adj _ _).mpr ⟨hab,h'⟩⟩
      have he : s(a,b) ∈ options a b hs := by simp [options]
      refine ⟨z,.cons ag w,ht.cons _ (fresh _ he),hsup.cons_cons a,?_⟩
      intro e hm
      rcases List.mem_cons.mp hm with rfl | h'
      · exact headmem _ he
      · exact tailmem _ h'
    · let U := hs.toFinset
      let bad (x : V) := Gᶜ.neighborFinset x \ (known M x \ U)
      have small (x : V) : (bad x).card ≤ d - (known M x \ U).card := by
        have sub : known M x \ U ⊆ Gᶜ.neighborFinset x := by
          intro y hy
          have hym := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
          rw [missing,Finset.mem_filter] at hym
          exact (Gᶜ.mem_neighborFinset _ _).mpr hym.2
        have := Finset.card_sdiff_add_card_eq_card sub
        have := deg x
        unfold bad
        omega
      have size : (bad a ∪ bad b).card < U.card := by
        have := Finset.card_union_le (bad a) (bad b)
        have := small a
        have := small b
        change d - (known M a \ U).card + (d - (known M b \ U).card) < U.card at hsize
        omega
      obtain ⟨c,hc,hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card size
      have adj (x : V) (hx : x ∉ U) (hgood' : c ∉ bad x) : G.Adj x c := by
        by_contra h
        apply hgood'
        apply Finset.mem_sdiff.mpr
        refine ⟨(Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨?_,h⟩),?_⟩
        · exact fun he => hx (he ▸ hc)
        · exact fun he => (Finset.mem_sdiff.mp he).2 hc
      have ac := adj a ha (fun h => hgood (Finset.mem_union_left _ h))
      have cb := (adj b hb (fun h => hgood (Finset.mem_union_right _ h))).symm
      have hc' : c ∈ hs := List.mem_toFinset.mp hc
      have ec : s(a,c) ∈ options a b hs := by
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨c,hc',by simp⟩
      have ed : s(c,b) ∈ options a b hs := by
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨c,hc',by simp⟩
      have fr : s(a,c) ∉ (Walk.cons cb w).edges := by
        simp [hab,fresh _ ec, ac.ne]
      refine ⟨z,.cons ac (.cons cb w),(ht.cons _ (fresh _ ed)).cons _ fr,
        (hsup.cons c).cons_cons a,?_⟩
      intro e hm
      simp only [Walk.edges_cons,List.mem_cons] at hm
      rcases hm with rfl | rfl | h
      · exact headmem _ ec
      · exact headmem _ ed
      · exact tailmem _ h
end TrailOrdering.Template


namespace TrailOrdering.SevenTen
open SimpleGraph TrailOrdering.Template
abbrev V := Fin 10

def direct : Finset (Sym2 V) := {s(0,1),s(1,2),s(2,3),s(3,4),s(4,5),s(5,6),s(6,7)}

def target : List V := [1,2,3,4,5,6,7]

-- Each row records the absent consecutive edges and the lists of alternative
-- intermediate vertices. Every entry is independently checked below.
def casesTable : List (Finset (Sym2 V) × Plan V) := [ 
  (∅, [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]),
  ({s(0,1)}, [(1,[8,3,5]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]),
  ({s(1,2)}, [(1,[]),(2,[4,6,9]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]),
  ({s(0,1),s(1,2)}, [(1,[3,7]),(2,[9,8]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]),
  ({s(2,3)}, [(1,[]),(2,[]),(3,[7,0,9]),(4,[]),(5,[]),(6,[]),(7,[])]),
  ({s(0,1),s(2,3)}, [(1,[8,7,4]),(2,[]),(3,[7,0,6]),(4,[]),(5,[]),(6,[]),(7,[])]),
  ({s(1,2),s(2,3)}, [(1,[]),(2,[6,4]),(3,[9,7]),(4,[]),(5,[]),(6,[]),(7,[])]),
  ({s(0,1),s(1,2),s(2,3)}, [(1,[9,3]),(2,[4]),(3,[9,7]),(4,[]),(5,[]),(6,[]),(7,[])]),
  ({s(3,4)}, [(1,[]),(2,[]),(3,[]),(4,[6,1,7]),(5,[]),(6,[]),(7,[])]),
  ({s(0,1),s(3,4)}, [(1,[7,4,6]),(2,[]),(3,[]),(4,[6,7,9]),(5,[]),(6,[]),(7,[])]),
  ({s(1,2),s(3,4)}, [(1,[]),(2,[8,5,7]),(3,[]),(4,[6,7,1]),(5,[]),(6,[]),(7,[])]),
  ({s(0,1),s(1,2),s(3,4)}, [(1,[9,7]),(2,[6,5]),(3,[]),(4,[9,8,6]),(5,[]),(6,[]),(7,[])]),
  ({s(2,3),s(3,4)}, [(1,[]),(2,[]),(3,[9,7]),(4,[6,8]),(5,[]),(6,[]),(7,[])]),
  ({s(0,1),s(2,3),s(3,4)}, [(1,[8,5,7]),(2,[]),(3,[9,8]),(4,[1,0]),(5,[]),(6,[]),(7,[])]),
  ({s(1,2),s(2,3),s(3,4)}, [(1,[]),(2,[9,8]),(3,[5]),(4,[7,9]),(5,[]),(6,[]),(7,[])]),
  ({s(0,1),s(1,2),s(2,3),s(3,4)}, [(1,[9,7]),(2,[8]),(3,[9]),(4,[0,6]),(5,[]),(6,[]),(7,[])]),
  ({s(4,5)}, [(1,[]),(2,[]),(3,[]),(4,[]),(5,[9,8,1]),(6,[]),(7,[])]),
  ({s(0,1),s(4,5)}, [(1,[6,3,7]),(2,[]),(3,[]),(4,[]),(5,[1,2,0]),(6,[]),(7,[])]),
  ({s(1,2),s(4,5)}, [(1,[]),(2,[9,6,7]),(3,[]),(4,[]),(5,[0,8,1]),(6,[]),(7,[])]),
  ({s(0,1),s(1,2),s(4,5)}, [(1,[5,7]),(2,[6,8]),(3,[]),(4,[]),(5,[8,2,9]),(6,[]),(7,[])]),
  ({s(2,3),s(4,5)}, [(1,[]),(2,[]),(3,[8,7,6]),(4,[]),(5,[8,1,7]),(6,[]),(7,[])]),
  ({s(0,1),s(2,3),s(4,5)}, [(1,[9,6,3]),(2,[]),(3,[7,8,5]),(4,[]),(5,[1,9,8]),(6,[]),(7,[])]),
  ({s(1,2),s(2,3),s(4,5)}, [(1,[]),(2,[9,8]),(3,[7,5]),(4,[]),(5,[1,8,7]),(6,[]),(7,[])]),
  ({s(0,1),s(1,2),s(2,3),s(4,5)}, [(1,[7,8]),(2,[6]),(3,[9,5]),(4,[]),(5,[7,8,0]),(6,[]),(7,[])]),
  ({s(3,4),s(4,5)}, [(1,[]),(2,[]),(3,[]),(4,[6,0]),(5,[9,2]),(6,[]),(7,[])]),
  ({s(0,1),s(3,4),s(4,5)}, [(1,[6,9,7]),(2,[]),(3,[]),(4,[0,8]),(5,[7,2]),(6,[]),(7,[])]),
  ({s(1,2),s(3,4),s(4,5)}, [(1,[]),(2,[9,5,7]),(3,[]),(4,[7,1]),(5,[9,0]),(6,[]),(7,[])]),
  ({s(0,1),s(1,2),s(3,4),s(4,5)}, [(1,[3,7]),(2,[8,6]),(3,[]),(4,[8,6]),(5,[2,1]),(6,[]),(7,[])]),
  ({s(2,3),s(3,4),s(4,5)}, [(1,[]),(2,[]),(3,[7,9]),(4,[1]),(5,[0,2]),(6,[]),(7,[])]),
  ({s(0,1),s(2,3),s(3,4),s(4,5)}, [(1,[7,8,6]),(2,[]),(3,[5,0]),(4,[6]),(5,[8,1]),(6,[]),(7,[])]),
  ({s(1,2),s(2,3),s(3,4),s(4,5)}, [(1,[]),(2,[8,6]),(3,[7]),(4,[1]),(5,[9,2]),(6,[]),(7,[])]),
  ({s(0,1),s(1,2),s(2,3),s(3,4),s(4,5)}, [(1,[7,8]),(2,[9]),(3,[0]),(4,[1]),(5,[7,0]),(6,[]),(7,[])]),
  ({s(5,6)}, [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[1,9,2]),(7,[])]),
  ({s(0,1),s(5,6)}, [(1,[4,7,3]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[8,1,2]),(7,[])]),
  ({s(1,2),s(5,6)}, [(1,[]),(2,[6,4,8]),(3,[]),(4,[]),(5,[]),(6,[8,0,9]),(7,[])]),
  ({s(0,1),s(1,2),s(5,6)}, [(1,[9,4]),(2,[8,5]),(3,[]),(4,[]),(5,[]),(6,[0,9,8]),(7,[])]),
  ({s(2,3),s(5,6)}, [(1,[]),(2,[]),(3,[9,7,0]),(4,[]),(5,[]),(6,[0,8,2]),(7,[])]),
  ({s(0,1),s(2,3),s(5,6)}, [(1,[8,7,9]),(2,[]),(3,[5,7,6]),(4,[]),(5,[]),(6,[1,8,9]),(7,[])]),
  ({s(1,2),s(2,3),s(5,6)}, [(1,[]),(2,[8,9]),(3,[0,7]),(4,[]),(5,[]),(6,[8,1,3]),(7,[])]),
  ({s(0,1),s(1,2),s(2,3),s(5,6)}, [(1,[7,9]),(2,[6]),(3,[9,0]),(4,[]),(5,[]),(6,[3,8,9]),(7,[])]),
  ({s(3,4),s(5,6)}, [(1,[]),(2,[]),(3,[]),(4,[1,9,7]),(5,[]),(6,[9,8,2]),(7,[])]),
  ({s(0,1),s(3,4),s(5,6)}, [(1,[9,5,8]),(2,[]),(3,[]),(4,[7,0,1]),(5,[]),(6,[3,8,9]),(7,[])]),
  ({s(1,2),s(3,4),s(5,6)}, [(1,[]),(2,[8,9,4]),(3,[]),(4,[8,9,0]),(5,[]),(6,[8,2,9]),(7,[])]),
  ({s(0,1),s(1,2),s(3,4),s(5,6)}, [(1,[7,8]),(2,[4,9]),(3,[]),(4,[7,9,8]),(5,[]),(6,[8,1,2]),(7,[])]),
  ({s(2,3),s(3,4),s(5,6)}, [(1,[]),(2,[]),(3,[9,0]),(4,[7,8]),(5,[]),(6,[8,2,3]),(7,[])]),
  ({s(0,1),s(2,3),s(3,4),s(5,6)}, [(1,[7,6,8]),(2,[]),(3,[0,8]),(4,[7,9]),(5,[]),(6,[2,8,9]),(7,[])]),
  ({s(1,2),s(2,3),s(3,4),s(5,6)}, [(1,[]),(2,[7,6]),(3,[9]),(4,[8,1]),(5,[]),(6,[3,8,0]),(7,[])]),
  ({s(0,1),s(1,2),s(2,3),s(3,4),s(5,6)}, [(1,[9,3]),(2,[8]),(3,[9]),(4,[7,6]),(5,[]),(6,[9,0,1]),(7,[])]),
  ({s(4,5),s(5,6)}, [(1,[]),(2,[]),(3,[]),(4,[]),(5,[2,7]),(6,[8,3]),(7,[])]),
  ({s(0,1),s(4,5),s(5,6)}, [(1,[7,5,6]),(2,[]),(3,[]),(4,[]),(5,[9,7]),(6,[3,2]),(7,[])]),
  ({s(1,2),s(4,5),s(5,6)}, [(1,[]),(2,[7,6,8]),(3,[]),(4,[]),(5,[8,2]),(6,[3,9]),(7,[])]),
  ({s(0,1),s(1,2),s(4,5),s(5,6)}, [(1,[3,9]),(2,[4,8]),(3,[]),(4,[]),(5,[9,7]),(6,[0,1]),(7,[])]),
  ({s(2,3),s(4,5),s(5,6)}, [(1,[]),(2,[]),(3,[8,7,5]),(4,[]),(5,[1,7]),(6,[0,8]),(7,[])]),
  ({s(0,1),s(2,3),s(4,5),s(5,6)}, [(1,[9,8,7]),(2,[]),(3,[8,6,7]),(4,[]),(5,[1,7]),(6,[0,8]),(7,[])]),
  ({s(1,2),s(2,3),s(4,5),s(5,6)}, [(1,[]),(2,[9,4]),(3,[8,5]),(4,[]),(5,[7,8]),(6,[0,9]),(7,[])]),
  ({s(0,1),s(1,2),s(2,3),s(4,5),s(5,6)}, [(1,[8,4]),(2,[5]),(3,[9,7]),(4,[]),(5,[9,7]),(6,[3,8]),(7,[])]),
  ({s(3,4),s(4,5),s(5,6)}, [(1,[]),(2,[]),(3,[]),(4,[9,8]),(5,[0]),(6,[9,8]),(7,[])]),
  ({s(0,1),s(3,4),s(4,5),s(5,6)}, [(1,[4,7,9]),(2,[]),(3,[]),(4,[7,8]),(5,[9]),(6,[8,0]),(7,[])]),
  ({s(1,2),s(3,4),s(4,5),s(5,6)}, [(1,[]),(2,[4,9,6]),(3,[]),(4,[7,0]),(5,[9]),(6,[8,0]),(7,[])]),
  ({s(0,1),s(1,2),s(3,4),s(4,5),s(5,6)}, [(1,[8,5]),(2,[6,9]),(3,[]),(4,[1,7]),(5,[2]),(6,[9,8]),(7,[])]),
  ({s(2,3),s(3,4),s(4,5),s(5,6)}, [(1,[]),(2,[]),(3,[8,9]),(4,[7]),(5,[9]),(6,[2,3]),(7,[])]),
  ({s(0,1),s(2,3),s(3,4),s(4,5),s(5,6)}, [(1,[7,6,5]),(2,[]),(3,[9,8]),(4,[1]),(5,[7]),(6,[8,3]),(7,[])]),
  ({s(1,2),s(2,3),s(3,4),s(4,5),s(5,6)}, [(1,[]),(2,[7,4]),(3,[9]),(4,[8]),(5,[0]),(6,[1,9]),(7,[])]),
  ({s(0,1),s(1,2),s(2,3),s(3,4),s(4,5),s(5,6)}, [(1,[4,3]),(2,[6]),(3,[5]),(4,[7]),(5,[9]),(6,[0,8]),(7,[])]),
  ({s(6,7)}, [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[2,4,3])]),
  ({s(0,1),s(6,7)}, [(1,[3,4,5]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[0,2,3])]),
  ({s(1,2),s(6,7)}, [(1,[]),(2,[5,8,9]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[2,9,0])]),
  ({s(0,1),s(1,2),s(6,7)}, [(1,[9,3]),(2,[6,4]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[3,4,9])]),
  ({s(2,3),s(6,7)}, [(1,[]),(2,[]),(3,[9,0,8]),(4,[]),(5,[]),(6,[]),(7,[3,9,4])]),
  ({s(0,1),s(2,3),s(6,7)}, [(1,[4,5,9]),(2,[]),(3,[0,7,5]),(4,[]),(5,[]),(6,[]),(7,[8,4,1])]),
  ({s(1,2),s(2,3),s(6,7)}, [(1,[]),(2,[7,4]),(3,[9,8]),(4,[]),(5,[]),(6,[]),(7,[3,4,9])]),
  ({s(0,1),s(1,2),s(2,3),s(6,7)}, [(1,[4,9]),(2,[5]),(3,[9,7]),(4,[]),(5,[]),(6,[]),(7,[9,0,8])]),
  ({s(3,4),s(6,7)}, [(1,[]),(2,[]),(3,[]),(4,[9,7,1]),(5,[]),(6,[]),(7,[1,8,0])]),
  ({s(0,1),s(3,4),s(6,7)}, [(1,[5,8,3]),(2,[]),(3,[]),(4,[6,7,9]),(5,[]),(6,[]),(7,[0,9,2])]),
  ({s(1,2),s(3,4),s(6,7)}, [(1,[]),(2,[5,8,9]),(3,[]),(4,[7,8,9]),(5,[]),(6,[]),(7,[1,8,9])]),
  ({s(0,1),s(1,2),s(3,4),s(6,7)}, [(1,[6,7]),(2,[9,8]),(3,[]),(4,[0,9,1]),(5,[]),(6,[]),(7,[9,3,2])]),
  ({s(2,3),s(3,4),s(6,7)}, [(1,[]),(2,[]),(3,[6,7]),(4,[0,9]),(5,[]),(6,[]),(7,[9,4,1])]),
  ({s(0,1),s(2,3),s(3,4),s(6,7)}, [(1,[9,8,5]),(2,[]),(3,[6,9]),(4,[7,0]),(5,[]),(6,[]),(7,[1,8,9])]),
  ({s(1,2),s(2,3),s(3,4),s(6,7)}, [(1,[]),(2,[6,8]),(3,[5]),(4,[8,9]),(5,[]),(6,[]),(7,[4,8,3])]),
  ({s(0,1),s(1,2),s(2,3),s(3,4),s(6,7)}, [(1,[9,3]),(2,[6]),(3,[7]),(4,[6,9]),(5,[]),(6,[]),(7,[0,8,9])]),
  ({s(4,5),s(6,7)}, [(1,[]),(2,[]),(3,[]),(4,[]),(5,[7,8,1]),(6,[]),(7,[9,0,3])]),
  ({s(0,1),s(4,5),s(6,7)}, [(1,[6,8,7]),(2,[]),(3,[]),(4,[]),(5,[1,2,0]),(6,[]),(7,[4,3,8])]),
  ({s(1,2),s(4,5),s(6,7)}, [(1,[]),(2,[5,8,9]),(3,[]),(4,[]),(5,[9,0,8]),(6,[]),(7,[3,1,9])]),
  ({s(0,1),s(1,2),s(4,5),s(6,7)}, [(1,[9,6]),(2,[4,5]),(3,[]),(4,[]),(5,[0,9,7]),(6,[]),(7,[9,8,3])]),
  ({s(2,3),s(4,5),s(6,7)}, [(1,[]),(2,[]),(3,[6,7,5]),(4,[]),(5,[7,0,1]),(6,[]),(7,[9,8,0])]),
  ({s(0,1),s(2,3),s(4,5),s(6,7)}, [(1,[4,3,5]),(2,[]),(3,[8,6,9]),(4,[]),(5,[7,8,2]),(6,[]),(7,[8,9,1])]),
  ({s(1,2),s(2,3),s(4,5),s(6,7)}, [(1,[]),(2,[7,6]),(3,[5,9]),(4,[]),(5,[7,9,8]),(6,[]),(7,[8,3,9])]),
  ({s(0,1),s(1,2),s(2,3),s(4,5),s(6,7)}, [(1,[5,4]),(2,[8]),(3,[6,0]),(4,[]),(5,[7,9,2]),(6,[]),(7,[9,0,8])]),
  ({s(3,4),s(4,5),s(6,7)}, [(1,[]),(2,[]),(3,[]),(4,[1,8]),(5,[0,9]),(6,[]),(7,[4,8,0])]),
  ({s(0,1),s(3,4),s(4,5),s(6,7)}, [(1,[4,5,9]),(2,[]),(3,[]),(4,[8,9]),(5,[7,2]),(6,[]),(7,[3,2,0])]),
  ({s(1,2),s(3,4),s(4,5),s(6,7)}, [(1,[]),(2,[9,7,6]),(3,[]),(4,[8,1]),(5,[9,2]),(6,[]),(7,[4,0,9])]),
  ({s(0,1),s(1,2),s(3,4),s(4,5),s(6,7)}, [(1,[9,5]),(2,[6,8]),(3,[]),(4,[8,1]),(5,[7,9]),(6,[]),(7,[3,8,9])]),
  ({s(2,3),s(3,4),s(4,5),s(6,7)}, [(1,[]),(2,[]),(3,[7,5]),(4,[8]),(5,[1,0]),(6,[]),(7,[0,1,4])]),
  ({s(0,1),s(2,3),s(3,4),s(4,5),s(6,7)}, [(1,[6,8,7]),(2,[]),(3,[8,5]),(4,[0]),(5,[1,8]),(6,[]),(7,[3,8,2])]),
  ({s(1,2),s(2,3),s(3,4),s(4,5),s(6,7)}, [(1,[]),(2,[6,7]),(3,[8]),(4,[9]),(5,[2,8]),(6,[]),(7,[4,3,9])]),
  ({s(0,1),s(1,2),s(2,3),s(3,4),s(4,5),s(6,7)}, [(1,[5,9]),(2,[8]),(3,[9]),(4,[8]),(5,[7,9]),(6,[]),(7,[1,8,2])]),
  ({s(5,6),s(6,7)}, [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[0,1]),(7,[2,4])]),
  ({s(0,1),s(5,6),s(6,7)}, [(1,[4,8,3]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[8,2]),(7,[4,9])]),
  ({s(1,2),s(5,6),s(6,7)}, [(1,[]),(2,[9,6,5]),(3,[]),(4,[]),(5,[]),(6,[9,0]),(7,[4,8])]),
  ({s(0,1),s(1,2),s(5,6),s(6,7)}, [(1,[3,6]),(2,[8,4]),(3,[]),(4,[]),(5,[]),(6,[9,3]),(7,[8,2])]),
  ({s(2,3),s(5,6),s(6,7)}, [(1,[]),(2,[]),(3,[5,8,9]),(4,[]),(5,[]),(6,[9,0]),(7,[3,4])]),
  ({s(0,1),s(2,3),s(5,6),s(6,7)}, [(1,[4,5,8]),(2,[]),(3,[7,8,9]),(4,[]),(5,[]),(6,[3,8]),(7,[0,4])]),
  ({s(1,2),s(2,3),s(5,6),s(6,7)}, [(1,[]),(2,[7,8]),(3,[0,6]),(4,[]),(5,[]),(6,[1,9]),(7,[4,8])]),
  ({s(0,1),s(1,2),s(2,3),s(5,6),s(6,7)}, [(1,[8,7]),(2,[5]),(3,[0,8]),(4,[]),(5,[]),(6,[9,0]),(7,[3,4])]),
  ({s(3,4),s(5,6),s(6,7)}, [(1,[]),(2,[]),(3,[]),(4,[0,8,6]),(5,[]),(6,[1,2]),(7,[0,9])]),
  ({s(0,1),s(3,4),s(5,6),s(6,7)}, [(1,[8,3,9]),(2,[]),(3,[]),(4,[9,8,6]),(5,[]),(6,[2,0]),(7,[9,1])]),
  ({s(1,2),s(3,4),s(5,6),s(6,7)}, [(1,[]),(2,[9,4,8]),(3,[]),(4,[6,9,7]),(5,[]),(6,[0,8]),(7,[9,1])]),
  ({s(0,1),s(1,2),s(3,4),s(5,6),s(6,7)}, [(1,[9,7]),(2,[8,4]),(3,[]),(4,[6,0,9]),(5,[]),(6,[1,2]),(7,[8,9])]),
  ({s(2,3),s(3,4),s(5,6),s(6,7)}, [(1,[]),(2,[]),(3,[9,6]),(4,[8,0]),(5,[]),(6,[1,8]),(7,[4,9])]),
  ({s(0,1),s(2,3),s(3,4),s(5,6),s(6,7)}, [(1,[6,8,7]),(2,[]),(3,[9,5]),(4,[0,8]),(5,[]),(6,[9,8]),(7,[4,2])]),
  ({s(1,2),s(2,3),s(3,4),s(5,6),s(6,7)}, [(1,[]),(2,[7,4]),(3,[5]),(4,[9,8]),(5,[]),(6,[8,9]),(7,[0,3])]),
  ({s(0,1),s(1,2),s(2,3),s(3,4),s(5,6),s(6,7)}, [(1,[7,9]),(2,[4]),(3,[0]),(4,[6,7]),(5,[]),(6,[8,1]),(7,[9,2])]),
  ({s(4,5),s(5,6),s(6,7)}, [(1,[]),(2,[]),(3,[]),(4,[]),(5,[8,9]),(6,[0]),(7,[9,3])]),
  ({s(0,1),s(4,5),s(5,6),s(6,7)}, [(1,[7,9,6]),(2,[]),(3,[]),(4,[]),(5,[9,2]),(6,[3]),(7,[9,8])]),
  ({s(1,2),s(4,5),s(5,6),s(6,7)}, [(1,[]),(2,[5,7,4]),(3,[]),(4,[]),(5,[0,9]),(6,[8]),(7,[0,4])]),
  ({s(0,1),s(1,2),s(4,5),s(5,6),s(6,7)}, [(1,[6,8]),(2,[4,5]),(3,[]),(4,[]),(5,[0,8]),(6,[9]),(7,[3,2])]),
  ({s(2,3),s(4,5),s(5,6),s(6,7)}, [(1,[]),(2,[]),(3,[5,9,6]),(4,[]),(5,[7,8]),(6,[0]),(7,[9,1])]),
  ({s(0,1),s(2,3),s(4,5),s(5,6),s(6,7)}, [(1,[3,9,8]),(2,[]),(3,[7,5,8]),(4,[]),(5,[7,1]),(6,[8]),(7,[1,0])]),
  ({s(1,2),s(2,3),s(4,5),s(5,6),s(6,7)}, [(1,[]),(2,[9,5]),(3,[8,7]),(4,[]),(5,[7,9]),(6,[0]),(7,[1,8])]),
  ({s(0,1),s(1,2),s(2,3),s(4,5),s(5,6),s(6,7)}, [(1,[8,9]),(2,[5]),(3,[9,0]),(4,[]),(5,[0,7]),(6,[9]),(7,[3,2])]),
  ({s(3,4),s(4,5),s(5,6),s(6,7)}, [(1,[]),(2,[]),(3,[]),(4,[1,6]),(5,[9]),(6,[1]),(7,[0,2])]),
  ({s(0,1),s(3,4),s(4,5),s(5,6),s(6,7)}, [(1,[9,5,3]),(2,[]),(3,[]),(4,[7,9]),(5,[2]),(6,[3]),(7,[9,0])]),
  ({s(1,2),s(3,4),s(4,5),s(5,6),s(6,7)}, [(1,[]),(2,[9,4,5]),(3,[]),(4,[0,7]),(5,[8]),(6,[0]),(7,[8,2])]),
  ({s(0,1),s(1,2),s(3,4),s(4,5),s(5,6),s(6,7)}, [(1,[9,8]),(2,[6,7]),(3,[]),(4,[9,0]),(5,[1]),(6,[3]),(7,[9,4])]),
  ({s(2,3),s(3,4),s(4,5),s(5,6),s(6,7)}, [(1,[]),(2,[]),(3,[7,8]),(4,[6]),(5,[1]),(6,[8]),(7,[9,0])]),
  ({s(0,1),s(2,3),s(3,4),s(4,5),s(5,6),s(6,7)}, [(1,[9,8,4]),(2,[]),(3,[8,5]),(4,[9]),(5,[7]),(6,[9]),(7,[0,3])]),
  ({s(1,2),s(2,3),s(3,4),s(4,5),s(5,6),s(6,7)}, [(1,[]),(2,[9,7]),(3,[5]),(4,[0]),(5,[9]),(6,[0]),(7,[4,8])]),
  ({s(0,1),s(1,2),s(2,3),s(3,4),s(4,5),s(5,6),s(6,7)}, [(1,[4,3]),(2,[7]),(3,[6]),(4,[7]),(5,[2]),(6,[9]),(7,[0,8])])]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def works (row : Finset (Sym2 V) × Plan V) : Bool :=
  decide (row.2.map Prod.fst = target ∧ (supply 0 row.2).Nodup) &&
    admissible 2 row.1 direct 0 row.2

private theorem checked : casesTable.all works = true := by decide +kernel

private theorem covers : (casesTable.map Prod.fst).toFinset = direct.powerset := by decide +kernel

/-- Order seven for every graph of order ten, with an arbitrary embedding of
the eight designated terminals. -/
theorem seven_ten (G : SimpleGraph (Fin 10)) (hc : G.IsEdgeConnected 7)
    (t : Fin 8 ↪ Fin 10) :
    ∃ (a b : Fin 10) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support := by
  classical
  let inc (i : Fin 8) : Fin 10 := ⟨i.val, by have := i.isLt; omega⟩
  have hi : Function.Injective inc := fun _ _ h => Fin.ext (congrArg (fun x : Fin 10 => x.val) h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair inc t hi t.injective
  let H := G.comap σ
  let iso : H ≃g G := Iso.comap σ G
  have deg (x : V) : (Hᶜ.neighborFinset x).card ≤ 2 := by
    have h := hc.le_degree (u := σ x)
    have he := iso.degree_eq x
    change G.degree (σ x) = H.degree x at he
    rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin]
    omega
  let M := direct.filter (· ∈ Hᶜ.edgeSet)
  have hm : M ∈ (casesTable.map Prod.fst).toFinset := by
    rw [covers,Finset.mem_powerset]
    exact Finset.filter_subset _ _
  obtain ⟨⟨m,plan⟩,hr,hm'⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have h := List.all_eq_true.mp checked (m,plan) hr
  simp only [works, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨z,w,ht,hs,_⟩ := realize H 2 deg direct m hm' plan 0 h.1.2 h.2
  refine ⟨iso 0,iso z,w.map iso.toHom,ht.map iso.injective,?_⟩
  rw [Walk.support_map]
  rw [h.1.1] at hs
  have eqt : (List.ofFn t) = (0 :: target).map iso.toHom := by
    have tar : 0 :: target = List.ofFn inc := by decide
    rw [tar, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (hσ i).symm)
  rw [eqt]
  exact hs.map _
#print axioms seven_ten
end TrailOrdering.SevenTen


namespace TrailOrdering.Spare
open SimpleGraph TrailOrdering.Dense

/-- Direct transitions use a separate class of oriented edges. A detour
can consume two outgoing edges at an internal terminal, one for each of
its neighboring transitions. -/
theorem mixed {V : Type*} (G : SimpleGraph V) (O A : V → V → Prop)
    (edge : ∀ x y, O x y → G.Adj x y)
    (asym : ∀ x y, O x y → ¬ O y x) (sub : ∀ x y, A x y → O x y) (rest : List V) :
    ∀ a prev, (a :: rest).Nodup →
      (a :: rest).IsChain (fun x y => (O x y ∧ ¬A x y) ∨
        ∀ old, ∃ h, h ≠ old ∧ A x h ∧ A y h) →
      ∃ (z : V) (w : G.Walk a z), w.IsTrail ∧ (a :: rest).Sublist w.support ∧
        ∀ x y, O x y → s(x,y) ∈ w.edges →
          x ∈ a :: rest ∧ (x = a → A x y → y ≠ prev) := by
  induction rest with
  | nil =>
    intro a prev _ _
    exact ⟨a,.nil,by simp,by simp,by simp⟩
  | cons b rest ih =>
    intro a prev hn chain
    have ha := (List.nodup_cons.mp hn).1
    have hab : a ≠ b := fun h => ha (by simp [h])
    rcases chain.rel with ⟨ho, hna⟩ | choices
    · obtain ⟨z,w,ht,hs,hw⟩ := ih b b (List.nodup_cons.mp hn).2 chain.of_cons
      have fresh : s(a,b) ∉ w.edges := fun he => ha (hw a b ho he).1
      refine ⟨z,.cons (edge _ _ ho) w,ht.cons _ fresh,hs.cons_cons a,?_⟩
      intro x y hxy he
      rcases List.mem_cons.mp he with he | he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨by simp,fun _ h => (hna h).elim⟩
        · exact (asym _ _ ho hxy).elim
      · have hx := (hw x y hxy he).1
        exact ⟨List.mem_cons_of_mem _ hx,fun h => (ha (h ▸ hx)).elim⟩
    · obtain ⟨c,hprev,hac,hbc⟩ := choices prev
      have ac := sub _ _ hac
      have bc := sub _ _ hbc
      obtain ⟨z,w,ht,hs,hw⟩ := ih b c (List.nodup_cons.mp hn).2 chain.of_cons
      have freshA : s(a,c) ∉ w.edges := fun he => ha (hw a c ac he).1
      have freshB : s(c,b) ∉ w.edges := by
        intro he
        exact (hw b c bc (Sym2.eq_swap ▸ he)).2 rfl hbc rfl
      have step := (edge _ _ bc).symm
      have fresh : s(a,c) ∉ (Walk.cons step w).edges := by
        simp [hab,freshA,(edge _ _ ac).ne]
      refine ⟨z,.cons (edge _ _ ac) (.cons step w),(ht.cons _ freshB).cons _ fresh,
        (hs.cons c).cons_cons a,?_⟩
      intro x y hxy he
      simp only [Walk.edges_cons,List.mem_cons] at he
      rcases he with he | he | he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨by simp,fun _ _ => hprev⟩
        · exact (asym _ _ ac hxy).elim
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (asym _ _ bc hxy).elim
        · exact ⟨by simp,fun h => (hab h.symm).elim⟩
      · have hx := (hw x y hxy he).1
        exact ⟨List.mem_cons_of_mem _ hx,fun h => (ha (h ▸ hx)).elim⟩

def goes (k a b : ℕ) : Prop := a ≤ k ∧ (k < b ∨ (b ≤ k ∧ forward (k+1) a b))

def extra (k a b : ℕ) : Prop := goes k a b ∧ (k < b ∨ b ≠ a+1)

theorem goes_asymm {k a b} (h : goes k a b) : ¬goes k b a := by
  simp only [goes,forward] at *
  omega

/-- Offsets three to half the terminal circle, followed by all spare vertices. -/
def slot (k a j : ℕ) : ℕ :=
  if j < k/2-2 then
    if a+j+3 < k+1 then a+j+3 else a+j+3-(k+1)
  else k+1+j-(k/2-2)

theorem slot_lt {k n a j : ℕ} (ha : a ≤ k) (hn : k+1 ≤ n)
    (hj : j < k/2-2+(n-k-1)) : slot k a j < n := by
  unfold slot
  split <;> (repeat' split) <;> omega

theorem slot_inj {k a i j : ℕ} (ha : a ≤ k)
    (h : slot k a i = slot k a j) : i = j := by
  unfold slot at h
  split at h <;> split at h <;> (repeat' split at h) <;> omega

theorem slot_extra {k a : ℕ} (ha : a+1 ≤ k) (j : ℕ) :
    extra k a (slot k a j) ∧ extra k (a+1) (slot k a j) := by
  simp only [extra,goes,forward,slot]
  split <;> (repeat' split) <;> omega

/-- Every prescribed trail order is attainable under the stated density bound.
Spare vertices receive all incident edges from terminal vertices. -/
theorem spare_order (k n : ℕ) (hk : 2 ≤ k) (bound : 2*n+2 ≤ 3*k)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected k) (t : Fin (k+1) ↪ Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support := by
  classical
  have hkn : k+1 ≤ n := by simpa using Fintype.card_le_of_injective t t.injective
  let inc (i : Fin (k+1)) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  have hi : Function.Injective inc := fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair inc t hi t.injective
  let pos (x : Fin n) := (σ.symm x).val
  have hp (i : Fin (k+1)) : pos (t i) = i.val := by simp [pos, ← hσ, inc]
  let O (x y : Fin n) := G.Adj x y ∧ goes k (pos x) (pos y)
  let A (x y : Fin n) := G.Adj x y ∧ extra k (pos x) (pos y)
  let L := List.ofFn t
  have bad (x : Fin n) : (Gᶜ.neighborFinset x).card ≤ n-1-k := by
    let y : Fin n := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
    have hn : x ≠ y := by
      intro h
      have he := congrArg Fin.val h
      simp only [y] at he
      split at he <;> omega
    have := (hc x y).le_degree hn
    rw [card_neighborFinset_eq_degree,degree_compl,Fintype.card_fin]
    omega
  have chain : L.IsChain (fun x y => (O x y ∧ ¬A x y) ∨
        ∀ old, ∃ h, h ≠ old ∧ A x h ∧ A y h) := by
    rw [List.isChain_iff_getElem]
    intro i len
    have hh : i+1 < k+1 := by simpa [L] using len
    let u : Fin (k+1) := ⟨i,by omega⟩
    let v : Fin (k+1) := ⟨i+1,hh⟩
    simp only [L, List.getElem_ofFn]
    change (O (t u) (t v) ∧ ¬A (t u) (t v)) ∨ _
    by_cases g : G.Adj (t u) (t v)
    · left
      constructor
      · refine ⟨g,?_⟩
        simp only [hp,goes,forward,u,v]
        omega
      · rintro ⟨_,_,hx⟩
        simp only [hp,u,v] at hx
        omega
    right
    change ∀ old, ∃ h, h ≠ old ∧ A (t u) h ∧ A (t v) h
    intro old
    let f (j : Fin (k/2-2+(n-k-1))) := σ ⟨slot k i j.val,slot_lt (by omega) hkn j.isLt⟩
    let W := Finset.univ.image f
    have hpos (j) : pos (f j) = slot k i j.val := by simp [pos,f]
    have size : W.card = k/2-2+(n-k-1) := by
      have hinj : Function.Injective f := by
        intro j l h
        apply Fin.ext
        apply slot_inj (k := k) (a := i) (by omega)
        simpa only [← hpos] using congrArg pos h
      unfold W
      rw [Finset.card_image_of_injective _ hinj]
      simp
    let X := (Gᶜ.neighborFinset (t u)).erase (t v)
    let Y := (Gᶜ.neighborFinset (t v)).erase (t u)
    have huv : t u ≠ t v := fun he => by
      have := congrArg Fin.val (t.injective he)
      simp [u,v] at this
    have xu := (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨huv,g⟩)
    have yv := (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨huv.symm,fun h => g h.symm⟩)
    have hx := Finset.card_erase_add_one xu
    have hy := Finset.card_erase_add_one yv
    change X.card+1 = _ at hx
    change Y.card+1 = _ at hy
    have small : (insert old (X ∪ Y)).card < W.card := by
      have := bad (t u)
      have := bad (t v)
      have := Finset.card_union_le X Y
      have := Finset.card_insert_le old (X ∪ Y)
      rw [size]
      omega
    obtain ⟨c,hwin,hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hwin
    have e := slot_extra (a := i) (k := k) (by omega) j.val
    have eu : extra k (pos (t u)) (pos (f j)) := by simpa [hp,hpos,u] using e.1
    have ev : extra k (pos (t v)) (pos (f j)) := by simpa [hp,hpos,v] using e.2
    have ne (x) (h : extra k (pos x) (pos (f j))) : f j ≠ x := by
      rintro eq
      exact goes_asymm h.1 (eq ▸ h.1)
    have gu := ne _ eu
    have gv := ne _ ev
    have good : f j ≠ old ∧ f j ∉ X ∧ f j ∉ Y := by simpa using hgood
    refine ⟨f j,good.1,⟨?_,eu⟩,⟨?_,ev⟩⟩
    · by_contra h
      exact good.2.1 (Finset.mem_erase.mpr ⟨gv,(Gᶜ.mem_neighborFinset _ _).mpr
        ((G.compl_adj _ _).mpr ⟨gu.symm,h⟩)⟩)
    · by_contra h
      exact good.2.2 (Finset.mem_erase.mpr ⟨gu,(Gᶜ.mem_neighborFinset _ _).mpr
        ((G.compl_adj _ _).mpr ⟨gv.symm,h⟩)⟩)
  have hn : L.Nodup := List.nodup_ofFn.mpr t.injective
  have hl : L.length = k+1 := List.length_ofFn
  cases he : L with
  | nil => simp [he] at hl
  | cons a rest =>
    obtain ⟨b,p,ht,hs,_⟩ := mixed G O A (fun _ _ h => h.1)
      (fun _ _ h h' => goes_asymm h.2 h'.2) (fun _ _ h => ⟨h.1,h.2.1⟩)
      rest a a (he ▸ hn) (he ▸ chain)
    refine ⟨a,b,p,ht,?_⟩
    change L.Sublist p.support
    rwa [he]

#print axioms spare_order
end TrailOrdering.Spare


open SimpleGraph

namespace TrailOrdering

/-- All orders up to k+3, and the additional uniform density range,
for every parameter k at least seven. -/
theorem expanded (k n : ℕ) (hk : 7 ≤ k) (h : n ≤ k+3 ∨ 2*n+2 ≤ 3*k)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected k) (t : Fin (k+1) ↪ Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support := by
  by_cases dense : 2*n+2 ≤ 3*k
  · exact Spare.spare_order k n (by omega) dense G hc t
  by_cases small : n ≤ k+2
  · exact small_order k n (by omega) small G hc t
  have h₁ : k = 7 := by omega
  have h₂ : n = 10 := by omega
  subst k n
  exact SevenTen.seven_ten G hc t

end TrailOrdering

namespace TrailOrdering.Restricted

/-- A trail through one additional terminal also certifies the shorter order. -/
theorem dropExtra (k n : ℕ) (hn : k+1 < n) (G : SimpleGraph (Fin n))
    (larger : ∀ t : Fin (k+2) ↪ Fin n, ∃ (a b : Fin n) (w : G.Walk a b),
      w.IsTrail ∧ (List.ofFn t).Sublist w.support) (t : Fin (k+1) ↪ Fin n) :
    ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support := by
  classical
  have ns : ¬Function.Surjective t := by
    intro h
    have := Fintype.card_le_of_surjective t h
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨x,hx⟩ : ∃ x, x ∉ Set.range t := by simpa [Function.Surjective] using ns
  let t' : Fin (k+2) ↪ Fin n :=
    ⟨Fin.cons x t, Fin.cons_injective_of_injective hx t.injective⟩
  obtain ⟨a,b,w,ht,hs⟩ := larger t'
  have eq : List.ofFn t' = x :: List.ofFn t := by
    rw [List.ofFn_succ]
    simp [t']
  rw [eq] at hs
  exact ⟨a,b,w,ht,(List.sublist_cons_self _ _).trans hs⟩

/-- This is the still-open part of the fourth hypothesis in the original reduction. -/
def residual : Prop :=
  ∀ (k n : ℕ), (hk : 7 ≤ k) → k % 2 = 1 → k + 3 < n → 3*k < 2*n+2 →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k → ¬G.IsEdgeConnected (k+1) →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ¬ G.Adj (t 0) (t ⟨1, by omega⟩) →
        ¬ G.Adj (t ((0 : Fin (k+1)).rev)) (t ((⟨1, by omega⟩ : Fin (k+1)).rev)) →
          ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

theorem recoverFourth (evenCase : OMA.R_mo_26890_R1.H1) (remaining : residual) : OMA.R_mo_26890_R1.H4 := by
  intro k n hk parity _ G hc t first last
  by_cases h : n ≤ k+3 ∨ 2*n+2 ≤ 3*k
  · exact expanded k n hk h G hc t
  · by_cases higher : G.IsEdgeConnected (k+1)
    · exact dropExtra k n (by omega) G
        (evenCase (k+1) n (by omega) (by omega) (by omega) G higher) t
    · exact remaining k n hk parity (by omega) (by omega) G hc higher t first last

theorem reduced (h₁ : OMA.R_mo_26890_R1.H1) (h₂ : OMA.R_mo_26890_R1.H2)
    (h₃ : OMA.R_mo_26890_R1.H3) (h₄ : residual) :
    ∀ (k n : ℕ), 0 < k →
      ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
        ∀ terminals : Fin (k + 1) ↪ Fin n,
          ∃ (a b : Fin n) (walk : G.Walk a b),
            walk.IsTrail ∧
              (List.ofFn (fun i : Fin (k + 1) => terminals i)).Sublist walk.support :=
  OMA.R_mo_26890_R1.main h₁ h₂ h₃ (recoverFourth h₁ h₄)

#print axioms TrailOrdering.expanded
#print axioms reduced
end TrailOrdering.Restricted


namespace TrailOrdering.ShortPrefix
open SimpleGraph

/-- The endpoints are adjacent or share a neighbor. -/
def Near {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b

theorem near_of_order (k n : ℕ) (size : n ≤ 2*k+1)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected k) (a b : Fin n) (hne : a ≠ b) :
    Near G a b := by
  classical
  by_cases hab : G.Adj a b
  · exact Or.inl hab
  right
  by_contra h
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro c ha hb
    exact h ⟨c,(G.mem_neighborFinset _ _).mp ha,((G.mem_neighborFinset _ _).mp hb).symm⟩
  have avoid : Disjoint (A ∪ B) ({a,b} : Finset (Fin n)) := by
    apply Finset.disjoint_left.mpr
    intro c hc h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl <;> rcases Finset.mem_union.mp hc with h | h
    · exact ((G.mem_neighborFinset _ _).mp h).ne rfl
    · exact hab ((G.mem_neighborFinset _ _).mp h).symm
    · exact hab ((G.mem_neighborFinset _ _).mp h)
    · exact ((G.mem_neighborFinset _ _).mp h).ne rfl
  have total := Finset.card_le_univ ((A ∪ B) ∪ {a,b})
  rw [Finset.card_union_of_disjoint avoid,Finset.card_union_of_disjoint dis] at total
  simp [hne] at total
  have ha : k ≤ A.card := (hc a b).le_degree hne
  have hb : k ≤ B.card := (hc b a).le_degree hne.symm
  omega

/-- The local consequence of Okamura's specified-edge theorem used here. -/
def RemovablePrefix (k : ℕ) : Prop :=
  ∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k+2) →
    ∀ s m t, s ≠ m → m ≠ t → s ≠ t → (Near G s m ∨ Near G m t) →
      ∃ p : G.Walk s t, p.IsTrail ∧ [s,m,t].Sublist p.support ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected k

def Ordered (k : ℕ) : Prop :=
  ∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected k →
    ∀ t : Fin (k+1) ↪ Fin n,
      ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support

/-- Concatenate the prefix and the trimmed suffix, deleting exactly the
prefix's edges when applying the smaller routing result. -/
theorem advance (k n : ℕ) (loc : RemovablePrefix k) (previous : Ordered k)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k+2)) (term : Fin (k+3) ↪ Fin n)
    (near : Near G (term 0) (term (Fin.succ 0)) ∨
      Near G (term (Fin.succ 0)) (term (Fin.succ (Fin.succ 0)))) :
    ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn term).Sublist w.support := by
  classical
  let s := term 0
  let m := term (Fin.succ 0)
  let t := term (Fin.succ (Fin.succ 0))
  obtain ⟨p,ht,hs,hd⟩ := loc n G hc s m t
    (fun h => by have e := congrArg Fin.val (term.injective h); simp at e)
    (fun h => by have e := congrArg Fin.val (term.injective h); simp [Nat.mod_eq_of_lt (by omega : 2 < k+3)] at e)
    (fun h => by have e := congrArg Fin.val (term.injective h); simp [Nat.mod_eq_of_lt (by omega : 2 < k+3)] at e) near
  let E : Set (Sym2 (Fin n)) := p.edges.toFinset
  let H := G.deleteEdges E
  let term' : Fin (k+1) ↪ Fin n := ⟨fun i => term i.succ.succ,
    fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ (term.injective h))⟩
  obtain ⟨a,b,w,hw,hsub⟩ := previous n H hd term'
  let rest := List.ofFn (fun i : Fin k => term i.succ.succ.succ)
  rw [List.ofFn_succ] at hsub
  obtain ⟨q,hq,hqs⟩ := trim_start H w t rest hw hsub
  let r := q.mapLe (G.deleteEdges_le E)
  have qr : r.IsTrail := hq.mapLe _
  have dis : p.edges.Disjoint r.edges := by
    intro e he hm
    have hq' : e ∈ q.edges := by simpa [r,Walk.edges_mapLe_eq_edges] using hm
    have hem := q.edges_subset_edgeSet hq'
    change e ∈ (G.deleteEdges E).edgeSet at hem
    rw [edgeSet_deleteEdges] at hem
    exact hem.2 (List.mem_toFinset.mpr he)
  refine ⟨s,b,p.append r,(Walk.isTrail_append _ _).mpr ⟨ht,qr,dis⟩,?_⟩
  have hrs : (t :: rest).Sublist r.support := by simpa [r,Walk.support_mapLe_eq_support] using hqs
  rw [← r.cons_tail_support, List.cons_sublist_cons] at hrs
  rw [Walk.support_append, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  exact hs.append hrs

theorem within_order (k n : ℕ) (loc : RemovablePrefix k) (previous : Ordered k)
    (size : n ≤ 2*(k+2)+1) (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k+2))
    (term : Fin (k+3) ↪ Fin n) :
    ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn term).Sublist w.support := by
  apply advance k n loc previous G hc term
  left
  apply near_of_order _ _ size G hc
  intro h
  have e := congrArg Fin.val (term.injective h)
  simp at e

#print axioms near_of_order
#print axioms within_order
end TrailOrdering.ShortPrefix

namespace TrailOrdering.ShortPrefix
open SimpleGraph

/-- The distinct-four-vertices, simple-graph specialization of Okamura's
specified-edge theorem. This file uses the result as an explicit hypothesis. -/
def SpecifiedEdge (k : ℕ) : Prop :=
  ∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k+2) →
    ∀ (s t u v : Fin n), s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
      G.Adj u v → G.Adj v s →
      ∃ p : G.Walk s t, p.IsTrail ∧ s(u,v) ∈ p.edges ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected k

private theorem orderedToEnd {V : Type*} {G : SimpleGraph V} {a m b : V}
    (p : G.Walk a b) (ne : m ≠ b) (hm : m ∈ p.support) : [m,b].Sublist p.support := by
  induction p with
  | nil => simp at hm; exact (ne hm).elim
  | @cons x y z h q ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst m
      exact (List.singleton_sublist.mpr q.end_mem_support).cons_cons x
    · exact (ih ne h).cons x

private theorem orderedThree {V : Type*} {G : SimpleGraph V} {a m b : V}
    (p : G.Walk a b) (ham : a ≠ m) (hmb : m ≠ b) (hm : m ∈ p.support) :
    [a,m,b].Sublist p.support := by
  cases p with
  | nil => simp at hm; exact (ham hm.symm).elim
  | cons h q =>
    exact (orderedToEnd q hmb ((List.mem_cons.mp hm).resolve_left ham.symm)).cons_cons a

private def Witness {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (s m t : V) :=
  ∃ p : G.Walk s t, p.IsTrail ∧ m ∈ p.support ∧
    (G.deleteEdges (p.edges.toFinset : Set (Sym2 V))).IsEdgeConnected k

private theorem turn {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {s m t : V}
    (h : Witness G k s m t) : Witness G k t m s := by
  obtain ⟨p,ht,hm,hc⟩ := h
  exact ⟨p.reverse,ht.reverse _,by simpa using hm,by simpa using hc⟩

private theorem direct {k n : ℕ} (hk : 0 < k) (paper : SpecifiedEdge k)
    {G : SimpleGraph (Fin n)} (hc : G.IsEdgeConnected (k+2)) {s m t : Fin n}
    (hsm : s ≠ m) (hmt : m ≠ t) (hst : s ≠ t) (adj : G.Adj s m) : Witness G k s m t := by
  classical
  have deg := (hc m s).le_degree hsm.symm
  have size : ({s,t} : Finset (Fin n)).card < (G.neighborFinset m).card := by
    rw [card_neighborFinset_eq_degree]
    simp [hst]
    omega
  obtain ⟨w,hw,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  have wa := ((G.mem_neighborFinset _ _).mp hw).symm
  have hn' : w ≠ s ∧ w ≠ t := by simpa using hn
  obtain ⟨p,ht,he,hd⟩ := paper n G hc s t w m hst hn'.1.symm hsm hn'.2.symm hmt.symm
    wa.ne wa adj.symm
  exact ⟨p,ht,p.snd_mem_support_of_mem_edges he,hd⟩

private theorem two {k n : ℕ} (paper : SpecifiedEdge k) {G : SimpleGraph (Fin n)}
    (hc : G.IsEdgeConnected (k+2)) {s m t c : Fin n}
    (hsm : s ≠ m) (hmt : m ≠ t) (hst : s ≠ t) (other : ¬G.Adj t m)
    (sc : G.Adj s c) (cm : G.Adj c m) : Witness G k s m t := by
  have htc : t ≠ c := fun h => other (h ▸ cm)
  obtain ⟨p,ht,he,hd⟩ := paper n G hc s t m c hst hsm sc.ne hmt.symm htc
    cm.ne.symm cm.symm sc.symm
  exact ⟨p,ht,p.fst_mem_support_of_mem_edges he,hd⟩

theorem fromSpecified (k : ℕ) (hk : 0 < k) (paper : SpecifiedEdge k) : RemovablePrefix k := by
  intro n G hc s m t hsm hmt hst hnear
  have w : Witness G k s m t := by
    by_cases gs : G.Adj s m
    · exact direct hk paper hc hsm hmt hst gs
    by_cases gt : G.Adj t m
    · exact turn (direct hk paper hc hmt.symm hsm.symm hst.symm gt)
    rcases hnear with (gs' | ⟨c,sc,cm⟩) | (gt' | ⟨c,mc,ct⟩)
    · exact (gs gs').elim
    · exact two paper hc hsm hmt hst gt sc cm
    · exact (gt gt'.symm).elim
    · exact turn (two paper hc hmt.symm hsm.symm hst.symm gs ct.symm mc.symm)
  obtain ⟨p,ht,hm,hd⟩ := w
  exact ⟨p,ht,orderedThree p hsm hmt hm,hd⟩

/-- The seven-edge-connected claim up to fifteen vertices, conditional on
two explicit, published mathematical inputs. -/
theorem seven_fifteen (specified : SpecifiedEdge 5) (five : Ordered 5)
    (n : ℕ) (hn : n ≤ 15) (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected 7)
    (t : Fin 8 ↪ Fin n) :
    ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support :=
  within_order 5 n (fromSpecified 5 (by decide) specified) five hn G hc t

#print axioms seven_fifteen
end TrailOrdering.ShortPrefix
