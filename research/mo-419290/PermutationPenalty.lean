import Std

/-! Partial formalization of MathOverflow 419290 by LDJAI, Lean 4.33.1.
A path's color is the bit charged when both endpoints have that bit. -/
namespace PermutationPenalty

def penalty (color a b : Bool) : Nat :=
  if a = color ∧ b = color then 1 else 0

def same (a b : Bool) : Nat := if a = b then 1 else 0

def adj (color : Bool) : List Bool → Nat
  | [] | [_] => 0
  | a :: b :: xs => penalty color a b + adj color (b :: xs)

theorem join_bounds (s : Bool) (xs ys : List Bool) :
    adj s xs + adj s ys ≤ adj s (xs ++ ys) ∧
    adj s (xs ++ ys) ≤ adj s xs + adj s ys + 1 := by
  induction xs with
  | nil => simp [adj]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [adj]
      | cons b ys =>
        have h : penalty s a b ≤ 1 := by unfold penalty; split <;> decide
        simp only [List.cons_append, List.nil_append, adj]
        omega
    | cons b xs =>
      simp only [List.cons_append, adj] at *
      omega

/-- Traversing adjacent nonempty pieces charges exactly their shared boundary. -/
theorem join_exact (s : Bool) (front back : List Bool) (a b : Bool) :
    adj s ((front ++ [a]) ++ (b :: back)) =
      adj s (front ++ [a]) + adj s (b :: back) + penalty s a b := by
  induction front with
  | nil => simp [adj, Nat.add_comm]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adj, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    | cons y ys =>
      simp only [List.cons_append, adj] at *
      omega

theorem reverse_cost (s : Bool) (xs : List Bool) : adj s xs.reverse = adj s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h := join_exact s ys.reverse [] y x
      rw [List.reverse_cons, List.reverse_cons] at *
      have hs : penalty s y x = penalty s x y := by cases s <;> cases x <;> cases y <;> decide
      simp only [adj] at *
      omega

/-- A component in an even number of layers reads its bit word, followed by
the reversed complement; this pair is repeated K/2 times. -/
def twoLayers (xs : List Bool) : List Bool := xs ++ (xs.map Bool.not).reverse

inductive Slot | a | b | c deriving DecidableEq, Repr

def prev : Slot → Slot | .a => .c | .b => .a | .c => .b

abbrev Port := Nat × Slot
abbrev Link := Port × Port

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def rounded (p : Port → Bool) (v : Nat) := majority (p (v,.a)) (p (v,.b)) (p (v,.c))
def move (a b : Bool) : Nat := if a = b then 0 else 1

def total {α} (f : α → Nat) (xs : List α) := (xs.map f).sum

theorem total_add {α} (f g : α → Nat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total] at *; omega

theorem total_le {α} {f g : α → Nat} (h : ∀ x, f x ≤ g x) (xs : List α) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => have := h x; simp [total] at *; omega

theorem perm_total {α} (f : α → Nat) {xs ys : List α} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [total] at *; omega
  | swap => simp [total]; omega
  | trans _ _ i j => exact i.trans j

def slots (v : Nat) : List Port := [(v,.a),(v,.b),(v,.c)]
def ends (e : Link) : List Port := [e.1,e.2]

/-- Each occurrence appears in exactly one input edge. -/
def CubicPresentation (vs : List Nat) (es : List Link) :=
  (es.flatMap ends).Perm (vs.flatMap slots)

theorem sum_ends (f : Port → Nat) (es : List Link) :
    total (fun e : Link => f e.1 + f e.2) es = total f (es.flatMap ends) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [total, List.flatMap_cons, ends] at *; omega

theorem sum_slots (f : Port → Nat) (vs : List Nat) :
    total (fun v => f (v,.a) + f (v,.b) + f (v,.c)) vs = total f (vs.flatMap slots) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [total, List.flatMap_cons, slots] at *; omega

def fee (p q : Port → Bool) (a : Port) : Nat :=
  penalty false (p a) (q a) + penalty true (p a) (q (a.1,prev a.2))

/-- The best possible savings from editing all minority ports at a vertex
are paid for by that vertex's six shadow-port constraints. -/
theorem vertex_bound (p q : Port → Bool) (v : Nat) :
    total (fun i => move (p i) (rounded p i.1)) (slots v) ≤ total (fee p q) (slots v) := by
  have h : ∀ a b c x y z : Bool,
    move a (majority a b c) + move b (majority a b c) + move c (majority a b c) ≤
    (penalty false a x + penalty true a z) +
    (penalty false b y + penalty true b x) +
    (penalty false c z + penalty true c y) := by decide
  simpa [total, slots, rounded, fee, prev, Nat.add_assoc] using
    h (p (v,.a)) (p (v,.b)) (p (v,.c)) (q (v,.a)) (q (v,.b)) (q (v,.c))

def block (s : Bool) (p q : Port → Bool) (e : Link) : List Bool :=
  let shadow (i : Port) := if s then q (i.1,prev i.2) else q i
  [shadow e.1, p e.1, p e.2, shadow e.2]

def forest (s : Bool) (p q : Port → Bool) (es : List Link) :=
  total (fun e => adj s (block s p q e)) es

def uncut (g : Nat → Bool) (es : List Link) :=
  total (fun e : Link => same (g e.1.1) (g e.2.1)) es

theorem block_identity (p q : Port → Bool) (e : Link) :
    adj false (block false p q e) + adj true (block true p q e) =
      same (p e.1) (p e.2) + (fee p q e.1 + fee p q e.2) := by
  have h : ∀ a b x y z w : Bool,
    (penalty false x a + (penalty false a b + penalty false b y)) +
    (penalty true z a + (penalty true a b + penalty true b w)) =
    same a b + ((penalty false a x + penalty true a z) + (penalty false b y + penalty true b w)) := by decide
  simpa [adj, block, fee] using
    h (p e.1) (p e.2) (q e.1) (q e.2) (q (e.1.1,prev e.1.2)) (q (e.2.1,prev e.2.2))

theorem rounding (vs : List Nat) (es : List Link) (h : CubicPresentation vs es)
    (p q : Port → Bool) : uncut (rounded p) es ≤ forest false p q es + forest true p q es := by
  let m (i : Port) := move (p i) (rounded p i.1)
  have hv : total m (vs.flatMap slots) ≤ total (fee p q) (vs.flatMap slots) := by
    rw [← sum_slots, ← sum_slots]
    apply total_le
    intro v
    simpa [total, slots, m, Nat.add_assoc] using vertex_bound p q v
  have fees : total (fun e : Link => m e.1 + m e.2) es ≤
      total (fun e : Link => fee p q e.1 + fee p q e.2) es := by
    simpa only [sum_ends, perm_total m h, perm_total (fee p q) h] using
      (show total m (vs.flatMap slots) ≤ total (fee p q) (vs.flatMap slots) from hv)
  have edgeBound (e : Link) : same (rounded p e.1.1) (rounded p e.2.1) ≤
      same (p e.1) (p e.2) + (m e.1 + m e.2) := by
    exact (show ∀ a b x y : Bool, same x y ≤ same a b + (move a x + move b y) from by decide)
      (p e.1) (p e.2) (rounded p e.1.1) (rounded p e.2.1)
  have t := total_le edgeBound es
  rw [total_add] at t
  have eq : forest false p q es + forest true p q es =
      total (fun e : Link => same (p e.1) (p e.2)) es +
      total (fun e : Link => fee p q e.1 + fee p q e.2) es := by
    unfold forest
    rw [← total_add]
    simp only [block_identity, total_add]
  unfold uncut
  omega

theorem lift_exact (g : Nat → Bool) (es : List Link) :
    let p := fun i : Port => g i.1
    let q := fun i : Port => !g i.1
    forest false p q es + forest true p q es = uncut g es := by
  dsimp only
  unfold forest uncut
  rw [← total_add]
  congr 1
  funext e
  rw [block_identity]
  simp only [fee]
  cases g e.1.1 <;> cases g e.2.1 <;> rfl


abbrev Node := Bool × Port   -- false is a port, true is its shadow
abbrev Label := (Nat × Bool) × Node   -- layer pair, orientation, vertex

def path (s : Bool) (e : Link) : List Node :=
  let shadow (i : Port) : Node := (true, if s then (i.1,prev i.2) else i)
  [shadow e.1, (false,e.1), (false,e.2), shadow e.2]

def layer (i : Nat) (flip : Bool) (xs : List Node) : List Label :=
  (if flip then xs.reverse else xs).map fun x => ((i, flip), x)

def segment (n : Nat) (xs : List Node) : List Label :=
  (List.range n).flatMap fun i => layer i false xs ++ layer i true xs

def order (s : Bool) (es : List Link) (n : Nat) := es.flatMap fun e => segment n (path s e)

def score (s : Bool) (f : Label → Bool) (order : List Label) := adj s (order.map f)

def projected (f : Label → Bool) (i : Nat) (flip : Bool) (shadow : Bool) (p : Port) :=
  f ((i,flip),(shadow,p))

theorem layer_cost (s : Bool) (f : Label → Bool) (i : Nat) (flip : Bool) (e : Link) :
    score s f (layer i flip (path s e)) =
    adj s (block s (projected f i flip false) (projected f i flip true) e) := by
  cases flip with
  | false => cases s <;> rfl
  | true =>
    have h := reverse_cost s (block s (projected f i true false) (projected f i true true) e)
    cases s <;> exact h

theorem flat_lower {α} (s : Bool) (f : Label → Bool) (xs : List α) (g : α → List Label) :
    total (fun x => score s f (g x)) xs ≤ score s f (xs.flatMap g) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := (join_bounds s ((g x).map f) ((xs.flatMap g).map f)).1
    simp only [score, total, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append] at *
    omega

theorem flat_upper {α} (s : Bool) (f : Label → Bool) (xs : List α) (g : α → List Label) :
    score s f (xs.flatMap g) ≤ total (fun x => score s f (g x)) xs + xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := (join_bounds s ((g x).map f) ((xs.flatMap g).map f)).2
    simp only [score, total, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.length_cons] at *
    omega

theorem total_swap {α β} (f : α → β → Nat) (xs : List α) (ys : List β) :
    total (fun x => total (f x) ys) xs = total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    change 0 = total (fun _ => 0) ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [total, List.map_cons, List.sum_cons, Nat.zero_add] using ih
  | cons x xs ih =>
    change total (f x) ys + total (fun x => total (f x) ys) xs =
      total (fun y => f x y + total (fun x => f x y) xs) ys
    rw [total_add, ih]

def side (s : Bool) (f : Label → Bool) (i : Nat) (flip : Bool) (e : Link) :=
  adj s (block s (projected f i flip false) (projected f i flip true) e)

theorem segment_lower (s : Bool) (f : Label → Bool) (e : Link) (n : Nat) :
    total (fun i => side s f i false e + side s f i true e) (List.range n) ≤
    score s f (segment n (path s e)) := by
  apply Nat.le_trans _ (flat_lower ..)
  apply total_le
  intro i
  have h := (join_bounds s ((layer i false (path s e)).map f) ((layer i true (path s e)).map f)).1
  change score s f (layer i false (path s e)) + score s f (layer i true (path s e)) ≤ _ at h
  rw [layer_cost, layer_cost] at h
  simpa only [score, List.map_append, side] using h

theorem order_lower (s : Bool) (f : Label → Bool) (es : List Link) (n : Nat) :
    total (fun i => total (fun e => side s f i false e + side s f i true e) es) (List.range n) ≤
    score s f (order s es n) := by
  rw [total_swap]
  exact Nat.le_trans (total_le (fun e => segment_lower s f e n) es) (flat_lower ..)

/-- The uniform lifted coloring complements both ports and shadows in odd layers. -/
def witness (g : Nat → Bool) (l : Label) : Bool :=
  let b := g l.2.2.1
  let v := if l.2.1 then !b else b
  if l.1.2 then !v else v

def word (g : Nat → Bool) (e : Link) : List Bool :=
  [!g e.1.1, g e.1.1, g e.2.1, !g e.2.1]

theorem pair_word (s : Bool) (g : Nat → Bool) (e : Link) (i : Nat) :
  ((layer i false (path s e) ++ layer i true (path s e)).map (witness g)) =
    twoLayers (word g e) := by cases s <;> rfl

def copies (n : Nat) (w : List Bool) := (List.replicate n w).flatten

theorem segment_word (s : Bool) (g : Nat → Bool) (e : Link) (n : Nat) :
  (segment n (path s e)).map (witness g) = copies n (twoLayers (word g e)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [segment, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append] at *
    rw [← List.map_append, pair_word, ih]
    simp [copies, List.replicate_succ', List.flatten_append]

theorem copied_word_cost (s : Bool) (g : Nat → Bool) (e : Link) (n : Nat) :
    adj s (copies n (twoLayers (word g e))) = n * same (g e.1.1) (g e.2.1) := by
  let a := g e.1.1
  let b := g e.2.1
  change adj s (copies n [!a,a,b,!b,!!b,!b,!a,!!a]) = n * same a b
  cases s <;> cases a <;> cases b <;> induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [copies, List.replicate_succ, List.flatten_cons, List.cons_append,
        List.nil_append, Bool.not_false, Bool.not_true] at *
      simp only [adj, penalty, same, Bool.true_eq_false, Bool.false_eq_true,
        and_self, and_false, false_and, if_true, if_false, Nat.zero_add, Nat.mul_one,
        Nat.mul_zero] at *
      omega

theorem witness_cost (s : Bool) (g : Nat → Bool) (es : List Link) (n : Nat) :
    score s (witness g) (order s es n) ≤ n * uncut g es + es.length := by
  have h := flat_upper s (witness g) es (fun e => segment n (path s e))
  unfold score at h
  simp only [segment_word, copied_word_cost] at h
  have factor : total (fun e : Link => n * same (g e.1.1) (g e.2.1)) es = n * uncut g es := by
    clear h
    induction es with
    | nil => simp [total, uncut]
    | cons e es ih => simp [total, uncut, Nat.mul_add] at *; omega
  rw [factor] at h
  exact h



def decision (es : List Link) (n bound : Nat) :=
  ∃ f : Label → Bool, score false f (order false es n) + score true f (order true es n) ≤ bound

theorem const_total {α} (c : Nat) (xs : List α) : total (fun _ => c) xs = xs.length * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, Nat.succ_mul] at *; omega

/-- Threshold equivalence on the two explicit orders produced by the reduction. -/
theorem threshold (vs : List Nat) (es : List Link) (h : CubicPresentation vs es) (b : Nat) :
    let n := es.length + 1
    (∃ g, uncut g es ≤ b) ↔ decision es n (2 * (n * b) + 2 * es.length) := by
  dsimp only
  let n := es.length + 1
  change _ ↔ decision es n (2 * (n * b) + 2 * es.length)
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨witness g, ?_⟩
    have r := witness_cost false g es n
    have t := witness_cost true g es n
    have w := Nat.mul_le_mul_left n hg
    omega
  · rintro ⟨f,hf⟩
    apply Classical.byContradiction
    intro neg
    have high (g : Nat → Bool) : b + 1 ≤ uncut g es := by
      by_cases hy : uncut g es ≤ b
      · exact False.elim (neg ⟨g,hy⟩)
      · omega
    let sub (s : Bool) (i : Nat) := total (fun e => side s f i false e + side s f i true e) es
    have lower (i : Nat) : 2 * (b+1) ≤ sub false i + sub true i := by
      have bound (flip : Bool) :
          b+1 ≤ total (side false f i flip) es + total (side true f i flip) es :=
        Nat.le_trans (high _) (rounding vs es h (projected f i flip false) (projected f i flip true))
      have l := bound false
      have r := bound true
      simp only [sub,total_add]
      omega
    have sumlo := total_le lower (List.range n)
    rw [const_total, List.length_range, total_add] at sumlo
    have red : total (sub false) (List.range n) ≤ score false f (order false es n) :=
      order_lower false f es n
    have blue : total (sub true) (List.range n) ≤ score true f (order true es n) :=
      order_lower true f es n
    have dist : n * (2 * (b+1)) = 2 * (n*b) + 2*n := by
      rw [Nat.mul_comm 2, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_mul,
        Nat.mul_comm (n*b) 2, Nat.mul_comm n 2]
    have hn : n = es.length + 1 := rfl
    omega

theorem output_length (s : Bool) (es : List Link) (n : Nat) :
    (order s es n).length = es.length * (8*n) := by
  have seg (e : Link) : (segment n (path s e)).length = 8*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [segment, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append] at *
      simp [layer,path] at *
      omega
  induction es with
  | nil => simp [order]
  | cons e es ih => simp [order, List.flatMap_cons, seg, Nat.succ_mul] at *; omega


def cross {α β} (xs : List α) (ys : List β) := xs.flatMap fun x => ys.map (Prod.mk x)

theorem cross_nodup {α β} {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (cross xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact hy.imp (by intro a b h he; exact h (congrArg Prod.snd he))
  · apply hx.imp
    intro a b hab x hx y hy eq
    rcases List.mem_map.mp hx with ⟨u,_,rfl⟩
    rcases List.mem_map.mp hy with ⟨v,_,rfl⟩
    exact hab (congrArg Prod.fst eq)

theorem total_flat {α β} (f : β → Nat) (xs : List α) (k : α → List β) :
    total f (xs.flatMap k) = total (fun x => total f (k x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, List.flatMap_cons] at *; omega

theorem total_map {α β} (f : β → Nat) (k : α → β) (xs : List α) :
    total f (xs.map k) = total (fun x => f (k x)) xs := by simp [total,List.map_map,Function.comp_def]

theorem total_cross {α β} (f : α × β → Nat) (xs : List α) (ys : List β) :
    total f (cross xs ys) = total (fun x => total (fun y => f (x,y)) ys) xs := by
  simp only [cross,total_flat,total_map]

def both := [false,true]
def allSlots := [Slot.a,Slot.b,Slot.c]
def nodes (vs : List Nat) := cross both (cross vs allSlots)
def canonical (vs : List Nat) (n : Nat) := cross (cross (List.range n) both) (nodes vs)

theorem canonical_nodup (vs : List Nat) (n : Nat) (h : vs.Nodup) : (canonical vs n).Nodup :=
  cross_nodup (cross_nodup List.nodup_range (by decide : both.Nodup))
    (cross_nodup (by decide : both.Nodup) (cross_nodup h (by decide : allSlots.Nodup)))

theorem path_total (w : Node → Nat) (s : Bool) (vs : List Nat) (es : List Link)
    (h : CubicPresentation vs es) :
    total (fun e => total w (path s e)) es = total w (nodes vs) := by
  let shadow (a : Port) := (true, if s then (a.1,prev a.2) else a)
  let weight (a : Port) := w (false,a) + w (shadow a)
  have byEdge (e : Link) : total w (path s e) = weight e.1 + weight e.2 := by
    simp [total,path,weight,shadow]; omega
  simp only [byEdge, sum_ends, perm_total weight h, ← sum_slots]
  simp only [nodes, total_cross]
  simp only [both, total, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  change total (fun v => weight (v,.a) + weight (v,.b) + weight (v,.c)) vs =
    total (fun v => total (fun j => w (false,v,j)) allSlots) vs +
    total (fun v => total (fun j => w (true,v,j)) allSlots) vs
  rw [← total_add]
  congr 1
  funext v
  cases s <;> simp [weight,shadow,prev,total,allSlots] <;> omega

theorem total_append_list {α} (w : α → Nat) (a b : List α) :
    total w (a++b) = total w a + total w b := by simp [total]

theorem total_layer (w : Label → Nat) (i : Nat) (b : Bool) (xs : List Node) :
    total w (layer i b xs) = total (fun x => w ((i,b),x)) xs := by
  cases b <;> simp [total,layer,List.map_map,Function.comp_def]

theorem order_total (w : Label → Nat) (s : Bool) (vs : List Nat) (es : List Link)
    (h : CubicPresentation vs es) (n : Nat) :
    total w (order s es n) = total w (canonical vs n) := by
  simp only [order,segment,total_flat,total_append_list,total_layer,canonical,total_cross]
  rw [total_swap]
  congr 1
  funext i
  rw [total_add,path_total _ s vs es h,path_total _ s vs es h]
  simp [both,total]

theorem order_perm (s : Bool) (vs : List Nat) (es : List Link) (h : CubicPresentation vs es)
    (n : Nat) : (order s es n).Perm (canonical vs n) := by
  apply List.perm_iff_count.mpr
  intro a
  let w (x : Label) := if x == a then 1 else 0
  have count (xs : List Label) : xs.count a = total w xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.count_cons,total,List.map_cons,List.sum_cons] at *; simp [w] at *; omega
  rw [count,count]
  exact order_total w s vs es h n

def permute (es : List Link) (n : Nat) : List Nat :=
  (order true es n).map (order false es n).idxOf

theorem identity_indices {α} [BEq α] [LawfulBEq α] (xs : List α) (hx : xs.Nodup) :
    xs.map xs.idxOf = List.range xs.length := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [hx]

theorem valid_permutation (vs : List Nat) (es : List Link) (hv : vs.Nodup)
    (h : CubicPresentation vs es) (n : Nat) :
    (permute es n).Perm (List.range (order false es n).length) := by
  have r := order_perm false vs es h n
  have b := order_perm true vs es h n
  have hn := r.symm.nodup (canonical_nodup vs n hv)
  rw [← identity_indices _ hn]
  exact (b.trans r.symm).map _



def atBit (bits : List Bool) (i : Nat) := bits[i]?.getD false

def cheap (π : List Nat) (bound : Nat) :=
  ∃ bits : List Bool, bits.length = π.length ∧
    adj false bits + adj true (π.map (atBit bits)) ≤ bound

theorem read_numbered {α} [BEq α] [LawfulBEq α] (xs : List α) (f : α → Bool)
    (x : α) (hx : x ∈ xs) : atBit (xs.map f) (xs.idxOf x) = f x := by
  have h := List.idxOf_lt_length_iff.mpr hx
  simp [atBit, List.getElem?_map, List.getElem?_eq_getElem h, List.getElem_idxOf h]

theorem range_reads (bits : List Bool) :
    (List.range bits.length).map (atBit bits) = bits := by
  apply List.ext_getElem
  · simp
  · intro i hi h
    simp [atBit,List.getElem?_eq_getElem h]

theorem numeric_decision (vs : List Nat) (es : List Link) (hv : vs.Nodup)
    (h : CubicPresentation vs es) (n b : Nat) :
    decision es n b ↔ cheap (permute es n) b := by
  let red := order false es n
  let blue := order true es n
  have perm : blue.Perm red := (order_perm true vs es h n).trans (order_perm false vs es h n).symm
  have nd : red.Nodup := (order_perm false vs es h n).symm.nodup (canonical_nodup vs n hv)
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨red.map f, ?_, ?_⟩
    · simpa only [permute,List.length_map] using perm.length_eq.symm
    · have reorder : (permute es n).map (atBit (red.map f)) = blue.map f := by
        change (blue.map red.idxOf).map _ = _
        rw [List.map_map]
        apply List.map_congr_left
        intro x hx
        exact read_numbered red f x (perm.mem_iff.mp hx)
      rwa [reorder]
  · rintro ⟨bits,hlen,hf⟩
    let f := fun x => atBit bits (red.idxOf x)
    refine ⟨f, ?_⟩
    have len : red.length = bits.length := by
      have hl := perm.length_eq
      change bits.length = (blue.map red.idxOf).length at hlen
      simpa [List.length_map,hl] using hlen.symm
    have hr : red.map f = bits := by
      change red.map (atBit bits ∘ red.idxOf) = bits
      rw [← List.map_map, identity_indices red nd, len, range_reads]
    have hb : blue.map f = (permute es n).map (atBit bits) := by
      change blue.map (atBit bits ∘ red.idxOf) = (blue.map red.idxOf).map _
      rw [List.map_map]
    change adj false (red.map f) + adj true (blue.map f) ≤ b
    rwa [hr,hb]

/-- The executable integer permutation implements the original 00/11 problem
on binary strings. Its threshold is equivalent to cubic Min-Uncut. -/
theorem cubic_to_permutation (vs : List Nat) (es : List Link) (hv : vs.Nodup)
    (h : CubicPresentation vs es) (b : Nat) :
    let n := es.length + 1
    (permute es n).Perm (List.range (es.length * (8*n))) ∧
    ((∃ g, uncut g es ≤ b) ↔ cheap (permute es n) (2*(n*b) + 2*es.length)) := by
  dsimp only
  constructor
  · rw [← output_length false es (es.length+1)]
    exact valid_permutation vs es hv h _
  · exact (threshold vs es h b).trans (numeric_decision vs es hv h _ _)


/-- A lookup instrumented by the actual number of equality tests on list elements. -/
def indexed {α} [BEq α] (key : α) : List α → Nat × Nat
  | [] => (0,0)
  | x :: xs =>
    if x == key then (0,1)
    else let r := indexed key xs; (r.1+1,r.2+1)

theorem indexed_correct {α} [BEq α] [LawfulBEq α] (key : α) (xs : List α) :
    (indexed key xs).1 = xs.idxOf key ∧ (indexed key xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    by_cases e : x = key
    · subst x; simp [indexed]
    · have neq := beq_eq_false_iff_ne.mpr e
      simp [indexed, List.idxOf_cons, neq, ih.1]; omega

def numberedWithCost (red blue : List Label) : List Nat × Nat :=
  let lookups := blue.map (fun x => indexed x red)
  (lookups.map Prod.fst, (lookups.map Prod.snd).sum)

theorem total_const_bound {α} (g : α → Nat) (xs : List α) (bound : Nat) (h : ∀ a, g a ≤ bound) :
    total g xs ≤ xs.length * bound := by
  rw [← const_total bound xs]
  exact total_le h xs

theorem numbering_work (red blue : List Label) :
    (numberedWithCost red blue).1 = blue.map red.idxOf ∧
    (numberedWithCost red blue).2 ≤ blue.length * red.length := by
  constructor
  · simp [numberedWithCost,List.map_map,Function.comp_def,(indexed_correct _ _).1]
  · simpa only [numberedWithCost,List.map_map,Function.comp_def,total] using
      total_const_bound (fun x => (indexed x red).2) blue red.length (fun x => (indexed_correct x red).2)

def readWithCost : List Bool → Nat → Bool × Nat
  | [], _ => (false,0)
  | x :: _, 0 => (x,1)
  | _ :: xs, i+1 => let r := readWithCost xs i; (r.1,r.2+1)

theorem read_cost (bits : List Bool) (i : Nat) :
    (readWithCost bits i).1 = atBit bits i ∧ (readWithCost bits i).2 ≤ bits.length := by
  induction bits generalizing i with
  | nil => simp [readWithCost,atBit]
  | cons x xs ih =>
    cases i with
    | zero => simp [readWithCost,atBit]
    | succ j => have h := ih j; simp [readWithCost,atBit] at *; omega

def checkWithCost (π : List Nat) (b : Nat) (bits : List Bool) : Bool × Nat :=
  let reads := π.map (readWithCost bits)
  (decide (bits.length = π.length ∧
    adj false bits + adj true (reads.map Prod.fst) ≤ b), (reads.map Prod.snd).sum)

theorem verifier_work (π : List Nat) (b : Nat) (bits : List Bool) :
    ((checkWithCost π b bits).1 = true ↔
      bits.length = π.length ∧ adj false bits + adj true (π.map (atBit bits)) ≤ b) ∧
    (checkWithCost π b bits).2 ≤ π.length * bits.length := by
  constructor
  · simp [checkWithCost,List.map_map,Function.comp_def,(read_cost _ _).1]
  · simpa only [checkWithCost,List.map_map,Function.comp_def,total] using
      total_const_bound (fun i => (readWithCost bits i).2) π bits.length (fun i => (read_cost bits i).2)

#print axioms numbering_work
#print axioms verifier_work

#print axioms cubic_to_permutation

#print axioms threshold
#print axioms output_length

#print axioms rounding
#print axioms lift_exact

end PermutationPenalty
