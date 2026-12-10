import Std

/-! LDJAI. Last-row counting for MathOverflow 212568. All row and column
positions are labelled. A prefix is stored as column lists of bits. -/
namespace MatrixParity

def wt : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + wt bs

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

/-- Check every column independently after appending the last row. -/
def safe (forbidden : List Nat) : List Nat → List Bool → Bool
  | [], [] => true
  | s::ss, b::bs => !(forbidden.contains (s + b.toNat)) && safe forbidden ss bs
  | _, _ => false

def admissibleRows (oldRows columns : List Nat) :=
  (words columns.length).filter (fun r => safe (wt r :: oldRows) columns r)

def num (f : List Nat) (cs : List Nat) (k : Nat) :=
  ((words cs.length).filter (fun r => decide (wt r = k) && safe f cs r)).length

theorem actual_count (rs cs : List Nat) (k : Nat) :
    ((admissibleRows rs cs).filter (fun r => decide (wt r = k))).length =
    num (k :: rs) cs k := by
  unfold admissibleRows num
  rw [List.filter_filter]
  congr 2
  funext r
  by_cases h : wt r = k <;> simp [h]

def shift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f k

/-- Coefficient of degree k in (1+x)^free. -/
def choose : Nat → Nat → Nat
  | 0, k => if k=0 then 1 else 0
  | n+1, k => choose n k + shift (choose n) k

/-- Coefficients of x^forced * (1+x)^free, including zero below forced. -/
def coeff : Nat → Nat → Nat → Nat
  | 0, free => choose free
  | p+1, free => shift (coeff p free)

theorem coeff_free (p u k : Nat) :
    coeff p (u+1) k = coeff p u k + shift (coeff p u) k := by
  induction p generalizing k with
  | zero => rfl
  | succ p ih =>
    cases k with
    | zero => rfl
    | succ k => simpa only [coeff,shift] using ih k

/-- None if a column is blocked. Otherwise count forced ones and free bits. -/
def profile (f : List Nat) : List Nat → Option (Nat × Nat)
  | [] => some (0,0)
  | s :: ss => do
    let (p,u) ← profile f ss
    match f.contains s, f.contains (s+1) with
    | true, true => none
    | true, false => some (p+1,u)
    | false, true => some (p,u)
    | false, false => some (p,u+1)

def countProfile (p : Option (Nat × Nat)) (k : Nat) :=
  match p with
  | none => 0
  | some (a,b) => coeff a b k

private theorem noChoices {α} (xs : List α) : xs.filter (fun _ => false) = [] := by
  induction xs <;> simp_all

theorem num_step (f : List Nat) (s : Nat) (cs : List Nat) (k : Nat) :
    num f (s::cs) k = (if f.contains s then 0 else num f cs k) +
      (if f.contains (s+1) then 0 else shift (num f cs) k) := by
  cases k with
  | zero =>
    by_cases a : s ∈ f <;> by_cases b : s+1 ∈ f <;>
      simp [num,words,List.filter_map,wt,safe,a,b,shift, Function.comp_def,noChoices]
  | succ k =>
    by_cases a : s ∈ f <;> by_cases b : s+1 ∈ f <;>
      simp [num,words,List.filter_map,wt,safe,a,b,shift, Function.comp_def,Nat.add_comm 1, noChoices]

theorem num_profile (f cs : List Nat) (k : Nat) :
    num f cs k = countProfile (profile f cs) k := by
  induction cs generalizing k with
  | nil => cases k <;> rfl
  | cons s cs ih =>
    rw [num_step]
    cases z : profile f cs with
    | none =>
      cases k <;> by_cases a : s ∈ f <;> by_cases b : s+1 ∈ f <;>
        simp [profile,z,a,b,ih,countProfile,shift]
    | some v =>
      rcases v with ⟨p,u⟩
      cases k <;> by_cases a : s ∈ f <;> by_cases b : s+1 ∈ f <;>
        simp [profile,z,a,b,ih,countProfile,coeff_free,shift,coeff]

theorem last_row_formula (rs cs : List Nat) (k : Nat) :
    ((admissibleRows rs cs).filter (fun r => decide (wt r = k))).length =
      countProfile (profile (k :: rs) cs) k :=
  (actual_count rs cs k).trans (num_profile _ _ _)

#print axioms last_row_formula

def firstRows (n : Nat) := n :: List.replicate (n-2) 0

theorem one_column_profile (f : List Nat) (n : Nat) :
    profile f (List.replicate n 1) =
      (if n=0 then some (0,0) else
        if 1 ∈ f then (if 2 ∈ f then none else some (n,0))
        else if 2 ∈ f then some (0,0) else some (0,n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,profile,ih]
    by_cases h : n=0 <;> by_cases a : 1 ∈ f <;> by_cases b : 2 ∈ f <;> simp_all

theorem fixed_empty (p k : Nat) : coeff p 0 k = if k=p then 1 else 0 := by
  induction p generalizing k with
  | zero => rfl
  | succ p ih =>
    cases k <;> simp [coeff,shift,ih]

theorem extreme_prefix_counts (n k : Nat) (hn : 4 ≤ n) :
    num (k :: firstRows n) (List.replicate n 1) k =
      if k=1 ∨ k=2 then 0 else choose n k := by
  have ha : n ≠ 1 := by omega
  have hb : n ≠ 2 := by omega
  have hc : n ≠ 0 := by omega
  rw [num_profile,one_column_profile]
  by_cases h1 : k=1 <;> by_cases h2 : k=2 <;>
    simp_all [firstRows,countProfile,fixed_empty,coeff, List.mem_replicate,Ne.symm,choose]

def sign (k : Nat) : Int := if k%2=0 then 1 else -1

def signedSum (f : Nat → Nat) (n : Nat) := ((List.range (n+1)).map
  (fun k => sign k * (f k : Int))).sum

private theorem sign_next (k : Nat) : sign (k+1) = -sign k := by
  unfold sign; split <;> split <;> omega

private theorem top_zero (n k : Nat) (h : n<k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => simp [choose, Nat.ne_of_gt h]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have l : n < k := by omega
      simp [choose,shift,ih k l,ih (k+1) (by omega)]

private theorem cancel (f : Nat → Int) (n : Nat) :
  ((List.range (n+1)).map (fun k => f k + (match k with | 0 => 0 | j+1 => -f j))).sum = f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append,List.sum_append,ih]; simp; omega

theorem binomial_cancel (n : Nat) : signedSum (choose (n+1)) (n+1) = 0 := by
  let f := fun k => sign k * (choose n k : Int)
  have point (k : Nat) : sign k * (choose (n+1) k : Int) =
      f k + (match k with | 0 => 0 | j+1 => -f j) := by
    cases k with
    | zero => simp [choose,shift,f]
    | succ j => simp [choose,shift,f,Int.mul_add,sign_next,Int.neg_mul]
  unfold signedSum
  simp only [point,cancel,f,top_zero n (n+1) (by omega),Int.ofNat_zero, Int.mul_zero]

private theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  induction n <;> simp_all [choose,shift]
private theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n <;> simp_all [choose,shift,choose_zero]

private theorem remove_two (f : Nat → Nat) (n : Nat) (hn : 2≤n) :
  signedSum (fun k => if k=1 ∨ k=2 then 0 else f k) n =
    signedSum f n + (f 1 : Int) - (f 2 : Int) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp [signedSum,List.range_succ,sign]; omega
      | succ n =>
        have h := ih (by omega)
        unfold signedSum at *
        rw [List.range_succ,List.map_append,List.sum_append]
        rw [List.map_append,List.sum_append]
        rw [h]
        simp [Nat.add_assoc]
        omega

/-- In every even order at least four, this actual prefix has *more odd*
than even completions. The sign is for the whole matrix when n is even. -/
theorem negative_fiber (n : Nat) (hn : 4 ≤ n) :
    signedSum (fun k => num (k :: firstRows n) (List.replicate n 1) k) n =
      (n : Int) - (choose n 2 : Int) := by
  simp only [extreme_prefix_counts n _ hn,remove_two _ n (by omega),choose_one]
  have h : signedSum (choose n) n = 0 := by cases n with
    | zero => omega
    | succ m => exact binomial_cancel m
  rw [h]; omega

#print axioms negative_fiber


def matrices (n : Nat) : Nat → List (List (List Bool))
  | 0 => [[]]
  | r+1 => (matrices n r).flatMap (fun rows => (words n).map (· :: rows))

def columnSums (n : Nat) (rows : List (List Bool)) :=
  (List.range n).map fun j => ((rows.map (fun r => (r[j]?.getD false).toNat))).sum

def totalWeight (rows : List (List Bool)) := (rows.map wt).sum

def valid (n : Nat) (rows : List (List Bool)) :=
  (columnSums n rows).all fun c => !(rows.map wt).contains c

def imbalance (n : Nat) : Int := (((matrices n n).filter (valid n)).map
  (fun rows => sign (totalWeight rows))).sum

/-- The strict-majority interpretation of the source's parity observation,
restricted to positive, even orders as in its examples. Unproved. -/
def OriginalClaim := ∀ m : Nat, 0 < imbalance (2*(m+1))

private theorem words_length (r : List Bool) (n : Nat) (h : r ∈ words n) : r.length=n := by
  induction n generalizing r with
  | zero => simp [words] at h; simp [h]
  | succ n ih =>
    simp only [words,List.mem_append,List.mem_map] at h
    rcases h with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;> simp [ih _ ha]

private theorem safe_map {α} (f : List Nat) (js : List α) (g : α → Nat) (u : α → Bool) :
    safe f (js.map g) (js.map u) = js.all (fun j => !(f.contains (g j + (u j).toNat))) := by
  induction js with
  | nil => rfl
  | cons a js ih => simp [safe,ih]

theorem matrix_bridge (n : Nat) (prefixRows : List (List Bool)) (r : List Bool)
    (h : r ∈ words n) :
    valid n (r::prefixRows) =
      safe (wt r :: prefixRows.map wt) (columnSums n prefixRows) r := by
  let u (j : Nat) := r[j]?.getD false
  have hr : (List.range n).map u = r := by
    apply List.ext_getElem
    · simp [words_length r n h]
    · intro i hi hj
      simp [u,List.getElem?_eq_getElem hj]
  have hs := safe_map (wt r :: prefixRows.map wt) (List.range n)
    (fun j => (prefixRows.map (fun row => (row[j]?.getD false).toNat)).sum) u
  rw [hr] at hs
  rw [show safe (wt r :: prefixRows.map wt) (columnSums n prefixRows) r = _ from hs]
  simp [valid,columnSums,u,Nat.add_comm,Function.comp_def]

theorem choose_two_gt (n : Nat) (hn : 4≤n) : n < choose n 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=3
    · subst n; decide
    · have H := ih (by omega)
      simp only [choose,shift,choose_one]
      omega

theorem negative_strict (n : Nat) (hn : 4≤n) :
    signedSum (fun k => num (k :: firstRows n) (List.replicate n 1) k) n < 0 := by
  rw [negative_fiber n hn]
  have := choose_two_gt n hn
  omega

#print axioms matrix_bridge
#print axioms negative_strict

end MatrixParity
