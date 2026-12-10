import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Partial result towards the refined visibility question, MathOverflow 244635.
In unimodular edge coordinates, a point with displacement (x,D) is visible
exactly when x and D are coprime. -/

namespace LDJAI.Visibility

private def probe (k q i : ℕ) := (q + i) * k.factorial + 1

private theorem large_prime {k q i p : ℕ} (hp : p.Prime) (hd : p ∣ probe k q i) :
    k < p := by
  by_contra! h
  have hF := hp.dvd_factorial.mpr h
  have hM := hF.trans (Nat.dvd_mul_left k.factorial (q+i))
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hM).mpr hd)

private theorem disjoint_probes {k q i j p : ℕ} (hij : i < j) (hj : j < k)
    (hp : p.Prime) (hi : p ∣ probe k q i) (hd : p ∣ probe k q j) : False := by
  have hk := large_prime hp hi
  have he : probe k q j = probe k q i + (j-i)*k.factorial := by
    unfold probe
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    simp only [Nat.add_sub_cancel_left]
    ring
  rw [he] at hd
  rcases hp.dvd_mul.mp ((Nat.dvd_add_iff_right hi).mpr hd) with h | h
  · have := Nat.le_of_dvd (by omega : 0 < j-i) h
    omega
  · exact (not_le.mpr hk) (hp.dvd_factorial.mp h)

/-- A primitive displacement exists in a specified factorial-spaced row. -/
theorem visible_probe (k q D : ℕ) (hD : 0 < D) (bound : D < (k+1)^k) :
    ∃ i : Fin k, (probe k q i).Coprime D := by
  classical
  by_contra! h
  have witnesses (i : Fin k) : ∃ p : ℕ, p.Prime ∧ p ∣ probe k q i ∧ p ∣ D := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (h i)
    exact ⟨p, hp, hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩
  choose p hp hleft hright using witnesses
  have inj : Function.Injective p := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact disjoint_probes hij j.isLt (hp i) (hleft i) (he ▸ hleft j)
    · exact disjoint_probes hji i.isLt (hp j) (hleft j) (he ▸ hleft i)
  let S := Finset.univ.image p
  have hprod : ∏ z ∈ S, z ∣ D := by
    apply Finset.prod_primes_dvd
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (hp i).prime
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hright i
  have eqprod : ∏ z ∈ S, z = ∏ i, p i := Finset.prod_image (f := id) inj.injOn
  rw [eqprod] at hprod
  have lower : (k+1)^k ≤ ∏ i, p i := by
    simpa using (Finset.prod_le_prod' (s := Finset.univ) (f := fun _ : Fin k => k+1)
      (g := p) fun i _ => large_prime (hp i) (hleft i))
  exact (not_le.mpr bound) (lower.trans (Nat.le_of_dvd hD hprod))

/-- A normalized horizontal edge from B through B + (k+1)k! contains a
visible lattice point from the origin when its positive height D < (k+1)^k. -/
theorem visible_interval (k B D : ℕ) (hD : 0 < D) (bound : D < (k+1)^k) :
    ∃ x, B ≤ x ∧ x ≤ B + (k+1)*k.factorial ∧ x.Coprime D := by
  let F := k.factorial
  obtain ⟨i, hi⟩ := visible_probe k (B/F+1) D hD bound
  refine ⟨probe k (B/F+1) i, ?_, ?_, hi⟩
  · have h := Nat.lt_mul_div_succ B (Nat.factorial_pos k)
    change B ≤ (B/F+1+i)*F+1
    have := Nat.mul_le_mul_right F (Nat.le_add_right (B/F+1) i)
    simpa [F, Nat.mul_comm] using (by nlinarith : B ≤ (B/F+1+i)*F+1)
  · have hi' := i.isLt
    have h1 := Nat.div_mul_le_self B F
    have h2 := Nat.mul_le_mul_right F (show 1+(i:ℕ) ≤ k by omega)
    have h3 : 0 < F := Nat.factorial_pos k
    change (B/F+1+i)*F+1 ≤ B+(k+1)*F
    nlinarith

#print axioms visible_interval

private theorem factorial_bound (n : ℕ) :
    (n+3).factorial ≤ 6*(n+4)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : (n+4)^n ≤ (n+5)^n := Nat.pow_le_pow_left (by omega) n
    have h := Nat.mul_le_mul_left (n+4) (ih.trans (Nat.mul_le_mul_left 6 hp))
    change (n+4).factorial ≤ 6*(n+5)^(n+1)
    rw [Nat.factorial_succ (n+3), pow_succ]
    nlinarith

private theorem height_threshold (C k : ℕ) (hk : 6*C+3 ≤ k) :
    C*(k+2).factorial ≤ (k+1)^k := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
  have he : k = n+3 := by omega
  rw [he] at hk ⊢
  have ha := factorial_bound n
  have hc : 6*C ≤ n := by omega
  have h1 : C*(n+5)*(n+4)*6 ≤ (n+4)^3 := by
    have := Nat.mul_le_mul_right ((n+5)*(n+4)) hc
    nlinarith
  calc
    C*(n+3+2).factorial = C*(n+5)*(n+4)*(n+3).factorial := by
      rw [Nat.factorial_succ (n+4), Nat.factorial_succ (n+3)]; ring
    _ ≤ C*(n+5)*(n+4)*(6*(n+4)^n) := Nat.mul_le_mul_left _ ha
    _ = (C*(n+5)*(n+4)*6)*(n+4)^n := by ring
    _ ≤ (n+4)^3*(n+4)^n := Nat.mul_le_mul_right _ h1
    _ = (n+3+1)^(n+3) := by rw [← pow_add, Nat.add_comm 3 n]

/-- A uniform bound for every position of the interval and every positive
height up to a fixed multiple of its length. -/
theorem visible_long_edge (C L B D : ℕ) (hL : (6*C+4).factorial ≤ L)
    (hD : 0 < D) (ratio : D ≤ C*L) :
    ∃ x, B ≤ x ∧ x ≤ B+L ∧ x.Coprime D := by
  let P := fun k : ℕ => (k+1).factorial ≤ L
  let k := Nat.findGreatest P L
  have hsm : 6*C+3 ≤ L := by
    have := Nat.self_le_factorial (6*C+4)
    omega
  have hk : 6*C+3 ≤ k := Nat.le_findGreatest hsm hL
  have hwidth : (k+1).factorial ≤ L := Nat.findGreatest_spec (P := P) hsm hL
  have hnext : L < (k+2).factorial := by
    by_contra! h
    have hle : k+1 ≤ L := (Nat.le_succ _).trans ((Nat.self_le_factorial (k+2)).trans h)
    have : k+1 ≤ k := Nat.le_findGreatest hle h
    omega
  have hC : 0 < C := by
    by_contra! hz
    have hzero : C = 0 := by omega
    rw [hzero, Nat.zero_mul] at ratio
    omega
  have hbound := (ratio.trans_lt (Nat.mul_lt_mul_of_pos_left hnext hC)).trans_le
    (height_threshold C k hk)
  obtain ⟨x,hx,hxx,hcop⟩ := visible_interval k B D hD hbound
  rw [Nat.factorial_succ] at hwidth
  exact ⟨x,hx, by omega,hcop⟩

/-- Signed edge coordinates, with no restriction on the horizontal position
of the observer. The offset is a genuine lattice point of the closed edge. -/
theorem visible_signed_edge (C L D : ℕ) (B : ℤ) (hL : (6*C+4).factorial ≤ L)
    (hD : 0 < D) (ratio : D ≤ C*L) :
    ∃ x : ℤ, B ≤ x ∧ x ≤ B+L ∧ Int.gcd x D = 1 := by
  let r := B % (D : ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hD.ne')
  obtain ⟨x,hlo,hhi,hcop⟩ := visible_long_edge C L r.toNat D hL hD ratio
  have hr' : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  have hb : r+(D:ℤ)*(B/D) = B := Int.emod_add_mul_ediv _ _
  refine ⟨(x:ℤ)+(D:ℤ)*(B/D), ?_, ?_, ?_⟩
  · have : (r.toNat : ℤ) ≤ (x:ℤ) := by exact_mod_cast hlo
    omega
  · have : (x:ℤ) ≤ (r.toNat : ℤ)+L := by exact_mod_cast hhi
    omega
  · simpa [Int.gcd_add_mul_left_left, Int.gcd_natCast_natCast] using hcop.gcd_eq_one

#print axioms visible_signed_edge


private theorem unimodular_primitive (u v s t a b : ℤ)
    (det : u*t-v*s=1) (h : Int.gcd a b = 1) :
    Int.gcd (a*u+b*s) (a*v+b*t) = 1 := by
  obtain ⟨r,q,bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨r*t-q*v,q*u-r*s,?_⟩
  calc
    _ = (r*a+q*b)*(u*t-v*s) := by ring
    _ = 1 := by rw [bez, det, one_mul]

/-- In the lattice basis U=(u,v), V=(s,t), take an edge from the origin
to L*U and an observer a*U+D*V. A long enough edge at bounded aspect
ratio always contains a visible lattice point. The conclusion uses the
original ambient coordinates. Translation of both objects cancels. -/
theorem visible_from_observer (u v s t a : ℤ) (C L D : ℕ)
    (det : u*t-v*s=1) (hL : (6*C+4).factorial ≤ L)
    (hD : 0 < D) (ratio : D ≤ C*L) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ L ∧
      Int.gcd (j*u-(a*u+D*s)) (j*v-(a*v+D*t)) = 1 := by
  obtain ⟨x,hx,hLx,hg⟩ := visible_signed_edge C L D (-a) hL hD ratio
  have hneg : Int.gcd x (-(D:ℤ)) = 1 := by simpa using hg
  refine ⟨a+x,by omega,by omega,?_⟩
  convert unimodular_primitive u v s t x (-(D:ℤ)) det hneg using 1; ring_nf

#print axioms visible_from_observer


/-- Every sufficiently large dilation of a fixed polygon has a visible
boundary point from every interior lattice observer. Coordinates are
normalized so one boundary edge contains the unit horizontal segment and
the polygon lies above it. A bounded polygon admits a fixed height bound C.
Membership in the dilation is written after division by its positive scale. -/
theorem large_dilates (P : Set (ℝ × ℝ)) (C : ℕ)
    (edge : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t,0) ∈ frontier P)
    (height : ∀ z ∈ interior P, 0 < z.2 ∧ z.2 ≤ (C:ℝ))
    (k : ℕ) (hk : (6*C+4).factorial ≤ k) (M : ℤ × ℤ)
    (hM : ((M.1:ℝ)/k,(M.2:ℝ)/k) ∈ interior P) :
    ∃ B : ℤ × ℤ, ((B.1:ℝ)/k,(B.2:ℝ)/k) ∈ frontier P ∧
      Int.gcd (B.1-M.1) (B.2-M.2) = 1 := by
  have hkpos : 0 < k := (Nat.factorial_pos _).trans_le hk
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hkpos
  obtain ⟨hpos, hmax⟩ := height _ hM
  change 0 < (M.2:ℝ)/(k:ℝ) at hpos
  change (M.2:ℝ)/(k:ℝ) ≤ C at hmax
  have hMz : (0:ℤ) < M.2 := by exact_mod_cast (div_pos_iff_of_pos_right hkR).mp hpos
  have hD : (M.2.toNat : ℤ) = M.2 := Int.toNat_of_nonneg hMz.le
  have hposN : 0 < M.2.toNat := by omega
  have hboundZ : M.2 ≤ (C:ℤ)*k := by exact_mod_cast (div_le_iff₀ hkR).mp hmax
  have hbound : M.2.toNat ≤ C*k := by
    exact_mod_cast (show (M.2.toNat:ℤ) ≤ (C:ℤ)*k by omega)
  obtain ⟨j,hj,hjk,hvis⟩ := visible_from_observer 1 0 0 1 M.1 C k M.2.toNat
    (by decide) hk hposN hbound
  refine ⟨(j,0), ?_, ?_⟩
  · simpa using edge ((j:ℝ)/k) (div_nonneg (by exact_mod_cast hj) hkR.le)
      ((div_le_one hkR).mpr (by exact_mod_cast hjk))
  · simpa [hD] using hvis

#print axioms large_dilates


/-- Bound the number of cases left for each prescribed finite set of edge
directions. Work in a unimodular basis with a longest edge horizontal. If the
other vertical components of unit edge directions have magnitude at most S,
their upward increments are at most S*L. This bound suffices for the hull. -/
theorem visible_bounded_directions (N S L : ℕ) (v : ℕ → ℝ × ℝ)
    (start : (v 0).2 = 0)
    (increments : ∀ i < N, (v (i+1)).2 - (v i).2 ≤ (S:ℝ)*L)
    (P : Set (ℝ × ℝ)) (shape : P = convexHull ℝ (Set.range (fun i : Fin (N+1) => v i)))
    (edge : ∀ j : ℤ, 0 ≤ j → j ≤ L → ((j:ℝ),0) ∈ frontier P)
    (long : (6*(N*S)+4).factorial ≤ L)
    (M : ℤ × ℤ) (inside : ((M.1:ℝ),(M.2:ℝ)) ∈ interior P) (above : 0 < M.2) :
    ∃ B : ℤ × ℤ, ((B.1:ℝ),(B.2:ℝ)) ∈ frontier P ∧
      Int.gcd (B.1-M.1) (B.2-M.2) = 1 := by
  have pathBound : ∀ i ≤ N, (v i).2 ≤ (i:ℝ)*((S:ℝ)*L) := by
    intro i
    induction i with
    | zero => simp [start]
    | succ i ih =>
      intro hi
      have hi' : i < N := by omega
      have h := ih hi'.le
      have h' := increments i hi'
      push_cast
      linarith
  let top : ℝ := (N:ℝ)*((S:ℝ)*L)
  have vertices : Set.range (fun i : Fin (N+1) => v i) ⊆ {z : ℝ × ℝ | z.2 ≤ top} := by
    rintro _ ⟨i,rfl⟩
    apply (pathBound i (by omega)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (i:ℕ) ≤ N by omega)) (by positivity)
  have half : Convex ℝ {z : ℝ × ℝ | z.2 ≤ top} :=
    convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear top
  have hm := interior_subset inside
  rw [shape] at hm
  have upper : (M.2:ℝ) ≤ top := convexHull_min vertices half hm
  change (M.2:ℝ) ≤ (N:ℝ)*((S:ℝ)*L) at upper
  have bound : M.2 ≤ (N:ℤ)*((S:ℤ)*L) := by exact_mod_cast upper
  have hmnat := Int.toNat_of_nonneg above.le
  have natbound : M.2.toNat ≤ (N*S)*L := by
    exact_mod_cast (show (M.2.toNat:ℤ) ≤ ((N:ℤ)*S)*L by rw [hmnat, mul_assoc]; exact bound)
  obtain ⟨j,h0,hL,hg⟩ := visible_from_observer 1 0 0 1 M.1 (N*S) L M.2.toNat
    (by decide) long (by omega) natbound
  exact ⟨(j,0), by simpa using edge j h0 hL, by simpa [hmnat] using hg⟩

#print axioms visible_bounded_directions

end LDJAI.Visibility
