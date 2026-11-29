import OMAStatements.S_oeis_a123365
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Cubic residue counts in OEIS A123365

The characterization in the registered conjecture holds for every squarefree
modulus and every modulus with at most two distinct prime factors. Every
possible even exception has at least eleven prime factors, all congruent to
two modulo three, all occurring to at least the second power. Its exact
exponent of two is 4, 7, 10, or another integer in the same progression.

See CubeCounts.md for the arguments, classical formulas and prior work.
-/

namespace CubeCounts

open OMA.S_oeis_a123365

/-- A cubic residue modulo a product of coprime moduli is a pair of independent cubic residues. -/
def cubePair {m n : ℕ} (h : m.Coprime n) :
    Set.range (fun x : ZMod (m*n) => x^3) ≃
      Set.range (fun x : ZMod m => x^3) × Set.range (fun x : ZMod n => x^3) := by
  let e := ZMod.chineseRemainder h
  refine {
    toFun := fun x => (⟨(e x.val).1, ?_⟩, ⟨(e x.val).2, ?_⟩)
    invFun := fun x => ⟨e.symm (x.1.val, x.2.val), ?_⟩
    left_inv := fun x => by simp
    right_inv := fun x => by simp }
  · obtain ⟨z,hz⟩ := x.property
    exact ⟨(e z).1, by simp [←hz]⟩
  · obtain ⟨z,hz⟩ := x.property
    exact ⟨(e z).2, by simp [←hz]⟩
  · obtain ⟨z,hz⟩ := x.1.property
    obtain ⟨w,hw⟩ := x.2.property
    exact ⟨e.symm (z,w), by apply e.injective; simp [←hz,←hw]⟩

theorem cubes_mul {m n : ℕ} (h : m.Coprime n) :
    cubes (m*n) = cubes m * cubes n :=
  (Nat.card_congr (cubePair h)).trans (Nat.card_prod _ _)

end CubeCounts

namespace OMA.S_oeis_a123365

/-- Over these moduli every nonunit cubes to zero. The remaining cubes form
the image of cubing the cyclic group of units. -/
private theorem cubes_of_nonunit_cube_zero {n : ℕ} [NeZero n] [Nontrivial (ZMod n)]
    [IsCyclic (ZMod n)ˣ] (z : ∀ x : ZMod n, ¬IsUnit x → x^3=0) :
    cubes n = n.totient / n.totient.gcd 3 + 1 := by
  classical
  let H := (powMonoidHom 3 : (ZMod n)ˣ →* (ZMod n)ˣ).range
  let val : (ZMod n)ˣ → ZMod n := Units.val
  have image : (Set.range fun x : ZMod n => x^3) = insert 0 (val '' (H : Set (ZMod n)ˣ)) := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      by_cases unit : IsUnit x
      · obtain ⟨u,rfl⟩ := unit
        exact Or.inr ⟨u^3,⟨u,rfl⟩,rfl⟩
      · exact Or.inl (z x unit)
    · rintro (rfl|⟨u,⟨v,rfl⟩,rfl⟩)
      · exact ⟨0,by simp⟩
      · exact ⟨v,rfl⟩
  have absent : 0 ∉ val '' (H : Set (ZMod n)ˣ) :=
    fun ⟨u,_,eq⟩ => u.ne_zero eq
  have unitcard : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [cubes, Nat.card_coe_set_eq, image, Set.ncard_insert_of_notMem absent,
    Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq]
  change Nat.card H + 1 = _
  rw [show Nat.card H = _ from IsCyclic.card_powMonoidHom_range (G := (ZMod n)ˣ) 3, unitcard]

/-- Exact count of cubic residues modulo a prime, including zero. -/
theorem cubes_prime {p : ℕ} (hp : p.Prime) :
    cubes p = (p-1) / (p-1).gcd 3 + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := cubes_of_nonunit_cube_zero (n:=p) (fun x hx => by
    have zero : x=0 := by_contra (fun h => hx (isUnit_iff_ne_zero.mpr h))
    simp [zero])
  simpa [Nat.totient_prime hp] using h

/-- The nonunits modulo a prime square are multiples of p and have cube zero. -/
private theorem nonunit_cube_zero_prime_sq {p : ℕ} (hp : p.Prime)
    (x : ZMod (p^2)) (hx : ¬IsUnit x) : x^3=0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  have div : p ∣ x.val := by
    by_contra bad
    exact hx ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr bad)
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact (pow_dvd_pow_of_dvd div 2).trans (pow_dvd_pow x.val (by decide : 2 ≤ 3))

theorem cubes_prime_square {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) :
    cubes (p^2) = (p*(p-1)) / ((p*(p-1)).gcd 3) + 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Nontrivial (ZMod (p^2)) := ZMod.nontrivial_iff.mpr (by
    have := hp.one_lt
    nlinarith)
  let : IsCyclic (ZMod (p^2))ˣ := ZMod.isCyclic_units_of_prime_pow p hp p2 2
  have h := cubes_of_nonunit_cube_zero (nonunit_cube_zero_prime_sq hp)
  simpa [Nat.totient_prime_pow_succ hp] using h

theorem prime_square_cube_obstruction {p : ℕ} (hp : p.Prime) (one : p % 3 = 1) :
    3 * cubes (p^2) < p^2 := by
  have p2 : p ≠ 2 := by omega
  have three : 3 ∣ p-1 := by omega
  have gcd : (p*(p-1)).gcd 3 = 3 := Nat.gcd_eq_right (dvd_mul_of_dvd_right three p)
  rw [cubes_prime_square hp p2, gcd, Nat.mul_add, Nat.mul_div_cancel' (dvd_mul_of_dvd_right three p)]
  have enough := hp.two_le
  have pbig : 3 < p := by omega
  have eq : (p-1)+1=p := by omega
  nlinarith

end OMA.S_oeis_a123365

namespace CubeCounts
open OMA.S_oeis_a123365

/- Projection lemma credited to @Aryan-Poonacha in the Left to Solve A123365 notes, 28 November 2026. -/
theorem cubes_mul_le (b t : ℕ) [NeZero b] [NeZero t] :
    cubes (b*t) ≤ cubes b * t := by
  let R (m : ℕ) := Set.range fun x : ZMod m => x^3
  let π := ZMod.castHom (dvd_mul_right b t) (ZMod b)
  let f (x : R (b*t)) : R b × Fin t :=
    (⟨π x.val, by obtain ⟨y, hy⟩ := x.property; exact ⟨π y, (map_pow π y 3).symm.trans (congrArg π hy)⟩⟩,
     ⟨x.val.val / b, (Nat.div_lt_iff_lt_mul (NeZero.pos b)).2 (by simpa [Nat.mul_comm] using x.val.val_lt)⟩)
  have hi : Function.Injective f := by
    intro x y he
    have hr := congrArg (fun z : R b × Fin t => z.1.val.val) he
    have hq := congrArg (fun z : R b × Fin t => z.2.val) he
    change (π x.val).val = (π y.val).val at hr
    change x.val.val / b = y.val.val / b at hq
    simp only [π, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at hr
    apply Subtype.ext
    apply ZMod.val_injective
    calc
      _ = x.val.val % b + b * (x.val.val / b) := (Nat.mod_add_div _ _).symm
      _ = y.val.val % b + b * (y.val.val / b) := by rw [hr,hq]
      _ = _ := Nat.mod_add_div _ _
  simpa only [cubes, Nat.card_prod, Nat.card_fin, R] using Nat.card_le_card_of_injective f hi

theorem excludes_multiples (b t : ℕ) [NeZero b] [NeZero t] (h : 3*cubes b ≤ b) :
    3*cubes (b*t) ≠ b*t+2 := by
  have h₁ := Nat.mul_le_mul_left 3 (cubes_mul_le b t)
  have h₂ := Nat.mul_le_mul_right t h
  rw [Nat.mul_assoc] at h₂
  omega

end CubeCounts

namespace CubeCounts

open OMA.S_oeis_a123365

theorem cubes_one : cubes 1 = 1 := by
  unfold cubes
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

theorem cubes_le {n : ℕ} (hn : 0<n) : cubes n ≤ n := by
  let : NeZero n := ⟨hn.ne'⟩
  calc
    cubes n ≤ Nat.card (ZMod n) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = n := by rw [Nat.card_eq_fintype_card, ZMod.card]

theorem split_prime_count {p : ℕ} (hp : p.Prime) (split : p%3=1) :
    3*cubes p=p+2 := by
  have hd : 3 ∣ p-1 := by omega
  rw [cubes_prime hp, Nat.gcd_eq_right hd, Nat.mul_add, Nat.mul_div_cancel' hd]
  have := hp.two_le
  omega

theorem other_prime_count {p : ℕ} (hp : p.Prime) (other : p%3≠1) : cubes p=p := by
  have nd : ¬3∣p-1 := by have := hp.two_le; omega
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr nd).symm
  rw [cubes_prime hp, cop.gcd_eq_one, Nat.div_one]
  have := hp.two_le
  omega

private def Profile (n : ℕ) : Prop :=
  cubes n=n ∨ (∃ p r : ℕ, p.Prime ∧ p%3=1 ∧ n=p*r ∧ 3*cubes n=(p+2)*r) ∨ 3*cubes n ≤ n

private theorem two_split_small {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (p+2)*(q+2) ≤ 3*(p*q) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hq
  nlinarith

private theorem prof_mul {p r : ℕ} (hp : p.Prime) (cop : p.Coprime r)
    (old : Profile r) : Profile (p*r) := by
  unfold Profile at *
  rw [cubes_mul cop]
  by_cases hs : p%3=1
  · have c := split_prime_count hp hs
    rcases old with h | ⟨q,d,hq,hqs,rfl,oldc⟩ | h
    · exact Or.inr (Or.inl ⟨p,r,hp,hs,rfl,by rw [h,←Nat.mul_assoc,c]⟩)
    · right; right
      have p3 : 3≤p := by have := hp.two_le; omega
      have q3 : 3≤q := by have := hq.two_le; omega
      have bd := Nat.mul_le_mul_right d (two_split_small p3 q3)
      have join : 3*(3*(cubes p*cubes (q*d))) = ((p+2)*(q+2))*d := by
        calc
          _ = (3*cubes p)*(3*cubes (q*d)) := by ring
          _ = _ := by rw [c,oldc]; ring
      nlinarith
    · right; right
      calc
        3*(cubes p*cubes r) = cubes p*(3*cubes r) := by ring
        _ ≤ p*r := Nat.mul_le_mul (cubes_le hp.pos) h
  · rw [other_prime_count hp hs]
    rcases old with h | ⟨q,d,hq,hqs,hr,hc⟩ | h
    · exact Or.inl (congrArg (p*·) h)
    · right; left
      exact ⟨q,p*d,hq,hqs,by rw [hr]; ring,by calc
        3*(p*cubes r) = p*(3*cubes r) := by ring
        _ = (q+2)*(p*d) := by rw [hc]; ring⟩
    · right; right
      calc
        3*(p*cubes r) = p*(3*cubes r) := by ring
        _ ≤ p*r := Nat.mul_le_mul_left _ h

private theorem squarefree_profile {n : ℕ} (sq : Squarefree n) : Profile n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact one ▸ Or.inl cubes_one
    have pos := Nat.pos_of_ne_zero sq.ne_zero
    obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd one
    subst n
    have restpos : 0<r := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) pos
    have small : r<p*r := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt restpos
    exact prof_mul hp (Nat.coprime_iff_isRelPrime.mpr (.of_squarefree_mul sq))
      (ih r small sq.of_mul_right)

theorem split_prime_mod_six {p : ℕ} (hp : p.Prime) (split : p%3=1) : p%6=1 := by
  have neq : p≠2 := by omega
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two neq
  omega

/-- The complete characterization in A123365 for every squarefree modulus. -/
theorem squarefree_classification {n : ℕ} (sq : Squarefree n) :
    3*cubes n=n+2 ↔ n=1 ∨ (n.Prime ∧ n%6=1) := by
  constructor
  · intro eq
    rcases squarefree_profile sq with h | ⟨p,r,hp,hs,rfl,h⟩ | h
    · left; omega
    · right
      have r1 : r=1 := by nlinarith
      simpa [r1] using And.intro hp (split_prime_mod_six hp hs)
    · omega
  · rintro (rfl|⟨hp,hs⟩)
    · rw [cubes_one]
    · exact split_prime_count hp (by omega)

end CubeCounts

namespace CubeCounts

/-- A defect between q²t−t and q²t−1 cannot balance the contribution of
a split prime to the count of cubes modulo q³t. -/
theorem mixed_large_impossible {p q c d t : ℕ} (hq : 2≤q) (hq3 : q%3=2)
    (hp3 : p%3=1)
    (size : c+d=q^3*t) (lower : q^2*t ≤ d+t) (upper : d<q^2*t) :
    (p+2)*c ≠ p*(q^3*t)+2 := by
  intro eq
  have comp : (p+2)*d+2 = 2*(q^3*t) := by rw [←size] at eq ⊢; nlinarith
  have dsmall : d+1≤q^2*t := upper
  have left : 2*q < p+2 := by
    by_contra! bad
    have first := Nat.mul_le_mul_right d bad
    have second := Nat.mul_le_mul_left (2*q) dsmall
    nlinarith
  have right : p+2 < 2*q+2 := by
    by_contra! bad
    have first := Nat.mul_le_mul_right d bad
    have second := Nat.mul_le_mul_left (2*q+2) lower
    have term : 2*q+2 ≤ 2*q^2 := by nlinarith [Nat.mul_le_mul_right q hq]
    have third := Nat.mul_le_mul_right t term
    nlinarith
  omega

theorem mixed_square_impossible {p q c : ℕ} (hp : p.Prime) (hq : 2≤q)
    (h : c+q=q^2+1) : (p+2)*c ≠ p*q^2+2 := by
  intro eq
  have mul : (q-1)*p = (q-1)*(2*q) := by
    have a : q-1+1=q := by omega
    nlinarith [congrArg (· * p) h, congrArg (· * p) a, congrArg (· * (2*q)) a]
  have same : p=2*q := Nat.eq_of_mul_eq_mul_left (by omega) mul
  have twod : 2 ∣ p := ⟨q,same⟩
  rcases hp.eq_one_or_self_of_dvd 2 twod with bad|bad <;> omega

/-- Two distinct nonsplit prime bases each contribute all their units and zero.
The resulting count exceeds the value required in A123365. -/
theorem two_unit_counts {p q a b u v : ℕ} (hp : 2≤p) (hq : 2≤q) (neq : p≠q)
    (lo₁ : (p-1)*a+1 ≤ u) (lo₂ : (q-1)*b+1 ≤ v) :
    (p*a)*(q*b)+2 < 3*(u*v) := by
  have arith (x y : ℕ) (hx : 2≤x) (hy : 3≤y) : x*y ≤ 3*((x-1)*(y-1)) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hy
    have l : 2+i-1=1+i := by omega
    have r : 3+j-1=2+j := by omega
    rw [l,r]; nlinarith
  have main : p*q ≤ 3*((p-1)*(q-1)) := by
    by_cases h3 : 3≤q
    · exact arith p q hp h3
    · simpa [Nat.mul_comm] using arith q p hq (by omega)
  have scaled := Nat.mul_le_mul_right (a*b) main
  have product := Nat.mul_le_mul lo₁ lo₂
  nlinarith

end CubeCounts

namespace OMA.S_oeis_a123365

private def unitResidues (n : ℕ) : Set (ZMod n) := Set.range (Units.val : (ZMod n)ˣ → ZMod n)

private theorem unitResidues_card (n : ℕ) [NeZero n] : (unitResidues n).ncard = n.totient := by
  rw [unitResidues, Set.ncard_range_of_injective Units.val_injective,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem inert_unit_cubes {q a : ℕ} (hq : q.Prime) (hm : q%3=2) :
    unitResidues (q^(a+1)) ⊆ Set.range fun x : ZMod (q^(a+1)) => x^3 := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have card : Nat.card (ZMod (q^(a+1)))ˣ = q^a*(q-1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hq]
  have co : (Nat.card (ZMod (q^(a+1)))ˣ).Coprime 3 := by
    rw [card, Nat.coprime_mul_iff_left]
    have h₁ : ¬3 ∣ q := by omega
    have h₂ : ¬3 ∣ q-1 := by omega
    exact ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr h₁).symm.pow_left a,
      (Nat.prime_three.coprime_iff_not_dvd.mpr h₂).symm⟩
  rintro u ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := (powCoprime co).surjective v
  exact ⟨w, congrArg Units.val hw⟩

theorem cubes_inert_prime {q : ℕ} (hq : q.Prime) (hm : q%3=2) : cubes q=q := by
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ q-1 by omega)).symm.gcd_eq_one
  rw [cubes_prime hq, cop, Nat.div_one]
  have := hq.pos
  omega

theorem cubes_inert_unit_lower {q a : ℕ} (hq : q.Prime) (hm : q%3=2) :
    (q^(a+1)).totient+1 ≤ cubes (q^(a+1)) := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Nontrivial (ZMod (q^(a+1))) := ZMod.nontrivial_iff.mpr
    (Nat.ne_of_gt (one_lt_pow₀ hq.one_lt (by omega)))
  have includeZero : insert 0 (unitResidues (q^(a+1))) ⊆
      Set.range fun x : ZMod (q^(a+1)) => x^3 := by
    rintro x (rfl|h)
    · exact ⟨0,by simp⟩
    · exact inert_unit_cubes hq hm h
  have zeroAbsent : 0 ∉ unitResidues (q^(a+1)) := fun ⟨u,h⟩ => u.ne_zero h
  simpa only [cubes, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem zeroAbsent,
    unitResidues_card] using Set.ncard_le_ncard includeZero

theorem cubes_inert_square {q : ℕ} (hq : q.Prime) (hm : q%3=2) :
    cubes (q^2)=q^2-q+1 := by
  by_cases two : q=2
  · subst q
    let read : (Set.range fun x : ZMod 4 => x^3) ≃
        {x // x ∈ (Finset.univ.image fun x : ZMod 4 => x^3)} :=
      Equiv.setCongr (by ext; simp)
    change Nat.card (Set.range fun x : ZMod 4 => x^3) = 3
    rw [Nat.card_congr read, Nat.card_eq_fintype_card]
    decide +kernel
  have qco := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ q by omega)).symm
  have q1co := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ q-1 by omega)).symm
  rw [cubes_prime_square hq two, (Nat.coprime_mul_iff_left.mpr ⟨qco,q1co⟩).gcd_eq_one, Nat.div_one,
    Nat.mul_sub, Nat.mul_one, pow_two]

/-- The cube of a nonunit is divisible by q³, so lies among at most q^b residues. -/
private theorem inert_upper {q b : ℕ} (hq : q.Prime) :
    cubes (q^(b+3)) ≤ (q^(b+3)).totient + q^b := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let scaled : Fin (q^b) → ZMod (q^(b+3)) := fun i => ((q^3*i.val : ℕ) : ZMod (q^(b+3)))
  have image : (Set.range fun x : ZMod (q^(b+3)) => x^3) ⊆ unitResidues (q^(b+3)) ∪ Set.range scaled := by
    rintro x ⟨v,rfl⟩
    by_cases unit : IsUnit v
    · obtain ⟨u,rfl⟩ := unit
      exact Or.inl ⟨u^3,rfl⟩
    · right
      have qdvd : q ∣ v.val := by
        by_contra no
        apply unit
        rw [← ZMod.natCast_zmod_val v]
        exact (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by omega : 0 < b+3)).mpr no
      obtain ⟨t,ht⟩ := qdvd
      refine ⟨⟨t^3 % q^b, Nat.mod_lt _ (pow_pos hq.pos _)⟩,?_⟩
      change ((q^3 * (t^3 % q^b) : ℕ) : ZMod (q^(b+3))) = v^3
      rw [← ZMod.natCast_zmod_val v, ht, ← Nat.cast_pow, mul_pow]
      have vanish : ((q^3*q^b : ℕ) : ZMod (q^(b+3))) = 0 := by
        rw [← pow_add, show 3+b=b+3 by omega, ZMod.natCast_self]
      have decomp := Nat.mod_add_div (t^3) (q^b)
      calc
        _ = ((q^3*(t^3%q^b) + (q^3*q^b)*(t^3/q^b) : ℕ) : ZMod (q^(b+3))) := by
          rw [Nat.cast_add, Nat.cast_mul (q^3*q^b), vanish, zero_mul, add_zero]
        _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_add, decomp]
  have cardRange : (Set.range scaled).ncard ≤ q^b := by
    rw [← Set.image_univ]
    simpa using Set.ncard_image_le (s := Set.univ) (f := scaled)
  calc
    _ ≤ (unitResidues (q^(b+3)) ∪ Set.range scaled).ncard := Set.ncard_le_ncard image
    _ ≤ _ := (Set.ncard_union_le _ _).trans (by rw [unitResidues_card]; omega)

theorem cubes_inert_power_bounds {q a : ℕ} (hq : q.Prime) (hm : q%3=2) (ha : 3≤a) :
    q^a-q^(a-1)+1 ≤ cubes (q^a) ∧ cubes (q^a) ≤ q^a-q^(a-1)+q^(a-3) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' ha
  have tot : (q^(b+3)).totient = q^(b+3) - q^(b+2) := by
    rw [Nat.totient_prime_pow_succ hq (b+2), Nat.mul_sub, Nat.mul_one, ← pow_succ]
  simpa [tot] using And.intro (cubes_inert_unit_lower (a:=b+2) hq hm) (inert_upper (b:=b) hq)

end OMA.S_oeis_a123365

namespace CubeCounts
open OMA.S_oeis_a123365

private def unitSet (n : ℕ) := Set.range (Units.val : (ZMod n)ˣ → ZMod n)
private def cubeSet (n : ℕ) := Set.range (fun x : ZMod n => x^3)

private theorem unitSet_card (n : ℕ) [NeZero n] : (unitSet n).ncard = n.totient := by
  rw [unitSet, Set.ncard_range_of_injective Units.val_injective,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem unitSet_subset {n : ℕ} [NeZero n] (h : n.totient.Coprime 3) :
    unitSet n ⊆ cubeSet n := by
  have card : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := (powCoprime (card ▸ h : (Nat.card (ZMod n)ˣ).Coprime 3)).surjective u
  exact ⟨v,congrArg Units.val hv⟩

theorem inert_totient_coprime {n : ℕ} (hn : 0<n) (h : ∀ q ∈ n.primeFactors, q%3=2) :
    n.totient.Coprime 3 := by
  rw [Nat.totient_eq_prod_factorization hn.ne']
  apply Nat.Coprime.prod_left
  intro q hq
  have hm := h q hq
  exact Nat.coprime_mul_iff_left.mpr ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr
    (show ¬3 ∣ q by omega)).symm.pow_left _, (Nat.prime_three.coprime_iff_not_dvd.mpr
    (show ¬3 ∣ q-1 by omega)).symm⟩

theorem inert_totient_obstruction {n : ℕ} (hn : 1<n) (h : ∀ q ∈ n.primeFactors, q%3=2)
    (hit : 3*cubes n=n+2) : 3*n.totient < n := by
  let : NeZero n := ⟨by omega⟩
  let : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have includeZero : insert 0 (unitSet n) ⊆ cubeSet n := by
    rintro _ (rfl|hx)
    · exact ⟨0,by simp⟩
    · exact unitSet_subset (inert_totient_coprime (by omega) h) hx
  have zeroAbsent : 0 ∉ unitSet n := fun ⟨u,eq⟩ => u.ne_zero eq
  have card := Set.ncard_le_ncard includeZero
  rw [Set.ncard_insert_of_notMem zeroAbsent, unitSet_card] at card
  change n.totient+1 ≤ cubes n at card
  omega

/-- Multiplication by q³ carries residues mod q^b injectively into residues mod q^(b+3). -/
private def scaleCubes (q b : ℕ) (x : ZMod (q^b)) : ZMod (q^(b+3)) :=
  ((q^3*x.val : ℕ) : ZMod (q^(b+3)))

private theorem scaleCubes_inj {q b : ℕ} (hq : 0<q) : Function.Injective (scaleCubes q b) := by
  let : NeZero q := ⟨hq.ne'⟩
  intro x y eq
  have bound (v : ZMod (q^b)) : q^3*v.val < q^(b+3) := by
    rw [show b+3=3+b by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left v.val_lt (pow_pos hq _)
  have inj := congrArg ZMod.val eq
  change (((q^3*x.val : ℕ) : ZMod (q^(b+3)))).val = (((q^3*y.val : ℕ) : ZMod (q^(b+3)))).val at inj
  rw [ZMod.val_natCast_of_lt (bound _), ZMod.val_natCast_of_lt (bound _)] at inj
  exact ZMod.val_injective (q^b) (Nat.eq_of_mul_eq_mul_left (pow_pos hq _) inj)

private theorem scale_rep {q b t : ℕ} (hq : 0<q) :
    scaleCubes q b (t : ZMod (q^b)) = ((q^3*t : ℕ) : ZMod (q^(b+3))) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [scaleCubes, ZMod.val_natCast]
  have vanish : ((q^3*q^b : ℕ) : ZMod (q^(b+3))) = 0 := by
    rw [← pow_add, show 3+b=b+3 by omega, ZMod.natCast_self]
  calc
    _ = ((q^3*(t%q^b) + (q^3*q^b)*(t/q^b) : ℕ) : ZMod (q^(b+3))) := by
      rw [Nat.cast_add, Nat.cast_mul (q^3*q^b), vanish, zero_mul, add_zero]
    _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

theorem inert_power_recurrence {q : ℕ} (hq : q.Prime) (hm : q%3=2) (b : ℕ) :
    cubes (q^(b+3)) = (q^(b+3)).totient + cubes (q^b) := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  let units := unitSet (q^(b+3))
  let multiples := scaleCubes q b '' cubeSet (q^b)
  have unitCubes : units ⊆ cubeSet (q^(b+3)) :=
    unitSet_subset (inert_totient_coprime (pow_pos hq.pos _) (by
      intro p hp
      have ep : p=q := by simpa [Nat.primeFactors_prime_pow (by omega : b+3≠0) hq] using hp
      rwa [ep]))
  have unionEq : cubeSet (q^(b+3)) = units ∪ multiples := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      by_cases uv : IsUnit v
      · obtain ⟨u,rfl⟩ := uv
        exact Or.inl ⟨u^3,rfl⟩
      · have qdiv : q ∣ v.val := by
          by_contra bad
          apply uv
          rw [← ZMod.natCast_zmod_val v]
          exact (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by omega : 0<b+3)).mpr bad
        obtain ⟨t,ht⟩ := qdiv
        refine Or.inr ⟨((t^3 : ℕ) : ZMod (q^b)), ⟨t,by simp⟩,?_⟩
        change scaleCubes q b ((t^3 : ℕ) : ZMod (q^b)) = v^3
        rw [scale_rep hq.pos, ← ZMod.natCast_zmod_val v, ht, ← Nat.cast_pow, mul_pow]
    · rintro (hu|⟨_,⟨v,rfl⟩,rfl⟩)
      · exact unitCubes hu
      · refine ⟨((q*v.val : ℕ) : ZMod (q^(b+3))),?_⟩
        change (((q*v.val : ℕ) : ZMod (q^(b+3))))^3 = scaleCubes q b (v^3)
        conv_rhs => rw [← ZMod.natCast_zmod_val v, ← Nat.cast_pow, scale_rep hq.pos]
        rw [← Nat.cast_pow, mul_pow]
  have disj : Disjoint units multiples := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu⟩ ⟨y,_,rfl⟩
    have isunit : IsUnit (((q^3*y.val : ℕ) : ZMod (q^(b+3)))) := by
      change IsUnit (scaleCubes q b y)
      rw [← hu]
      exact u.isUnit
    have non := (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by omega : 0<b+3)).mp isunit
    exact non (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 3≠0)) y.val)
  change (cubeSet (q^(b+3))).ncard = _
  rw [unionEq, Set.ncard_union_eq disj]
  change (unitSet (q^(b+3))).ncard + (scaleCubes q b '' cubeSet (q^b)).ncard = _
  rw [unitSet_card, Set.ncard_image_of_injective _ (scaleCubes_inj hq.pos)]
  rfl

end CubeCounts

namespace CubeCounts
open OMA.S_oeis_a123365

/-- A lower bound on the proportion of cubic residues at any power of an inert prime. -/
theorem inert_density_nat {q : ℕ} (hq : q.Prime) (hm : q%3=2) (a : ℕ) :
    q^(a+2) ≤ (q^2+q+1)*cubes (q^a) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 => simp [cubes_one]; omega
    | 1 =>
      simp only [pow_one, cubes_inert_prime hq hm]
      ring_nf
      omega
    | 2 =>
      rw [cubes_inert_square hq hm]
      have qpos := hq.pos
      obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
      rw [hr]
      have sub : (r+1)^2-(r+1)=r*(r+1) := by
        have id : (r+1)^2=r*(r+1)+(r+1) := by ring
        omega
      rw [sub]
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega
    | b+3 =>
      rw [inert_power_recurrence hq hm, Nat.totient_prime_pow_succ hq (b+2), Nat.mul_add]
      have prev := ih b (by omega)
      have iter : q^(b+3+2) = (q^2+q+1)*(q^(b+2)*(q-1)) + q^(b+2) := by
        obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
        simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one]
        ring
      omega

private def ratio (p : ℕ) : ℚ := (p:ℚ)^2 / ((p:ℚ)^2 + p + 1)

private theorem ratio_nonneg (p : ℕ) : 0 ≤ ratio p := by unfold ratio; positivity

private theorem ratio_mono {p q : ℕ} (le : p≤q) : ratio p ≤ ratio q := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have bound : (p:ℚ)≤q := by exact_mod_cast le
  nlinarith [mul_nonneg (sub_nonneg.mpr bound) (show 0≤(p:ℚ)*q+p+q by positivity)]

private theorem local_ratio {q : ℕ} (hq : q.Prime) (hm : q%3=2) (a : ℕ) :
    (q:ℚ)^a * ratio q ≤ cubes (q^a) := by
  unfold ratio
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← pow_add, mul_comm (cubes (q^a) : ℚ)]
  exact_mod_cast inert_density_nat hq hm a

private def smallInert : Finset ℕ := {2,5,11,17,23,29,41,47,53}
private def discount (p : ℕ) : ℚ := if p∈smallInert then ratio p / ratio 59 else 1

private theorem discount_nonneg (p : ℕ) : 0 ≤ discount p := by
  unfold discount
  split
  · exact div_nonneg (ratio_nonneg _) (ratio_nonneg _)
  · norm_num

private theorem smallInert_mem {p : ℕ} (hp : p.Prime) (hm : p%3=2) (lt : p<59) :
    p∈smallInert := by
  have test : ∀ k : Fin 59, k.val.Prime → k.val%3=2 → k.val∈smallInert := by decide +kernel
  exact test ⟨p,lt⟩ hp hm

private theorem density_product_ten (S : Finset ℕ) (pr : ∀ p∈S, p.Prime ∧ p%3=2)
    (size : S.card≤10) : 67/200 ≤ ∏ p∈S,ratio p := by
  let T := S ∩ smallInert
  have full : (∏ p∈smallInert,discount p) ≤ ∏ p∈T,discount p :=
    Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_right
      (fun p _ => discount_nonneg _) (fun p hp _ => by
        have all : ∀ p∈smallInert, discount p≤1 := by decide +kernel
        exact all p hp)
  have neutral : (∏ p∈T,discount p) = ∏ p∈S,discount p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp absent
    have ex : p∉smallInert := fun mem => absent (Finset.mem_inter.mpr ⟨hp,mem⟩)
    simp [discount,ex]
  have fact (p : ℕ) (mem : p∈S) : ratio 59 * discount p ≤ ratio p := by
    by_cases small : p∈smallInert
    · rw [discount, if_pos small]
      have base : ratio 59 ≠ 0 := by decide +kernel
      field_simp
      exact le_rfl
    · have hp := pr p mem
      have ge : 59 ≤ p := Nat.le_of_not_gt fun lt => small (smallInert_mem hp.1 hp.2 lt)
      simpa [discount,small] using ratio_mono ge
  calc
    (67:ℚ)/200 ≤ ratio 59 ^ 10 * (∏ p∈smallInert,discount p) := by decide +kernel
    _ ≤ ratio 59 ^ S.card * (∏ p∈S,discount p) :=
      mul_le_mul (pow_le_pow_of_le_one (ratio_nonneg _) (by decide +kernel) size) (full.trans_eq neutral)
        (Finset.prod_nonneg fun _ _ => discount_nonneg _) (pow_nonneg (ratio_nonneg _) _)
    _ = ∏ p∈S,(ratio 59 * discount p) := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ _ := Finset.prod_le_prod (fun p _ => mul_nonneg (ratio_nonneg _) (discount_nonneg _)) fact

theorem inert_support_lower {n : ℕ} (hn : 1<n) (inert : ∀ p∈n.primeFactors, p%3=2)
    (hit : 3*cubes n=n+2) : 11 ≤ n.primeFactors.card := by
  by_contra! size
  have pos : 0<n := by omega
  have nz := pos.ne'
  have large : 400 < n := by
    by_contra! small
    have test : ∀ k : Fin 401, 1<k.val → (∀ p∈k.val.primeFactors,p%3=2) →
        k.val ≤ 3*k.val.totient := by decide +kernel
    exact (Nat.not_lt_of_ge (test ⟨n,by omega⟩ hn inert)) (inert_totient_obstruction hn inert hit)
  have cubesProdNat := Nat.multiplicative_factorization cubes (fun x y => @cubes_mul x y)
    cubes_one nz
  have cubesProd : (cubes n:ℚ) = ∏ q∈n.primeFactors,(cubes (q^(n.factorization q)):ℚ) := by
    exact_mod_cast cubesProdNat
  have nProd : (n:ℚ) = ∏ q∈n.primeFactors,(q:ℚ)^(n.factorization q) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have density := density_product_ten n.primeFactors (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, inert p hp⟩) (by omega)
  have lowerBound : (n:ℚ) * (67/200) ≤ cubes n := calc
    _ ≤ (n:ℚ) * (∏ p∈n.primeFactors,ratio p) := mul_le_mul_of_nonneg_left density (by positivity)
    _ = ∏ p∈n.primeFactors,(p:ℚ)^(n.factorization p) * ratio p := by
      rw [Finset.prod_mul_distrib, ← nProd]
    _ ≤ _ := by
      rw [cubesProd]
      exact Finset.prod_le_prod (fun p _ => mul_nonneg (by positivity) (ratio_nonneg p))
        (fun p mem => local_ratio (Nat.prime_of_mem_primeFactors mem) (inert p mem) _)
  have hh : (3:ℚ)*(cubes n)=n+2 := by exact_mod_cast hit
  have hl : (400:ℚ)<n := by exact_mod_cast large
  linarith

end CubeCounts

namespace CubeCounts

open OMA.S_oeis_a123365

theorem excludes_divisor {n b : ℕ} (hn : 0<n) (hb : b ∣ n) (bound : 3*cubes b≤b) :
    3*cubes n ≠ n+2 := by
  obtain ⟨t,rfl⟩ := hb
  let : NeZero b := ⟨(Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hn).ne'⟩
  let : NeZero t := ⟨(Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hn).ne'⟩
  exact excludes_multiples b t bound

theorem excludes_split_square {n p : ℕ} (hn : 0<n) (hp : p.Prime) (hs : p%3=1)
    (div : p^2∣n) : 3*cubes n ≠ n+2 :=
  excludes_divisor hn div (prime_square_cube_obstruction hp hs).le

theorem excludes_two_split {n p q : ℕ} (hn : 0<n) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (ps : p%3=1) (qs : q%3=1) (pd : p∣n) (qd : q∣n) :
    3*cubes n ≠ n+2 := by
  have cop := (Nat.coprime_primes hp hq).mpr ne
  apply excludes_divisor hn (cop.mul_dvd_of_dvd_of_dvd pd qd)
  rw [cubes_mul cop]
  have p3 : 3≤p := by have := hp.two_le; omega
  have q3 : 3≤q := by have := hq.two_le; omega
  have factors : 3*(3*(cubes p*cubes q)) = (p+2)*(q+2) := by
    rw [←split_prime_count hp ps,←split_prime_count hq qs]; ring
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le p3
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le q3
  have bd : (p+2)*(q+2) ≤ 3*(p*q) := by rw [hu,hv]; nlinarith
  omega

private theorem unit_lower {q : ℕ} (hq : q.Prime) (hm : q%3=2) (b : ℕ) :
    (q-1)*q^b+1 ≤ cubes (q^(b+1)) := by
  simpa [Nat.totient_prime_pow_succ hq, Nat.mul_comm] using
    cubes_inert_unit_lower (a:=b) hq hm

private theorem excludes_mixed {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ps : p%3=1) (qs : q%3=2) (b : ℕ) :
    3*cubes (p*q^(b+1)) ≠ p*q^(b+1)+2 := by
  have base := Nat.coprime_primes hp hq |>.mpr (show p≠q by omega)
  rw [cubes_mul (base.pow_right _), ←Nat.mul_assoc, split_prime_count hp ps]
  rcases b with _|b
  · rw [pow_one,cubes_inert_prime hq qs]
    have := hq.one_lt
    intro bad; nlinarith
  rcases b with _|b
  · apply mixed_square_impossible hp hq.two_le
    rw [cubes_inert_square hq qs]
    have enough : q≤q^2 := Nat.le_self_pow (by decide) _
    omega
  have h := cubes_inert_power_bounds (a:=b+3) hq qs (by omega)
  have le := cubes_le (pow_pos hq.pos (b+3))
  let c := cubes (q^(b+3))
  let t := q^b
  let d := q^(b+3)-c
  have size : c+d=q^3*t := by
    dsimp [d,c,t]
    rw [←pow_add, Nat.add_comm 3 b]; omega
  have le₁ : q^(b+2) ≤ q^(b+3) := Nat.pow_le_pow_right hq.pos (by omega)
  have lo : q^2*t ≤ d+t := by
    change q^2*q^b ≤ q^(b+3)-c+q^b
    rw [←pow_add, Nat.add_comm 2 b]
    dsimp [c]
    simp only [show b+3-1=b+2 by omega,show b+3-3=b by omega] at h
    omega
  have hi : d < q^2*t := by
    change q^(b+3)-c<q^2*q^b
    rw [←pow_add, Nat.add_comm 2 b]
    dsimp [c]
    simp only [show b+3-1=b+2 by omega,show b+3-3=b by omega] at h
    omega
  have answer := mixed_large_impossible hq.two_le qs ps size lo hi
  simpa only [←pow_add,Nat.add_comm 3 b,t,c] using answer

/-- No number with precisely two different prime divisors satisfies the cubic residue equation. -/
theorem excludes_two_powers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (a b : ℕ) : 3*cubes (p^(a+1)*q^(b+1)) ≠ p^(a+1)*q^(b+1)+2 := by
  let n := p^(a+1)*q^(b+1)
  change 3*cubes n ≠ n+2
  have pos : 0<n := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have pd : p∣n := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have qd : q∣n := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  intro eq
  have nd : ¬3∣n := by omega
  have pm : p%3≠0 := fun h => nd ((Nat.dvd_of_mod_eq_zero h).trans pd)
  have qm : q%3≠0 := fun h => nd ((Nat.dvd_of_mod_eq_zero h).trans qd)
  have pcut (h : p%3=1) : a=0 := by
    by_contra no
    exact excludes_split_square pos hp h
      (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : 2≤a+1)) _) eq
  have qcut (h : q%3=1) : b=0 := by
    by_contra no
    exact excludes_split_square pos hq h
      (dvd_mul_of_dvd_right (pow_dvd_pow q (by omega : 2≤b+1)) _) eq
  by_cases ps : p%3=1
  · by_cases qs : q%3=1
    · exact excludes_two_split pos hp hq ne ps qs pd qd eq
    · exact excludes_mixed hp hq ps (by omega) b (by simpa [n,pcut ps] using eq)
  · by_cases qs : q%3=1
    · exact excludes_mixed hq hp qs (by omega) a (by simpa [n,qcut qs,Nat.mul_comm] using eq)
    · have cop := ((Nat.coprime_primes hp hq).mpr ne).pow_left (a+1)
      have bound := two_unit_counts hp.two_le hq.two_le ne (unit_lower hp (by omega) a)
        (unit_lower hq (by omega) b)
      change 3*cubes (p^(a+1)*q^(b+1)) = _ at eq
      rw [cubes_mul (cop.pow_right (b+1))] at eq
      dsimp [n] at eq
      rw [pow_succ',pow_succ' q] at eq
      rw [←eq] at bound
      exact Nat.lt_irrefl _ (by simpa only [pow_succ'] using bound)

end CubeCounts

namespace CubeCounts

open OMA.S_oeis_a123365

private theorem power_eq {p : ℕ} (hp : p.Prime) (k : ℕ)
    (hit : 3*cubes (p^(k+1))=p^(k+1)+2) : k=0 ∧ p%6=1 := by
  have dp : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
  have nd : ¬3∣p^(k+1) := by omega
  have pm : p%3≠0 := fun h => nd ((Nat.dvd_of_mod_eq_zero h).trans dp)
  by_cases split : p%3=1
  · refine ⟨?_,split_prime_mod_six hp split⟩
    by_contra no
    exact excludes_split_square (pow_pos hp.pos _) hp split
      (pow_dvd_pow p (by omega)) hit
  · have lo := cubes_inert_unit_lower (a:=k) hp (by omega)
    rw [Nat.totient_prime_pow_succ hp] at lo
    have h1 : p≤3*(p-1) := by have := hp.two_le; omega
    have h2 := Nat.mul_le_mul_left (p^k) h1
    rw [pow_succ p k] at hit
    rw [←pow_succ p k] at hit
    have bound : p^(k+1)+2 < 3*cubes (p^(k+1)) := by
      rw [pow_succ p k]
      rw [pow_succ p k] at lo
      nlinarith
    omega

/-- The conjecture holds with unrestricted exponents whenever at most two
different primes divide the modulus. -/
theorem at_most_two_prime_factors {n : ℕ} (pos : 0<n) (few : n.primeFactors.card≤2) :
    3*cubes n=n+2 ↔ n=1 ∨ (n.Prime ∧ n%6=1) := by
  constructor
  · intro hit
    have prod := Nat.prod_primeFactors_pow_factorization pos.ne'
    have facts {p : ℕ} (mem : p∈n.primeFactors) :
        p.Prime ∧ 0<n.factorization p := by
      have h := Nat.mem_primeFactors.mp mem
      exact ⟨h.1, h.1.factorization_pos_of_dvd pos.ne' h.2.1⟩
    rcases (show n.primeFactors.card=0 ∨ n.primeFactors.card=1 ∨ n.primeFactors.card=2 by omega) with h|h|h
    · left; simpa [Finset.card_eq_zero.mp h] using prod
    · obtain ⟨p,he⟩ := Finset.card_eq_one.mp h
      obtain ⟨hp,apos⟩ := facts (p:=p) (by simp [he])
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero apos.ne'
      have val : n=p^(a+1) := by simpa [he,ha] using prod
      obtain ⟨a0,good⟩ := power_eq hp a (val ▸ hit)
      right; simpa [val,a0] using And.intro hp good
    · obtain ⟨p,q,ne,he⟩ := Finset.card_eq_two.mp h
      obtain ⟨hp,apos⟩ := facts (p:=p) (by simp [he])
      obtain ⟨hq,bpos⟩ := facts (p:=q) (by simp [he])
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero apos.ne'
      obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero bpos.ne'
      have val : n=p^(a+1)*q^(b+1) := by simpa [he,ne,ha,hb] using prod
      exact (excludes_two_powers hp hq ne a b (val ▸ hit)).elim
  · rintro (rfl|⟨hp,hs⟩)
    · rw [cubes_one]
    · exact split_prime_count hp (by omega)

end CubeCounts

namespace CubeCounts

open OMA.S_oeis_a123365

/-- Nonzero cubes of an odd modulus come in distinct opposite pairs. -/
theorem cubes_odd {n : ℕ} (odd : Odd n) : Odd (cubes n) := by
  classical
  let : NeZero n := ⟨fun eq => by subst n; simp at odd⟩
  let F := Finset.univ.image (fun x : ZMod n => x^3)
  let S := F.erase 0
  have zero : 0∈F := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simp⟩
  have count : F.card=cubes n := by
    rw [cubes,Nat.card_eq_fintype_card,←Set.toFinset_card,Set.toFinset_range]
  have paired : (∑ _x ∈ S, (1:ZMod 2)) = 0 := by
    apply Finset.sum_involution (fun x _ => -x)
    · intros; decide
    · intro x hx _
      exact (ZMod.ne_neg_self odd (Finset.mem_erase.mp hx).1).symm
    · intro a _; exact neg_neg a
    · intro x hx
      obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hx
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp mem
      change -x ∈ (Finset.univ.image (fun z : ZMod n => z^3)).erase 0
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr nz,Finset.mem_image.mpr
        ⟨-z,Finset.mem_univ _,by rw [←hz]; ring⟩⟩
  have card := (ZMod.natCast_eq_zero_iff S.card 2).mp (by simpa using paired)
  have erased : S.card+1=F.card := Finset.card_erase_add_one zero
  rw [←count,Nat.odd_iff]
  omega

/-- A modulus with precisely one factor of two cannot be a solution. -/
theorem twice_odd_excluded {r : ℕ} (odd : Odd r) : 3*cubes (2*r) ≠ 2*r+2 := by
  have cop : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨k,hk⟩ := odd; omega))
  rw [cubes_mul cop, other_prime_count Nat.prime_two (by decide)]
  obtain ⟨j,hj⟩ := cubes_odd odd
  obtain ⟨k,hk⟩ := odd
  omega

/-- Two independent local cube counts bound the size of any split prime. -/
theorem split_size {n p q : ℕ} (hn : 0<n) (hp : p.Prime) (hq : q.Prime)
    (ps : p%3=1) (qs : q%3=2) (pd : p∣n) (qd : q^2∣n)
    (hit : 3*cubes n=n+2) : p+3 ≤ 2*q := by
  have ne : p≠q := by omega
  have cp := ((Nat.coprime_primes hp hq).mpr ne).pow_right 2
  have combined := cp.mul_dvd_of_dvd_of_dvd pd qd
  have notSmall : ¬3*cubes (p*q^2) ≤ p*q^2 := fun h => excludes_divisor hn combined h hit
  rw [cubes_mul cp,←Nat.mul_assoc,split_prime_count hp ps,cubes_inert_square hq qs] at notSmall
  have q2 := hq.two_le
  have sum : q^2-q+q=q^2 := Nat.sub_add_cancel (Nat.le_self_pow (by decide) _)
  have p2 := hp.two_le
  have pOdd := hp.odd_of_ne_two (by omega : p ≠ 2)
  obtain ⟨k,hk⟩ := pOdd
  by_contra! bad
  have big : 2*q+3 ≤ p := by omega
  have key := Nat.mul_le_mul_right (q-1) big
  have sub : q-1+1=q := by omega
  nlinarith [congrArg (· * (2*q+3)) sub, congrArg (· * p) sum,
    congrArg (· * p) sub]

/-- A solution divisible by a prime equal to one modulo three must be odd. -/
theorem odd_of_split_factor {n p : ℕ} (hn : 0<n) (hp : p.Prime) (ps : p%3=1)
    (pd : p∣n) (hit : 3*cubes n=n+2) : Odd n := by
  by_contra nh
  rw [Nat.not_odd_iff] at nh
  have even : 2∣n := by omega
  obtain ⟨r,hr⟩ := even
  by_cases ro : Odd r
  · exact twice_odd_excluded ro (hr ▸ hit)
  · rw [Nat.not_odd_iff] at ro
    have four : 2^2∣n := by omega
    have bound := split_size hn hp Nat.prime_two ps (by decide) pd four hit
    have := hp.two_le
    omega

/-- Every inert prime divisor of a solution occurs at least twice. -/
theorem inert_square_dvd {n q : ℕ} (hq : q.Prime) (qs : q%3=2)
    (qd : q∣n) (hit : 3*cubes n=n+2) : q^2∣n := by
  obtain ⟨r,rfl⟩ := qd
  by_cases more : q∣r
  · rw [pow_two]; exact Nat.mul_dvd_mul_left _ more
  exfalso
  have cop := hq.coprime_iff_not_dvd.mpr more
  have old := hit
  rw [cubes_mul cop,cubes_inert_prime hq qs] at hit
  have d : q∣q*r+2 := hit ▸ dvd_mul_of_dvd_right (dvd_mul_right q _) 3
  have two : q∣2 := (Nat.dvd_add_iff_right (dvd_mul_right q r)).mpr d
  rcases Nat.prime_two.eq_one_or_self_of_dvd q two with bad|rfl
  · exact hq.ne_one bad
  · have ro : Odd r := by rw [Nat.odd_iff]; omega
    exact twice_odd_excluded ro old

/-- Every counterexample contains at least two distinct squared primes
both congruent to two modulo three. -/
theorem distinct_inert_squares {n : ℕ} (hn : 0<n) (hit : 3*cubes n=n+2)
    (comp : ¬n.Prime) (nontriv : n≠1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%3=2 ∧ q%3=2 ∧ p^2∣n ∧ q^2∣n := by
  let I := n.primeFactors.filter (fun q => q%3=2)
  let J := n.primeFactors.filter (fun q => ¬q%3=2)
  have nd : ¬3∣n := by omega
  have split {p : ℕ} (h : p∈J) : p.Prime ∧ p%3=1 ∧ p∣n := by
    obtain ⟨mem,hnm⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,pd,_⟩ := Nat.mem_primeFactors.mp mem
    have rem : p%3≠0 := fun z => nd ((Nat.dvd_of_mod_eq_zero z).trans pd)
    exact ⟨hp,by omega,pd⟩
  have few : J.card≤1 := Finset.card_le_one_iff.mpr (fun {p q} h k => by
    obtain ⟨hp,ps,pd⟩ := split h
    obtain ⟨hq,qs,qd⟩ := split k
    by_contra ne
    exact excludes_two_split hn hp hq ne ps qs pd qd hit)
  have many : 2<n.primeFactors.card := by
    by_contra! le
    exact ((at_most_two_prime_factors hn le).mp hit).elim nontriv (fun h => comp h.1)
  have counts : I.card+J.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not _
  have count : 1<I.card := by omega
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp count
  obtain ⟨pm,ps⟩ := Finset.mem_filter.mp hp
  obtain ⟨qm,qs⟩ := Finset.mem_filter.mp hq
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp pm
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
  exact ⟨p,q,pp,qp,ne,ps,qs,inert_square_dvd pp ps pd hit,inert_square_dvd qp qs qd hit⟩

end CubeCounts

namespace CubeCounts

open OMA.S_oeis_a123365

theorem even_cubes_two_power (a : ℕ) : 2∣cubes (2^a) ↔ a%3=1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases small : a<3
    · have c4 : cubes 4=3 := cubes_inert_square Nat.prime_two (by decide)
      have c2 : cubes 2=2 := cubes_inert_prime Nat.prime_two (by decide)
      interval_cases a <;> simp [cubes_one,c2,c4]
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤a by omega)
    have prev := ih b (by omega)
    rw [inert_power_recurrence Nat.prime_two (by decide) b]
    rw [Nat.totient_prime_pow_succ Nat.prime_two (b+2)]
    have even : 2∣2^(b+2) := dvd_pow_self 2 (by omega)
    omega

/-- The exponent of two in any even solution belongs to 4,7,10,... . -/
theorem even_solution_shape {n : ℕ} (hn : 0<n) (even : 2∣n)
    (hit : 3*cubes n=n+2) :
    ∃ j r : ℕ, Odd r ∧ n=2^(3*j+4)*r := by
  obtain ⟨a,r,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have cop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨k,hk⟩ := odd; omega)
  have old := hit
  rw [cubes_mul (cop.pow_left a)] at hit
  have div : 2∣cubes (2^a)*cubes r := by omega
  have rOdd := cubes_odd odd
  have no2 : ¬2∣cubes r := by obtain ⟨k,hk⟩ := rOdd; omega
  have mod := (even_cubes_two_power a).mp ((Nat.prime_two.dvd_mul.mp div).resolve_right no2)
  have ne : a≠1 := by rintro rfl; exact twice_odd_excluded odd (by simpa using old)
  refine ⟨(a-4)/3,r,odd,?_⟩
  have he : a=3*((a-4)/3)+4 := by omega
  exact congrArg (fun k => 2^k*r) he

/-- Any even solution has at least eleven distinct prime factors; each of
them is congruent to two modulo three and its square divides the input. -/
theorem even_support {n : ℕ} (hn : 0<n) (ev : 2∣n) (hit : 3*cubes n=n+2) :
    11≤n.primeFactors.card ∧ ∀ q∈n.primeFactors, q%3=2 ∧ q^2∣n := by
  have noOdd : ¬Odd n := by rw [Nat.not_odd_iff]; omega
  have nontriv : 1<n := by omega
  have nd : ¬3∣n := by omega
  have inert : ∀ q∈n.primeFactors, q%3=2 := fun q h => by
    obtain ⟨hp,qd,_⟩ := Nat.mem_primeFactors.mp h
    have rem : q%3≠0 := fun z => nd ((Nat.dvd_of_mod_eq_zero z).trans qd)
    have split : q%3≠1 := fun s => noOdd (odd_of_split_factor hn hp s qd hit)
    omega
  refine ⟨inert_support_lower nontriv inert hit,fun q h => ?_⟩
  obtain ⟨hp,qd,_⟩ := Nat.mem_primeFactors.mp h
  exact ⟨inert q h,inert_square_dvd hp (inert q h) qd hit⟩

end CubeCounts

#print axioms CubeCounts.cubes_mul
#print axioms CubeCounts.squarefree_classification
#print axioms CubeCounts.excludes_split_square
#print axioms CubeCounts.excludes_two_split
#print axioms CubeCounts.excludes_two_powers
#print axioms CubeCounts.at_most_two_prime_factors
#print axioms CubeCounts.cubes_odd
#print axioms CubeCounts.inert_square_dvd
#print axioms CubeCounts.odd_of_split_factor
#print axioms CubeCounts.split_size
#print axioms CubeCounts.distinct_inert_squares
#print axioms CubeCounts.inert_power_recurrence
#print axioms CubeCounts.inert_support_lower
#print axioms CubeCounts.even_solution_shape
#print axioms CubeCounts.even_support

