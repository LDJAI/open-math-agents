import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# OEIS A225868: numbers m with max_k #{d > 1 : d | m+k, k | m+d} = 3

Source: https://oeis.org/A225868
Credit: Sudharsan Rajendiran

A225868 lists the numbers `m` for which the maximum, over `2 ≤ k ≤ (m-2)/2`, of the number of
divisors `d > 1` of `m + k` with `k ∣ m + d` equals `3`. The entry (Vladimir Shevelev) conjectures that
all primes of the sequence are Chen primes (A109611), i.e. for every prime `p` in the sequence, `p + 2`
is either a prime or a semiprime.

Conventions: the upper bound `(m-2)/2` is floor division in `ℕ` (as in the Mathematica program);
the maximum over an empty range is `0` (`Finset.sup`); semiprime means that the list of prime factors
counted with multiplicity has length `2`.
-/

namespace OMA.S_oeis_a225868

/-- The number of divisors `d > 1` of `m + k` such that `k ∣ m + d`. -/
def cnt (m k : ℕ) : ℕ :=
  ((m + k).divisors.filter (fun d => 1 < d ∧ k ∣ m + d)).card

/-- `f m = max_{2 ≤ k ≤ (m-2)/2} cnt m k` (and `0` if the range is empty). -/
def f (m : ℕ) : ℕ :=
  (Finset.Icc 2 ((m - 2) / 2)).sup (cnt m)

/-- `m` is a term of A225868. -/
abbrev InSeq (m : ℕ) : Prop := f m = 3

/- LDJAI. The gaps in both coordinates on the hyperbola are multiples of k.
The determinant has one more factor of k than those two gaps alone give. -/
private theorem determinant (a b c x y z k : ℕ) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) (hyz : z < y)
    (hxy : a*x = b*y) (hy : b*y = c*z)
    (hba : k ∣ b-a) (hca : k ∣ c-a) (hyz' : k ∣ y-z)
    (hcop : k.Coprime a) : k^3 < c*x := by
  have h1 : a*(x-y) = (b-a)*y := by rw [Nat.mul_sub, Nat.sub_mul, hxy]
  have h2 : (c-b)*y = c*(y-z) := by rw [Nat.sub_mul, Nat.mul_sub, hy]
  have h3 : a*((c-b)*(x-y) - (b-a)*(y-z)) = (b-a)*(c-a)*(y-z) := by
    rw [Nat.mul_sub, mul_left_comm a (c-b), h1, mul_left_comm (c-b) (b-a),
      h2, mul_left_comm a (b-a), ← Nat.mul_sub, ← Nat.sub_mul, mul_assoc]
  have hp : 0 < (b-a)*(c-a)*(y-z) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hd : k^3 ∣ (c-b)*(x-y) - (b-a)*(y-z) := by
    apply (hcop.pow_left 3).dvd_of_dvd_mul_left
    rw [h3, show k^3 = k*k*k by ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hba hca) hyz'
  have hp' : 0 < (c-b)*(x-y) - (b-a)*(y-z) := by
    by_contra! e
    rw [show (c-b)*(x-y) - (b-a)*(y-z) = 0 by omega, mul_zero] at h3
    omega
  have hxl : 0 < x := by
    by_contra! e
    rw [show x=0 by omega, Nat.zero_sub, mul_zero] at hp'
    omega
  exact (Nat.le_of_dvd hp' hd).trans_lt ((Nat.sub_le _ _).trans_lt
    ((Nat.mul_le_mul_left _ (Nat.sub_le x y)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) hxl)))

private theorem hyperbola (m k u a b c : ℕ) (hk : 2 ≤ k)
    (hcop : k.Coprime (m+k)) (hu : 1 < u) (hua : u < a) (hab : a < b) (hbc : b < c)
    (hu' : k ∣ m+u) (ha : k ∣ m+a) (hb : k ∣ m+b) (hc : k ∣ m+c)
    (had : a ∣ m+k) (hbd : b ∣ m+k) (hcd : c ∣ m+k) :
    k^5 < (m+k)^2 := by
  have sub {p q : ℕ} (hp : k ∣ m+p) (hq : k ∣ m+q) : k ∣ p-q := by
    rw [show p-q = m+p-(m+q) by omega]; exact Nat.dvd_sub hp hq
  have hka : k+2 ≤ a := by have := Nat.le_of_dvd (by omega) (sub ha hu'); omega
  have ca := hcop.of_dvd_right had
  have cb := hcop.of_dvd_right hbd
  have cc := hcop.of_dvd_right hcd
  obtain ⟨x,hx⟩ := had
  obtain ⟨y,hy⟩ := hbd
  obtain ⟨z,hz⟩ := hcd
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hz; omega)
  have yz : z < y := by
    by_contra! h
    have := (Nat.mul_le_mul_left b h).trans_lt (Nat.mul_lt_mul_of_pos_right hbc hz0)
    omega
  have co {p t : ℕ} (hp : k ∣ m+p) (hc' : k.Coprime p) (ht : m+k=p*t) :
      k ∣ t+1 := by
    apply hc'.dvd_of_dvd_mul_left
    rw [mul_add,mul_one,← ht,add_right_comm]
    exact dvd_add hp (dvd_refl _)
  have hyz : k ∣ y-z := by
    simpa using Nat.dvd_sub (co hb cb hy) (co hc cc hz)
  have dk := determinant a b c x y z k (by omega) hab hbc yz (hx.symm.trans hy)
    (hy.symm.trans hz) (sub hb ha) (sub hc ha) hyz ca
  have hkz := Nat.le_of_dvd (by omega) (co hc cc hz)
  have az : k^2 ≤ a*z := by
    have := Nat.mul_le_mul hka (show k-1 ≤ z by omega)
    have eq : (k+2)*(k-1) + 2 = k^2+k := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 2+j-1=j+1 by omega]; ring
    omega
  calc
    k^5 = k^2*k^3 := by ring
    _ < k^2*(c*x) := Nat.mul_lt_mul_of_pos_left dk (by positivity)
    _ ≤ (a*z)*(c*x) := Nat.mul_le_mul_right _ az
    _ = (a*x)*(c*z) := by ring
    _ = (m+k)^2 := by rw [← hx,← hz,pow_two]

/-- An exclusion witness for a prime must occur at a small shift. -/
theorem cutoff {m k : ℕ} (hp : m.Prime) (hk : 2 ≤ k) (hkm : k < m)
    (hn : 4 ≤ cnt m k) : k^5 < (m+k)^2 := by
  have hcop : k.Coprime (m+k) := by
    rw [Nat.coprime_add_self_right]
    exact (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (by omega) h).not_gt hkm)).symm
  let D := (m+k).divisors.filter (fun d => 1<d ∧ k ∣ m+d)
  have nextD (s : Finset ℕ) (n : ℕ) (h : n+1 ≤ s.card) :
      ∃ a ∈ s, n ≤ (s.erase a).card ∧ ∀ b ∈ s.erase a, a < b := by
    have he : ∃ x, x ∈ s := Finset.card_pos.mp (by omega)
    have hmin := Nat.find_spec he
    refine ⟨Nat.find he, hmin, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hmin]; omega
    · intro b hb
      obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
      exact lt_of_le_of_ne (Nat.find_min' he hb) hne.symm
  obtain ⟨u,hu,hu',minu⟩ := nextD D 3 hn
  obtain ⟨a,ha,ha',mina⟩ := nextD _ 2 hu'
  obtain ⟨b,hb,hb',minb⟩ := nextD _ 1 ha'
  obtain ⟨c,hc,_⟩ := nextD _ 0 hb'
  have hua := minu a ha
  have hab := mina b hb
  have hbc := minb c hc
  simp only [Finset.mem_erase,D,Finset.mem_filter,Nat.mem_divisors] at hu ha hb hc
  exact hyperbola m k u a b c hk hcop hu.2.1 hua hab hbc
    hu.2.2 ha.2.2.2 hb.2.2.2.2 hc.2.2.2.2.2 ha.2.1.1 hb.2.2.1.1 hc.2.2.2.1.1

/-- Each divisor of r other than 1 yields a different qualifying divisor at shift four. -/
theorem shiftFour {m r : ℕ} (hm : InSeq m) (hbig : 10 ≤ m)
    (he : m+4 = 3*r) (hr : r%4=1) (h3 : r%3=1) : r.divisors.card ≤ 4 := by
  let S := (m+4).divisors.filter (fun d => 1 < d ∧ 4 ∣ m+d)
  have hs : S.card ≤ 3 := by
    have hk : 4 ∈ Finset.Icc 2 ((m-2)/2) := by simp; omega
    exact (Finset.le_sup (f := cnt m) hk).trans_eq hm
  let liftD (d : ℕ) := if d%4=1 then d else 3*d
  have good {d : ℕ} (hd : d ∈ r.divisors) : ¬ 3 ∣ d ∧ ¬ 2 ∣ d := by
    obtain ⟨h,_⟩ := Nat.mem_divisors.mp hd
    constructor <;> intro e <;> have := e.trans h <;> omega
  have bound : (r.divisors.erase 1).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn liftD
    · intro d hd
      obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
      have hodd := (good hd).2
      have hdv := (Nat.mem_divisors.mp hd).1
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨?_,by omega⟩,?_,?_⟩
      · rw [he]; dsimp [liftD]; split
        · exact hdv.trans (dvd_mul_left _ _)
        · exact Nat.mul_dvd_mul_left 3 hdv
      · dsimp [liftD]; split <;> omega
      · dsimp [liftD]; split <;> omega
    · intro a ha b hb eq
      have h1 := (good (Finset.mem_erase.mp ha).2).1
      have h2 := (good (Finset.mem_erase.mp hb).2).1
      dsimp [liftD] at eq
      split at eq <;> split at eq <;> omega
  rw [Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩)] at bound
  omega

/-- The prime-cube case guarantees three witnesses at k = 2. -/
theorem cubeLower (m q : ℕ) (hm : m.Prime) (hq : 2 < q) (eq : m+2=q^3) : 3 ≤ f m := by
  have q2 : q < q^2 := by nlinarith
  have q3 : q^2 < q^3 := by nlinarith [Nat.mul_lt_mul_of_pos_right q2 (by omega : 0<q)]
  have hb : 6 ≤ m := by have := Nat.pow_le_pow_left (show 3 ≤ q by omega) 3; omega
  have hod := hm.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := hod
  let S : Finset ℕ := {q,q^2,q^3}
  have hc : S.card=3 := by simp [S,ne_of_lt q2, ne_of_lt q3, ne_of_lt (q2.trans q3)]
  have mem (d : ℕ) (hd : 1<d) (hdv : d ∣ q^3) :
      d ∈ (m+2).divisors.filter (fun x => 1<x ∧ 2 ∣ m+x) := by
    rw [← eq] at hdv
    have hn : ¬ 2 ∣ d := by intro e; have := e.trans hdv; omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv,by omega⟩,hd,by omega⟩
  have hs : S ⊆ (m+2).divisors.filter (fun x => 1<x ∧ 2 ∣ m+x) := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact mem _ (by omega) ⟨d^2,by ring⟩
    · exact mem _ (by omega) ⟨q,by ring⟩
    · exact mem _ (by omega) dvd_rfl
  have h2 : 3 ≤ cnt m 2 := hc ▸ Finset.card_le_card hs
  exact h2.trans (Finset.le_sup (f := cnt m) (show 2 ∈ Finset.Icc 2 ((m-2)/2) by simp; omega))

/-- Verbatim proposition of statements/oeis-a225868.lean. -/
def Target : Prop := ∀ m : ℕ, InSeq m → m.Prime →
    (m + 2).Prime ∨ (m + 2).primeFactorsList.length = 2

def Witness (m : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 2 ((m-2)/2), k^5 < (m+k)^2 ∧ 4 ≤ cnt m k

theorem cubeWitness (m q : ℕ) (hm : m.Prime) (hq : 2 < q) (he : m+2=q^3) :
    ¬ InSeq m ↔ Witness m := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply Nat.le_antisymm _ (cubeLower m q hm hq he)
    apply Finset.sup_le
    intro k hk
    by_contra! bad
    have h' := Finset.mem_Icc.mp hk
    exact hn ⟨k,hk,cutoff hm h'.1 (by omega) bad,bad⟩
  · rintro ⟨k,hk,_,h⟩ hmem
    have := Finset.le_sup (f := cnt m) hk
    change cnt m k ≤ f m at this
    change f m = 3 at hmem
    omega

def Remains : Prop :=
  ∀ t : ℕ, (30*t+31).Prime → (60*t+61).Prime →
    (3600*t^2+7260*t+3661).Prime → ((60*t+61)^3-2).Prime →
    (((60*t+61)^3+2)/3).divisors.card ≤ 4 → Witness ((60*t+61)^3-2)

theorem necessity (original : Target) : Remains := by
  intro t _ hq _ hp _
  let q := 60*t+61
  have big : 2 ≤ q^3 := by have := Nat.pow_le_pow_left (show 3 ≤ q by dsimp [q]; omega) 3; omega
  have he : q^3-2+2=q^3 := by omega
  apply (cubeWitness _ q hp (by dsimp [q]; omega) he).mp
  intro hm
  have con := original _ hm hp
  rw [he] at con
  rcases con with p|p
  · have := (Nat.dvd_prime p).mp (show q ∣ q^3 from ⟨q^2,by ring⟩)
    have h : q<q^3 := by
      have hl : 2<q := by dsimp [q];omega
      nlinarith [Nat.mul_lt_mul_of_pos_right (show q<q^2 by nlinarith) (by omega : 0<q)]
    dsimp [q] at *; omega
  · rw [hq.primeFactorsList_pow] at p
    simp at p

theorem excludesResidual (h : Remains) :
    ∀ t : ℕ, (30*t+31).Prime → (60*t+61).Prime →
    (3600*t^2+7260*t+3661).Prime → ((60*t+61)^3-2).Prime →
    ¬ InSeq ((60*t+61)^3-2) := by
  intro t hu hq hv hp hm
  have eq : (60*t+61)^3 = 216000*t^3+658800*t^2+669780*t+226981 := by ring
  have eq' : (60*t+61)^3-2+2=(60*t+61)^3 := by omega
  have hc := shiftFour (r := ((60*t+61)^3+2)/3) hm (by omega) (by omega) (by omega) (by omega)
  exact (cubeWitness _ _ hp (by omega) eq').mpr (h t hu hq hv hp hc) hm

end OMA.S_oeis_a225868
namespace OMA.S_oeis_a225868
/- A local obstruction to any strategy using only a bounded set of shifts.
This theorem has explicit factorization hypotheses. No prime-values conjecture is assumed. -/

private theorem peel {k m d u p : ℕ} (_hk : 2 ≤ k) (hp : p=1 ∨ p.Prime)
    (hres : p%k=1) (hd : d ∣ u*p) (hc : k ∣ m+d) :
    ∃ e, e ∣ u ∧ k ∣ m+e ∧ (d=e ∨ d=e*p) := by
  rcases hp with rfl|hp
  · rw [mul_one] at hd
    exact ⟨d,hd,hc,Or.inl rfl⟩
  by_cases dvd : p ∣ d
  · obtain ⟨a,rfl⟩ := dvd
    rw [mul_comm u p] at hd
    refine ⟨a,Nat.dvd_of_mul_dvd_mul_left hp.pos hd,?_,Or.inr (mul_comm _ _)⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hres, one_mul, Nat.mod_mod] at hc
    rwa [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  · exact ⟨d,(hp.coprime_iff_not_dvd.mpr dvd).symm.dvd_of_dvd_mul_right hd,hc,Or.inl rfl⟩

/-- Even divisors of unlimited size cannot give a fourth witness in this situation. -/
theorem blocked {k m p r : ℕ} (hk : 2 ≤ k) (hm : k ∣ m+1)
    (he : m+k=(k-1)*p*r) (hp : p=1 ∨ p.Prime) (hr : r=1 ∨ r.Prime)
    (hp' : p%k=1) (hr' : r%k=1) : cnt m k ≤ 3 := by
  let S : Finset ℕ := {p,r,p*r}
  have hs : S.card ≤ 3 := by
    have h := Finset.card_insert_le p ({r,p*r} : Finset ℕ)
    have h' := Finset.card_insert_le r ({p*r} : Finset ℕ)
    rw [Finset.card_singleton] at h'
    exact h.trans (by omega)
  apply le_trans _ hs
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hd,h1,hkd⟩ := Finset.mem_filter.mp hd
  have hdv := (Nat.mem_divisors.mp hd).1
  rw [he] at hdv
  obtain ⟨a,ha,hca,da⟩ := peel hk hr hr' hdv hkd
  obtain ⟨b,hb,hcb,ab⟩ := peel hk hp hp' ha hca
  have hble := Nat.le_of_dvd (by omega) hb
  have hb0 := Nat.pos_of_dvd_of_pos hb (by omega)
  have hdiff : k ∣ b-1 := by
    rw [show b-1 = m+b-(m+1) by omega]; exact Nat.dvd_sub hcb hm
  have hb1 : b=1 := by
    by_contra h
    have := Nat.le_of_dvd (by omega) hdiff
    omega
  subst b
  rw [one_mul] at ab
  simp only [S,Finset.mem_insert,Finset.mem_singleton]
  rcases ab with rfl|rfl <;> rcases da with rfl|rfl <;> simp_all

end OMA.S_oeis_a225868

namespace OMA.S_oeis_a225868

/-- A controlled prime-value pattern makes every shift through B fail, including
tests which try divisors as large as the entire shifted number. -/
def Pattern (q B : ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ B → q%k = 1 ∧
    ∃ p r : ℕ, q^3-2+k=(k-1)*p*r ∧ (p=1 ∨ p.Prime) ∧
      (r=1 ∨ r.Prime) ∧ p%k=1 ∧ r%k=1

theorem noShortWitness {q B : ℕ} (hq : q.Prime) (h : Pattern q B)
    {k : ℕ} (hk : 2 ≤ k) (hB : k ≤ B) : cnt (q^3-2) k ≤ 3 := by
  have big := Nat.pow_le_pow_left hq.two_le 3
  by_cases ht : k=2
  · subst k
    let S : Finset ℕ := {q,q^2,q^3}
    have hs : S.card ≤ 3 := by
      have h1 := Finset.card_insert_le q ({q^2,q^3} : Finset ℕ)
      have h2 := Finset.card_insert_le (q^2) ({q^3} : Finset ℕ)
      rw [Finset.card_singleton] at h2
      exact h1.trans (by omega)
    apply le_trans _ hs
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd,h1,_⟩ := Finset.mem_filter.mp hd
    have hv := (Nat.mem_divisors.mp hd).1
    rw [show q^3-2+2=q^3 by omega] at hv
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp_all [S]
  obtain ⟨hqk,p,r,he,hp,hr,hp',hr'⟩ := h k (by omega) hB
  have h1 : 1%k = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : q^2%k = 1 := by rw [pow_two,Nat.mul_mod,hqk,one_mul,h1]
  have h3 : q^3%k = 1 := by rw [pow_succ,Nat.mul_mod,h2,hqk,one_mul,h1]
  apply blocked hk _ he hp hr hp' hr'
  have eq := Nat.mod_add_div (q^3) k
  rw [h3] at eq
  exact ⟨q^3/k, by omega⟩

end OMA.S_oeis_a225868
namespace OMA.S_oeis_a225868

theorem upperFour {m r : ℕ} (he : m+4 = 3*r) (hr : r%4=1)
    (small : r.divisors.card ≤ 4) : cnt m 4 ≤ 3 := by
  let g (d : ℕ) := if d%4=1 then d else 3*d
  have hn : r ≠ 0 := by omega
  have size : ((r.divisors.erase 1).image g).card ≤ 3 := by
    apply (Finset.card_image_le).trans
    rw [Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩)]; omega
  apply le_trans _ size
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hd,h1,hkd⟩ := Finset.mem_filter.mp hd
  have hv := (Nat.mem_divisors.mp hd).1
  rw [he] at hv
  apply Finset.mem_image.mpr
  by_cases h : 3 ∣ d
  · obtain ⟨x,rfl⟩ := h
    have hvx := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) hv
    refine ⟨x,Finset.mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨hvx,hn⟩⟩,?_⟩
    dsimp [g];split <;> omega
  · have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h).symm
    refine ⟨d,Finset.mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hv,hn⟩⟩,?_⟩
    dsimp [g];split <;> omega

theorem firstShifts (t : ℕ) (hu : (30*t+31).Prime) (hq : (60*t+61).Prime)
    (hv : (3600*t^2+7260*t+3661).Prime)
    (small : (((60*t+61)^3+2)/3).divisors.card ≤ 4) :
    ∀ k : ℕ, 2 ≤ k → k ≤ 4 → cnt ((60*t+61)^3-2) k ≤ 3 := by
  intro k hk h4
  have eq : (60*t+61)^3 = 216000*t^3+658800*t^2+669780*t+226981 := by ring
  rcases (show k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl
  · exact noShortWitness (B := 2) hq (fun k hk h => by omega) hk le_rfl
  · apply blocked (p := 30*t+31) (r := 3600*t^2+7260*t+3661) hk (by omega) _
      (Or.inr hu) (Or.inr hv) (by omega) (by omega)
    rw [show (60*t+61)^3-2+3=(60*t+61)^3+1 by omega];ring
  · exact upperFour (m := (60*t+61)^3-2) (by omega) (by omega) small
end OMA.S_oeis_a225868
namespace OMA.S_oeis_a225868

/-- The remaining statement starts at 5, with the upper end cut down by determinant. -/
def ShortResidual : Prop :=
  ∀ t : ℕ, (30*t+31).Prime → (60*t+61).Prime →
    (3600*t^2+7260*t+3661).Prime → ((60*t+61)^3-2).Prime →
    (((60*t+61)^3+2)/3).divisors.card ≤ 4 →
    let m := (60*t+61)^3-2
    ∃ k ∈ Finset.Icc 5 ((m-2)/2), k^5 < (m+k)^2 ∧ 4 ≤ cnt m k

theorem shorten : Remains ↔ ShortResidual := by
  constructor
  · intro h t hu hq hv hp small
    obtain ⟨k,hk,hbound,hcount⟩ := h t hu hq hv hp small
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
    have hl' : 5 ≤ k := by
      by_contra! bad
      have := firstShifts t hu hq hv small k hl (by omega)
      omega
    exact ⟨k,Finset.mem_Icc.mpr ⟨hl',hr⟩,hbound,hcount⟩
  · intro h t hu hq hv hp small
    obtain ⟨k,hk,hbound,hcount⟩ := h t hu hq hv hp small
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
    exact ⟨k,Finset.mem_Icc.mpr ⟨by omega,hr⟩,hbound,hcount⟩

end OMA.S_oeis_a225868

/- The following block replays the published R1 and H1 at 621ccb737f4d59e9a1a0bab7d43ccb6807a52c04.
   R1 by diptobiswas. Local imports are replaced by the declarations above. R1's conclusion
   uses Target in place of the type of main, so the original open placeholder is never loaded. -/

namespace OMA.R_oeis_a225868_R1
open OMA.S_oeis_a225868

/-- A uniform exclusion for every possible exception identified in the OEIS entry. -/
theorem obstruction (t : ℕ) : ¬ InSeq ((60*t+37)^3-2) := by
  let m := (60*t+37)^3-2
  let a := 20*t+13
  let b := 1200*t^2+1440*t+433
  have hm : m = 216000*t^3+399600*t^2+246420*t+50651 := by
    dsimp [m]; have : (60*t+37)^3 = 216000*t^3+399600*t^2+246420*t+50653 := by ring
    omega
  have hfac : m+10 = 9*a*b := by rw [hm]; dsimp [a,b]; ring
  have hb : 3 < b := by dsimp [b]; omega
  have ha : 3 < a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a,b]; omega
  let s : Finset ℕ := {9, 3*a, 3*b, a*b}
  have h12 : 9 < 3*a := by omega
  have h23 : 3*a < 3*b := by omega
  have h34 : 3*b < a*b := Nat.mul_lt_mul_of_pos_right ha (by omega)
  have hs : s.card = 4 := by
    dsimp [s]; simp [ne_of_lt h12, ne_of_lt h23, ne_of_lt h34,
      ne_of_lt (h12.trans h23), ne_of_lt (h23.trans h34), ne_of_lt ((h12.trans h23).trans h34)]
  have hsub : s ⊆ (m+10).divisors.filter (fun d => 1 < d ∧ 10 ∣ m+d) := by
    intro d hd
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
    have test (d : ℕ) (h : d ∣ 9*a*b) (hd : 1 < d) (hres : 10 ∣ m+d) :
        d ∈ (m+10).divisors.filter (fun x => 1 < x ∧ 10 ∣ m+x) := by
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac ▸ h, by omega⟩, hd, hres⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact test _ ⟨a*b, by ring⟩ (by omega) (by
        rw [hm]; exact ⟨21600*t^3+39960*t^2+24642*t+5066, by ring⟩)
    · exact test _ ⟨3*b, by ring⟩ (by omega) (by
        rw [hm]; dsimp [a]; exact ⟨21600*t^3+39960*t^2+24648*t+5069, by ring⟩)
    · exact test _ ⟨3*a, by ring⟩ (by omega) (by
        rw [hm]; dsimp [b]; exact ⟨21600*t^3+40320*t^2+25074*t+5195, by ring⟩)
    · exact test _ ⟨9, by ring⟩ (by omega) (by
        rw [hm]; dsimp [a,b]; exact ⟨24000*t^3+44400*t^2+27380*t+5628, by ring⟩)
  have hc : 4 ≤ cnt m 10 := hs ▸ Finset.card_le_card hsub
  have hk : 10 ∈ Finset.Icc 2 ((m-2)/2) := by rw [hm]; simp; omega
  have hf : cnt m 10 ≤ f m := Finset.le_sup (f := cnt m) hk
  change f m ≠ 3
  omega


private theorem k3 (m u v c : ℕ) (hm : InSeq m) (hm8 : 8 ≤ m)
    (hfac : m+3 = 2*u*v) (hm3 : m%3 = 2) (hu : u%3 = 1) (hv : v%3 = 1)
    (hc : c%3 = 1) (hc2 : c ∣ 2*u) (hc1 : 1<c) (hcu : c<u) (huv : u<v) : False := by
  let s : Finset ℕ := {c,u,v,c*v}
  have hvp : v < c*v := by nlinarith
  have hs : s.card=4 := by
    simp [s,ne_of_lt hcu,ne_of_lt huv,ne_of_lt hvp,ne_of_lt (hcu.trans huv),
      ne_of_lt (huv.trans hvp),ne_of_lt ((hcu.trans huv).trans hvp)]
  have hsub : s ⊆ (m+3).divisors.filter (fun d => 1<d ∧ 3 ∣ m+d) := by
    have mem (d : ℕ) (h1 : 1<d) (hmod : d%3=1) (hdv : d ∣ 2*u*v) :
        d ∈ (m+3).divisors.filter (fun x => 1<x ∧ 3 ∣ m+x) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac ▸ hdv, by omega⟩,h1,by omega⟩
    intro d hd; simp only [s,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact mem _ hc1 hc (hc2.trans (dvd_mul_right _ _))
    · exact mem _ (by omega) hu ⟨2*v,by ring⟩
    · exact mem _ (by omega) hv (dvd_mul_left _ _)
    · exact mem _ (by omega) (by rw [Nat.mul_mod,hc,hv]) (by obtain ⟨w,hw⟩ := hc2; exact ⟨w,by rw [hw]; ring⟩)
  have bound : 4 ≤ cnt m 3 := hs ▸ Finset.card_le_card hsub
  have hk : 3 ∈ Finset.Icc 2 ((m-2)/2) := by simp; omega
  have hf : cnt m 3 ≤ f m := Finset.le_sup (f:=cnt m) hk
  change f m = 3 at hm; omega

private theorem exclude7 (t : ℕ) : ¬ InSeq ((12*t+19)^3-2) := by
  intro hm
  let m := (12*t+19)^3-2
  let u := 6*t+10
  let v := 144*t^2+444*t+343
  have he : m = 1728*t^3+8208*t^2+12996*t+6857 := by
    have hh : (12*t+19)^3=1728*t^3+8208*t^2+12996*t+6859 := by ring
    dsimp [m]; omega
  apply k3 m u v 4 hm
  · rw [he]; omega
  · rw [he]; dsimp [u,v]; ring
  · rw [he]; omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · decide
  · exact ⟨3*t+5,by dsimp [u]; ring⟩
  · decide
  · dsimp [u]; omega
  · dsimp [u,v]; omega

private theorem exclude49 (t : ℕ) : ¬ InSeq ((60*t+49)^3-2) := by
  intro hm
  let m := (60*t+49)^3-2
  let u := 30*t+25
  let v := 3600*t^2+5820*t+2353
  have he : m = 216000*t^3+529200*t^2+432180*t+117647 := by
    have hh : (60*t+49)^3=216000*t^3+529200*t^2+432180*t+117649 := by ring
    dsimp [m]; omega
  apply k3 m u v 10 hm
  · rw [he]; omega
  · rw [he]; dsimp [u,v]; ring
  · rw [he]; omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · decide
  · exact ⟨6*t+5,by dsimp [u]; ring⟩
  · decide
  · dsimp [u]; omega
  · dsimp [u,v]; omega

/-- A prime cube in the sequence must have base `1` or `37` modulo sixty. -/
theorem two_residues (m q : ℕ) (hm : InSeq m) (hp : m.Prime) (hq : q.Prime)
    (h : m+2=q^3) : q%60=1 ∨ q%60=37 := by
  have hm' : m = q^3-2 := by omega
  have hq8 : 8≤q := by
    by_contra! small
    interval_cases q <;> norm_num at hq <;> subst m <;> norm_num at hp
  have odd := hq.odd_of_ne_two (by omega)
  obtain ⟨z,hz⟩ := odd
  have small (p : ℕ) (pp : p.Prime) (lt : p < m) : ¬ p ∣ m := by
    intro hd; rcases (Nat.dvd_prime hp).mp hd with h|h <;> have := pp.two_le <;> omega
  have hq3 : q%3≠0 := by
    intro hh; have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hh
    rcases (Nat.dvd_prime hq).mp hd with h|h <;> omega
  have hq5 : q%5≠0 := by
    intro hh; have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero hh
    rcases (Nat.dvd_prime hq).mp hd with h|h <;> omega
  have hm5 : 5 < m := by nlinarith [Nat.pow_le_pow_left hq8 3]
  have good3 : q%3 ≠ 2 := by
    intro hh
    have hg : (m+2)%3=2 := by rw [h,Nat.pow_mod,hh]
    exact small 3 (by decide) (by omega) (by omega)
  have good5 : q%5 ≠ 3 := by
    intro hh
    have hg : (m+2)%5=2 := by rw [h,Nat.pow_mod,hh]
    exact small 5 (by decide) hm5 (by omega)
  have good7 : q%12 ≠ 7 := by
    intro hh
    have eq : q = 12*((q-19)/12)+19 := by omega
    exact exclude7 ((q-19)/12) (by rwa [← eq, ← hm'])
  have good49 : q%60 ≠ 49 := by
    intro hh
    have eq : q = 60*(q/60)+49 := by omega
    exact exclude49 (q/60) (by rwa [← eq, ← hm'])
  have parity : q % 2 = 1 := by omega
  have mod2 := Nat.mod_mod_of_dvd q (by decide : 2 ∣ 60)
  have mod3 := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 60)
  have mod5 := Nat.mod_mod_of_dvd q (by decide : 5 ∣ 60)
  have mod12 := Nat.mod_mod_of_dvd q (by decide : 12 ∣ 60)
  have lim := Nat.mod_lt q (by decide : 0 < 60)
  generalize hrem : q%60 = a at *
  interval_cases a <;> norm_num at * <;> omega



private theorem factor_pair (m u v : ℕ) (hm : InSeq m) (hm8 : 8 ≤ m)
    (hfac : m+3=2*u*v) (hm3 : m%3=2) (hu3 : u%3=1) (hv3 : v%3=1)
    (hu2 : u%2=1) (hv2 : v%2=1) (hu : 1<u) (huv : u<v) (hnd : ¬u∣v) : u.Prime ∧ v.Prime := by
  have hv : 1<v := by omega
  have hprod : v<u*v := by nlinarith
  have prod3 : (u*v)%3=1 := by rw [Nat.mul_mod,hu3,hv3]
  have prod2 : (u*v)%2=1 := by rw [Nat.mul_mod,hu2,hv2]
  have forbid (x : ℕ) (hdx : x ∣ u*v) (hx : 1<x) (hxv : x<v) (hxu : x≠u) : False := by
    have hx3 : x%3 ≠ 0 := by
      intro h; have hd : 3 ∣ u*v := (Nat.dvd_of_mod_eq_zero h).trans hdx; omega
    let d := if x%3=1 then x else 2*x
    have hd1 : 1<d := by dsimp [d]; split <;> omega
    have hd3 : d%3=1 := by dsimp [d]; split <;> omega
    have hdu : d ≠ u := by dsimp [d]; split <;> omega
    have hdv : d ≠ v := by dsimp [d]; split <;> omega
    have hdp : d ≠ u*v := by dsimp [d]; split <;> omega
    have hdvd : d ∣ 2*u*v := by
      obtain ⟨w,hw⟩ := hdx
      dsimp [d]; split
      · exact ⟨2*w,by rw [mul_assoc,hw]; ring⟩
      · exact ⟨w,by rw [mul_assoc,hw]; ring⟩
    let s : Finset ℕ := {d,u,v,u*v}
    have hs : s.card=4 := by simp [s,hdu,hdv,hdp,ne_of_lt huv,ne_of_lt hprod,ne_of_lt (huv.trans hprod)]
    have mem (j : ℕ) (hj : 1<j) (hr : j%3=1) (hjd : j∣2*u*v) :
        j ∈ (m+3).divisors.filter (fun x => 1<x ∧ 3 ∣ m+x) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac ▸ hjd,by omega⟩,hj,by omega⟩
    have hsub : s ⊆ (m+3).divisors.filter (fun x => 1<x ∧ 3 ∣ m+x) := by
      intro j hj; simp only [s,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl
      · exact mem _ hd1 hd3 hdvd
      · exact mem _ hu hu3 ⟨2*v,by ring⟩
      · exact mem _ hv hv3 (dvd_mul_left _ _)
      · exact mem _ (by omega) prod3 ⟨2,by ring⟩
    have bound : 4 ≤ cnt m 3 := hs ▸ Finset.card_le_card hsub
    have hk : 3 ∈ Finset.Icc 2 ((m-2)/2) := by simp; omega
    have hf : cnt m 3 ≤ f m := Finset.le_sup (f:=cnt m) hk
    change f m = 3 at hm; omega
  constructor
  · by_contra hn
    obtain ⟨x,hd,hx,hxu⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ u) hn
    exact forbid x (hd.trans (dvd_mul_right _ _)) hx (by omega) (ne_of_lt hxu)
  · by_contra hn
    obtain ⟨x,hd,hx,hxv⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ v) hn
    exact forbid x (hd.trans (dvd_mul_left _ _)) hx hxv (by rintro rfl; exact hnd hd)

theorem residual_quartet (t : ℕ) (hm : InSeq ((60*t+61)^3-2)) :
    (30*t+31).Prime ∧ (3600*t^2+7260*t+3661).Prime := by
  let m := (60*t+61)^3-2
  let u := 30*t+31
  let v := 3600*t^2+7260*t+3661
  have he : m = 216000*t^3+658800*t^2+669780*t+226979 := by
    have h : (60*t+61)^3=216000*t^3+658800*t^2+669780*t+226981 := by ring
    dsimp [m]; omega
  apply factor_pair m u v hm
  · rw [he]; omega
  · rw [he]; dsimp [u,v]; ring
  · rw [he]; omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · dsimp [u]; omega
  · dsimp [u,v]; omega
  · intro hd
    have hv' : v = u*(120*t+118)+3 := by dsimp [u,v]; ring
    rw [hv'] at hd
    have h3 : u ∣ 3 := (Nat.dvd_add_iff_right (dvd_mul_right u (120*t+118))).mpr hd
    have := Nat.le_of_dvd (by decide : 0<3) h3
    dsimp [u] at this; omega


/-- Shevelev's classification by the number of prime factors of `m+2`. -/
def H1 : Prop := ∀ m : ℕ, InSeq m → m.Prime →
    (m + 2).Prime ∨ (m + 2).primeFactorsList.length = 2 ∨
      ∃ q : ℕ, q.Prime ∧ m + 2 = q^3

/-- Exclude the remaining prime quadruples with cube base `1` modulo sixty. -/
def H2 : Prop := ∀ t : ℕ, (30*t+31).Prime → (60*t+61).Prime →
    (3600*t^2+7260*t+3661).Prime → ((60*t+61)^3-2).Prime →
    ¬ OMA.S_oeis_a225868.InSeq ((60*t+61)^3-2)

theorem main : H1 → H2 → OMA.S_oeis_a225868.Target := by
  intro h₁ h₂ m hm hp
  rcases h₁ m hm hp with h | h | ⟨q, hq, heq⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    rcases two_residues m q hm hp hq heq with hr|hr
    · let t := (q-61)/60
      have hl := hq.two_le
      have hqform : 60*t+61 = q := by dsimp [t]; omega
      have he : (60*t+61)^3-2 = m := by rw [hqform, ← heq]; omega
      have hmem : OMA.S_oeis_a225868.InSeq ((60*t+61)^3-2) := he.symm ▸ hm
      obtain ⟨pr,pv⟩ := residual_quartet t hmem
      exact h₂ t pr (hqform.symm ▸ hq) pv (he.symm ▸ hp) hmem
    · have hqform : 60*(q/60)+37 = q := by omega
      have he : (60*(q/60)+37)^3-2 = m := by rw [hqform, ← heq]; omega
      exact obstruction (q/60) (he.symm ▸ hm)

end OMA.R_oeis_a225868_R1
/- Upstream proofs/oeis-a225868.R1.H1.lean with the proof renamed. -/

open OMA.S_oeis_a225868

/-- At most three divisors larger than one leave only a prime, a semiprime, or a prime cube. -/
private theorem classify (N : ℕ) (hN : 1 < N) (S : Finset ℕ) (hcard : S.card ≤ 3)
    (hmem : ∀ d : ℕ, 1 < d → d ∣ N → d ∈ S) :
    N.Prime ∨ N.primeFactorsList.length = 2 ∨ ∃ q : ℕ, q.Prime ∧ N = q^3 := by
  have prod := Nat.prod_primeFactorsList (n := N) (by omega)
  rcases h : N.primeFactorsList with _ | ⟨a, l⟩
  · simp [h] at prod; omega
  rcases l with _ | ⟨b, l⟩
  · left
    have ha := Nat.prime_of_mem_primeFactorsList (n := N) (p := a) (by simp [h])
    have ea : a = N := by simpa [h] using prod
    exact ea ▸ ha
  rcases l with _ | ⟨c, tail⟩
  · exact Or.inr (Or.inl rfl)
  have ha := Nat.prime_of_mem_primeFactorsList (n := N) (p := a) (by simp [h])
  have hb := Nat.prime_of_mem_primeFactorsList (n := N) (p := b) (by simp [h])
  have hc := Nat.prime_of_mem_primeFactorsList (n := N) (p := c) (by simp [h])
  have habc : a*b*c ∣ N := ⟨tail.prod, by simpa [h, mul_assoc] using prod.symm⟩
  have hab : a*b ∣ N := (dvd_mul_right (a*b) c).trans habc
  have haN : a ∣ N := (dvd_mul_right a b).trans hab
  have h₁ : a < a*b := lt_mul_of_one_lt_right ha.pos hb.one_lt
  have h₂ : a*b < a*b*c := lt_mul_of_one_lt_right (Nat.mul_pos ha.pos hb.pos) hc.one_lt
  have h₃ : a*b*c ≤ N := Nat.le_of_dvd (by omega) habc
  have setEq : ({a,a*b,N} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hmem _ ha.one_lt haN
      · exact hmem _ (ha.one_lt.trans h₁) hab
      · exact hmem _ hN dvd_rfl
    · simpa [ne_of_lt h₁, show a ≠ N by omega, show a*b ≠ N by omega] using hcard
  have candidates (d : ℕ) (hd : 1 < d) (hdv : d ∣ N) : d = a ∨ d = a*b ∨ d = N := by
    have mem := hmem d hd hdv
    rw [← setEq] at mem
    simpa using mem
  have prime_eq (d : ℕ) (hd : d.Prime) (hdv : d ∣ N) : a = d := by
    apply (Nat.prime_dvd_prime_iff_eq ha hd).mp
    rcases candidates d hd.one_lt hdv with rfl | rfl | rfl
    · exact dvd_rfl
    · exact dvd_mul_right _ _
    · exact haN
  have eb := prime_eq b hb ((dvd_mul_left b a).trans hab)
  have ec := prime_eq c hc ((dvd_mul_left c (a*b)).trans habc)
  have last := candidates (a*b*c) ((ha.one_lt.trans h₁).trans h₂) habc
  have final : N = a*b*c := by omega
  exact Or.inr (Or.inr ⟨a, ha, by rw [final, ← eb, ← ec]; ring⟩)

theorem replayH1 : OMA.R_oeis_a225868_R1.H1 := by
  intro m hm hp
  by_cases small : m < 6
  · interval_cases m <;> first | exact Or.inl (by decide) | exact Or.inr (Or.inl (by decide)) | contradiction
  let S := (m+2).divisors.filter (fun d => 1 < d ∧ 2 ∣ m+d)
  have bound : S.card ≤ 3 := by
    change cnt m 2 ≤ 3
    have hk : 2 ∈ Finset.Icc 2 ((m-2)/2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact (Finset.le_sup (f := cnt m) hk).trans_eq hm
  apply classify (m+2) (by omega) S bound
  intro d hd hdv
  have oddm := (hp.odd_of_ne_two (by omega))
  have oddN : ¬ 2 ∣ m + 2 := by rcases oddm with ⟨w, hw⟩; omega
  have oddD : ¬ 2 ∣ d := fun he => oddN (he.trans hdv)
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, by omega⟩, hd, by omega⟩

/- End of upstream replay. -/
namespace OMA.S_oeis_a225868

theorem exactReduction : Target ↔ Remains :=
  ⟨necessity, fun h => OMA.R_oeis_a225868_R1.main replayH1 (excludesResidual h)⟩

theorem sharpReduction : Target ↔ ShortResidual := exactReduction.trans shorten

#check exactReduction
#check sharpReduction
#print ShortResidual
#print axioms sharpReduction
#print axioms noShortWitness
#print Target
#print Remains
#print axioms cutoff
#print axioms shiftFour
#print axioms cubeWitness
#print axioms exactReduction

end OMA.S_oeis_a225868
