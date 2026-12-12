import OMAStatements.S_oeis_a269230

/-!
# A269230 · A finite comparison and a certified initial range
Partial research by LDJAI with OpenAI Codex.
Source M. F. Hasler, OEIS A269230. Official Lean statement by @kelanok.
See README for attribution, scope and reproduction. The comparison
criterion is unconditional. The premise for the general target is open.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Hasler
open OMA.S_oeis_a269230

def zeros (m : ℕ) := (Nat.digits 10 m).count 0

lemma strip {m : ℕ} (hm : 0 < m) :
    zeros m = zeros (m/10) + if m%10 = 0 then 1 else 0 := by
  unfold zeros
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm.ne', List.count_cons]
  simp

lemma small {m : ℕ} (hm : 0 < m) (hl : m < 10) : zeros m = 0 := by
  simp [zeros,Nat.digits_of_lt 10 m hm.ne' hl,hm.ne']

lemma floorBound (n m : ℕ) (hm : 0 < m) (hz : zeros m = n) : 10^n ≤ m := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases h : m < 10
    · rw [small hm h] at hz
      subst n
      rw [pow_zero]; omega
    have hd : 0 < m/10 := by omega
    have u := ih (m/10) (by omega) _ hd rfl
    rw [strip hm] at hz
    split at hz
    · rw [←hz,pow_succ]; omega
    · rw [←hz,Nat.add_zero]; omega

lemma one (n m : ℕ) (hm : 0 < m) (hz : zeros m = n) (up : m < 10^(n+1)) :
    ∃ a, nonzeroDigit a ∧ m = a*10^n := by
  induction n generalizing m with
  | zero => exact ⟨m,⟨hm,by norm_num at up; omega⟩,by simp⟩
  | succ n ih =>
    have big : 10 ≤ m := by
      by_contra! h
      rw [small hm h] at hz
      omega
    rw [pow_succ] at up
    rw [strip hm] at hz
    have hd : 0 < m/10 := by omega
    split at hz
    · obtain ⟨a,ha,e⟩ := ih (m/10) hd (by omega) (by omega)
      refine ⟨a,ha,?_⟩
      rw [pow_succ,← Nat.mul_assoc,← e]
      omega
    · have := floorBound (n+1) (m/10) hd (by omega)
      omega

lemma two (n m : ℕ) (hm : 0 < m) (hz : zeros m = n) (up : m < 10^(n+2)) :
    (∃ a, nonzeroDigit a ∧ m = a*10^n) ∨
    (∃ a b r, nonzeroDigit a ∧ nonzeroDigit b ∧ r ≤ n ∧
      m = a*10^(n+1)+b*10^r) := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases h : m < 10
    · left
      exact one n m hm hz (lt_of_lt_of_le h (by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ n+1 by omega)))
    have hd : 0 < m/10 := by omega
    rw [strip hm] at hz
    rw [show n+2=n+1+1 by omega,pow_succ] at up
    split at hz
    · let t := zeros (m/10)
      have eq : n=t+1 := hz.symm
      subst n
      rcases ih (m/10) (by omega) t hd rfl (by dsimp [t]; rw [pow_succ,pow_succ]; omega) with ⟨a,ha,e⟩|⟨a,b,r,ha,hb,hr,e⟩
      · left
        refine ⟨a,ha,?_⟩
        rw [pow_succ,← Nat.mul_assoc,← e]
        omega
      · right
        refine ⟨a,b,r+1,ha,hb,by omega,?_⟩
        rw [pow_succ 10 (t+1),pow_succ 10 r,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.add_mul,← e]
        omega
    · obtain ⟨a,ha,e⟩ := one n (m/10) hd (by omega) (by omega)
      right
      refine ⟨a,m%10,0,ha,⟨by omega,by omega⟩,by omega,?_⟩
      rw [pow_succ,← Nat.mul_assoc,← e,pow_zero,Nat.mul_one]
      omega

def shape (n p : ℕ) : Prop :=
    (∃ a c : ℕ, nonzeroDigit a ∧ nonzeroDigit c ∧ p = a * 10^(n + 1) + c) ∨
    (∃ a b c k : ℕ, nonzeroDigit a ∧ nonzeroDigit b ∧ nonzeroDigit c ∧
      1 ≤ k ∧ k < n + 1 ∧ p = a * 10^(n + 2) + b * 10^k + c)

def boundary (n p : ℕ) : Prop :=
  ∃ a b c : ℕ, nonzeroDigit a ∧ nonzeroDigit b ∧ nonzeroDigit c ∧
    p = (10*a+b)*10^(n+1)+c

lemma classify (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hz : zeros p = n)
    (up : p < 10^(n+3)) : shape n p ∨ boundary n p := by
  have hbig : 10 ≤ p := by
    by_contra! h
    rw [small hp.pos h] at hz
    omega
  have u : p%10 ≠ 0 := by
    intro e
    have := hp.eq_one_or_self_of_dvd 2 (by exact ⟨p/2,by omega⟩)
    omega
  have hc : nonzeroDigit (p%10) := ⟨by omega,by omega⟩
  rw [strip hp.pos,if_neg u,Nat.add_zero] at hz
  rw [pow_succ] at up
  rcases two n (p/10) (by omega) hz (by omega) with ⟨a,ha,e⟩|⟨a,b,r,ha,hb,hr,e⟩
  · left; left
    refine ⟨a,p%10,ha,hc,?_⟩
    rw [pow_succ,← Nat.mul_assoc,← e]
    omega
  · have eq : p = a*10^(n+2)+b*10^(r+1)+p%10 := by
      rw [pow_succ 10 (n+1),pow_succ 10 r,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.add_mul,← e]
      omega
    rcases lt_or_eq_of_le hr with h|h
    · exact .inl (.inr ⟨a,b,p%10,r+1,ha,hb,hc,by omega,by omega,eq⟩)
    · subst r
      right
      refine ⟨a,b,p%10,ha,hb,hc,?_⟩
      refine eq.trans ?_
      rw [pow_succ 10 (n+1)]
      ring

lemma addDigit (m c : ℕ) (hc : nonzeroDigit c) : zeros (c+10*m) = zeros m := by
  obtain ⟨hl,hu⟩ := hc
  have ne : c ≠ 0 := by omega
  simp [zeros,Nat.digits_add 10 (by decide) c m (by omega) (.inl ne),ne]

lemma shift (m k : ℕ) (hm : 0 < m) : zeros (10^k*m) = k + zeros m := by
  simp [zeros,Nat.digits_base_pow_mul (by decide : 1 < 10) hm]

lemma counts (n p : ℕ) (h : shape n p) : zeros p = n := by
  rcases h with ⟨a,c,ha,hc,rfl⟩|⟨a,b,c,k,ha,hb,hc,hl,hu,rfl⟩
  · rw [show a*10^(n+1)+c=c+10*(10^n*a) by ring,addDigit _ _ hc,shift _ _ ha.1,
        small ha.1 (Nat.lt_succ_of_le ha.2), Nat.add_zero]
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let t := n-r
    have eq : n+2=t+(r+1)+1 := by dsimp [t]; omega
    have pos : 0 < b+10*(10^t*a) := Nat.add_pos_left hb.1 _
    rw [show a*10^(n+2)+b*10^(r+1)+c = c+10*(10^r*(b+10*(10^t*a))) by
          rw [eq,pow_succ,pow_add]; ring,
        addDigit _ _ hc,shift _ _ pos,addDigit _ _ hb,shift _ _ ha.1,
        small ha.1 (Nat.lt_succ_of_le ha.2)]
    dsimp [t]; omega

lemma boundary_counts (n p : ℕ) (h : boundary n p) : zeros p = n := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  have pos := Nat.add_pos_left hb.1 (10*a)
  rw [show (10*a+b)*10^(n+1)+c = c+10*(10^n*(b+10*a)) by ring,
      addDigit _ _ hc,shift _ _ pos,addDigit _ _ hb,
      small ha.1 (Nat.lt_succ_of_le ha.2),Nat.add_zero]

lemma spans (n p : ℕ) (hn : 0 < n) (h : shape n p) :
    ∃ d : ℕ, d ≤ 90 ∧ (d ≤ 9 ∨ d%10 = 0) ∧
      d*10^(n+1) ≤ p ∧ p < (d+1)*10^(n+1) := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  rcases h with ⟨a,c,ha,hc,rfl⟩|⟨a,b,c,k,ha,hb,hc,hl,hu,rfl⟩
  · refine ⟨a,by have := ha.2; omega,.inl ha.2,Nat.le_add_right _ _,?_⟩
    have := hc.2
    rw [Nat.add_mul,pow_succ,Nat.one_mul]; omega
  · refine ⟨10*a,by have := ha.2; omega,.inr (by omega),?_⟩
    have bound := (Nat.mul_le_mul_right (10^k) hb.2).trans
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 10) (show k ≤ n by omega)))
    have := hc.2
    rw [show a*10^(n+2) = 10*a*10^(n+1) by ring, Nat.add_mul (10*a) 1,Nat.one_mul]
    have e : 10^(n+1)=10^n*10 := pow_succ _ _
    omega

lemma upper (n p : ℕ) (hn : 0 < n) (h : shape n p) : p < 10^(n+3) := by
  obtain ⟨d,hd,_,_,up⟩ := spans n p hn h
  apply lt_of_lt_of_le up
  rw [show 10^(n+3) = 100*10^(n+1) by ring]
  exact Nat.mul_le_mul_right _ (by omega)

lemma separate (n p : ℕ) (hn : 0 < n) (h : shape n p) (bad : boundary n p) : False := by
  obtain ⟨d,hd,hmod,lo,up⟩ := spans n p hn h
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := bad
  unfold nonzeroDigit at *
  have big : 10 ≤ 10^(n+1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ n+1 by omega)
  rcases lt_trichotomy d (10*a+b) with lt|eq|gt
  · have := Nat.mul_le_mul_right (10^(n+1)) (show d+1 ≤ 10*a+b by omega)
    omega
  · omega
  · have := Nat.mul_le_mul_right (10^(n+1)) (show 10*a+b+1 ≤ d by omega)
    rw [Nat.add_mul _ 1,Nat.one_mul] at this
    omega

def pool (n : ℕ) := {p : ℕ | p.Prime ∧ zeros p = n}

def win (n : ℕ) : Prop :=
  ∃ q, q.Prime ∧ shape n q ∧ ∀ r, r.Prime → boundary n r → q < r

theorem race {n p : ℕ} (hn : 0 < n) (hp : IsLeast (pool n) p) :
    shape n p ↔ win n := by
  constructor
  · intro h
    refine ⟨p,hp.1.1,h,?_⟩
    intro r hr hb
    have le : p ≤ r := hp.2 (show r ∈ pool n from ⟨hr,boundary_counts n r hb⟩)
    exact lt_of_le_of_ne le (fun e => separate n p hn h (e.symm ▸ hb))
  · rintro ⟨q,hq,h,beats⟩
    have le : p ≤ q := hp.2 (show q ∈ pool n from ⟨hq,counts n q h⟩)
    rcases classify n p hn hp.1.1 hp.1.2 (lt_of_le_of_lt le (upper n q hn h)) with ok|bad
    · exact ok
    · exact False.elim ((beats p hp.1.1 bad).not_ge le)

theorem criterion :
    (∀ n p : ℕ, 0 < n → IsLeast (pool n) p → shape n p) ↔
    (∀ n : ℕ, 0 < n → (pool n).Nonempty → win n) := by
  constructor
  · intro h n hn he
    have least : IsLeast (pool n) (sInf (pool n)) := ⟨Nat.sInf_mem he,fun _ hx => Nat.sInf_le hx⟩
    exact (race hn least).mp (h n _ hn least)
  · intro h n p hn hp
    exact (race hn hp).mpr (h n hn ⟨p,hp.1⟩)

/-- A prime in the first allowed block wins before any forbidden prime. -/
theorem early {n q : ℕ} (_hn : 0 < n) (hq : q.Prime) (hs : shape n q)
    (hu : q < 11*10^(n+1)) : win n := by
  refine ⟨q,hq,hs,?_⟩
  rintro r _ ⟨a,b,c,ha,hb,hc,rfl⟩
  have := ha.1
  have := hb.1
  exact lt_of_lt_of_le hu (le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _))

theorem two_digit {n a c : ℕ} (hn : 0 < n) (ha : nonzeroDigit a) (hc : nonzeroDigit c)
    (hp : (a*10^(n+1)+c).Prime) : win n := by
  apply early hn hp (.inl ⟨a,c,ha,hc,rfl⟩)
  have big : 10 ≤ 10^(n+1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ n+1 by omega)
  have := Nat.mul_le_mul_right (10^(n+1)) ha.2
  have := hc.2
  omega

theorem leading_one {n b c k : ℕ} (hn : 0 < n) (hb : nonzeroDigit b) (hc : nonzeroDigit c)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : (10^(n+2)+b*10^k+c).Prime) : win n := by
  apply early hn hp (.inr ⟨1,b,c,k,⟨by decide,by decide⟩,hb,hc,hk,by omega,by simp⟩)
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have bnd := (Nat.mul_le_mul_right (10^k) hb.2).trans
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 10) hkn))
  have := hc.2
  rw [pow_succ 10 (n+1),pow_succ 10 n]
  omega

theorem exact_criterion : (type_of% @OMA.S_oeis_a269230.main) ↔
    (∀ n : ℕ, 0 < n → (pool n).Nonempty → win n) := criterion

#print axioms classify
#print axioms counts
#print axioms exact_criterion
#print axioms leading_one
#print axioms two_digit

namespace Cert

def mp (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t+1, a, k => if k=0 then 1 else
    ((if k%2=1 then a else 1) * mp p t (a*a%p) (k/2))%p

theorem sound (p t a k : ℕ) (h : k < 2^t) :
    (mp p t a k : ZMod p) = (a : ZMod p)^k := by
  induction t generalizing a k with
  | zero =>
    rw [pow_zero] at h
    rw [show k=0 by omega,mp,pow_zero,Nat.cast_one]
  | succ t ih =>
    rw [pow_succ] at h
    rw [mp]
    split
    · subst k; simp
    rw [ZMod.natCast_mod,Nat.cast_mul,ih _ _ (by omega),ZMod.natCast_mod,
      Nat.cast_mul,←sq,←pow_mul]
    split
    · rw [← pow_succ', show 2*(k/2)+1=k by omega]
    · rw [Nat.cast_one,one_mul,show 2*(k/2)=k by omega]

def product : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q,e)::l => q^e*product l

def primes : List (ℕ × ℕ) → Prop
  | [] => True
  | (q,_)::l => q.Prime ∧ primes l

def tests (p t a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q,_)::l => (mp p t a ((p-1)/q) % p != 1%p) && tests p t a l

lemma all_divisors (p t a q : ℕ) (l : List (ℕ × ℕ)) (hq : q.Prime)
    (hp : primes l) (hd : q ∣ product l) (ht : tests p t a l = true) :
    mp p t a ((p-1)/q) % p ≠ 1%p := by
  induction l with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons z l ih =>
    obtain ⟨r,e⟩ := z
    rw [product,hq.dvd_mul] at hd
    rw [primes] at hp
    simp only [tests,Bool.and_eq_true,bne_iff_ne] at ht
    rcases hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp.1).mp (hq.dvd_of_dvd_pow h)]
      exact ht.1
    · exact ih hp.2 h ht.2

theorem check (p t a : ℕ) (l : List (ℕ × ℕ))
    (hp : primes l) (hf : product l = p-1) (hl : p-1 < 2^t)
    (he : mp p t a (p-1) = 1) (ht : tests p t a l = true) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← sound p t a _ hl,he,Nat.cast_one]
  intro q hq hd
  rw [← sound p t a _ (lt_of_le_of_lt (Nat.div_le_self _ q) hl)]
  intro eq
  have ne := all_divisors p t a q l hq hp (hf.symm ▸ hd) ht
  exact ne ((ZMod.natCast_eq_natCast_iff _ 1 p).mp (by simpa using eq))
private theorem c101 : Nat.Prime 101 :=
  check 101 7 2 [(2,2),(5,2)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1009 : Nat.Prime 1009 :=
  check 1009 10 11 [(2,4),(3,2),(7,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5003 : Nat.Prime 5003 :=
  check 5003 13 2 [(2,1),(41,1),(61,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10007 : Nat.Prime 10007 :=
  check 10007 14 5 [(2,1),(5003,1)]
    ⟨(by decide),c5003,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2381 : Nat.Prime 2381 :=
  check 2381 12 3 [(2,2),(5,1),(7,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100003 : Nat.Prime 100003 :=
  check 100003 17 2 [(2,1),(3,1),(7,1),(2381,1)]
    ⟨(by decide),(by decide),(by decide),c2381,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c167 : Nat.Prime 167 :=
  check 167 8 5 [(2,1),(83,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c499 : Nat.Prime 499 :=
  check 499 9 7 [(2,1),(3,1),(83,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c166667 : Nat.Prime 166667 :=
  check 166667 18 2 [(2,1),(167,1),(499,1)]
    ⟨(by decide),c167,c499,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000003 : Nat.Prime 1000003 :=
  check 1000003 20 2 [(2,1),(3,1),(166667,1)]
    ⟨(by decide),(by decide),c166667,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c909091 : Nat.Prime 909091 :=
  check 909091 20 7 [(2,1),(3,3),(5,1),(7,1),(13,1),(37,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c20000003 : Nat.Prime 20000003 :=
  check 20000003 25 2 [(2,1),(11,1),(909091,1)]
    ⟨(by decide),(by decide),c909091,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c491 : Nat.Prime 491 :=
  check 491 9 2 [(2,1),(5,1),(7,2)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4243 : Nat.Prime 4243 :=
  check 4243 13 2 [(2,1),(3,1),(7,1),(101,1)]
    ⟨(by decide),(by decide),(by decide),c101,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c101833 : Nat.Prime 101833 :=
  check 101833 17 5 [(2,3),(3,1),(4243,1)]
    ⟨(by decide),(by decide),c4243,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000007 : Nat.Prime 100000007 :=
  check 100000007 27 5 [(2,1),(491,1),(101833,1)]
    ⟨(by decide),c491,c101833,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c148721 : Nat.Prime 148721 :=
  check 148721 18 6 [(2,4),(5,1),(11,1),(13,2)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c500000003 : Nat.Prime 500000003 :=
  check 500000003 29 2 [(2,1),(41,2),(148721,1)]
    ⟨(by decide),(by decide),c148721,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000007 : Nat.Prime 1000000007 :=
  check 1000000007 30 5 [(2,1),(500000003,1)]
    ⟨(by decide),c500000003,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c30000000001 : Nat.Prime 30000000001 :=
  check 30000000001 35 29 [(2,10),(3,1),(5,10)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c257 : Nat.Prime 257 :=
  check 257 9 3 [(2,8)]
    ⟨(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1543 : Nat.Prime 1543 :=
  check 1543 11 5 [(2,1),(3,1),(257,1)]
    ⟨(by decide),(by decide),c257,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5801 : Nat.Prime 5801 :=
  check 5801 13 3 [(2,3),(5,2),(29,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1543067 : Nat.Prime 1543067 :=
  check 1543067 21 2 [(2,1),(7,1),(19,1),(5801,1)]
    ⟨(by decide),(by decide),(by decide),c5801,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000003 : Nat.Prime 100000000003 :=
  check 100000000003 37 2 [(2,1),(3,1),(7,1),(1543,1),(1543067,1)]
    ⟨(by decide),(by decide),(by decide),c1543,c1543067,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c137 : Nat.Prime 137 :=
  check 137 8 3 [(2,3),(17,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c99990001 : Nat.Prime 99990001 :=
  check 99990001 27 13 [(2,4),(3,2),(5,4),(11,1),(101,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c101,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2000000000003 : Nat.Prime 2000000000003 :=
  check 2000000000003 41 2 [(2,1),(73,1),(137,1),(99990001,1)]
    ⟨(by decide),(by decide),c137,c99990001,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c40000000000001 : Nat.Prime 40000000000001 :=
  check 40000000000001 46 3 [(2,15),(5,13)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9901 : Nat.Prime 9901 :=
  check 9901 14 2 [(2,2),(3,2),(5,2),(11,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c965250965251 : Nat.Prime 965250965251 :=
  check 965250965251 40 2 [(2,1),(3,3),(5,3),(11,1),(13,1),(101,1),(9901,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c101,c9901,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000037 : Nat.Prime 1000000000000037 :=
  check 1000000000000037 50 2 [(2,2),(7,1),(37,1),(965250965251,1)]
    ⟨(by decide),(by decide),(by decide),c965250965251,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c6000000000000001 : Nat.Prime 6000000000000001 :=
  check 6000000000000001 53 17 [(2,16),(3,1),(5,15)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c353 : Nat.Prime 353 :=
  check 353 9 3 [(2,5),(11,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c449 : Nat.Prime 449 :=
  check 449 9 3 [(2,6),(7,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c641 : Nat.Prime 641 :=
  check 641 10 3 [(2,7),(5,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1409 : Nat.Prime 1409 :=
  check 1409 11 3 [(2,7),(11,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c69857 : Nat.Prime 69857 :=
  check 69857 17 3 [(2,5),(37,1),(59,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c20000000000000003 : Nat.Prime 20000000000000003 :=
  check 20000000000000003 55 2 [(2,1),(353,1),(449,1),(641,1),(1409,1),(69857,1)]
    ⟨(by decide),c353,c449,c641,c1409,c69857,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c65701 : Nat.Prime 65701 :=
  check 65701 17 6 [(2,2),(3,2),(5,2),(73,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c331 : Nat.Prime 331 :=
  check 331 9 3 [(2,1),(3,1),(5,1),(11,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c149 : Nat.Prime 149 :=
  check 149 8 2 [(2,2),(37,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2087 : Nat.Prime 2087 :=
  check 2087 12 5 [(2,1),(7,1),(149,1)]
    ⟨(by decide),(by decide),c149,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c594085421 : Nat.Prime 594085421 :=
  check 594085421 30 3 [(2,2),(5,1),(43,1),(331,1),(2087,1)]
    ⟨(by decide),(by decide),(by decide),c331,c2087,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000003 : Nat.Prime 100000000000000003 :=
  check 100000000000000003 57 2 [(2,1),(3,1),(7,1),(61,1),(65701,1),(594085421,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c65701,c594085421,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c131 : Nat.Prime 131 :=
  check 131 8 2 [(2,1),(5,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1427 : Nat.Prime 1427 :=
  check 1427 11 2 [(2,1),(23,1),(31,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c191 : Nat.Prime 191 :=
  check 191 8 19 [(2,1),(5,1),(19,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c234931 : Nat.Prime 234931 :=
  check 234931 18 3 [(2,1),(3,1),(5,1),(41,1),(191,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c191,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c8740842787 : Nat.Prime 8740842787 :=
  check 8740842787 34 2 [(2,1),(3,3),(13,1),(53,1),(234931,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c234931,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c52445056723 : Nat.Prime 52445056723 :=
  check 52445056723 36 11 [(2,1),(3,1),(8740842787,1)]
    ⟨(by decide),(by decide),c8740842787,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000003 : Nat.Prime 1000000000000000003 :=
  check 1000000000000000003 60 2 [(2,1),(3,1),(17,1),(131,1),(1427,1),(52445056723,1)]
    ⟨(by decide),(by decide),(by decide),c131,c1427,c52445056723,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c127 : Nat.Prime 127 :=
  check 127 7 3 [(2,1),(3,2),(7,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c52579 : Nat.Prime 52579 :=
  check 52579 16 2 [(2,1),(3,2),(23,1),(127,1)]
    ⟨(by decide),(by decide),(by decide),c127,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c333667 : Nat.Prime 333667 :=
  check 333667 19 2 [(2,1),(3,3),(37,1),(167,1)]
    ⟨(by decide),(by decide),(by decide),c167,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c909090909090909091 : Nat.Prime 909090909090909091 :=
  check 909090909090909091 60 22 [(2,1),(3,4),(5,1),(7,1),(13,1),(19,1),(37,1),(52579,1),(333667,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),c52579,c333667,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c60000000000000000007 : Nat.Prime 60000000000000000007 :=
  check 60000000000000000007 66 6 [(2,1),(3,1),(11,1),(909090909090909091,1)]
    ⟨(by decide),(by decide),(by decide),c909090909090909091,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2251 : Nat.Prime 2251 :=
  check 2251 12 7 [(2,1),(3,2),(5,3)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2221 : Nat.Prime 2221 :=
  check 2221 12 2 [(2,2),(3,1),(5,1),(37,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c39979 : Nat.Prime 39979 :=
  check 39979 16 3 [(2,1),(3,2),(2221,1)]
    ⟨(by decide),(by decide),c2221,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4033881101 : Nat.Prime 4033881101 :=
  check 4033881101 32 2 [(2,2),(5,2),(1009,1),(39979,1)]
    ⟨(by decide),(by decide),c1009,c39979,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2936665441529 : Nat.Prime 2936665441529 :=
  check 2936665441529 42 3 [(2,3),(7,1),(13,1),(4033881101,1)]
    ⟨(by decide),(by decide),(by decide),c4033881101,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c500000000000000000003 : Nat.Prime 500000000000000000003 :=
  check 500000000000000000003 69 2 [(2,1),(59,1),(641,1),(2251,1),(2936665441529,1)]
    ⟨(by decide),(by decide),c641,c2251,c2936665441529,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2689 : Nat.Prime 2689 :=
  check 2689 12 19 [(2,7),(3,1),(7,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c199 : Nat.Prime 199 :=
  check 199 8 3 [(2,1),(3,2),(11,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c459691 : Nat.Prime 459691 :=
  check 459691 19 3 [(2,1),(3,1),(5,1),(7,1),(11,1),(199,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c199,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c8000000000000000000009 : Nat.Prime 8000000000000000000009 :=
  check 8000000000000000000009 73 19 [(2,3),(7,2),(11,1),(13,1),(127,1),(2689,1),(909091,1),(459691,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c127,c2689,c909091,c459691,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c11161 : Nat.Prime 11161 :=
  check 11161 14 7 [(2,3),(3,2),(5,1),(31,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1093 : Nat.Prime 1093 :=
  check 1093 11 5 [(2,2),(3,1),(7,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4373 : Nat.Prime 4373 :=
  check 4373 13 2 [(2,2),(1093,1)]
    ⟨(by decide),c1093,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c8747 : Nat.Prime 8747 :=
  check 8747 14 2 [(2,1),(4373,1)]
    ⟨(by decide),c4373,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c647 : Nat.Prime 647 :=
  check 647 10 5 [(2,1),(17,1),(19,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c58231 : Nat.Prime 58231 :=
  check 58231 16 6 [(2,1),(3,2),(5,1),(647,1)]
    ⟨(by decide),(by decide),(by decide),c647,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c83686681651 : Nat.Prime 83686681651 :=
  check 83686681651 37 3 [(2,1),(3,1),(5,2),(11,1),(13,1),(67,1),(58231,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),c58231,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000009 : Nat.Prime 10000000000000000000009 :=
  check 10000000000000000000009 74 7 [(2,3),(3,2),(17,1),(11161,1),(8747,1),(83686681651,1)]
    ⟨(by decide),(by decide),(by decide),c11161,c8747,c83686681651,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c277 : Nat.Prime 277 :=
  check 277 9 5 [(2,2),(3,1),(23,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c13297 : Nat.Prime 13297 :=
  check 13297 14 5 [(2,4),(3,1),(277,1)]
    ⟨(by decide),(by decide),c277,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1613 : Nat.Prime 1613 :=
  check 1613 11 3 [(2,2),(13,1),(31,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c80651 : Nat.Prime 80651 :=
  check 80651 17 2 [(2,1),(5,2),(1613,1)]
    ⟨(by decide),(by decide),c1613,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c483907 : Nat.Prime 483907 :=
  check 483907 19 2 [(2,1),(3,1),(80651,1)]
    ⟨(by decide),(by decide),c80651,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2143 : Nat.Prime 2143 :=
  check 2143 12 3 [(2,1),(3,2),(7,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2753 : Nat.Prime 2753 :=
  check 2753 12 3 [(2,6),(43,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c616673 : Nat.Prime 616673 :=
  check 616673 20 3 [(2,5),(7,1),(2753,1)]
    ⟨(by decide),(by decide),c2753,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1387606750951 : Nat.Prime 1387606750951 :=
  check 1387606750951 41 7 [(2,1),(3,1),(5,2),(7,1),(2143,1),(616673,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c2143,c616673,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000049 : Nat.Prime 1000000000000000000000049 :=
  check 1000000000000000000000049 80 3 [(2,4),(7,1),(13297,1),(483907,1),(1387606750951,1)]
    ⟨(by decide),(by decide),c13297,c483907,c1387606750951,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c139 : Nat.Prime 139 :=
  check 139 8 2 [(2,1),(3,1),(23,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4219 : Nat.Prime 4219 :=
  check 4219 13 2 [(2,1),(3,1),(19,1),(37,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1240387 : Nat.Prime 1240387 :=
  check 1240387 21 2 [(2,1),(3,1),(7,2),(4219,1)]
    ⟨(by decide),(by decide),(by decide),c4219,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1724137931 : Nat.Prime 1724137931 :=
  check 1724137931 31 2 [(2,1),(5,1),(139,1),(1240387,1)]
    ⟨(by decide),(by decide),c139,c1240387,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2463054187192118226601 : Nat.Prime 2463054187192118226601 :=
  check 2463054187192118226601 72 17 [(2,3),(3,1),(5,2),(1543,1),(1543067,1),(1724137931,1)]
    ⟨(by decide),(by decide),(by decide),c1543,c1543067,c1724137931,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000007 : Nat.Prime 1000000000000000000000007 :=
  check 1000000000000000000000007 80 5 [(2,1),(7,1),(29,1),(2463054187192118226601,1)]
    ⟨(by decide),(by decide),(by decide),c2463054187192118226601,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c431 : Nat.Prime 431 :=
  check 431 9 7 [(2,1),(5,1),(43,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c863 : Nat.Prime 863 :=
  check 863 10 5 [(2,1),(431,1)]
    ⟨(by decide),c431,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1291 : Nat.Prime 1291 :=
  check 1291 11 2 [(2,1),(3,1),(5,1),(43,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c179 : Nat.Prime 179 :=
  check 179 8 2 [(2,1),(89,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c359 : Nat.Prime 359 :=
  check 359 9 7 [(2,1),(179,1)]
    ⟨(by decide),c179,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c719 : Nat.Prime 719 :=
  check 719 10 11 [(2,1),(359,1)]
    ⟨(by decide),c359,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c247337 : Nat.Prime 247337 :=
  check 247337 18 3 [(2,3),(43,1),(719,1)]
    ⟨(by decide),(by decide),c719,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c281 : Nat.Prime 281 :=
  check 281 9 3 [(2,3),(5,1),(7,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5059 : Nat.Prime 5059 :=
  check 5059 13 2 [(2,1),(3,2),(281,1)]
    ⟨(by decide),(by decide),c281,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c11471 : Nat.Prime 11471 :=
  check 11471 14 11 [(2,1),(5,1),(31,1),(37,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c22943 : Nat.Prime 22943 :=
  check 22943 15 5 [(2,1),(11471,1)]
    ⟨(by decide),c11471,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c110033067877 : Nat.Prime 110033067877 :=
  check 110033067877 37 2 [(2,2),(3,1),(79,1),(5059,1),(22943,1)]
    ⟨(by decide),(by decide),(by decide),c5059,c22943,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000067 : Nat.Prime 100000000000000000000000067 :=
  check 100000000000000000000000067 87 2 [(2,1),(17,1),(97,1),(863,1),(1291,1),(247337,1),(110033067877,1)]
    ⟨(by decide),(by decide),(by decide),c863,c1291,c247337,c110033067877,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c600000000000000000000000001 : Nat.Prime 600000000000000000000000001 :=
  check 600000000000000000000000001 89 11 [(2,27),(3,1),(5,26)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9000000000000000000000000001 : Nat.Prime 9000000000000000000000000001 :=
  check 9000000000000000000000000001 93 13 [(2,27),(3,2),(5,27)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c30000000000000000000000000001 : Nat.Prime 30000000000000000000000000001 :=
  check 30000000000000000000000000001 95 17 [(2,28),(3,1),(5,28)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c17041 : Nat.Prime 17041 :=
  check 17041 15 7 [(2,4),(3,1),(5,1),(71,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c7687 : Nat.Prime 7687 :=
  check 7687 13 6 [(2,1),(3,2),(7,1),(61,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c445847 : Nat.Prime 445847 :=
  check 445847 19 5 [(2,1),(29,1),(7687,1)]
    ⟨(by decide),(by decide),c7687,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c197 : Nat.Prime 197 :=
  check 197 8 2 [(2,2),(7,2)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c397 : Nat.Prime 397 :=
  check 397 9 5 [(2,2),(3,2),(11,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c26203 : Nat.Prime 26203 :=
  check 26203 15 3 [(2,1),(3,1),(11,1),(397,1)]
    ⟨(by decide),(by decide),(by decide),c397,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c12541 : Nat.Prime 12541 :=
  check 12541 14 14 [(2,2),(3,1),(5,1),(11,1),(19,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c111188507 : Nat.Prime 111188507 :=
  check 111188507 27 2 [(2,1),(11,1),(13,1),(31,1),(12541,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c12541,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c313378923550840603 : Nat.Prime 313378923550840603 :=
  check 313378923550840603 59 3 [(2,1),(3,1),(7,1),(13,1),(197,1),(26203,1),(111188507,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c197,c26203,c111188507,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c300000000000000000000000000007 : Nat.Prime 300000000000000000000000000007 :=
  check 300000000000000000000000000007 98 6 [(2,1),(3,2),(7,1),(17041,1),(445847,1),(313378923550840603,1)]
    ⟨(by decide),(by decide),(by decide),c17041,c445847,c313378923550840603,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c569 : Nat.Prime 569 :=
  check 569 10 3 [(2,3),(71,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c743 : Nat.Prime 743 :=
  check 743 10 5 [(2,1),(7,1),(53,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c55807 : Nat.Prime 55807 :=
  check 55807 16 3 [(2,1),(3,1),(71,1),(131,1)]
    ⟨(by decide),(by decide),(by decide),c131,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c929 : Nat.Prime 929 :=
  check 929 10 3 [(2,5),(29,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1742088671 : Nat.Prime 1742088671 :=
  check 1742088671 31 7 [(2,1),(5,1),(7,2),(43,1),(89,1),(929,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c929,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c50411 : Nat.Prime 50411 :=
  check 50411 16 2 [(2,1),(5,1),(71,2)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c90103763225619307 : Nat.Prime 90103763225619307 :=
  check 90103763225619307 57 3 [(2,1),(3,3),(19,1),(1742088671,1),(50411,1)]
    ⟨(by decide),(by decide),(by decide),c1742088671,c50411,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000033 : Nat.Prime 10000000000000000000000000000033 :=
  check 10000000000000000000000000000033 103 11 [(2,5),(3,1),(7,2),(569,1),(743,1),(55807,1),(90103763225619307,1)]
    ⟨(by decide),(by decide),(by decide),c569,c743,c55807,c90103763225619307,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c557 : Nat.Prime 557 :=
  check 557 10 2 [(2,2),(139,1)]
    ⟨(by decide),c139,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c809 : Nat.Prime 809 :=
  check 809 10 3 [(2,3),(101,1)]
    ⟨(by decide),c101,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3313 : Nat.Prime 3313 :=
  check 3313 12 10 [(2,4),(3,2),(23,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4861 : Nat.Prime 4861 :=
  check 4861 13 11 [(2,2),(3,5),(5,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1063 : Nat.Prime 1063 :=
  check 1063 11 3 [(2,1),(3,2),(59,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c6379 : Nat.Prime 6379 :=
  check 6379 13 2 [(2,1),(3,1),(1063,1)]
    ⟨(by decide),(by decide),c1063,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c178613 : Nat.Prime 178613 :=
  check 178613 18 3 [(2,2),(7,1),(6379,1)]
    ⟨(by decide),(by decide),c6379,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c421 : Nat.Prime 421 :=
  check 421 9 2 [(2,2),(3,1),(5,1),(7,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c37049 : Nat.Prime 37049 :=
  check 37049 16 6 [(2,3),(11,1),(421,1)]
    ⟨(by decide),(by decide),c421,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c108924061 : Nat.Prime 108924061 :=
  check 108924061 27 14 [(2,2),(3,1),(5,1),(7,2),(37049,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c37049,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c50000000000000000000000000000003 : Nat.Prime 50000000000000000000000000000003 :=
  check 50000000000000000000000000000003 106 2 [(2,1),(13,1),(53,1),(257,1),(557,1),(809,1),(3313,1),(4861,1),(178613,1),(108924061,1)]
    ⟨(by decide),(by decide),(by decide),c257,c557,c809,c3313,c4861,c178613,c108924061,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000061 : Nat.Prime 1000000000000000000000000000000061 :=
  check 1000000000000000000000000000000061 110 3 [(2,2),(5,1),(50000000000000000000000000000003,1)]
    ⟨(by decide),(by decide),c50000000000000000000000000000003,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c7253 : Nat.Prime 7253 :=
  check 7253 13 2 [(2,2),(7,2),(37,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c109 : Nat.Prime 109 :=
  check 109 7 6 [(2,2),(3,3)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2399 : Nat.Prime 2399 :=
  check 2399 12 11 [(2,1),(11,1),(109,1)]
    ⟨(by decide),(by decide),c109,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4799 : Nat.Prime 4799 :=
  check 4799 13 7 [(2,1),(2399,1)]
    ⟨(by decide),c2399,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c947 : Nat.Prime 947 :=
  check 947 10 2 [(2,1),(11,1),(43,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4049 : Nat.Prime 4049 :=
  check 4049 12 3 [(2,4),(11,1),(23,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c199388957 : Nat.Prime 199388957 :=
  check 199388957 28 2 [(2,2),(13,1),(947,1),(4049,1)]
    ⟨(by decide),(by decide),c947,c4049,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2213 : Nat.Prime 2213 :=
  check 2213 12 2 [(2,2),(7,1),(79,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c233 : Nat.Prime 233 :=
  check 233 8 3 [(2,3),(29,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c467 : Nat.Prime 467 :=
  check 467 9 2 [(2,1),(233,1)]
    ⟨(by decide),c233,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c14011 : Nat.Prime 14011 :=
  check 14011 14 2 [(2,1),(3,1),(5,1),(467,1)]
    ⟨(by decide),(by decide),(by decide),c467,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c186038059 : Nat.Prime 186038059 :=
  check 186038059 28 3 [(2,1),(3,1),(2213,1),(14011,1)]
    ⟨(by decide),(by decide),c2213,c14011,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c7789726254726037231 : Nat.Prime 7789726254726037231 :=
  check 7789726254726037231 63 3 [(2,1),(3,1),(5,1),(7,1),(199388957,1),(186038059,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c199388957,c186038059,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c514869746532372156820177 : Nat.Prime 514869746532372156820177 :=
  check 514869746532372156820177 79 5 [(2,4),(3,5),(17,1),(7789726254726037231,1)]
    ⟨(by decide),(by decide),(by decide),c7789726254726037231,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000603 : Nat.Prime 10000000000000000000000000000000603 :=
  check 10000000000000000000000000000000603 113 3 [(2,1),(3,2),(31,1),(7253,1),(4799,1),(514869746532372156820177,1)]
    ⟨(by decide),(by decide),(by decide),c7253,c4799,c514869746532372156820177,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1459 : Nat.Prime 1459 :=
  check 1459 11 3 [(2,1),(3,6)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c59453 : Nat.Prime 59453 :=
  check 59453 16 2 [(2,2),(89,1),(167,1)]
    ⟨(by decide),(by decide),c167,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c118907 : Nat.Prime 118907 :=
  check 118907 17 2 [(2,1),(59453,1)]
    ⟨(by decide),c59453,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c944597209 : Nat.Prime 944597209 :=
  check 944597209 30 7 [(2,3),(3,1),(331,1),(118907,1)]
    ⟨(by decide),(by decide),c331,c118907,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c211 : Nat.Prime 211 :=
  check 211 8 2 [(2,1),(3,1),(5,1),(7,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c12071 : Nat.Prime 12071 :=
  check 12071 14 11 [(2,1),(5,1),(17,1),(71,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c349 : Nat.Prime 349 :=
  check 349 9 2 [(2,2),(3,1),(29,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c249187 : Nat.Prime 249187 :=
  check 249187 18 3 [(2,1),(3,1),(7,1),(17,1),(349,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c349,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c117307 : Nat.Prime 117307 :=
  check 117307 17 5 [(2,1),(3,2),(7,3),(19,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2815369 : Nat.Prime 2815369 :=
  check 2815369 22 13 [(2,3),(3,1),(117307,1)]
    ⟨(by decide),(by decide),c117307,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c11261477 : Nat.Prime 11261477 :=
  check 11261477 24 2 [(2,2),(2815369,1)]
    ⟨(by decide),c2815369,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c28589491589560552877 : Nat.Prime 28589491589560552877 :=
  check 28589491589560552877 65 2 [(2,2),(211,1),(12071,1),(249187,1),(11261477,1)]
    ⟨(by decide),c211,c12071,c249187,c11261477,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000002007 : Nat.Prime 100000000000000000000000000000002007 :=
  check 100000000000000000000000000000002007 117 5 [(2,1),(3,3),(47,1),(1459,1),(944597209,1),(28589491589560552877,1)]
    ⟨(by decide),(by decide),(by decide),c1459,c944597209,c28589491589560552877,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9091 : Nat.Prime 9091 :=
  check 9091 14 3 [(2,1),(3,2),(5,1),(101,1)]
    ⟨(by decide),(by decide),(by decide),c101,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c193 : Nat.Prime 193 :=
  check 193 8 5 [(2,6),(3,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c307 : Nat.Prime 307 :=
  check 307 9 5 [(2,1),(3,2),(17,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4147571 : Nat.Prime 4147571 :=
  check 4147571 22 2 [(2,1),(5,1),(7,1),(193,1),(307,1)]
    ⟨(by decide),(by decide),(by decide),c193,c307,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1201 : Nat.Prime 1201 :=
  check 1201 11 11 [(2,4),(3,1),(5,2)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c33629 : Nat.Prime 33629 :=
  check 33629 16 2 [(2,2),(7,1),(1201,1)]
    ⟨(by decide),(by decide),c1201,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c151 : Nat.Prime 151 :=
  check 151 8 6 [(2,1),(3,1),(5,2)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5171 : Nat.Prime 5171 :=
  check 5171 13 2 [(2,1),(5,1),(11,1),(47,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c558469 : Nat.Prime 558469 :=
  check 558469 20 2 [(2,2),(3,3),(5171,1)]
    ⟨(by decide),(by decide),c5171,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c28165825547 : Nat.Prime 28165825547 :=
  check 28165825547 35 2 [(2,1),(151,1),(167,1),(558469,1)]
    ⟨(by decide),c151,c167,c558469,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c265212793249617641 : Nat.Prime 265212793249617641 :=
  check 265212793249617641 58 6 [(2,3),(5,1),(7,1),(33629,1),(28165825547,1)]
    ⟨(by decide),(by decide),(by decide),c33629,c28165825547,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c200000000000000000000000000000000003 : Nat.Prime 200000000000000000000000000000000003 :=
  check 200000000000000000000000000000000003 118 5 [(2,1),(11,1),(9091,1),(909091,1),(4147571,1),(265212793249617641,1)]
    ⟨(by decide),(by decide),c9091,c909091,c4147571,c265212793249617641,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3000000000000000000000000000000000001 : Nat.Prime 3000000000000000000000000000000000001 :=
  check 3000000000000000000000000000000000001 122 29 [(2,36),(3,1),(5,36)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c379 : Nat.Prime 379 :=
  check 379 9 2 [(2,1),(3,3),(7,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c271 : Nat.Prime 271 :=
  check 271 9 6 [(2,1),(3,3),(5,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2711 : Nat.Prime 2711 :=
  check 2711 12 7 [(2,1),(5,1),(271,1)]
    ⟨(by decide),(by decide),c271,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c103 : Nat.Prime 103 :=
  check 103 7 5 [(2,1),(3,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c691 : Nat.Prime 691 :=
  check 691 10 3 [(2,1),(3,1),(5,1),(23,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2419883 : Nat.Prime 2419883 :=
  check 2419883 22 5 [(2,1),(17,1),(103,1),(691,1)]
    ⟨(by decide),(by decide),c103,c691,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2833 : Nat.Prime 2833 :=
  check 2833 12 5 [(2,4),(3,1),(59,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c45329 : Nat.Prime 45329 :=
  check 45329 16 3 [(2,4),(2833,1)]
    ⟨(by decide),c2833,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c389 : Nat.Prime 389 :=
  check 389 9 2 [(2,2),(97,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1103 : Nat.Prime 1103 :=
  check 1103 11 5 [(2,1),(19,1),(29,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c33091 : Nat.Prime 33091 :=
  check 33091 16 3 [(2,1),(3,1),(5,1),(1103,1)]
    ⟨(by decide),(by decide),(by decide),c1103,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c154468789 : Nat.Prime 154468789 :=
  check 154468789 28 2 [(2,2),(3,1),(389,1),(33091,1)]
    ⟨(by decide),(by decide),c389,c33091,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c294080460936403 : Nat.Prime 294080460936403 :=
  check 294080460936403 49 2 [(2,1),(3,1),(7,1),(45329,1),(154468789,1)]
    ⟨(by decide),(by decide),(by decide),c45329,c154468789,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c55875287577916571 : Nat.Prime 55875287577916571 :=
  check 55875287577916571 56 2 [(2,1),(5,1),(19,1),(294080460936403,1)]
    ⟨(by decide),(by decide),(by decide),c294080460936403,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c57328045054942401847 : Nat.Prime 57328045054942401847 :=
  check 57328045054942401847 66 5 [(2,1),(3,3),(19,1),(55875287577916571,1)]
    ⟨(by decide),(by decide),(by decide),c55875287577916571,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5503492325274470577313 : Nat.Prime 5503492325274470577313 :=
  check 5503492325274470577313 73 11 [(2,5),(3,1),(57328045054942401847,1)]
    ⟨(by decide),(by decide),c57328045054942401847,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2317298508229816133022945101947 : Nat.Prime 2317298508229816133022945101947 :=
  check 2317298508229816133022945101947 101 2 [(2,1),(3,1),(29,1),(2419883,1),(5503492325274470577313,1)]
    ⟨(by decide),(by decide),(by decide),c2419883,c5503492325274470577313,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000050007 : Nat.Prime 100000000000000000000000000000000050007 :=
  check 100000000000000000000000000000000050007 127 3 [(2,1),(3,1),(7,1),(379,1),(2711,1),(2317298508229816133022945101947,1)]
    ⟨(by decide),(by decide),(by decide),c379,c2711,c2317298508229816133022945101947,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c600000000000000000000000000000000000001 : Nat.Prime 600000000000000000000000000000000000001 :=
  check 600000000000000000000000000000000000001 129 7 [(2,39),(3,1),(5,38)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1153 : Nat.Prime 1153 :=
  check 1153 11 5 [(2,7),(3,2)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1193 : Nat.Prime 1193 :=
  check 1193 11 3 [(2,3),(149,1)]
    ⟨(by decide),c149,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c576183211 : Nat.Prime 576183211 :=
  check 576183211 30 2 [(2,1),(3,1),(5,1),(17,1),(947,1),(1193,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c947,c1193,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c619 : Nat.Prime 619 :=
  check 619 10 2 [(2,1),(3,1),(103,1)]
    ⟨(by decide),(by decide),c103,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c17333 : Nat.Prime 17333 :=
  check 17333 15 2 [(2,2),(7,1),(619,1)]
    ⟨(by decide),(by decide),c619,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3547 : Nat.Prime 3547 :=
  check 3547 12 2 [(2,1),(3,2),(197,1)]
    ⟨(by decide),(by decide),c197,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c106411 : Nat.Prime 106411 :=
  check 106411 17 2 [(2,1),(3,1),(5,1),(3547,1)]
    ⟨(by decide),(by decide),(by decide),c3547,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c7584262700657 : Nat.Prime 7584262700657 :=
  check 7584262700657 43 3 [(2,4),(257,1),(17333,1),(106411,1)]
    ⟨(by decide),c257,c17333,c106411,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c146769726503064783847 : Nat.Prime 146769726503064783847 :=
  check 146769726503064783847 67 6 [(2,1),(3,1),(7,1),(13,1),(23,2),(67,1),(7584262700657,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),c7584262700657,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c40152902251774758279528444315958771 : Nat.Prime 40152902251774758279528444315958771 :=
  check 40152902251774758279528444315958771 115 10 [(2,1),(3,1),(5,1),(7,2),(17,1),(19,1),(576183211,1),(146769726503064783847,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),c576183211,c146769726503064783847,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000900000009 : Nat.Prime 10000000000000000000000000000000900000009 :=
  check 10000000000000000000000000000000900000009 133 11 [(2,3),(3,3),(1153,1),(40152902251774758279528444315958771,1)]
    ⟨(by decide),(by decide),c1153,c40152902251774758279528444315958771,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4457 : Nat.Prime 4457 :=
  check 4457 13 3 [(2,3),(557,1)]
    ⟨(by decide),c557,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c593 : Nat.Prime 593 :=
  check 593 10 3 [(2,4),(37,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3559 : Nat.Prime 3559 :=
  check 3559 12 3 [(2,1),(3,1),(593,1)]
    ⟨(by decide),(by decide),c593,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1597 : Nat.Prime 1597 :=
  check 1597 11 11 [(2,2),(3,1),(7,1),(19,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c249133 : Nat.Prime 249133 :=
  check 249133 18 2 [(2,2),(3,1),(13,1),(1597,1)]
    ⟨(by decide),(by decide),(by decide),c1597,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c107 : Nat.Prime 107 :=
  check 107 7 2 [(2,1),(53,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c88811 : Nat.Prime 88811 :=
  check 88811 17 2 [(2,1),(5,1),(83,1),(107,1)]
    ⟨(by decide),(by decide),(by decide),c107,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c532867 : Nat.Prime 532867 :=
  check 532867 20 2 [(2,1),(3,1),(88811,1)]
    ⟨(by decide),(by decide),c88811,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3541 : Nat.Prime 3541 :=
  check 3541 12 7 [(2,2),(3,1),(5,1),(59,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c23087 : Nat.Prime 23087 :=
  check 23087 15 5 [(2,1),(7,1),(17,1),(97,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5209 : Nat.Prime 5209 :=
  check 5209 13 17 [(2,3),(3,1),(7,1),(31,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9053243 : Nat.Prime 9053243 :=
  check 9053243 24 2 [(2,1),(11,1),(79,1),(5209,1)]
    ⟨(by decide),(by decide),(by decide),c5209,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c108638917 : Nat.Prime 108638917 :=
  check 108638917 27 6 [(2,2),(3,1),(9053243,1)]
    ⟨(by decide),(by decide),c9053243,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3481488173929980089 : Nat.Prime 3481488173929980089 :=
  check 3481488173929980089 62 3 [(2,3),(7,2),(3541,1),(23087,1),(108638917,1)]
    ⟨(by decide),(by decide),c3541,c23087,c108638917,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5609154139555754992147184204621943011 : Nat.Prime 5609154139555754992147184204621943011 :=
  check 5609154139555754992147184204621943011 123 2 [(2,1),(5,1),(11,1),(31,1),(3559,1),(249133,1),(532867,1),(3481488173929980089,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c3559,c249133,c532867,c3481488173929980089,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000000000109 : Nat.Prime 100000000000000000000000000000000000000109 :=
  check 100000000000000000000000000000000000000109 137 2 [(2,2),(4457,1),(5609154139555754992147184204621943011,1)]
    ⟨(by decide),c4457,c5609154139555754992147184204621943011,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c184609 : Nat.Prime 184609 :=
  check 184609 18 11 [(2,5),(3,2),(641,1)]
    ⟨(by decide),(by decide),c641,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c6491 : Nat.Prime 6491 :=
  check 6491 13 2 [(2,1),(5,1),(11,1),(59,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c12983 : Nat.Prime 12983 :=
  check 12983 14 5 [(2,1),(6491,1)]
    ⟨(by decide),c6491,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c185641 : Nat.Prime 185641 :=
  check 185641 18 41 [(2,3),(3,1),(5,1),(7,1),(13,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c38613329 : Nat.Prime 38613329 :=
  check 38613329 26 3 [(2,4),(13,1),(185641,1)]
    ⟨(by decide),(by decide),c185641,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1663 : Nat.Prime 1663 :=
  check 1663 11 3 [(2,1),(3,1),(277,1)]
    ⟨(by decide),(by decide),c277,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c106433 : Nat.Prime 106433 :=
  check 106433 17 3 [(2,6),(1663,1)]
    ⟨(by decide),c1663,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c8059393 : Nat.Prime 8059393 :=
  check 8059393 23 5 [(2,9),(3,3),(11,1),(53,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c251 : Nat.Prime 251 :=
  check 251 8 6 [(2,1),(5,3)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c503 : Nat.Prime 503 :=
  check 503 9 5 [(2,1),(251,1)]
    ⟨(by decide),c251,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3019 : Nat.Prime 3019 :=
  check 3019 12 2 [(2,1),(3,1),(503,1)]
    ⟨(by decide),(by decide),c503,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2336707 : Nat.Prime 2336707 :=
  check 2336707 22 2 [(2,1),(3,2),(43,1),(3019,1)]
    ⟨(by decide),(by decide),(by decide),c3019,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9188137927562650566073 : Nat.Prime 9188137927562650566073 :=
  check 9188137927562650566073 73 5 [(2,3),(3,1),(191,1),(106433,1),(8059393,1),(2336707,1)]
    ⟨(by decide),(by decide),c191,c106433,c8059393,c2336707,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1800875033802279510950309 : Nat.Prime 1800875033802279510950309 :=
  check 1800875033802279510950309 81 2 [(2,2),(7,2),(9188137927562650566073,1)]
    ⟨(by decide),(by decide),c9188137927562650566073,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000000000090003 : Nat.Prime 1000000000000000000000000000000000000090003 :=
  check 1000000000000000000000000000000000000090003 140 2 [(2,1),(3,1),(184609,1),(12983,1),(38613329,1),(1800875033802279510950309,1)]
    ⟨(by decide),(by decide),c184609,c12983,c38613329,c1800875033802279510950309,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9109 : Nat.Prime 9109 :=
  check 9109 14 10 [(2,2),(3,2),(11,1),(23,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c273271 : Nat.Prime 273271 :=
  check 273271 19 6 [(2,1),(3,1),(5,1),(9109,1)]
    ⟨(by decide),(by decide),(by decide),c9109,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c86900179 : Nat.Prime 86900179 :=
  check 86900179 27 2 [(2,1),(3,1),(53,1),(273271,1)]
    ⟨(by decide),(by decide),(by decide),c273271,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c181 : Nat.Prime 181 :=
  check 181 8 2 [(2,2),(3,2),(5,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c271501 : Nat.Prime 271501 :=
  check 271501 19 6 [(2,2),(3,1),(5,3),(181,1)]
    ⟨(by decide),(by decide),(by decide),c181,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1629007 : Nat.Prime 1629007 :=
  check 1629007 21 3 [(2,1),(3,1),(271501,1)]
    ⟨(by decide),(by decide),c271501,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3701 : Nat.Prime 3701 :=
  check 3701 12 2 [(2,2),(5,2),(37,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c318287 : Nat.Prime 318287 :=
  check 318287 19 5 [(2,1),(43,1),(3701,1)]
    ⟨(by decide),(by decide),c3701,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5729167 : Nat.Prime 5729167 :=
  check 5729167 23 5 [(2,1),(3,2),(318287,1)]
    ⟨(by decide),(by decide),c318287,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c118457 : Nat.Prime 118457 :=
  check 118457 17 5 [(2,3),(13,1),(17,1),(67,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c937 : Nat.Prime 937 :=
  check 937 10 5 [(2,3),(3,2),(13,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c672767 : Nat.Prime 672767 :=
  check 672767 20 5 [(2,1),(359,1),(937,1)]
    ⟨(by decide),c359,c937,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1170544892103073 : Nat.Prime 1170544892103073 :=
  check 1170544892103073 51 5 [(2,5),(3,3),(17,1),(118457,1),(672767,1)]
    ⟨(by decide),(by decide),(by decide),c118457,c672767,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c435888490848653819089127398446301 : Nat.Prime 435888490848653819089127398446301 :=
  check 435888490848653819089127398446301 109 2 [(2,2),(3,1),(5,2),(7,1),(19,1),(1629007,1),(5729167,1),(1170544892103073,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c1629007,c5729167,c1170544892103073,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000000000000057 : Nat.Prime 10000000000000000000000000000000000000000057 :=
  check 10000000000000000000000000000000000000000057 143 13 [(2,3),(3,1),(11,1),(86900179,1),(435888490848653819089127398446301,1)]
    ⟨(by decide),(by decide),(by decide),c86900179,c435888490848653819089127398446301,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c239 : Nat.Prime 239 :=
  check 239 8 7 [(2,1),(7,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1933 : Nat.Prime 1933 :=
  check 1933 11 5 [(2,2),(3,1),(7,1),(23,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4649 : Nat.Prime 4649 :=
  check 4649 13 3 [(2,3),(7,1),(83,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10838689 : Nat.Prime 10838689 :=
  check 10838689 24 29 [(2,5),(3,1),(7,1),(127,2)]
    ⟨(by decide),(by decide),(by decide),c127,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c769230769230769230769230769230769230769231 : Nat.Prime 769230769230769230769230769230769230769231 :=
  check 769230769230769230769230769230769230769231 140 11 [(2,1),(3,3),(5,1),(7,2),(11,1),(37,1),(43,1),(127,1),(239,1),(1933,1),(2689,1),(4649,1),(909091,1),(459691,1),(10838689,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),c127,c239,c1933,c2689,c4649,c909091,c459691,c10838689,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000000000000031 : Nat.Prime 100000000000000000000000000000000000000000031 :=
  check 100000000000000000000000000000000000000000031 147 17 [(2,1),(5,1),(13,1),(769230769230769230769230769230769230769231,1)]
    ⟨(by decide),(by decide),(by decide),c769230769230769230769230769230769230769231,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000000000000000301 : Nat.Prime 1000000000000000000000000000000000000000000301 :=
  check 1000000000000000000000000000000000000000000301 150 3 [(2,2),(5,2),(13,1),(769230769230769230769230769230769230769231,1)]
    ⟨(by decide),(by decide),(by decide),c769230769230769230769230769230769230769231,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c54647 : Nat.Prime 54647 :=
  check 54647 16 5 [(2,1),(89,1),(307,1)]
    ⟨(by decide),(by decide),c307,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c765059 : Nat.Prime 765059 :=
  check 765059 20 2 [(2,1),(7,1),(54647,1)]
    ⟨(by decide),(by decide),c54647,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c25633 : Nat.Prime 25633 :=
  check 25633 15 5 [(2,5),(3,2),(89,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4729 : Nat.Prime 4729 :=
  check 4729 13 17 [(2,3),(3,1),(197,1)]
    ⟨(by decide),(by decide),c197,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c18917 : Nat.Prime 18917 :=
  check 18917 15 2 [(2,2),(4729,1)]
    ⟨(by decide),c4729,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c953 : Nat.Prime 953 :=
  check 953 10 3 [(2,3),(7,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1907 : Nat.Prime 1907 :=
  check 1907 11 2 [(2,1),(953,1)]
    ⟨(by decide),c953,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c11443 : Nat.Prime 11443 :=
  check 11443 14 2 [(2,1),(3,1),(1907,1)]
    ⟨(by decide),(by decide),c1907,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c907 : Nat.Prime 907 :=
  check 907 10 2 [(2,1),(3,1),(151,1)]
    ⟨(by decide),(by decide),c151,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5443 : Nat.Prime 5443 :=
  check 5443 13 2 [(2,1),(3,1),(907,1)]
    ⟨(by decide),(by decide),c907,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c31090417 : Nat.Prime 31090417 :=
  check 31090417 25 10 [(2,4),(3,1),(7,1),(17,1),(5443,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c5443,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c108940821169 : Nat.Prime 108940821169 :=
  check 108940821169 37 7 [(2,4),(3,1),(73,1),(31090417,1)]
    ⟨(by decide),(by decide),(by decide),c31090417,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c195439833177187 : Nat.Prime 195439833177187 :=
  check 195439833177187 48 2 [(2,1),(3,1),(13,1),(23,1),(108940821169,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c108940821169,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c11957008993780300661 : Nat.Prime 11957008993780300661 :=
  check 11957008993780300661 64 2 [(2,2),(5,1),(7,1),(19,1),(23,1),(195439833177187,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c195439833177187,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4104721617474839413914691 : Nat.Prime 4104721617474839413914691 :=
  check 4104721617474839413914691 82 2 [(2,1),(3,1),(5,1),(11443,1),(11957008993780300661,1)]
    ⟨(by decide),(by decide),(by decide),c11443,c11957008993780300661,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c21082076360208188033906219081817388193 : Nat.Prime 21082076360208188033906219081817388193 :=
  check 21082076360208188033906219081817388193 124 3 [(2,5),(331,1),(25633,1),(18917,1),(4104721617474839413914691,1)]
    ⟨(by decide),c331,c25633,c18917,c4104721617474839413914691,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c161290322580645161290322580645161291935483871 : Nat.Prime 161290322580645161290322580645161291935483871 :=
  check 161290322580645161290322580645161291935483871 147 17 [(2,1),(5,1),(765059,1),(21082076360208188033906219081817388193,1)]
    ⟨(by decide),(by decide),c765059,c21082076360208188033906219081817388193,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000000100000000003 : Nat.Prime 10000000000000000000000000000000000100000000003 :=
  check 10000000000000000000000000000000000100000000003 153 2 [(2,1),(31,1),(161290322580645161290322580645161291935483871,1)]
    ⟨(by decide),(by decide),c161290322580645161290322580645161291935483871,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c65713 : Nat.Prime 65713 :=
  check 65713 17 10 [(2,4),(3,1),(37,2)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c61770221 : Nat.Prime 61770221 :=
  check 61770221 26 2 [(2,2),(5,1),(47,1),(65713,1)]
    ⟨(by decide),(by decide),(by decide),c65713,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c733 : Nat.Prime 733 :=
  check 733 10 6 [(2,2),(3,1),(61,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1451 : Nat.Prime 1451 :=
  check 1451 11 2 [(2,1),(5,2),(29,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1880497 : Nat.Prime 1880497 :=
  check 1880497 21 7 [(2,4),(3,4),(1451,1)]
    ⟨(by decide),(by decide),c1451,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c334547 : Nat.Prime 334547 :=
  check 334547 19 2 [(2,1),(47,1),(3559,1)]
    ⟨(by decide),(by decide),c3559,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c11437 : Nat.Prime 11437 :=
  check 11437 14 2 [(2,2),(3,1),(953,1)]
    ⟨(by decide),(by decide),c953,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4185943 : Nat.Prime 4185943 :=
  check 4185943 22 3 [(2,1),(3,1),(61,1),(11437,1)]
    ⟨(by decide),(by decide),(by decide),c11437,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c25115659 : Nat.Prime 25115659 :=
  check 25115659 25 2 [(2,1),(3,1),(4185943,1)]
    ⟨(by decide),(by decide),c4185943,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3230830066703816939585680235159 : Nat.Prime 3230830066703816939585680235159 :=
  check 3230830066703816939585680235159 102 17 [(2,1),(29,1),(41,1),(733,1),(117307,1),(1880497,1),(334547,1),(25115659,1)]
    ⟨(by decide),(by decide),(by decide),c733,c117307,c1880497,c334547,c25115659,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c474195390550252619856869459474756749 : Nat.Prime 474195390550252619856869459474756749 :=
  check 474195390550252619856869459474756749 119 7 [(2,2),(3,5),(151,1),(3230830066703816939585680235159,1)]
    ⟨(by decide),(by decide),c151,c3230830066703816939585680235159,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000000000000800007 : Nat.Prime 100000000000000000000000000000000000000000800007 :=
  check 100000000000000000000000000000000000000000800007 157 3 [(2,1),(3,1),(569,1),(61770221,1),(474195390550252619856869459474756749,1)]
    ⟨(by decide),(by decide),c569,c61770221,c474195390550252619856869459474756749,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c154243 : Nat.Prime 154243 :=
  check 154243 18 3 [(2,1),(3,2),(11,1),(19,1),(41,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c65323 : Nat.Prime 65323 :=
  check 65323 16 2 [(2,1),(3,2),(19,1),(191,1)]
    ⟨(by decide),(by decide),(by decide),c191,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c69739 : Nat.Prime 69739 :=
  check 69739 17 2 [(2,1),(3,1),(59,1),(197,1)]
    ⟨(by decide),(by decide),(by decide),c197,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c263 : Nat.Prime 263 :=
  check 263 9 5 [(2,1),(131,1)]
    ⟨(by decide),c131,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1423 : Nat.Prime 1423 :=
  check 1423 11 3 [(2,1),(3,2),(79,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c876569 : Nat.Prime 876569 :=
  check 876569 20 3 [(2,3),(7,1),(11,1),(1423,1)]
    ⟨(by decide),(by decide),(by decide),c1423,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4813164994067 : Nat.Prime 4813164994067 :=
  check 4813164994067 43 2 [(2,1),(11,1),(13,1),(73,1),(263,1),(876569,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c263,c876569,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c23719277090762177 : Nat.Prime 23719277090762177 :=
  check 23719277090762177 55 3 [(2,6),(7,1),(11,1),(4813164994067,1)]
    ⟨(by decide),(by decide),(by decide),c4813164994067,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000020000000000000001 : Nat.Prime 1000000000000000000000000000000020000000000000001 :=
  check 1000000000000000000000000000000020000000000000001 160 21 [(2,17),(3,1),(5,16),(154243,1),(65323,1),(69739,1),(23719277090762177,1)]
    ⟨(by decide),(by decide),(by decide),c154243,c65323,c69739,c23719277090762177,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c113 : Nat.Prime 113 :=
  check 113 7 3 [(2,4),(7,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c57179 : Nat.Prime 57179 :=
  check 57179 16 2 [(2,1),(11,1),(23,1),(113,1)]
    ⟨(by decide),(by decide),(by decide),c113,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5077207 : Nat.Prime 5077207 :=
  check 5077207 23 6 [(2,1),(3,2),(127,1),(2221,1)]
    ⟨(by decide),(by decide),c127,c2221,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1229 : Nat.Prime 1229 :=
  check 1229 11 2 [(2,2),(307,1)]
    ⟨(by decide),c307,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9833 : Nat.Prime 9833 :=
  check 9833 14 3 [(2,3),(1229,1)]
    ⟨(by decide),c1229,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c11677 : Nat.Prime 11677 :=
  check 11677 14 2 [(2,2),(3,1),(7,1),(139,1)]
    ⟨(by decide),(by decide),(by decide),c139,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c17222991151 : Nat.Prime 17222991151 :=
  check 17222991151 35 3 [(2,1),(3,1),(5,2),(9833,1),(11677,1)]
    ⟨(by decide),(by decide),(by decide),c9833,c11677,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000006000000000000000000000000001 : Nat.Prime 10000000000000000000006000000000000000000000000001 :=
  check 10000000000000000000006000000000000000000000000001 163 3 [(2,28),(5,27),(57179,1),(5077207,1),(17222991151,1)]
    ⟨(by decide),(by decide),c57179,c5077207,c17222991151,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c241 : Nat.Prime 241 :=
  check 241 8 7 [(2,4),(3,1),(5,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c797 : Nat.Prime 797 :=
  check 797 10 2 [(2,2),(199,1)]
    ⟨(by decide),c199,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1997 : Nat.Prime 1997 :=
  check 1997 11 2 [(2,2),(499,1)]
    ⟨(by decide),c499,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c401 : Nat.Prime 401 :=
  check 401 9 3 [(2,4),(5,2)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3209 : Nat.Prime 3209 :=
  check 3209 12 3 [(2,3),(401,1)]
    ⟨(by decide),c401,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c14251 : Nat.Prime 14251 :=
  check 14251 14 3 [(2,1),(3,1),(5,3),(19,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c409 : Nat.Prime 409 :=
  check 409 9 21 [(2,3),(3,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1637 : Nat.Prime 1637 :=
  check 1637 11 2 [(2,2),(409,1)]
    ⟨(by decide),c409,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c45181 : Nat.Prime 45181 :=
  check 45181 16 2 [(2,2),(3,2),(5,1),(251,1)]
    ⟨(by decide),(by decide),(by decide),c251,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3704843 : Nat.Prime 3704843 :=
  check 3704843 22 2 [(2,1),(41,1),(45181,1)]
    ⟨(by decide),(by decide),c45181,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2341 : Nat.Prime 2341 :=
  check 2341 12 7 [(2,2),(3,2),(5,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9615581 : Nat.Prime 9615581 :=
  check 9615581 24 2 [(2,2),(5,1),(13,1),(31,1),(1193,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c1193,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c45020150243 : Nat.Prime 45020150243 :=
  check 45020150243 36 2 [(2,1),(2341,1),(9615581,1)]
    ⟨(by decide),c2341,c9615581,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2564347757841281 : Nat.Prime 2564347757841281 :=
  check 2564347757841281 52 3 [(2,7),(5,1),(89,1),(45020150243,1)]
    ⟨(by decide),(by decide),(by decide),c45020150243,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c783930648213222576846926717227 : Nat.Prime 783930648213222576846926717227 :=
  check 783930648213222576846926717227 100 2 [(2,1),(3,1),(31,1),(271,1),(1637,1),(3704843,1),(2564347757841281,1)]
    ⟨(by decide),(by decide),(by decide),c271,c1637,c3704843,c2564347757841281,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c14110751667838006383244680910087 : Nat.Prime 14110751667838006383244680910087 :=
  check 14110751667838006383244680910087 104 3 [(2,1),(3,2),(783930648213222576846926717227,1)]
    ⟨(by decide),(by decide),c783930648213222576846926717227,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000000000000000000709 : Nat.Prime 100000000000000000000000000000000000000000000000709 :=
  check 100000000000000000000000000000000000000000000000709 167 2 [(2,2),(101,1),(241,1),(797,1),(1997,1),(3209,1),(14251,1),(14110751667838006383244680910087,1)]
    ⟨(by decide),c101,c241,c797,c1997,c3209,c14251,c14110751667838006383244680910087,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c317 : Nat.Prime 317 :=
  check 317 9 2 [(2,2),(79,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c7229 : Nat.Prime 7229 :=
  check 7229 13 2 [(2,2),(13,1),(139,1)]
    ⟨(by decide),(by decide),c139,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c101207 : Nat.Prime 101207 :=
  check 101207 17 5 [(2,1),(7,1),(7229,1)]
    ⟨(by decide),(by decide),c7229,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2633 : Nat.Prime 2633 :=
  check 2633 12 3 [(2,3),(7,1),(47,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c173779 : Nat.Prime 173779 :=
  check 173779 18 7 [(2,1),(3,1),(11,1),(2633,1)]
    ⟨(by decide),(by decide),(by decide),c2633,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1261571 : Nat.Prime 1261571 :=
  check 1261571 21 2 [(2,1),(5,1),(17,1),(41,1),(181,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c181,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c7569427 : Nat.Prime 7569427 :=
  check 7569427 23 3 [(2,1),(3,1),(1261571,1)]
    ⟨(by decide),(by decide),c1261571,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c313 : Nat.Prime 313 :=
  check 313 9 10 [(2,3),(3,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c114599 : Nat.Prime 114599 :=
  check 114599 17 7 [(2,1),(11,1),(5209,1)]
    ⟨(by decide),(by decide),c5209,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c337 : Nat.Prime 337 :=
  check 337 9 10 [(2,4),(3,1),(7,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5393 : Nat.Prime 5393 :=
  check 5393 13 3 [(2,4),(337,1)]
    ⟨(by decide),c337,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c199875367 : Nat.Prime 199875367 :=
  check 199875367 28 5 [(2,1),(3,2),(29,1),(71,1),(5393,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c5393,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c15414267788187467351 : Nat.Prime 15414267788187467351 :=
  check 15414267788187467351 64 11 [(2,1),(5,2),(43,1),(313,1),(114599,1),(199875367,1)]
    ⟨(by decide),(by decide),(by decide),c313,c114599,c199875367,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c407643212935091257126224398326291 : Nat.Prime 407643212935091257126224398326291 :=
  check 407643212935091257126224398326291 109 7 [(2,1),(3,1),(5,1),(7,1),(127,1),(131,1),(7569427,1),(15414267788187467351,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c127,c131,c7569427,c15414267788187467351,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c8968150684572007656776936763178403 : Nat.Prime 8968150684572007656776936763178403 :=
  check 8968150684572007656776936763178403 113 5 [(2,1),(11,1),(407643212935091257126224398326291,1)]
    ⟨(by decide),(by decide),c407643212935091257126224398326291,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000000000000000000060001 : Nat.Prime 1000000000000000000000000000000000000000000000060001 :=
  check 1000000000000000000000000000000000000000000000060001 170 3 [(2,5),(5,4),(317,1),(101207,1),(173779,1),(8968150684572007656776936763178403,1)]
    ⟨(by decide),(by decide),c317,c101207,c173779,c8968150684572007656776936763178403,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3011 : Nat.Prime 3011 :=
  check 3011 12 2 [(2,1),(5,1),(7,1),(43,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c16903 : Nat.Prime 16903 :=
  check 16903 15 3 [(2,1),(3,3),(313,1)]
    ⟨(by decide),(by decide),c313,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1081793 : Nat.Prime 1081793 :=
  check 1081793 21 3 [(2,6),(16903,1)]
    ⟨(by decide),c16903,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c33797 : Nat.Prime 33797 :=
  check 33797 16 3 [(2,2),(7,1),(17,1),(71,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1217 : Nat.Prime 1217 :=
  check 1217 11 3 [(2,6),(19,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c47200129 : Nat.Prime 47200129 :=
  check 47200129 26 17 [(2,7),(3,1),(101,1),(1217,1)]
    ⟨(by decide),(by decide),c101,c1217,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c829 : Nat.Prime 829 :=
  check 829 10 2 [(2,2),(3,2),(23,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2459 : Nat.Prime 2459 :=
  check 2459 12 2 [(2,1),(1229,1)]
    ⟨(by decide),c1229,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2699 : Nat.Prime 2699 :=
  check 2699 12 2 [(2,1),(19,1),(71,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5716483 : Nat.Prime 5716483 :=
  check 5716483 23 3 [(2,1),(3,1),(353,1),(2699,1)]
    ⟨(by decide),(by decide),c353,c2699,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c782030240169108409 : Nat.Prime 782030240169108409 :=
  check 782030240169108409 60 7 [(2,3),(3,2),(53,1),(61,1),(239,1),(2459,1),(5716483,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c239,c2459,c5716483,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1657062644620087866431917 : Nat.Prime 1657062644620087866431917 :=
  check 1657062644620087866431917 81 2 [(2,2),(3,2),(71,1),(829,1),(782030240169108409,1)]
    ⟨(by decide),(by decide),(by decide),c829,c782030240169108409,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c6628250578480351465727669 : Nat.Prime 6628250578480351465727669 :=
  check 6628250578480351465727669 83 2 [(2,2),(1657062644620087866431917,1)]
    ⟨(by decide),c1657062644620087866431917,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5561680030961694046707716020715522461823 : Nat.Prime 5561680030961694046707716020715522461823 :=
  check 5561680030961694046707716020715522461823 133 5 [(2,1),(263,1),(33797,1),(47200129,1),(6628250578480351465727669,1)]
    ⟨(by decide),c263,c33797,c47200129,c6628250578480351465727669,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000000000000000006000009 : Nat.Prime 10000000000000000000000000000000000000000000006000009 :=
  check 10000000000000000000000000000000000000000000006000009 173 7 [(2,3),(3,1),(23,1),(3011,1),(1081793,1),(5561680030961694046707716020715522461823,1)]
    ⟨(by decide),(by decide),(by decide),c3011,c1081793,c5561680030961694046707716020715522461823,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c367 : Nat.Prime 367 :=
  check 367 9 6 [(2,1),(3,1),(61,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c773 : Nat.Prime 773 :=
  check 773 10 2 [(2,2),(193,1)]
    ⟨(by decide),c193,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c203501527 : Nat.Prime 203501527 :=
  check 203501527 28 3 [(2,1),(3,1),(17,1),(29,1),(89,1),(773,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c773,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c661 : Nat.Prime 661 :=
  check 661 10 2 [(2,2),(3,1),(5,1),(11,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c43627 : Nat.Prime 43627 :=
  check 43627 16 2 [(2,1),(3,1),(11,1),(661,1)]
    ⟨(by decide),(by decide),(by decide),c661,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c223 : Nat.Prime 223 :=
  check 223 8 3 [(2,1),(3,1),(37,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2055199667 : Nat.Prime 2055199667 :=
  check 2055199667 31 5 [(2,1),(13,1),(17,1),(29,1),(223,1),(719,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c223,c719,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c15137 : Nat.Prime 15137 :=
  check 15137 14 3 [(2,5),(11,1),(43,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1634797 : Nat.Prime 1634797 :=
  check 1634797 21 5 [(2,2),(3,3),(15137,1)]
    ⟨(by decide),(by decide),c15137,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c293 : Nat.Prime 293 :=
  check 293 9 2 [(2,2),(73,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c12289 : Nat.Prime 12289 :=
  check 12289 14 11 [(2,12),(3,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1021 : Nat.Prime 1021 :=
  check 1021 10 10 [(2,2),(3,1),(5,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10211 : Nat.Prime 10211 :=
  check 10211 14 6 [(2,1),(5,1),(1021,1)]
    ⟨(by decide),(by decide),c1021,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c81689 : Nat.Prime 81689 :=
  check 81689 17 3 [(2,3),(10211,1)]
    ⟨(by decide),c10211,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c435233188670811007 : Nat.Prime 435233188670811007 :=
  check 435233188670811007 59 19 [(2,1),(3,1),(7,3),(293,1),(719,1),(12289,1),(81689,1)]
    ⟨(by decide),(by decide),(by decide),c293,c719,c12289,c81689,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c20287210144224911950625232507623279085499 : Nat.Prime 20287210144224911950625232507623279085499 :=
  check 20287210144224911950625232507623279085499 134 2 [(2,1),(3,1),(53,1),(43627,1),(2055199667,1),(1634797,1),(435233188670811007,1)]
    ⟨(by decide),(by decide),(by decide),c43627,c2055199667,c1634797,c435233188670811007,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000000000000500000000007 : Nat.Prime 100000000000000000000000000000000000000000500000000007 :=
  check 100000000000000000000000000000000000000000500000000007 177 5 [(2,1),(3,1),(11,1),(367,1),(203501527,1),(20287210144224911950625232507623279085499,1)]
    ⟨(by decide),(by decide),(by decide),c367,c203501527,c20287210144224911950625232507623279085499,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c433 : Nat.Prime 433 :=
  check 433 9 5 [(2,4),(3,3)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c128400049 : Nat.Prime 128400049 :=
  check 128400049 27 11 [(2,4),(3,2),(7,1),(17,1),(59,1),(127,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c127,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c709 : Nat.Prime 709 :=
  check 709 10 2 [(2,2),(3,1),(59,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c34033 : Nat.Prime 34033 :=
  check 34033 16 7 [(2,4),(3,1),(709,1)]
    ⟨(by decide),(by decide),c709,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2339 : Nat.Prime 2339 :=
  check 2339 12 2 [(2,1),(7,1),(167,1)]
    ⟨(by decide),(by decide),c167,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3508501 : Nat.Prime 3508501 :=
  check 3508501 22 2 [(2,2),(3,1),(5,3),(2339,1)]
    ⟨(by decide),(by decide),(by decide),c2339,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c373 : Nat.Prime 373 :=
  check 373 9 2 [(2,2),(3,1),(31,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c599 : Nat.Prime 599 :=
  check 599 10 7 [(2,1),(13,1),(23,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9203 : Nat.Prime 9203 :=
  check 9203 14 2 [(2,1),(43,1),(107,1)]
    ⟨(by decide),(by decide),c107,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c132302329 : Nat.Prime 132302329 :=
  check 132302329 27 7 [(2,3),(3,1),(599,1),(9203,1)]
    ⟨(by decide),(by decide),c599,c9203,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c197395074869 : Nat.Prime 197395074869 :=
  check 197395074869 38 2 [(2,2),(373,1),(132302329,1)]
    ⟨(by decide),c373,c132302329,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3145594690908701990242740067 : Nat.Prime 3145594690908701990242740067 :=
  check 3145594690908701990242740067 92 3 [(2,1),(3,1),(13,1),(29,1),(59,1),(34033,1),(3508501,1),(197395074869,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c34033,c3508501,c197395074869,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000000000000002000000000001 : Nat.Prime 1000000000000000000000000000000000000000002000000000001 :=
  check 1000000000000000000000000000000000000000002000000000001 180 29 [(2,13),(3,1),(5,12),(433,1),(953,1),(128400049,1),(3145594690908701990242740067,1)]
    ⟨(by decide),(by decide),(by decide),c433,c953,c128400049,c3145594690908701990242740067,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4423 : Nat.Prime 4423 :=
  check 4423 13 3 [(2,1),(3,1),(11,1),(67,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1433053 : Nat.Prime 1433053 :=
  check 1433053 21 2 [(2,2),(3,4),(4423,1)]
    ⟨(by decide),(by decide),c4423,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c17196637 : Nat.Prime 17196637 :=
  check 17196637 25 2 [(2,2),(3,1),(1433053,1)]
    ⟨(by decide),(by decide),c1433053,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3571 : Nat.Prime 3571 :=
  check 3571 12 2 [(2,1),(3,1),(5,1),(7,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c117877 : Nat.Prime 117877 :=
  check 117877 17 2 [(2,2),(3,1),(11,1),(19,1),(47,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2081 : Nat.Prime 2081 :=
  check 2081 12 3 [(2,5),(5,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c87403 : Nat.Prime 87403 :=
  check 87403 17 2 [(2,1),(3,1),(7,1),(2081,1)]
    ⟨(by decide),(by decide),(by decide),c2081,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1031 : Nat.Prime 1031 :=
  check 1031 11 14 [(2,1),(5,1),(103,1)]
    ⟨(by decide),(by decide),c103,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c157 : Nat.Prime 157 :=
  check 157 8 5 [(2,2),(3,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1571 : Nat.Prime 1571 :=
  check 1571 11 2 [(2,1),(5,1),(157,1)]
    ⟨(by decide),(by decide),c157,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1489309 : Nat.Prime 1489309 :=
  check 1489309 21 6 [(2,2),(3,1),(79,1),(1571,1)]
    ⟨(by decide),(by decide),(by decide),c1571,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c77444069 : Nat.Prime 77444069 :=
  check 77444069 27 2 [(2,2),(13,1),(1489309,1)]
    ⟨(by decide),(by decide),c1489309,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1393993243 : Nat.Prime 1393993243 :=
  check 1393993243 31 3 [(2,1),(3,2),(77444069,1)]
    ⟨(by decide),(by decide),c77444069,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5211312703590659 : Nat.Prime 5211312703590659 :=
  check 5211312703590659 53 2 [(2,1),(7,2),(37,1),(1031,1),(1393993243,1)]
    ⟨(by decide),(by decide),(by decide),c1031,c1393993243,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10422625407181319 : Nat.Prime 10422625407181319 :=
  check 10422625407181319 54 13 [(2,1),(5211312703590659,1)]
    ⟨(by decide),c5211312703590659,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c57068546963347526383197823 : Nat.Prime 57068546963347526383197823 :=
  check 57068546963347526383197823 86 5 [(2,1),(3,1),(53,1),(197,1),(87403,1),(10422625407181319,1)]
    ⟨(by decide),(by decide),(by decide),c197,c87403,c10422625407181319,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c395167884398684527048601645600084764451 : Nat.Prime 395167884398684527048601645600084764451 :=
  check 395167884398684527048601645600084764451 129 2 [(2,1),(5,2),(7,1),(47,1),(3571,1),(117877,1),(57068546963347526383197823,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c3571,c117877,c57068546963347526383197823,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c135707306481380957550754532624036478123982195201391 : Nat.Prime 135707306481380957550754532624036478123982195201391 :=
  check 135707306481380957550754532624036478123982195201391 167 11 [(2,1),(5,1),(1997,1),(17196637,1),(395167884398684527048601645600084764451,1)]
    ⟨(by decide),(by decide),c1997,c17196637,c395167884398684527048601645600084764451,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000000000000000000000100009 : Nat.Prime 10000000000000000000000000000000000000000000000000100009 :=
  check 10000000000000000000000000000000000000000000000000100009 183 3 [(2,3),(61,1),(151,1),(135707306481380957550754532624036478123982195201391,1)]
    ⟨(by decide),(by decide),c151,c135707306481380957550754532624036478123982195201391,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1889 : Nat.Prime 1889 :=
  check 1889 11 3 [(2,5),(59,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c41479 : Nat.Prime 41479 :=
  check 41479 16 3 [(2,1),(3,1),(31,1),(223,1)]
    ⟨(by decide),(by decide),(by decide),c223,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c82171 : Nat.Prime 82171 :=
  check 82171 17 2 [(2,1),(3,2),(5,1),(11,1),(83,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c493027 : Nat.Prime 493027 :=
  check 493027 19 5 [(2,1),(3,1),(82171,1)]
    ⟨(by decide),(by decide),c82171,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c311329 : Nat.Prime 311329 :=
  check 311329 19 19 [(2,5),(3,2),(23,1),(47,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2819 : Nat.Prime 2819 :=
  check 2819 12 2 [(2,1),(1409,1)]
    ⟨(by decide),c1409,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1171 : Nat.Prime 1171 :=
  check 1171 11 2 [(2,1),(3,2),(5,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c56209 : Nat.Prime 56209 :=
  check 56209 16 7 [(2,4),(3,1),(1171,1)]
    ⟨(by decide),(by decide),c1171,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5283647 : Nat.Prime 5283647 :=
  check 5283647 23 5 [(2,1),(47,1),(56209,1)]
    ⟨(by decide),(by decide),c56209,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c571 : Nat.Prime 571 :=
  check 571 10 3 [(2,1),(3,1),(5,1),(19,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c113989 : Nat.Prime 113989 :=
  check 113989 17 6 [(2,2),(3,1),(7,1),(23,1),(59,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c693184207351 : Nat.Prime 693184207351 :=
  check 693184207351 40 3 [(2,1),(3,1),(5,2),(71,1),(571,1),(113989,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c571,c113989,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c21692495806936864423711601 : Nat.Prime 21692495806936864423711601 :=
  check 21692495806936864423711601 85 3 [(2,4),(5,2),(13,1),(17,1),(67,1),(5283647,1),(693184207351,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c5283647,c693184207351,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c35467664494257912070056941867021 : Nat.Prime 35467664494257912070056941867021 :=
  check 35467664494257912070056941867021 105 2 [(2,2),(5,1),(29,1),(2819,1),(21692495806936864423711601,1)]
    ⟨(by decide),(by decide),(by decide),c2819,c21692495806936864423711601,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c8745353115311594633432136062378082479929 : Nat.Prime 8745353115311594633432136062378082479929 :=
  check 8745353115311594633432136062378082479929 133 7 [(2,3),(3,2),(11,1),(311329,1),(35467664494257912070056941867021,1)]
    ⟨(by decide),(by decide),(by decide),c311329,c35467664494257912070056941867021,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000000000000000040000000009 : Nat.Prime 100000000000000000000000000000000000000000000040000000009 :=
  check 100000000000000000000000000000000000000000000040000000009 187 3 [(2,3),(37,1),(1889,1),(41479,1),(493027,1),(8745353115311594633432136062378082479929,1)]
    ⟨(by decide),(by decide),c1889,c41479,c493027,c8745353115311594633432136062378082479929,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c954713 : Nat.Prime 954713 :=
  check 954713 20 3 [(2,3),(11,1),(19,1),(571,1)]
    ⟨(by decide),(by decide),(by decide),c571,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c821 : Nat.Prime 821 :=
  check 821 10 2 [(2,2),(5,1),(41,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3843923 : Nat.Prime 3843923 :=
  check 3843923 22 2 [(2,1),(821,1),(2341,1)]
    ⟨(by decide),c821,c2341,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c855713 : Nat.Prime 855713 :=
  check 855713 20 3 [(2,5),(11,2),(13,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1711427 : Nat.Prime 1711427 :=
  check 1711427 21 2 [(2,1),(855713,1)]
    ⟨(by decide),c855713,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c283 : Nat.Prime 283 :=
  check 283 9 3 [(2,1),(3,1),(47,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c7417 : Nat.Prime 7417 :=
  check 7417 13 5 [(2,3),(3,2),(103,1)]
    ⟨(by decide),(by decide),c103,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c12594067 : Nat.Prime 12594067 :=
  check 12594067 24 2 [(2,1),(3,1),(283,1),(7417,1)]
    ⟨(by decide),(by decide),c283,c7417,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c173 : Nat.Prime 173 :=
  check 173 8 2 [(2,2),(43,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c64661 : Nat.Prime 64661 :=
  check 64661 16 2 [(2,2),(5,1),(53,1),(61,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c874230042752441 : Nat.Prime 874230042752441 :=
  check 874230042752441 50 3 [(2,3),(5,1),(11,2),(67,1),(173,1),(241,1),(64661,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c173,c241,c64661,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c23742183138512307133507743056941 : Nat.Prime 23742183138512307133507743056941 :=
  check 23742183138512307133507743056941 105 18 [(2,2),(3,2),(5,1),(7,1),(1711427,1),(12594067,1),(874230042752441,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c1711427,c12594067,c874230042752441,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c64103894473983229260470906253740701 : Nat.Prime 64103894473983229260470906253740701 :=
  check 64103894473983229260470906253740701 116 2 [(2,2),(3,3),(5,2),(23742183138512307133507743056941,1)]
    ⟨(by decide),(by decide),(by decide),c23742183138512307133507743056941,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c22564570854842096699685759001316726753 : Nat.Prime 22564570854842096699685759001316726753 :=
  check 22564570854842096699685759001316726753 125 3 [(2,5),(11,1),(64103894473983229260470906253740701,1)]
    ⟨(by decide),(by decide),c64103894473983229260470906253740701,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000000000000000000000000007009 : Nat.Prime 1000000000000000000000000000000000000000000000000000007009 :=
  check 1000000000000000000000000000000000000000000000000000007009 190 3 [(2,5),(7,1),(11,1),(13,2),(29,1),(954713,1),(3843923,1),(22564570854842096699685759001316726753,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c954713,c3843923,c22564570854842096699685759001316726753,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c108421 : Nat.Prime 108421 :=
  check 108421 17 17 [(2,2),(3,1),(5,1),(13,1),(139,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c139,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c383 : Nat.Prime 383 :=
  check 383 9 5 [(2,1),(191,1)]
    ⟨(by decide),c191,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3517 : Nat.Prime 3517 :=
  check 3517 12 2 [(2,2),(3,1),(293,1)]
    ⟨(by decide),(by decide),c293,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c358304927 : Nat.Prime 358304927 :=
  check 358304927 29 5 [(2,1),(7,1),(19,1),(383,1),(3517,1)]
    ⟨(by decide),(by decide),(by decide),c383,c3517,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5333 : Nat.Prime 5333 :=
  check 5333 13 2 [(2,2),(31,1),(43,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c63997 : Nat.Prime 63997 :=
  check 63997 16 2 [(2,2),(3,1),(5333,1)]
    ⟨(by decide),(by decide),c5333,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c255989 : Nat.Prime 255989 :=
  check 255989 18 2 [(2,2),(63997,1)]
    ⟨(by decide),c63997,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3583847 : Nat.Prime 3583847 :=
  check 3583847 22 5 [(2,1),(7,1),(255989,1)]
    ⟨(by decide),(by decide),c255989,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c408689 : Nat.Prime 408689 :=
  check 408689 19 3 [(2,4),(7,1),(41,1),(89,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c347 : Nat.Prime 347 :=
  check 347 9 2 [(2,1),(173,1)]
    ⟨(by decide),c173,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c15269 : Nat.Prime 15269 :=
  check 15269 14 2 [(2,2),(11,1),(347,1)]
    ⟨(by decide),(by decide),c347,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c30539 : Nat.Prime 30539 :=
  check 30539 15 2 [(2,1),(15269,1)]
    ⟨(by decide),c15269,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1354663 : Nat.Prime 1354663 :=
  check 1354663 21 3 [(2,1),(3,2),(17,1),(19,1),(233,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c233,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c923427275101061239 : Nat.Prime 923427275101061239 :=
  check 923427275101061239 60 15 [(2,1),(3,3),(17,1),(19,1),(23,1),(79,1),(137,1),(157,1),(1354663,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),c137,c157,c1354663,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c48076600725137080386091725733879967 : Nat.Prime 48076600725137080386091725733879967 :=
  check 48076600725137080386091725733879967 116 5 [(2,1),(13,1),(83,1),(1933,1),(408689,1),(30539,1),(923427275101061239,1)]
    ⟨(by decide),(by decide),(by decide),c1933,c408689,c30539,c923427275101061239,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000000000000060000000000000003 : Nat.Prime 10000000000000000000000000000000000000000060000000000000003 :=
  check 10000000000000000000000000000000000000000060000000000000003 193 5 [(2,1),(3,2),(83,1),(108421,1),(358304927,1),(3583847,1),(48076600725137080386091725733879967,1)]
    ⟨(by decide),(by decide),(by decide),c108421,c358304927,c3583847,c48076600725137080386091725733879967,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4129 : Nat.Prime 4129 :=
  check 4129 13 13 [(2,5),(3,1),(43,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c6737 : Nat.Prime 6737 :=
  check 6737 13 3 [(2,4),(421,1)]
    ⟨(by decide),c421,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c28429 : Nat.Prime 28429 :=
  check 28429 15 2 [(2,2),(3,1),(23,1),(103,1)]
    ⟨(by decide),(by decide),(by decide),c103,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c607 : Nat.Prime 607 :=
  check 607 10 3 [(2,1),(3,1),(101,1)]
    ⟨(by decide),(by decide),c101,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c433399 : Nat.Prime 433399 :=
  check 433399 19 6 [(2,1),(3,1),(7,1),(17,1),(607,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c607,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4333991 : Nat.Prime 4333991 :=
  check 4333991 23 7 [(2,1),(5,1),(433399,1)]
    ⟨(by decide),(by decide),c433399,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c227 : Nat.Prime 227 :=
  check 227 8 2 [(2,1),(113,1)]
    ⟨(by decide),c113,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c17707 : Nat.Prime 17707 :=
  check 17707 15 3 [(2,1),(3,1),(13,1),(227,1)]
    ⟨(by decide),(by decide),(by decide),c227,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c126003013 : Nat.Prime 126003013 :=
  check 126003013 27 2 [(2,2),(3,1),(593,1),(17707,1)]
    ⟨(by decide),(by decide),c593,c17707,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c91591 : Nat.Prime 91591 :=
  check 91591 17 3 [(2,1),(3,1),(5,1),(43,1),(71,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1471 : Nat.Prime 1471 :=
  check 1471 11 6 [(2,1),(3,1),(5,1),(7,2)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1759 : Nat.Prime 1759 :=
  check 1759 11 6 [(2,1),(3,1),(293,1)]
    ⟨(by decide),(by decide),c293,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c49253 : Nat.Prime 49253 :=
  check 49253 16 2 [(2,2),(7,1),(1759,1)]
    ⟨(by decide),(by decide),c1759,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c98507 : Nat.Prime 98507 :=
  check 98507 17 2 [(2,1),(49253,1)]
    ⟨(by decide),c49253,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4552297686553 : Nat.Prime 4552297686553 :=
  check 4552297686553 43 13 [(2,3),(3,1),(7,1),(11,1),(17,1),(1471,1),(98507,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c1471,c98507,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4169494974090758231 : Nat.Prime 4169494974090758231 :=
  check 4169494974090758231 62 31 [(2,1),(5,1),(91591,1),(4552297686553,1)]
    ⟨(by decide),(by decide),c91591,c4552297686553,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c21607605877268798617113223854796888504753673293 : Nat.Prime 21607605877268798617113223854796888504753673293 :=
  check 21607605877268798617113223854796888504753673293 154 6 [(2,2),(3,1),(4129,1),(6737,1),(28429,1),(4333991,1),(126003013,1),(4169494974090758231,1)]
    ⟨(by decide),(by decide),c4129,c6737,c28429,c4333991,c126003013,c4169494974090758231,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c12500000000000000000000000000000000000000000000000500000001 : Nat.Prime 12500000000000000000000000000000000000000000000000500000001 :=
  check 12500000000000000000000000000000000000000000000000500000001 193 3 [(2,8),(5,9),(13,1),(89,1),(21607605877268798617113223854796888504753673293,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c21607605877268798617113223854796888504753673293,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000000000000000000004000000009 : Nat.Prime 100000000000000000000000000000000000000000000000004000000009 :=
  check 100000000000000000000000000000000000000000000000004000000009 196 3 [(2,3),(12500000000000000000000000000000000000000000000000500000001,1)]
    ⟨(by decide),c12500000000000000000000000000000000000000000000000500000001,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c6701 : Nat.Prime 6701 :=
  check 6701 13 2 [(2,2),(5,2),(67,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c120619 : Nat.Prime 120619 :=
  check 120619 17 10 [(2,1),(3,2),(6701,1)]
    ⟨(by decide),(by decide),c6701,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1447429 : Nat.Prime 1447429 :=
  check 1447429 21 2 [(2,2),(3,1),(120619,1)]
    ⟨(by decide),(by decide),c120619,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c26053723 : Nat.Prime 26053723 :=
  check 26053723 25 3 [(2,1),(3,2),(1447429,1)]
    ⟨(by decide),(by decide),c1447429,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c156322339 : Nat.Prime 156322339 :=
  check 156322339 28 3 [(2,1),(3,1),(26053723,1)]
    ⟨(by decide),(by decide),c26053723,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c163 : Nat.Prime 163 :=
  check 163 8 2 [(2,1),(3,4)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c523 : Nat.Prime 523 :=
  check 523 10 2 [(2,1),(3,2),(29,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c919 : Nat.Prime 919 :=
  check 919 10 7 [(2,1),(3,3),(17,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c45350813 : Nat.Prime 45350813 :=
  check 45350813 26 2 [(2,2),(13,2),(73,1),(919,1)]
    ⟨(by decide),(by decide),(by decide),c919,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c2377 : Nat.Prime 2377 :=
  check 2377 12 5 [(2,3),(3,3),(11,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c39217 : Nat.Prime 39217 :=
  check 39217 16 7 [(2,4),(3,1),(19,1),(43,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c997 : Nat.Prime 997 :=
  check 997 10 7 [(2,2),(3,1),(83,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c977 : Nat.Prime 977 :=
  check 977 10 3 [(2,4),(61,1)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c547121 : Nat.Prime 547121 :=
  check 547121 20 3 [(2,4),(5,1),(7,1),(977,1)]
    ⟨(by decide),(by decide),(by decide),c977,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c128733194333 : Nat.Prime 128733194333 :=
  check 128733194333 37 2 [(2,2),(59,1),(997,1),(547121,1)]
    ⟨(by decide),(by decide),c997,c547121,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c101403000210421989404651 : Nat.Prime 101403000210421989404651 :=
  check 101403000210421989404651 77 2 [(2,1),(5,2),(13,2),(2377,1),(39217,1),(128733194333,1)]
    ⟨(by decide),(by decide),(by decide),c2377,c39217,c128733194333,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c888756586285755673147243733105639796283 : Nat.Prime 888756586285755673147243733105639796283 :=
  check 888756586285755673147243733105639796283 130 5 [(2,1),(3,1),(47,1),(293,1),(2339,1),(45350813,1),(101403000210421989404651,1)]
    ⟨(by decide),(by decide),(by decide),c293,c2339,c45350813,c101403000210421989404651,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c32308274574275980511336291165046158278443524636009 : Nat.Prime 32308274574275980511336291165046158278443524636009 :=
  check 32308274574275980511336291165046158278443524636009 165 3 [(2,3),(151,1),(163,1),(353,1),(523,1),(888756586285755673147243733105639796283,1)]
    ⟨(by decide),c151,c163,c353,c523,c888756586285755673147243733105639796283,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000000000000000000000000000000099 : Nat.Prime 1000000000000000000000000000000000000000000000000000000000099 :=
  check 1000000000000000000000000000000000000000000000000000000000099 200 2 [(2,1),(3,2),(11,1),(156322339,1),(32308274574275980511336291165046158278443524636009,1)]
    ⟨(by decide),(by decide),(by decide),c156322339,c32308274574275980511336291165046158278443524636009,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1321 : Nat.Prime 1321 :=
  check 1321 11 13 [(2,3),(3,1),(5,1),(11,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c83405299 : Nat.Prime 83405299 :=
  check 83405299 27 2 [(2,1),(3,1),(17,1),(619,1),(1321,1)]
    ⟨(by decide),(by decide),(by decide),c619,c1321,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3191 : Nat.Prime 3191 :=
  check 3191 12 11 [(2,1),(5,1),(11,1),(29,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c70619 : Nat.Prime 70619 :=
  check 70619 17 2 [(2,1),(17,1),(31,1),(67,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c98017 : Nat.Prime 98017 :=
  check 98017 17 7 [(2,5),(3,1),(1021,1)]
    ⟨(by decide),(by decide),c1021,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c392069 : Nat.Prime 392069 :=
  check 392069 19 2 [(2,2),(98017,1)]
    ⟨(by decide),c98017,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5550761984115217463137 : Nat.Prime 5550761984115217463137 :=
  check 5550761984115217463137 73 7 [(2,5),(3,2),(31,2),(227,1),(3191,1),(70619,1),(392069,1)]
    ⟨(by decide),(by decide),(by decide),c227,c3191,c70619,c392069,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000800000000000000000000000000001 : Nat.Prime 10000000000000000000000000000000800000000000000000000000000001 :=
  check 10000000000000000000000000000000800000000000000000000000000001 203 19 [(2,32),(3,3),(5,29),(83405299,1),(5550761984115217463137,1)]
    ⟨(by decide),(by decide),(by decide),c83405299,c5550761984115217463137,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5882353 : Nat.Prime 5882353 :=
  check 5882353 23 15 [(2,4),(3,1),(7,2),(41,1),(61,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9999999900000001 : Nat.Prime 9999999900000001 :=
  check 9999999900000001 54 7 [(2,8),(3,2),(5,8),(11,1),(73,1),(101,1),(137,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c101,c137,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c980392156862745098039215686274509803921568627451 : Nat.Prime 980392156862745098039215686274509803921568627451 :=
  check 980392156862745098039215686274509803921568627451 160 3 [(2,1),(3,2),(5,2),(7,1),(11,1),(13,1),(37,1),(73,1),(101,1),(137,1),(9901,1),(5882353,1),(99990001,1),(9999999900000001,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),c101,c137,c9901,c5882353,c99990001,c9999999900000001,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000000000000000000000000002000000000001 : Nat.Prime 100000000000000000000000000000000000000000000000002000000000001 :=
  check 100000000000000000000000000000000000000000000000002000000000001 206 7 [(2,13),(3,1),(5,12),(17,1),(980392156862745098039215686274509803921568627451,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c980392156862745098039215686274509803921568627451,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1080000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1080000000000000000000000000000000000000000000000000000000000001 :=
  check 1080000000000000000000000000000000000000000000000000000000000001 210 7 [(2,63),(3,3),(5,61)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c66666667 : Nat.Prime 66666667 :=
  check 66666667 26 3 [(2,1),(3,1),(11,1),(73,1),(101,1),(137,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c101,c137,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000050000000000000000000000000000000000000000000000000000001 : Nat.Prime 10000000050000000000000000000000000000000000000000000000000000001 :=
  check 10000000050000000000000000000000000000000000000000000000000000001 213 7 [(2,55),(3,1),(5,56),(66666667,1)]
    ⟨(by decide),(by decide),(by decide),c66666667,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c983 : Nat.Prime 983 :=
  check 983 10 5 [(2,1),(491,1)]
    ⟨(by decide),c491,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3943 : Nat.Prime 3943 :=
  check 3943 12 3 [(2,1),(3,3),(73,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000200000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000000200000000000000000000000000000000000000000000000000000001 :=
  check 100000000200000000000000000000000000000000000000000000000000000001 216 7 [(2,57),(3,1),(5,56),(43,1),(983,1),(3943,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c983,c3943,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c49999 : Nat.Prime 49999 :=
  check 49999 16 3 [(2,1),(3,1),(13,1),(641,1)]
    ⟨(by decide),(by decide),(by decide),c641,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1666666667 : Nat.Prime 1666666667 :=
  check 1666666667 31 6 [(2,1),(7,1),(2381,1),(49999,1)]
    ⟨(by decide),(by decide),c2381,c49999,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000200000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000000200000000000000000000000000000000000000000000000000000001 :=
  check 1000000000200000000000000000000000000000000000000000000000000000001 220 7 [(2,57),(3,1),(5,56),(1666666667,1)]
    ⟨(by decide),(by decide),(by decide),c1666666667,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4159 : Nat.Prime 4159 :=
  check 4159 13 3 [(2,1),(3,3),(7,1),(11,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c117674747 : Nat.Prime 117674747 :=
  check 117674747 27 5 [(2,1),(7,1),(43,1),(47,1),(4159,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c4159,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000060000000000000000000000000000000000000000000000000000001 : Nat.Prime 10000000000060000000000000000000000000000000000000000000000000000001 :=
  check 10000000000060000000000000000000000000000000000000000000000000000001 223 6 [(2,56),(5,55),(7,1),(607,1),(117674747,1)]
    ⟨(by decide),(by decide),(by decide),c607,c117674747,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000006000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000006000000000000000000000000000000000000000000000000000000000001 :=
  check 100000006000000000000000000000000000000000000000000000000000000000001 226 3 [(2,61),(5,60),(491,1),(101833,1)]
    ⟨(by decide),(by decide),c491,c101833,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1002000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1002000000000000000000000000000000000000000000000000000000000000000001 :=
  check 1002000000000000000000000000000000000000000000000000000000000000000001 230 22 [(2,67),(3,1),(5,66),(167,1)]
    ⟨(by decide),(by decide),(by decide),c167,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10060000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10060000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10060000000000000000000000000000000000000000000000000000000000000000001 233 3 [(2,68),(5,67),(503,1)]
    ⟨(by decide),(by decide),c503,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000003000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000000003000000000000000000000000000000000000000000000000000000000001 :=
  check 100000000003000000000000000000000000000000000000000000000000000000000001 236 3 [(2,60),(5,60),(100000000003,1)]
    ⟨(by decide),(by decide),c100000000003,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000060000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000060000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000000060000000000000000000000000000000000000000000000000000000000000001 240 3 [(2,65),(5,64),(491,1),(101833,1)]
    ⟨(by decide),(by decide),c491,c101833,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000900000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10000900000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10000900000000000000000000000000000000000000000000000000000000000000000001 243 3 [(2,68),(5,68),(7,2),(13,1),(157,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c157,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000020000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000000020000000000000000000000000000000000000000000000000000000000000001 :=
  check 100000000020000000000000000000000000000000000000000000000000000000000000001 246 17 [(2,65),(3,1),(5,64),(1666666667,1)]
    ⟨(by decide),(by decide),(by decide),c1666666667,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1567 : Nat.Prime 1567 :=
  check 1567 11 3 [(2,1),(3,3),(29,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1102249 : Nat.Prime 1102249 :=
  check 1102249 21 17 [(2,3),(3,9),(7,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c577 : Nat.Prime 577 :=
  check 577 10 5 [(2,6),(3,2)]
    ⟨(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c509 : Nat.Prime 509 :=
  check 509 9 2 [(2,2),(127,1)]
    ⟨(by decide),c127,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c97729 : Nat.Prime 97729 :=
  check 97729 17 13 [(2,6),(3,1),(509,1)]
    ⟨(by decide),(by decide),c509,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c482469699949 : Nat.Prime 482469699949 :=
  check 482469699949 39 6 [(2,2),(3,1),(23,1),(31,1),(577,1),(97729,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c577,c97729,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000000000000008000000000000000000000000000000000000000001 : Nat.Prime 1000000000000000000000000000000008000000000000000000000000000000000000000001 :=
  check 1000000000000000000000000000000008000000000000000000000000000000000000000001 250 13 [(2,45),(3,2),(5,42),(7,1),(1543,1),(1567,1),(1102249,1),(1543067,1),(482469699949,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c1543,c1567,c1102249,c1543067,c482469699949,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000300000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10000000000300000000000000000000000000000000000000000000000000000000000000001 :=
  check 10000000000300000000000000000000000000000000000000000000000000000000000000001 253 3 [(2,65),(5,65),(100000000003,1)]
    ⟨(by decide),(by decide),c100000000003,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c739 : Nat.Prime 739 :=
  check 739 10 3 [(2,1),(3,2),(41,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1187 : Nat.Prime 1187 :=
  check 1187 11 2 [(2,1),(593,1)]
    ⟨(by decide),c593,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000002000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000002000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 100000002000000000000000000000000000000000000000000000000000000000000000000001 256 37 [(2,70),(3,1),(5,69),(19,1),(739,1),(1187,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c739,c1187,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000000800000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000000000000000000800000000000000000000000000000000000000000000000000000001 :=
  check 1000000000000000000000800000000000000000000000000000000000000000000000000000001 260 11 [(2,59),(3,2),(5,56),(17,1),(11161,1),(8747,1),(83686681651,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c11161,c8747,c83686681651,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000600000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10000000600000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10000000600000000000000000000000000000000000000000000000000000000000000000000001 263 3 [(2,72),(5,71),(491,1),(101833,1)]
    ⟨(by decide),(by decide),c491,c101833,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c18679 : Nat.Prime 18679 :=
  check 18679 15 6 [(2,1),(3,1),(11,1),(283,1)]
    ⟨(by decide),(by decide),(by decide),c283,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c853 : Nat.Prime 853 :=
  check 853 10 2 [(2,2),(3,1),(71,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c3413 : Nat.Prime 3413 :=
  check 3413 12 2 [(2,2),(853,1)]
    ⟨(by decide),c853,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c6827 : Nat.Prime 6827 :=
  check 6827 13 2 [(2,1),(3413,1)]
    ⟨(by decide),c3413,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c4125967 : Nat.Prime 4125967 :=
  check 4125967 22 6 [(2,1),(3,1),(13,3),(313,1)]
    ⟨(by decide),(by decide),(by decide),c313,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c56335953419 : Nat.Prime 56335953419 :=
  check 56335953419 36 2 [(2,1),(6827,1),(4125967,1)]
    ⟨(by decide),c6827,c4125967,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000030000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000000000000000030000000000000000000000000000000000000000000000000000000000001 :=
  check 100000000000000000030000000000000000000000000000000000000000000000000000000000001 266 6 [(2,61),(5,61),(13,1),(17,1),(43,1),(18679,1),(56335953419,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),c18679,c56335953419,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000005000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000005000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000005000000000000000000000000000000000000000000000000000000000000000000000000001 270 13 [(2,75),(3,1),(5,76),(163,1),(409,1)]
    ⟨(by decide),(by decide),(by decide),c163,c409,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10005000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10005000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10005000000000000000000000000000000000000000000000000000000000000000000000000000001 273 11 [(2,78),(3,1),(5,79),(23,1),(29,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c40177 : Nat.Prime 40177 :=
  check 40177 16 10 [(2,4),(3,4),(31,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1366019 : Nat.Prime 1366019 :=
  check 1366019 21 2 [(2,1),(17,1),(40177,1)]
    ⟨(by decide),(by decide),c40177,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10928153 : Nat.Prime 10928153 :=
  check 10928153 24 3 [(2,3),(1366019,1)]
    ⟨(by decide),c1366019,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c757 : Nat.Prime 757 :=
  check 757 10 2 [(2,2),(3,3),(7,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c18891109 : Nat.Prime 18891109 :=
  check 18891109 25 2 [(2,2),(3,2),(53,1),(9901,1)]
    ⟨(by decide),(by decide),(by decide),c9901,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c8191 : Nat.Prime 8191 :=
  check 8191 13 17 [(2,1),(3,2),(5,1),(7,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c589753 : Nat.Prime 589753 :=
  check 589753 20 10 [(2,3),(3,2),(8191,1)]
    ⟨(by decide),(by decide),c8191,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c147438251 : Nat.Prime 147438251 :=
  check 147438251 28 2 [(2,1),(5,3),(589753,1)]
    ⟨(by decide),(by decide),c589753,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c295183134022089846821 : Nat.Prime 295183134022089846821 :=
  check 295183134022089846821 69 3 [(2,2),(5,1),(7,1),(757,1),(18891109,1),(147438251,1)]
    ⟨(by decide),(by decide),(by decide),c757,c18891109,c147438251,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000000000000000000003000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000000000000000000000000003000000000000000000000000000000000000000000000000000001 :=
  check 100000000000000000000000000003000000000000000000000000000000000000000000000000000001 276 3 [(2,54),(5,54),(31,1),(10928153,1),(295183134022089846821,1)]
    ⟨(by decide),(by decide),(by decide),c10928153,c295183134022089846821,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c318007 : Nat.Prime 318007 :=
  check 318007 19 3 [(2,1),(3,4),(13,1),(151,1)]
    ⟨(by decide),(by decide),(by decide),c151,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1213 : Nat.Prime 1213 :=
  check 1213 11 2 [(2,2),(3,1),(101,1)]
    ⟨(by decide),(by decide),c101,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c35993 : Nat.Prime 35993 :=
  check 35993 16 3 [(2,3),(11,1),(409,1)]
    ⟨(by decide),(by decide),c409,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1655044667173 : Nat.Prime 1655044667173 :=
  check 1655044667173 41 6 [(2,2),(3,6),(13,1),(1213,1),(35993,1)]
    ⟨(by decide),(by decide),(by decide),c1213,c35993,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000000000900000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000000000000000900000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000000000000000000900000000000000000000000000000000000000000000000000000000000000001 280 6 [(2,65),(5,65),(19,1),(318007,1),(1655044667173,1)]
    ⟨(by decide),(by decide),(by decide),c318007,c1655044667173,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10005000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10005000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10005000000000000000000000000000000000000000000000000000000000000000000000000000000001 283 7 [(2,81),(3,1),(5,82),(23,1),(29,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1579 : Nat.Prime 1579 :=
  check 1579 11 3 [(2,1),(3,1),(263,1)]
    ⟨(by decide),(by decide),c263,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c243167 : Nat.Prime 243167 :=
  check 243167 18 5 [(2,1),(7,1),(11,1),(1579,1)]
    ⟨(by decide),(by decide),(by decide),c1579,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c33557047 : Nat.Prime 33557047 :=
  check 33557047 26 3 [(2,1),(3,1),(23,1),(243167,1)]
    ⟨(by decide),(by decide),(by decide),c243167,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000060000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000000060000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 100000000060000000000000000000000000000000000000000000000000000000000000000000000000001 286 3 [(2,77),(5,76),(149,1),(33557047,1)]
    ⟨(by decide),(by decide),c149,c33557047,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1429 : Nat.Prime 1429 :=
  check 1429 11 6 [(2,2),(3,1),(7,1),(17,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000300000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000300000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000300000000000000000000000000000000000000000000000000000000000000000000000000000000001 290 3 [(2,83),(5,83),(7,1),(1429,1)]
    ⟨(by decide),(by decide),(by decide),c1429,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10008000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10008000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10008000000000000000000000000000000000000000000000000000000000000000000000000000000000001 293 7 [(2,87),(3,2),(5,84),(139,1)]
    ⟨(by decide),(by decide),(by decide),c139,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000000600000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000000000600000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 100000000000600000000000000000000000000000000000000000000000000000000000000000000000000001 296 6 [(2,78),(5,77),(7,1),(607,1),(117674747,1)]
    ⟨(by decide),(by decide),(by decide),c607,c117674747,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000002000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000002000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000002000000000000000000000000000000000000000000000000000000000000000000000000000000000001 299 17 [(2,85),(3,1),(5,84),(166667,1)]
    ⟨(by decide),(by decide),(by decide),c166667,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c92269 : Nat.Prime 92269 :=
  check 92269 17 10 [(2,2),(3,2),(11,1),(233,1)]
    ⟨(by decide),(by decide),(by decide),c233,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c89533 : Nat.Prime 89533 :=
  check 89533 17 2 [(2,2),(3,3),(829,1)]
    ⟨(by decide),(by decide),c829,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c198266889049 : Nat.Prime 198266889049 :=
  check 198266889049 38 14 [(2,3),(3,1),(92269,1),(89533,1)]
    ⟨(by decide),(by decide),c92269,c89533,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c601 : Nat.Prime 601 :=
  check 601 10 7 [(2,3),(3,1),(5,2)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c32251 : Nat.Prime 32251 :=
  check 32251 15 3 [(2,1),(3,1),(5,3),(43,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c254041 : Nat.Prime 254041 :=
  check 254041 18 11 [(2,3),(3,1),(5,1),(29,1),(73,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9619499471 : Nat.Prime 9619499471 :=
  check 9619499471 34 7 [(2,1),(5,1),(7,1),(17,1),(43,1),(53,1),(3547,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),c3547,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c256437063011825467097 : Nat.Prime 256437063011825467097 :=
  check 256437063011825467097 68 3 [(2,3),(13,1),(1009,1),(254041,1),(9619499471,1)]
    ⟨(by decide),(by decide),c1009,c254041,c9619499471,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c8469700277033844550536127244089 : Nat.Prime 8469700277033844550536127244089 :=
  check 8469700277033844550536127244089 103 7 [(2,3),(3,1),(71,1),(601,1),(32251,1),(256437063011825467097,1)]
    ⟨(by decide),(by decide),(by decide),c601,c32251,c256437063011825467097,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1270455041555076682580419086613351 : Nat.Prime 1270455041555076682580419086613351 :=
  check 1270455041555076682580419086613351 110 3 [(2,1),(3,1),(5,2),(8469700277033844550536127244089,1)]
    ⟨(by decide),(by decide),(by decide),c8469700277033844550536127244089,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000000000000000000000000000000000300000000000000000000000000000000000000000001 : Nat.Prime 10000000000000000000000000000000000000000000000300000000000000000000000000000000000000000001 :=
  check 10000000000000000000000000000000000000000000000300000000000000000000000000000000000000000001 303 3 [(2,44),(5,44),(397,1),(198266889049,1),(1270455041555076682580419086613351,1)]
    ⟨(by decide),(by decide),c397,c198266889049,c1270455041555076682580419086613351,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000001 306 7 [(2,86),(3,1),(5,87),(163,1),(409,1)]
    ⟨(by decide),(by decide),(by decide),c163,c409,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000001 309 3 [(2,85),(5,84),(500000003,1)]
    ⟨(by decide),(by decide),c500000003,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c26209 : Nat.Prime 26209 :=
  check 26209 15 11 [(2,5),(3,2),(7,1),(13,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c32779 : Nat.Prime 32779 :=
  check 32779 16 3 [(2,1),(3,3),(607,1)]
    ⟨(by decide),(by decide),c607,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000001 313 11 [(2,79),(3,2),(5,76),(97,1),(166667,1),(26209,1),(32779,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c166667,c26209,c32779,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10009 : Nat.Prime 10009 :=
  check 10009 14 11 [(2,3),(3,2),(139,1)]
    ⟨(by decide),(by decide),c139,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 100090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 316 3 [(2,91),(5,91),(10009,1)]
    ⟨(by decide),(by decide),c10009,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1873 : Nat.Prime 1873 :=
  check 1873 11 10 [(2,4),(3,2),(13,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c877 : Nat.Prime 877 :=
  check 877 10 2 [(2,2),(3,1),(73,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c50867 : Nat.Prime 50867 :=
  check 50867 16 2 [(2,1),(29,1),(877,1)]
    ⟨(by decide),(by decide),c877,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c41161 : Nat.Prime 41161 :=
  check 41161 16 22 [(2,3),(3,1),(5,1),(7,3)]
    ⟨(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000001 319 11 [(2,81),(3,1),(5,82),(17,1),(1873,1),(50867,1),(41161,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c1873,c50867,c41161,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c666666667 : Nat.Prime 666666667 :=
  check 666666667 30 3 [(2,1),(3,3),(37,1),(333667,1)]
    ⟨(by decide),(by decide),(by decide),c333667,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 323 7 [(2,87),(3,1),(5,88),(666666667,1)]
    ⟨(by decide),(by decide),(by decide),c666666667,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 326 21 [(2,92),(3,1),(5,93),(163,1),(409,1)]
    ⟨(by decide),(by decide),(by decide),c163,c409,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1129 : Nat.Prime 1129 :=
  check 1129 11 11 [(2,3),(3,1),(47,1)]
    ⟨(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c46629959 : Nat.Prime 46629959 :=
  check 46629959 26 19 [(2,1),(107,1),(193,1),(1129,1)]
    ⟨(by decide),c107,c193,c1129,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c93259919 : Nat.Prime 93259919 :=
  check 93259919 27 7 [(2,1),(46629959,1)]
    ⟨(by decide),c46629959,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c746079353 : Nat.Prime 746079353 :=
  check 746079353 30 3 [(2,3),(93259919,1)]
    ⟨(by decide),c93259919,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000001 329 13 [(2,86),(3,1),(5,85),(89,1),(251,1),(746079353,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c251,c746079353,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c10003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 10003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 10003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 333 3 [(2,96),(5,96),(7,1),(1429,1)]
    ⟨(by decide),(by decide),(by decide),c1429,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 336 22 [(2,95),(3,2),(5,92),(7,1),(109,2),(167,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),c109,c167,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c769231 : Nat.Prime 769231 :=
  check 769231 20 11 [(2,1),(3,3),(5,1),(7,1),(11,1),(37,1)]
    ⟨(by decide),(by decide),(by decide),(by decide),(by decide),(by decide),True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c1000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  check 1000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 339 7 [(2,95),(5,95),(13,1),(769231,1)]
    ⟨(by decide),(by decide),(by decide),c769231,True.intro⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Cert
private theorem w1 : win 1 :=
  two_digit (a:=1) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c101
private theorem w2 : win 2 :=
  two_digit (a:=1) (c:=9) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c1009
private theorem w3 : win 3 :=
  two_digit (a:=1) (c:=7) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c10007
private theorem w4 : win 4 :=
  two_digit (a:=1) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c100003
private theorem w5 : win 5 :=
  two_digit (a:=1) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c1000003
private theorem w6 : win 6 :=
  two_digit (a:=2) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c20000003
private theorem w7 : win 7 :=
  two_digit (a:=1) (c:=7) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c100000007
private theorem w8 : win 8 :=
  two_digit (a:=1) (c:=7) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c1000000007
private theorem w9 : win 9 :=
  two_digit (a:=3) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c30000000001
private theorem w10 : win 10 :=
  two_digit (a:=1) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c100000000003
private theorem w11 : win 11 :=
  two_digit (a:=2) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c2000000000003
private theorem w12 : win 12 :=
  two_digit (a:=4) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c40000000000001
private theorem w13 : win 13 :=
  leading_one (b:=3) (c:=7) (k:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000037
private theorem w14 : win 14 :=
  two_digit (a:=6) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c6000000000000001
private theorem w15 : win 15 :=
  two_digit (a:=2) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c20000000000000003
private theorem w16 : win 16 :=
  two_digit (a:=1) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c100000000000000003
private theorem w17 : win 17 :=
  two_digit (a:=1) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c1000000000000000003
private theorem w18 : win 18 :=
  two_digit (a:=6) (c:=7) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c60000000000000000007
private theorem w19 : win 19 :=
  two_digit (a:=5) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c500000000000000000003
private theorem w20 : win 20 :=
  two_digit (a:=8) (c:=9) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c8000000000000000000009
private theorem w21 : win 21 :=
  two_digit (a:=1) (c:=9) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c10000000000000000000009
private theorem w22 : win 22 :=
  leading_one (b:=4) (c:=9) (k:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000049
private theorem w23 : win 23 :=
  two_digit (a:=1) (c:=7) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c1000000000000000000000007
private theorem w24 : win 24 :=
  leading_one (b:=6) (c:=7) (k:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000067
private theorem w25 : win 25 :=
  two_digit (a:=6) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c600000000000000000000000001
private theorem w26 : win 26 :=
  two_digit (a:=9) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c9000000000000000000000000001
private theorem w27 : win 27 :=
  two_digit (a:=3) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c30000000000000000000000000001
private theorem w28 : win 28 :=
  two_digit (a:=3) (c:=7) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c300000000000000000000000000007
private theorem w29 : win 29 :=
  leading_one (b:=3) (c:=3) (k:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000033
private theorem w30 : win 30 :=
  two_digit (a:=5) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c50000000000000000000000000000003
private theorem w31 : win 31 :=
  leading_one (b:=6) (c:=1) (k:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000061
private theorem w32 : win 32 :=
  leading_one (b:=6) (c:=3) (k:=2) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000603
private theorem w33 : win 33 :=
  leading_one (b:=2) (c:=7) (k:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000002007
private theorem w34 : win 34 :=
  two_digit (a:=2) (c:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c200000000000000000000000000000000003
private theorem w35 : win 35 :=
  two_digit (a:=3) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c3000000000000000000000000000000000001
private theorem w36 : win 36 :=
  leading_one (b:=5) (c:=7) (k:=4) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000050007
private theorem w37 : win 37 :=
  two_digit (a:=6) (c:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) Cert.c600000000000000000000000000000000000001
private theorem w38 : win 38 :=
  leading_one (b:=9) (c:=9) (k:=8) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000900000009
private theorem w39 : win 39 :=
  leading_one (b:=1) (c:=9) (k:=2) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000000000109
private theorem w40 : win 40 :=
  leading_one (b:=9) (c:=3) (k:=4) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000000000090003
private theorem w41 : win 41 :=
  leading_one (b:=5) (c:=7) (k:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000000000000057
private theorem w42 : win 42 :=
  leading_one (b:=3) (c:=1) (k:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000000000000031
private theorem w43 : win 43 :=
  leading_one (b:=3) (c:=1) (k:=2) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000000000000000301
private theorem w44 : win 44 :=
  leading_one (b:=1) (c:=3) (k:=11) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000000100000000003
private theorem w45 : win 45 :=
  leading_one (b:=8) (c:=7) (k:=5) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000000000000800007
private theorem w46 : win 46 :=
  leading_one (b:=2) (c:=1) (k:=16) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000020000000000000001
private theorem w47 : win 47 :=
  leading_one (b:=6) (c:=1) (k:=27) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000006000000000000000000000000001
private theorem w48 : win 48 :=
  leading_one (b:=7) (c:=9) (k:=2) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000000000000000000709
private theorem w49 : win 49 :=
  leading_one (b:=6) (c:=1) (k:=4) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000000000000000000060001
private theorem w50 : win 50 :=
  leading_one (b:=6) (c:=9) (k:=6) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000000000000000006000009
private theorem w51 : win 51 :=
  leading_one (b:=5) (c:=7) (k:=11) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000000000000500000000007
private theorem w52 : win 52 :=
  leading_one (b:=2) (c:=1) (k:=12) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000000000000002000000000001
private theorem w53 : win 53 :=
  leading_one (b:=1) (c:=9) (k:=5) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000000000000000000000100009
private theorem w54 : win 54 :=
  leading_one (b:=4) (c:=9) (k:=10) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000000000000000040000000009
private theorem w55 : win 55 :=
  leading_one (b:=7) (c:=9) (k:=3) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000000000000000000000000007009
private theorem w56 : win 56 :=
  leading_one (b:=6) (c:=3) (k:=16) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000000000000060000000000000003
private theorem w57 : win 57 :=
  leading_one (b:=4) (c:=9) (k:=9) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000000000000000000004000000009
private theorem w58 : win 58 :=
  leading_one (b:=9) (c:=9) (k:=1) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000000000000000000000000000000099
private theorem w59 : win 59 :=
  leading_one (b:=8) (c:=1) (k:=29) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000800000000000000000000000000001
private theorem w60 : win 60 :=
  leading_one (b:=2) (c:=1) (k:=12) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000000000000000000000000002000000000001
private theorem w61 : win 61 :=
  leading_one (b:=8) (c:=1) (k:=61) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1080000000000000000000000000000000000000000000000000000000000001
private theorem w62 : win 62 :=
  leading_one (b:=5) (c:=1) (k:=55) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000050000000000000000000000000000000000000000000000000000001
private theorem w63 : win 63 :=
  leading_one (b:=2) (c:=1) (k:=56) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000200000000000000000000000000000000000000000000000000000001
private theorem w64 : win 64 :=
  leading_one (b:=2) (c:=1) (k:=56) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000200000000000000000000000000000000000000000000000000000001
private theorem w65 : win 65 :=
  leading_one (b:=6) (c:=1) (k:=55) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000060000000000000000000000000000000000000000000000000000001
private theorem w66 : win 66 :=
  leading_one (b:=6) (c:=1) (k:=60) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000006000000000000000000000000000000000000000000000000000000000001
private theorem w67 : win 67 :=
  leading_one (b:=2) (c:=1) (k:=66) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1002000000000000000000000000000000000000000000000000000000000000000001
private theorem w68 : win 68 :=
  leading_one (b:=6) (c:=1) (k:=67) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10060000000000000000000000000000000000000000000000000000000000000000001
private theorem w69 : win 69 :=
  leading_one (b:=3) (c:=1) (k:=60) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000003000000000000000000000000000000000000000000000000000000000001
private theorem w70 : win 70 :=
  leading_one (b:=6) (c:=1) (k:=64) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000060000000000000000000000000000000000000000000000000000000000000001
private theorem w71 : win 71 :=
  leading_one (b:=9) (c:=1) (k:=68) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000900000000000000000000000000000000000000000000000000000000000000000001
private theorem w72 : win 72 :=
  leading_one (b:=2) (c:=1) (k:=64) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000020000000000000000000000000000000000000000000000000000000000000001
private theorem w73 : win 73 :=
  leading_one (b:=8) (c:=1) (k:=42) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000000000000008000000000000000000000000000000000000000001
private theorem w74 : win 74 :=
  leading_one (b:=3) (c:=1) (k:=65) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000300000000000000000000000000000000000000000000000000000000000000001
private theorem w75 : win 75 :=
  leading_one (b:=2) (c:=1) (k:=69) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000002000000000000000000000000000000000000000000000000000000000000000000001
private theorem w76 : win 76 :=
  leading_one (b:=8) (c:=1) (k:=56) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000000800000000000000000000000000000000000000000000000000000001
private theorem w77 : win 77 :=
  leading_one (b:=6) (c:=1) (k:=71) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000600000000000000000000000000000000000000000000000000000000000000000000001
private theorem w78 : win 78 :=
  leading_one (b:=3) (c:=1) (k:=61) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000030000000000000000000000000000000000000000000000000000000000001
private theorem w79 : win 79 :=
  leading_one (b:=5) (c:=1) (k:=75) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000005000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w80 : win 80 :=
  leading_one (b:=5) (c:=1) (k:=78) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10005000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w81 : win 81 :=
  leading_one (b:=3) (c:=1) (k:=54) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000000000000000000003000000000000000000000000000000000000000000000000000001
private theorem w82 : win 82 :=
  leading_one (b:=9) (c:=1) (k:=65) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000000000900000000000000000000000000000000000000000000000000000000000000001
private theorem w83 : win 83 :=
  leading_one (b:=5) (c:=1) (k:=81) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10005000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w84 : win 84 :=
  leading_one (b:=6) (c:=1) (k:=76) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000060000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w85 : win 85 :=
  leading_one (b:=3) (c:=1) (k:=83) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000300000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w86 : win 86 :=
  leading_one (b:=8) (c:=1) (k:=84) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10008000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w87 : win 87 :=
  leading_one (b:=6) (c:=1) (k:=77) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000000600000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w88 : win 88 :=
  leading_one (b:=2) (c:=1) (k:=84) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000002000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w89 : win 89 :=
  leading_one (b:=3) (c:=1) (k:=44) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000000000000000000000000000000000300000000000000000000000000000000000000000001
private theorem w90 : win 90 :=
  leading_one (b:=5) (c:=1) (k:=86) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w91 : win 91 :=
  leading_one (b:=6) (c:=1) (k:=84) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w92 : win 92 :=
  leading_one (b:=8) (c:=1) (k:=76) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w93 : win 93 :=
  leading_one (b:=9) (c:=1) (k:=91) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w94 : win 94 :=
  leading_one (b:=5) (c:=1) (k:=81) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w95 : win 95 :=
  leading_one (b:=5) (c:=1) (k:=87) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w96 : win 96 :=
  leading_one (b:=5) (c:=1) (k:=92) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w97 : win 97 :=
  leading_one (b:=2) (c:=1) (k:=85) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w98 : win 98 :=
  leading_one (b:=3) (c:=1) (k:=96) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c10003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w99 : win 99 :=
  leading_one (b:=8) (c:=1) (k:=92) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private theorem w100 : win 100 :=
  leading_one (b:=3) (c:=1) (k:=95) (by decide) (by unfold nonzeroDigit; decide) (by unfold nonzeroDigit; decide) (by decide) (by decide) Cert.c1000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
theorem through_100 (n p : ℕ) (hn : 0 < n) (hu : n ≤ 100) (hp : IsLeast (pool n) p) :
    shape n p := by
  apply (race hn hp).mpr
  interval_cases n
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5
  · exact w6
  · exact w7
  · exact w8
  · exact w9
  · exact w10
  · exact w11
  · exact w12
  · exact w13
  · exact w14
  · exact w15
  · exact w16
  · exact w17
  · exact w18
  · exact w19
  · exact w20
  · exact w21
  · exact w22
  · exact w23
  · exact w24
  · exact w25
  · exact w26
  · exact w27
  · exact w28
  · exact w29
  · exact w30
  · exact w31
  · exact w32
  · exact w33
  · exact w34
  · exact w35
  · exact w36
  · exact w37
  · exact w38
  · exact w39
  · exact w40
  · exact w41
  · exact w42
  · exact w43
  · exact w44
  · exact w45
  · exact w46
  · exact w47
  · exact w48
  · exact w49
  · exact w50
  · exact w51
  · exact w52
  · exact w53
  · exact w54
  · exact w55
  · exact w56
  · exact w57
  · exact w58
  · exact w59
  · exact w60
  · exact w61
  · exact w62
  · exact w63
  · exact w64
  · exact w65
  · exact w66
  · exact w67
  · exact w68
  · exact w69
  · exact w70
  · exact w71
  · exact w72
  · exact w73
  · exact w74
  · exact w75
  · exact w76
  · exact w77
  · exact w78
  · exact w79
  · exact w80
  · exact w81
  · exact w82
  · exact w83
  · exact w84
  · exact w85
  · exact w86
  · exact w87
  · exact w88
  · exact w89
  · exact w90
  · exact w91
  · exact w92
  · exact w93
  · exact w94
  · exact w95
  · exact w96
  · exact w97
  · exact w98
  · exact w99
  · exact w100
#print axioms through_100
end Hasler
