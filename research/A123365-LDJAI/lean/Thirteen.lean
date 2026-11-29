import CubeCounts

namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

private theorem unit_density_excludes {p q r a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ps : p%3=1)
    (qs : q%3=2) (rs : r%3=2) (qr : q≠r)
    (bound : p*q*r ≤ (p+2)*(q-1)*(r-1)) :
    3*cubes (p*q^(a+1)*r^(b+1)) ≠ p*q^(a+1)*r^(b+1)+2 := by
  have co₁ := (Nat.coprime_primes hp hq).mpr (show p≠q by omega)
  have co₂ := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have co₃ := (Nat.coprime_primes hq hr).mpr qr
  rw [cubes_mul ((Nat.Coprime.mul_left co₂ (co₃.pow_left _)).pow_right _),
    cubes_mul (co₁.pow_right _),←Nat.mul_assoc,←Nat.mul_assoc,split_prime_count hp ps]
  have qlo := cubes_inert_unit_lower (a:=a) hq qs
  have rlo := cubes_inert_unit_lower (a:=b) hr rs
  rw [Nat.totient_prime_pow_succ hq] at qlo
  rw [Nat.totient_prime_pow_succ hr] at rlo
  have product := Nat.mul_le_mul_left (p+2) (Nat.mul_le_mul qlo rlo)
  have scaled := Nat.mul_le_mul_right (q^a*r^b) bound
  conv_rhs => rw [pow_succ q a,pow_succ r b]
  intro eq
  have ppos := hp.pos
  nlinarith only [eq,product,scaled,ppos,
    Nat.zero_le ((p+2)*(q^a*(q-1))), Nat.zero_le ((p+2)*(r^b*(r-1)))]

private theorem thirteen_bases {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qs : q%3=2) (rs : r%3=2) (ord : q<r) (a b : ℕ) :
    3*cubes (13*q^(a+2)*r^(b+2)) ≠ 13*q^(a+2)*r^(b+2)+2 := by
  let n := 13*q^(a+2)*r^(b+2)
  have qpositive := hq.pos
  have rpositive := hr.pos
  have hn : 0<n := by dsimp [n]; positivity
  have pd : 13∣n := dvd_mul_of_dvd_left (dvd_mul_right 13 _) _
  have qd : q^2∣n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _) _
  have rd : r^2∣n := dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) _
  intro hit
  have qbig := split_size hn (by decide : Nat.Prime 13) hq (by decide) qs pd qd hit
  have qshape : q=11 ∨ 17≤q := by
    have check : ∀ k : Fin 17, 8≤k.val → k.val.Prime → k.val%3=2 → k.val=11 := by decide
    by_cases small : q<17
    · exact Or.inl (check ⟨q,small⟩ (show 8≤q by omega) hq qs)
    · omega
  by_cases exc : q=11 ∧ r=17
  · obtain ⟨rfl,rfl⟩ := exc
    have cp : Nat.Coprime (13*11^2) (17^2) := by decide
    have cd := cp.mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 13 (11^2)).mul_dvd_of_dvd_of_dvd pd qd) rd
    apply excludes_divisor hn cd _ hit
    rw [cubes_mul cp,cubes_mul (by decide : Nat.Coprime 13 (11^2)),
      ←Nat.mul_assoc,←Nat.mul_assoc,split_prime_count (by decide : Nat.Prime 13) (by decide),
      cubes_inert_square (by decide : Nat.Prime 11) (by decide),
      cubes_inert_square (by decide : Nat.Prime 17) (by decide)]
    decide
  · have density : 13*q*r ≤ 15*(q-1)*(r-1) := by
      rcases qshape with e|ge
      · subst q
        have rr : 23≤r := by
          by_contra! h
          have check : ∀ k : Fin 23, 11<k.val → k.val.Prime → k.val%3=2 → k.val=17 := by decide
          exact exc ⟨rfl,check ⟨r,h⟩ ord hr rs⟩
        omega
      · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ge
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (ge.trans ord.le)
        rw [hi,hj]
        simp only [show ∀ k : ℕ, 17+k-1=16+k by intro k; omega]
        nlinarith
    exact unit_density_excludes (a:=a+1) (b:=b+1) (by decide : Nat.Prime 13)
      hq hr (by decide) qs rs ord.ne density hit

/-- The characterization is complete for all multiples of 13 that have at most
three distinct prime divisors. The prime powers in this statement are unrestricted. -/
theorem thirteen_at_most_three {n : ℕ} (hn : 0<n) (pd : 13∣n)
    (few : n.primeFactors.card≤3) : 3*cubes n=n+2 ↔ n=13 := by
  have hp : Nat.Prime 13 := by decide
  constructor
  · intro hit
    by_contra ne
    have comp : ¬n.Prime := by
      intro prime
      rcases prime.eq_one_or_self_of_dvd 13 pd with h|h <;> omega
    obtain ⟨q,r,hq,hr,qne,qs,rs,qd,rd⟩ :=
      distinct_inert_squares hn hit comp (by rintro rfl; norm_num at pd)
    have pq : 13≠q := by omega
    have pr : 13≠r := by omega
    have qdn : q∣n := (dvd_pow_self q (by decide : 2≠0)).trans qd
    have rdn : r∣n := (dvd_pow_self r (by decide : 2≠0)).trans rd
    have seteq : ({13,q,r} : Finset ℕ)=n.primeFactors := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        · exact Nat.mem_primeFactors.mpr ⟨hp,pd,hn.ne'⟩
        · exact Nat.mem_primeFactors.mpr ⟨hq,qdn,hn.ne'⟩
        · exact Nat.mem_primeFactors.mpr ⟨hr,rdn,hn.ne'⟩
      · simpa [pq,pr,qne] using few
    have h13 : n.factorization 13=1 := by
      have hpos := hp.factorization_pos_of_dvd hn.ne' pd
      by_contra h
      have div := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (show 2≤n.factorization 13 by omega)
      exact excludes_split_square hn hp (by decide) div hit
    have hq2 := (hq.pow_dvd_iff_le_factorization hn.ne').mp qd
    have hr2 := (hr.pow_dvd_iff_le_factorization hn.ne').mp rd
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le' hq2
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le' hr2
    have factors := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [←seteq] at factors
    have nf : n=13*q^(a+2)*r^(b+2) := by
      simpa [pq,pr,qne,h13,ha,hb,Nat.mul_assoc] using factors
    rcases lt_or_gt_of_ne qne with lt|gt
    · exact thirteen_bases hq hr qs rs lt a b (nf ▸ hit)
    · apply thirteen_bases hr hq rs qs gt b a
      simpa only [nf, Nat.mul_right_comm] using hit
  · rintro rfl
    exact split_prime_count hp (by decide)

end CubicResidueProgress

#print axioms CubicResidueProgress.thirteen_at_most_three
