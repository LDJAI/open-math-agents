import FivePairs
import AllBaseBounds

namespace CubicResidueProgress
open OMA.S_oeis_a123365 CubeCounts

/-- Every composite exception with at most three distinct prime factors has the indicated
shape. The smaller inert prime alone determines which exponent bound applies. -/
theorem three_prime_exception {n : ℕ} (hn : 0<n) (nontriv : n≠1) (comp : ¬n.Prime)
    (few : n.primeFactors.card≤3) (hit : 3*cubes n=n+2) :
    ∃ p q r a b : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p%3=1 ∧ q%3=2 ∧ r%3=2 ∧
      q<r ∧ 5≤q ∧ 2≤a ∧ 2≤b ∧ n=p*q^a*r^b ∧ a≤18 ∧ b≤12 ∧
      (1344<q → (a,b)∈five_exponents) := by
  have split : ∃ p∈n.primeFactors, p%3=1 := by
    by_contra! all
    have no3 : ¬3∣n := by omega
    have inert : ∀ p∈n.primeFactors,p%3=2 := by
      intro p pm
      have rem := all p pm
      have div := (Nat.mem_primeFactors.mp pm).2.1
      have nz : p%3≠0 := fun h => no3 ((Nat.dvd_of_mod_eq_zero h).trans div)
      omega
    have lower := inert_support_lower (by omega) inert hit
    omega
  obtain ⟨p,pm,ps⟩ := split
  obtain ⟨hp,pd,_⟩ := Nat.mem_primeFactors.mp pm
  have odd := odd_of_split_factor hn hp ps pd hit
  obtain ⟨q,r,hq,hr,qne,qs,rs,qd,rd⟩ :=
    distinct_inert_squares hn hit comp nontriv
  have pq : p≠q := by omega
  have pr : p≠r := by omega
  have qdn : q∣n := (dvd_pow_self q (by decide : 2≠0)).trans qd
  have rdn : r∣n := (dvd_pow_self r (by decide : 2≠0)).trans rd
  have seteq : ({p,q,r} : Finset ℕ)=n.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact Nat.mem_primeFactors.mpr ⟨hp,pd,hn.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨hq,qdn,hn.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨hr,rdn,hn.ne'⟩
    · simpa [pq,pr,qne] using few
  have pexp : n.factorization p=1 := by
    have hpos := hp.factorization_pos_of_dvd hn.ne' pd
    by_contra h
    have div := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (show 2≤n.factorization p by omega)
    exact excludes_split_square hn hp ps div hit
  have hq2 := (hq.pow_dvd_iff_le_factorization hn.ne').mp qd
  have hr2 := (hr.pow_dvd_iff_le_factorization hn.ne').mp rd
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le' hq2
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le' hr2
  have factors := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [←seteq] at factors
  have nf : n=p*q^(a+2)*r^(b+2) := by
    simpa [pq,pr,qne,pexp,ha,hb,Nat.mul_assoc] using factors

  have pack {s t u v : ℕ} (hs : s.Prime) (ht : t.Prime) (sm : s%3=2) (tm : t%3=2)
      (ord : s<t) (sf : s^2∣n) (hu : 2≤u) (hv : 2≤v) (form : n=p*s^u*t^v) :
      ∃ p q r a b : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p%3=1 ∧ q%3=2 ∧ r%3=2 ∧
      q<r ∧ 5≤q ∧ 2≤a ∧ 2≤b ∧ n=p*q^a*r^b ∧ a≤18 ∧ b≤12 ∧
      (1344<q → (a,b)∈five_exponents) := by
    have sdiv : s∣n := (dvd_pow_self s (by decide : 2≠0)).trans sf
    have sge : 5≤s := by
      obtain ⟨k,hk⟩ := odd
      have h := hs.two_le
      by_contra! small
      have he : s=2 := by omega
      subst s
      omega
    have localhit := form ▸ hit
    have bounds := mixed_triple_all_base_bounds hp hs ht ps sm tm ord sge hu hv localhit
    exact ⟨p,s,t,u,v,hp,hs,ht,ps,sm,tm,ord,sge,hu,hv,form,bounds.1,bounds.2,
      fun big => mixed_triple_five_pairs hp hs ht ps sm tm ord big hu hv localhit⟩
  rcases lt_or_gt_of_ne qne with lt|gt
  · exact pack hq hr qs rs lt qd (by omega) (by omega) nf
  · apply pack hr hq rs qs gt rd (u:=b+2) (v:=a+2) (by omega) (by omega)
    simpa only [Nat.mul_right_comm] using nf

end CubicResidueProgress
#print axioms CubicResidueProgress.three_prime_exception
