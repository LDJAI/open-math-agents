import OMAReductions.R_oeis_a297475_R1

namespace LDJAI.Rush
open OMA.S_oeis_a297475

-- Adapted from the density bound in the official R1 reduction.
private theorem density (b a : ℕ) : (b*a).totient ≤ b * a.totient := by
  induction b using Nat.recOnMul generalizing a with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∣ a
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (by omega)
  | mul c d hc hd =>
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact (hc (d*a)).trans (Nat.mul_le_mul_left _ (hd a))

def Sparse (k : ℕ) : Prop := ∀ x ∈ S k, ¬30 ∣ x ∧ ¬42 ∣ x

theorem sparse_of_ratio {k : ℕ} (hk : InSeq k) (low : 4*sInf (S k) < 7*k) :
    Sparse k := by
  obtain ⟨_,_,top,_⟩ := _root_.Rush.endpoints hk
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1; omega)
  intro x hx
  have bound := le_csSup hf.bddAbove hx
  have phi := hx.2
  constructor
  · rintro ⟨b,rfl⟩
    have h := density b 30
    rw [Nat.mul_comm b 30,show Nat.totient 30 = 8 by decide,phi] at h
    omega
  · rintro ⟨b,rfl⟩
    have h := density b 42
    rw [Nat.mul_comm b 42,show Nat.totient 42 = 12 by decide,phi] at h
    omega

private theorem swap {t : ℕ} (h : ¬3 ∣ t) :
    (6*t).totient = (4*t).totient := by
  rw [show 6*t=3*(2*t) by omega,show 4*t=2*(2*t) by omega,
    Nat.totient_mul_of_prime_of_not_dvd (n:=2*t) (by decide : Nat.Prime 3) (by omega),
    Nat.totient_mul_of_prime_of_dvd (n:=2*t) Nat.prime_two (by omega)]

private theorem no36 {k t : ℕ} (hs : ∀ x ∈ S k, ¬42 ∣ x) (hx : 36*t ∈ S k) : False := by
  have pos := hx.1
  have h7 : ¬7 ∣ t := by have := hs _ hx; omega
  have eq : (42*t).totient = (36*t).totient := by
    rw [show 42*t=7*(6*t) by omega,show 36*t=3*(2*(6*t)) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (n:=6*t) (by decide : Nat.Prime 7) (by omega),
      Nat.totient_mul_of_prime_of_dvd (n:=2*(6*t)) (by decide : Nat.Prime 3) (by omega),
      Nat.totient_mul_of_prime_of_dvd (n:=6*t) Nat.prime_two (by omega)]
    omega
  exact hs (42*t) ⟨by omega,eq.trans hx.2⟩ (dvd_mul_right 42 t)

def Thin (k : ℕ) : Prop := ∀ x ∈ S k, ¬30 ∣ x ∧ ¬36 ∣ x

theorem thin_of_sparse {k : ℕ} (hs : Sparse k) : Thin k := by
  intro x hx
  refine ⟨(hs _ hx).1, ?_⟩
  rintro ⟨t,rfl⟩
  exact no36 (fun y hy => (hs y hy).2) hx

private theorem noEight {k t : ℕ} (hk : InSeq k) (hs : Thin k)
    (hx : 8*t ∈ S k) (h3 : ¬3 ∣ t) : False := by
  obtain ⟨_,_,top,unique⟩ := _root_.Rush.endpoints hk
  have pos := hx.1
  have h12 : 12*t ∈ S k := by
    have eq := swap (t:=2*t) (by omega)
    rw [show 6*(2*t)=12*t by omega,show 4*(2*t)=8*t by omega] at eq
    exact ⟨by omega,eq.trans hx.2⟩
  have h5 : ¬5 ∣ t := by have := (hs _ h12).1; omega
  rcases Nat.even_or_odd t with ht | ht
  · have even := even_iff_two_dvd.mp ht
    have eq : (15*t).totient = (8*t).totient := by
      rw [show 15*t=5*(3*t) by omega,show 8*t=2*(2*(2*t)) by omega,
        Nat.totient_mul_of_prime_of_not_dvd (n:=3*t) (by decide : Nat.Prime 5) (by omega),
        Nat.totient_mul_of_prime_of_not_dvd (n:=t) (by decide : Nat.Prime 3) h3,
        Nat.totient_mul_of_prime_of_dvd (n:=2*(2*t)) Nat.prime_two (by omega),
        Nat.totient_mul_of_prime_of_dvd (n:=2*t) Nat.prime_two (by omega),
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two even]
      omega
    exact (hs (15*t) ⟨by omega,eq.trans hx.2⟩).1 (by omega)
  · have eq : (5*t).totient = (8*t).totient := by
      rw [show 8*t=2*(2*(2*t)) by omega,
        Nat.totient_mul_of_prime_of_not_dvd (n:=t) (by decide : Nat.Prime 5) h5,
        Nat.totient_mul_of_prime_of_dvd (n:=2*(2*t)) Nat.prime_two (by omega),
        Nat.totient_mul_of_prime_of_dvd (n:=2*t) Nat.prime_two (by omega),
        Nat.totient_two_mul_of_odd ht]
      omega
    have root := unique (5*t) ⟨by omega,eq.trans hx.2⟩ (Odd.mul (by decide) ht)
    have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1; omega)
    have bound := le_csSup hf.bddAbove h12
    omega

theorem interior {k x : ℕ} (hk : InSeq k) (hs : Thin k) (hx : x ∈ S k)
    (lo : x ≠ sInf (S k)) (hi : x ≠ 2*sInf (S k)) :
    ∃ t : ℕ, x = 4*t ∧ sInf (S k) = 3*t ∧ ¬3 ∣ t ∧ ¬5 ∣ t := by
  obtain ⟨_,_,_,unique⟩ := _root_.Rush.endpoints hk
  have pos := hx.1
  have h4 : 4 ∣ x := by
    by_contra h
    rcases Nat.even_or_odd x with he|ho
    · obtain ⟨b,rfl⟩ := even_iff_two_dvd.mp he
      have hb : Odd b := by rw [Nat.odd_iff]; omega
      have mem : b ∈ S k := ⟨by omega,(Nat.totient_two_mul_of_odd hb).symm.trans hx.2⟩
      exact hi (by rw [unique b mem hb])
    · exact lo (unique x hx ho)
  obtain ⟨t,rfl⟩ := h4
  have h3 : ¬3 ∣ t := by
    rintro ⟨b,rfl⟩
    by_cases hb : 3 ∣ b
    · obtain ⟨c,rfl⟩ := hb
      exact (hs _ hx).2 (by omega)
    · have eq := swap (t:=2*b) (by omega)
      rw [show 6*(2*b)=4*(3*b) by omega,show 4*(2*b)=8*b by omega] at eq
      exact noEight (t:=b) hk hs ⟨by omega,eq.symm.trans hx.2⟩ hb
  have h6 : 6*t ∈ S k := ⟨by omega,(swap h3).trans hx.2⟩
  have h5 : ¬5 ∣ t := by have := (hs _ h6).1; omega
  have odd : Odd t := by
    rcases Nat.even_or_odd t with he|ho
    · obtain ⟨b,rfl⟩ := even_iff_two_dvd.mp he
      exact (noEight (t:=b) hk hs (by rwa [show 8*b=4*(2*b) by omega]) (by omega)).elim
    · exact ho
  have hodd : Odd (3*t) := Odd.mul (by decide) odd
  have hφ := h6.2
  rw [show 6*t=2*(3*t) by omega,Nat.totient_two_mul_of_odd hodd] at hφ
  exact ⟨t,rfl,(unique _ ⟨by omega,hφ⟩ hodd).symm,h3,h5⟩

theorem classify {k : ℕ} (hk : InSeq k) (hs : Thin k) :
    (S k).ncard = 2 ∨ ((S k).ncard = 3 ∧ ¬5 ∣ sInf (S k)) := by
  obtain ⟨hu,ho,_,_⟩ := _root_.Rush.endpoints hk
  have pos := hu.1
  have twice : 2*sInf (S k) ∈ S k :=
    ⟨by omega,(Nat.totient_two_mul_of_odd ho).trans hu.2⟩
  by_cases e : ∃ x ∈ S k, x ≠ sInf (S k) ∧ x ≠ 2*sInf (S k)
  · obtain ⟨x,hx,hlo,hhi⟩ := e
    obtain ⟨t,xt,ut,_,ht⟩ := interior hk hs hx hlo hhi
    right
    refine ⟨Set.ncard_eq_three.mpr ⟨sInf (S k),2*sInf (S k),x,by omega,hlo.symm,hhi.symm,?_⟩,by omega⟩
    ext y
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · intro hy
      by_cases h : y = sInf (S k)
      · exact Or.inl h
      by_cases g : y = 2*sInf (S k)
      · exact Or.inr (Or.inl g)
      obtain ⟨s,ys,us,_,_⟩ := interior hk hs hy h g
      exact Or.inr (Or.inr (by omega))
    · rintro (rfl|rfl|rfl)
      · exact hu
      · exact twice
      · exact hx
  · left
    refine Set.ncard_eq_two.mpr ⟨sInf (S k),2*sInf (S k),by omega,?_⟩
    ext y
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra! h
      exact e ⟨y,hy,h⟩
    · rintro (rfl|rfl)
      · exact hu
      · exact twice

theorem both_below {k : ℕ} (hk : InSeq k) (low : 4*sInf (S k) < 7*k) :
    ((S k).ncard = 2 ∨ Odd (S k).ncard) ∧
    (5 ∣ sInf (S k) → 5 ∣ sSup (S k) → (S k).ncard ≠ 2 → (S k).ncard % 4 = 1) := by
  rcases classify hk (thin_of_sparse (sparse_of_ratio hk low)) with h|⟨h,h5⟩
  · exact ⟨Or.inl h,fun _ _ ne => (ne h).elim⟩
  · exact ⟨Or.inr (by rw [h]; decide),fun dv => (h5 dv).elim⟩


-- When the least preimage contains exactly one factor 3, the same exchange
-- works even if multiples of 30 occur.
theorem noNine {k : ℕ} (hk : InSeq k) (hu : ¬9 ∣ sInf (S k))
    (h36 : ∀ x ∈ S k, ¬36 ∣ x) {x : ℕ} (hx : x ∈ S k) : ¬9 ∣ x := by
  obtain ⟨_,_,_,unique⟩ := _root_.Rush.endpoints hk
  intro nine
  rcases Nat.even_or_odd x with he|ho
  · obtain ⟨b,rfl⟩ := even_iff_two_dvd.mp he
    by_cases even : 2 ∣ b
    · have dv : 36 ∣ 2*b := by omega
      obtain ⟨t,ht⟩ := dv
      exact h36 _ hx ⟨t,ht⟩
    · have odd : Odd b := by rw [Nat.odd_iff]; omega
      have mb : b ∈ S k := ⟨by have := hx.1; omega,(Nat.totient_two_mul_of_odd odd).symm.trans hx.2⟩
      have := unique _ mb odd
      omega
  · have := unique _ hx ho
    omega

theorem odd_count {k : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (hu : ¬9 ∣ sInf (S k)) (h36 : ∀ x ∈ S k, ¬36 ∣ x) : Odd (S k).ncard := by
  have empty : {x : ℕ | x ∈ S k ∧ 18 ∣ x} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,dv⟩
    exact noNine hk hu h36 hx (by omega)
  rw [Nat.odd_iff,_root_.Rush.fiber_parity_of_endpoints hk,empty,if_pos h3]
  simp

private theorem forceThree {k x : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (h330 : ∀ z ∈ S k, ¬330 ∣ z) (hx : x ∈ S k) : ¬110 ∣ x := by
  obtain ⟨_,_,_,unique⟩ := _root_.Rush.endpoints hk
  rintro ⟨b,rfl⟩
  have hb : ¬3 ∣ b := by have := h330 _ hx; omega
  have pos := hx.1
  rcases Nat.even_or_odd b with he|ho
  · obtain ⟨t,rfl⟩ := even_iff_two_dvd.mp he
    have e := swap (t:=55*t) (by omega)
    rw [show 6*(55*t)=330*t by omega,show 4*(55*t)=110*(2*t) by omega] at e
    exact h330 (330*t) ⟨by omega,e.trans hx.2⟩ (by omega)
  · have odd : Odd (55*b) := Odd.mul (by decide) ho
    have ph := hx.2
    rw [show 110*b=2*(55*b) by omega,Nat.totient_two_mul_of_odd odd] at ph
    have := unique (55*b) ⟨by omega,ph⟩ odd
    omega

private theorem noHundred {k t : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (h330 : ∀ z ∈ S k, ¬330 ∣ z) (hx : 100*t ∈ S k) : False := by
  have pos := hx.1
  have h11 : ¬11 ∣ t := by have := forceThree hk h3 h330 hx; omega
  have e : (110*t).totient = (100*t).totient := by
    rw [show 110*t=11*(10*t) by omega,show 100*t=5*(2*(10*t)) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (n:=10*t) (by decide : Nat.Prime 11) (by omega),
      Nat.totient_mul_of_prime_of_dvd (n:=2*(10*t)) (by decide : Nat.Prime 5) (by omega),
      Nat.totient_mul_of_prime_of_dvd (n:=10*t) Nat.prime_two (by omega)]
    omega
  exact forceThree hk h3 h330 (x:=110*t) ⟨by omega,e.trans hx.2⟩ (by omega)

set_option maxHeartbeats 1000000 in
theorem noTwentyFive {k : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (hu : ¬9 ∣ sInf (S k)) (h100 : ∀ z ∈ S k, ¬100 ∣ z)
    {x : ℕ} (hx : x ∈ S k) (he : 2 ∣ x) : ¬25 ∣ x := by
  obtain ⟨_,_,_,unique⟩ := _root_.Rush.endpoints hk
  intro dv
  by_cases h4 : 4 ∣ x
  · exact h100 _ hx ((show Nat.Coprime 4 25 by decide).mul_dvd_of_dvd_of_dvd h4 dv)
  obtain ⟨b,rfl⟩ := he
  have odd : Odd b := by rw [Nat.odd_iff]; omega
  have pos := hx.1
  have mb : b ∈ S k := ⟨by omega,(Nat.totient_two_mul_of_odd odd).symm.trans hx.2⟩
  have eq := unique _ mb odd
  rw [←eq] at h3 hu
  obtain ⟨t,rfl⟩ := h3
  have ht : ¬3 ∣ t := by omega
  have hd : 25 ∣ t := by
    rw [←mul_assoc] at dv
    exact (show Nat.Coprime 25 (2*3) by decide).dvd_of_dvd_mul_left dv
  have e := swap ht
  rw [show 6*t=2*(3*t) by omega] at e
  exact h100 (4*t) ⟨by omega,e.symm.trans hx.2⟩ (Nat.mul_dvd_mul_left 4 hd)

-- The four-block bijection below adapts the official R1 proof (PR 109629).
-- Its input is now an exclusion on even preimages instead of coprimality of k.
private def Clean (k : ℕ) : Prop :=
  ∀ x ∈ S k, 2 ∣ x → ¬9 ∣ x ∧ ¬25 ∣ x
private abbrev unit15 (z : ℕ) : Prop := ¬3 ∣ z ∧ ¬5 ∣ z

private theorem phi2e (z : ℕ) (hz : 2 ∣ z) : (2*z).totient = 2*z.totient :=
  Nat.totient_mul_of_prime_of_dvd (by decide) hz
private theorem phi3 (z : ℕ) (hz : ¬3 ∣ z) : (3*z).totient = 2*z.totient :=
  Nat.totient_mul_of_prime_of_not_dvd (by decide) hz
private theorem phi5 (z : ℕ) (hz : ¬5 ∣ z) : (5*z).totient = 4*z.totient :=
  Nat.totient_mul_of_prime_of_not_dvd (by decide) hz
private theorem phi4e (z : ℕ) (hz : 2 ∣ z) : (4*z).totient = 4*z.totient := by
  rw [show 4*z=2*(2*z) by omega,phi2e _ (by omega),phi2e _ hz];omega
private theorem phi8e (z : ℕ) (hz : 2 ∣ z) : (8*z).totient = 8*z.totient := by
  rw [show 8*z=2*(4*z) by omega,phi2e _ (by omega),phi4e _ hz];omega
private theorem phi15 (z : ℕ) (hu : unit15 z) : (15*z).totient = 8*z.totient := by
  obtain ⟨a,b⟩ := hu
  rw [show 15*z=3*(5*z) by omega,phi3 _ (by omega),phi5 _ b];omega

private theorem root_dvd {k z : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (h5 : 5 ∣ sInf (S k)) (hz : z∈S k) (he : 2 ∣ z) (hu : unit15 z) :
    16 ∣ z := by
  have ⟨_,_,_,unique⟩ := _root_.Rush.endpoints hk
  have ⟨hz0,hφ⟩ := hz
  have ⟨h3z,h5z⟩ := hu
  by_contra! h16
  by_cases h4 : 4 ∣ z
  · by_cases h8 : 8 ∣ z
    · obtain ⟨b,rfl⟩ := h8
      have ho : Odd b := by rw [Nat.odd_iff]; omega
      have hh : (8*b).totient=4*b.totient := by
        rw [show 8*b=4*(2*b) by omega,phi4e _ (by omega),Nat.totient_two_mul_of_odd ho]
      have hx : 5*b ∈ S k := ⟨by omega,by rw [phi5 _ (by omega)];omega⟩
      have := unique _ hx (by rw [Nat.odd_iff] at ho ⊢; omega)
      omega
    · obtain ⟨b,rfl⟩ := h4
      have ho : Odd b := by rw [Nat.odd_iff]; omega
      have hh : (4*b).totient=2*b.totient := by
        rw [show 4*b=2*(2*b) by omega,phi2e _ (by omega),Nat.totient_two_mul_of_odd ho]
      have hx : 3*b ∈ S k := ⟨by omega,by rw [phi3 _ (by omega)];omega⟩
      have := unique _ hx (by rw [Nat.odd_iff] at ho ⊢; omega)
      omega
  · obtain ⟨b,rfl⟩ := he
    have ho : Odd b := by rw [Nat.odd_iff]; omega
    have hx : b∈S k := ⟨by omega, (Nat.totient_two_mul_of_odd ho).symm.trans hφ⟩
    have := unique _ hx ho
    omega

private def scale (i : Fin 4) : ℕ := ![16,24,20,30] i

private theorem scaled_phi (t : ℕ) (hu : unit15 t) (i : Fin 4) :
    (scale i*t).totient = (16*t).totient := by
  obtain ⟨ha,hb⟩ := hu
  have h16 : (16*t).totient = 8*(2*t).totient := by
    rw [show 16*t=8*(2*t) by omega, phi8e _ (by omega)]
  fin_cases i
  · rfl
  · change (24*t).totient=_
    rw [show 24*t=3*(4*(2*t)) by omega,phi3 _ (by omega),phi4e _ (by omega),h16];omega
  · change (20*t).totient=_
    rw [show 20*t=5*(2*(2*t)) by omega,phi5 _ (by omega),phi2e _ (by omega),h16];omega
  · change (30*t).totient=_
    rw [show 30*t=15*(2*t) by omega,phi15 _ ⟨by omega,by omega⟩,h16]

private theorem partition {k x : ℕ} (hk : InSeq k) (hu : Clean k)
    (h3 : 3 ∣ sInf (S k)) (h5 : 5 ∣ sInf (S k)) (hx : x∈S k) (he : 2∣x) :
    ∃ (i : Fin 4) (t : ℕ), unit15 t ∧ scale i*t=x := by
  have ⟨h9,h25⟩ := hu x hx he
  have ⟨hx0,hxφ⟩ := hx
  by_cases a : 3∣x <;> by_cases b : 5∣x
  · exact ⟨3,x/30,⟨by omega,by omega⟩,show 30*(x/30)=x by omega⟩
  · obtain ⟨z, rfl⟩ := a
    have u : unit15 (2*z) := ⟨by omega,by omega⟩
    have hf : (2*z).totient=k := by
      rw [phi2e _ (by omega)];rw [phi3 _ (by omega)] at hxφ; exact hxφ
    have dv := root_dvd hk h3 h5 (show 2*z ∈ S k from ⟨by omega,hf⟩) (by omega) u
    exact ⟨1,z/8,⟨by omega,by omega⟩,show 24*(z/8)=3*z by omega⟩
  · obtain ⟨z,rfl⟩ := b
    have u : unit15 (4*z) := ⟨by omega,by omega⟩
    have hf : (4*z).totient=k := by
      rw [phi4e _ (by omega)];rw [phi5 _ (by omega)] at hxφ; exact hxφ
    have dv := root_dvd hk h3 h5 (show 4*z∈S k from ⟨by omega,hf⟩) (by omega) u
    exact ⟨2,z/4,⟨by omega,by omega⟩,show 20*(z/4)=5*z by omega⟩
  · have dv := root_dvd hk h3 h5 hx he ⟨a,b⟩
    exact ⟨0,x/16,⟨by omega,by omega⟩,show 16*(x/16)=x by omega⟩

private def Base (k : ℕ) := {t : ℕ // unit15 t ∧ 16*t∈S k}

private def fromBlock (k : ℕ) (v : Fin 4 × Base k) : {x : ℕ // x∈S k ∧ 2∣x} :=
  by
    rcases v with ⟨i,t⟩
    have hp := t.property.2.1
    have ht : 0<t.val := by omega
    refine ⟨scale i*t.val, ⟨?_, (scaled_phi _ t.property.1 i).trans t.property.2.2⟩,?_⟩
    · fin_cases i <;> norm_num [scale] <;> omega
    · fin_cases i <;> norm_num [scale] <;> omega

private theorem fromBlock_inj (k : ℕ) : Function.Injective (fromBlock k) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ he
  have eq : scale i*t.val=scale j*s.val := congrArg Subtype.val he
  have ⟨t3,t5⟩ := t.property.1
  have ⟨s3,s5⟩ := s.property.1
  have ij : i=j := by
    fin_cases i <;> fin_cases j <;> norm_num [scale] at * <;> omega
  subst j
  have ht : t.val=s.val := by fin_cases i <;> norm_num [scale] at eq <;> omega
  rw [Subtype.ext ht]

private theorem fromBlock_surj {k : ℕ} (hk : InSeq k) (hu : Clean k)
    (h3 : 3 ∣ sInf (S k)) (h5 : 5 ∣ sInf (S k)) : Function.Surjective (fromBlock k) := by
  rintro ⟨x,hx,he⟩
  obtain ⟨i,t,ht,rfl⟩ := partition hk hu h3 h5 hx he
  have hp : 0<16*t := by
    have h := hx.1
    by_contra! hh; have t0 : t=0 := by omega
    simp [t0] at h
  exact ⟨⟨i,⟨t,ht,hp,(scaled_phi _ ht i).symm.trans hx.2⟩⟩,rfl⟩


private theorem blocks {k : ℕ} (hk : InSeq k) (clean : Clean k)
    (h3 : 3 ∣ sInf (S k)) (h5 : 5 ∣ sInf (S k)) : (S k).ncard % 4 = 1 := by
  classical
  have ⟨hm,ho,_,unique⟩ := _root_.Rush.endpoints hk
  let E : Set ℕ := {x | x∈S k ∧ 2∣x}
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)
  have ef : E.Finite := hf.subset fun _ hx => hx.1
  have nu : sInf (S k) ∉ E := by
    intro h
    have hd := h.2
    rw [Nat.odd_iff] at ho
    omega
  have split : S k = insert (sInf (S k)) E := by
    ext x; constructor
    · intro hx
      rcases Nat.even_or_odd x with h|h
      · exact Or.inr ⟨hx,by rw [Nat.even_iff] at h; omega⟩
      · exact Or.inl (unique x hx h)
    · rintro (rfl|h)
      · exact hm
      · exact h.1
  have eqv : (Fin 4 × Base k) ≃ E := Equiv.ofBijective (fromBlock k)
    ⟨fromBlock_inj k,fromBlock_surj hk clean h3 h5⟩
  have cardE : E.ncard=4*Nat.card (Base k) := by
    rw [← Nat.card_coe_set_eq]
    rw [←Nat.card_congr eqv,Nat.card_prod,Nat.card_fin]
  rw [split, Set.ncard_insert_of_notMem nu ef,cardE]
  omega

theorem both_dense {k : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (hu : ¬9 ∣ sInf (S k)) (h36 : ∀ z ∈ S k, ¬36 ∣ z)
    (h100 : ∀ z ∈ S k, ¬100 ∣ z) :
    Odd (S k).ncard ∧ (5 ∣ sInf (S k) → (S k).ncard % 4 = 1) := by
  refine ⟨odd_count hk h3 hu h36, blocks hk ?_ h3⟩
  exact fun _ hx he => ⟨noNine hk hu h36 hx,noTwentyFive hk h3 hu h100 hx he⟩

theorem noHundred_of_no330 {k : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (h330 : ∀ z ∈ S k, ¬330 ∣ z) : ∀ z ∈ S k, ¬100 ∣ z := by
  rintro _ hz ⟨t,rfl⟩
  exact noHundred hk h3 h330 hz

def Conclusion (k : ℕ) : Prop :=
  ((S k).ncard = 2 ∨ Odd (S k).ncard) ∧
  (5 ∣ sInf (S k) → 5 ∣ sSup (S k) → (S k).ncard ≠ 2 → (S k).ncard % 4 = 1)

theorem obstruction {k : ℕ} (hk : InSeq k) (bad : ¬Conclusion k) :
    7*k ≤ 4*sInf (S k) ∧
    ((∃ x ∈ S k, 36 ∣ x) ∨
      ((∃ y ∈ S k, 30 ∣ y) ∧
       (¬3 ∣ sInf (S k) ∨ 9 ∣ sInf (S k) ∨
        (5 ∣ sInf (S k) ∧ (∃ z ∈ S k, 100 ∣ z) ∧ (∃ w ∈ S k, 330 ∣ w))))) := by
  refine ⟨le_of_not_gt (fun low => bad (both_below hk low)), ?_⟩
  by_cases a : ∃ x ∈ S k, 36 ∣ x
  · exact Or.inl a
  push Not at a
  by_cases b : ∃ y ∈ S k, 30 ∣ y
  · refine Or.inr ⟨b,?_⟩
    by_cases h3 : 3 ∣ sInf (S k)
    · right
      by_cases h9 : 9 ∣ sInf (S k)
      · exact Or.inl h9
      right
      have odd := odd_count hk h3 h9 a
      have h5 : 5 ∣ sInf (S k) := by
        by_contra no
        exact bad ⟨Or.inr odd,fun h => (no h).elim⟩
      have hit : ∃ z ∈ S k, 100 ∣ z := by
        by_contra no
        push Not at no
        exact bad ⟨Or.inr odd,fun h _ _ => (both_dense hk h3 h9 a no).2 h⟩
      refine ⟨h5,hit,?_⟩
      by_contra no
      push Not at no
      obtain ⟨z,hz,dv⟩ := hit
      exact noHundred_of_no330 hk h3 no z hz dv
    · exact Or.inl h3
  push Not at b
  exfalso
  apply bad
  rcases classify hk (fun x hx => ⟨b x hx,a x hx⟩) with h|⟨h,h5⟩
  · exact ⟨Or.inl h,fun _ _ ne => (ne h).elim⟩
  · exact ⟨Or.inr (by rw [h]; decide),fun dv => (h5 dv).elim⟩

#print axioms obstruction
#print axioms interior
#print axioms classify
#print axioms both_below
#print axioms odd_count
#print axioms both_dense
end LDJAI.Rush
