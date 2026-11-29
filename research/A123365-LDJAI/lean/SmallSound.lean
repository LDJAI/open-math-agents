import SmallCheck
import AllBaseBounds
namespace CubicResidueProgress.SmallCheck
open CubicResidueProgress OMA.S_oeis_a123365 CubeCounts

theorem exclusion_of_block {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ps : p%3=1) (qs : q%3=2) (rs : r%3=2) (ord : q<r) (ge : 5≤q)
    (ha : 2≤a) (hb : 2≤b) (ok : checkBlock (q/32)=true) :
    3*cubes (p*q^a*r^b)≠p*q^a*r^b+2 := by
  intro hit
  have bounds := mixed_triple_all_base_bounds hp hq hr ps qs rs ord ge ha hb hit
  have all := List.all_eq_true.mp ok (q%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkInert (32*(q/32)+q%32)=true at all
  rw [show 32*(q/32)+q%32=q by omega] at all
  simp only [checkInert,show ¬q<5 by omega,qs,hq,not_true_eq_false,false_or,if_false] at all
  have qpos := hq.pos
  have rpos := hr.pos
  have ppos := hp.pos
  have pn : p∣p*q^a*r^b := dvd_mul_of_dvd_left (dvd_mul_right p (q^a)) (r^b)
  have qn : q^2∣p*q^a*r^b :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q ha) _) _
  have psize := split_size (by positivity) hp hq ps qs pn qn hit
  have atP := List.all_eq_true.mp all p (List.mem_range.mpr (by omega))
  simp only [checkSplit,ps,hp,not_true_eq_false,false_or,if_false] at atP
  have atA := List.all_eq_true.mp atP a (List.mem_range.mpr (by omega))
  have pq := (Nat.coprime_primes hp hq).mpr (show p≠q by omega)
  have pr := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have co := (Nat.coprime_primes hq hr).mpr ord.ne
  have red := hit
  rw [cubes_mul ((Nat.Coprime.mul_left pr (co.pow_left _)).pow_right _),
    cubes_mul (pq.pow_right _), ←Nat.mul_assoc, ←Nat.mul_assoc, split_prime_count hp ps] at red
  have posC : 0<cubes (q^a) := by
    have : Nonempty (Set.range (fun x : ZMod (q^a) => x^3)) := ⟨⟨0,0,by simp⟩⟩
    let : NeZero (q^a) := ⟨(pow_pos qpos a).ne'⟩
    exact Nat.card_pos
  let A := (p+2)*cubes (q^a)
  let B := p*q^a
  obtain ⟨lt,lo,hi,_⟩ := final_inert_prime_bounds hr rs (by dsimp [A]; nlinarith only [Nat.mul_le_mul_left (p+2) (show 1≤cubes (q^a) from posC),ppos] : 2<A) b hb red
  change B<A at lt
  change r*(A-B)<A at lo
  change A<(r+2)*(A-B) at hi
  have nonzero : 0<A-B := by omega
  have f₁ : r≤A/(A-B) := (Nat.le_div_iff_mul_le nonzero).mpr lo.le
  have f₂ : A/(A-B)<r+2 := (Nat.div_lt_iff_lt_mul nonzero).mpr hi
  unfold checkExponent at atA
  rw [count_eq hq qs] at atA
  change (if a<2 ∨ A≤B then true else
    checkLast A B q (A/(A-B)) && checkLast A B q (A/(A-B)-1))=true at atA
  rw [if_neg (by omega)] at atA
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp atA
  have picked : checkLast A B q r=true := by
    rcases (show r=A/(A-B) ∨ r=A/(A-B)-1 by omega) with e|e
    · simpa only [←e] using left
    · simpa only [←e] using right
  rw [checkLast,if_neg (by omega)] at picked
  have atB := List.all_eq_true.mp picked b (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq,not_lt.mpr hb,false_or,count_eq hr rs] at atB
  exact atB red

end CubicResidueProgress.SmallCheck
#print axioms CubicResidueProgress.SmallCheck.exclusion_of_block
