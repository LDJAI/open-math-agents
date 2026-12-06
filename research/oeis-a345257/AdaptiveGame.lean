import BlockGame

namespace HatBlocks

abbrev History := List (Nat × Nat)
/-- Can even use the common history preceding a block. The two actions in
the current block are still chosen separately from the two visible triples. -/
abbrev Policy := History → Fin 65536

def sumQ (f : Nat → ℚ) : ℚ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

private theorem sumQ_mono {f g : Nat → ℚ} (h : ∀ i, f i ≤ g i) :
    sumQ f ≤ sumQ g := by
  unfold sumQ
  linarith [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7]

private theorem cast_sum8 (f : Nat → Nat) :
    (sum8 f : ℚ) = sumQ (fun i => (f i : ℚ)) := by
  simp [sum8, sumQ]

/-- Unscaled one-block winning probability conditioned on the two visible
words. A sole continuing player must point into their own fresh, fair tail. -/
def payoff (x y a b : Nat) (tail : ℚ) : ℚ :=
  if a = 3 ∧ b = 3 then tail else (cell x y a b : ℚ) / 20

private theorem payoff_cap (x y a b : Nat) {t : ℚ} (h : t ≤ 7/20) :
    payoff x y a b t ≤ (cell x y a b : ℚ) / 20 := by
  by_cases hp : a = 3 ∧ b = 3
  · obtain ⟨rfl,rfl⟩ := hp
    simpa [payoff, cell] using h
  · simp [payoff,hp]

/-- After the horizon, both select a fixed unseen coordinate. -/
def value (p q : Policy) : Nat → History → ℚ
  | 0, _ => 1/4
  | n+1, h =>
    sumQ (fun x => sumQ (fun y =>
      payoff x y (action (p h) y) (action (q h) x) (value p q n ((x,y)::h)))) / 64

private theorem sumQ_score (a b : Nat) :
    sumQ (fun x => sumQ (fun y => (cell x y (action a y) (action b x) : ℚ) / 20)) =
      (score a b : ℚ) / 20 := by
  unfold score row
  simp only [cast_sum8, sumQ]
  ring

theorem adaptive_upper_of_certificate
    (cert : ∀ a b : Nat, a < 65536 → score a b ≤ 448)
    (p q : Policy) (n : Nat) (h : History) : value p q n h ≤ 7/20 := by
  induction n generalizing h with
  | zero => norm_num [value]
  | succ n ih =>
    have hsum := sumQ_mono (fun x => sumQ_mono (fun y =>
      payoff_cap x y (action (p h) y) (action (q h) x) (ih ((x,y)::h))))
    rw [sumQ_score] at hsum
    have hc : (score (p h) (q h) : ℚ) ≤ 448 := by exact_mod_cast cert (p h) (q h) (p h).isLt
    unfold value
    linarith

def tiefRule : Fin 65536 := ⟨58887, by decide⟩

theorem tief_step (t : ℚ) :
    sumQ (fun x => sumQ (fun y =>
      payoff x y (action tiefRule y) (action tiefRule x) t)) / 64 = (21 + 4*t)/64 := by
  simp [sumQ, payoff, cell, action, bit, tiefRule]
  ring

theorem tief_horizon (n : Nat) (h : History) :
    value (fun _ => tiefRule) (fun _ => tiefRule) n h = 7/20 - (1/10)*(1/16)^n := by
  induction n generalizing h with
  | zero => norm_num [value]
  | succ n ih =>
    simp only [value, ih, tief_step, pow_succ]
    ring

end HatBlocks
#print axioms HatBlocks.tief_horizon
