import AFTD.Prelude

/-!
# condorcet_rank_prefix_obstruction

Topic: social_choice   Node: 416069372677

Provenance: helper lemma. OP-4157, IN-2587. Adaptive rank transmission test after the fixed fold approach to https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/rank_transmission.md for the model and exact witnesses.

There is a law on three ranks for three variables, two independent and the third uniform, with lower rectangles at least the independent values. Every nonempty subset maximum has nondecreasing upper tail relative to uniform. Copy the first two variables’ maximum, except that on two of five independent choices a top maximum is sent to zero. The output is uniform, but its maximum with the third rank makes a further uniform prefix update impossible. Its middle and top masses in counts out of 270 are 134 and 126. Copying enough of the top rank would already copy too much of the middle rank.
-/

set_option maxHeartbeats 2300000
set_option maxRecDepth 3200
namespace RankDrop
def table (a b c : Fin 3) : ℕ :=
  if a=0 then
    if b=0 then (if c=0 then 2 else if c=1 then 4 else 0)
    else if b=1 then (if c=0 then 6 else 0)
    else if c=2 then 6 else 0
  else if a=1 then
    if b=0 then (if c=0 then 6 else 0)
    else if b=1 then (if c=0 then 4 else if c=1 then 2 else 0)
    else if c=2 then 6 else 0
  else if b=0 then (if c=1 then 6 else 0)
  else if b=1 then (if c=1 then 1 else if c=2 then 5 else 0)
  else if c=1 then 5 else if c=2 then 1 else 0
end RankDrop

theorem condorcet_rank_prefix_obstruction :
    ∃ w : Fin 3 → Fin 3 → Fin 3 → ℕ,
      let s := fun f : Fin 3 → ℕ => f 0+f 1+f 2
      let E := fun f : Fin 3 → Fin 3 → Fin 3 → ℕ =>
        s fun a => s fun b => s fun c => w a b c * f a b c
      let G := fun f : Fin 3 → Fin 3 → ℕ =>
        E fun a b c => 3*f (max a b) c + 2*f (if max a b=2 then 0 else max a b) c
      let P := fun r : Fin 3 => G fun x c => if max x c=r then 1 else 0
      (∀ a b, s (w a b) = 6) ∧ (∀ c, (s fun a => s fun b => w a b c) = 18) ∧
      (∀ i j k : Fin 3, 2*(i.val+1)*(j.val+1)*(k.val+1) ≤
        E fun a b c => if a ≤ i ∧ b ≤ j ∧ c ≤ k then 1 else 0) ∧
      (∀ i j k : Bool, i ∨ j ∨ k →
        let M := fun a b c : Fin 3 => max (if i then a else 0) (max (if j then b else 0) (if k then c else 0))
        let D := fun r => E fun a b c => if M a b c=r then 1 else 0
        D 0 ≤ 18 ∧ D 1 ≤ D 2) ∧
      (∀ x, (G fun y _ => if y=x then 1 else 0) = 90) ∧
      P 0=10 ∧ P 1=134 ∧ P 2=126 ∧
      ¬∃ q : ℝ, q * (P 2:ℝ) = 90 ∧ q * (P 1:ℝ) ≤ 90 := by
  refine ⟨RankDrop.table,?_⟩
  intro s E G P
  have one : P 1=134 := by decide +kernel
  have two : P 2=126 := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,one,two,?_⟩
  rintro ⟨q,a,b⟩
  rw [two] at a
  rw [one] at b
  norm_num at a b
  linarith
