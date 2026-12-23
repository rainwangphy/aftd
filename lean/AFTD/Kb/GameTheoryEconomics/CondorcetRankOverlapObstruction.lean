import AFTD.Prelude

/-!
# condorcet_rank_overlap_obstruction

Topic: social_choice   Node: eb65a57ee677

Provenance: helper lemma. OP-4157, IN-2587. Adaptive rank transmission test after the fixed fold approach to https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/rank_transmission.md for the model and exact witnesses.

Two independent uniform ranks on five bins have a deterministic uniform companion satisfying all three-coordinate lower rectangle inequalities relative to independence. Each subset maximum has nondecreasing upper tail relative to uniform. The upper tails for simultaneous exceedance by one rank and a disjoint group maximum have nonincreasing ratio. Use the displayed four-way mixture of prefix copies and lower resets on the maximum of the two inputs. Its output is uniform, but the maximum of the output and the companion violates the required tail ratio between ranks two and three.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace OverlapDrop
def panel (a b : Fin 5) : Fin 5 :=
  if a≤1 then (if b≤1 then 0 else if b=2 then 1 else if b=3 then 3 else 2)
  else if a=2 then (if b=0 then 0 else if b≤2 then 1 else if b=3 then 3 else 2)
  else if a=3 then (if b=1 then 1 else if b≤2 then 3 else 4)
  else if b=0 ∨ b=3 then 2 else 4
end OverlapDrop

theorem condorcet_rank_overlap_obstruction :
    ∃ c : Fin 5 → Fin 5 → Fin 5,
      let s := fun f : Fin 5 → ℕ => f 0+f 1+f 2+f 3+f 4
      let E := fun f : Fin 5 → Fin 5 → Fin 5 → ℕ => s fun a => s fun b => f a b (c a b)
      let T := fun (f : Fin 5 → Fin 5 → Fin 5 → Fin 5) (j : ℕ) =>
        E fun a b r => if j ≤ (f a b r).val then 1 else 0
      let rises := fun f => ∀ j : Fin 4, (4-j.val)*T f j.val ≤ (5-j.val)*T f (j.val+1)
      let falls := fun f => ∀ j : Fin 4, (5-j.val)*T f (j.val+1) ≤ (4-j.val)*T f j.val
      let G := fun f : Fin 5 → Fin 5 → ℕ => E fun a b r =>
        let m := max a b
        63*f (if m≤2 then m else 0) r + 9*f (if m≤2 then m else 1) r +
          40*f (if m≤3 then m else 1) r + 140*f m r
      let P := fun j : ℕ => G fun x r => if j ≤ (max x r).val then 1 else 0
      (∀ r : Fin 5, (E fun _ _ z => if r=z then 1 else 0)=5) ∧
      (∀ i j k : Fin 5, (i.val+1)*(j.val+1)*(k.val+1) ≤
        5*(E fun a b z => if a ≤ i ∧ b ≤ j ∧ z ≤ k then 1 else 0)) ∧
      rises (fun a b _ => max a b) ∧ rises (fun a _ z => max a z) ∧
      rises (fun _ b z => max b z) ∧ rises (fun a b z => max a (max b z)) ∧
      falls (fun a b _ => min a b) ∧ falls (fun a _ z => min a z) ∧
      falls (fun _ b z => min b z) ∧ falls (fun a b z => min a (max b z)) ∧
      falls (fun a b z => min b (max a z)) ∧ falls (fun a b z => min z (max a b)) ∧
      (∀ j : Fin 5, (G fun x _ => if x=j then 1 else 0)=1260) ∧
      P 2=5220 ∧ P 3=3400 ∧ 3*P 3 < 2*P 2 := by
  refine ⟨OverlapDrop.panel,?_⟩
  intro s E T rises falls G P
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
