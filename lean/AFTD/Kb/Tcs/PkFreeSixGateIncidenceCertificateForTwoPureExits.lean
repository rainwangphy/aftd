import AFTD.Prelude
import AFTD.Kb.Tcs.Wt

/-!
# pk_free_six_gate_incidence_certificate_for_two_pure_exits

Topic: graphs   Node: 3def4835cb95

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Six incidence classes from experiment 46102 and the campaign scratch proof IN1357Counting.

In the six-cycle contact-mask count with at most eight exits, suppose each mask is an antipodal pair, an alternating triple, or has at least four contacts. If each of the six specified incidence classes has at least two representatives, at least two exits have exactly the antipodal contacts 2 and 5.
-/

namespace Op606ExitIncidence

open Finset

def hit (m : Fin 64) (s : Fin 6) : Bool := m.val.testBit s.val

def good (m : Fin 64) : Prop :=
  m.val = 9 ∨ m.val = 18 ∨ m.val = 36 ∨ m.val = 21 ∨ m.val = 42 ∨
    4 ≤ ((Finset.univ : Finset (Fin 6)).filter (fun i => hit m i)).card

def tight (m : Fin 64) (s : Fin 6) : Bool :=
  hit m s && hit m (s+3) &&
  decide (∀ i : Fin 6, hit m (s+i) → i.val ≤ 3)

def missed (m : Fin 64) (a b : Fin 6) : Bool := !hit m a && !hit m b

def selected (m : Fin 64) (i : Fin 6) : Bool :=
  match i.val with
  | 0 => tight m 2
  | 1 => tight m 3
  | 2 => tight m 4
  | 3 => tight m 5
  | 4 => missed m 0 4
  | _ => missed m 1 3

def wt (m : Fin 64) (i : Fin 6) : Nat := if selected m i then 1 else 0

theorem incidence (m : Fin 64) (h : good m) :
    (∑ i : Fin 6, wt m i) ≤ 1 + 3 * (if m.val=36 then 1 else 0) := by
  have bound : ∀ m : Fin 64, good m →
      (∑ i : Fin 6, wt m i) ≤ 1 + 3 * (if m.val=36 then 1 else 0) := by unfold good; decide
  exact bound m h

end Op606ExitIncidence
open Op606ExitIncidence

theorem pk_free_six_gate_incidence_certificate_for_two_pure_exits {α : Type*} [Fintype α] (mask : α → Fin 64)
    (admissible : ∀ x, Op606ExitIncidence.good (mask x)) (size : Fintype.card α ≤ 8)
    (supply : ∀ i : Fin 6, 2 ≤ ((Finset.univ : Finset α).filter (fun x => Op606ExitIncidence.selected (mask x) i)).card) :
    2 ≤ ((Finset.univ : Finset α).filter (fun x => (mask x).val = 36)).card := by
  classical
  have lower : 12 ≤ ∑ i : Fin 6, ∑ x : α, Op606ExitIncidence.wt (mask x) i := by
    have h : ∀ i : Fin 6, 2 ≤ ∑ x : α, Op606ExitIncidence.wt (mask x) i := by
      intro i
      change 2 ≤ ∑ x : α, (if Op606ExitIncidence.selected (mask x) i then 1 else 0)
      simpa only [Finset.sum_boole, Nat.cast_id] using supply i
    have k := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin 6 => 2)
      (g := fun i => ∑ x : α, Op606ExitIncidence.wt (mask x) i) (fun i _ => h i)
    simpa using k
  have upper : (∑ x : α, ∑ i : Fin 6, Op606ExitIncidence.wt (mask x) i) ≤
      Fintype.card α + 3 * ((Finset.univ : Finset α).filter (fun x => (mask x).val=36)).card := by
    have k := Finset.sum_le_sum (s := (Finset.univ : Finset α))
      (f := fun x => ∑ i : Fin 6, Op606ExitIncidence.wt (mask x) i)
      (g := fun x => 1 + 3 * (if (mask x).val=36 then 1 else 0))
      (fun x _ => Op606ExitIncidence.incidence (mask x) (admissible x))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using k
  rw [Finset.sum_comm] at lower
  omega
