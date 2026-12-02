import AFTD.Prelude

/-!
# two_direct_endpoint_pin_aggregate_obstruction

Topic: graphs   Node: facbd3dbd815

Provenance: helper lemma.

An explicit four-center system satisfies the terminal and partition inequalities, while its necessary aggregate endpoint-only pin reservation inequalities are inconsistent. The translation from arbitrary endpoint-only reservations to these aggregate inequalities is a separate step.
-/

open Finset
open scoped Classical

def op2092PinCost (s t : Fin 3) : ℕ := if s ≠ 0 ∧ s = t then 0 else 1
def op2092PinAllowance (s : Fin 3) : ℕ := if s = 0 then 5 else 2


set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
private theorem op2092_endpoint_terminal_certificate :
  (∀ S : Finset (Fin 4), 2 ≤ S.card →
    3 * (4 * (if 1 ∈ S ∧ 3 ∈ S then 1 else 0) +
      3 * ((S ∩ {0,2,3}).card - 1)) +
    7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
    7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) < 15 * (S.card - 1)) ∧
  (∀ f : Fin 4 → Fin 4,
    5 * ((Finset.univ.image f).card - 1) ≤
    4 * (if f 1 ≠ f 3 then 1 else 0) +
    3 * ((({0,2,3} : Finset (Fin 4)).image f).card - 1) +
    3 * (if f 0 ≠ f 1 then 1 else 0) +
    3 * (if f 1 ≠ f 2 then 1 else 0)) := by
  constructor <;> decide

theorem two_direct_endpoint_pin_aggregate_obstruction :
  ((∀ S : Finset (Fin 4), 2 ≤ S.card →
    3 * (4 * (if 1 ∈ S ∧ 3 ∈ S then 1 else 0) +
      3 * ((S ∩ {0,2,3}).card - 1)) +
    7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
    7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) < 15 * (S.card - 1)) ∧
  (∀ f : Fin 4 → Fin 4,
    5 * ((Finset.univ.image f).card - 1) ≤
    4 * (if f 1 ≠ f 3 then 1 else 0) +
    3 * ((({0,2,3} : Finset (Fin 4)).image f).card - 1) +
    3 * (if f 0 ≠ f 1 then 1 else 0) +
    3 * (if f 1 ≠ f 2 then 1 else 0))) ∧
  (∀ s0 s1 s2 : Fin 3,
    (s0 = 1 ∨ s1 = 1 ∨ s2 = 1) → (s0 = 2 ∨ s1 = 2 ∨ s2 = 2) →
    ∀ x1 x3 y0 y2 y3 y02 : ℕ,
      x1 + x3 ≤ 4 → y0 + y2 + y3 + y02 ≤ 3 →
      (0 < y02 → s0 = s2 ∧ s0 ≠ 0) →
      3 + op2092PinCost s0 s1 ≤ y0 + y02 + op2092PinAllowance s0 →
      4 + op2092PinCost s1 s0 + op2092PinCost s1 s2 ≤ x1 + op2092PinAllowance s1 →
      3 + op2092PinCost s2 s1 ≤ y2 + y02 + op2092PinAllowance s2 →
      7 ≤ x3 + y3 + 5 → False) := by
  constructor
  · exact op2092_endpoint_terminal_certificate
  · intro s0 s1 s2
    fin_cases s0 <;> fin_cases s1 <;> fin_cases s2 <;>
      simp_all [op2092PinCost, op2092PinAllowance] <;> omega
