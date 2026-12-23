import AFTD.Prelude
import AFTD.Kb.Tcs.IsCapsule

/-!
# op_4225_exists_capsule_trade_five_three

Topic: combinatorics   Node: cabde578b45d

Provenance: formalization of a published result. Source: arXiv:2612.33404 Sec. 9

In the 5-dimensional binary hypercube with vertices `Fin 5 → ZMod 2`, there exists a capsule trade of volume 3, meaning there exist nonempty disjoint finite collections X and Y of pairwise disjoint capsules (subsets satisfying `is_capsule 5`) having equal union `X.biUnion id = Y.biUnion id` with cardinality `X.card = 3`.
-/

def op_4225_exists_capsule_trade_five_three_cap (a b : Fin 5 → ZMod 2) : Finset (Fin 5 → ZMod 2) :=
  Finset.univ.filter (fun y => hammingDist a y ≤ 1 ∨ hammingDist b y ≤ 1)

def op_4225_exists_capsule_trade_five_three_a1 : Fin 5 → ZMod 2 := ![0, 1, 0, 0, 0]
def op_4225_exists_capsule_trade_five_three_b1 : Fin 5 → ZMod 2 := ![0, 1, 0, 1, 1]
def op_4225_exists_capsule_trade_five_three_a2 : Fin 5 → ZMod 2 := ![0, 0, 1, 1, 0]
def op_4225_exists_capsule_trade_five_three_b2 : Fin 5 → ZMod 2 := ![1, 0, 1, 1, 0]
def op_4225_exists_capsule_trade_five_three_a3 : Fin 5 → ZMod 2 := ![1, 0, 0, 0, 1]
def op_4225_exists_capsule_trade_five_three_b3 : Fin 5 → ZMod 2 := ![1, 1, 1, 0, 1]

def op_4225_exists_capsule_trade_five_three_c1 : Fin 5 → ZMod 2 := ![1, 0, 1, 0, 0]
def op_4225_exists_capsule_trade_five_three_d1 : Fin 5 → ZMod 2 := ![0, 1, 1, 0, 0]
def op_4225_exists_capsule_trade_five_three_c2 : Fin 5 → ZMod 2 := ![0, 0, 0, 1, 0]
def op_4225_exists_capsule_trade_five_three_d2 : Fin 5 → ZMod 2 := ![0, 0, 0, 1, 1]
def op_4225_exists_capsule_trade_five_three_c3 : Fin 5 → ZMod 2 := ![1, 1, 0, 0, 1]
def op_4225_exists_capsule_trade_five_three_d3 : Fin 5 → ZMod 2 := ![1, 1, 1, 1, 1]

/-- There exists a capsule trade of volume 3 in the 5-dimensional binary hypercube Q_5. -/
theorem op_4225_exists_capsule_trade_five_three :
    ∃ X Y : Finset (Finset (Fin 5 → ZMod 2)),
      X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
      (∀ K ∈ X, is_capsule 5 K) ∧
      (∀ K ∈ Y, is_capsule 5 K) ∧
      (∀ K1 ∈ X, ∀ K2 ∈ X, K1 ≠ K2 → Disjoint K1 K2) ∧
      (∀ K1 ∈ Y, ∀ K2 ∈ Y, K1 ≠ K2 → Disjoint K1 K2) ∧
      X.biUnion id = Y.biUnion id ∧
      X.card = 3 := by
  let cap := op_4225_exists_capsule_trade_five_three_cap
  let a1 := op_4225_exists_capsule_trade_five_three_a1
  let b1 := op_4225_exists_capsule_trade_five_three_b1
  let a2 := op_4225_exists_capsule_trade_five_three_a2
  let b2 := op_4225_exists_capsule_trade_five_three_b2
  let a3 := op_4225_exists_capsule_trade_five_three_a3
  let b3 := op_4225_exists_capsule_trade_five_three_b3
  let c1 := op_4225_exists_capsule_trade_five_three_c1
  let d1 := op_4225_exists_capsule_trade_five_three_d1
  let c2 := op_4225_exists_capsule_trade_five_three_c2
  let d2 := op_4225_exists_capsule_trade_five_three_d2
  let c3 := op_4225_exists_capsule_trade_five_three_c3
  let d3 := op_4225_exists_capsule_trade_five_three_d3
  let X : Finset (Finset (Fin 5 → ZMod 2)) := {cap a1 b1, cap a2 b2, cap a3 b3}
  let Y : Finset (Finset (Fin 5 → ZMod 2)) := {cap c1 d1, cap c2 d2, cap c3 d3}
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro K hK
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl
    · exact ⟨a1, b1, by decide, rfl⟩
    · exact ⟨a2, b2, by decide, rfl⟩
    · exact ⟨a3, b3, by decide, rfl⟩
  · intro K hK
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl
    · exact ⟨c1, d1, by decide, rfl⟩
    · exact ⟨c2, d2, by decide, rfl⟩
    · exact ⟨c3, d3, by decide, rfl⟩
  · intro K1 h1 K2 h2 hne
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · contradiction
    · decide
    · decide
    · decide
    · contradiction
    · decide
    · decide
    · decide
    · contradiction
  · intro K1 h1 K2 h2 hne
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · contradiction
    · decide
    · decide
    · decide
    · contradiction
    · decide
    · decide
    · decide
    · contradiction
  · decide
  · decide
