import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBloomPlace
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamBloomTwo

/-!
# ulam_peel_placement

Topic: combinatorics   Node: a43e9f997480

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

Consider disjoint sets C and X with source order a and target core order w. Split the gap of a designated v just before v, numbering slots by twice the old gap with one added to the second piece. Given any target gaps f for these slots in the permitted range, there is an order b realizing w on C, placing X as prescribed and reversing a within every slot.
-/

set_option maxHeartbeats 1400000
open Finset UBound UPacket

namespace UPeel
variable {n : ℕ}

noncomputable def part (a : Word n) (C : Pool n) (v x : Fin n) : ℕ :=
  2 * rk a C x + if rk a C x = rk a C v ∧ pos a v ≤ pos a x then 1 else 0

lemma half (a : Word n) (C : Pool n) (v x : Fin n) : part a C v x / 2 = rk a C x := by
  unfold part
  split <;> omega

lemma part_mem {a : Word n} {C : Pool n} {v x : Fin n} {R : Finset ℕ} (hx : rk a C x ∈ R) :
    part a C v x ∈ slots R (rk a C v) := by
  by_cases h : rk a C x = rk a C v ∧ pos a v ≤ pos a x
  · have hv : rk a C v ∈ R := h.1 ▸ hx
    rw [part, if_pos h, h.1, slots, if_pos hv]
    exact mem_union_right _ (mem_singleton_self _)
  rw [part, if_neg h, add_zero, slots]
  exact mem_union_left _ (mem_image_of_mem _ hx)

lemma part_mono {a : Word n} {C : Pool n} {v x y : Fin n} (lt : pos a x < pos a y) :
    part a C v x ≤ part a C v y := by
  have rho := rk_mono (S:=C) lt.le
  unfold part
  split_ifs <;> omega

def Placed (C X : Pool n) (a w b : Word n) (v : Fin n) (f : ℕ → ℕ) : Prop :=
  Same b w C ∧ (∀ x ∈ X, rk b C x = f (part a C v x)) ∧
    ∀ x ∈ X, ∀ y ∈ X, part a C v x = part a C v y →
      pos a x < pos a y → pos b y < pos b x

end UPeel
open UPeel

theorem ulam_peel_placement {n : ℕ} (a w : Word n) (C X : Pool n)
    (dis : Disjoint C X) (v : Fin n) (f : ℕ → ℕ)
    (le : ∀ x ∈ X, f (UPeel.part a C v x) ≤ C.card) :
    ∃ b : Word n, Placed C X a w b v f := by
  let m (x) := f (UPeel.part a C v x)
  let key (x : Fin n) := (C.card - m x) * (n+1) + pos a x
  obtain ⟨u,ord⟩ := UChart.realizing key
  have mono (x) (hx : x ∈ X) (y) (_ : y ∈ X) (lt : pos u y < pos u x) : m x ≤ m y := by
    by_contra! fail
    have cap : m x ≤ C.card := le x hx
    have change := Nat.mul_le_mul_right (n+1) (show C.card - m x + 1 ≤ C.card - m y by omega)
    rw [Nat.add_mul,Nat.one_mul] at change
    have bound : pos a x < n := (a.symm x).isLt
    exact lt.asymm (ord x y (by unfold key; omega))
  obtain ⟨b,co,rev,atRank⟩ := ulam_bloom_place w u C X C dis Subset.rfl m le mono
  refine ⟨b,co,atRank,?_⟩
  intro x hx y hy eq lt
  apply (rev y hy x hx).mpr
  apply ord
  unfold key m
  rw [eq]
  exact Nat.add_lt_add_left lt _
