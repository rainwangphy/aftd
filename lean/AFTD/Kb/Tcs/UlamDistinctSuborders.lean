import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_distinct_suborders

Topic: combinatorics   Node: 780eb85e3f02

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

On a subset C of n labels, the number of distinct relative orders induced by all permutations of n labels is |C|!.
-/

set_option maxHeartbeats 1400000
open UBound UPoint Finset

theorem ulam_distinct_suborders {n : ℕ} (C : Pool n) :
    (univ.image fun a : Word n => UPoint.read a C).card = C.card.factorial := by
  classical
  let key (a : Word n) := UPoint.read a C
  let L := n.descFactorial (n-C.card)
  have maps : Set.MapsTo key ↑(univ : Fam n) ↑(univ.image key) :=
    fun a ha => mem_image_of_mem _ ha
  have total : (univ : Fam n).card = (univ.image key).card * L := by
    calc
      _ = ∑ v ∈ univ.image key, (univ.filter fun a => key a = v).card :=
        card_eq_sum_card_fiberwise maps
      _ = ∑ _v ∈ univ.image key, L := by
        refine sum_congr rfl fun v hv => ?_
        obtain ⟨b,_,rfl⟩ := mem_image.mp hv
        have eq : (univ.filter fun a => key a = key b) = cylinder b (univ \ C) := by
          ext a
          rw [mem_filter,mem_cylinder,Finset.sdiff_sdiff_eq_self (subset_univ C)]
          exact ⟨fun h => same_read h.2,fun h => ⟨mem_univ _,read_same h⟩⟩
        rw [eq,card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]
  rw [card_univ,Fintype.card_perm,Fintype.card_fin] at total
  have bound : C.card ≤ n := by simpa using card_le_univ C
  have fact := Nat.factorial_mul_descFactorial (Nat.sub_le n C.card)
  rw [Nat.sub_sub_self bound] at fact
  exact Nat.eq_of_mul_eq_mul_right (Nat.descFactorial_pos.mpr (Nat.sub_le n C.card))
    (total.symm.trans fact.symm)
