import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_two_star_orders

Topic: combinatorics   Node: f1ca97e0e389

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let Q be a pool of labels in Fin n, x,y members of Q, and a,b words with different orders on Q. Suppose Same a b (Q.erase x) and Same a b (Q.erase y). Let F be a family of words with every c in F satisfying Same a c (Q.erase x) or Same a c (Q.erase y). Then (F.image (fun c => UPoint.read c Q)).card + 2 ≤ 2*Q.card.
-/

set_option maxHeartbeats 900000

open Finset UBound UPoint

theorem ulam_two_star_orders {n : ℕ} (Q : Pool n) (x y : Fin n)
    (xq : x ∈ Q) (yq : y ∈ Q) (a b : Word n) (ab : ¬ Same a b Q)
    (ax : Same a b (Q.erase x)) (ay : Same a b (Q.erase y)) (F : Fam n)
    (cover : ∀ c ∈ F, Same a c (Q.erase x) ∨ Same a c (Q.erase y)) :
    (F.image (fun c => UPoint.read c Q)).card + 2 ≤ 2 * Q.card := by
  classical
  -- Use the full stars so both distinguished orders occur in each.
  let S (z : Fin n) := ((univ : Fam n).filter fun c => Same a c (Q.erase z)).image
    (fun c => UPoint.read c Q)
  have mem (z : Fin n) (c : Word n) (h : Same a c (Q.erase z)) :
      UPoint.read c Q ∈ S z :=
    mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have bound (z : Fin n) (hz : z ∈ Q) : (S z).card ≤ Q.card := by
    -- The checksum is a function of the restricted list itself.
    let key (l : List (Fin n)) := UMajor.major (l.map (UPoint.label z)) % l.length
    have key_read (c : Word n) : key (UPoint.read c Q) = tag c (Q.erase z) z := by
      simp only [key, tag, stamp, insert_erase hz, List.length_map]
    refine le_trans ?_ (card_range Q.card).le
    refine card_le_card_of_injOn key ?_ ?_
    · intro l hl
      obtain ⟨c, _, rfl⟩ := mem_image.mp (show l ∈ S z from hl)
      have lt := tag_lt (i := c) (notMem_erase z Q)
      rw [card_erase_add_one hz] at lt
      exact mem_range.mpr ((key_read c).trans_lt lt)
    · intro l hl r hr e
      obtain ⟨c, hc, rfl⟩ := mem_image.mp (show l ∈ S z from hl)
      obtain ⟨d, hd, rfl⟩ := mem_image.mp (show r ∈ S z from hr)
      rw [key_read, key_read] at e
      have h : Same c d ((insert z (Q.erase z)).erase z) := by
        rw [insert_erase hz]
        exact ((mem_filter.mp hc).2).symm.trans (mem_filter.mp hd).2
      have p := tag_restore (notMem_erase z Q) (mem_insert_self z _) h e
      rw [insert_erase hz] at p
      exact read_same p
  have sub : F.image (fun c => UPoint.read c Q) ⊆ S x ∪ S y := by
    refine image_subset_iff.mpr fun c hc => mem_union.mpr ?_
    exact (cover c hc).imp (mem x c) (mem y c)
  have two : 2 ≤ (S x ∩ S y).card := by
    exact one_lt_card.mpr ⟨UPoint.read a Q,
      mem_inter.mpr ⟨mem x a (Same.refl _ _), mem y a (Same.refl _ _)⟩,
      UPoint.read b Q, mem_inter.mpr ⟨mem x b ax, mem y b ay⟩,
      fun e => ab (same_read e)⟩
  calc
    _ ≤ (S x ∪ S y).card + (S x ∩ S y).card := Nat.add_le_add (card_le_card sub) two
    _ = (S x).card + (S y).card := card_union_add_card_inter _ _
    _ ≤ Q.card + Q.card := Nat.add_le_add (bound x xq) (bound y yq)
    _ = 2 * Q.card := (two_mul _).symm
