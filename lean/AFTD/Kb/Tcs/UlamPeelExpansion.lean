import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPeelMatching
import AFTD.Kb.Tcs.UlamPeelOpposite
import AFTD.Kb.Tcs.UlamPeelRecover
import AFTD.Kb.Tcs.UlamDistinctSuborders
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamPeelPlacement
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_peel_expansion

Topic: combinatorics   Node: 2e786eb1664c

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

Let C,X be disjoint with |X|≥2 |C|! (|C|+1) and d≥2. Suppose each row of G has common length at most d with w on C. For each order of C represented in G assume some gap of that order has no letter of X in every row exhibiting that order. There is a set Y of words agreeing with w on C, each incompatible with some member of G at length d+1 on C union X, with at least twice as many distinct orders of C union X as in G.
-/

set_option maxHeartbeats 1400000
open Finset UBound UPacket UPeel UPoint

theorem ulam_peel_expansion {n d : ℕ} (hd : 2 ≤ d) (w : Word n) (C X : Pool n)
    (dis : Disjoint C X) (many : 2 * C.card.factorial * (C.card+1) ≤ X.card)
    (G : Fam n) (outside : ∀ a ∈ G, ¬ meet a w C (d+1))
    (sparse : ∀ p ∈ G, ∃ i ≤ C.card, ∀ a ∈ G, Same a p C → ∀ x ∈ X, rk a C x ≠ i) :
    ∃ Y ⊆ cylinder w (univ \ C), (∀ b ∈ Y, ∃ a ∈ G,
      (C ∪ X).card < UBound.dist a b (C ∪ X) + (d+1)) ∧
      2 * (G.image (fun a => UPoint.read a (C ∪ X))).card ≤
        (Y.image (fun b => UPoint.read b (C ∪ X))).card := by
  classical
  let Q := C ∪ X
  let W := G.image fun a => UPoint.read a Q
  let P := cylinder w (univ \ C)
  let Y := P.filter fun b => ∃ a ∈ G, Q.card < UBound.dist a b Q + (d+1)
  let key (b : Word n) := UPoint.read b Q
  refine ⟨Y,filter_subset _ _,fun b hb => (mem_filter.mp hb).2,?_⟩
  change 2 * W.card ≤ (Y.image key).card
  rcases W.eq_empty_or_nonempty with em|ne
  · simp [em]
  have pick (z : ↥W) : ∃ a ∈ G, UPoint.read a Q = z.val := mem_image.mp z.property
  choose a ag az using pick
  let T : Finset (↥W × Fin n) := univ ×ˢ X
  have xp : 0 < X.card := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) (Nat.succ_pos _)) many
  letI : Nonempty ↥W := ⟨⟨_,ne.choose_spec⟩⟩
  have tne : T.Nonempty := univ_nonempty.product (card_pos.mp xp)
  let k (z : ↥W × Fin n) := (UPoint.read (a z.1) C,rk (a z.1) C z.2)
  let keys := (univ.image fun b : Word n => UPoint.read b C) ×ˢ range (C.card+1)
  have kg (z) (_ : z ∈ T) : k z ∈ keys := mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),
    mem_range.mpr (Nat.lt_succ_of_le (rk_bound _ _ _))⟩
  have bound : keys.card ≤ C.card.factorial * (C.card+1) := by
    unfold keys
    rw [card_product,ulam_distinct_suborders,card_range]
  obtain ⟨⟨l,u⟩,_,D,dt,dn,ds,dkey⟩ := UBound.pin T tne k keys kg bound
  have core (z) (hz : z ∈ D) : UPoint.read (a z.1) C = l := congrArg Prod.fst (dkey _ hz)
  have slot (z) (hz : z ∈ D) : rk (a z.1) C z.2 = u := congrArg Prod.snd (dkey _ hz)
  have memX (z) (hz : z ∈ D) : z.2 ∈ X := (mem_product.mp (dt hz)).2
  obtain ⟨z0,z0d⟩ := dn
  let p := a z0.1
  have same (z) (hz : z ∈ D) : Same (a z.1) p C :=
    same_read ((core z hz).trans (core z0 z0d).symm)
  obtain ⟨r,hr,_⟩ := ulam_peel_colors p w C (outside _ (ag _))
  obtain ⟨j,jc,avoid⟩ := sparse p (ag z0.1)
  let R := (range (C.card+1)).erase j
  have valid (i) (hi : i ∈ R) : i ≤ C.card := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)
  have rc : R.card ≤ C.card := by
    unfold R
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le jc)), card_range]
    omega
  obtain ⟨f,c,inj,ok,dec⟩ := ulam_peel_matching hd p w C r hr R valid rc u
  let K := slots R u
  have seen (z) (hz : z ∈ D) (x) (hx : x ∈ X) : part (a z.1) C z.2 x ∈ K := by
    have new : rk (a z.1) C x ∈ R := mem_erase.mpr
      ⟨avoid _ (ag _) (same z hz) x hx, mem_range.mpr (Nat.lt_succ_of_le (rk_bound _ _ _))⟩
    unfold K
    rw [← slot _ hz]
    exact part_mem new
  choose b placed using fun z : ↥D =>
    ulam_peel_placement (a z.val.1) w C X dis z.val.2 f
      (fun x hx => (ok _ (seen z.val z.property x hx)).1)
  have lower : (univ : Finset ↥D).card ≤ (Y.image key).card := by
    refine card_le_card_of_injOn (fun z : ↥D => key (b z)) ?_ ?_
    · intro z _
      refine mem_image.mpr ⟨b z, mem_filter.mpr ⟨?_, a z.val.1, ag _, ?_⟩, rfl⟩
      · exact mem_cylinder.mpr (by simpa using (placed z).1)
      exact ulam_peel_opposite dis (same z.val z.property) hr K z.val.2
        (seen z.val z.property) ok dec (placed z)
    intro z _ y _ e
    have eq : Same (b z) (b y) Q := same_read e
    obtain ⟨co,cut⟩ := ulam_peel_recover (memX z.val z.property) (memX y.val y.property)
      ((same _ z.property).trans (same _ y.property).symm) K (seen _ z.property)
      (seen _ y.property) inj (placed z) (placed y) eq
    have idx : z.val.1 = y.val.1 :=
      Subtype.ext ((az _).symm.trans ((read_same co).trans (az _)))
    exact Subtype.ext (Prod.ext idx cut)
  rw [card_univ, Fintype.card_coe] at lower
  refine le_trans ?_ lower
  have tp : T.card = W.card * X.card := by
    rw [show T = univ ×ˢ X from rfl,card_product,card_univ,Fintype.card_coe]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos C.card)
    (Nat.succ_pos C.card))
  calc
    C.card.factorial * (C.card+1) * (2 * W.card) =
        W.card * (2*C.card.factorial*(C.card+1)) := by ring
    _ ≤ W.card * X.card := Nat.mul_le_mul_left _ many
    _ ≤ _ := tp ▸ ds
