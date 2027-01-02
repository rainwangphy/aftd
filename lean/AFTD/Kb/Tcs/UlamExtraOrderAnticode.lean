import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoCentersSharp
import AFTD.Kb.Tcs.UlamTwiceOrderAnticode
import AFTD.Kb.Tcs.UlamThreeCommonOrders
import AFTD.Kb.Tcs.UlamExtensionWeights
import AFTD.Kb.Tcs.UlamThreeLevelSum
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_extra_order_anticode

Topic: combinatorics   Node: 1ccd8b439d8a

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/seven-orders.md. The auxiliary statement is not asserted by those papers.

Let t≥3 be natural, Q a set of t+1 labels in Fin n and F a family with UBound.Anti F (n−t). Assume F induces at most 2t+2 distinct orders on Q. Assume also that if this number is exactly 2t+2, then for every p in F some b in F satisfies 1 < UBound.dist p b Q. Then F.card ≤ n.descFactorial (n−t), and if equality holds there exist x in Q and a word p with F equal to UBound.cylinder p (univ ∖ Q.erase x).
-/

open Finset UBound UPoint

namespace UPlusSupport
set_option maxHeartbeats 720000
lemma bound {n t L : ℕ} (ht : 3 ≤ t)
    (Q : Pool n) (size : Q.card = t+1) (T : Fam n)
    (sep : ∀ a ∈ T, ∀ b ∈ T, Same a b Q → a = b)
    (small : T.card ≤ 2*t+2)
    (localSize : ∀ X ⊆ T, ∀ a ∈ X, (∀ b ∈ X, UBound.dist a b Q ≤ 1) → X.card ≤ 2*t+1)
    (w : Word n → ℕ) (cap : ∀ a ∈ T, w a ≤ L)
    (cross : ∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q → w a + w b ≤ L) :
    (∑ a ∈ T, w a) ≤ (t+1)*L := by
  classical
  let level (i : ℕ) := T.filter fun a => i < w a
  have total : (∑ i ∈ range L, (level i).card) = ∑ a ∈ T, w a := by
    simp only [level,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have cut : (range L).filter (fun i => i < w a) = range (w a) := by
      ext i
      simp only [mem_filter,mem_range]
      exact ⟨fun h => h.2,fun h => ⟨h.trans_le (cap a ha),h⟩⟩
    rw [← card_filter,cut,card_range]
  have pair (i j : ℕ) (ij : i ≤ j) (eq : i+j+1 = L) :
      (level i).card + (level j).card ≤ 2*(t+1) := by
    have ts : level i ⊆ T := filter_subset _ _
    have sub : level j ⊆ level i := by
      intro x hx
      obtain ⟨xt,xj⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xt,ij.trans_lt xj⟩
    have near (a) (ha : a ∈ level j) (b) (hb : b ∈ level i) : UBound.dist a b Q ≤ 1 := by
      by_contra! bad
      have high := (mem_filter.mp ha).2
      have low := (mem_filter.mp hb).2
      have ce := cross _ (ts (sub ha)) _ (ts hb) bad
      omega
    have li := card_le_card ts
    have lj := card_le_card sub
    have sep' := fun a ha b hb => sep a (ts ha) b (ts hb)
    by_cases many : 3 ≤ (level j).card
    · by_cases four : 4 ≤ (level i).card
      · have ub := (ulam_three_common_orders Q (level i) (level j) sep' four sub many near).1
        omega
      omega
    by_cases two : 1 < (level j).card
    · obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp two
      have ab := fun h => ne (sep' a (sub ha) b (sub hb) h)
      have ub := ulam_two_centers_sharp Q (by omega) a b ab (near a ha b (sub hb))
        (level i) (near a ha) (near b hb)
      rw [card_image_of_injOn (by
        intro x hx y hy e
        exact sep' x hx y hy (same_read e))] at ub
      omega
    by_cases nz : 0 < (level j).card
    · obtain ⟨a,ha⟩ := card_pos.mp nz
      have ub := localSize _ ts a (sub ha) (near a ha)
      omega
    omega
  have twice : (∑ i ∈ range L, ((level i).card + (level (L-1-i)).card)) ≤
      ∑ _i ∈ range L, 2*(t+1) := by
    refine sum_le_sum fun i hi => ?_
    have il := mem_range.mp hi
    rcases le_total i (L-1-i) with le|le
    · exact pair _ _ le (by omega)
    rw [add_comm]
    exact pair _ _ le (by omega)
  rw [sum_add_distrib,sum_range_reflect (fun i => (level i).card) L,total,
    sum_const,card_range,Nat.nsmul_eq_mul] at twice
  rw [show L*(2*(t+1)) = 2*((t+1)*L) by ring] at twice
  omega

lemma atEquality {n t L : ℕ} (ht : 3 ≤ t) (posL : 0 < L)
    (Q : Pool n) (size : Q.card = t+1) (T : Fam n)
    (sep : ∀ a ∈ T, ∀ b ∈ T, Same a b Q → a = b)
    (small : T.card ≤ 2*t+2)
    (localSize : ∀ X ⊆ T, ∀ a ∈ X, (∀ b ∈ X, UBound.dist a b Q ≤ 1) → X.card ≤ 2*t+1)
    (w : Word n → ℕ) (cap : ∀ a ∈ T, w a ≤ L)
    (pair : ∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q → w a + w b < L) :
    (∑ a ∈ T, w a) ≤ (t+1)*L ∧ ((∑ a ∈ T, w a) = (t+1)*L →
      ∃ x ∈ Q, ∃ p : Word n, ∀ a ∈ T, Same a p (Q.erase x)) := by
  classical
  have base := bound (L:=L) ht Q size T sep small localSize
  refine ⟨base w cap (fun a ha b hb d => (pair _ ha _ hb d).le),fun tight => ?_⟩
  have large : t+1 ≤ T.card := by
    have le : (t+1)*L ≤ T.card*L := by
      rw [← tight]
      simpa using (sum_le_sum cap : (∑ a ∈ T, w a) ≤ ∑ _ ∈ T, L)
    exact Nat.le_of_mul_le_mul_right le posL
  refine (ulam_three_common_orders Q T T sep (by omega) (Subset.refl _) (by omega) ?_).2
  intro a ha b hb
  by_contra! d
  have less := pair a ha b hb d
  let v (p : Word n) := w p + if p = a then 1 else 0
  have cap' (p) (hp : p ∈ T) : v p ≤ L := by
    by_cases eq : p = a
    · subst p
      simp only [v,if_true]
      omega
    simpa [v,eq] using cap p hp
  have le := base v cap' (by
    intro p hp q hq bad
    have l := pair _ hp _ hq bad
    have diff : p ≠ q := by
      intro e
      subst q
      have z : UBound.dist p p Q ≤ (∅ : Pool n).card := dist_le (by simpa using Same.refl p Q)
      simp only [card_empty] at z
      omega
    have no : ¬(p = a ∧ q = a) := fun h => diff (h.1.trans h.2.symm)
    unfold v
    split_ifs with h i
    · exact (no ⟨h,i⟩).elim
    all_goals omega)
  simp only [v,sum_add_distrib,sum_ite_eq',ha,if_true,tight] at le
  omega

end UPlusSupport

set_option maxHeartbeats 680000

theorem ulam_extra_order_anticode {n t : ℕ} (ht : 3 ≤ t) (Q : Pool n)
    (size : Q.card = t+1) (F : Fam n) (ha : Anti F (n-t))
    (few : (F.image (fun a => UPoint.read a Q)).card ≤ 2*t+2)
    (spread : (F.image (fun a => UPoint.read a Q)).card = 2*t+2 →
      ∀ p ∈ F, ∃ b ∈ F, 1 < UBound.dist p b Q) :
    F.card ≤ n.descFactorial (n-t) ∧ (F.card = n.descFactorial (n-t) →
      ∃ x ∈ Q, ∃ p : Word n, F = cylinder p (univ \ Q.erase x)) := by
  obtain ⟨L,T,f,w,posL,total,short,maps,agrees,sep,sum,_,cap,pair⟩ :=
    UOrderCount.slices ht Q size F ha
  have small := short.trans few
  have bound := UPlusSupport.atEquality ht posL Q size T sep small (by
    intro X xt a ax near
    have le := card_le_card xt
    by_contra! big
    have eq := eq_of_subset_of_card_le xt (by omega)
    subst X
    let readQ (c : Word n) := UPoint.read c Q
    have sub : F.image readQ ⊆ T.image readQ := by
      intro v hv
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨f c,maps hc,read_same (agrees c hc).symm⟩
    have allQ := eq_of_subset_of_card_le sub (card_image_le.trans short)
    obtain ⟨p,hp,pa⟩ := mem_image.mp
      (show readQ a ∈ F.image readQ by rw [allQ]; exact mem_image_of_mem _ ax)
    obtain ⟨b,hb,d⟩ := spread (by omega) p hp
    have hit : UBound.dist p a Q ≤ (∅ : Pool n).card :=
      dist_le (by simpa using (same_read pa : Same p a Q))
    have u := near _ (maps hb)
    have same : UBound.dist (f b) b Q ≤ (∅ : Pool n).card :=
      dist_le (by simpa using (agrees b hb).symm)
    simp only [card_empty] at same hit
    have k := UBound.dist_triangle a (f b) b Q
    have r := UBound.dist_triangle p a b Q
    omega) w cap pair
  rw [sum,← total] at bound
  refine ⟨bound.1,fun tight => ?_⟩
  obtain ⟨x,hx,p,common⟩ := bound.2 tight
  have sub : F ⊆ cylinder p (univ \ Q.erase x) := by
    intro a af
    refine mem_cylinder.mpr ?_
    have keep := ((agrees _ af).mono (erase_subset x Q)).trans (common _ (maps af))
    simpa using keep
  refine ⟨x,hx,p,eq_of_subset_of_card_le sub ?_⟩
  rw [tight,card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_erase_of_mem hx,size,Nat.add_sub_cancel]
