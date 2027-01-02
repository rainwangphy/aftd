import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFourOrderStar
import AFTD.Kb.Tcs.UlamThreeSlotStar
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_three_common_orders

Topic: combinatorics   Node: 2a7bbf75d032

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let Q be a pool of labels, X,Y families of words on Fin n with Y ⊆ X, 4 ≤ X.card and 3 ≤ Y.card. Suppose that any a,b in X with UBound.Same a b Q are equal. Suppose for every a in Y and b in X that UBound.dist a b Q ≤ 1. Then X.card ≤ Q.card and there exist x in Q and a word w on Fin n with UBound.Same a w (Q.erase x) for every a in X.
-/

set_option maxHeartbeats 900000
namespace UTrip
open Finset UBound
variable {n : ℕ} {Q : Pool n} {X Y : Fam n}

lemma star (sep : ∀ a ∈ X, ∀ b ∈ X, Same a b Q → a = b)
    (four : 4 ≤ X.card) (yx : Y ⊆ X) (big : 3 ≤ Y.card)
    (close : ∀ a ∈ Y, ∀ b ∈ X, UBound.dist a b Q ≤ 1) :
    ∃ x ∈ Q, ∃ w : Word n, ∀ a ∈ X, Same a w (Q.erase x) := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < Y.card by omega)
  let Z : Fam n := {a,b,c}
  have zy : Z ⊆ Y := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have cz : Z.card = 3 := by simp [Z,ab,ac,bc]
  obtain ⟨d,hd,nd⟩ := exists_mem_notMem_of_card_lt_card (show Z.card < X.card by omega)
  let T := insert d Z
  have tx : T ⊆ X := insert_subset hd (zy.trans yx)
  have ct : T.card = 4 := by rw [show T = insert d Z from rfl,card_insert_of_notMem nd,cz]
  have cc : ∀ a ∈ T, ∀ b ∈ T, UBound.dist a b Q ≤ 1 := by
    intro u hu v hv
    rcases mem_insert.mp hu with he|hz
    · subst u
      rcases mem_insert.mp hv with hvd|hz
      · subst v
        have le : UBound.dist d d Q ≤ (∅ : Pool n).card := dist_le (by simpa using Same.refl d Q)
        exact le.trans (by simp)
      rw [UBound.dist_symm]
      exact close v (zy hz) d hd
    exact close u (zy hz) v (tx hv)
  obtain ⟨x,hx,u,hu,v,hv,r,hr,uv,ur,vr,eq,eq'⟩ :=
    ulam_four_order_star Q T ct.ge (fun _ h _ g => sep _ (tx h) _ (tx g)) cc
  have onT (w) (hw : w ∈ T) : Same u w (Q.erase x) :=
    ulam_three_slot_star hx (fun e => uv (sep _ (tx hu) _ (tx hv) e))
      (fun e => ur (sep _ (tx hu) _ (tx hr) e)) (fun e => vr (sep _ (tx hv) _ (tx hr) e))
      eq eq' (cc _ hw _ hu) (cc _ hw _ hv) (cc _ hw _ hr)
  have aa := onT a (by simp [T,Z])
  refine ⟨x,hx,a,fun w hw => Same.symm ?_⟩
  have near (z) (hz : z ∈ Y) : UBound.dist w z Q ≤ 1 := by
    rw [UBound.dist_symm]; exact close _ hz _ hw
  exact ulam_three_slot_star hx (fun e => ab (sep _ (yx ha) _ (yx hb) e))
    (fun e => ac (sep _ (yx ha) _ (yx hc) e)) (fun e => bc (sep _ (yx hb) _ (yx hc) e))
    (aa.symm.trans (onT b (by simp [T,Z]))) (aa.symm.trans (onT c (by simp [T,Z])))
    (near _ ha) (near _ hb) (near _ hc)
end UTrip
open UBound UPoint Finset

theorem ulam_three_common_orders {n : ℕ} (Q : Pool n) (X Y : Fam n)
    (sep : ∀ a ∈ X, ∀ b ∈ X, Same a b Q → a = b)
    (four : 4 ≤ X.card) (yx : Y ⊆ X) (big : 3 ≤ Y.card)
    (close : ∀ a ∈ Y, ∀ b ∈ X, UBound.dist a b Q ≤ 1) :
    X.card ≤ Q.card ∧ ∃ x ∈ Q, ∃ w : Word n, ∀ a ∈ X, Same a w (Q.erase x) := by
  obtain ⟨x,hx,w,keep⟩ := UTrip.star sep four yx big close
  refine ⟨?_,x,hx,w,keep⟩
  let f (a : Word n) := tag a (Q.erase x) x
  have inj : Set.InjOn f X := by
    intro a ha b hb e
    apply sep _ ha _ hb
    have h : Same a b ((insert x (Q.erase x)).erase x) := by
      rw [insert_erase hx]
      exact (keep a ha).trans (keep b hb).symm
    have p := tag_restore (notMem_erase x Q) (mem_insert_self x _) h e
    rwa [insert_erase hx] at p
  have sub : X.image f ⊆ range Q.card := by
    apply image_subset_iff.mpr
    intro a _
    have p := tag_lt (i:=a) (notMem_erase x Q)
    rw [card_erase_add_one hx] at p
    exact mem_range.mpr p
  have p := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at p
