import AFTD.Prelude
import AFTD.Kb.Tcs.UlamExtensionWeights
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamThreeCommonOrders
import AFTD.Kb.Tcs.UlamThreeLevelSum
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_twice_order_anticode

Topic: combinatorics   Node: ac07ac5743bc

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let t≥3 be natural and let Q be a pool of t+1 labels in Fin n. Let F be a family of words on Fin n with UBound.Anti F (n−t). Suppose (F.image (fun a => UPoint.read a Q)).card ≤ 2*t, meaning at most 2t distinct orders on Q occur. Then F.card ≤ n.descFactorial (n−t). Also if F.card = n.descFactorial (n−t), there exist x in Q and a word p on Fin n with F = UBound.cylinder p (Finset.univ ∖ Q.erase x).
-/

set_option maxHeartbeats 1200000
open UBound UPoint Finset

namespace UOrderCount

lemma slices {n t : ℕ} (ht : 3 ≤ t) (Q : Pool n)
    (size : Q.card = t+1) (F : Fam n) (ha : Anti F (n-t)) :
    ∃ (L : ℕ) (T : Fam n) (f : Word n → Word n) (w : Word n → ℕ),
      0 < L ∧ n.descFactorial (n-t) = (t+1)*L ∧
      T.card ≤ (F.image (fun a => UPoint.read a Q)).card ∧
      Set.MapsTo f ↑F ↑T ∧ (∀ a ∈ F, Same a (f a) Q) ∧
      (∀ a ∈ T, ∀ b ∈ T, Same a b Q → a = b) ∧
      (∑ a ∈ T, w a) = F.card ∧ (∀ a, w a = (F.filter fun b => f b = a).card) ∧
      (∀ a ∈ T, w a ≤ L) ∧
      (∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q → w a + w b < L) := by
  classical
  have qn : Q.card ≤ n := by simpa using card_le_univ Q
  have tn : t ≤ n := by omega
  let L := n.descFactorial (n-Q.card)
  have posL : 0 < L := Nat.descFactorial_pos.mpr (Nat.sub_le n Q.card)
  have total : n.descFactorial (n-t) = (t+1)*L := by
    rw [show n-t = (n-Q.card)+1 by omega,Nat.descFactorial_succ,show n-(n-Q.card) = t+1 by omega]
  let R := F.image fun a => UPoint.read a Q
  have chooseRow (v : List (Fin n)) (hv : v ∈ R) : ∃ a ∈ F, UPoint.read a Q = v :=
    mem_image.mp hv
  choose! r rf eq using chooseRow
  let T := R.image r
  let f (a : Word n) := r (UPoint.read a Q)
  have maps : Set.MapsTo f ↑F ↑T := fun a ha => mem_image_of_mem r (mem_image_of_mem _ ha)
  have agrees (a) (af : a ∈ F) : Same a (f a) Q :=
    same_read (eq _ (mem_image_of_mem (fun z => UPoint.read z Q) af)).symm
  have rep (a) (h : a ∈ T) : a ∈ F ∧ f a = a := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨rf v hv,congrArg r (eq v hv)⟩
  have sep (a) (h : a ∈ T) (b) (g : b ∈ T) (co : Same a b Q) : a = b :=
    (rep a h).2.symm.trans ((congrArg r (read_same co)).trans (rep b g).2)
  have small : T.card ≤ R.card := card_image_le
  let G (a : Word n) := F.filter (fun b => f b = a)
  let w (a : Word n) := (G a).card
  have sum : (∑ a ∈ T, w a) = F.card := (card_eq_sum_card_fiberwise maps).symm
  have inside (a) (b) (bg : b ∈ G a) : Same b a Q := by
    obtain ⟨bf,e⟩ := mem_filter.mp bg
    exact e ▸ agrees b bf
  have cap (a) (_at : a ∈ T) : w a ≤ L := by
    have sub : G a ⊆ cylinder a (univ \ Q) :=
      fun b bg => mem_cylinder.mpr (by simpa using inside a b bg)
    have le := card_le_card sub
    rwa [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  have pair (a) (aa : a ∈ T) (b) (bb : b ∈ T) (bad : 1 < UBound.dist a b Q) :
      w a + w b < L := by
    have e : Q.card < n := by
      have m := dist_mono a b (subset_univ Q)
      rw [dist_univ] at m
      have o := ha a (rep a aa).1 b (rep b bb).1
      omega
    have live (p) (h : p ∈ T) : (G p).Nonempty := ⟨p,mem_filter.mpr (rep p h)⟩
    have defic := ulam_cross_extension_deficit Q ht (by omega) a b (by omega) (G a) (G b)
      (live a aa) (live b bb) (inside a) (inside b) (by
        intro u hu v hv
        have cm := ha u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
        rwa [Nat.sub_sub_self tn] at cm)
    have l : 2 ≤ (t-1)^(n-Q.card) := by
      have y := pow_le_pow_right₀ (show 1 ≤ t-1 by omega) (show 1 ≤ n-Q.card by omega)
      rw [pow_one] at y
      omega
    unfold w L
    omega
  exact ⟨L,T,f,w,posL,total,small,maps,agrees,sep,sum,fun _ => rfl,cap,pair⟩
end UOrderCount

theorem ulam_twice_order_anticode {n t : ℕ} (ht : 3 ≤ t) (Q : Pool n)
    (size : Q.card = t+1) (F : Fam n) (ha : Anti F (n-t))
    (few : (F.image (fun a => UPoint.read a Q)).card ≤ 2*t) :
    F.card ≤ n.descFactorial (n-t) ∧ (F.card = n.descFactorial (n-t) →
      ∃ x ∈ Q, ∃ p : Word n, F = cylinder p (univ \ Q.erase x)) := by
  obtain ⟨L,T,f,w,posL,total,short,maps,agrees,sep,sum,_,cap,pair⟩ := UOrderCount.slices ht Q size F ha
  have small := short.trans few
  have bound := ulam_extension_weights ht posL Q size T sep small w cap pair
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
