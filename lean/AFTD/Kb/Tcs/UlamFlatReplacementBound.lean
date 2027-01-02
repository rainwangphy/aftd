import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamPeelColors

/-!
# ulam_flat_replacement_bound

Topic: combinatorics   Node: 0e84010d6eec

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

For t ≥ 2 let J be a largest anticode of diameter at most n−t and F have relative density at most |J|/n! on every event determined by the order on at most m labels. For a set C of at most m labels, suppose P is nonempty and determined by its C-order, P ⊆ H ⊆ F ∪ P and each pair across P and H shares t labels in order. Then |H| ≤ |J|.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
set_option maxHeartbeats 1200000
open Finset UBound UChoice UGapSpin UShadow

namespace UShadow
variable {n t m : ℕ}

def Move (t : ℕ) (F : Fam n) (C : Pool n) (P H : Fam n) : Prop :=
  P.Nonempty ∧ ClosedOn C P ∧ P ⊆ H ∧ H ⊆ F ∪ P ∧
    ∀ a ∈ P, ∀ b ∈ H, t ≤ ulam_lcs n a b

def Strict (t m : ℕ) (F : Fam n) : Prop :=
  ∀ C : Pool n, C.card ≤ m → ∀ P H, Move t F C P H →
    (t+1)*H.card + occupied t F < (t+1)*F.card + occupied t H

lemma Move.anti {C : Pool n} {P H F : Fam n}
    (w : Move t F C P H) : Anti P (n-t) :=
  fun a ha b hb => (show n - (n-t) ≤ t by omega).trans
    (w.2.2.2.2 _ ha _ (w.2.2.1 hb))

end UShadow

theorem ulam_flat_replacement_bound {n t m : ℕ} (ht : 2 ≤ t) (F J P H : Fam n)
    (mx : Largest t J) (flat : Flat m F J) (C : Pool n) (cm : C.card ≤ m)
    (w : Move t F C P H) : H.card ≤ J.card := by
  classical
  let G := univ.filter fun g : Word n => g ∉ P ∧ ∀ a ∈ P, UPeel.meet g a C t
  have mem (g) : g ∈ G ↔ g ∉ P ∧ ∀ a ∈ P, UPeel.meet g a C t := by simp [G]
  have dp : Disjoint P G := disjoint_left.mpr fun x h hx => ((mem x).mp hx).1 h
  have sat := w.2.1
  have closed : ClosedOn C G := by
    intro a ha b eq
    obtain ⟨ap,yes⟩ := (mem a).mp ha
    refine (mem b).mpr ⟨fun h => ap (sat b h a eq.symm),?_⟩
    intro p hp
    obtain ⟨U,uc,tu,co⟩ := yes p hp
    exact ⟨U,uc,tu,(eq.mono uc).trans co⟩
  have cover : H ⊆ P ∪ (F ∩ G) := by
    intro b hb
    by_cases bp : b ∈ P
    · exact mem_union_left _ bp
    refine mem_union_right _ (mem_inter.mpr
      ⟨(mem_union.mp (w.2.2.2.1 hb)).resolve_right bp, (mem b).mpr ⟨bp,?_⟩⟩)
    intro a ha
    obtain ⟨U,us,tu,co⟩ := UForced.restrict_order (a:=b) (b:=a) (T:=C) (S:=univ) ht (by
      intro c hc
      obtain ⟨V,vs,vt,cv⟩ := meet_iff.mpr (w.2.2.2.2 _ (sat a ha c hc) _ hb)
      exact ⟨V,vs,vt,cv.symm⟩)
    exact ⟨U,us.trans inter_subset_right,tu,co⟩
  have price := ulam_translated_replacement J P G mx dp w.anti (by
    intro a ha g hg
    obtain ⟨U,_,tu,co⟩ := ((mem g).mp hg).2 a ha
    exact meet_iff.mp ⟨U,subset_univ _,by omega,co.symm⟩)
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  refine (Nat.mul_le_mul_right _ ((card_le_card cover).trans (card_union_le _ _))).trans ?_
  rw [add_mul]
  exact (Nat.add_le_add_left (flat C cm G closed) _).trans price
