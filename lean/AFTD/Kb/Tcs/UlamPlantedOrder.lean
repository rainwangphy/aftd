import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamRareDisagreement
import AFTD.Kb.Tcs.UlamHeadProjection
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamSupportProjection
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_planted_order

Topic: combinatorics   Node: 304ccbf7f3f3

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

For 3 ≤ t ≤ n let i be the first position and A a nonempty set of at most n/2 letters. Suppose n ≥ 2(4(t−1)^4+8). There is a subset F of words starting in A excluding at most (n−1)! of them with UShadow.Planted t F. Thus F contains a full cylinder on at least half the letters, all F meet the prescribed order on t of those labels, and no contained full cylinder uses fewer labels.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
namespace UShadow
variable {n t : ℕ}

def Planted (t : ℕ) (F : Fam n) : Prop :=
  ∃ (C : Pool n) (p : Word n), n ≤ 2*C.card ∧ cylinder p (univ \ C) ⊆ F ∧
    (∀ w ∈ F, UPeel.meet p w C t) ∧
    ∀ (D : Pool n) (v : Word n), cylinder v (univ \ D) ⊆ F → C.card ≤ D.card

lemma need (i : Fin n) (first : i.val = 0) (A : Pool n) (an : A.card < n)
    (D : Pool n) (v : Word n) (sub : cylinder v (univ \ D) ⊆ starts i A) :
    n-A.card+1 ≤ D.card := by
  classical
  by_contra! small
  let B := univ \ A
  have bc : B.card = n-A.card := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  let f (x : Fin n) := if x ∈ D then pos v x + 1 else if x ∈ B then 0 else n+1
  obtain ⟨w,hw⟩ := UChart.realizing f
  have co : Same w v D := by
    intro x hx y hy
    have lt (a) (ha : a ∈ D) (b) (hb : b ∈ D) (l : pos v a < pos v b) :
        pos w a < pos w b := hw _ _ (by simpa only [f,if_pos ha,if_pos hb] using
          (Nat.add_lt_add_right l 1))
    refine ⟨fun h => ?_,lt x hx y hy⟩
    rcases lt_trichotomy (pos v x) (pos v y) with l|e|l
    · exact l
    · exact (h.ne (congrArg (pos w) (pos_inj v e))).elim
    exact (h.asymm (lt _ hy _ hx l)).elim
  have wa : w i ∈ A := mem_starts.mp (sub (mem_cylinder.mpr (by simpa using co)))
  have wb : w i ∉ B := fun h => (mem_sdiff.mp h).2 wa
  have low (x) : f (w i) ≤ f x := by
    by_contra! lt
    have less := hw x (w i) lt
    rw [pos, pos,Equiv.symm_apply_apply,first] at less
    omega
  have bd : B ⊆ D := by
    intro x hx
    by_contra nd
    have := low x
    simp only [f,if_neg nd,if_pos hx,if_neg wb] at this
    split at this <;> omega
  have eq : B = D := eq_of_subset_of_card_le bd (by omega)
  have nd : w i ∉ D := eq ▸ wb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  have := low x
  simp only [f,if_neg nd,if_pos (bd hx),if_neg wb] at this
  have less : pos v x < n := (v.symm x).isLt
  omega
end UShadow

theorem ulam_planted_order {n t : ℕ} (ht : 3 ≤ t) (tn : t ≤ n)
    (i : Fin n) (first : i.val = 0) (A : Pool n) (na : 0 < A.card)
    (small : 2*A.card ≤ n) (large : 2*(4*(t-1)^4+8) ≤ n) :
    ∃ F : Fam n, F ⊆ starts i A ∧ (starts i A).card ≤ F.card + (n-1).factorial ∧
      Planted t F := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp na
  let p : Word n := Equiv.swap i x
  let C := insert x (univ \ A)
  have sz : C.card = n - A.card + 1 := by
    unfold C
    rw [card_insert_of_notMem (by simp [hx]),card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
  let F := (starts i A).filter fun w => UPeel.meet p w C t
  have loss : (starts i A).card ≤ F.card + (n-1).factorial := by
    have b := ulam_rare_disagreement ht C (by omega) (by omega) p (starts i A \ F) (by
      intro a ha ac
      obtain ⟨h,nf⟩ := mem_sdiff.mp ha
      exact nf (mem_filter.mpr ⟨h,ac⟩))
    rw [← scale i] at b
    have less := Nat.le_of_mul_le_mul_left b (show 0 < n by omega)
    have eq := card_sdiff_add_card_eq_card (show F ⊆ starts i A from filter_subset _ _)
    omega
  refine ⟨F,filter_subset _ _,loss,C,p,by omega,?_,fun _ h => (mem_filter.mp h).2,?_⟩
  · intro w hw
    have same : Same w p C := by simpa using mem_cylinder.mp hw
    refine mem_filter.mpr ⟨mem_starts.mpr ?_, C,Subset.rfl,by have : t - 1 ≤ (t-1)^4 := Nat.le_self_pow (by decide) _; omega,same.symm⟩
    by_contra h
    have wi : w i ∈ C := mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    have zero : pos p x = 0 := by simp [p,pos,first,Equiv.symm_swap]
    have lt : pos p x < pos p (w i) := by
      have ne : pos p x ≠ pos p (w i) := fun e => h ((pos_inj p e) ▸ hx)
      omega
    have z := (same x (mem_insert_self _ _) _ wi).mpr lt
    rw [pos, pos,Equiv.symm_apply_apply,first] at z
    omega
  intro D v incl
  rw [sz]
  exact UShadow.need i first A (by omega) D v (incl.trans (filter_subset _ _))
