import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.Tcs.UlamHeadProjection
import AFTD.Kb.Tcs.UlamPeelColors

/-!
# ulam_tail_conflicts

Topic: combinatorics   Node: b2b0d09fb6ed

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

For 3 ≤ t ≤ n, let i be the first position and A a set of letters. Suppose every member of F takes i into A, and at most (n−1)! words taking i into A lie outside F. Then every anticode G ⊆ F of diameter at most n−t satisfies 2|G| ≤ |F| + (n−1)!.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
set_option maxHeartbeats 1200000
open Finset UBound UChoice UGapSpin UShadow
namespace UShadow
variable {n t : ℕ}

def back (x : Fin n) : Fin n :=
  if h : x.val = 0 then x else ⟨n-x.val,by have := x.isLt; omega⟩

lemma back_back (x : Fin n) : back (back x) = x := by
  by_cases hx : x.val = 0
  · simp [back,hx]
  have e : n - x.val ≠ 0 := by have := x.isLt; omega
  exact Fin.ext (by simp only [back,dif_neg hx,dif_neg e]; omega)

def tailPerm (n : ℕ) : Word n := ⟨back,back,back_back,back_back⟩

lemma backwards (w : Word n) (ht : 3 ≤ t) :
    ulam_lcs n w ((tailPerm n).trans w) < t := by
  by_contra! high
  obtain ⟨S,_,sc,co⟩ := meet_iff.mpr high
  have pn : 0 < n := by have := card_le_univ S; rw [Fintype.card_fin] at this; omega
  let i : Fin n := ⟨0,pn⟩
  have small : (S.erase (w i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨nx,xs⟩ := mem_erase.mp hx
    obtain ⟨ny,ys⟩ := mem_erase.mp hy
    have ne (z) (a : z ≠ w i) : (w.symm z).val ≠ 0 :=
      fun e => a ((w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext e)))
    have xne := ne x nx
    have yne := ne y ny
    have h := co x xs y ys
    change (w.symm x).val < (w.symm y).val ↔
      (back (w.symm x)).val < (back (w.symm y)).val at h
    simp only [back,dif_neg xne,dif_neg yne] at h
    exact w.symm.injective (Fin.ext (by omega))
  have := card_le_card (show S ⊆ insert (w i) (S.erase (w i)) by
    intro v hv
    by_cases hvv : v = w i
    · exact mem_insert.mpr (.inl hvv)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hvv,hv⟩)))
  have := card_insert_le (w i) (S.erase (w i))
  omega
end UShadow

theorem ulam_tail_conflicts {n t : ℕ} (ht : 3 ≤ t) (tn : t ≤ n) (i : Fin n)
    (first : i.val = 0) (A : Pool n) (F : Fam n) (sub : F ⊆ starts i A)
    (loss : (starts i A).card ≤ F.card + (n-1).factorial) :
    ∀ G ⊆ F, Anti G (n-t) → 2*G.card ≤ F.card + (n-1).factorial := by
  classical
  intro G gf ag
  let r : Word n → Word n := fun w => (tailPerm n).trans w
  have inj : Function.Injective r := by
    intro a b e
    apply Equiv.ext
    intro x
    obtain ⟨j,rfl⟩ := (tailPerm n).surjective x
    exact DFunLike.congr_fun e j
  have d : Disjoint G (G.image r) := by
    refine disjoint_left.mpr ?_
    intro w hw h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have le := ag _ ha _ hw
    rw [Nat.sub_sub_self tn] at le
    exact (backwards a ht).not_ge le
  have incl : G ∪ G.image r ⊆ starts i A := by
    refine union_subset (gf.trans sub) (image_subset_iff.mpr ?_)
    intro a ha
    have fix : tailPerm n i = i := by change back i = i; simp [back,first]
    apply mem_starts.mpr
    change a (tailPerm n i) ∈ A
    rw [fix]
    exact mem_starts.mp (sub (gf ha))
  have b := (card_le_card incl).trans loss
  rw [card_union_of_disjoint d,card_image_of_injective _ inj,← two_mul] at b
  exact b
