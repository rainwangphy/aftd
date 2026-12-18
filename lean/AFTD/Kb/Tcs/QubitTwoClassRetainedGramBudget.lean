import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRepeatedBlocksStrictCrossVariation
import AFTD.Kb.Tcs.QubitOrthogonalFamilyFromTwoClasses
import AFTD.Kb.Tcs.QubitRowDispersionAfterDiscardingObservables
import AFTD.Kb.Tcs.QubitFourByFourCrossVariations
import AFTD.Kb.Tcs.QubitDiagonalLocalMinimumTwoBlocks

/-!
# qubit_two_class_retained_gram_budget

Topic: quantum   Node: 33452d90e017

Provenance: helper lemma. OP-3544. IN-2261, testing the proposed local escape implication for the row-dispersion approach to the critical scalar compression problem motivated by arXiv:2612.14414 equation (3). Experiments 67017, 67019, 67023, 67024 and 67026.

On two classes of four times 16384 coordinates, retain the repeated cross blocks and 65530 common disjoint perfect matchings. Even after adding 5 times the dimension for five discarded observables, twice the resulting squared row Gram error budget is strictly below the dimension squared times the squared diagonal amplitude.
-/

namespace QTile
open Matrix Complex Finset QWindow QGuard QCarry QMask
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Type} [Fintype S] [DecidableEq S]

lemma leftRow (g d e : G) (i j k : K) :
    (∑ t : Sites G, conj (spread t (g,i) (d,j)) * spread t (g,i) (e,k)) =
      if d=e then (rg i j k:ℂ) else 0 := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem (g+d) (mem_univ _)]
  · by_cases h : d=e
    · subst e; simp only [spread,of_apply,if_true,vpair,rg,ofReal_sum]
    · simp [spread,h,Ne.symm h]
  · intro t _ ht; simp [spread,Ne.symm ht]

lemma rightRow (g d e : G) (i j k : K) :
    (∑ t : Sites G, conj ((spread t)ᴴ (g,i) (d,j)) * (spread t)ᴴ (g,i) (e,k)) =
      if d=e then (cg i j k:ℂ) else 0 := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem (d+g) (mem_univ _)]
  · by_cases h : d=e
    · subst e
      simp only [spread,conjTranspose_apply,Complex.star_def,conj_conj,of_apply,if_true,cg,ofReal_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_comm, vpair]
      push_cast; ring
    · simp [spread,h,Ne.symm h]
  · intro t _ ht; simp [spread,Ne.symm ht]

def good (L : Links S (Sites G)) : Sites G ⊕ S → Full G :=
  Sum.elim (fun t => bridge (spread t)) (masks L)

lemma plain (L : Links S (Sites G)) (t : Sites G ⊕ S) : del (good L t) = good L t := by
  have zero (i) : good L t i i=0 := by
    cases t <;> cases i <;> simp [good,masks,twin,bridge,fixed]
  ext i j; by_cases h : i=j <;> simp [del,h,zero]

def err (L : Links S (Sites G)) (i : Both G) : Full G :=
  1 - (Matrix.single i i (1:ℂ) + cov (good L) i)
def mErr (L : Links S (Sites G)) (i j k : Sites G) : ℂ :=
    (if j=k then 1 else 0) - ((if i=j ∧ i=k then 1 else 0) +
        ∑ t, conj (matchM L t i j) * matchM L t i k)
def gErr (G : Type) [DecidableEq G] (F : K → K → K → ℝ) (i : K) (j k : Sites G) : ℂ :=
    (if j=k then 1 else 0) - (if j.1=k.1 then ↑(F i j.2 k.2) else 0)

lemma gl (F : K → K → K → ℝ) (i : K) :
    (∑ j, ∑ k, normSq (gErr G F i j k)) = Fintype.card G * loss F i := by
  simp only [Fintype.sum_prod_type,gErr,Prod.mk.injEq]
  have f (g : G) (j : K) :
      (∑ d : G, ∑ k : K, normSq ((if g=d ∧ j=k then (1:ℂ) else 0) -
        if g=d then (↑(F i j k):ℂ) else 0)) =
      ∑ k, ((if j=k then 1 else 0)-F i j k)^2 := by
    rw [sum_eq_single_of_mem g (mem_univ _)]
    · refine sum_congr rfl fun k _ => ?_
      by_cases h : j=k <;> simp [h,Complex.normSq_apply] <;> ring
    · intro d _ h; simp [Ne.symm h]
  simp_rw [f]
  simp [loss]

lemma errL (L : Links S (Sites G)) (x : Sites G) :
    err L (.inl x) = twin (Matrix.of (mErr L x)) (Matrix.of (gErr G rg x.2)) := by
  rcases x with ⟨g,i⟩
  ext (⟨d,j⟩|⟨d,j⟩) (⟨e,k⟩|⟨e,k⟩) <;>
    simp only [err,Matrix.sub_apply,Matrix.add_apply,cov_apply,plain] <;>
    simp only [Matrix.one_apply,Matrix.single_apply,
      Fintype.sum_sum_type,good,Sum.elim_inl,Sum.elim_inr,masks,twin,bridge,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply, map_zero,mul_zero,
      zero_mul,sum_const_zero,add_zero,zero_add,Sum.inl.injEq, Sum.inr.injEq,reduceCtorEq,false_and,
      and_false,if_false,sub_zero,mErr,of_apply,gErr,leftRow]

lemma errR (L : Links S (Sites G)) (x : Sites G) :
    err L (.inr x) = twin (Matrix.of (gErr G cg x.2)) (Matrix.of (mErr L x)) := by
  rcases x with ⟨g,i⟩
  ext (⟨d,j⟩|⟨d,j⟩) (⟨e,k⟩|⟨e,k⟩) <;>
    simp only [err,Matrix.sub_apply,Matrix.add_apply,cov_apply,plain] <;>
    simp only [Matrix.one_apply,Matrix.single_apply,
      Fintype.sum_sum_type,good,Sum.elim_inl,Sum.elim_inr,masks,twin,bridge,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply, map_zero,mul_zero,
      zero_mul,sum_const_zero,add_zero,zero_add,Sum.inl.injEq, Sum.inr.injEq,reduceCtorEq,false_and,
      and_false,if_false,sub_zero,mErr,of_apply,gErr,rightRow]

lemma bound (L : Links S (Sites G)) (hc : Fintype.card G=16384) (hs : Fintype.card S=65530) :
    2 * (deviation (good L) + 5*131072) < 131072 * (131072 * a^2) := by
  have tr (A B : Block G) :
      (∑ j, ∑ k, normSq (twin A B j k)) =
        (∑ j, ∑ k, normSq (A j k)) + ∑ j, ∑ k, normSq (B j k) := by
    simp [twin,Fintype.sum_sum_type]
  have mg (x : Sites G) : (∑ j, ∑ k, normSq (mErr L x j k)) = 5 := by
    unfold mErr
    rw [gap]
    norm_num [Sites,hc,hs]
  have ts (F : K → K → K → ℝ) :
      (∑ x : Sites G, (Fintype.card G:ℝ) * loss F x.2) =
        16384^2 * ∑ i, loss F i := by
    simp [Fintype.sum_prod_type,← mul_sum,hc]
    ring
  change 2*((∑ i, ∑ j, ∑ k, normSq (err L i j k)) + 5*131072) < _
  rw [Fintype.sum_sum_type]
  simp only [errL,errR,tr,of_apply,mg,gl,sum_add_distrib,ts,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Sites G) = 65536 by simp [Sites,hc]]
  unfold a
  rw [mul_pow,bs]
  push_cast
  linarith only [budget]
end
end QTile

theorem qubit_two_class_retained_gram_budget {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Type} [Fintype S] [DecidableEq S]
    (L : QMask.Links S (QTile.Sites G)) (hc : Fintype.card G=16384) (hs : Fintype.card S=65530) :
    2 * (QCarry.deviation (QTile.good L) + 5*131072) < 131072 * (131072 * QTile.a^2) := by exact QTile.bound L hc hs
