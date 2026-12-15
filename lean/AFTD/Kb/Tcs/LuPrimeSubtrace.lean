import AFTD.Prelude
import AFTD.Kb.Tcs.LuEvenTraceChoice
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_prime_subtrace

Topic: graphs   Node: 6a34e8e6434e

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Coupled trace and Hankel tests on the prime part of a denominator.

The second Newton identity for an element of full degree j≥2 over a finite field. Its squared element has trace equal to the square of the next-to-leading coefficient of its minimal polynomial minus twice the following coefficient.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace LUSecond
open Polynomial Finset Classical
lemma sumsq {E : Type} [Field E] {ι : Type} (f : ι → E) (s : Finset ι)
    (hs : 2 ≤ s.card) :
    let P : E[X] := ∏ i ∈ s, (X - C (f i))
    ∑ i ∈ s, (f i)^2 = (P.coeff (s.card-1))^2-2*P.coeff (s.card-2) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hs ⊢
    rw [sum_insert hi,prod_insert hi]
    by_cases sm : s.card=1
    · obtain ⟨u,rfl⟩ := card_eq_one.mp sm
      simp [sub_mul,mul_sub]
      ring
    have h := ih (by omega)
    let P : E[X] := ∏ t ∈ s, (X-C (f t))
    have hm : P.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hd : P.natDegree=s.card := by
      unfold P
      rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C _)]
      simp
    have hp : P.coeff s.card=1 := by rw [←hd];exact hm
    have hc (r : ℕ) (hr : 0<r) :
        ((X-C (f i))*P).coeff r = P.coeff (r-1)-f i * P.coeff r := by
      rw [sub_mul,coeff_sub,coeff_C_mul]
      have e : (X*P).coeff r = P.coeff (r-1) := by
        conv_lhs => rw [show r=r-1+1 by omega,coeff_X_mul]
      rw [e]
    rw [h,Nat.add_sub_cancel,show s.card+1-2=s.card-1 by omega,
      hc _ (by omega),hp,hc _ (by omega),show s.card-1-1=s.card-2 by omega]
    unfold P
    ring
end LUSecond

open Polynomial in
theorem lu_prime_subtrace {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {x : E} {j : ℕ} (he : Module.finrank F E=j)
    (hd : (minpoly F x).natDegree=j) (hj : 2≤j) :
    Algebra.trace F E (x^2) = ((minpoly F x).coeff (j-1))^2 -
      2*(minpoly F x).coeff (j-2) := by
  classical
  let L := AlgebraicClosure F
  have hi := Algebra.IsIntegral.isIntegral (R:=F) x
  have ha : Algebra.adjoin F ({x}:Set E)=⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact top_unique fun u _ => LUCount.realize F x (hd.trans he.symm) u
  let pb := PowerBasis.ofAdjoinEqTop hi ha
  let P := (minpoly F x).map (algebraMap F L)
  have hm : P.Monic := (minpoly.monic hi).map _
  have hp : P.Splits := IsAlgClosed.splits _
  have sep : P.Separable := (separable_map _).mpr (Algebra.IsSeparable.isSeparable F x)
  have nd := nodup_roots sep
  have hc : P.roots.toFinset.card=j := by
    rw [Multiset.toFinset_card_of_nodup nd,hp.natDegree_eq_card_roots.symm]
    simp [P,hd]
  have prod : ∏ y ∈ P.roots.toFinset, (X-C y) = P := by
    rw [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hp.natDegree_eq_card_roots.symm
  apply (algebraMap F L).injective
  rw [trace_eq_sum_embeddings L,map_sub,map_pow,map_mul,map_ofNat,←coeff_map,←coeff_map]
  have hs := LUSecond.sumsq (fun y : L => y) P.roots.toFinset (by omega)
  dsimp only at hs
  rw [prod,hc] at hs
  refine Eq.trans ?_ hs
  rw [Fintype.sum_equiv (pb.liftEquiv' (B:=L)) _ (fun y => (y.val:L)^2) ?_, Finset.sum_mem_multiset _ _ (fun y : L => y^2) (fun y => rfl)]
  · rfl
  · intro σ
    rw [PowerBasis.liftEquiv'_apply_coe, map_pow]
    rfl
