import AFTD.Prelude
import AFTD.Kb.Tcs.LuRoughRootWindowVariance
import AFTD.Kb.Tcs.LuMediumSplitProduct
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuLayerGrowth

/-!
# lu_cube_full_collisions

Topic: graphs   Node: 1b6d235b9392

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Controlling loss of the last compatible local choices at successive paired tests over a fixed field. Experiments 62948 and 62949.

For any finite field of size q, natural n, scalar K and finite set T of monic irreducibles p with two reduced solutions of H(n,K) modulo p, let P be their product. Fix a reduced solution A modulo P. There are at most ∏_{p∈T}(q^deg p+1) pairs (B,U) with B a reduced solution modulo P, U of degree less than deg P, and P dividing U(B−A).
-/

set_option maxHeartbeats 1200000

namespace LUCube
open Polynomial Finset Classical LUCount LUPoly LUWindow LUCover
noncomputable section
variable {F : Type} [Field F] [Fintype F] {P A B : F[X]} {n r : ℕ} {K : F}

def full (n : ℕ) (K : F) (P A : F[X]) :=
  (solutions n K P ×ˢ small F P.natDegree).filter fun z => P ∣ z.2 * (z.1 - A)

def options (n : ℕ) (K : F) (A p : F[X]) :=
  ({A%p} ×ˢ small F p.natDegree) ∪ ((solutions n K p).erase (A%p) ×ˢ {0})

lemma options_card (p : F[X]) (hs : (solutions n K p).card = 2)
    (ha : A%p ∈ solutions n K p) :
    (options n K A p).card ≤ Nat.card F^p.natDegree + 1 := by
  refine (card_union_le ..).trans ?_
  rw [card_product,card_product,card_singleton,card_singleton,one_mul,mul_one,
    card_erase_of_mem ha,hs,small_card]

lemma options_mem {p U : F[X]} (hp : p.Monic) (hi : Irreducible p)
    (hB : p ∣ H n K B) (ht : p ∣ U * (B - A)) :
    (B%p,U%p) ∈ options n K A p := by
  have y : B%p ∈ solutions n K p :=
    (mem_sol hp.ne_zero).mpr ⟨degree_mod_lt _ hp.ne_zero,H_dvd hB (dvd_sub_comm.mp (LUPoly.rem B p))⟩
  by_cases e : B%p=A%p
  · refine mem_union.mpr (.inl (mem_product.mpr ⟨mem_singleton.mpr e,mem_small.mpr ?_⟩))
    rw [←degree_eq_natDegree hp.ne_zero]
    exact degree_mod_lt _ hp.ne_zero
  have h : p ∣ U := (hi.prime.dvd_or_dvd ht).resolve_right (fun d => e (Polynomial.mod_eq_of_dvd_sub d))
  refine mem_union.mpr (.inr (mem_product.mpr ⟨mem_erase.mpr ⟨e,y⟩,mem_singleton.mpr ?_⟩))
  exact EuclideanDomain.mod_eq_zero.mpr h

omit [Fintype F] in
lemma pair (T : Finset F[X]) (hs : ∀ p ∈ T, p.Monic ∧ Irreducible p) :
    (↑T : Set F[X]).Pairwise (Function.onFun IsCoprime id) := by
  intro p hp q hq ne
  exact (hs p hp).2.coprime_iff_not_dvd.mpr (LUPoly.sep (hs p hp) (hs q hq) ne)

end
end LUCube

open Polynomial Finset Classical LUCount LUPoly LUCube in
theorem lu_cube_full_collisions {F : Type} [Field F] [Fintype F] {n : ℕ} {K : F}
    (T : Finset F[X]) (hs : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2)
    {A : F[X]} (ha : A ∈ solutions n K (∏ p ∈ T, p)) :
    (full n K (∏ p ∈ T, p) A).card ≤ ∏ p ∈ T, (Nat.card F^p.natDegree + 1) := by
  let P := ∏ p ∈ T, p
  have hp : P.Monic := monic_prod_of_monic T id (fun p h => (hs p h).1)
  have pa (p : T) : p.val ∣ P := dvd_prod_of_mem id p.property
  have pr := LUCube.pair T (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)
  let f := fun p : T => options n K A p.val
  have cost : (Fintype.piFinset f).card ≤ ∏ p ∈ T, (Nat.card F^p.natDegree + 1) := by
    rw [Fintype.card_piFinset,←prod_attach T]
    apply prod_le_prod'
    intro p _
    apply options_card _ (hs _ p.property).2.2
    have nz := (hs _ p.property).1.ne_zero
    exact (mem_sol nz).mpr ⟨degree_mod_lt _ nz,
      H_dvd ((pa p).trans ((mem_sol hp.ne_zero).mp ha).2) (dvd_sub_comm.mp (LUPoly.rem A _))⟩
  apply le_trans _ cost
  refine card_le_card_of_injOn (fun z p => (z.1 % p.val, z.2 % p.val)) ?_ ?_
  · rintro ⟨B,U⟩ hz
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    apply Fintype.mem_piFinset.mpr
    intro p
    exact options_mem (hs _ p.property).1 (hs _ p.property).2.1
      ((pa p).trans ((mem_sol hp.ne_zero).mp (mem_product.mp h).1).2) ((pa p).trans hc)
  · rintro ⟨B,U⟩ hx ⟨C,V⟩ hy eq
    obtain ⟨hb,hu⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨hc,hv⟩ := mem_product.mp (mem_filter.mp hy).1
    have l : U.degree < P.degree := by rw [degree_eq_natDegree hp.ne_zero];exact mem_small.mp hu
    have m : V.degree < P.degree := by rw [degree_eq_natDegree hp.ne_zero];exact mem_small.mp hv
    exact Prod.ext (short_eq hp.ne_zero ((mem_sol hp.ne_zero).mp hb).1 ((mem_sol hp.ne_zero).mp hc).1
      (Finset.prod_dvd_of_coprime pr (fun p h => rem_same (congrArg Prod.fst (congrFun eq ⟨p,h⟩)))))
      (short_eq hp.ne_zero l m
        (Finset.prod_dvd_of_coprime pr (fun p h => rem_same (congrArg Prod.snd (congrFun eq ⟨p,h⟩)))))
