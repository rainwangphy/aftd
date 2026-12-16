import AFTD.Prelude
import AFTD.Kb.Tcs.LuCubeFullCollisions
import AFTD.Kb.Tcs.LuRoughRootWindowVariance
import AFTD.Kb.Tcs.LuCollisionCover
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.V

/-!
# lu_cube_window_variance

Topic: graphs   Node: 7907cd5eee4a

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Controlling loss of the last compatible local choices at successive paired tests over a fixed field. Experiments 62948 and 62949.

For a finite field of size q, natural n, scalar K and a finite set T of monic primes with two reduced solutions of H(n,K) at each, take P=∏T of degree d and W the set of reduced solutions modulo P. For each polynomial U of degree below d let N(U,b) count B in W whose reduction of UB modulo P has prescribed top r slots b, where r≤d. The sum over all U and all b of (q^r N(U,b)−|W|)^2 is at most q^(2r) |W| ∏_{p∈T}(q^deg p+1). This allows r larger than every individual prime degree.
-/

set_option maxHeartbeats 1200000

namespace LUCube
open Polynomial Finset Classical LUCount LUPoly LUWindow LUCover
noncomputable section
variable {F : Type} [Field F] [Fintype F] {P A B : F[X]} {n r : ℕ} {K : F}

lemma collision (p0 : P ≠ 0) (A B : F[X]) (r : ℕ) :
    ((small F P.natDegree).filter fun U => LUCover.hash P r A U=LUCover.hash P r B U).card ≤
      Nat.card F^(P.natDegree-r) +
      ((small F P.natDegree).filter fun U => P ∣ U*(A-B)).card := by
  let D := GCDMonoid.gcd (A-B) P
  let R := P/D
  have d0 : D ≠ 0 := gcd_ne_zero_of_right p0
  have hp : P=D*R := (EuclideanDomain.mul_div_cancel' d0 (gcd_dvd_right (A-B) P)).symm
  have hw : A-B=D*((A-B)/D) := (EuclideanDomain.mul_div_cancel' d0 (gcd_dvd_left (A-B) P)).symm
  have hc : IsCoprime ((A-B)/D) R := isCoprime_div_gcd_div_gcd p0
  have r0 : R ≠ 0 := fun z => p0 (by simp [hp,z])
  have e : P.natDegree=D.natDegree+R.natDegree := by rw [hp,natDegree_mul d0 r0]
  by_cases rr : r ≤ R.natDegree
  · apply le_trans _ (Nat.le_add_right _ _)
    have sz : (small F (R.natDegree-r) ×ˢ small F D.natDegree).card =
        Nat.card F ^ (P.natDegree-r) := by
      rw [card_product,small_card,small_card,←pow_add]
      congr 1
      omega
    rw [←sz]
    apply card_le_card_of_injOn (fun U => (((U*(A-B))%P)/D,U/R))
    · intro U hu
      obtain ⟨hm,hh⟩ := mem_filter.mp hu
      refine mem_product.mpr ⟨mem_small.mpr (div_lt d0 ?_),mem_small.mpr (div_lt r0 ?_)⟩
      · have l (X : F[X]) : (X%P).degree < ↑P.natDegree := by
          rw [←degree_eq_natDegree p0]
          exact degree_mod_lt _ p0
        have w := head_diff (l (U*A)) (l (U*B)) hh
        rw [mul_sub,Polynomial.sub_mod,show D.natDegree+(R.natDegree-r)=P.natDegree-r by omega]
        exact w
      · rw [←Nat.add_comm,←e]
        exact mem_small.mp hm
    · intro U _ V _ eq
      exact gcd_inj hp hw hc p0 (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · apply le_trans _ (Nat.le_add_left _ _)
    apply card_le_card
    intro U hu
    obtain ⟨hm,hh⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨hm,?_⟩
    have l (X : F[X]) : (X%P).degree < ↑P.natDegree := by
      rw [←degree_eq_natDegree p0]
      exact degree_mod_lt _ p0
    have w := head_diff (l (U*A)) (l (U*B)) hh
    rw [←Polynomial.sub_mod,←mul_sub] at w
    apply EuclideanDomain.mod_eq_zero.mp
    by_contra nz
    have v := (show D ∣ P from ⟨R,hp⟩).trans (LUPoly.rem (U*(A-B)) P)
    have dv : D ∣ U*(A-B)%P :=
      (dvd_sub_right ((show D ∣ A-B from ⟨_,hw⟩).trans (dvd_mul_left _ U))).mp v
    rw [←natDegree_lt_iff_degree_lt nz] at w
    have := natDegree_le_of_dvd dv nz
    omega


lemma row (p0 : P ≠ 0) (A : F[X]) (r n : ℕ) (K : F) :
    let W := solutions n K P
    let S := small F P.natDegree
    (∑ U ∈ S, ∑ B ∈ W, if LUCover.hash P r B U = LUCover.hash P r A U then 1 else (0:ℕ)) ≤
      W.card * Nat.card F^(P.natDegree-r) + (full n K P A).card := by
  intro W S
  rw [sum_comm]
  have h := sum_le_sum (s:=W) (fun B _ => collision p0 B A r)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  have e : (full n K P A).card =
      ∑ B ∈ W, (S.filter fun U => P ∣ U*(B-A)).card := by
    have h : (full n K P A).card = ∑ z ∈ full n K P A, 1 := by simp
    rw [h,full,sum_filter,Finset.sum_product]
    simp only [W,S,sum_boole,Nat.cast_id]
  rw [e]
  simpa only [sum_boole,Nat.cast_id] using h

lemma total {C : ℕ} (p0 : P ≠ 0) (r n : ℕ) (K : F)
    (size : ∀ A ∈ solutions n K P, (full n K P A).card ≤ C) :
    let W := solutions n K P
    let S := small F P.natDegree
    (∑ U ∈ S, energy W (fun B => LUCover.hash P r B U)) ≤
      W.card * (W.card * Nat.card F^(P.natDegree-r) + C) := by
  intro W S
  unfold energy
  rw [sum_comm]
  have h := sum_le_sum (s:=W) (fun A h => (row p0 A r n K).trans (Nat.add_le_add_left (size A h) _))
  rw [sum_const,smul_eq_mul] at h
  apply le_trans _ h
  apply sum_le_sum
  intro A ha
  apply sum_le_sum
  intro U hu
  apply sum_le_sum
  intro B hb
  by_cases e : LUCover.hash P r B U = LUCover.hash P r A U <;> simp only [e,if_true,if_false,le_refl]

end
end LUCube

open Polynomial Finset Classical LUCount LUPoly LUCube LUWindow in
theorem lu_cube_window_variance {F : Type} [Field F] [Fintype F] {n r : ℕ} {K : F}
    (T : Finset F[X]) (hs : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2)
    (hr : r ≤ (∏ p ∈ T, p).natDegree) :
    let P := ∏ p ∈ T, p
    let W := solutions n K P
    (∑ U ∈ small F P.natDegree, variance W (fun B => LUCover.hash P r B U)) ≤
      (Nat.card F:ℝ)^(2*r) * W.card * ∏ p ∈ T, ((Nat.card F:ℝ)^p.natDegree + 1) := by
  intro P W
  have p0 : P ≠ 0 := (monic_prod_of_monic T id (fun p h => (hs p h).1)).ne_zero
  let C := ∏ p ∈ T, ((Nat.card F:ℝ)^p.natDegree + 1)
  let S := small F P.natDegree
  have a : (∑ U ∈ S, (LUCover.energy W (fun B => LUCover.hash P r B U):ℝ)) ≤
      (W.card:ℝ) * (W.card * (Nat.card F:ℝ)^(P.natDegree-r) + C) := by
    unfold C
    exact_mod_cast LUCube.total p0 r n K (fun _ h => lu_cube_full_collisions T hs h)
  simp_rw [exact_energy]
  rw [←mul_sum,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,small_card,
    Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card,Nat.cast_pow,Nat.cast_pow]
  have e : (Nat.card F:ℝ)^P.natDegree =
      (Nat.card F:ℝ)^r * (Nat.card F:ℝ)^(P.natDegree-r) := by
    rw [←pow_add,Nat.add_sub_of_le hr]
  rw [e,mul_comm 2 r,pow_mul]
  have z := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ (Nat.card F:ℝ)^r by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub z (le_refl _)) (by positivity)) ?_
  unfold C
  ring_nf
  exact le_rfl
