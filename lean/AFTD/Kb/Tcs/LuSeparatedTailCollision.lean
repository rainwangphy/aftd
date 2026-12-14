import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.G

/-!
# lu_separated_tail_collision

Topic: graphs   Node: c114e7d18862

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Prescribing the initial coefficients of compressed roots via two families of choices at split primes. See experiment 61088.

For a nonzero polynomial P over a finite field of size q, suppose P=D R with D dividing A−B, R coprime to A−B, deg R≥r. At most q^(deg P−r) multipliers U of degree below deg P make U A and U B reduced modulo P agree in their r highest slots.
-/

namespace LUCover
open Polynomial LUCount LUPoly Finset Classical
variable {F : Type} [Field F] {P D R A B U V : F[X]} {r d : ℕ}
noncomputable section

def Separate (P : F[X]) (r : ℕ) (A B : F[X]) : Prop :=
  ∃ D R : F[X], P=D*R ∧ D ∣ A-B ∧ IsCoprime (A-B) R ∧ r ≤ R.natDegree

def headVec (d r : ℕ) (U : F[X]) : Fin r → F :=
  fun i => U.coeff (d-r+i.val)

def hash (P : F[X]) (r : ℕ) (A U : F[X]) : Fin r → F :=
  headVec P.natDegree r (U*A%P)

lemma head_diff (hu : U.degree < (d:WithBot ℕ)) (hv : V.degree < (d:WithBot ℕ))
    (h : headVec d r U=headVec d r V) : (U-V).degree < ↑(d-r) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  rw [coeff_sub,sub_eq_zero]
  rcases le_or_gt d j with e|e
  · rw [(degree_lt_iff_coeff_zero _ _).mp hu j e,(degree_lt_iff_coeff_zero _ _).mp hv j e]
  let i : Fin r := ⟨j-(d-r),by omega⟩
  have l : d-r+i.val=j := by dsimp [i];omega
  simpa only [headVec,l] using congrFun h i

lemma div_lt (hr : R ≠ 0) (hu : U.degree < ↑(R.natDegree+d)) :
    (U/R).degree < ↑d := by
  by_cases z : U/R=0
  · rw [z,degree_zero];exact WithBot.bot_lt_coe _
  have h : (R*(U/R)).degree < ↑(R.natDegree+d) := by
    have e : R*(U/R)=U-U%R := (eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod U R))
    have t := degree_mod_lt U hr
    rw [degree_eq_natDegree hr] at t
    rw [e]
    exact (degree_sub_le ..).trans_lt (max_lt hu (t.trans_le (by exact_mod_cast Nat.le_add_right ..)))
  rw [←natDegree_lt_iff_degree_lt (mul_ne_zero hr z),natDegree_mul hr z] at h
  rw [←natDegree_lt_iff_degree_lt z]
  omega

lemma separate_inj (hp : P=D*R) (hd : D ∣ A-B) (hc : IsCoprime (A-B) R)
    (p0 : P ≠ 0)
    (e : ((U*(A-B))%P)/D=((V*(A-B))%P)/D) (h : U/R=V/R) : U=V := by
  have d0 : D ≠ 0 := fun z => p0 (by simp [hp,z])
  have r0 : R ≠ 0 := fun z => p0 (by simp [hp,z])
  have dv (Z : F[X]) : D ∣ (Z*(A-B))%P := by
    have v := (show D ∣ P from ⟨R,hp⟩).trans (LUPoly.rem (Z*(A-B)) P)
    exact (dvd_sub_right (hd.trans (dvd_mul_left _ Z))).mp v
  have eq := congrArg (D*·) e
  rw [EuclideanDomain.mul_div_cancel' d0 (dv U),EuclideanDomain.mul_div_cancel' d0 (dv V)] at eq
  have f : P ∣ (U-V)*(A-B) := by
    have t := dvd_sub (LUPoly.rem (U*(A-B)) P) (LUPoly.rem (V*(A-B)) P)
    rw [eq,sub_sub_sub_cancel_right,←sub_mul] at t
    exact t
  have g := hc.symm.dvd_of_dvd_mul_right ((show R ∣ P by rw [hp]; exact dvd_mul_left ..).trans f)
  have t := Polynomial.mod_eq_of_dvd_sub g
  exact (EuclideanDomain.div_add_mod U R).symm.trans
    (by rw [h,t];exact EuclideanDomain.div_add_mod _ _)

end
end LUCover

open Polynomial LUCount LUPoly Finset LUCover Classical in
theorem lu_separated_tail_collision {F : Type} [Field F] [Finite F]
    {P A B : F[X]} {r : ℕ} (p0 : P ≠ 0) (hs : Separate P r A B) :
    ((small F P.natDegree).filter fun U => LUCover.hash P r A U = LUCover.hash P r B U).card
      ≤ Nat.card F ^ (P.natDegree-r) := by
  obtain ⟨D,R,hp,hd,hc,hr⟩ := hs
  have d0 : D ≠ 0 := fun z => p0 (by simp [hp,z])
  have r0 : R ≠ 0 := fun z => p0 (by simp [hp,z])
  have e : P.natDegree=D.natDegree+R.natDegree := by rw [hp,natDegree_mul d0 r0]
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
    exact separate_inj hp hd hc p0 (congrArg Prod.fst eq) (congrArg Prod.snd eq)
