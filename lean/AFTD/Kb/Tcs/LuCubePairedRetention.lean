import AFTD.Prelude
import AFTD.Kb.Tcs.LuCubePairedWindows
import AFTD.Kb.Tcs.LuCubeRobustLifts
import AFTD.Kb.Tcs.LuRoughRootWindowVariance
import AFTD.Kb.Tcs.LuPrimeSplitDiscrepancy
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# lu_cube_paired_retention

Topic: graphs   Node: f4c49748d423

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Controlling loss of the last compatible local choices at successive paired tests over a fixed field. Experiments 62948 and 62949.

Let q≥5, n,r natural and K a field element. Use a finite set T of monic irreducibles each with two solutions modulo it for H(n,K), P=∏T of degree d≥r, q^deg p≥4d for each p in T. Take R nonzero coprime to P and positive j≥2d. For a degree-j monic prime Q choose any solution V mod RQ. Set h=deg(PRQ), choose B nonzero, e natural with deg B+1=e+2h and C of degree <h. Among reduced roots Y mod PRQ agreeing with V mod RQ count those passing the first i splits simultaneously for X^e Y(X²) and X^e(C−Y)(X²) at B. Let S be the primes Q where for some such choices and i<r this count is positive and at most half survive the next paired test. Then j |S| (q−2)^r 2^|T| ≤ 1152 q^(j−d+2r) ∏_{p∈T}(q^deg p+1).
-/

set_option maxHeartbeats 1200000

namespace LUCube
open Polynomial Finset Classical LUCount LUPoly LUWindow LUCover
noncomputable section
variable {F : Type} [Field F] [Fintype F] {P A B : F[X]} {n r : ℕ} {K : F}

open LUGap
def survivors (n : ℕ) (K : F) (P M V B C : F[X]) (e i : ℕ) :=
  ((localRoots n K P M V).filter fun Y => both B C e i Y).card

lemma measured {M V C : F[X]} {i e : ℕ} (p0 : P≠0) (m0 : M≠0)
    {A : Finset (Fin r → F)}
    (ha : describes (M.natDegree+P.natDegree) A (both B C e i)) :
    ((localRoots n K P M V).filter fun Y =>
      headVec (M.natDegree+P.natDegree) r Y ∈ A).card =
      survivors n K P M V B C e i := by
  unfold survivors
  apply congrArg Finset.card
  apply filter_congr
  intro Y hY
  have y := ((mem_sol (mul_ne_zero p0 m0)).mp (mem_filter.mp hY).1).1
  rw [degree_eq_natDegree (mul_ne_zero p0 m0),natDegree_mul p0 m0,add_comm] at y
  exact (ha Y y).symm

lemma keep {M V C : F[X]} {i e : ℕ} (p0 : P≠0) (m0 : M≠0) (hq : 5≤Nat.card F)
    (u : LUCube.uniform n r ((Nat.card F-2)^r) K P M)
    (hv : M ∣ H n K V) (b0 : B≠0) (hb : B.natDegree+1=e+2*(M.natDegree+P.natDegree))
    (hc : C.degree < ↑(M.natDegree+P.natDegree)) (hi : i<r) (hr : r ≤ P.natDegree) :
    0 < survivors n K P M V B C e i →
      survivors n K P M V B C e i < 2*survivors n K P M V B C e (i+1) := by
  intro pos
  obtain ⟨S,T,s,t,hs,ht,z⟩ := lu_cube_paired_windows hq b0 hb hc hi (hr.trans (Nat.le_add_left ..))
  have a := (u V hv S hs).2
  have b := (u V hv T ht).1
  rw [measured p0 m0 s] at a
  rw [measured p0 m0 t] at b
  have d := Nat.mul_le_mul_right (solutions n K P).card z
  have v : 0 < Nat.card F^r := pow_pos (by omega) _
  refine lt_of_mul_lt_mul_left ?_ (show (0:ℕ) ≤ 12*Nat.card F^r by omega)
  have y : 0 < 12*Nat.card F^r*survivors n K P M V B C e i := by positivity
  linarith only [a,b,d,y]

end
end LUCube

open Polynomial Finset Classical LUCount LUPoly LUMark LUCube in
theorem lu_cube_paired_retention {F : Type} [Field F] [Fintype F] {n j r : ℕ} {K : F}
    (T : Finset F[X]) (hs : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2)
    (hq : 5 ≤ Nat.card F) (hj : 0<j) (R : F[X])
    (hR : R ≠ 0) (cp : IsCoprime (∏ p ∈ T, p) R)
    (hr : r ≤ (∏ p ∈ T, p).natDegree) (sp : 2*(∏ p ∈ T, p).natDegree ≤ j)
    (light : ∀ p ∈ T, 4*(∏ p ∈ T, p).natDegree ≤ Nat.card F^p.natDegree) :
    let P := ∏ p ∈ T, p
    let S := (primes F j).filter fun Q =>
      ∃ V B C : F[X], ∃ e i : ℕ, R*Q ∣ H n K V ∧ B ≠ 0 ∧
        B.natDegree+1=e+2*((R*Q).natDegree+P.natDegree) ∧
        C.degree < ↑((R*Q).natDegree+P.natDegree) ∧ i<r ∧
        0 < survivors n K P (R*Q) V B C e i ∧
        2*survivors n K P (R*Q) V B C e (i+1) ≤ survivors n K P (R*Q) V B C e i
    j * S.card * (Nat.card F-2)^r * 2^T.card ≤
      1152 * Nat.card F^(j-P.natDegree+2*r) * ∏ p ∈ T, (Nat.card F^p.natDegree+1) := by
  intro P S
  have p0 : P≠0 := (monic_prod_of_monic T id (fun p h => (hs p h).1)).ne_zero
  apply le_trans _ (lu_cube_robust_lifts T hs hq hj ((Nat.card F-2)^r) R hR cp hr sp light)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro Q hQ
  obtain ⟨pr,V,B,C,e,i,hv,b0,hb,hc,hi,pos,no⟩ := mem_filter.mp hQ
  refine mem_filter.mpr ⟨pr, fun u => ?_⟩
  have m0 := mul_ne_zero hR (mem_primes.mp pr).1.ne_zero
  exact not_lt_of_ge no (LUCube.keep p0 m0 hq u hv b0 hb hc hi hr pos)
