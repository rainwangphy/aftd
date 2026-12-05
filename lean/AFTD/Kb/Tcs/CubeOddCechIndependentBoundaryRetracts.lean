import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceIndependentBoundaryRetracts
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.CubeCechCriticalFaceMissesEdge
import AFTD.Kb.Tcs.CubeSyndromeColumnsWithUniqueDirection
import AFTD.Kb.Tcs.CubeCechPropagateReservedDirectionBoundaryRetracts
import AFTD.Kb.Tcs.CubeCriticalSyndromeSeparatedBoundaryRetracts
import AFTD.Kb.Tcs.ThetaGraphMatchingFoldRetract

/-!
# cube_odd_cech_independent_boundary_retracts

Topic: combinatorics   Node: 3dc263ecae6d

Provenance: original. Related work: AFTD OP-2852, Adams, Shukla and Singh, Čech complexes of hypercube graphs, Question 7.2 (https://arxiv.org/pdf/2212.05871), Adams and Virk, Lower bounds on the homology of Vietoris–Rips complexes of hypercube graphs, §5 and Question 8.8 (https://arxiv.org/pdf/2309.06222). The retracts and explicit multiplicities here are proposed by AFTD.

For all natural numbers n, m, h with 2 ≤ h, 2^h ≤ m+1 and m ≤ n, the binary n-cube Čech face family at odd scale 2m−3 has finite_face_independent_boundary_retracts with multiplicity t = 2^(h−1) times 2^(n−m) times the binomial coefficient (n−1 choose m−1) and support size s = 2^m − 2^(m−h). More explicitly, there are t supports M_i of s vertices each and maps p_i from all binary n-words into M_i fixing M_i pointwise. Every proper subset of M_i is a face. Each p_i sends every face to a proper subset of M_i and, for every j different from i, sends the entire support M_j to a proper subset of M_i.
-/

namespace CubeBoundaryLabels
open Finset
theorem representatives {h : ℕ} (c : Fin h → ZMod 2) (hc : c ≠ 0) :
    ∃ A : Fin (2^(h-1)) → (Fin h → ZMod 2), Function.Injective A ∧
      ∀ i j, A j ≠ A i + c := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, c k ≠ 0 := by by_contra! he; exact hc (funext he)
  let S := (univ : Finset (Fin h → ZMod 2)).filter (fun a => a k = 0)
  have hS : Fintype.card ↥S = 2^(h-1) := by
    rw [Fintype.card_coe]
    simpa only [S, Fintype.piFinset_univ, card_univ, ZMod.card, Fintype.card_fin] using Fintype.card_filter_piFinset_const_eq_of_mem
      (univ : Finset (ZMod 2)) k (mem_univ (0 : ZMod 2))
  let q := (Fintype.equivFinOfCardEq hS).symm
  refine ⟨fun i => (q i).1, fun _ _ he => q.injective (Subtype.ext he), ?_⟩
  intro i j he
  have hzero t : (q t).1 k = 0 := (mem_filter.mp (q t).2).2
  have he' := congrFun he k
  change (q j).1 k = (q i).1 k + c k at he'
  exact hk (by simpa only [hzero,zero_add] using he'.symm)
end CubeBoundaryLabels
open CubeSyndromeIn1460 OddCechLower Finset

theorem cube_odd_cech_independent_boundary_retracts (n m h : ℕ) (hh : 2 ≤ h) (hc : 2 ^ h ≤ m + 1) (hn : m ≤ n) :
    finite_face_independent_boundary_retracts (cube_cech_faces n (2 * m - 3))
      (2 ^ (h - 1) * 2 ^ (n - m) * Nat.choose (n - 1) (m - 1)) (2 ^ m - 2 ^ (m - h)) := by
  classical
  have hmh : h ≤ m := by have := Nat.lt_two_pow_self (n := h); omega
  obtain ⟨cols,d,hnz,hall,huniq⟩ := cube_syndrome_columns_with_unique_direction m h hh hc
  obtain ⟨A,hA,hsep⟩ := CubeBoundaryLabels.representatives (cols d) (hnz d)
  let D i := univ \ code cols (A i)
  let f i := CubeFoldIn1460.fold (code cols (A i)) (flp d)
  apply cube_cech_propagate_reserved_direction_boundary_retracts (by omega) hn d D f
  · have hlt : 2^(m-h) < 2^(m-1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have he : 2^m = 2^(m-1)*2 := by
      calc 2^m = 2^((m-1)+1) := by congr 1; omega
           _ = _ := pow_succ _ _
    omega
  · intro i
    obtain ⟨hproper,hinto,hfix,hface⟩ := syndrome_matching_fold cols d (A i) hnz hall huniq
    refine ⟨?_,fun F hF => (cube_cech_critical_face_misses_edge m (by omega) F).mpr (hproper _ hF),
      hinto,hfix,fun F hF => hface F ((cube_cech_critical_face_misses_edge m (by omega) F).mp hF),?_,?_⟩
    · have heq : D i = univ.filter (fun x : Fin m → Fin 2 => syn cols x ≠ A i) := by
        ext x; simp [D,code]
      rw [heq]
      exact card_not_syndrome hmh cols hall _
    · intro j hj
      exact syndrome_fold_kills_other_coset cols d (A i) (A j) hnz hall huniq
        (fun he => hj (hA he)) (hsep i j)
    · intro x k hk
      by_cases hx : x ∈ code cols (A i) <;> simp [f,CubeFoldIn1460.fold,hx,flp,hk]
