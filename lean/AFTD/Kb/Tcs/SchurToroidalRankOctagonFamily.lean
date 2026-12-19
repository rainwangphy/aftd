import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalFiniteFrames
import AFTD.Kb.Tcs.SchurToroidalPolygonExtension
import AFTD.Kb.Tcs.SchurToroidalOctagonTests
import AFTD.Kb.Tcs.IsToroidal
import AFTD.Kb.Tcs.ToroidalRank
import AFTD.Kb.Tcs.SchurToroidalFrameInterval
import AFTD.Kb.Tcs.F

/-!
# schur_toroidal_rank_octagon_family

Topic: quantum   Node: 650349132855

Provenance: original. Related work: OP-3980, proposed here. Compare arXiv:2003.14405, §5 for Schur channels and https://mathdiscoveries.org/results/schur-mixed-unitary-rank-odd-prime for the odd-prime construction. The proposed universal upper bound is AFTD’s own conjecture.

For any natural numbers r, n and d with r ≥ 2, n ≥ 2r−1−⌊(r−1)/9⌋ and r ≤ d ≤ (r−1)²+1+⌊(r−1)/9⌋, there exists an n by n complex positive semidefinite matrix C with all diagonal entries equal to one such that C is toroidal, its ordinary rank is r and its toroidal rank is exactly d. Here a toroidal matrix is one that can be written as a convex combination of finitely many outer products u u† of complex vectors with every coordinate of modulus one, using strictly positive real weights summing to one. Its toroidal rank is the least number of terms in such a representation.
-/

open scoped ComplexOrder
set_option maxHeartbeats 2200000

namespace SC2303

theorem iterate (r q : ℕ) (hq : 9*q < r) :
    ∃ I K J : Type, Finite I ∧ Finite K ∧ Finite J ∧
    Nat.card I = r ∧ Nat.card K + 1 + q = r ∧
    Nat.card J = (r-1)^2 + 1 + q ∧ ∃ F : Frame I K J, F.Valid := by
  induction q generalizing r with
  | zero =>
    simp only [Nat.add_zero]
    exact schur_toroidal_finite_frames r (by omega)
  | succ q ih =>
    obtain ⟨I,K,J,fi,fk,fj,hi,hk,hj,F,hF⟩ := ih (r-9) (by omega)
    let := Fintype.ofFinite I
    let := Fintype.ofFinite K
    let := Fintype.ofFinite J
    obtain ⟨P⟩ := schur_toroidal_octagon_tests
    have edge : Nat.card (Edge Oct.Idx) = 56 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    have e : Nat.card Oct.Idx = 8 := by simp [Oct.Idx]
    have op : Nat.card (Option Oct.Idx) = 9 := by simp [Oct.Idx]
    refine ⟨I ⊕ Option Oct.Idx,K ⊕ Oct.Idx,Entries I J Oct.Idx,
      inferInstance,inferInstance,inferInstance,?_,?_,?_,P.grow F,schur_toroidal_polygon_extension P F hF⟩
    · rw [Nat.card_sum,hi,op]; omega
    · rw [Nat.card_sum,e]; omega
    · simp only [Entries,Nat.card_sum,Nat.card_prod,hj,hi,op,e,edge]
      rw [show r-1 = r-9-1+9 by omega]
      have l : r-9 = r-9-1+1 := by omega
      generalize r-9-1 = t at l ⊢
      rw [l]
      ring

end SC2303

theorem schur_toroidal_rank_octagon_family (r n d : ℕ) (hr : 2 ≤ r)
    (hn : 2*r-1-(r-1)/9 ≤ n) (hd : r ≤ d) (hu : d ≤ (r-1)^2 + 1 + (r-1)/9) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, (C.PosSemidef ∧ ∀ i,C i i = 1) ∧
      is_toroidal C ∧ C.rank = r ∧ toroidal_rank C = d := by
  obtain ⟨I,K,J,fi,fk,fj,hi,hk,hj,F,hF⟩ := SC2303.iterate r ((r-1)/9) (by omega)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite K
  let := Fintype.ofFinite J
  simp only [Nat.card_eq_fintype_card] at hi hk hj
  obtain ⟨C,ps,t,rank,cost⟩ := schur_toroidal_frame_interval F hF n d (by omega) (by omega) (by omega)
  exact ⟨C,ps,t,rank.trans hi,cost⟩
