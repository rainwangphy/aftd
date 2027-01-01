import AFTD.Prelude
import AFTD.Kb.Tcs.MaxCompatiblePermSetCard
import AFTD.Kb.Tcs.PathAdjMatrix
import AFTD.Kb.Tcs.IsCompatiblePermSet
import AFTD.Kb.Tcs.AreCompatiblePermutations

/-!
# compatible_even_family_lift

Topic: combinatorics   Node: 9fd4fbcdb2fa

Provenance: helper lemma. OP-4854, IN-3777. arXiv:2611.40762 Proposition 5.1 and Corollary 5.2, appending the new vertex at the same end of each path.

Given L permutations in positive even dimension n whose path adjacency sums for i<j have full binary rank, the maximum size of a compatible family is at least L in both dimensions n and n+1.
-/

namespace CP

private def appendLast {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr π)).trans finSuccEquivLast.symm

private theorem appendedSymm {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (appendLast π).symm i.castSucc = (π.symm i).castSucc := by
  change finSuccEquivLast.symm ((Equiv.optionCongr π).symm (finSuccEquivLast i.castSucc)) = _
  rw [finSuccEquivLast_castSucc]
  exact finSuccEquivLast_symm_some (π.symm i)

private theorem pathAlternating {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    dotProduct x ((path_adj_matrix π).mulVec x) = 0 := by
  let U : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of fun i j => if (π.symm i).val + 1 = (π.symm j).val then 1 else 0
  have splitPath : path_adj_matrix π = U + U.transpose := by
    ext i j
    simp only [path_adj_matrix, U, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : (π.symm i).val + 1 = (π.symm j).val
    · have h' : (π.symm j).val + 1 ≠ (π.symm i).val := by omega
      simp [h, h']
    · simp [h]
  rw [splitPath, Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec,
    CharTwo.add_self_eq_zero]

private theorem fullOnto {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : A.rank = n) : Function.Surjective A.mulVec := by
  have top : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    exact h
  rw [← Matrix.coe_mulVecLin]
  exact LinearMap.range_eq_top.mp top

private theorem appendRank {n : ℕ} (π σ : Equiv.Perm (Fin n))
    (h : (path_adj_matrix π + path_adj_matrix σ).rank = n) :
    (path_adj_matrix (appendLast π) + path_adj_matrix (appendLast σ)).rank = n := by
  let A := path_adj_matrix (appendLast π) + path_adj_matrix (appendLast σ)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.submatrix Fin.castSucc Fin.castSucc
  have hb : B.rank = n := by
    have e : B = path_adj_matrix π + path_adj_matrix σ := by
      ext i j
      simp only [B, A, Matrix.submatrix_apply, Matrix.add_apply, path_adj_matrix,
        Matrix.of_apply, appendedSymm, Fin.val_castSucc]
    rw [e, h]
  have lower : n ≤ A.rank := hb.symm.le.trans (A.rank_submatrix_le Fin.castSucc Fin.castSucc)
  have upper := A.rank_le_width
  change A.rank = n
  suffices partialRank : A.rank ≠ n+1 by omega
  intro full
  obtain ⟨y,hy⟩ := fullOnto A full (Pi.single (Fin.last n) 1)
  have lastZero : y (Fin.last n) = 0 := by
    have hy' : dotProduct y (A.mulVec y) = 0 := by
      unfold A
      rw [Matrix.add_mulVec, dotProduct_add, pathAlternating, pathAlternating, add_zero]
    rwa [hy, dotProduct_single_one] at hy'
  have inj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp (fullOnto B hb))
  have rest : (fun i : Fin n => y i.castSucc) = 0 := by
    apply inj
    rw [Matrix.mulVec_zero]
    funext i
    have eq := congrFun hy i.castSucc
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, lastZero, mul_zero,
      add_zero, Pi.single_eq_of_ne (Fin.castSucc_ne_last i)] at eq
    exact eq
  have yz : y = 0 := by
    funext j
    cases j using Fin.lastCases with
    | last => exact lastZero
    | cast i => exact congrFun rest i
  have z := congrFun hy (Fin.last n)
  simp [yz] at z

private theorem boundFromRank {m L r : ℕ} (hr : 0 < r)
    (targetRank : (if Even m then m else m-1) = r)
    (f : Fin L → Equiv.Perm (Fin m))
    (h : ∀ i j, i < j → (path_adj_matrix (f i) + path_adj_matrix (f j)).rank = r) :
    L ≤ max_compatible_perm_set_card m := by
  classical
  have pair (i j : Fin L) (hne : i ≠ j) :
      (path_adj_matrix (f i) + path_adj_matrix (f j)).rank = r := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h i j hij
    · rw [add_comm]
      exact h j i hji
  have inj : Function.Injective f := by
    intro i j e
    by_contra hne
    have a := pair i j hne
    have zero : path_adj_matrix (f j) + path_adj_matrix (f j) = 0 := by
      ext u v
      rw [Matrix.add_apply, CharTwo.add_self_eq_zero, Matrix.zero_apply]
    rw [e, zero, Matrix.rank_zero] at a
    omega
  let S := Finset.univ.image f
  have ok : is_compatible_perm_set S := by
    intro π hp σ hs hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show π ∈ Finset.univ.image f from hp)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show σ ∈ Finset.univ.image f from hs)
    have a := pair i j (fun e => hne (congrArg f e))
    by_cases he : Even m
    · rw [if_pos he] at targetRank
      rw [are_compatible_permutations, if_pos he]
      exact a.trans targetRank.symm
    · rw [if_neg he] at targetRank
      rw [are_compatible_permutations, if_neg he]
      exact a.trans targetRank.symm
  calc
    L = S.card := by
      unfold S
      rw [Finset.card_image_of_injective _ inj, Finset.card_fin]
    _ ≤ max_compatible_perm_set_card m := by
      unfold max_compatible_perm_set_card
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S,ok⟩)

end CP

theorem compatible_even_family_lift {L n : ℕ} (hn : 0 < n) (he : Even n)
    (f : Fin L → Equiv.Perm (Fin n))
    (h : ∀ i j, i < j → (path_adj_matrix (f i) + path_adj_matrix (f j)).rank = n) :
    L ≤ max_compatible_perm_set_card n ∧ L ≤ max_compatible_perm_set_card (n+1) := by
  have ho : ¬ Even (n+1) := by
    obtain ⟨k,hk⟩ := he
    rintro ⟨l,hl⟩
    omega
  constructor
  · exact CP.boundFromRank hn (if_pos he) f h
  · refine CP.boundFromRank hn (by rw [if_neg ho, Nat.add_sub_cancel])
      (fun i => CP.appendLast (f i)) ?_
    exact fun i j hij => CP.appendRank _ _ (h i j hij)
