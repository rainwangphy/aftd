import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction

/-!
# matching_retention_norm_minor

Topic: combinatorics   Node: 01772df5e441

Provenance: helper lemma. IN-3305, OP-4566. Characteristic two criterion for the bound in arXiv:1801.05471 Conjecture 3. Experiments 90317, 90320, 90338. Uses Retain.Pack for matching size.

Let H be a hypergraph on a finite vertex set V. Write F for the subsets containing p distinct pairwise disjoint edges. For weights a on V in a field of characteristic two, let T(a) have row X and column Y entry zero unless Y is contained in X, and otherwise the product of the weights on X minus Y. Choose p weight lists and multiply the matrices T(a)+I. If the minor with rows in F and columns the complements of members of F has nonzero determinant, then 2^p times the number of members of F is at most 2^|V|.
-/

namespace Retain.Orbit
open Finset Matrix Module
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]

def shift (a : V → K) : Matrix (Finset V) (Finset V) K :=
  Matrix.of fun X Y => if Y ⊆ X then ∏ i ∈ X \ Y, a i else 0

lemma shift_mul (a b : V → K) : shift a * shift b = shift (a+b) := by
  ext X Y
  rw [Matrix.mul_apply]
  by_cases h : Y ⊆ X
  · rw [show shift (a+b) X Y = ∏ i ∈ X \ Y, (a i+b i) by simp [shift,h],
        Finset.prod_add]
    let D := univ.filter fun Z : Finset V => Y ⊆ Z ∧ Z ⊆ X
    have aux : (∑ Z, shift a X Z * shift b Z Y) =
        ∑ Z ∈ D, shift a X Z * shift b Z Y := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro Z _ hz
      simp only [D, mem_filter, mem_univ, true_and] at hz
      by_cases hy : Y ⊆ Z
      · simp [shift, show ¬ Z ⊆ X from fun h' => hz ⟨hy,h'⟩]
      · simp [shift,hy]
    rw [aux]
    refine sum_bij' (fun Z _ => X \ Z) (fun T _ => X \ T) ?_ ?_ ?_ ?_ ?_
    · intro Z hz
      simp only [D, mem_filter, mem_univ, true_and] at hz
      exact mem_powerset.mpr (sdiff_subset_sdiff (Subset.refl _) hz.1)
    · intro T ht
      replace ht := mem_powerset.mp ht
      refine mem_filter.mpr ⟨mem_univ _, ?_, sdiff_subset⟩
      exact fun i hi => mem_sdiff.mpr ⟨h hi, fun hi' => (mem_sdiff.mp (ht hi')).2 hi⟩
    · intro Z hz
      exact Finset.sdiff_sdiff_eq_self (mem_filter.mp hz).2.2
    · intro T ht
      exact Finset.sdiff_sdiff_eq_self ((mem_powerset.mp ht).trans sdiff_subset)
    · intro Z hz
      obtain ⟨_, hy, hx⟩ := mem_filter.mp hz
      have he : (X \ Y) \ (X \ Z) = Z \ Y := by
        ext i
        simp only [mem_sdiff]
        exact ⟨fun hh => ⟨by by_contra hn; exact hh.2 ⟨hh.1.1,hn⟩, hh.1.2⟩,
          fun hh => ⟨⟨hx hh.1,hh.2⟩,fun hn => hn.2 hh.1⟩⟩
      simp [shift,hx,hy,he]
  · have he : shift (a+b) X Y = 0 := by simp [shift,h]
    rw [he]
    apply sum_eq_zero
    intro Z _
    by_cases hy : Y ⊆ Z
    · simp [shift, show ¬ Z ⊆ X from fun h' => h (hy.trans h')]
    · simp [shift,hy]

lemma shift_zero : shift (0 : V → K) = 1 := by
  ext X Y
  rw [Matrix.one_apply]
  by_cases he : X = Y
  · simp [shift,he]
  by_cases h : Y ⊆ X
  · have hn : (X \ Y).Nonempty := sdiff_nonempty.mpr (fun hs => he (Subset.antisymm hs h))
    obtain ⟨i,hi⟩ := hn
    simp only [shift, Matrix.of_apply, if_pos h, if_neg he]
    exact prod_eq_zero hi rfl
  · simp [shift,h,he]

lemma halve {ι : Type} [Fintype ι] (A B : Matrix ι ι K) (h : A * A = 0)
    (e : A * B = B * A) : 2 * (A * B).rank ≤ B.rank := by
  let S := LinearMap.range B.mulVecLin
  have hAB (x : ι → K) : A.mulVecLin (B.mulVecLin x) = B.mulVecLin (A.mulVecLin x) := by
    change (A.mulVecLin.comp B.mulVecLin) x = (B.mulVecLin.comp A.mulVecLin) x
    rw [← mulVecLin_mul, ← mulVecLin_mul,e]
  have hc : ∀ x ∈ S, A.mulVecLin x ∈ S := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_, (hAB x).symm⟩
  let f : S →ₗ[K] S := A.mulVecLin.restrict hc
  have hr : (LinearMap.range f).map S.subtype = LinearMap.range (A*B).mulVecLin := by
    rw [mulVecLin_mul]
    ext y
    constructor
    · rintro ⟨_,⟨⟨_,⟨x,rfl⟩⟩,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨f ⟨_,x,rfl⟩, ⟨_,rfl⟩, rfl⟩
  have le : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change (A.mulVecLin.comp A.mulVecLin) x.val = 0
    rw [← mulVecLin_mul,h,mulVecLin_zero]
    rfl
  have le' := Submodule.finrank_mono le
  have eq := f.finrank_range_add_finrank_ker
  rw [Matrix.rank, ← hr, Submodule.finrank_map_subtype_eq]
  change 2 * finrank K (LinearMap.range f) ≤ finrank K S
  omega

def normMat : List (V → K) → Matrix (Finset V) (Finset V) K
  | [] => 1
  | a :: l => (shift a + 1) * normMat l

lemma commute_norm (a : V → K) (l : List (V → K)) :
    (shift a + 1) * normMat l = normMat l * (shift a + 1) := by
  induction l with
  | nil => simp [normMat]
  | cons b l ih =>
    have e : (shift a + 1) * (shift b + 1) = (shift b + 1) * (shift a + 1) := by
      simp only [add_mul,mul_add,one_mul,mul_one,shift_mul,add_comm b a]
      abel
    rw [normMat,← mul_assoc,e,mul_assoc,ih,mul_assoc]

lemma norm_rank [CharP K 2] (l : List (V → K)) :
    2^l.length * (normMat l).rank ≤ 2 ^ Fintype.card V := by
  induction l with
  | nil => simp [normMat, Fintype.card_finset]
  | cons a l ih =>
    have s : shift a * shift a = 1 := by
      rw [shift_mul,show a + a = 0 from funext (fun i => CharTwo.add_self_eq_zero (a i)),shift_zero]
    have d (M : Matrix (Finset V) (Finset V) K) : M + M = 0 := by
      ext i j
      exact CharTwo.add_self_eq_zero _
    have h : (shift a + 1) * (shift a + 1) = 0 := by
      rw [add_mul,mul_add,one_mul,mul_one,s,add_comm (1 : Matrix (Finset V) (Finset V) K) (shift a),d]
    rw [List.length_cons,pow_succ,mul_assoc,normMat]
    exact le_trans (Nat.mul_le_mul_left _ (halve _ _ h (commute_norm a l))) ih

end Retain.Orbit

open Finset Retain Retain.Orbit in
theorem matching_retention_norm_minor {V K : Type} [DecidableEq V] [Fintype V] [Field K]
    [CharP K 2] (H : Finset (Finset V)) (p : ℕ) (l : List (V → K)) (hl : l.length = p)
    (hdet : let F := univ.powerset.filter fun X : Finset V => Pack H X p
            ((normMat l).submatrix (fun X : ↥F => X.val) (fun Y : ↥F => univ \ Y.val)).det ≠ 0) :
    2^p * total H univ p ≤ 2 ^ Fintype.card V := by
  let F := univ.powerset.filter fun X : Finset V => Pack H X p
  let A := (normMat l).submatrix (fun X : ↥F => X.val) (fun Y : ↥F => univ \ Y.val)
  have eq : A.rank = F.card := (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_coe _)
  change 2 ^ p * F.card ≤ _
  rw [← eq, ← hl]
  exact le_trans (Nat.mul_le_mul_left _ (Matrix.rank_submatrix_le _ _ _)) (norm_rank l)
