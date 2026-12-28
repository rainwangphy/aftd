import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergFrame
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_join_frame

Topic: combinatorics   Node: 42d29e80f0ad

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Two certificates for the same number r ≥ 2 of colors can be joined with all three parameters adding, namely rank, deletion budget and length.
-/

set_option maxHeartbeats 3000000
open scoped Fin.CommRing

/-- Two certificates for the same number r ≥ 2 of colors can be joined with all three parameters adding, namely rank, deletion budget and length. -/
theorem alternating_tverberg_join_frame {k l r t w n m : ℕ} (hr : 2 ≤ r)
    (left : alternating_tverberg_frame r k t n) (right : alternating_tverberg_frame r l w m) :
    alternating_tverberg_frame r (k+l) (t+w) (n+m) := by
  classical
  have : NeZero r := ⟨by omega⟩
  obtain ⟨X,s,A,Y,hX,hxs,⟨f,hf,hfp⟩,ha,hY,hg⟩ := left
  obtain ⟨Z,b,B,V,hZ,hzs,⟨g,hh,hgp⟩,hb,hV,hv⟩ := right
  let F : Fin (n+m) → Fin (k+l) → ℝ := Fin.append
    (fun j => Fin.append (X j) 0) (fun j => Fin.append 0 (Z j))
  have hx (j) : F (Fin.castAdd m j) = Fin.append (X j) 0 := by simp [F]
  have hz (j) : F (Fin.natAdd n j) = Fin.append 0 (Z j) := by simp [F]
  have det (u : Fin (k+l) → Fin (n+m)) (hu : StrictMono u) :
    Matrix.det (fun i j => F (u j) i) =
      Matrix.det (fun i j : Fin k => F (u (j.castAdd l)) (i.castAdd l)) *
      Matrix.det (fun i j : Fin l => F (u (j.natAdd k)) (i.natAdd k)) := by
    let M : Matrix (Fin (k+l)) (Fin (k+l)) ℝ := fun i j => F (u j) i
    let A := M.submatrix (Fin.castAdd l) (Fin.castAdd l)
    let B := M.submatrix (Fin.castAdd l) (Fin.natAdd k)
    let C := M.submatrix (Fin.natAdd k) (Fin.castAdd l)
    let D := M.submatrix (Fin.natAdd k) (Fin.natAdd k)
    have e : M.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A B C D := by
      ext i j
      cases i <;> cases j <;> rfl
    change M.det = A.det * D.det
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M,e]
    by_cases h : ∀ j : Fin k, (u (j.castAdd l)).val < n
    · have hC : C = 0 := by
        ext i j
        let w : Fin n := ⟨_,h j⟩
        have he : u (j.castAdd l) = w.castAdd m := Fin.ext rfl
        change F (u (j.castAdd l)) (i.natAdd k) = 0
        simp [he,hx]
      rw [hC,Matrix.det_fromBlocks_zero₂₁]
    · push Not at h
      obtain ⟨j,hj⟩ := h
      have hB : B = 0 := by
        ext i a
        have h' : n ≤ (u (a.natAdd k)).val :=
          hj.trans (hu.monotone (by simp [Fin.le_def]; omega))
        let w : Fin m := ⟨(u (a.natAdd k)).val-n,by omega⟩
        have he : u (a.natAdd k) = w.natAdd n := Fin.ext (by simp [w]; omega)
        change F (u (a.natAdd k)) (i.castAdd l) = 0
        simp [he,hz]
      rw [hB,Matrix.det_fromBlocks_zero₁₂]
  let D (i : Fin r) := Fin.append (A i) (B (i - n))
  let W := Y.image (Fin.castAdd m) ∪ V.image (Fin.natAdd n)
  refine ⟨F,s*b,D,W,?_,?_,?_,?_,?_,?_⟩
  · intro j
    cases j using Fin.addCases with
    | left j =>
      rw [hx,Fin.sum_univ_add]
      simp [hX]
    | right j =>
      rw [hz,Fin.sum_univ_add]
      simp [hZ]
  · intro u hu
    rw [det u hu,mul_mul_mul_comm]
    apply mul_nonneg
    · by_cases h : ∀ j : Fin k, (u (j.castAdd l)).val < n
      · let v (j : Fin k) : Fin n := ⟨_,h j⟩
        have hm : StrictMono v := by
          intro i j hij
          exact hu (Fin.strictMono_castAdd l hij)
        have he (j : Fin k) : u (j.castAdd l) = (v j).castAdd m := Fin.ext rfl
        simp only [he,hx,Fin.append_left]
        exact hxs _ hm
      · push Not at h
        obtain ⟨j,hj⟩ := h
        let y : Fin m := ⟨(u (j.castAdd l)).val-n,by omega⟩
        have he : u (j.castAdd l) = y.natAdd n := Fin.ext (by simp [y]; omega)
        let T : Matrix (Fin k) (Fin k) ℝ :=
          fun i a => F (u (a.castAdd l)) (i.castAdd l)
        have hzero : T.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (A := T) j
          (by intro i; simp [T,he,hz])
        exact le_of_eq ((congrArg (s * ·) hzero).trans (mul_zero s)).symm
    · by_cases h : ∀ j : Fin l, n ≤ (u (j.natAdd k)).val
      · let v (j : Fin l) : Fin m := ⟨(u (j.natAdd k)).val-n,by have := h j; omega⟩
        have hm : StrictMono v := by
          intro i j hij
          have hlt := hu (Fin.strictMono_natAdd k hij)
          have := h i
          change (u (i.natAdd k)).val-n < (u (j.natAdd k)).val-n
          omega
        have he (j : Fin l) : u (j.natAdd k) = (v j).natAdd n :=
          Fin.ext (by simp [v]; have := h j; omega)
        simp only [he,hz,Fin.append_right]
        exact hzs _ hm
      · push Not at h
        obtain ⟨j,hj⟩ := h
        let y : Fin n := ⟨_,hj⟩
        have he : u (j.natAdd k) = y.castAdd m := Fin.ext rfl
        let T : Matrix (Fin l) (Fin l) ℝ :=
          fun i a => F (u (a.natAdd k)) (i.natAdd k)
        have hzero : T.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (A := T) j
          (by intro i; simp [T,he,hx])
        exact le_of_eq ((congrArg (b * ·) hzero).trans (mul_zero b)).symm
  · let u := Fin.append (fun i => (f i).castAdd m) (fun i => (g i).natAdd n)
    have hm : StrictMono u := by
      intro i j
      cases i using Fin.addCases <;> cases j using Fin.addCases
      · intro h; simp only [u,Fin.append_left]; exact hf h
      · intro _
        simp [u,Fin.lt_def] <;> omega
      · intro h
        simp [Fin.lt_def] at h
        omega
      · intro h; simp only [u,Fin.append_right]; exact (Fin.natAdd_lt_natAdd_iff n).mpr (hh ((Fin.natAdd_lt_natAdd_iff k).mp h))
    refine ⟨u,hm,?_⟩
    rw [det u hm,mul_mul_mul_comm]
    simp only [u,Fin.append_left,Fin.append_right,hx,hz]
    exact mul_pos hfp hgp
  · intro j
    cases j using Fin.addCases with
    | left j =>
      simpa [D] using ha j
    | right j =>
      simp only [D,Fin.append_right]
      exact ((Equiv.subRight (n:Fin r)).sum_comp (fun i => B i j)).trans (hb j)
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hY)
      (Finset.card_image_le.trans hV))
  · intro j i he hy
    cases j using Fin.addCases with
    | left j =>
      rw [hx,Fin.sum_univ_add]
      simpa [D] using hg j i he
        (fun h => hy (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,h,rfl⟩)))
    | right j =>
      have hcast : ((n+j.val : ℕ) : Fin r) = i := Fin.ext he
      have hh' : (j.val:Fin r) = i - n := by rw [← hcast,Nat.cast_add]; abel
      rw [hz,Fin.sum_univ_add]
      simpa [D] using hv j (i-n) (congrArg Fin.val hh')
        (fun h => hy (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,h,rfl⟩)))
