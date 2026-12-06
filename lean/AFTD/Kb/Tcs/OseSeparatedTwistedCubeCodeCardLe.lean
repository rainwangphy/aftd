import AFTD.Prelude
import AFTD.Kb.Tcs.OseOneStrongSingleDistanceDefectAffineIndependent
import AFTD.Kb.Tcs.OseBooleanCubeDistSqHamming
import AFTD.Kb.Tcs.OseHammingFlip
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_separated_twisted_cube_code_card_le

Topic: algorithms   Node: d1c01d699030

Provenance: helper lemma. OP-1304. Related work: arXiv:2611.08546, sections 1 and 6, and previously checked AFTD cube results.

In an n-coordinate binary cube model, assume squared distances agree with Hamming separation whenever that separation is at least T, and every unit Hamming edge has metric length different from one. A code of pairwise Hamming separation strictly greater than T in a one-strong Euclidean piece contains at most n+1 words, for n positive.
-/

theorem ose_separated_twisted_cube_code_card_le {n T : ℕ} (hn : 0<n) {X : Type*} [MetricSpace X]
    (b : (Fin n → Bool) → X) (U : Set X) (hU : IsOneStronglyEuclidean U)
    (C : Finset (Fin n → Bool)) (hC : ∀ x ∈ C,b x ∈ U)
    (hsep : ∀ x ∈ C,∀ y ∈ C,x≠y → T<hammingDist x y)
    (hlong : ∀ x y, T≤hammingDist x y → dist (b x) (b y)^2=(hammingDist x y:ℝ))
    (hshort : ∀ x (i : Fin n), dist (b x) (b (Function.update x i (!(x i)))) ≠ 1) :
    C.card ≤ n+1 := by
  classical
  let v (x : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => if x i then (1:ℝ) else 0)
  have heq (x y : Fin n → Bool) (h : T≤hammingDist x y) : dist (b x) (b y)=dist (v x) (v y) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((hlong x y h).trans (ose_boolean_cube_dist_sq_hamming n x y).symm)
  have ha := ose_one_strong_single_distance_defect_affine_independent U hU
    (fun c : C => b c.val) (fun c => hC _ c.property) (fun c : C => v c.val) (by
      intro i j; by_cases e : i=j
      · subst j; simp
      · exact heq _ _ (hsep _ i.property _ j.property (fun h => e (Subtype.ext h))).le) (by
      intro j
      let i : Fin n := ⟨0,hn⟩
      let y := Function.update j.val i (!(j.val i))
      have hy : hammingDist j.val y = 1 := ose_hamming_flip _ _ _
      refine ⟨b y,v y,?_,?_⟩
      · have h : dist (v j.val) (v y)=1 := by
          have hd := ose_boolean_cube_dist_sq_hamming n j.val y
          change dist (v j.val) (v y)^2 = _ at hd
          rw [hy,Nat.cast_one] at hd
          nlinarith [(dist_nonneg : 0≤dist (v j.val) (v y))]
        rw [h]; exact hshort _ _
      · intro k hk
        apply heq
        have h := hsep _ k.property _ j.property (fun h => hk (Subtype.ext h))
        have ht := hammingDist_triangle k.val y j.val
        rw [hammingDist_comm y j.val,hy] at ht
        omega)
  have h := ha.card_le_finrank_succ
  have hdim := Submodule.finrank_le (vectorSpan ℝ (Set.range (fun c : C => v c.val)))
  simpa using h.trans (Nat.add_le_add_right hdim 1)
