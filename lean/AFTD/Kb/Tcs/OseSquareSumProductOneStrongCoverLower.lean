import AFTD.Prelude
import AFTD.Kb.Tcs.OseSquareSumProductEuclideanCard
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_square_sum_product_one_strong_cover_lower

Topic: algorithms   Node: 29590f68dfec

Provenance: helper lemma. OP-1304, arXiv:2611.08546; finite square-sum products and one-strong covers.

For all natural n,b,k with n positive, equip each coordinate i with an arbitrary real array d(i,a,z) on Fin (b+2) and a real vector c(i,a) whose sum is zero and whose quadratic form against d(i,·,·) is strictly positive. Suppose v sends all words Fin n → Fin (b+2) into an arbitrary metric space X, with squared distances between images equal to the sum of the coordinate entries of d. If k indexed one-strongly Euclidean subsets of X cover every v(x), then (b+2)^n ≤ k*((b+1)^n−1), with natural subtraction.
-/

theorem ose_square_sum_product_one_strong_cover_lower {X : Type*} [MetricSpace X]
    (n b k : ℕ) (hn : 0<n) (d : Fin n → Fin (b+2) → Fin (b+2) → ℝ) (c : Fin n → Fin (b+2) → ℝ)
    (hz : ∀ i,∑ a,c i a=0) (hc : ∀ i,0<∑ a,∑ z,c i a*c i z*d i a z)
    (v : (Fin n → Fin (b+2)) → X) (hv : ∀ x y,dist (v x) (v y)^2=∑ i,d i (x i) (y i))
    (U : Fin k → Set X) (hU : ∀ i,IsOneStronglyEuclidean (U i))
    (hcov : ∀ x, ∃ i,v x ∈ U i) :
    (b+2)^n ≤ k*((b+1)^n-1) := by
  classical
  let W := Fin n → Fin (b+2)
  let S (i : Fin k) : Finset W := Finset.univ.filter fun x => v x ∈ U i
  have hcard : Fintype.card W=(b+2)^n := by simp [W,Fintype.card_fun]
  have small (i : Fin k) (w : W) :
      (insert w (S i)).card ≤ (b+1)^n := by
    obtain ⟨H,M,I,C,F,hF⟩ := hU i (v w)
    let e (x : (insert w (S i) : Finset W)) : (U i ∪ {v w} : Set X) :=
      ⟨v x.val,by
        rcases Finset.mem_insert.mp x.property with he|he
        · exact Or.inr (congrArg v he)
        · exact Or.inl (Finset.mem_filter.mp he).2⟩
    exact ose_square_sum_product_euclidean_card n b d c hz hc _ H (fun x => F (e x))
      (fun x y => by rw [hF.dist_eq]; exact hv _ _)
  have hS (i : Fin k) : (S i).card ≤ (b+1)^n-1 := by
    by_cases hall : S i=Finset.univ
    · let w : W := fun _ => 0
      have h := small i w
      rw [hall,Finset.insert_eq_of_mem (Finset.mem_univ w),Finset.card_univ,hcard] at h
      exact False.elim ((not_le_of_gt (Nat.pow_lt_pow_left (by omega : b+1<b+2) hn.ne')) h)
    · obtain ⟨w,hw⟩ : ∃ w,w ∉ S i := by
        by_contra! h; exact hall (Finset.eq_univ_of_forall h)
      have h := small i w
      rw [Finset.card_insert_of_notMem hw] at h
      omega
  have full : Finset.univ.biUnion S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := hcov x
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  calc (b+2)^n = (Finset.univ.biUnion S).card := by rw [full,Finset.card_univ,hcard]
       _ ≤ ∑ i,(S i).card := Finset.card_biUnion_le
       _ ≤ ∑ _ : Fin k,((b+1)^n-1) := Finset.sum_le_sum fun i _ => hS i
       _ = _ := by simp
