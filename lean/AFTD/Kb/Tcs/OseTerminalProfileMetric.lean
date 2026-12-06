import AFTD.Prelude
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_terminal_profile_metric

Topic: algorithms   Node: 637a51e2fe1a

Provenance: helper lemma. OP-1304. Related work: arXiv:2611.08546, sections 1 and 6, and previously checked AFTD cube results.

Given two families of points in a real Hilbert space, there is a metric space covered by their two images in which the first family is one-strongly Euclidean and all distances from it to either family are preserved. Between second-family points, each nonnegative uniform upper bound on the differences of the first-family distance profiles bounds their new distance.
-/

theorem ose_terminal_profile_metric (E A B : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : A → E) (b : B → E) :
    ∃ (X : Type) (_ : MetricSpace X) (f : A → X) (g : B → X),
      Set.range f ∪ Set.range g = Set.univ ∧ IsOneStronglyEuclidean (Set.range f) ∧
      (∀ u v, dist (f u) (f v) = dist (a u) (a v)) ∧
      (∀ u v, dist (f u) (g v) = dist (a u) (b v)) ∧
      ∀ v w (C : ℝ), 0 ≤ C → (∀ u, |dist (b v) (a u) - dist (b w) (a u)| ≤ C) →
        dist (g v) (g w) ≤ C := by
  classical
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let p (x : E) : BoundedContinuousFunction A ℝ := BoundedContinuousFunction.mkOfDiscrete
    (fun u => dist x (a u) - dist 0 (a u)) (2*dist x 0) (by
      intro u v
      rw [Real.dist_eq,abs_le]
      have h := abs_le.mp (abs_dist_sub_le x 0 (a u))
      have h' := abs_le.mp (abs_dist_sub_le x 0 (a v))
      constructor <;> linarith)
  have hpoint (x y : E) (C : ℝ) (hC : 0≤C) (h : ∀ u, |dist x (a u)-dist y (a u)| ≤ C) :
      dist (p x) (p y) ≤ C := by
    apply (BoundedContinuousFunction.dist_le hC).2
    intro u
    change |(dist x (a u)-dist 0 (a u))-(dist y (a u)-dist 0 (a u))| ≤ C
    simpa only [sub_sub_sub_cancel_right] using h u
  have hterm (u : A) (x : E) : dist (p (a u)) (p x) = dist (a u) x := by
    apply le_antisymm (hpoint _ _ _ dist_nonneg fun w => abs_dist_sub_le _ _ _)
    have he := BoundedContinuousFunction.dist_coe_le_dist (f:=p (a u)) (g:=p x) u
    change |(dist (a u) (a u)-dist 0 (a u))-(dist x (a u)-dist 0 (a u))| ≤ _ at he
    rw [sub_sub_sub_cancel_right] at he
    simpa only [dist_self,zero_sub,abs_neg,abs_of_nonneg dist_nonneg,
      dist_comm x (a u)] using he
  let X := Set.range (p ∘ a) ∪ Set.range (p ∘ b)
  let f (u : A) : X := ⟨p (a u),Or.inl ⟨u,rfl⟩⟩
  let g (v : B) : X := ⟨p (b v),Or.inr ⟨v,rfl⟩⟩
  refine ⟨X,inferInstance,f,g,?_,?_,fun u v => hterm u (a v),fun u v => hterm u (b v),
    fun v w C hC h => hpoint _ _ C hC h⟩
  · apply Set.eq_univ_of_forall
    rintro ⟨z,⟨u,rfl⟩|⟨v,rfl⟩⟩
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨v,rfl⟩
  · intro z
    have lift (t : X) : ∃ e : E, p e = t.val := by
      rcases t.property with ⟨u,hu⟩|⟨v,hv⟩
      · exact ⟨a u,hu⟩
      · exact ⟨b v,hv⟩
    choose q hq using lift
    have qf (u : A) : q (f u) = a u := by
      apply dist_eq_zero.mp
      rw [dist_comm,←hterm,hq]
      exact dist_self _
    refine ⟨E,inferInstance,inferInstance,inferInstance,fun t => q t.val,isometry_iff_dist_eq.mpr ?_⟩
    rintro ⟨s,hs⟩ ⟨t,ht⟩
    change dist (q s) (q t) = dist s.val t.val
    rcases hs with ⟨u,rfl⟩|hs
    · rw [qf,←hterm,hq]
    rcases ht with ⟨v,rfl⟩|ht
    · rw [qf,dist_comm (q s),←hterm,hq,dist_comm]
    · have he : s=t := (Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm
      rw [he,dist_self,dist_self]
