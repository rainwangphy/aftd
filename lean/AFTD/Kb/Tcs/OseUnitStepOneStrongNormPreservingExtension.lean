import AFTD.Prelude
import AFTD.Kb.Tcs.OseUnitStepOneStrongLineOrClique
import AFTD.Kb.Tcs.OneStronglyEuclideanUnionTwoSetsDistortion
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_unit_step_one_strong_norm_preserving_extension

Topic: algorithms   Node: 4099531400a1

Provenance: helper lemma. Related work: arXiv:2611.08546, sections 2, 3 and 6; OP-1304. Unweighted graph metric restriction.

In an integer-valued metric admitting a first unit geodesic step for each ordered distinct pair, every K-Lipschitz map from a one-strongly Euclidean set into any real Hilbert space extends to the entire metric space with the same Lipschitz bound.
-/

open scoped NNReal

theorem ose_unit_step_one_strong_norm_preserving_extension
    {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (hint : ∀ a b : X, ∃ n : ℕ, dist a b = n)
    (hstep : ∀ a b : X, a ≠ b → ∃ x, dist a x = 1 ∧ dist a b = 1 + dist b x)
    (U : Set X) (hU : IsOneStronglyEuclidean U) (K : ℝ≥0) (f : U → F) (hf : LipschitzWith K f) :
    ∃ g : X → F, LipschitzWith K g ∧ ∀ u : U, g u = f u := by
  classical
  rcases ose_unit_step_one_strong_line_or_clique hint hstep U hU with ⟨t,ht⟩|hc
  · let t₀ (x : X) := if h : x ∈ U then t ⟨x,h⟩ else 0
    have h0 : LipschitzOnWith 1 t₀ U := LipschitzOnWith.of_dist_le_mul (by
      intro x hx y hy
      simpa [t₀,hx,hy,Subtype.dist_eq] using (ht.dist_eq (⟨x,hx⟩ : U) ⟨y,hy⟩).le)
    obtain ⟨T,hT,hT₀⟩ := h0.extend_real
    let S : Set (ℝ × F) := Set.range (fun u : U => (t u,f u))
    have hrel : ∀ q ∈ S, ∀ r ∈ S, ‖q.2-r.2‖ ≤ K*‖q.1-r.1‖ := by
      rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
      simpa only [←dist_eq_norm,ht.dist_eq] using hf.dist_le_mul u v
    obtain ⟨L,hL,hLip⟩ := ose_kirszbraun (K : ℝ) K.2 S hrel
    refine ⟨L ∘ T,?_,?_⟩
    · have hL' : LipschitzWith K L := LipschitzWith.of_dist_le_mul (by simpa only [dist_eq_norm] using hLip)
      simpa using hL'.comp hT
    · intro u
      have eqt := (hT₀ u.property).symm
      change T u = t₀ u at eqt
      rw [Function.comp_apply,eqt,show t₀ u = t u by simp [t₀,u.property]]
      exact hL _ ⟨u,rfl⟩
  · rcases Set.eq_empty_or_nonempty U with rfl|⟨a,ha⟩
    · exact ⟨fun _ => 0,(LipschitzWith.const _).weaken zero_le,fun u => u.property.elim⟩
    let r (x : X) : U := if h : x ∈ U then ⟨x,h⟩ else ⟨a,ha⟩
    have hr : LipschitzWith 1 r := LipschitzWith.of_dist_le_mul (by
      intro x y
      simp only [NNReal.coe_one,one_mul]
      by_cases he : r x = r y
      · simpa only [he,dist_self] using (dist_nonneg : 0 ≤ dist x y)
      · have hxy : x ≠ y := fun e => he (congrArg r e)
        have hd : dist (r x) (r y) = 1 := hc _ (r x).property _ (r y).property (fun e => he (Subtype.ext e))
        obtain ⟨n,hn⟩ := hint x y
        rw [hd,hn]
        have hp : (0:ℝ) < n := hn ▸ dist_pos.mpr hxy
        exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt (by exact_mod_cast hp)))
    exact ⟨f ∘ r,by simpa using hf.comp hr,fun u => by simp [Function.comp,r,u.property]⟩
