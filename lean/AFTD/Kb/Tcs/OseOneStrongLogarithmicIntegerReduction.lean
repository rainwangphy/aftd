import AFTD.Prelude
import AFTD.Kb.Tcs.OseFiniteIntegralOneStrongReduction
import AFTD.Kb.Tcs.OseHilbertDistortionFiniteDetermination
import AFTD.Kb.Tcs.OseOneStrongPreimageSimilarity
import AFTD.Kb.Tcs.IsOneStronglyEuclidean
import AFTD.Kb.Tcs.EmbedsIntoHilbertWithDistortion

/-!
# ose_one_strong_logarithmic_integer_reduction

Topic: algorithms   Node: dd94c1f7ad00

Provenance: original. Related work: OP-1304, arXiv:2611.08546 §§1–2. Related cut-cone constructions: arXiv:2512.18975. Finite approximation preserving every one-strong piece is derived here. Finite determination is already explicit in the source.

Fix a universe u. Consider the following two propositions. In the first, there exists a real C>0 such that for every natural k≥2, every type Y in universe u with a metric and a Fintype instance such that for every a,b in Y there exists a natural m with dist(a,b)=(m:ℝ), and every indexed family U : Fin k → Set Y with union equal to Set.univ and IsOneStronglyEuclidean (U i) for every i, EmbedsIntoHilbertWithDistortion Y (C*Real.log(k:ℝ)) holds. In the second, there exists a real C>0 with the same property for every metric space X in that universe, without a finiteness or integer-distance hypothesis. The two propositions are equivalent. The two existential constants can differ.
-/

theorem ose_one_strong_logarithmic_integer_reduction.{u} :
    (∃ C : ℝ, 0<C ∧ ∀ (k : ℕ), 2≤k → ∀ (Y : Type u) [MetricSpace Y] [Fintype Y],
      (∀ a b : Y, ∃ m : ℕ,dist a b=m) →
      ∀ U : Fin k → Set Y, (⋃ i,U i)=Set.univ → (∀ i,IsOneStronglyEuclidean (U i)) →
        EmbedsIntoHilbertWithDistortion Y (C*Real.log (k:ℝ))) ↔
    (∃ C : ℝ, 0<C ∧ ∀ (k : ℕ), 2≤k → ∀ (X : Type u) [MetricSpace X]
      (U : Fin k → Set X), (⋃ i,U i)=Set.univ → (∀ i,IsOneStronglyEuclidean (U i)) →
        EmbedsIntoHilbertWithDistortion X (C*Real.log (k:ℝ))) := by
  classical
  constructor
  · rintro ⟨C,hC,hfin⟩
    refine ⟨2*C,by positivity,?_⟩
    intro k hk X _ U hcov hU
    have hlog : 0≤Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤k by omega))
    apply ose_hilbert_distortion_finite_determination X _ (by positivity)
    intro s
    let V (i : Fin k) : Set (s : Set X) := Subtype.val ⁻¹' U i
    have hV (i : Fin k) : IsOneStronglyEuclidean (V i) :=
      ose_one_strong_preimage_similarity Subtype.val 1 zero_lt_one (by intro x y; rw [one_mul]; rfl) _ (hU i)
    obtain ⟨Y,M,I,e,N,hN,hint,hd,hS⟩ :=
      ose_finite_integral_one_strong_reduction (s:Set X) 1 zero_lt_one
    have hcover : (⋃ i,e '' V i)=Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show x.val ∈ ⋃ i,U i by rw [hcov]; trivial)
      exact Set.mem_iUnion.mpr ⟨i,x,hi,rfl⟩
    obtain ⟨H,_,_,_,F,hF⟩ := hfin k hk Y hint (fun i => e '' V i) hcover (fun i => hS _ (hV i))
    have hp : (0:ℝ)<N := by exact_mod_cast hN
    refine ⟨H,inferInstance,inferInstance,inferInstance,fun x => (N:ℝ)⁻¹ • F (e x),?_⟩
    intro x y
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    have hlo := (hd x y).1.trans (hF (e x) (e y)).1
    have hhi := ((hF (e x) (e y)).2).trans (mul_le_mul_of_nonneg_left (hd x y).2 (mul_nonneg hC.le hlog))
    constructor
    · calc dist x y = (N:ℝ)⁻¹*((N:ℝ)*dist x y) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hp.le)
    · calc _ ≤ (N:ℝ)⁻¹*(C*Real.log (k:ℝ)*((N:ℝ)*(1+1)*dist x y)) :=
              mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hp.le)
           _ = _ := by field_simp; ring
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun k hk Y _ _ _ U hU hE => h k hk Y U hU hE⟩
