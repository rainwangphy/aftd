import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_integer_independent_perturbation

Topic: fair_division   Node: c153259125b8

Provenance: helper lemma. OP-7, first conditions stage for n ≥ 5. Compare arXiv:2612.45371 Proposition 2.

For strictly positive finite additive profiles and each positive tolerance, item values can be perturbed within that tolerance so that every row is positive and has no nonzero integer relation. All strict comparisons of bundles are preserved. Every complete EFX allocation for the new values remains EFX for the old ones.
-/

set_option maxHeartbeats 600000
namespace EfxInd
open Finset Set
variable {m : ℕ}
def test (z : Fin m → ℤ) (x : Fin m → ℝ) : ℝ := ∑ j, (z j : ℝ) * x j
lemma dense_row (z : Fin m → ℤ) (hz : z ≠ 0) :
    Dense {x : Fin m → ℝ | test z x ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases h : test z x = 0
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    change z j ≠ 0 at hj
    let y := fun k => x k + if k = j then r/2 else 0
    refine ⟨y,Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr ?_),?_⟩
    · intro k
      by_cases hk : k = j
      · simp [y,hk,abs_of_pos hr,half_lt_self hr]
      · simp [y,hk,hr]
    · change test z y ≠ 0
      have eq : test z y = test z x + z j * (r/2) := by
        simp [test,y,mul_add,mul_ite,sum_add_distrib]
      rw [eq,h,zero_add]
      exact mul_ne_zero (by exact_mod_cast hj) (half_pos hr).ne'
  exact ⟨x,Metric.mem_ball_self hr,h⟩

lemma row (x : Fin m → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ y : Fin m → ℝ, dist y x < ε ∧ (∀ z : Fin m → ℤ, test z y = 0 → z = 0) ∧
      ∀ S T, additive_valuation x S < additive_valuation x T →
        additive_valuation y S < additive_valuation y T := by
  let C := fun z : {z : Fin m → ℤ // z ≠ 0} => {y : Fin m → ℝ | test z.val y ≠ 0}
  have dense : Dense (⋂ z, C z) := by
    apply dense_iInter_of_isOpen _ (fun z => dense_row _ z.property)
    intro z
    have ct : Continuous (test z.val) := by unfold test; fun_prop
    exact isOpen_ne_fun ct continuous_const
  let D := {p : Finset (Fin m) × Finset (Fin m) //
    additive_valuation x p.1 < additive_valuation x p.2}
  let U := fun p : D => {y : Fin m → ℝ |
    additive_valuation y p.val.1 < additive_valuation y p.val.2}
  have op : IsOpen (⋂ p, U p) := by
    apply isOpen_iInter_of_finite
    intro p
    have c (S : Finset (Fin m)) : Continuous (fun y => additive_valuation y S) := by
      unfold additive_valuation
      fun_prop
    exact isOpen_lt (c p.val.1) (c p.val.2)
  obtain ⟨y,hy,hb,ho⟩ := dense.exists_mem_open (Metric.isOpen_ball (x := x) (ε := ε) |>.inter op)
    ⟨x,Metric.mem_ball_self he, Set.mem_iInter.mpr (fun p => p.property)⟩
  refine ⟨y,Metric.mem_ball.mp hb,?_,?_⟩
  · intro z hz
    by_contra hn
    exact (Set.mem_iInter.mp hy ⟨z,hn⟩) hz
  · intro S T ht
    exact Set.mem_iInter.mp ho ⟨(S,T),ht⟩
end EfxInd

theorem efx_integer_independent_perturbation {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (ε : ℝ) (he : 0 < ε) :
    ∃ v : Fin n → Fin m → ℝ, (∀ i g, 0 < v i g ∧ |v i g - u i g| < ε) ∧
      (∀ i (z : Fin m → ℤ), (∑ g, (z g : ℝ) * v i g) = 0 → z = 0) ∧
      (∀ i S T, additive_valuation (u i) S < additive_valuation (u i) T →
        additive_valuation (v i) S < additive_valuation (v i) T) ∧
      (∀ σ, is_efx_goods v σ → is_efx_goods u σ) := by
  choose v hv hi ht using fun i => EfxInd.row (u i) ε he
  refine ⟨v,?_,hi,ht,?_⟩
  · intro i g
    have pos := ht i ∅ {g} (by simpa [additive_valuation] using hu i g)
    exact ⟨by simpa [additive_valuation] using pos, by
      simpa [Real.dist_eq] using (dist_pi_lt_iff he).mp (hv i) g⟩
  · intro σ h i j hij g hg
    exact le_of_not_gt (fun h' => (not_lt_of_ge (h i j hij g hg)) (ht i _ _ h'))
