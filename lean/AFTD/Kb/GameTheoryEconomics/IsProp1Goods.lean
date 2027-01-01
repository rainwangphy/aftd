import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.GoodsTotal
import AFTD.Kb.GameTheoryEconomics.MaxGoodOutside

/-!
# is_prop1_goods

Topic: fair_division   Node: 3ef001f83074

Provenance: formalization of a published result. Source: arXiv:2612.48210 Definition 2.2

An allocation σ : Fin m → Fin n of items Fin m to n agents with valuations v : Fin n → Fin m → ℝ is PROP1 on goods if for every agent i : Fin n, goods_total (v i) Finset.univ / n ≤ goods_total (v i) (bundle_of σ i) + max_good_outside (v i) (bundle_of σ i).
-/

/-- PROP1 on goods: each agent receives at least 1/n of total goods up to one good. -/
def is_prop1_goods {m n : ℕ} (v : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop := ∀ i : Fin n,
    goods_total (v i) Finset.univ / n ≤
      goods_total (v i) (bundle_of σ i) + max_good_outside (v i) (bundle_of σ i)
