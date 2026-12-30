import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.CommonInsertionEfcEnvyFreeable

/-!
# exceptional_goods_additive_differences_efc

Topic: fair_division   Node: 4d2645f4d9f5

Provenance: helper lemma. OP-4563, IN-3118. Concrete specialization of common_insertion_efc_envy_freeable for arbitrary common bundle terms with personalized additive values and a restricted exceptional set. Experiments 93091 and 93100.

For n positive, m any natural number and a positive natural c, take n normalized monotone nonnegative real valuations on subsets of m goods. Fix at most nc exceptional goods H. Whenever a bundle S contains at most c exceptional goods, its value for agent i is a common real function h(S) plus an arbitrary personal real function f_i(S intersect H) plus the sum of personal real item weights over S. Some complete allocation is EF up to c+1 goods and envy-freeable by nonnegative subsidies. Each bundle has a single deletion set of size at most c+1 that works simultaneously for all observers before payments.
-/

open Finset in
theorem exceptional_goods_additive_differences_efc {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (c : ℕ) (hc : 1 ≤ c) (H : Finset (Fin m)) (hs : H.card ≤ n * c)
    (h : Finset (Fin m) → ℝ) (f : Fin n → Finset (Fin m) → ℝ) (w : Fin n → Fin m → ℝ)
    (rep : ∀ i S, (S ∩ H).card ≤ c → v i S = h S + f i (S ∩ H) + ∑ g ∈ S, w i g) :
    ∃ A : Fin m → Fin n, allocation_is_efc (c+1) v A ∧ allocation_is_envy_freeable v A ∧
      ∀ j, ∃ R ⊆ allocation_bundle A j, R.card ≤ c+1 ∧
        ∀ i, v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A i) := by
  apply common_insertion_efc_envy_freeable hn v hv c hc H hs
  intro B g outside thin _ _ _ miss p paid
  have inc (i j) : v i (insert g (B j)) =
      v i (B j) + (h (insert g (B j)) - h (B j)) + w i g := by
    have same : insert g (B j) ∩ H = B j ∩ H := by
      ext z
      simp only [mem_inter,mem_insert]
      grind
    rw [rep i (insert g (B j)) (by rw [same]; exact thin j),rep i _ (thin j),same,sum_insert (miss j)]
    ring
  refine ⟨fun j => p j - (h (insert g (B j)) - h (B j)),?_⟩
  intro i j
  rw [inc,inc]
  linarith only [paid i j]
