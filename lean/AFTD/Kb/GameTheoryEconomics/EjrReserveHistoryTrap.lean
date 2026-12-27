import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFutureReserve
import AFTD.Kb.GameTheoryEconomics.EjrReserveExample
import AFTD.Kb.GameTheoryEconomics.EjrReserveValidHistory
import AFTD.Kb.GameTheoryEconomics.EjrReserveExtensionBlocked
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_reserve_history_trap

Topic: social_choice   Node: e794a89b389d

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

There is an approval profile on 18 voters and 18 candidates and a ranking whose first k winners admit a reserve separately at every target from k to eighteen whenever k is at most four, yet no fifth choice admits a reserve separately for every target from five to eighteen.
-/

open Finset

theorem ejr_reserve_history_trap :
    ∃ A : Fin 18 → Finset (Fin 18), ∃ σ : Equiv.Perm (Fin 18),
      (∀ k ≤ 4, ∀ t : ℕ, k ≤ t → t ≤ 18 →
        ejr_future_reserve A (univ.filter (fun c => (σ c).val < k)) t) ∧
      ¬ ∃ c : Fin 18, 4 ≤ (σ c).val ∧ ∀ t : ℕ, 5 ≤ t → t ≤ 18 →
        ejr_future_reserve A (insert c (univ.filter (fun b => (σ b).val < 4))) t := by
  refine ⟨ejr_reserve_example,Equiv.refl _,fun k hk t kt ht =>
    ejr_reserve_valid_history k t hk kt ht,?_⟩
  rintro ⟨c,hc,pay⟩
  have e : univ.filter (fun b : Fin 18 => ((Equiv.refl (Fin 18)) b).val < 4) =
      Iio (⟨4,by decide⟩ : Fin 18) := by
    ext x
    rw [mem_filter,mem_Iio]
    exact and_iff_right (mem_univ _)
  rw [e] at pay
  exact ejr_reserve_extension_blocked c hc pay
