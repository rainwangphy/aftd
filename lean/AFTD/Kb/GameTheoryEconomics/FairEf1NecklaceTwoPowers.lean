import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceHalvesTreeRealize
import AFTD.Kb.GameTheoryEconomics.NecklaceHalvesCommonLevel
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# fair_ef1_necklace_two_powers

Topic: fair_division   Node: e38b0394b52c

Provenance: original. Related work: OP-3243, arXiv:2612.09956 §6.1. For one color, elementary parity induction for every power of two. The paper handles two and three recipients and reports four.

For all natural numbers n and a, take an open necklace of n beads with a color map into Fin 1 and a common nonnegative real value function. If 2^a divides n, there is an assignment to 2^a recipients with at most 2(2^a−1) cuts, equal counts for the color, and envy-free up to removing at most one bead from the envied bundle in every ordered comparison.
-/

theorem fair_ef1_necklace_two_powers (n a : ℕ)
    (color : Fin n → Fin 1) (v : Fin n → ℝ) (hv : ∀ x, 0 ≤ v x) (hn : 2^a ∣ n) :
    ∃ σ : Fin n → Fin (2^a), open_necklace_cuts σ ≤ (2^a - 1) * 2 ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  obtain ⟨m,hm⟩ := hn
  by_cases z : m = 0
  · have un : n = 0 := by simp [hm,z]
    clear hm
    subst n
    let σ : Fin 0 → Fin (2^a) := Fin.elim0
    refine ⟨σ,?_,?_,?_⟩
    · simp [open_necklace_cuts]
    · intro i j c
      simp [bundle_of]
    · intro i j
      left
      simp [bundle_of]
  have h : (List.finRange n).length = m * 2^a := by
    rw [List.length_finRange,hm,Nat.mul_comm]
  obtain ⟨q,tr⟩ := necklace_halves_common_level v (Nat.pos_of_ne_zero z) a (List.finRange n) hv h
  obtain ⟨σ,cut,eq,fair⟩ := necklace_halves_tree_realize v q tr (Nat.pos_of_ne_zero z)
  have hc : color = fun _ => (0 : Fin 1) := funext fun _ => Subsingleton.elim _ _
  exact ⟨σ,by rwa [Nat.mul_comm],hc.symm ▸ eq,fair⟩
