import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionZeroGuarantee
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee

/-!
# prior_blind_uniform_contention_value_mono_independence

Topic: online_algorithms   Node: 6e85c316f276

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Requiring a higher independence order restricts the adversary and weakly raises the marginal-only contention guarantee.
-/

open Finset Filter

theorem prior_blind_uniform_contention_value_mono_independence (t u k : ℕ) (htu : t ≤ u) :
    prior_blind_uniform_contention_value t k ≤ prior_blind_uniform_contention_value u k := by
  let A := fun j => {c : ℝ | c ∈ Set.Icc 0 1 ∧ prior_blind_contention_guarantee j k c}
  have hz : (0:ℝ) ∈ A t := ⟨⟨le_rfl,zero_le_one⟩,prior_blind_contention_zero_guarantee t k⟩
  apply csSup_le ⟨0,hz⟩
  intro c hc
  change c ∈ A t at hc
  have h : c ∈ A u := by
    refine ⟨hc.1,?_⟩
    intro n hn x hx hs
    obtain ⟨σ,hp,hm,hf,hg⟩ := hc.2 n hn x hx hs
    exact ⟨σ,hp,hm,hf,fun μ hμ h₁ hI => hg μ hμ h₁ (fun J hJ => hI J (hJ.trans (max_le_max_left 1 htu)))⟩
  exact le_csSup (s := A u) ⟨1,fun _ h' => h'.1.2⟩ h
