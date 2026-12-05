import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.MarkedPriorSelectorCapacityBound
import AFTD.Kb.Tcs.PriorBlindContentionZeroGuarantee
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee

/-!
# prior_blind_contention_marked_family_upper

Topic: online_algorithms   Node: 7d5adf45736e

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

With equal positive marginals, suppose each mark admits some t-wise prior whose mass on sets containing the mark is p times a common set weight. The unknown-prior minimax value is bounded by the weighted capacity divided by the number of items.
-/

open Finset

theorem prior_blind_contention_marked_family_upper (n k t : ℕ) (hn : 0<n) (hk : k≤ n) (ht : 1≤ t)
    (p : ℝ) (hp : 0<p) (hp₁ : p≤ 1) (hcap : (n:ℝ)*p≤ k)
    (w : Finset (Fin n) → ℝ) (hw : ∀ R,0≤ w R)
    (priors : ∀ i : Fin n, ∃ μ : Finset (Fin n) → ℝ, (∀ R,0≤ μ R) ∧ (∑ R,μ R)=1 ∧
      (∀ J : Finset (Fin n), J.card≤ t → (∑ R ∈ univ.filter (fun R => J⊆R),μ R)=p^J.card) ∧
      ∀ R : Finset (Fin n), i∈R → μ R=p*w R) :
    prior_blind_uniform_contention_value t k≤
      (∑ R : Finset (Fin n), w R*(min k R.card:ℕ))/(n:ℝ) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let A := {c : ℝ | c ∈ Set.Icc 0 1 ∧ prior_blind_contention_guarantee t k c}
  have zero : 0∈A := ⟨⟨le_rfl,zero_le_one⟩,prior_blind_contention_zero_guarantee t k⟩
  apply csSup_le ⟨0,zero⟩
  intro c hc
  change c∈A at hc
  obtain ⟨σ,σpos,σnorm,σcap,σscore⟩ := hc.2 n hk (fun _ => p) (fun _ => ⟨hp.le,hp₁⟩) (by simpa using hcap)
  obtain ⟨i,hbad⟩ := marked_prior_selector_capacity_bound k w hw σ σpos σnorm σcap
  obtain ⟨μ,hμ,hmass,hmoment,hmarked⟩ := priors i
  have guarantee := σscore μ hμ hmass (fun J hJ => by simpa using hmoment J (by simpa only [max_eq_right ht] using hJ)) i hp
  let f := fun R : Finset (Fin n) => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i∈S),σ R S
  have compare (R) : μ R*f R=p*(w R*f R) := by
    by_cases hit : i∈R
    · rw [hmarked R hit]; ring
    · have hz : f R=0 := by
        apply sum_eq_zero
        intro S hS
        exact σcap R S (fun he => hit (he.1 (mem_filter.mp hS).2))
      simp [hz]
  change c*p≤ ∑ R,μ R*f R at guarantee
  simp_rw [compare] at guarantee
  rw [← mul_sum,mul_comm c] at guarantee
  have bound := le_of_mul_le_mul_left guarantee hp
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  apply (le_div_iff₀ npos).mpr
  simp only [Fintype.card_fin] at hbad
  change (n:ℝ)*(∑ R,w R*f R)≤ _ at hbad
  linarith only [mul_le_mul_of_nonneg_left bound npos.le,hbad]
