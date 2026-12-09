import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefix

/-!
# greedy_by_agent_prefix_eq_of_deviation

Topic: mechanism_design   Node: 69330d825e7a

Provenance: helper lemma. Helper for arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2).

If E' is obtained from E by hiding only items of agent a, the selections of the agents before a are the same on E' and on E.
-/

theorem greedy_by_agent_prefix_eq_of_deviation {U : Type*} [DecidableEq U] {n : ℕ}
    (pick : Finset U → Finset U → Finset U) (owner : U → Fin n) (E E' : Finset U) (a : Fin n)
    (hE : E' ⊆ E) (hdev : ∀ e ∈ E \ E', owner e = a) (m : ℕ) (hm : m ≤ (a : ℕ)) :
    greedy_by_agent_prefix pick owner E' m = greedy_by_agent_prefix pick owner E m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hf : E'.filter (fun e => (owner e : ℕ) = m) = E.filter (fun e => (owner e : ℕ) = m) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hE h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hne
        have := hdev e (Finset.mem_sdiff.2 ⟨h1, hne⟩)
        rw [this] at h2; omega
    simp only [greedy_by_agent_prefix]
    rw [ih (by omega), hf]
