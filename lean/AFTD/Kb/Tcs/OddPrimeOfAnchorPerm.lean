import AFTD.Prelude
import AFTD.Kb.Tcs.OddLabelAnchorsCommon
import AFTD.Kb.Tcs.OddLabelAnchors

/-!
# odd_prime_of_anchor_perm

Topic: graphs   Node: 066da35e5a9d

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Given prime anchors for every active prime and a permutation sending each odd index to an input whose prime factors include all its anchors, any graph on Fin n admitting a prime labeling also admits an odd prime labeling.
-/

theorem odd_prime_of_anchor_perm {n : ℕ} (a : ℕ → ℕ)
    (ha : ∀ r : ℕ, r.Prime → 3 * r < 2 * n → (a r).Prime)
    (e : Equiv.Perm (Fin n))
    (he : ∀ i, odd_label_anchors a i ⊆ ((e i).val + 1).primeFactors)
    (G : SimpleGraph (Fin n))
    (h : ∃ f : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime ((f i).val + 1) ((f j).val + 1)) :
    ∃ g : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime (2 * (g i).val + 1) (2 * (g j).val + 1) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.trans e.symm, ?_⟩
  intro i j hij
  by_contra hg
  have hne : f.trans e.symm i ≠ f.trans e.symm j :=
    (f.trans e.symm).injective.ne hij.ne
  obtain ⟨r, hr, hb, hi, hj⟩ := odd_label_anchors_common a hne hg
  have hleft := Nat.dvd_of_mem_primeFactors (he _ hi)
  have hright := Nat.dvd_of_mem_primeFactors (he _ hj)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hleft hright
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨a r, ha r hr hb, hleft, hright⟩ (hf i j hij)
