import AFTD.Prelude
import AFTD.Kb.Tcs.IsAadFamily
import AFTD.Kb.Tcs.SubspacesPointDegreeBound
import AFTD.Kb.Tcs.AadQuotientSubmoduleFinrank
import AFTD.Kb.Tcs.AadQuotientNonzeroVectorDegreeLe
import AFTD.Kb.Tcs.IsPartialSpread

/-!
# aad_family_card_bound_div

Topic: combinatorics   Node: 0d408574869e

Provenance: formalization of a published result. Source: arXiv:2612.03583 Theorem 1.6

Let F be a finite field, and let V be a vector space over F. Let k and n be positive integers with 2 * k < n, and let r = n - 2 * k. Assume that r divides k and set t = k / r. Then every [n, k, t]-AAD family ℱ of k-dimensional subspaces of V has cardinality |ℱ| ≤ |F|^r + t + 1.
-/

open scoped Classical in
/-- Theorem 1.6: cardinality of an [n, k, t]_q-AAD family is at most q^r + t + 1 when r = n - 2k divides k. -/
theorem aad_family_card_bound_div
    {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    (n k r t : ℕ) (hk : 0 < k) (hn : 2 * k < n)
    (hr : r = n - 2 * k) (hdvd : r ∣ k) (ht : t = k / r)
    (ℱ : Finset (Submodule F V))
    (hAAD : is_aad_family n k t ℱ) :
    ℱ.card ≤ Fintype.card F ^ r + t + 1 := by
  have hAADc := hAAD
  obtain ⟨hfinV, hspread, _⟩ := hAAD
  rcases Nat.lt_or_ge 1 ℱ.card with hgt | hle
  · obtain ⟨U, hU⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hgt)
    have hr1 : 1 ≤ r := by omega
    have hkr : k = t * r := by rw [ht, Nat.div_mul_cancel hdvd]
    have hrt : r * t = k := by rw [ht]; exact Nat.mul_div_cancel' hdvd
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · rw [ht0] at hrt; simp at hrt; omega
      · exact htpos
    have hn_eq : n = (t + 1) * r + k := by
      have h2 : n = 2 * k + r := by omega
      rw [h2, hkr]; ring
    haveI : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by rw [hfinV]; omega)
    have hquotdim : Module.finrank F (V ⧸ U) = (t + 1) * r := by
      have hq := Submodule.finrank_quotient_add_finrank (R := F) (M := V) U
      have hdimU : Module.finrank F U = k := hspread.1 U hU
      omega
    let ι := ↥(ℱ.erase U)
    let V' : ι → Submodule F (V ⧸ U) := fun i => Submodule.map U.mkQ (i : Submodule F V)
    have hdim' : ∀ i : ι, Module.finrank F (V' i) = t * r := by
      intro i
      have hi_mem : (i : Submodule F V) ∈ ℱ := (Finset.mem_erase.mp i.2).2
      have hi_ne : (i : Submodule F V) ≠ U := (Finset.mem_erase.mp i.2).1
      show Module.finrank F (Submodule.map U.mkQ (i : Submodule F V)) = t * r
      rw [aad_quotient_submodule_finrank k ℱ hspread U (i : Submodule F V) hU hi_mem hi_ne.symm, hkr]
    have hdeg' : ∀ x : V ⧸ U, x ≠ 0 → (Finset.univ.filter (fun i : ι => x ∈ V' i)).card ≤ t := by
      intro x hx
      have hAADdeg := aad_quotient_nonzero_vector_degree_le n k t ℱ hAADc U hU x hx
      have key : (Finset.univ.filter (fun i : ι => x ∈ V' i)).card
          = (ℱ.filter (fun W => W ≠ U ∧ x ∈ Submodule.map U.mkQ W)).card := by
        let s : Finset ι := Finset.univ.filter (fun i => x ∈ V' i)
        let d : Finset (Submodule F V) := ℱ.filter (fun W => W ≠ U ∧ x ∈ Submodule.map U.mkQ W)
        change s.card = d.card
        refine Finset.card_bij (fun (i : ι) (_ : i ∈ s) => (i : Submodule F V)) ?_ ?_ ?_
        · intro a ha
          simp only [s, V', Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [d, Finset.mem_filter]
          exact ⟨(Finset.mem_erase.mp a.2).2, (Finset.mem_erase.mp a.2).1, ha⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          exact Subtype.ext heq
        · intro b hb
          simp only [d, Finset.mem_filter] at hb
          obtain ⟨hbmem, hbne, hbP⟩ := hb
          refine ⟨⟨b, ?_⟩, ?_, rfl⟩
          · rw [Finset.mem_erase]; exact ⟨hbne, hbmem⟩
          · simp only [s, V', Finset.mem_filter, Finset.mem_univ, true_and]; exact hbP
      rw [key]; exact hAADdeg
    have hbound := subspaces_point_degree_bound (F := F) (E := V ⧸ U) (ι := ι) r t hr1 ht1 hquotdim V' hdim' hdeg'
    have hcard : Fintype.card ι = ℱ.card - 1 := by
      dsimp only [ι]
      rw [Fintype.card_coe]
      exact Finset.card_erase_of_mem hU
    have hfin : ℱ.card - 1 ≤ Fintype.card F ^ r + t := by rw [← hcard]; exact hbound
    omega
  · exact le_trans hle (Nat.le_add_left 1 _)
