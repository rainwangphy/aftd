import AFTD.Prelude
import AFTD.Kb.Tcs.KneserTailShadowRatio

/-!
# kneser_tail_cross_loss

Topic: combinatorics   Node: 8194424fec43

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

For cross-intersecting families F of a-sets and G of b-sets of Fin m with a+b ≤ m, suppose |F| is strictly larger than binomial(m,a) minus binomial(m−1,a). Then |G| ≤ binomial(m,b) minus binomial(m−1,b), and |G| times binomial(m−1,a) is at most (binomial(m,a) minus |F|) times (binomial(m,b) minus binomial(m−1,b)).
-/

open Finset in
open scoped FinsetFamily in
theorem kneser_tail_cross_loss {m a b : ℕ} (hab : a+b ≤ m)
    (F G : Finset (Finset (Fin m))) (hf : (F : Set (Finset (Fin m))).Sized a)
    (hg : (G : Set (Finset (Fin m))).Sized b)
    (hc : ∀ X ∈ F, ∀ Y ∈ G, ¬Disjoint X Y)
    (hbig : m.choose a - (m-1).choose a < F.card) :
    G.card ≤ m.choose b - (m-1).choose b ∧
    G.card * (m-1).choose a ≤ (m.choose a - F.card) * (m.choose b - (m-1).choose b) := by
  by_cases hb : b = 0
  · have h : G = ∅ := by
      obtain ⟨X,hX⟩ := card_pos.mp (show 0 < F.card by omega)
      refine eq_empty_iff_forall_notMem.mpr fun Y hy => hc X hX Y hy ?_
      rw [card_eq_zero.mp ((hg hy).trans hb)]
      exact disjoint_empty_right _
    simp [h]
  have hco : (Gᶜˢ : Set (Finset (Fin m))).Sized (m-b) := by simpa using hg.compls
  let K := ∂^[m-b-a] Gᶜˢ
  have hdis : Disjoint F K := by
    refine disjoint_left.mpr fun X hX hz => ?_
    obtain ⟨Y,hY,sub,_⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hz
    exact hc X hX _ (mem_compls.mp hY) (disjoint_of_subset_left sub disjoint_compl_right)
  have hk : (K : Set (Finset (Fin m))).Sized a := by
    have h := hco.shadow_iterate (k := m-b-a)
    rwa [show m-b-(m-b-a)=a by omega] at h
  have incl : F ∪ K ⊆ powersetCard a (univ : Finset (Fin m)) := by
    intro X hx
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_union.mp hx).elim (fun h => hf h) (fun h => hk h)⟩
  have hsum := card_le_card incl
  rw [card_union_of_disjoint hdis,card_powersetCard,card_univ,Fintype.card_fin] at hsum
  have eq : m.choose b - (m-1).choose b = (m-1).choose (m-b) := by
    rw [Nat.choose_symm_of_eq_add (show m-1 = m-b + (b-1) by omega)]
    have e : m.choose b = (m-1).choose (b-1) + (m-1).choose b := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ m by omega),
        Nat.sub_add_cancel (show 1 ≤ b by omega)] using Nat.choose_succ_succ (m-1) (b-1)
    omega
  rw [eq]
  have bound := kneser_tail_shadow_ratio (show m-b < m by omega) (show m-b-a ≤ m-b by omega)
    Gᶜˢ hco
  rw [card_compls,show m-b-(m-b-a)=a by omega] at bound
  change _ ≤ K.card * _ at bound
  have hg' : G.card ≤ (m-1).choose (m-b) := by
    by_contra! h
    rw [min_eq_right h.le, mul_comm] at bound
    have := Nat.le_of_mul_le_mul_right bound (Nat.choose_pos (show m-b ≤ m-1 by omega))
    omega
  rw [min_eq_left hg'] at bound
  exact ⟨hg', bound.trans (Nat.mul_le_mul_right _ (by omega))⟩
