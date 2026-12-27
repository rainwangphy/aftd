import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxUpper

/-!
# slow_color_half_challenge_lift

Topic: combinatorial_games   Node: e13a0b311562

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

Lifting a charged strategy on W to W with one more vertex a. When D covers all neighbors of a in W, a costs its last mark and at most another half point per target beyond the given potential.
-/

open Finset in
theorem slow_color_half_challenge_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W D : Finset V) (a : V) (ha : a ∉ W)
    (hN : ∀ x ∈ W, G.Adj x a → x ∈ D)
    (P : Finset V → ℕ)
    (normal : ∀ T ⊆ W, ∀ M ⊆ T, M.Nonempty →
      ∃ I : Finset V, I ⊆ M ∧ I.Nonempty ∧ G.IsIndepSet (I : Set V) ∧
        2*M.card + P (T \ I) ≤ P T)
    (challenge : ∀ T ⊆ W, ∀ M ⊆ T,
      ∃ I : Finset V, I ⊆ M ∧ G.IsIndepSet (I : Set V) ∧
        (if Disjoint I D then
          ∀ n : ℕ, ∀ h : (T \ I).card ≤ n,
            2*M.card + 2 * sumColorCost.aux G n (T \ I) h ≤ P T
         else 2*M.card + 1 + P (T \ I) ≤ P T)) :
    ∀ (n : ℕ) (S : Finset V), S ⊆ W → ∀ hn : (insert a S).card ≤ n,
      2 * sumColorCost.aux G n (insert a S) hn ≤ P S + 2 + (S ∩ D).card := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hs hn
    have := card_pos.mpr (insert_nonempty a S)
    omega
  | succ n ih =>
    intro S hs hn
    have na : a ∉ S := fun h => ha (hs h)
    obtain ⟨M,hm,me,worst⟩ := slow_color_aux_upper G (insert a S) n hn (insert_nonempty a S)
    have sub : M.erase a ⊆ S := by
      intro x hx
      obtain ⟨hxa,hxm⟩ := mem_erase.mp hx
      exact (mem_insert.mp (hm hxm)).resolve_left hxa
    have cont (I : Finset V) (hi : I ⊆ M.erase a) (ie : I.Nonempty)
        (ii : G.IsIndepSet (I : Set V)) :
        2 * sumColorCost.aux G (n+1) (insert a S) hn ≤
          2 * M.card + (P (S \ I) + 2 + ((S \ I) ∩ D).card) := by
      have im := hi.trans (erase_subset _ _)
      have ni : a ∉ I := fun h => (mem_erase.mp (hi h)).1 rfl
      have small : (insert a S \ I).card ≤ n := by
        have lt := card_lt_card (sdiff_ssubset (im.trans hm) ie)
        omega
      have eq : insert a S \ I = insert a (S \ I) := by
        ext x
        simp only [mem_sdiff,mem_insert]
        by_cases hx : x = a
        · subst x; simp [ni]
        · simp [hx]
      have sm : (insert a (S \ I)).card ≤ n := by rwa [← eq]
      have b := worst I im ie ii small
      simp only [eq] at b
      have c := ih (S \ I) (sdiff_subset.trans hs) sm
      omega
    by_cases am : a ∈ M
    · obtain ⟨I,hi,ii,price⟩ := challenge S hs (M.erase a) sub
      have mc := card_erase_add_one am
      split at price
      next dj =>
        have im : insert a I ⊆ M := insert_subset am (hi.trans (erase_subset _ _))
        have cross : ∀ x ∈ I, ¬ G.Adj x a := by
          intro x hx adj
          exact disjoint_left.mp dj hx (hN x (hs (sub (hi hx))) adj)
        have ii' : G.IsIndepSet (insert a I : Finset V) := by
          intro x hx y hy ne
          rcases mem_insert.mp hx with hxa|hxi <;> rcases mem_insert.mp hy with hya|hyi
          · exact (ne (hxa.trans hya.symm)).elim
          · subst x; exact fun h => cross _ hyi h.symm
          · subst y; exact cross _ hxi
          · exact ii hxi hyi ne
        have sm : (insert a S \ insert a I).card ≤ n := by
          have lt := card_lt_card (sdiff_ssubset (im.trans hm) (insert_nonempty _ _))
          omega
        have eq : insert a S \ insert a I = S \ I := by
          ext x
          by_cases hx : x = a
          · subst x; simp [na]
          · simp [hx]
        have hsi : (S \ I).card ≤ n := by rwa [← eq]
        have b := worst (insert a I) im (insert_nonempty _ _) ii' sm
        simp only [eq] at b
        have c := price n hsi
        omega
      next hit =>
        obtain ⟨x,hx,xd⟩ := not_disjoint_iff.mp hit
        have b := cont I hi ⟨x,hx⟩ ii
        have small : (S \ I) ∩ D ⊂ S ∩ D := by
          refine ⟨inter_subset_inter sdiff_subset Subset.rfl,?_⟩
          intro h
          exact (mem_sdiff.mp (mem_inter.mp (h (mem_inter.mpr ⟨sub (hi hx),xd⟩))).1).2 hx
        have c := card_lt_card small
        omega
    · have ms : M ⊆ S := by simpa only [erase_eq_of_notMem am] using sub
      obtain ⟨I,hi,ie,ii,price⟩ := normal S hs M ms me
      have b := cont I (by simpa only [erase_eq_of_notMem am] using hi) ie ii
      have c := card_le_card (show (S \ I) ∩ D ⊆ S ∩ D from
        inter_subset_inter sdiff_subset Subset.rfl)
      omega
