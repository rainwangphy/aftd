import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_square_exclusive_pairs

Topic: fair_division   Node: 894a4eadb2d4

Provenance: helper lemma. OP-4106, IN-3060. Toward subadditive_half_mms_five. Compare arXiv:2502.05141, arXiv:2612.31277 §4, the 34-good result 2026-12-27-op-4106-2, subadditive_half_mms_five_41 and subadditive_half_mms_five_eight_on_three. See state/campaigns/subadditive_half_mms_five/ten.md. Last incidence step for mms_five_or_five_five.

Four sets and at most three available class labels with monotone self-dual rules are given. At most one available label accepts each union of a pair of distinct sets. It is impossible that every such pair has an accepting label whose class avoids both remaining sets.
-/

theorem mms_square_exclusive_pairs {α : Type} [DecidableEq α]
    (X : Fin 4 → Finset α) (C : Fin 5 → Finset α) (R : Fin 5 → Finset α → Prop)
    (hr : ∀ l, mms_self_dual (C l) (R l))
    (L : Finset (Fin 5)) (small : L.card ≤ 3)
    (unique : ∀ i j, i ≠ j → ∀ u ∈ L, ∀ v ∈ L,
      R u (X i ∪ X j) → R v (X i ∪ X j) → u = v)
    (all : ∀ i j, i ≠ j → ∃ l ∈ L, R l (X i ∪ X j) ∧
      ∀ k, k ≠ i → k ≠ j → Disjoint (C l) (X k)) : False := by
  classical
  -- A label accepting a single slot must be chosen for every pair through it.
  -- In particular its class misses every other slot.
  have avoid : ∃ i : Fin 4, ∀ j, j ≠ i → ∀ l ∈ L, ¬ R l (X j) := by
    by_cases hit : ∃ i : Fin 4, ∃ l ∈ L, R l (X i)
    · obtain ⟨i, l, hl, wi⟩ := hit
      refine ⟨i, ?_⟩
      intro j ji m hm wj
      have lm : l = m := unique i j ji.symm l hl m hm
        ((hr l).1 _ _ Finset.subset_union_left wi)
        ((hr m).1 _ _ Finset.subset_union_right wj)
      subst m
      have fresh : ∀ x y : Fin 4, ∃ z : Fin 4, z ≠ x ∧ z ≠ y := by decide
      obtain ⟨k, ki, kj⟩ := fresh i j
      obtain ⟨u, hu, wu, off⟩ := all i k ki.symm
      have lu : l = u := unique i k ki.symm l hl u hu
        ((hr l).1 _ _ Finset.subset_union_left wi) wu
      subst u
      have h0 : R l ∅ := by
        refine (hr l).1 (C l ∩ X j) ∅ ?_ ((mms_self_dual_local (hr l) _).mpr wj)
        intro x hx
        obtain ⟨hc, hj⟩ := Finset.mem_inter.mp hx
        exact (Finset.disjoint_left.mp (off j ji kj.symm) hc hj).elim
      exact ((hr l).2 ∅).mp h0 ((hr l).1 _ _ (Finset.empty_subset _) h0)
    · exact ⟨0, fun j _ l hl w => hit ⟨j, l, hl, w⟩⟩
  obtain ⟨a, no⟩ := avoid
  -- If a pair starts at a nonwinning slot then its label must touch the other slot.
  have diff (i j : Fin 4) (ia : i ≠ a) (u v : Fin 5) (hu : u ∈ L)
      (win : R u (X i ∪ X j)) (off : Disjoint (C v) (X j)) : u ≠ v := by
    intro eq
    subst v
    apply no i ia u hu
    refine (hr u).1 (C u ∩ (X i ∪ X j)) (X i) ?_ ((mms_self_dual_local (hr u) _).mpr win)
    intro x hx
    obtain ⟨hc, h⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_union.mp h).resolve_right (Finset.disjoint_left.mp off hc)
  have rest : ∀ i : Fin 4, ∃ b c d : Fin 4,
      b ≠ i ∧ c ≠ i ∧ d ≠ i ∧ b ≠ c ∧ c ≠ d ∧ d ≠ b := by decide
  obtain ⟨b, c, d, ba, ca, da, bc, cd, db⟩ := rest a
  -- Orient the triangle cyclically. Each second slot is absent from the next pair.
  obtain ⟨u, hu, wu, _⟩ := all b a ba
  obtain ⟨v, hv, wv, ov⟩ := all b c bc
  obtain ⟨w, hw, ww, ow⟩ := all d b db
  obtain ⟨t, ht, wt, ot⟩ := all c d cd
  have uv := diff b a ba u v hu wu (ov a ba.symm ca.symm)
  have uw := diff b a ba u w hu wu (ow a da.symm ba.symm)
  have ut := diff b a ba u t hu wu (ot a ca.symm da.symm)
  have vw := diff b c ba v w hv wv (ow c cd bc.symm)
  have wt' := diff d b da w t hw ww (ot b bc db.symm)
  have vt := (diff c d ca t v ht wt (ov d db cd.symm)).symm
  have sub : ({u, v, w, t} : Finset (Fin 5)) ⊆ L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
    · exact ht
  have nu : u ∉ ({v, w, t} : Finset (Fin 5)) := by simp [uv, uw, ut]
  have nv : v ∉ ({w, t} : Finset (Fin 5)) := by simp [vw, vt]
  have nw : w ∉ ({t} : Finset (Fin 5)) := by simp [wt']
  have bound := (Finset.card_le_card sub).trans small
  rw [Finset.card_insert_of_notMem nu, Finset.card_insert_of_notMem nv,
    Finset.card_insert_of_notMem nw, Finset.card_singleton] at bound
  omega
