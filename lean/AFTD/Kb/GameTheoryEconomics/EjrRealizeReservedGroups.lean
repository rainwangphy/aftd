import AFTD.Prelude

/-!
# ejr_realize_reserved_groups

Topic: social_choice   Node: bbbdf6182d61

Provenance: helper lemma. OP-22, arXiv:2007.01795 open question 2. Compare arXiv:2302.01989 Propositions 7 and 8 for single-size charging and the adjacent-size guarantee, and arXiv:2612.35194 pp. 2–3 for the open ranking question. The contribution here is a single fixed payment across many deadlines after crediting promised approvals.

Given an initial committee and a sequence of voter sets, there are nested candidate sets after j steps using at most j extra seats. For each voter they realize every lower bound starting within the initial approval count and increasing by at most one per step, where an increase requires membership in that step’s voter set and a new bound no larger than its common approval count.
-/

open Finset
set_option maxHeartbeats 1800000 in

theorem ejr_realize_reserved_groups {n m : ℕ} (A : Fin n → Finset (Fin m))
    (W : Finset (Fin m)) (S : ℕ → Finset (Fin n)) :
    ∃ V : ℕ → Finset (Fin m), Monotone V ∧ ∀ j, (V j).card ≤ W.card + j ∧
      ∀ i (u : ℕ → ℕ), u 0 ≤ (A i ∩ W).card →
        (∀ v < j, u (v+1) ≤ u v ∨ (i ∈ S v ∧ u (v+1) ≤ u v + 1 ∧
          u (v+1) ≤ (Finset.univ.filter fun c => ∀ w ∈ S v, c ∈ A w).card)) →
        u j ≤ (A i ∩ V j).card := by
  classical
  let C (v : ℕ) := univ.filter fun c => ∀ u ∈ S v, c ∈ A u
  have step (v : ℕ) (U : Finset (Fin m)) :
      ∃ D : Finset (Fin m), U ⊆ D ∧ D.card ≤ U.card + 1 ∧
        ∀ i ∈ S v, min (C v).card ((A i ∩ U).card + 1) ≤ (A i ∩ D).card := by
    by_cases h : C v ⊆ U
    · refine ⟨U,Subset.rfl,Nat.le_succ _,fun i hi => (min_le_left _ _).trans ?_⟩
      exact card_le_card (subset_inter (fun c hc => (mem_filter.mp hc).2 i hi) h)
    obtain ⟨c,hc,miss⟩ := not_subset.mp h
    refine ⟨insert c U,subset_insert ..,(card_insert_of_notMem miss).le,?_⟩
    intro i hi
    rw [inter_insert_of_mem ((mem_filter.mp hc).2 i hi),
      card_insert_of_notMem (fun e => miss (mem_inter.mp e).2)]
    exact min_le_right _ _
  choose next grow size progress using step
  let V := Nat.rec (motive := fun _ => Finset (Fin m)) W next
  have mono : Monotone V := monotone_nat_of_le_succ fun j => grow j (V j)
  refine ⟨V,mono,?_⟩
  intro j
  constructor
  · induction j with
    | zero => exact le_rfl
    | succ j ih => exact (size j (V j)).trans (Nat.add_le_add_right ih 1)
  intro i u start rule
  induction j with
  | zero => exact start
  | succ j ih =>
    have prior := ih (fun v vj => rule v (Nat.lt_succ_of_lt vj))
    rcases rule j (Nat.lt_succ_self _) with flat|⟨ij,inc,cap⟩
    · exact (flat.trans prior).trans (card_le_card (inter_subset_inter_left (grow j (V j))))
    exact (le_min cap (inc.trans (Nat.add_le_add_right prior 1))).trans (progress j (V j) i ij)
