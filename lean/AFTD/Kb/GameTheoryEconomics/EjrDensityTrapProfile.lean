import AFTD.Prelude

/-!
# ejr_density_trap_profile

Topic: social_choice   Node: 45ac1b74422e

Provenance: helper lemma. Step towards ejr_committee_monotone_chain_exists, OP-22, arXiv:2007.01795 open questions Q2. Maximum density route from memory 4342.

There is an approval profile on 54 voters and 14 candidates with six base candidates numbered 0 through 5. While only base candidates are chosen, the remaining bases have respectively 13,13,7,7,7,7 unrepresented supporters. Every other candidate has 12 supporters, with at most six unrepresented after the first two bases. There are four disjoint pairs of nonbase candidates, each with twelve voters approving the pair and at most one other candidate.
-/

namespace EJRGadget
open Finset

private def root (i : Fin 54) : Fin 14 :=
  ⟨if i.val < 48 then if i.val % 12 < 6 then i.val / 24 else i.val / 12 + 2 else i.val-48,
    by split_ifs <;> omega⟩

private def pair (j : Fin 4) : Finset (Fin 14) :=
  {⟨6+2*j.val, by omega⟩,⟨7+2*j.val, by omega⟩}

private def approvals (i : Fin 54) : Finset (Fin 14) :=
  insert (root i) (if h : i.val < 48 then pair ⟨i.val / 12,by omega⟩ else ∅)

private theorem base_mem (i : Fin 54) (c : Fin 14) (hc : c.val < 6) :
    c ∈ approvals i ↔ c = root i := by
  unfold approvals
  rw [mem_insert]
  refine or_iff_left ?_
  split
  · simp only [pair,mem_insert,mem_singleton,Fin.ext_iff]
    omega
  · exact notMem_empty _

set_option maxHeartbeats 1500000 in
private theorem counts :
    ∀ c : Fin 14,
      (univ.filter (fun i : Fin 54 => c ∈ approvals i)).card =
      (if c.val < 2 then 13 else if c.val < 6 then 7 else 12) ∧
      (6 ≤ c.val → (univ.filter (fun i : Fin 54 =>
        c ∈ approvals i ∧ 2 ≤ (root i).val)).card ≤ 6) := by
  intro c
  fin_cases c <;> decide

end EJRGadget

open Finset EJRGadget
set_option maxHeartbeats 800000 in

theorem ejr_density_trap_profile :
    ∃ A : Fin 54 → Finset (Fin 14),
      (∀ (W : Finset (Fin 14)) (c : Fin 14), c.val < 6 → c ∉ W → (∀ x ∈ W, x.val < 6) →
        (univ.filter (fun i => c ∈ A i ∧ (A i ∩ W).card < 1)).card =
          if c.val < 2 then 13 else 7) ∧
      (∀ c : Fin 14, 6 ≤ c.val → (univ.filter (fun i => c ∈ A i)).card = 12) ∧
      (∀ (W : Finset (Fin 14)) (c : Fin 14), 6 ≤ c.val → (∀ x : Fin 14, x.val < 2 → x ∈ W) →
        (univ.filter (fun i => c ∈ A i ∧ (A i ∩ W).card < 1)).card ≤ 6) ∧
      ∃ T : Fin 4 → Finset (Fin 14), (∀ j, (T j).card = 2) ∧
        (∀ j, ∀ c ∈ T j, 6 ≤ c.val) ∧ (∀ j k, j ≠ k → Disjoint (T j) (T k)) ∧
        ∀ j, ∃ G : Finset (Fin 54), G.card = 12 ∧
          ∀ i ∈ G, T j ⊆ A i ∧ (A i \ T j).card ≤ 1 := by
  refine ⟨approvals, ?_, ?_, ?_, pair, ?_, ?_, ?_, ?_⟩
  · intro W c hc miss hW
    have e : univ.filter (fun i => c ∈ approvals i ∧ (approvals i ∩ W).card < 1) =
        univ.filter (fun i => c ∈ approvals i) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      refine and_iff_left_of_imp ?_
      intro hi
      have z : approvals i ∩ W = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨ha,hw⟩ := mem_inter.mp hx
        have eq := ((base_mem i c hc).mp hi).trans ((base_mem i x (hW x hw)).mp ha).symm
        exact miss (eq.symm ▸ hw)
      simp [z]
    rw [e,(counts c).1,if_pos hc]
  · intro c hc
    rw [(counts c).1,if_neg (by omega),if_neg (by omega)]
  · intro W c hc a
    refine le_trans (card_le_card ?_) ((counts c).2 hc)
    intro i hi
    obtain ⟨u,ap,lo⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨u,ap,?_⟩
    by_contra! h
    have p : (approvals i ∩ W).Nonempty :=
      ⟨root i,mem_inter.mpr ⟨mem_insert_self _ _,a _ h⟩⟩
    exact (Nat.not_lt_of_le (card_pos.mpr p)) lo
  · intro j
    unfold pair
    rw [card_insert_of_notMem,card_singleton]
    simp only [mem_singleton,Fin.ext_iff]
    omega
  · intro j c hc
    simp only [pair,mem_insert,mem_singleton,Fin.ext_iff] at hc
    omega
  · intro j k ne
    refine disjoint_left.mpr ?_
    intro x a b
    simp only [pair,mem_insert,mem_singleton,Fin.ext_iff] at a b
    omega
  · intro j
    let G := univ.filter fun i : Fin 54 => i.val / 12 = j.val
    refine ⟨G,?_,?_⟩
    · unfold G
      fin_cases j <;> decide
    intro i hi
    have eq := (mem_filter.mp hi).2
    have lt : i.val < 48 := by omega
    have ep : approvals i = insert (root i) (pair j) := by
      unfold approvals
      rw [dif_pos lt, show (⟨i.val/12,by omega⟩ : Fin 4) = j from Fin.ext eq]
    rw [ep]
    refine ⟨subset_insert _ _, le_trans (card_le_card ?_) (card_singleton (root i)).le⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact mem_singleton.mpr ((mem_insert.mp h₁).resolve_right h₂)
