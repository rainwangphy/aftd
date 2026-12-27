import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrReserveExample
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_reserve_active_bounds

Topic: social_choice   Node: 81ab31d6cc36

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

In the reserve example, at each prefix of length k at most four and target t at most 18, a member of an entirely unsatisfied t-cohesive group for a positive demand is among the first fourteen voters and t is at least five. At five the member lies in one of the four groups whose initial candidate is missing. Before nine demand is at most one, and before eighteen it is at most two.
-/

namespace EJRReserveBounds

open Finset

private def resBackers (c : Fin 18) : Finset (Fin 18) :=
  univ.filter fun v => c ∈ ejr_reserve_example v

set_option maxHeartbeats 1600000 in
private theorem resSize (c : Fin 18) :
    (resBackers c).card ≤ 4 ∧ ((resBackers c).card = 4 → 4 ≤ c.val ∧ c.val < 12) := by
  fin_cases c <;> decide

private def resOuter (j : Fin 4) : Fin 18 := ⟨6+2*j.val,by omega⟩
private def resInner (j : Fin 4) : Fin 18 := ⟨2*(j.val%3),by omega⟩
private def resSingle (j : Fin 4) : Fin 18 := ⟨j.val,by omega⟩

set_option maxHeartbeats 1200000 in
private theorem resPair (j : Fin 4) :
    (ejr_reserve_example (resOuter j) ∩ ejr_reserve_example (resInner j)).card ≤ 2 ∧
      resSingle j ∈ ejr_reserve_example (resOuter j) := by
  fin_cases j <;> decide

private theorem resShape (c : Fin 18) (hc : (resBackers c).card = 4) :
    ∃ j : Fin 4, ∀ v : Fin 18, v ∈ resBackers c ↔
      6+2*j.val ≤ v.val ∧ v.val < 8+2*j.val ∨
      2*(j.val%3) ≤ v.val ∧ v.val < 2*(j.val%3)+2 := by
  obtain ⟨h₁,h₂⟩ := (resSize c).2 hc
  refine ⟨⟨(c.val-4)/2, by omega⟩, fun v => ?_⟩
  simp only [resBackers, ejr_reserve_example, mem_filter, mem_univ, true_and,
    if_neg (Nat.not_lt.mpr h₁), if_pos h₂]

end EJRReserveBounds

open Finset EJRReserveBounds in

theorem ejr_reserve_active_bounds (k t l : ℕ) (_hk : k ≤ 4) (ht : t ≤ 18) (hl : 1 ≤ l)
    (G : Finset (Fin 18)) (co : is_ejr_cohesive_group ejr_reserve_example t l G)
    (low : ∀ i ∈ G, (ejr_reserve_example i ∩
      (Finset.univ.filter (fun c : Fin 18 => c.val < k))).card < l)
    (i : Fin 18) (hi : i ∈ G) :
    i.val < 14 ∧ 5 ≤ t ∧
    (t = 5 → (∃ j : Fin 4, k ≤ j.val ∧
      (6+2*j.val ≤ i.val ∧ i.val < 8+2*j.val ∨
        2*(j.val%3) ≤ i.val ∧ i.val < 2*(j.val%3)+2))) ∧
    (t < 9 → l ≤ 1) ∧ (t < 18 → l ≤ 2) := by
  obtain ⟨quota,common⟩ := co
  obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < l from hl) common)
  have sub : G ⊆ resBackers c := fun v hv =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2 v hv⟩
  have valid : i.val < 14 := by
    have h := (mem_filter.mp hc).2 i hi
    simp only [ejr_reserve_example, mem_filter, mem_univ, true_and] at h
    split_ifs at h <;> omega
  have small := (resSize c).1
  have g4 := (card_le_card sub).trans small
  have cost := quota.trans (Nat.mul_le_mul_right t g4)
  have need (h : G.card ≤ 3) : l*18 ≤ 3*t := quota.trans (Nat.mul_le_mul_right t h)
  -- A four-voter group contains both endpoint voters of a common pair.
  have full (h : G.card = 4) :
      l ≤ 2 ∧ (l = 1 → ∃ j : Fin 4, k ≤ j.val ∧
        (6+2*j.val ≤ i.val ∧ i.val < 8+2*j.val ∨
          2*(j.val%3) ≤ i.val ∧ i.val < 2*(j.val%3)+2)) := by
    have eq : G = resBackers c := eq_of_subset_of_card_le sub (small.trans h.ge)
    obtain ⟨j,hj⟩ := resShape c (eq ▸ h)
    have describe (v : Fin 18) : v ∈ G ↔
        6+2*j.val ≤ v.val ∧ v.val < 8+2*j.val ∨
        2*(j.val%3) ≤ v.val ∧ v.val < 2*(j.val%3)+2 := by
      rw [eq]
      exact hj v
    have ho : resOuter j ∈ G := (describe _).mpr (.inl (by simp only [resOuter]; omega))
    have hn : resInner j ∈ G := (describe _).mpr (.inr (by simp only [resInner]; omega))
    refine ⟨common.trans ((card_le_card ?_).trans (resPair j).1), ?_⟩
    · intro d hd
      have hd' := (mem_filter.mp hd).2
      exact mem_inter.mpr ⟨hd' _ ho,hd' _ hn⟩
    · intro one
      refine ⟨j, ?_, (describe i).mp hi⟩
      by_contra! hlt
      have pos := card_pos.mpr (show (ejr_reserve_example (resOuter j) ∩
          (univ.filter (fun d : Fin 18 => d.val < k))).Nonempty from
        ⟨resSingle j,mem_inter.mpr ⟨(resPair j).2,mem_filter.mpr ⟨mem_univ _,hlt⟩⟩⟩)
      have := low _ ho
      omega
  refine ⟨valid,by omega,?_,by omega,?_⟩
  · intro h
    have four : G.card = 4 := by
      by_contra hne
      have := need (by omega)
      omega
    exact (full four).2 (by omega)
  · intro h
    by_cases he : G.card = 4
    · exact (full he).1
    · have := need (by omega)
      omega
