import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourLocalGap
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalRootSeparate
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalTransitionWindow
import AFTD.Kb.GameTheoryEconomics.CondorcetFourOppositionOfLocalRule

/-!
# condorcet_four_opposition_of_fold_gap

Topic: social_choice   Node: 46ee6c09d1ab

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

For q below 9998 a local fold gap certificate with parameter q produces a finite election in which each committee of up to four has opposition at least (9998−q)/10000. Thus q = 4998 suffices to refute the four-seat conjecture.
-/

open Finset
set_option maxHeartbeats 4000000

theorem condorcet_four_opposition_of_fold_gap
    {q : ℕ} (hq : q < 9998) (h : condorcet_four_local_gap q) :
    ∃ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ x, x ∉ S ∧
        (9998-q) * n ≤ 10000 * (Finset.univ.filter fun v => ∀ y ∈ S, P v x < P v y).card := by
  classical
  obtain ⟨N,b,r,t,f,hN,hb,top,sep,loc,approx,gap⟩ := h
  apply condorcet_four_opposition_of_local_rule _ _ r N (by omega) (by omega) (by omega) f loc
  intro X fin dec c stable dag
  obtain ⟨j,hj,below,bound⟩ := gap X c stable dag
  let V := X → Fin N
  let R (u : V) := f (fun p => u (c p))
  let S (u : V) (i : Fin 4) := f (fun p => u (c (i::p)))
  let M (u : V) := univ.sup (S u)
  let T (u : V) := t (u (c []))
  let A := univ.filter (fun u : V => ∀ i, S u i < R u)
  let B := univ.filter (fun u : V => T u ≤ M u ∧ M u ≤ 2*T u)
  let C := univ.filter (fun u : V => R u < j)
  let E := univ.filter (fun u : V => M u + 9*b < j)
  change 10000 * C.card ≤ q * Fintype.card V + 10000 * E.card at bound
  have fresh : ∀ (u : V) i, M (Function.update u (c []) i) = M u := by
    intro u i
    apply congrArg (fun g : Fin 4 → ℕ => univ.sup g)
    funext k
    apply loc
    intro p hp
    exact Function.update_of_ne (condorcet_local_root_separate r c dag k p hp) _ _
  have rare : 10000 * B.card ≤ Fintype.card V :=
    (Nat.mul_le_mul_right _ hN).trans (condorcet_local_transition_window _ t sep M fresh)
  have cover : univ ⊆ A ∪ B ∪ (C \ E) := by
    intro u _
    let m := M u
    let z := min m (2*T u - m)
    have hfold : Nat.dist (R u) (min (4*b*b) (z+8*b-z/b)) ≤ b :=
      approx (fun p => u (c p))
    unfold Nat.dist at hfold
    have hi : T u + 2*b ≤ 4*b*b := top _
    by_cases low : m < T u
    · have e : z = m := by unfold z; omega
      have dm : m / b ≤ 4*b := Nat.div_le_of_le_mul (by rw [mul_comm b (4*b)]; omega)
      have win : m < R u := by rw [e] at hfold; omega
      refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
      intro i
      exact lt_of_le_of_lt (Finset.le_sup (f:=S u) (mem_univ i)) win
    by_cases mid : m ≤ 2*T u
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,le_of_not_gt low,mid⟩))
    have zero : z = 0 := by unfold z; omega
    rw [zero,Nat.zero_div] at hfold
    apply mem_union_right
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,?_⟩
    intro hu
    have lo : m + 9*b < j := (mem_filter.mp hu).2
    have : j ≤ T u := below _
    omega
  have sub : E ⊆ C := by
    intro u hu
    have lo : M u + 9*b < j := (mem_filter.mp hu).2
    let z := min (M u) (2*T u - M u)
    have hfold : Nat.dist (R u) (min (4*b*b) (z+8*b-z/b)) ≤ b :=
      approx (fun p => u (c p))
    have : z ≤ M u := min_le_left _ _
    unfold Nat.dist at hfold
    have hz := Nat.sub_le (z + 8*b) (z/b)
    have h : R u < j := by omega
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  have all : Fintype.card V ≤ A.card + B.card + (C \ E).card := by
    rw [← card_univ]
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le A B) _))
  have sum := card_sdiff_add_card_eq_card sub
  change (9998 - q + 1) * Fintype.card V ≤ 10000 * A.card
  rw [Nat.add_mul,Nat.sub_mul,Nat.one_mul]
  have le := Nat.mul_le_mul_right (Fintype.card V) hq.le
  omega
