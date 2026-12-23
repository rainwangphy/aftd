import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourLocalGap
import AFTD.Kb.GameTheoryEconomics.CondorcetFourFoldTruncation
import AFTD.Kb.GameTheoryEconomics.CondorcetFourFoldDiagramLoss
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonGateExpectation
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalRootSeparate
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSparseWindow

/-!
# not_not_condorcet_four_fold_gap_5198

Topic: social_choice   Node: a0d5648e1669

Provenance: original. Related work: refutes `not_condorcet_four_fold_gap_5198`

The statement `not_condorcet_four_fold_gap_5198` is false: Take 4800000 marks and use geometrically spaced cutoffs. Silencing the queried labels makes their independent gate decisions available even with shared descendants. Four layers of singleton charges bound the gap after the finite truncation and boundary errors. This only concerns the 5198 certificate in OP-4157. See IN-2582 and experiments 73999, 74000 and 74002.
-/

open Finset
set_option maxHeartbeats 5000000
namespace FoldFinish
lemma cutoffs (N : ℕ) : ∃ (b : ℕ) (t : Fin N → ℕ), 0 < b ∧
    (∀ i, 10000000*b ≤ t i) ∧ (∀ i, t i + 2*b ≤ 4*b*b) ∧
    (∀ i j, i < j → 8*t i + 8*b < t j) := by
  let b := 10000000*10^N
  let t (i : Fin N) := (10000000*10^i.val)*b
  have hb : 0 < b := by unfold b; positivity
  have lo (i) : 10000000*b ≤ t i :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨b,t,hb,lo,?_,?_⟩
  · intro i
    have h : t i ≤ b*b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) i.isLt.le))
    have h' : b ≤ b*b := Nat.le_mul_of_pos_right b hb
    rw [Nat.mul_assoc]
    omega
  · intro i j hij
    have u : (10000000*10^(i.val+1))*b ≤ t j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij))
    have mul : (10000000*10^(i.val+1))*b = 10*t i := by unfold t; rw [pow_succ];ring
    rw [mul] at u
    have := lo i
    omega

lemma count {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}
    (x : X) (t : Fin N → ℕ) (m : (X → Fin N) → ℕ)
    (fixed : ∀ u i, m (Function.update u x i) = m u) :
    (N:ℝ) * ((univ.filter fun u : X → Fin N => t (u x) ≤ m u).card:ℝ) =
    ∑ u, ((N:ℝ) - ((univ.filter (fun i => m u < t i)).card:ℝ)) := by
  let F (u : X → Fin N) : ℝ := if t (u x) ≤ m u then 1 else 0
  have e : (∑ u, F u) = ((univ.filter fun u : X → Fin N => t (u x) ≤ m u).card:ℝ) := by
    unfold F
    rw [←sum_filter]
    simp
  rw [←e,←FoldQuery.reset x F]
  apply sum_congr rfl
  intro u _
  let S := univ.filter (fun i => m u < t i)
  have eq (i : Fin N) : F (Function.update u x i) = if i ∈ S then 0 else 1 := by
    simp only [F,Function.update_self,fixed,S,mem_filter,mem_univ,true_and]
    split <;> split <;> first | rfl | omega
  simp_rw [eq]
  rw [FoldQuery.two]
  simp [S]

end FoldFinish

theorem not_not_condorcet_four_fold_gap_5198 : ¬ (¬ condorcet_four_local_gap 5198) := by
  classical
  intro deny
  apply deny
  obtain ⟨b,t,hb,lo,top,sep⟩ := FoldFinish.cutoffs 4800000
  obtain ⟨r,f,loc,fold,approx⟩ := condorcet_four_fold_truncation _ b hb t
  refine ⟨4800000,b,r,t,f,by decide,hb,top,fun i j hij => by have := sep i j hij; omega,
    loc,fold,?_⟩
  intro X fin dec c stable dag
  let U := X → Fin 4800000
  let M (u : U) := univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))
  let R (u : U) := f (fun p => u (c p))
  let T (u : U) := t (u (c []))
  let E := univ.filter (fun u : U => T u ≤ M u)
  have fixed (u : U) (i) : M (Function.update u (c []) i) = M u := by
    unfold M
    apply Finset.sup_congr rfl
    intro k _
    apply loc
    intro p hp
    exact Function.update_of_ne (condorcet_local_root_separate r c dag k p hp) _ _
  have bound : 4800000 * E.card ≤ Fintype.card U * 2494945 := by
    have h := condorcet_four_fold_diagram_loss hb t (fun i => by have := lo i; omega)
      sep f approx c stable dag
    have val : (4800000:ℝ) * E.card ≤ (Fintype.card U:ℝ)*2494945 :=
      (FoldFinish.count (c []) t M fixed).trans_le h
    exact_mod_cast val
  let hi (i : Fin 1000000) := (10*(i.val+1))*b
  let low (i) := hi i - 9*b
  have dis (i j) (ij : i < j) : hi i < low j := by
    have h : hi i+10*b ≤ hi j := by
      unfold hi
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      change i.val < j.val at ij
      omega
    unfold low
    omega
  obtain ⟨i,win⟩ := condorcet_rank_sparse_window M 1000000 (by decide) low hi dis
  let j := hi i
  have up : j ≤ 10000000*b := Nat.mul_le_mul_right b (by have := i.isLt;omega)
  have down : 10*b ≤ j := Nat.mul_le_mul_right b (by omega)
  refine ⟨j,by omega,fun k => up.trans (lo k),?_⟩
  let B := univ.filter fun u : U => low i ≤ M u ∧ M u ≤ hi i
  let C := univ.filter fun u : U => R u < j
  let D := univ.filter fun u : U => M u + 9*b < j
  have cover : C ⊆ E ∪ B ∪ D := by
    intro u hu
    have hr : R u < j := (mem_filter.mp hu).2
    by_cases he : T u ≤ M u
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩))
    by_cases hd : M u + 9*b < j
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
    let z := min (M u) (2*T u - M u)
    have hfold : Nat.dist (R u) (min (4*b*b) (z+8*b-z/b)) ≤ b := fold (fun p => u (c p))
    have htop : T u + 2*b ≤ 4*b*b := top _
    have eqz : z = M u := by unfold z;omega
    have dm : M u/b ≤ 4*b := Nat.div_le_of_le_mul (by rw [mul_comm b (4*b)];omega)
    rw [eqz] at hfold
    unfold Nat.dist at hfold
    have : M u < R u := by omega
    apply mem_union_left
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change j-9*b ≤ M u ∧ M u ≤ j
    omega
  have h : C.card ≤ E.card+B.card+D.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le E B) _))
  change 1000000 * B.card ≤ Fintype.card U at win
  change 10000*C.card ≤ 5198*Fintype.card U + 10000*D.card
  omega
