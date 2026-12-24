import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourFractionalGraph
import AFTD.Kb.GameTheoryEconomics.NotNotCondorcetFourFoldGap5198
import AFTD.Kb.GameTheoryEconomics.CondorcetFourLocalGap
import AFTD.Kb.GameTheoryEconomics.CondorcetFourFoldTruncation
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalRootSeparate
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSparseWindow
import AFTD.Kb.GameTheoryEconomics.CondorcetFourOppositionOfFoldGap
import AFTD.Kb.GameTheoryEconomics.CondorcetPrunedClockDistance
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSilencedScores

/-!
# condorcet_four_opposition_ge_97_200

Topic: social_choice   Node: 609fe7d08508

Provenance: original. Related work: OP-4157, IN-2704. Independent extension of the adaptive scan by interpolation of slot prices with simultaneous roles at three levels. Experiments 76947, 76955 and 76962. See state/campaigns/condorcet_four_tools/fractional_scan.md and the AFTD tool condorcet_fractional_scan. Related bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133 . The campaign previously verified 12/25 and then 2417/5000. A higher numerical value is listed at https://www.cs.toronto.edu/~nisarg/publication.html without a public proof located as of 2026-12-24.

There is a finite election with strict rankings and at least one voter in which every committee of at most four candidates has an outsider ranked above all its members by at least 97/200 of the voters.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset
set_option maxHeartbeats 4000000

lemma LinkedScan.diagram
    {X : Type} [Fintype X] [DecidableEq X] {b r : ℕ} (hb : 0 < b)
    (t : Fin 100000000000 → ℕ) (lo : ∀ i, 0 < t i)
    (sep : ∀ i j, i < j → 8*t i + 8*b < t j)
    (f : (List (Fin 4) → Fin 100000000000) → ℕ)
    (approx : ∀ (u : List (Fin 4) → Fin 100000000000) (s : List (Fin 4) → ℕ),
        (∀ p, s p ≤ 4*b*b) →
        (∀ p, p.length < r →
          let m := univ.sup fun i : Fin 4 => s (p ++ [i])
          let z := min m (2*t (u p)-m)
          s p = min (4*b*b) (z+8*b-z/b)) →
        Nat.dist (f u) (s []) ≤ b)
    (c : List (Fin 4) → X)
    (stable : ∀ p w : List (Fin 4), p.length ≤ r → w.length ≤ r → c p = c w →
      ∀ i, c (p ++ [i]) = c (w ++ [i]))
    (dag : ∀ W : Finset X, W.Nonempty → (∀ x ∈ W, ∃ p : List (Fin 4), p.length ≤ r+1 ∧ c p = x) →
      ∃ x ∈ W, ∀ p : List (Fin 4), p.length ≤ r → c p ∈ W → ∀ i, c (p ++ [i]) ≠ x) :
    let M (u : X → Fin 100000000000) := univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))
    (∑ u, (100000000000 - ((univ.filter (fun i => M u < t i)).card:ℝ))) ≤
      (Fintype.card (X → Fin 100000000000):ℝ)*51476464025 := by
  classical
  intro M
  let live (x : X) := ∃ p : List (Fin 4), p.length ≤ r ∧ c p = x
  let H := univ.filter (fun x => ¬live x)
  let ch (x : X) : Finset X :=
    if h : live x then univ.image (fun i : Fin 4 => c (h.choose ++ [i])) else ∅
  have chp (p : List (Fin 4)) (hp : p.length ≤ r) :
      ch (c p) = univ.image (fun i : Fin 4 => c (p ++ [i])) := by
    have h : live (c p) := ⟨p,hp,rfl⟩
    rw [show ch (c p) = _ from dif_pos h]
    exact image_congr (fun i _ => stable h.choose p h.choose_spec.1 hp h.choose_spec.2 i)
  have deg (x : X) : (ch x).card ≤ 4 := by
    unfold ch
    split
    · exact card_image_le.trans (by simp)
    · simp
  have order (W : Finset X) (hw : W.Nonempty) :
      ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x := by
    by_contra! bad
    have reach (z) (hz : z ∈ W) : ∃ p : List (Fin 4), p.length ≤ r+1 ∧ c p = z := by
      obtain ⟨x,hx,hit⟩ := bad z hz
      unfold ch at hit
      split at hit
      · rename_i h
        obtain ⟨i,_,eq⟩ := mem_image.mp hit
        exact ⟨h.choose ++ [i], by simpa using h.choose_spec.1,eq⟩
      simp at hit
    obtain ⟨z,hz,top⟩ := dag W hw reach
    obtain ⟨x,hx,hit⟩ := bad z hz
    unfold ch at hit
    split at hit
    · rename_i h
      obtain ⟨i,_,eq⟩ := mem_image.mp hit
      exact top h.choose h.choose_spec.1 (h.choose_spec.2.symm ▸ hx) i eq
    simp at hit
  obtain ⟨A,rule,loss⟩ := condorcet_four_fractional_graph (by decide : 0 < 100000000000) hb t lo sep ch deg order H
  let U := X → Fin 100000000000
  let Q := univ.image (fun i : Fin 4 => c [i])
  have small : Q.card ≤ 4 := card_image_le.trans (by simp)
  have near (u : U) : Nat.dist (M u) (Q.sup (A u)) ≤ b := by
    unfold Q M
    rw [Finset.sup_image]
    apply FoldDAG.close
    intro i _
    apply approx (fun p => u (c (i::p))) (fun p => A u (c (i::p)))
    · intro p
      rw [rule]
      split
      · exact Nat.zero_le _
      exact min_le_left _ _
    · intro p hp
      have le : (i::p).length ≤ r := by simp; omega
      have livep : live (c (i::p)) := ⟨_,le,rfl⟩
      have act : c (i::p) ∉ H := by simp [H,livep]
      rw [rule u (c (i::p)),if_neg act,chp _ le,Finset.sup_image]
      rfl
  let T (z : ℕ) := (univ.filter fun i => z < t i).card
  have bound (u : U) : (100000000000:ℝ) - T (M u) ≤ 100000000000 - (T (Q.sup (A u)):ℝ) + 1 := by
    have h := near u
    unfold Nat.dist at h
    have d : Nat.dist (T (M u)) (T (Q.sup (A u))) ≤ 1 :=
      condorcet_pruned_clock_distance t (8*b) sep _ _ (by omega) (by omega)
    unfold Nat.dist at d
    have e : (T (Q.sup (A u)):ℝ) ≤ T (M u) + (1:ℝ) := by
      exact_mod_cast (show T (Q.sup (A u)) ≤ T (M u) + 1 by omega)
    linarith
  apply (sum_le_sum (s:=univ) (fun u _ => bound u)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  apply (add_le_add_left (loss Q small) _).trans
  exact le_of_eq (by ring)

lemma LinkedScan.fold_gap_5148 : condorcet_four_local_gap 5148 := by
  classical
  obtain ⟨b,t,hb,lo,top,sep⟩ := FoldFinish.cutoffs 100000000000
  obtain ⟨r,f,loc,fold,approx⟩ := condorcet_four_fold_truncation _ b hb t
  refine ⟨100000000000,b,r,t,f,by decide,hb,top,fun i j hij => by have := sep i j hij; omega,
    loc,fold,?_⟩
  intro X fin dec c stable dag
  let U := X → Fin 100000000000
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
  have bound : 100000000000 * E.card ≤ Fintype.card U * 51476464025 := by
    have h := LinkedScan.diagram hb t (fun i => by have := lo i; omega)
      sep f approx c stable dag
    have val : (100000000000:ℝ) * E.card ≤ (Fintype.card U:ℝ)*51476464025 :=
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
  change 10000*C.card ≤ 5148*Fintype.card U + 10000*D.card
  omega

theorem condorcet_four_opposition_ge_97_200 :
    ∃ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ x, x ∉ S ∧
        97 * n ≤ 200 * (Finset.univ.filter fun v => ∀ y ∈ S, P v x < P v y).card := by
  obtain ⟨n,m,P,hn,h⟩ := condorcet_four_opposition_of_fold_gap (q:=5148) (by decide) LinkedScan.fold_gap_5148
  refine ⟨n,m,P,hn,fun S hs => ?_⟩
  obtain ⟨x,xs,hx⟩ := h S hs
  exact ⟨x,xs,by omega⟩
