import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonGraph
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSilencedScores
import AFTD.Kb.GameTheoryEconomics.CondorcetPrunedClockDistance

/-!
# condorcet_four_fold_diagram_loss

Topic: social_choice   Node: a2f8d537e38d

Provenance: helper lemma. OP-4157, IN-2582. Four-child fold obstruction test, using the shared-branch pruning argument from IN-2563 with new single-input prices and the integer recurrence of condorcet_pruned_prices. The election question is related to https://hexagonmath.org/pdf/2611.00898v1 .

For any consistent acyclic diagram and score rule with the exact truncation comparison, the expected number of cutoffs at or below the largest of the four child scores is at most 2494945 out of 4800000.
-/

open Finset
set_option maxHeartbeats 4000000

theorem condorcet_four_fold_diagram_loss
    {X : Type} [Fintype X] [DecidableEq X] {b r : ℕ} (hb : 0 < b)
    (t : Fin 4800000 → ℕ) (lo : ∀ i, 0 < t i)
    (sep : ∀ i j, i < j → 8*t i + 8*b < t j)
    (f : (List (Fin 4) → Fin 4800000) → ℕ)
    (approx : ∀ (u : List (Fin 4) → Fin 4800000) (s : List (Fin 4) → ℕ),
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
    let M (u : X → Fin 4800000) := univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))
    (∑ u, (4800000 - ((univ.filter (fun i => M u < t i)).card:ℝ))) ≤
      (Fintype.card (X → Fin 4800000):ℝ)*2494945 := by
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
  obtain ⟨A,rule,loss⟩ := condorcet_four_singleton_graph hb t lo sep ch deg order H
  let U := X → Fin 4800000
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
  have bound (u : U) : (4800000:ℝ) - T (M u) ≤ 4800000 - (T (Q.sup (A u)):ℝ) + 1 := by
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
