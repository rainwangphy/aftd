import AFTD.Prelude
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_repeated_cut_good

Topic: graphs   Node: 2e888a510eba

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

Given x+1 < y < N and two different labels a and b, there is a Good selection on positions zero through N with every chosen cut at x or y carrying a then b.
-/

open STJoin
open scoped Classical

theorem st_repeated_cut_good {α : Type} {N x y : ℕ} (gap : x+1 < y) (bound : y < N)
    (a b : α) (ab : a ≠ b) :
    ∃ (D : ℕ → ℕ → Prop) (f : ℕ → α), Good N D f ∧
      ∀ u, D u (u+1) → (u = x ∨ u = y) ∧ f u = a ∧ f (u+1) = b := by
  let D : ℕ → ℕ → Prop := fun u v =>
    ((u = x ∨ u = y) ∧ v = u+1) ∨ ((v = x ∨ v = y) ∧ u = v+1)
  let f : ℕ → α := fun u => if u = x ∨ u = y then a else b
  have cut (u : ℕ) : D u (u+1) ↔ u = x ∨ u = y := by
    dsimp [D]
    omega
  have hit (u : ℕ) : Hit D u ↔ (u = x ∨ u = y) ∨ (u = x+1 ∨ u = y+1) := by
    constructor
    · rintro ⟨v,h⟩
      dsimp [D] at h
      omega
    · rintro (h|h)
      · exact ⟨u+1,(cut u).mpr h⟩
      · exact ⟨u-1, Or.inr ⟨by omega, by omega⟩⟩
  have left (u : ℕ) (h : u = x ∨ u = y) : f u = a := if_pos h
  have right (u : ℕ) (h : u = x+1 ∨ u = y+1) : f u = b :=
    if_neg (show ¬ (u = x ∨ u = y) by omega)
  refine ⟨D,f,?_,?_⟩
  · refine ⟨?_,?_,?_,⟨x,x+1,(cut x).mpr (Or.inl rfl)⟩,?_,?_⟩
    · intro u v h
      rcases h with h|h
      · exact Or.inr h
      · exact Or.inl h
    · intro u v h
      dsimp [D] at h
      omega
    · intro u v w hv hw
      dsimp [D] at hv hw
      omega
    · intro u hu
      rcases (hit u).mp hu with h|h
      · have eq : {w | Hit D w ∧ f w = f u} = ({x,y} : Set ℕ) := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, left u h]
          constructor
          · rintro ⟨hw,e⟩
            rcases (hit w).mp hw with t|t
            · exact t
            · exact (ab (e.symm.trans (right w t))).elim
          · intro t
            exact ⟨(hit w).mpr (Or.inl t),left w t⟩
        rw [eq]
        exact Set.ncard_pair (by omega)
      · have eq : {w | Hit D w ∧ f w = f u} = ({x+1,y+1} : Set ℕ) := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, right u h]
          constructor
          · rintro ⟨hw,e⟩
            rcases (hit w).mp hw with t|t
            · exact (ab ((left w t).symm.trans e)).elim
            · exact t
          · intro t
            exact ⟨(hit w).mpr (Or.inr t),right w t⟩
        rw [eq]
        exact Set.ncard_pair (by omega)
    · intro A zero close join
      have span (l r : ℕ) (lr : l ≤ r) : r ≤ N →
          (∀ i, l ≤ i → i < r → i ≠ x ∧ i ≠ y) → (l ∈ A ↔ r ∈ A) := by
        induction r,lr using Nat.le_induction with
        | base => exact fun _ _ => Iff.rfl
        | succ r lr ih =>
          intro bound' avoid
          have h := avoid r lr (Nat.lt_succ_self r)
          exact (ih (by omega) (fun i li ir => avoid i li (by omega))).trans
            (close r bound' (by rw [cut]; omega))
      have ax : x ∈ A :=
        (span 0 x (by omega) (by omega) (by intros; omega)).mp zero
      have ay : y ∈ A := join x ax ((hit x).mpr (by omega)) y ((hit y).mpr (by omega))
        ((left x (Or.inl rfl)).trans (left y (Or.inr rfl)).symm)
      have ax' : x+1 ∈ A :=
        (span (x+1) y (by omega) (by omega) (by intros; omega)).mpr ay
      have ay' : y+1 ∈ A :=
        join (x+1) ax' ((hit (x+1)).mpr (by omega)) (y+1) ((hit (y+1)).mpr (by omega))
          ((right (x+1) (Or.inl rfl)).trans (right (y+1) (Or.inr rfl)).symm)
      intro i hi
      by_cases ix : i ≤ x
      · exact (span 0 i (by omega) hi (by intros; omega)).mp zero
      by_cases iy : i ≤ y
      · exact (span (x+1) i (by omega) hi (by intros; omega)).mp ax'
      exact (span (y+1) i (by omega) hi (by intros; omega)).mp ay'
  · intro u hu
    have h := (cut u).mp hu
    exact ⟨h,left u h,right (u+1) (by omega)⟩
