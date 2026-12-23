import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSilencedScores
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFoldOscillation

/-!
# condorcet_four_fold_truncation

Topic: social_choice   Node: 57d30b0fe645

Provenance: helper lemma. OP-4157, IN-2582. Four-child fold obstruction test, using the shared-branch pruning argument from IN-2563 with new single-input prices and the integer recurrence of condorcet_pruned_prices. The election question is related to https://hexagonmath.org/pdf/2611.00898v1 .

The finite-radius fold rule can be chosen to agree to within b with every bounded exact evaluation satisfying the fold equations through the interior of the truncated tree.
-/

open Finset
set_option maxHeartbeats 3000000

theorem condorcet_four_fold_truncation
    (N b : ℕ) (hb : 0 < b) (t : Fin N → ℕ) :
    ∃ (r : ℕ) (f : (List (Fin 4) → Fin N) → ℕ),
      (∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v) ∧
      (∀ u, let m := Finset.univ.sup fun i : Fin 4 => f (fun p => u (i :: p))
            let z := min m (2*t (u []) - m)
            Nat.dist (f u) (min (4*b*b) (z + 8*b - z/b)) ≤ b) ∧
      (∀ (u : List (Fin 4) → Fin N) (s : List (Fin 4) → ℕ),
        (∀ p, s p ≤ 4*b*b) →
        (∀ p, p.length < r →
          let m := univ.sup fun i : Fin 4 => s (p ++ [i])
          let z := min m (2*t (u p)-m)
          s p = min (4*b*b) (z+8*b-z/b)) →
        Nat.dist (f u) (s []) ≤ b) := by
  classical
  let D := 4*b*b
  let V := List (Fin 4) → Fin N
  let ch (u : V) (i : Fin 4) : V := fun p => u (i :: p)
  let m (f : V → ℕ) (u : V) := univ.sup fun i => f (ch u i)
  let fold (a x : ℕ) := let z := min x (2*a-x); min D (z+8*b-z/b)
  let g : ℕ → V → ℕ := Nat.rec (fun _ => 0) (fun _ f u => fold (t (u [])) (m f u))
  have eq (d : ℕ) (u : V) : g (d+1) u = fold (t (u [])) (m (g d) u) := rfl
  have osc (d : ℕ) (u : V) : Nat.dist (g d u) (g (d+1) u) ≤ max b (D-d) := by
    induction d generalizing u with
    | zero =>
      change Nat.dist 0 (min D _) ≤ max b (D-0)
      unfold Nat.dist
      omega
    | succ d ih =>
      let K := max b (D-d)
      have md : Nat.dist (m (g d) u) (m (g (d+1)) u) ≤ K := by
        have up (i : Fin 4) (n : ℕ) : g n (ch u i) ≤ m (g n) u :=
          Finset.le_sup (f:=fun j => g n (ch u j)) (mem_univ i)
        have a : m (g d) u ≤ m (g (d+1)) u + K := by
          apply Finset.sup_le
          intro i _
          have h : Nat.dist (g d (ch u i)) (g (d+1) (ch u i)) ≤ K := ih _
          have := up i (d+1)
          unfold Nat.dist at h
          omega
        have a' : m (g (d+1)) u ≤ m (g d) u + K := by
          apply Finset.sup_le
          intro i _
          have h : Nat.dist (g d (ch u i)) (g (d+1) (ch u i)) ≤ K := ih _
          have := up i d
          unfold Nat.dist at h
          omega
        unfold Nat.dist
        omega
      have hh : Nat.dist (g (d+1) u) (g (d+1+1) u) < K :=
        condorcet_rank_fold_oscillation b D K _ _ (t (u [])) hb (le_max_left _ _) md
      unfold K at hh
      omega
  have loc (d : ℕ) (u v : V) (h : ∀ p : List (Fin 4), p.length ≤ d → u p = v p) :
      g d u = g d v := by
    induction d generalizing u v with
    | zero => rfl
    | succ d ih =>
      have hch : (fun i => g d (ch u i)) = (fun i => g d (ch v i)) := by
        funext i
        apply ih
        exact fun p hp => h (i::p) (by simp [hp])
      rw [eq,eq,h [] (by simp)]
      unfold m
      rw [hch]
  refine ⟨D,g D,loc D,fun u => ?_,?_⟩
  · have z : Nat.dist (g D u) (g (D+1) u) ≤ b := by simpa using osc D u
    exact z
  intro u s cap step
  have approx (d : ℕ) (p : List (Fin 4)) (hp : p.length+d ≤ D) :
      Nat.dist (g d (fun q => u (p ++ q))) (s p) ≤ max b (D-d) := by
    induction d generalizing p with
    | zero =>
      have h : s p ≤ D := cap p
      change Nat.dist 0 (s p) ≤ _
      unfold Nat.dist
      omega
    | succ d ih =>
      let K := max b (D-d)
      have he : s p = fold (t (u p)) (univ.sup fun i : Fin 4 => s (p ++ [i])) := step p (by omega)
      have md : Nat.dist (m (g d) (fun q => u (p ++ q)))
          (univ.sup fun i : Fin 4 => s (p ++ [i])) ≤ K := by
        apply FoldDAG.close
        intro i _
        simpa [ch,K] using ih (p ++ [i]) (by simp;omega)
      rw [eq d (fun q => u (p ++ q)),he,List.append_nil]
      have hfold : Nat.dist (fold (t (u p)) (m (g d) (fun q => u (p ++ q))))
          (fold (t (u p)) (univ.sup fun i : Fin 4 => s (p ++ [i]))) < K :=
        condorcet_rank_fold_oscillation b D K _ _ _ hb (le_max_left _ _) md
      unfold K at hfold
      omega
  simpa using approx D [] (by simp)
