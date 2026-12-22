import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFoldOscillation

/-!
# condorcet_local_fold_exists

Topic: social_choice   Node: 32530ddcf439

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

For any cutoff function on N marks and any positive integer b, a finite-radius score rule agrees up to b everywhere with folding the maximum of its four child scores at the root cutoff and applying the capped growth map.
-/

open Finset
set_option maxHeartbeats 3000000

theorem condorcet_local_fold_exists
    (N b : ℕ) (hb : 0 < b) (t : Fin N → ℕ) :
    ∃ (r : ℕ) (f : (List (Fin 4) → Fin N) → ℕ),
      (∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v) ∧
      (∀ u, let m := Finset.univ.sup fun i : Fin 4 => f (fun p => u (i :: p))
            let z := min m (2*t (u []) - m)
            Nat.dist (f u) (min (4*b*b) (z + 8*b - z/b)) ≤ b) := by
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
  refine ⟨D,g D,loc D,fun u => ?_⟩
  have z : Nat.dist (g D u) (g (D+1) u) ≤ b := by simpa using osc D u
  exact z
