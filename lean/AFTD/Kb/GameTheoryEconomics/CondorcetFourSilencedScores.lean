import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetSilencedGateMaxima

/-!
# condorcet_four_silenced_scores

Topic: social_choice   Node: ec36570565c4

Provenance: helper lemma. OP-4157, IN-2582. Four-child fold obstruction test, using the shared-branch pruning argument from IN-2563 with new single-input prices and the integer recurrence of condorcet_pruned_prices. The election question is related to https://hexagonmath.org/pdf/2611.00898v1 .

On any finite acyclic graph there are exact folded maximum scores for each assignment and each silent vertex set. The scores ignore all marks on that set. Silencing an additional query below its own gates changes its maximum by at most the query size in one direction and a factor two in the other.
-/

open Finset
set_option maxHeartbeats 2500000
namespace FoldDAG
variable {X : Type} [Fintype X] [DecidableEq X]
variable {N : ℕ}

def gate (b t m : ℕ) :=
  let z := min m (2*t-m)
  min (4*b*b) (z+8*b-z/b)

omit [Fintype X] [DecidableEq X] in
lemma close (s : Finset X) {f g : X → ℕ} {K : ℕ}
    (h : ∀ y ∈ s, Nat.dist (f y) (g y) ≤ K) :
    Nat.dist (s.sup f) (s.sup g) ≤ K := by
  have up : s.sup f ≤ s.sup g + K := by
    apply Finset.sup_le
    intro y hy
    have hh := h y hy
    have hh' := Finset.le_sup (f:=g) hy
    unfold Nat.dist at hh
    omega
  have down : s.sup g ≤ s.sup f + K := by
    apply Finset.sup_le
    intro y hy
    have hh := h y hy
    have hh' := Finset.le_sup (f:=f) hy
    unfold Nat.dist at hh
    omega
  unfold Nat.dist
  omega

lemma tame {b K m n : ℕ} (hb : 0 < b) (t : ℕ) (h : Nat.dist m n ≤ K) :
    Nat.dist (gate b t m) (gate b t n) ≤ K := by
  have step (x y : ℕ) (hxy : x ≤ y+K) : x+8*b-x/b ≤ y+8*b-y/b+K := by
    by_cases hx : x ≤ y
    · have aux : y/b ≤ x/b+(y-x) := by
        have up : y < (x/b + (y-x) + 1)*b := by
          have h1 := Nat.mod_add_div x b
          have h2 := Nat.mod_lt x hb
          have h3 : y-x ≤ (y-x)*b := Nat.le_mul_of_pos_right _ hb
          rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,mul_comm (x/b)]
          omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr up)
      omega
    have hy : y/b ≤ x/b := Nat.div_le_div_right (by omega)
    omega
  unfold Nat.dist at *
  have := step (min m (2*t-m)) (min n (2*t-n)) (by omega)
  have := step (min n (2*t-n)) (min m (2*t-m)) (by omega)
  dsimp only [gate]
  omega

omit [Fintype X] in
lemma solve (ch : X → Finset X) (U : Finset X)
    (closed : ∀ x ∈ U, ch x ⊆ U)
    (dag : ∀ W : Finset X, W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x)
    (F : X → ℕ → ℕ) :
    ∃ A : X → ℕ, ∀ x ∈ U, A x = F x ((ch x).sup A) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      exact ⟨fun _ => 0,by simp⟩
    obtain ⟨z,hz,top⟩ := dag U h
    have down (x) (hx : x ∈ U) : ch x ⊆ U.erase z := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => top x hx (e ▸ hy),closed x hx hy⟩
    obtain ⟨A,hA⟩ := ih (U.erase z) (erase_ssubset hz) (fun x hx => down x (mem_erase.mp hx).2)
    let B := Function.update A z (F z ((ch z).sup A))
    refine ⟨B,fun x hx => ?_⟩
    have e : (ch x).sup B = (ch x).sup A := by
      exact Finset.sup_congr rfl fun y hy => Function.update_of_ne (mem_erase.mp (down x hx hy)).1 _ _
    rw [e]
    by_cases hxz : x=z
    · subst x
      exact Function.update_self _ _ _
    exact (Function.update_of_ne hxz _ _).trans (hA x (mem_erase.mpr ⟨hxz,hx⟩))

lemma scores (ch : X → Finset X)
    (dag : ∀ W : Finset X, W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x)
    (b : ℕ) (t : Fin N → ℕ) :
    ∃ A : Finset X → (X → Fin N) → X → ℕ,
      (∀ H u x, A H u x = if x ∈ H then 0 else gate b (t (u x)) ((ch x).sup (A H u))) ∧
      (∀ H u v, (∀ x ∉ H, u x = v x) → A H u = A H v) := by
  have work (f : X → ℕ → ℕ) := solve ch univ (fun _ _ => subset_univ _) dag f
  choose B hB using work
  let F (H : Finset X) (u : X → Fin N) (x : X) (m : ℕ) :=
    if x ∈ H then 0 else gate b (t (u x)) m
  refine ⟨fun H u => B (F H u), fun H u x => hB (F H u) x (mem_univ _), ?_⟩
  intro H u v h
  apply congrArg B
  funext x m
  by_cases hx : x ∈ H
  · simp [F,hx]
  · simp [F,hx,h x hx]

end FoldDAG
open FoldDAG

theorem condorcet_four_silenced_scores {X : Type} [Fintype X] [DecidableEq X]
    {N : ℕ} (ch : X → Finset X)
    (dag : ∀ W : Finset X, W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x)
    {b : ℕ} (hb : 0 < b) (t : Fin N → ℕ) :
    ∃ A : Finset X → (X → Fin N) → X → ℕ,
      (∀ H u x, A H u x = if x ∈ H then 0 else
        let m := (ch x).sup (A H u)
        let z := min m (2*t (u x)-m)
        min (4*b*b) (z+8*b-z/b)) ∧
      (∀ H u v, (∀ x ∉ H, u x = v x) → A H u = A H v) ∧
      (∀ H Q u,
        let B := fun x => if x ∈ H then 0 else
          let m := (ch x).sup (A (H ∪ Q) u)
          let z := min m (2*t (u x)-m)
          min (4*b*b) (z+8*b-z/b)
        Q.sup (A H u) ≤ Q.card * Q.sup B ∧ Q.sup B ≤ 2*Q.sup (A H u)) := by
  obtain ⟨A,step,blind⟩ := scores ch dag b t
  refine ⟨A,step,blind,?_⟩
  intro H Q u
  let B (x : X) := if x ∈ H then 0 else gate b (t (u x)) ((ch x).sup (A (H ∪ Q) u))
  apply condorcet_silenced_gate_maxima univ Q ch (A H u) B (subset_univ _)
    (fun _ _ => subset_univ _) (fun W _ => dag W)
  intro x _ K hq he
  rw [step H u x]
  unfold B
  by_cases hx : x ∈ H
  · simp [hx,Nat.dist]
  rw [if_neg hx,if_neg hx]
  apply tame hb
  apply close
  intro y hy
  have sy := step (H ∪ Q) u y
  by_cases h : y ∈ Q
  · rw [if_pos (mem_union_right H h)] at sy
    rw [sy]
    simpa [Nat.dist] using hq y hy h
  have eq : A (H ∪ Q) u y = B y := by simpa [B,h] using sy
  rw [eq]
  exact he y hy h
