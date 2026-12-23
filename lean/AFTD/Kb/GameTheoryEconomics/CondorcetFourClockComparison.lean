import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalTransitionWindow
import AFTD.Kb.GameTheoryEconomics.CondorcetPrunedClockDistance

/-!
# condorcet_four_clock_comparison

Topic: social_choice   Node: 2b9c020fe7f8

Provenance: helper lemma. OP-4157, IN-2582. Four-child fold obstruction test, using the shared-branch pruning argument from IN-2563 with new single-input prices and the integer recurrence of condorcet_pruned_prices. The election question is related to https://hexagonmath.org/pdf/2611.00898v1 .

For a query of at most four vertices, a score within fixed factors of the pruned maximum costs at most 24 extra price units in expectation compared with the maximum of the passing inputs. This assumes spaced cutoffs, price variation at most four per count, frozen inputs at their own marks, and close maxima outside the transition windows.
-/

open Finset
set_option maxHeartbeats 3000000
namespace FoldComparison

lemma walk {N : ℕ} (p : ℕ → ℝ) (lip : ∀ i : ℕ, i < N → |p (i+1)-p i| ≤ 4)
    (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    p a ≤ p b + 4*(Nat.dist a b:ℝ) := by
  have f (i j : ℕ) (h : i ≤ j) (hj : j ≤ N) :
      |p j - p i| ≤ 4*((j:ℝ)-i) := by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have t := abs_sub_le (p (j+1)) (p j) (p i)
      rw [Nat.cast_succ]
      linarith [lip j hj,ih (by omega)]
  rcases le_total a b with h|h
  · have e : Nat.dist a b = b-a := by unfold Nat.dist;omega
    rw [e,Nat.cast_sub h]
    linarith [(abs_le.mp (f a b h hb)).1]
  have e : Nat.dist a b = a-b := by unfold Nat.dist;omega
  rw [e,Nat.cast_sub h]
  linarith [(abs_le.mp (f b a h ha)).2]

lemma addBad {V : Type} [Fintype V] {N : ℕ}
    (B : Finset V) (f g : V → ℝ)
    (rare : N*B.card ≤ 4*Fintype.card V)
    (good : ∀ u ∉ B, f u ≤ g u + 8)
    (bad : ∀ u, f u ≤ g u + 4*(N:ℝ)) :
    (∑ u, f u) ≤ (∑ u, g u) + 24*(Fintype.card V:ℝ) := by
  classical
  have h : ∀ u, f u ≤ g u + 8 + (if u ∈ B then 4*(N:ℝ) else 0) := by
    intro u
    split
    · linarith [bad u]
    · rename_i hu
      linarith [good u hu]
  apply (Finset.sum_le_sum (s:=univ) fun u _ => h u).trans
  rw [sum_add_distrib,sum_add_distrib,←sum_filter]
  have e : univ.filter (fun u => u ∈ B) = B := by ext; simp
  rw [e,sum_const,card_univ,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  have r : (N:ℝ)*B.card ≤ 4*(Fintype.card V:ℝ) := by exact_mod_cast rare
  linarith
end FoldComparison

open FoldComparison

theorem condorcet_four_clock_comparison
    {X : Type} [Fintype X] [DecidableEq X] {N e : ℕ}
    (Q : Finset X) (size : Q.card ≤ 4)
    (t : Fin N → ℕ) (sep : ∀ i j, i < j → 8*t i + e < t j)
    (T : ℕ → ℕ) (clk : ∀ z, T z = (univ.filter (fun i => z < t i)).card)
    (p : ℕ → ℝ) (lip : ∀ k : ℕ, k < N → |p (k+1)-p k| ≤ 4)
    (m : (X → Fin N) → X → ℕ)
    (free : ∀ u x, x ∈ Q → ∀ i, m (Function.update u x i) x = m u x)
    (A B : (X → Fin N) → ℕ)
    (pruned : ∀ u, A u ≤ 4*B u ∧ B u ≤ 2*A u)
    (pass : ∀ u, (∀ x ∈ Q, ¬(t (u x) ≤ m u x ∧ m u x ≤ 2*t (u x))) →
      Nat.dist (B u) (Q.sup fun x => if m u x < t (u x) then m u x else 0) ≤ e) :
    (∑ u, p (T (A u))) ≤
      (∑ u : X → Fin N, p (T (Q.sup fun x => if m u x < t (u x) then m u x else 0))) +
        24*(Fintype.card (X → Fin N):ℝ) := by
  classical
  let U := X → Fin N
  let E (x : X) := univ.filter (fun u : U => t (u x) ≤ m u x ∧ m u x ≤ 2*t (u x))
  let Y (u : U) := Q.sup fun x => if m u x < t (u x) then m u x else 0
  have sparse (x) (hx : x ∈ Q) : N*(E x).card ≤ Fintype.card U := by
    apply condorcet_local_transition_window x t (fun i j h => by have := sep i j h;omega)
      (fun u => m u x) (fun u => free u x hx)
  have small : N*(Q.biUnion E).card ≤ 4*Fintype.card U := by
    calc
      _ ≤ N * ∑ x ∈ Q, (E x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x ∈ Q, N * (E x).card := Finset.mul_sum ..
      _ ≤ ∑ _x ∈ Q, Fintype.card U := sum_le_sum sparse
      _ = Q.card * Fintype.card U := by simp
      _ ≤ 4 * Fintype.card U := Nat.mul_le_mul_right _ size
  have cap (z) : T z ≤ N := by rw [clk];exact card_finset_fin_le _
  have near (z w) (h : z ≤ 8*w+e) (h' : w ≤ 8*z+e) : p (T z) ≤ p (T w)+4 := by
    have d : Nat.dist (T z) (T w) ≤ 1 := by
      rw [clk,clk]
      exact condorcet_pruned_clock_distance t e sep z w h h'
    have d' : (Nat.dist (T z) (T w) : ℝ) ≤ 1 := by exact_mod_cast d
    linarith [walk p lip _ _ (cap z) (cap w)]
  refine addBad (Q.biUnion E) (fun u => p (T (A u))) (fun u => p (T (Y u))) small ?_ ?_
  · intro u hu
    have g : Nat.dist (B u) (Y u) ≤ e :=
      pass u fun x hx h => hu (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    unfold Nat.dist at g
    have f := pruned u
    have h1 := near (A u) (B u) (by omega) (by omega)
    have h2 := near (B u) (Y u) (by omega) (by omega)
    linarith
  · intro u
    have h : Nat.dist (T (A u)) (T (Y u)) ≤ N := by
      have := cap (A u)
      have := cap (Y u)
      unfold Nat.dist
      omega
    have h' : (Nat.dist (T (A u)) (T (Y u)) : ℝ) ≤ N := by exact_mod_cast h
    linarith [walk p lip _ _ (cap (A u)) (cap (Y u))]
