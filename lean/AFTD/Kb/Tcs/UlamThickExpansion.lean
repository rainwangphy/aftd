import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThickEncoding
import AFTD.Kb.Tcs.UlamTriplePlan
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_thick_expansion

Topic: combinatorics   Node: cac5f2f70c9f

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

For any fixed t≥3 and positive integers k and N there exists M>0 with the following property. Let F be a family of permutations of n labels pairwise agreeing on t labels in order, and let p,w be distinct orders on t marked labels C. Suppose G is contained in the p slice of F and for some positive integer L with n≤NL every gap of C in every member of G holds at least 3tL ordinary letters. If the w slice has fewer than n!/M omissions, it has at least k|G| omissions.
-/

set_option maxHeartbeats 1800000
open Finset UBound UDeepSlots UFourGaps
open scoped Classical
set_option maxHeartbeats 1800000
namespace UDeepSlots

lemma bad_triple {n : ℕ} (p w : Word n) (C : Pool n) (ht : 3 ≤ C.card)
    (bad : ¬ Same p w C) : ∃ R ⊆ C, R.card = 3 ∧ ¬ Same p w R := by
  unfold Same at bad
  simp only [not_forall, Classical.not_imp] at bad
  obtain ⟨x,hx,y,hy,diff⟩ := bad
  have sub : ({x,y} : Pool n) ⊆ C := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have sz : ({x,y} : Pool n).card ≤ 3 := by
    have h := card_insert_le x ({y} : Pool n)
    rw [card_singleton] at h
    omega
  obtain ⟨R,inc,rc,rr⟩ := exists_subsuperset_card_eq sub sz ht
  exact ⟨R,rc,rr,fun same => diff (same x (inc (by simp)) y (inc (by simp)))⟩

lemma compare_thick {k N L n t d f g m A B : ℕ}
    (ht : 3 ≤ t) (nd : t+d=n) (lp : 0 < L) (nl : n ≤ N*L) (np : 0 < N)
    (hA : L*g ≤ n^(t-3)*A) (hB : L^(t-3)*B ≤ f)
    (small : m*N^(t-3)*f < n.factorial)
    (rule : m*B < (d+3).factorial → k*N*N^(t-3)*A ≤ (d+1)*B) : k*g ≤ f := by
  let q := t-3
  have grow : n^q ≤ N^q*L^q := by rw [← mul_pow]; exact Nat.pow_le_pow_left nl _
  have fact : n.factorial ≤ (d+3).factorial * n^q := by
    rw [← Nat.factorial_mul_descFactorial (show q ≤ n by unfold q; omega)]
    rw [show n-q = d+3 by unfold q; omega]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have little : m*B < (d+3).factorial := by
    suffices step : m*B * (N^q*L^q) < (d+3).factorial * (N^q*L^q) from Nat.lt_of_mul_lt_mul_right step
    calc
      m*B * (N^q*L^q) = m*N^q*(L^q*B) := by ring
      _ ≤ m*N^q*f := Nat.mul_le_mul_left _ hB
      _ < n.factorial := small
      _ ≤ (d+3).factorial * (N^q*L^q) := fact.trans (Nat.mul_le_mul_left _ grow)
  have step : k*N*N^q*A ≤ N*L*B :=
    (rule little).trans (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos np lp)
  calc
    N*L*(k*g) = k*N*(L*g) := by ring
    _ ≤ k*N*(N^q*L^q*A) := Nat.mul_le_mul_left _ (hA.trans (Nat.mul_le_mul_right _ grow))
    _ = k*N*N^q*A*L^q := by ring
    _ ≤ N*L*B*L^q := Nat.mul_le_mul_right _ step
    _ = N*L*(L^q*B) := by ring
    _ ≤ N*L*f := Nat.mul_le_mul_left _ hB

end UDeepSlots

theorem ulam_thick_expansion (t k N : ℕ) (ht : 3 ≤ t) (hk : 0 < k) (np : 0 < N) :
    ∃ M : ℕ, 0 < M ∧ ∀ {n L : ℕ}, 0 < L → n ≤ N*L →
    ∀ (C X : Pool n), C.card = t → Disjoint C X → C ∪ X = univ →
    ∀ (F G : Fam n) (p w : Word n), Anti F (n-t) → G ⊆ F → ¬ Same p w C →
    (∀ a ∈ G, Same a p C) →
    (∀ a ∈ G, ∀ i ≤ C.card, 3*(C.card*L) ≤ (gap a C X i).card) →
    M*(cylinder w (univ \ C) \ F).card < n.factorial →
    k*G.card ≤ (cylinder w (univ \ C) \ F).card := by
  obtain ⟨m,mp,rule⟩ := ulam_five_blocks (k*N*N^(t-3)) (by positivity)
  refine ⟨m*N^(t-3),by positivity,?_⟩
  intro n L lp nl C X tc dis cov F G p w ha gf bad co thick small
  subst t
  obtain ⟨R,rc,rr,dif⟩ := bad_triple p w C ht bad
  obtain ⟨P⟩ := ulam_triple_plan p w R rr dif
  obtain ⟨D⟩ := labels X
  obtain ⟨T,tb,ok⟩ := ulam_thick_encoding P D rr rc dis cov F ha G gf
    (fun a h => (co a h).mono rc) lp thick
  have low := full_size F P D C L
  rw [rr] at tb low
  have nd : C.card + X.card = n := by
    rw [← card_union_of_disjoint dis,cov,card_univ,Fintype.card_fin]
  exact compare_thick ht nd lp nl np tb low small (fun sm => rule T _ sm ok)
