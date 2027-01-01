import AFTD.Prelude

/-!
# unit_score_pairing_dynamic_trap

Topic: social_choice   Node: 89af9ac05842

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Counterexample to moving either fault through adjacent exchanges from an arbitrary initial section in unit_score_pairing_lift. Experiments 99221 and 99419.

For scores (3,3,3,4,4,5,6,7,7,8,8,8) set each pair target to the score plus the floor of the zero-based index divided by three. There are two tables P,Q of pairs using three copies of each rank from zero through seven. Q has the target sums. P has the same targets except for a deficit of one at the first and an excess of one at the last. Every table reachable from P by finitely many allowed exchanges has a deficient row. An exchange swaps r in row i with r+1 in a different row j when i is below target or j above target, allowing any order of the two slots within each changed row.
-/

namespace TwelveRankTrap

private def input : Fin 12 → ℕ := ![3,3,3,4,4,5,6,7,7,8,8,8]
private def start : Fin 12 → ℕ × ℕ :=
  ![(1,1),(0,3),(1,2),(0,5),(0,5),(3,3),(4,4),(2,7),(2,7),(4,7),(5,6),(6,6)]
private def goal : Fin 12 → ℕ × ℕ :=
  ![(0,3),(0,3),(1,2),(0,5),(1,4),(1,5),(2,6),(2,7),(3,6),(4,7),(5,6),(4,7)]
private def good (t : ℕ) (P : ℕ × ℕ) : Prop :=
  (P.1 + P.2 = t ∧ P.1 ≤ 7 ∧ P.2 ≤ 7 ∧
    (P.1 = 2 → P.2 = 1 ∨ P.2 = 7) ∧ (P.2 = 2 → P.1 = 1 ∨ P.1 = 7) ∧
    (P.1 = 5 → P.2 = 0 ∨ P.2 = 6) ∧ (P.2 = 5 → P.1 = 0 ∨ P.1 = 6)) ∨
  (P.1 + P.2 + 1 = t ∧ (P.1 = 1 ∨ P.1 = 7) ∧ (P.2 = 1 ∨ P.2 = 7)) ∨
  (P.1 + P.2 = t + 1 ∧ (P.1 = 0 ∨ P.1 = 6) ∧ (P.2 = 0 ∨ P.2 = 6))

private lemma readPair (t a b : ℕ) {P : ℕ × ℕ} (p : P = (a,b) ∨ P = (b,a)) :
    good t P ↔ good t (a,b) := by
  rcases p with rfl|rfl
  · rfl
  · simp only [good]; omega

private lemma sumPair (a b : ℕ) {P : ℕ × ℕ} (p : P = (a,b) ∨ P = (b,a)) :
    P.1 + P.2 = a+b := by rcases p with rfl|rfl <;> simp [Nat.add_comm]

set_option maxHeartbeats 800000 in
private lemma stepGood (u v r a b : ℕ) (x : good u (r,a)) (y : good v (r+1,b))
    (h : r + a < u ∨ v < r+1+b) :
    good u (r+1,a) ∧ good v (r,b) ∧ (r + a < u → r + b < v) := by
  simp only [good] at *
  rcases h with h|h <;> omega

end TwelveRankTrap
open TwelveRankTrap

theorem unit_score_pairing_dynamic_trap :
    ∃ (d : Fin 12 → ℕ) (P Q : Fin 12 → ℕ × ℕ),
      d = ![3,3,3,4,4,5,6,7,7,8,8,8] ∧
      (∀ i : Fin 12, (P i).1 + (P i).2 + (if i.val = 0 then 1 else 0) =
        d i + i.val/3 + (if i.val = 11 then 1 else 0)) ∧
      (∀ i, (Q i).1 + (Q i).2 = d i + i.val/3) ∧
      (∀ j : Fin 8, (∑ i, ((if (P i).1 = j.val then 1 else 0) +
        (if (P i).2 = j.val then 1 else 0))) = 3) ∧
      (∀ j : Fin 8, (∑ i, ((if (Q i).1 = j.val then 1 else 0) +
        (if (Q i).2 = j.val then 1 else 0))) = 3) ∧
      ∀ M, Relation.ReflTransGen (fun T W : Fin 12 → ℕ × ℕ =>
        ∃ (i j : Fin 12) (r a b : ℕ), i ≠ j ∧
          (T i = (r,a) ∨ T i = (a,r)) ∧ (T j = (r+1,b) ∨ T j = (b,r+1)) ∧
          (r + a < d i + i.val/3 ∨ d j + j.val/3 < r + 1 + b) ∧
          (W i = (r+1,a) ∨ W i = (a,r+1)) ∧ (W j = (r,b) ∨ W j = (b,r)) ∧
          (∀ k, k ≠ i → k ≠ j → W k = T k)) P M →
        ∃ i, (M i).1 + (M i).2 < d i + i.val/3 := by
  refine ⟨input,start,goal,rfl,by decide,by decide,by decide,by decide,?_⟩
  intro M path
  let t (i : Fin 12) := input i + i.val/3
  suffices (∀ i, good (t i) (M i)) ∧ ∃ i, (M i).1 + (M i).2 < t i from this.2
  induction path with
  | refl =>
    refine ⟨?_,0,by decide⟩
    unfold good t
    decide
  | @tail T W _ h ih =>
    obtain ⟨i,j,r,a,b,_,ti,tj,why,wi,wj,rest⟩ := h
    obtain ⟨gi,gj,more⟩ := stepGood (t i) (t j) r a b
      ((readPair _ _ _ ti).mp (ih.1 i)) ((readPair _ _ _ tj).mp (ih.1 j)) why
    constructor
    · intro k
      by_cases e : k = i
      · subst k; exact (readPair _ _ _ wi).mpr gi
      by_cases f : k = j
      · subst k; exact (readPair _ _ _ wj).mpr gj
      rw [rest k e f]
      exact ih.1 k
    · obtain ⟨k,hk⟩ := ih.2
      by_cases e : k = i
      · subst k
        rw [sumPair _ _ ti] at hk
        exact ⟨j,by rw [sumPair _ _ wj]; exact more hk⟩
      by_cases f : k = j
      · subst k
        rw [sumPair _ _ tj] at hk
        exact ⟨j,by rw [sumPair _ _ wj]; omega⟩
      exact ⟨k,by rw [rest k e f]; exact hk⟩
