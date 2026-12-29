import AFTD.Prelude

/-!
# subsidy_exact_retained_bound_gap

Topic: fair_division   Node: 43b188143a40

Provenance: original. Related work: OP-4525, IN-3336, arXiv:2612.40813 §6. J-3278 (91429) found the table for this one-sided strengthening. Integer refit 91489 and independent enumeration 91493. See state/campaigns/subsidy3336/BOUND.md.

There exist functions X on Fin 8 and P on ordered pairs of Fin 8 with values in quadruples of natural numbers, satisfying all three conditions below. The assertion quantifies over both functions and uses no fixed score table.
(1) For all i,j, P(i,j) = P(j,i) and P(i,j) ≤ X(i) coordinatewise.
(2) Write W for maximum total assignment score on four columns and four distinct rows. Denote P(i,j) by ij, X(i) by [i]. The larger of W(16,24,57,[0]) and W(16,24,57,[3]) is at most the minimum of W(16,24,[0],[3]), W(16,57,[0],[3]) and W(24,57,[0],[3]).
(3) For all i,j,a,b,c,d,x,y in Fin 8 with those eight entries distinct, a<b, c<d, a<c and x<y, set r = X(j), D = P(i,j), A = P(a,b), B = P(c,d), u = X(x), v = X(y). Let J be the maximum over the four choices of three rows of the optimal score assigning r,u,v to those rows minus the optimal score assigning D,u,v to the same rows. Optimize the two assignments separately. The minimum of W(A,B,u,v)+J, W(A,r,u,v) and W(B,r,u,v) is strictly less than the larger of W(A,B,D,u) and W(A,B,D,v) plus J. This is the failure of the lower bound from three-row losses with both retained scores exact.
-/

set_option maxHeartbeats 9500000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16000
namespace SubsidyExactBound
def X : Fin 8 → ℕ × ℕ × ℕ × ℕ := ![(23,23,19,23),(0,0,4,8),(19,19,17,19),(19,19,17,18),(22,24,4,24),(22,20,13,20),(21,21,13,21),(23,23,10,23)]
def P : Fin 8 → Fin 8 → ℕ × ℕ × ℕ × ℕ := ![
  ![(0,0,0,0),(0,0,4,0),(19,19,0,6),(18,19,0,18),(18,23,0,23),(22,0,0,0),(4,20,4,0),(23,22,10,0)],
  ![(0,0,4,0),(0,0,0,0),(0,0,4,0),(0,0,4,0),(0,0,4,0),(0,0,4,0),(0,0,4,0),(0,0,4,0)],
  ![(19,19,0,6),(0,0,4,0),(0,0,0,0),(19,0,0,15),(19,13,0,13),(19,0,0,0),(0,19,0,0),(19,13,0,0)],
  ![(18,19,0,18),(0,0,4,0),(19,0,0,15),(0,0,0,0),(0,0,0,18),(4,0,0,18),(0,0,5,18),(0,0,0,18)],
  ![(18,23,0,23),(0,0,4,0),(19,13,0,13),(0,0,0,18),(0,0,0,0),(22,0,0,5),(0,21,0,12),(0,23,0,23)],
  ![(22,0,0,0),(0,0,4,0),(19,0,0,0),(4,0,0,18),(22,0,0,5),(0,0,0,0),(0,20,5,0),(22,0,5,0)],
  ![(4,20,4,0),(0,0,4,0),(0,19,0,0),(0,0,5,18),(0,21,0,12),(0,20,5,0),(0,0,0,0),(0,21,6,0)],
  ![(23,22,10,0),(0,0,4,0),(19,13,0,0),(0,0,0,18),(0,23,0,23),(22,0,5,0),(0,21,6,0),(0,0,0,0)]]
def H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
def W := fun (u v s t : ℕ × ℕ × ℕ × ℕ) =>
      max (max (u.1 + H v.2 s.2 t.2) (v.1 + H u.2 s.2 t.2))
          (max (s.1 + H u.2 v.2 t.2) (t.1 + H u.2 v.2 s.2))
def J := fun (x d u v : ℕ × ℕ × ℕ × ℕ) =>
      (max (H (x.2.1,x.2.2.1,x.2.2.2) (u.2.1,u.2.2.1,u.2.2.2) (v.2.1,v.2.2.1,v.2.2.2) -
           H (d.2.1,d.2.2.1,d.2.2.2) (u.2.1,u.2.2.1,u.2.2.2) (v.2.1,v.2.2.1,v.2.2.2))
        (max (H (x.1,x.2.2.1,x.2.2.2) (u.1,u.2.2.1,u.2.2.2) (v.1,v.2.2.1,v.2.2.2) -
           H (d.1,d.2.2.1,d.2.2.2) (u.1,u.2.2.1,u.2.2.2) (v.1,v.2.2.1,v.2.2.2))
        (max (H (x.1,x.2.1,x.2.2.2) (u.1,u.2.1,u.2.2.2) (v.1,v.2.1,v.2.2.2) -
           H (d.1,d.2.1,d.2.2.2) (u.1,u.2.1,u.2.2.2) (v.1,v.2.1,v.2.2.2))
        (H (x.1,x.2.1,x.2.2.1) (u.1,u.2.1,u.2.2.1) (v.1,v.2.1,v.2.2.1) -
           H (d.1,d.2.1,d.2.2.1) (u.1,u.2.1,u.2.2.1) (v.1,v.2.1,v.2.2.1)))))
abbrev bad := fun (x d a b u v : ℕ × ℕ × ℕ × ℕ) =>
      let j := J x d u v
      let T := min (W a b u v + j) (min (W a x u v) (W b x u v))
      T < max (W a b d u) (W a b d v) + j

abbrev trial (i : Fin 8) :=
    ∀ j : Fin 8, j ≠ i →
    ∀ a : Fin 8, a ∉ [i,j] → ∀ b : Fin 8, a < b → b ∉ [i,j] →
    ∀ c : Fin 8, a < c → c ∉ [i,j,b] →
    ∀ d : Fin 8, c < d → d ∉ [i,j,b] →
    ∀ x : Fin 8, x ∉ [i,j,a,b,c,d] →
    ∀ y : Fin 8, x < y → y ∉ [i,j,a,b,c,d] →
      bad (X j) (P i j) (P a b) (P c d) (X x) (X y)

lemma q0 : trial 0 := by decide +kernel
lemma q1 : trial 1 := by decide +kernel
lemma q2 : trial 2 := by decide +kernel
lemma q3 : trial 3 := by decide +kernel
lemma q4 : trial 4 := by decide +kernel
lemma q5 : trial 5 := by decide +kernel
lemma q6 : trial 6 := by decide +kernel
lemma q7 : trial 7 := by decide +kernel

lemma check (i : Fin 8) : trial i := by
  fin_cases i
  · exact q0
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7

end SubsidyExactBound

theorem subsidy_exact_retained_bound_gap :
    let H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let W := fun (u v s t : ℕ × ℕ × ℕ × ℕ) =>
      max (max (u.1 + H v.2 s.2 t.2) (v.1 + H u.2 s.2 t.2))
          (max (s.1 + H u.2 v.2 t.2) (t.1 + H u.2 v.2 s.2))
    let J := fun (x d u v : ℕ × ℕ × ℕ × ℕ) =>
      (max (H (x.2.1,x.2.2.1,x.2.2.2) (u.2.1,u.2.2.1,u.2.2.2) (v.2.1,v.2.2.1,v.2.2.2) -
           H (d.2.1,d.2.2.1,d.2.2.2) (u.2.1,u.2.2.1,u.2.2.2) (v.2.1,v.2.2.1,v.2.2.2))
        (max (H (x.1,x.2.2.1,x.2.2.2) (u.1,u.2.2.1,u.2.2.2) (v.1,v.2.2.1,v.2.2.2) -
           H (d.1,d.2.2.1,d.2.2.2) (u.1,u.2.2.1,u.2.2.2) (v.1,v.2.2.1,v.2.2.2))
        (max (H (x.1,x.2.1,x.2.2.2) (u.1,u.2.1,u.2.2.2) (v.1,v.2.1,v.2.2.2) -
           H (d.1,d.2.1,d.2.2.2) (u.1,u.2.1,u.2.2.2) (v.1,v.2.1,v.2.2.2))
        (H (x.1,x.2.1,x.2.2.1) (u.1,u.2.1,u.2.2.1) (v.1,v.2.1,v.2.2.1) -
           H (d.1,d.2.1,d.2.2.1) (u.1,u.2.1,u.2.2.1) (v.1,v.2.1,v.2.2.1)))))
    let bad := fun (x d a b u v : ℕ × ℕ × ℕ × ℕ) =>
      let j := J x d u v
      let T := min (W a b u v + j) (min (W a x u v) (W b x u v))
      T < max (W a b d u) (W a b d v) + j
    ∃ (X : Fin 8 → ℕ × ℕ × ℕ × ℕ) (P : Fin 8 → Fin 8 → ℕ × ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      (max (W (P 1 6) (P 2 4) (P 5 7) (X 0)) (W (P 1 6) (P 2 4) (P 5 7) (X 3)) ≤
        min (W (P 1 6) (P 2 4) (X 0) (X 3))
          (min (W (P 1 6) (P 5 7) (X 0) (X 3)) (W (P 2 4) (P 5 7) (X 0) (X 3)))) ∧
      ∀ i j a b c d x y : Fin 8, [i,j,a,b,c,d,x,y].Nodup →
        a < b → c < d → a < c → x < y →
        bad (X j) (P i j) (P a b) (P c d) (X x) (X y) := by
  refine ⟨SubsidyExactBound.X, SubsidyExactBound.P, by decide +kernel, by decide +kernel, ?_⟩
  intro i j a b c d x y h ab cd ac xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyExactBound.check i j (by grind) a (by simp; grind)
    b ab (by simp; grind) c ac (by simp; grind) d cd (by simp; grind)
    x (by simp; grind) y xy (by simp; grind)
