import AFTD.Prelude

/-!
# subsidy_local_gain_bound_gap

Topic: fair_division   Node: 32452935ad43

Provenance: original. Related work: OP-4525, IN-3336, arXiv:2612.40813 §6. Boundary of a sufficient comparison in the eight-good adjusted deletion problem. Experiments 90629, 90647 and 90653, derivation in state/campaigns/subsidy3336/BOUND.md.

There exist functions X on Fin 8 and P on ordered pairs of Fin 8 with values in quadruples of natural numbers, satisfying all three conditions below. The assertion quantifies over both functions and uses no fixed score table.
(1) For all i,j, P(i,j) = P(j,i) and P(i,j) ≤ X(i) coordinatewise.
(2) Write W for maximum total assignment score on four columns and four distinct rows. Denote P(i,j) by ij, X(i) by [i]. The larger of W(23,46,57,[0]) and W(23,46,57,[1]) is at most the minimum of W(23,46,[0],[1]), W(23,57,[0],[1]) and W(46,57,[0],[1]).
(3) For all i,j,a,b,c,d,x,y in Fin 8 with those eight entries distinct, a<b, c<d, a<c and x<y, set r = X(j), D = P(i,j), A = P(a,b), B = P(c,d), u = X(x), v = X(y). The following strict failure holds for at least one s in {u,v}.
Let L(r,D,s) be the minimum over the six two-row subsets of the optimal assignment total of r,s on those two rows minus that of D,s on the same rows. Let J be the maximum over the four three-row subsets of the optimal assignment total of r,u,v minus that of D,u,v on the same rows. These are differences of separate maxima. Put T = min(W(A,B,u,v)+J, W(A,r,u,v), W(B,r,u,v)). Then T + L(r,D,s) < W(A,B,r,s) + J. Equivalently the two strict inequalities for s=u and s=v are joined by disjunction. This is the failure of the local assignment loss bound.
-/

set_option maxHeartbeats 9500000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16000
namespace SubsidySquareBound
def X : Fin 8 → ℕ × ℕ × ℕ × ℕ := ![(16,63,50,48),(61,59,37,54),(6,62,49,19),(64,61,48,58),(65,58,47,38),(62,56,27,20),(53,61,35,46),(10,57,65,58)]
def P : Fin 8 → Fin 8 → ℕ × ℕ × ℕ × ℕ := ![
  ![(0,0,0,0),(16,59,0,23),(0,0,48,0),(16,61,0,48),(16,58,34,27),(16,56,27,19),(16,0,0,46),(10,57,50,47)],
  ![(16,59,0,23),(0,0,0,0),(0,0,36,0),(61,0,0,24),(61,0,0,24),(61,0,0,0),(44,0,0,19),(0,57,0,20)],
  ![(0,0,48,0),(0,0,36,0),(0,0,0,0),(0,0,48,1),(0,0,47,1),(6,0,27,0),(2,0,0,19),(6,5,49,0)],
  ![(16,61,0,48),(61,0,0,24),(0,0,48,1),(0,0,0,0),(0,58,0,35),(62,0,0,0),(0,0,0,46),(0,0,48,58)],
  ![(16,58,34,27),(61,0,0,24),(0,0,47,1),(0,58,0,35),(0,0,0,0),(62,0,27,0),(40,0,35,0),(0,57,34,0)],
  ![(16,56,27,19),(61,0,0,0),(6,0,27,0),(62,0,0,0),(62,0,27,0),(0,0,0,0),(44,0,22,20),(0,55,27,19)],
  ![(16,0,0,46),(44,0,0,19),(2,0,0,19),(0,0,0,46),(40,0,35,0),(44,0,22,20),(0,0,0,0),(10,0,0,46)],
  ![(10,57,50,47),(0,57,0,20),(6,5,49,0),(0,0,48,58),(0,57,34,0),(0,55,27,19),(10,0,0,46),(0,0,0,0)]]
def H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
def W := fun (u v s t : ℕ × ℕ × ℕ × ℕ) =>
      max (max (u.1 + H v.2 s.2 t.2) (v.1 + H u.2 s.2 t.2))
          (max (s.1 + H u.2 v.2 t.2) (t.1 + H u.2 v.2 s.2))
def F := fun (a b u v : ℕ) => max (a + v) (b + u)
def L := fun (x d y : ℕ × ℕ × ℕ × ℕ) =>
      (min (F x.1 x.2.1 y.1 y.2.1 - F d.1 d.2.1 y.1 y.2.1)
        (min (F x.1 x.2.2.1 y.1 y.2.2.1 - F d.1 d.2.2.1 y.1 y.2.2.1)
        (min (F x.1 x.2.2.2 y.1 y.2.2.2 - F d.1 d.2.2.2 y.1 y.2.2.2)
        (min (F x.2.1 x.2.2.1 y.2.1 y.2.2.1 - F d.2.1 d.2.2.1 y.2.1 y.2.2.1)
        (min (F x.2.1 x.2.2.2 y.2.1 y.2.2.2 - F d.2.1 d.2.2.2 y.2.1 y.2.2.2)
        (F x.2.2.1 x.2.2.2 y.2.2.1 y.2.2.2 - F d.2.2.1 d.2.2.2 y.2.2.1 y.2.2.2))))))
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
      T + L x d u < W a b x u + j ∨ T + L x d v < W a b x v + j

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

end SubsidySquareBound

theorem subsidy_local_gain_bound_gap :
    let H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let W := fun (u v s t : ℕ × ℕ × ℕ × ℕ) =>
      max (max (u.1 + H v.2 s.2 t.2) (v.1 + H u.2 s.2 t.2))
          (max (s.1 + H u.2 v.2 t.2) (t.1 + H u.2 v.2 s.2))
    let F := fun (a b u v : ℕ) => max (a + v) (b + u)
    let L := fun (x d y : ℕ × ℕ × ℕ × ℕ) =>
      (min (F x.1 x.2.1 y.1 y.2.1 - F d.1 d.2.1 y.1 y.2.1)
        (min (F x.1 x.2.2.1 y.1 y.2.2.1 - F d.1 d.2.2.1 y.1 y.2.2.1)
        (min (F x.1 x.2.2.2 y.1 y.2.2.2 - F d.1 d.2.2.2 y.1 y.2.2.2)
        (min (F x.2.1 x.2.2.1 y.2.1 y.2.2.1 - F d.2.1 d.2.2.1 y.2.1 y.2.2.1)
        (min (F x.2.1 x.2.2.2 y.2.1 y.2.2.2 - F d.2.1 d.2.2.2 y.2.1 y.2.2.2)
        (F x.2.2.1 x.2.2.2 y.2.2.1 y.2.2.2 - F d.2.2.1 d.2.2.2 y.2.2.1 y.2.2.2))))))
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
      T + L x d u < W a b x u + j ∨ T + L x d v < W a b x v + j
    ∃ (X : Fin 8 → ℕ × ℕ × ℕ × ℕ) (P : Fin 8 → Fin 8 → ℕ × ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      (max (W (P 2 3) (P 4 6) (P 5 7) (X 0)) (W (P 2 3) (P 4 6) (P 5 7) (X 1)) ≤
        min (W (P 2 3) (P 4 6) (X 0) (X 1))
          (min (W (P 2 3) (P 5 7) (X 0) (X 1)) (W (P 4 6) (P 5 7) (X 0) (X 1)))) ∧
      ∀ i j a b c d x y : Fin 8, [i,j,a,b,c,d,x,y].Nodup →
        a < b → c < d → a < c → x < y →
        bad (X j) (P i j) (P a b) (P c d) (X x) (X y) := by
  refine ⟨SubsidySquareBound.X, SubsidySquareBound.P, by decide +kernel, by decide +kernel, ?_⟩
  intro i j a b c d x y h ab cd ac xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidySquareBound.check i j (by grind) a (by simp; grind)
    b ab (by simp; grind) c ac (by simp; grind) d cd (by simp; grind)
    x (by simp; grind) y xy (by simp; grind)
