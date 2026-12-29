import AFTD.Prelude

/-!
# subsidy_doubled_row_minimum_gap

Topic: fair_division   Node: 273734ccf223

Provenance: original. Related work: OP-4525, IN-3336, arXiv:2612.40813 §6. The condition comes from the duplicated-row bound on cofactors after an endpoint move. Experiments 90987, 90990, 90994, 90995, 90997. See state/campaigns/subsidy3336/DUAL.md.

There exist functions X from Fin 8 and P from two Fin 8 arguments to quadruples of natural numbers satisfying the following three conditions simultaneously. Both functions are existentially quantified. Write [i] = X(i), ij = P(i,j), and W for the maximum sum assigning four columns to four distinct rows, allowing repetitions of columns.
(1) For all i,j, P(i,j) = P(j,i) and P(i,j) ≤ X(i) coordinatewise.
(2) The larger of W(23,45,67,[0]) and W(23,45,67,[1]) is at most the minimum of W(23,45,[0],[1]), W(23,67,[0],[1]) and W(45,67,[0],[1]).
(3) For all x,y,a,b,c,d,e,f in Fin 8 with the eight entries distinct and x<y, a<b, a<c, c<d, c<e, e<f, let p=ab, q=cd, r=ef, u=[x], v=[y], R=W(p,q,r,u), S=W(p,q,r,v). At least one of the triples (A,B,C) = (01,24,57), (17,23,56), (01,23,57) satisfies the following five strict inequalities together.
W(A,B,C,u)<R and W(A,B,C,v)<S and W(A,B,C,p)+W(q,r,u,v)<R+S and W(A,B,C,q)+W(p,r,u,v)<R+S and W(A,B,C,r)+W(p,q,u,v)<R+S. These triples may share goods with the tested partition.
-/

set_option maxHeartbeats 9500000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16000
namespace SubsidyDoubleCompare
def X : Fin 8 → ℕ × ℕ × ℕ × ℕ := ![(4,2,5,5),(3,1,3,0),(0,2,4,4),(2,2,3,5),(4,2,4,4),(3,1,3,0),(2,2,2,5),(0,1,4,4)]
def P : Fin 8 → Fin 8 → ℕ × ℕ × ℕ × ℕ := ![
  ![(0,0,0,0),(0,1,2,0),(0,0,3,3),(0,1,0,4),(4,2,0,0),(2,1,3,0),(2,2,1,5),(0,0,4,4)],
  ![(0,1,2,0),(0,0,0,0),(0,1,3,0),(2,0,2,0),(2,0,0,0),(2,0,3,0),(2,1,0,0),(0,1,0,0)],
  ![(0,0,3,3),(0,1,3,0),(0,0,0,0),(0,0,0,3),(0,1,3,0),(0,1,3,0),(0,2,1,4),(0,0,3,3)],
  ![(0,1,0,4),(2,0,2,0),(0,0,0,3),(0,0,0,0),(2,1,3,3),(2,0,2,0),(0,0,0,4),(0,1,0,4)],
  ![(4,2,0,0),(2,0,0,0),(0,1,3,0),(2,1,3,3),(0,0,0,0),(3,0,3,0),(2,0,2,2),(0,1,4,4)],
  ![(2,1,3,0),(2,0,3,0),(0,1,3,0),(2,0,2,0),(3,0,3,0),(0,0,0,0),(1,0,1,0),(0,1,1,0)],
  ![(2,2,1,5),(2,1,0,0),(0,2,1,4),(0,0,0,4),(2,0,2,2),(1,0,1,0),(0,0,0,0),(0,0,0,4)],
  ![(0,0,4,4),(0,1,0,0),(0,0,3,3),(0,1,0,4),(0,1,4,4),(0,1,1,0),(0,0,0,4),(0,0,0,0)]]
def H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
def W := fun (u v s t : ℕ × ℕ × ℕ × ℕ) =>
      max (max (u.1 + H v.2 s.2 t.2) (v.1 + H u.2 s.2 t.2))
          (max (s.1 + H u.2 v.2 t.2) (t.1 + H u.2 v.2 s.2))
abbrev beats := fun (a b c p q r x y : ℕ × ℕ × ℕ × ℕ) =>
      let R := W p q r x
      let S := W p q r y
      W a b c x < R ∧ W a b c y < S ∧
      W a b c p + W q r x y < R + S ∧
      W a b c q + W p r x y < R + S ∧
      W a b c r + W p q x y < R + S

abbrev trial (x : Fin 8) :=
    ∀ y : Fin 8, x < y →
    ∀ a : Fin 8, a ∉ [x,y] → ∀ b : Fin 8, a < b → b ∉ [x,y] →
    ∀ c : Fin 8, a < c → c ∉ [x,y,b] → ∀ d : Fin 8, c < d → d ∉ [x,y,b] →
    ∀ e : Fin 8, c < e → e ∉ [x,y,b,d] → ∀ f : Fin 8, e < f → f ∉ [x,y,b,d] →
      (beats (P 0 1) (P 2 4) (P 5 7) (P a b) (P c d) (P e f) (X x) (X y) ∨
       beats (P 1 7) (P 2 3) (P 5 6) (P a b) (P c d) (P e f) (X x) (X y) ∨
       beats (P 0 1) (P 2 3) (P 5 7) (P a b) (P c d) (P e f) (X x) (X y))

lemma q0 : trial 0 := by decide +kernel
lemma q1 : trial 1 := by decide +kernel
lemma q2 : trial 2 := by decide +kernel
lemma q3 : trial 3 := by decide +kernel
lemma q4 : trial 4 := by decide +kernel
lemma q5 : trial 5 := by decide +kernel
lemma q6 : trial 6 := by decide +kernel
lemma q7 : trial 7 := by decide +kernel

lemma check (x : Fin 8) : trial x := by
  fin_cases x
  · exact q0
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7

end SubsidyDoubleCompare

theorem subsidy_doubled_row_minimum_gap :
    let H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let W := fun (u v s t : ℕ × ℕ × ℕ × ℕ) =>
      max (max (u.1 + H v.2 s.2 t.2) (v.1 + H u.2 s.2 t.2))
          (max (s.1 + H u.2 v.2 t.2) (t.1 + H u.2 v.2 s.2))
    let beats := fun (a b c p q r x y : ℕ × ℕ × ℕ × ℕ) =>
      let R := W p q r x
      let S := W p q r y
      W a b c x < R ∧ W a b c y < S ∧
      W a b c p + W q r x y < R + S ∧
      W a b c q + W p r x y < R + S ∧
      W a b c r + W p q x y < R + S
    ∃ (X : Fin 8 → ℕ × ℕ × ℕ × ℕ) (P : Fin 8 → Fin 8 → ℕ × ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      (max (W (P 2 3) (P 4 5) (P 6 7) (X 0)) (W (P 2 3) (P 4 5) (P 6 7) (X 1)) ≤
        min (W (P 2 3) (P 4 5) (X 0) (X 1))
          (min (W (P 2 3) (P 6 7) (X 0) (X 1)) (W (P 4 5) (P 6 7) (X 0) (X 1)))) ∧
      ∀ x y a b c d e f : Fin 8, [x,y,a,b,c,d,e,f].Nodup →
        x < y → a < b → a < c → c < d → c < e → e < f →
      (beats (P 0 1) (P 2 4) (P 5 7) (P a b) (P c d) (P e f) (X x) (X y) ∨
       beats (P 1 7) (P 2 3) (P 5 6) (P a b) (P c d) (P e f) (X x) (X y) ∨
       beats (P 0 1) (P 2 3) (P 5 7) (P a b) (P c d) (P e f) (X x) (X y)) := by
  refine ⟨SubsidyDoubleCompare.X, SubsidyDoubleCompare.P, by decide +kernel, by decide +kernel, ?_⟩
  intro x y a b c d e f h xy ab ac cd ce ef
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyDoubleCompare.check x y xy a (by simp; grind) b ab (by simp; grind)
    c ac (by simp; grind) d cd (by simp; grind) e ce (by simp; grind) f ef (by simp; grind)
