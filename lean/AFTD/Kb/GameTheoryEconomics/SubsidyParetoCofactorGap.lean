import AFTD.Prelude

/-!
# subsidy_pareto_cofactor_gap

Topic: fair_division   Node: 680518b28239

Provenance: original. Related work: OP-4525, IN-2862, experiments 82395 and 82397. Counterexample to restricting the two-short deletion test to Pareto minima of the row-deleted assignment scores.

There exists a function w from two indices in {0,...,7} to ordered quadruples of natural numbers satisfying all of the following conditions simultaneously. The table w is existentially quantified in the theorem. For all i and j, require w(i,j)=w(j,i) and w(i,j)≤w(i,i) in the componentwise order. The diagonal gives singleton scores. For three quadruples u,v,t write D(u,v,t) for the quadruple whose kth coordinate is the maximum assignment sum of u,v,t on the three coordinates other than k, in the original coordinate order. Thus for each omitted coordinate, writing a,b,c for u's remaining entries, d,e,f for v's and g,h,i for t's, that maximum is max(a+max(e+i,f+h), b+max(d+i,f+g), c+max(d+h,e+g)). Write H(u,v,t,z) for the maximum over all four k of D(u,v,t)ₖ+zₖ. Abbreviate w(i,j) by wᵢⱼ. Require D(w₂₃,w₄₅,w₆₇)=(7,7,7,4), D(w₀₄,w₁₅,w₆₇)=(5,5,8,8), H(w₂₃,w₄₅,w₀₀,w₁₁)<H(w₂₃,w₄₅,w₆₇,w₀₀) and H(w₁₅,w₆₇,w₂₂,w₃₃)<H(w₀₄,w₁₅,w₆₇,w₂₂). Finally, for every six distinct indices a,b,c,d,e,f with a<b, c<d, e<f and a<c<e, require that either (a,b,c,d,e,f) is (2,3,4,5,6,7) or (0,4,1,5,6,7), or D(w(a,b),w(c,d),w(e,f)) is componentwise at least (8,8,8,5) or componentwise at least (6,6,9,9). This is the certificate that the two minimal row-deletion vectors both fail.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
namespace SubsidyParetoCheck
def w : Fin 8 → Fin 8 → ℕ × ℕ × ℕ × ℕ :=
  ![![(4,10,4,6), (0,8,2,5), (3,8,2,6), (3,2,0,5), (4,2,1,1), (3,3,4,6), (0,4,4,6), (2,4,4,6)],
    ![(0,8,2,5), (2,8,2,5), (0,8,2,5), (2,3,0,5), (2,2,1,5), (2,4,1,1), (0,8,2,5), (2,8,2,5)],
    ![(3,8,2,6), (0,8,2,5), (5,8,3,11), (1,1,0,4), (5,5,1,4), (0,1,0,6), (0,3,3,11), (0,6,3,3)],
    ![(3,2,0,5), (2,3,0,5), (1,1,0,4), (3,3,0,6), (2,0,0,5), (3,0,0,4), (3,3,0,6), (3,3,0,6)],
    ![(4,2,1,1), (2,2,1,5), (5,5,1,4), (2,0,0,5), (5,5,2,6), (0,0,0,3), (5,5,2,4), (2,3,2,6)],
    ![(3,3,4,6), (2,4,1,1), (0,1,0,6), (3,0,0,4), (0,0,0,3), (3,5,4,6), (3,5,4,6), (3,0,4,6)],
    ![(0,4,4,6), (0,8,2,5), (0,3,3,11), (3,3,0,6), (5,5,2,4), (3,5,4,6), (5,8,4,11), (3,3,0,0)],
    ![(2,4,4,6), (2,8,2,5), (0,6,3,3), (3,3,0,6), (2,3,2,6), (3,0,4,6), (3,3,0,0), (3,8,4,6)]]
def threeScore := fun (a b c₁ d e f g₁ h i : ℕ) =>
      max (a + max (e+i) (f+h)) (max (b + max (d+i) (f+g₁)) (c₁ + max (d+h) (e+g₁)))
def D := fun (u v w : ℕ × ℕ × ℕ × ℕ) =>
      (threeScore u.2.1 u.2.2.1 u.2.2.2 v.2.1 v.2.2.1 v.2.2.2 w.2.1 w.2.2.1 w.2.2.2,
       threeScore u.1 u.2.2.1 u.2.2.2 v.1 v.2.2.1 v.2.2.2 w.1 w.2.2.1 w.2.2.2,
       threeScore u.1 u.2.1 u.2.2.2 v.1 v.2.1 v.2.2.2 w.1 w.2.1 w.2.2.2,
       threeScore u.1 u.2.1 u.2.2.1 v.1 v.2.1 v.2.2.1 w.1 w.2.1 w.2.2.1)
lemma check :
    ∀ a b : Fin 8, a < b → ∀ c₁ : Fin 8, a < c₁ → c₁ ≠ b →
    ∀ d : Fin 8, c₁ < d → d ≠ b → ∀ e : Fin 8, c₁ < e → e ≠ b → e ≠ d →
    ∀ f : Fin 8, e < f → f ≠ b → f ≠ d →
        [a,b,c₁,d,e,f] = [2,3,4,5,6,7] ∨ [a,b,c₁,d,e,f] = [0,4,1,5,6,7] ∨
        (8,8,8,5) ≤ D (w a b) (w c₁ d) (w e f) ∨
        (6,6,9,9) ≤ D (w a b) (w c₁ d) (w e f) := by
  decide +kernel
end SubsidyParetoCheck

theorem subsidy_pareto_cofactor_gap :
    let threeScore := fun (a b c₁ d e f g₁ h i : ℕ) =>
      max (a + max (e+i) (f+h)) (max (b + max (d+i) (f+g₁)) (c₁ + max (d+h) (e+g₁)))
    let D := fun (u v w : ℕ × ℕ × ℕ × ℕ) =>
      (threeScore u.2.1 u.2.2.1 u.2.2.2 v.2.1 v.2.2.1 v.2.2.2 w.2.1 w.2.2.1 w.2.2.2,
       threeScore u.1 u.2.2.1 u.2.2.2 v.1 v.2.2.1 v.2.2.2 w.1 w.2.2.1 w.2.2.2,
       threeScore u.1 u.2.1 u.2.2.2 v.1 v.2.1 v.2.2.2 w.1 w.2.1 w.2.2.2,
       threeScore u.1 u.2.1 u.2.2.1 v.1 v.2.1 v.2.2.1 w.1 w.2.1 w.2.2.1)
    let H := fun (u v w z : ℕ × ℕ × ℕ × ℕ) =>
      let q := D u v w
      max (max (q.1+z.1) (q.2.1+z.2.1)) (max (q.2.2.1+z.2.2.1) (q.2.2.2+z.2.2.2))
    ∃ w : Fin 8 → Fin 8 → ℕ × ℕ × ℕ × ℕ,
      (∀ i j, w i j = w j i ∧ w i j ≤ w i i) ∧
      D (w 2 3) (w 4 5) (w 6 7) = (7,7,7,4) ∧
      D (w 0 4) (w 1 5) (w 6 7) = (5,5,8,8) ∧
      H (w 2 3) (w 4 5) (w 0 0) (w 1 1) < H (w 2 3) (w 4 5) (w 6 7) (w 0 0) ∧
      H (w 1 5) (w 6 7) (w 2 2) (w 3 3) < H (w 0 4) (w 1 5) (w 6 7) (w 2 2) ∧
      ∀ a b c₁ d e f : Fin 8, [a,b,c₁,d,e,f].Nodup →
        a < b → c₁ < d → e < f → a < c₁ → c₁ < e →
        [a,b,c₁,d,e,f] = [2,3,4,5,6,7] ∨ [a,b,c₁,d,e,f] = [0,4,1,5,6,7] ∨
        (8,8,8,5) ≤ D (w a b) (w c₁ d) (w e f) ∨
        (6,6,9,9) ≤ D (w a b) (w c₁ d) (w e f) := by
  refine ⟨SubsidyParetoCheck.w, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro a b c₁ d e f h ab cd ef ac ce
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyParetoCheck.check a b ab c₁ ac (by grind) d cd (by grind) e ce
    (by grind) (by grind) f ef (by grind) (by grind)
