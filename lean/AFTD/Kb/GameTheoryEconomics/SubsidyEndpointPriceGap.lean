import AFTD.Prelude

/-!
# subsidy_endpoint_price_gap

Topic: fair_division   Node: 4675ef92602f

Provenance: original. Related work: OP-4525, IN-2974. Experiments 82721, 82823, 82826 and 82830. Obstruction to two proposed ways to select a two-short menu.

For a column s=(s1,s2) and t=(t1,t2) of natural numbers define H(s,t)=max(s1+t2,s2+t1). There exist functions X on {0,1,2,3} and P on its Cartesian square, both taking values in pairs of natural numbers. Require P(i,j)=P(j,i) and P(i,j)≤X(i) coordinatewise for all i,j including equal indices. Require H(X(2),X(3))=9 and max(H(P(0,1),X(2)),H(P(0,1),X(3)))=10. For every listing a,b,x,y of four distinct indices with a<b and x<y put B=P(a,b), D=H(X(x),X(y)), R=H(B,X(x)), S=H(B,X(y)), U=max(B1+D,X(x)1+S,X(y)1+R), V=max(B2+D,X(x)2+S,X(y)2+R). Then either (a,b)=(0,1) or 10<max(R,S)≤D. Furthermore for every such listing including (0,1) there exist i in {a,b}, j in {x,y} such that P(i,j)1+D<U and P(i,j)2+D<V hold simultaneously.
-/

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
namespace SubsidyPriceCheck
def X : Fin 4 → ℕ × ℕ := ![(9,8),(10,8),(3,8),(1,5)]
def P : Fin 4 → Fin 4 → ℕ × ℕ := ![
  ![(0,0),(2,0),(3,0),(1,5)],
  ![(2,0),(0,0),(3,0),(1,4)],
  ![(3,0),(3,0),(0,0),(0,3)],
  ![(1,5),(1,4),(0,3),(0,0)]]
end SubsidyPriceCheck

theorem subsidy_endpoint_price_gap :
    let H := fun (s t : ℕ × ℕ) => max (s.1+t.2) (s.2+t.1)
    ∃ (X : Fin 4 → ℕ × ℕ) (P : Fin 4 → Fin 4 → ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      H (X 2) (X 3) = 9 ∧ max (H (P 0 1) (X 2)) (H (P 0 1) (X 3)) = 10 ∧
      ∀ a b x y : Fin 4, [a,b,x,y].Nodup → a < b → x < y →
        let B := P a b
        let D := H (X x) (X y)
        let R := H B (X x)
        let S := H B (X y)
        let U := max (B.1+D) (max ((X x).1+S) ((X y).1+R))
        let V := max (B.2+D) (max ((X x).2+S) ((X y).2+R))
        ((a,b) = (0,1) ∨ (10 < max R S ∧ max R S ≤ D)) ∧
        ∃ i j : Fin 4, (i = a ∨ i = b) ∧ (j = x ∨ j = y) ∧
          (P i j).1 + D < U ∧ (P i j).2 + D < V := by
  refine ⟨SubsidyPriceCheck.X,SubsidyPriceCheck.P,?_⟩
  decide +kernel
