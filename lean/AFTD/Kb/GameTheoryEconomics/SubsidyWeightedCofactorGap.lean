import AFTD.Prelude

/-!
# subsidy_weighted_cofactor_gap

Topic: fair_division   Node: 6a1f094feabd

Provenance: original. Related work: OP-4525, IN-2862, experiments 82300, 82301, 82318. An obstruction to selecting a supported triple in the adjusted eight-good residual.

There exist two functions X and P, both existentially quantified in this assertion. For i,j in {0,...,7} let X(i) and P(i,j) be ordered pairs of natural numbers. Require P(i,j)=P(j,i) and P(i,j)≤X(i) componentwise for all i,j. Define D(a,b,c)=(a₁+b₁+c₁,max(a₂+b₁+c₁,a₁+b₂+c₁,a₁+b₁+c₂)) and H(a,b,c,x)=max(D(a,b,c)₁+x₂,D(a,b,c)₂+x₁). These are assignment scores for three ordinary rows and one exceptional row. Require D(P(0,1),P(4,5),P(6,7))=(15,12) and D(P(0,2),P(4,5),P(6,7))=(12,15). For every six distinct indices a,b,c,d,e,f with a<b, c<d, e<f and a<c<e, let A=P(a,b), B=P(c,d), E=P(e,f). Require that either both coordinates of D(A,B,E) are at least 14 or, for all indices x<y outside those six indices, min(H(A,B,X(x),X(y)),H(A,E,X(x),X(y)),H(B,E,X(x),X(y))) < max(H(A,B,E,X(x)),H(A,B,E,X(y))).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
namespace SubsidyWeightedCheck
def X : Fin 8 → ℕ × ℕ := ![(9,9), (9,9), (9,9), (8,8), (9,9), (9,9), (9,9), (9,9)]
def P : Fin 8 → Fin 8 → ℕ × ℕ :=
  ![![(8,8), (9,6), (6,9), (8,8), (8,8), (8,8), (8,8), (8,8)],
    ![(9,6), (8,8), (8,8), (8,8), (8,8), (8,8), (8,8), (8,8)],
    ![(6,9), (8,8), (8,8), (8,8), (8,8), (8,8), (8,8), (8,8)],
    ![(8,8), (8,8), (8,8), (8,8), (8,8), (8,8), (8,8), (8,8)],
    ![(8,8), (8,8), (8,8), (8,8), (8,8), (3,0), (8,8), (8,8)],
    ![(8,8), (8,8), (8,8), (8,8), (3,0), (8,8), (8,8), (8,8)],
    ![(8,8), (8,8), (8,8), (8,8), (8,8), (8,8), (8,8), (3,0)],
    ![(8,8), (8,8), (8,8), (8,8), (8,8), (8,8), (3,0), (8,8)]]
def D := fun (a b c₁ : ℕ × ℕ) =>
      (a.1+b.1+c₁.1, max (a.2+b.1+c₁.1) (max (a.1+b.2+c₁.1) (a.1+b.1+c₁.2)))
def H := fun (a b c₁ x : ℕ × ℕ) =>
      max ((D a b c₁).1+x.2) ((D a b c₁).2+x.1)
lemma check :
    ∀ a b : Fin 8, a < b → ∀ c₁ : Fin 8, a < c₁ → c₁ ≠ b →
    ∀ d : Fin 8, c₁ < d → d ≠ b → ∀ e : Fin 8, c₁ < e → e ≠ b → e ≠ d →
    ∀ f : Fin 8, e < f → f ≠ b → f ≠ d →
        let A := P a b
        let B := P c₁ d
        let E := P e f
        14 ≤ min (D A B E).1 (D A B E).2 ∨
          (∀ x y : Fin 8, x < y → x ∉ [a,b,c₁,d,e,f] → y ∉ [a,b,c₁,d,e,f] →
            min (H A B (X x) (X y)) (min (H A E (X x) (X y)) (H B E (X x) (X y))) <
              max (H A B E (X x)) (H A B E (X y))) := by
  decide +kernel
end SubsidyWeightedCheck

theorem subsidy_weighted_cofactor_gap :
    let D := fun (a b c₁ : ℕ × ℕ) =>
      (a.1+b.1+c₁.1, max (a.2+b.1+c₁.1) (max (a.1+b.2+c₁.1) (a.1+b.1+c₁.2)))
    let H := fun (a b c₁ x : ℕ × ℕ) =>
      max ((D a b c₁).1+x.2) ((D a b c₁).2+x.1)
    ∃ (X : Fin 8 → ℕ × ℕ) (P : Fin 8 → Fin 8 → ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      D (P 0 1) (P 4 5) (P 6 7) = (15,12) ∧
      D (P 0 2) (P 4 5) (P 6 7) = (12,15) ∧
      ∀ a b c₁ d e f : Fin 8, [a,b,c₁,d,e,f].Nodup →
        a < b → c₁ < d → e < f → a < c₁ → c₁ < e →
        let A := P a b
        let B := P c₁ d
        let E := P e f
        14 ≤ min (D A B E).1 (D A B E).2 ∨
          (∀ x y : Fin 8, x < y → x ∉ [a,b,c₁,d,e,f] → y ∉ [a,b,c₁,d,e,f] →
            min (H A B (X x) (X y)) (min (H A E (X x) (X y)) (H B E (X x) (X y))) <
              max (H A B E (X x)) (H A B E (X y))) := by
  refine ⟨SubsidyWeightedCheck.X,SubsidyWeightedCheck.P,by decide,by decide,by decide,?_⟩
  intro a b c₁ d e f h ab cd ef ac ce
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyWeightedCheck.check a b ab c₁ ac (by grind) d cd (by grind) e ce
    (by grind) (by grind) f ef (by grind) (by grind)
