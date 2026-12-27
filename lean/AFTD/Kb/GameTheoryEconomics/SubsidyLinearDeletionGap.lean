import AFTD.Prelude

/-!
# subsidy_linear_deletion_gap

Topic: fair_division   Node: de939f723672

Provenance: original. Related work: OP-4525, IN-2974. Experiments 82791 and 82803. Counterexample to a linear potential for selecting a menu in the eight-good residual.

For triples of natural numbers define D(x,y,z) to be the maximum of all six sums selecting the first coordinate of one triple, second of another and third of the remaining one. Put H(a,b,c,d)=max(a3+D(b,c,d), b3+D(a,c,d), c3+D(a,b,d), d3+D(a,b,c)), with subscript 3 meaning the third coordinate. Thus two of four rows have identical values. There exist functions X on {0,...,7} and P on its Cartesian square, both valued in triples of natural numbers, with P(i,j)=P(j,i) and P(i,j)≤X(i) coordinatewise for all i,j including equal indices. With A=P(0,1), B=P(4,5), E=P(6,7), x=X(2), y=X(3), require H(A,B,E,x)=193, H(A,B,E,y)=188, H(B,E,x,y)=192, H(A,E,x,y)=224, H(A,B,x,y)=224. For any list a,b,c,d,e,f,i,j of eight distinct indices with a<b, c<d, e<f, a<c<e and i<j, either the list is (0,1,4,5,6,7,2,3) or, putting A=P(a,b), B=P(c,d), E=P(e,f), x=X(i), y=X(j), we have H(A,B,x,y)+H(A,E,x,y)+H(B,E,x,y)+128 ≤ 2(H(A,B,E,x)+H(A,B,E,y)).
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
namespace SubsidyLinearCheck
def X : Fin 8 → ℕ × ℕ × ℕ := ![(65,65,64), (65,65,64), (64,64,59), (64,59,59),
    (65,65,65), (65,65,65), (65,65,65), (65,65,65)]
def P : Fin 8 → Fin 8 → ℕ × ℕ × ℕ :=
  fun i j => if (i=4 ∧ j=5) ∨ (i=5 ∧ j=4) ∨ (i=6 ∧ j=7) ∨ (i=7 ∧ j=6) then (0,0,32)
  else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then (65,59,64)
  else (min (X i).1 (X j).1, min (X i).2.1 (X j).2.1, min (X i).2.2 (X j).2.2)
def D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
def H := fun (a b c₁ d : ℕ × ℕ × ℕ) =>
      max (a.2.2 + D b c₁ d) (max (b.2.2 + D a c₁ d)
        (max (c₁.2.2 + D a b d) (d.2.2 + D a b c₁)))
abbrev low := fun (a b c₁ x y : ℕ × ℕ × ℕ) =>
      H a b x y + H a c₁ x y + H b c₁ x y + 128 ≤ 2 * (H a b c₁ x + H a b c₁ y)
lemma check : ∀ a b : Fin 8, a < b → ∀ c₁ : Fin 8, a < c₁ → c₁ ≠ b →
    ∀ d : Fin 8, c₁ < d → d ≠ b → ∀ e : Fin 8, c₁ < e → e ≠ b → e ≠ d →
    ∀ f : Fin 8, e < f → f ≠ b → f ≠ d →
    ∀ x : Fin 8, x ∉ [a,b,c₁,d,e,f] →
    ∀ y : Fin 8, x < y → y ∉ [a,b,c₁,d,e,f] →
      (a,b,c₁,d,e,f,x,y) = (0,1,4,5,6,7,2,3) ∨
        low (P a b) (P c₁ d) (P e f) (X x) (X y) := by
  decide +kernel
end SubsidyLinearCheck

theorem subsidy_linear_deletion_gap :
    let D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let H := fun (a b c₁ d : ℕ × ℕ × ℕ) =>
      max (a.2.2 + D b c₁ d) (max (b.2.2 + D a c₁ d)
        (max (c₁.2.2 + D a b d) (d.2.2 + D a b c₁)))
    let low := fun (a b c₁ x y : ℕ × ℕ × ℕ) =>
      H a b x y + H a c₁ x y + H b c₁ x y + 128 ≤ 2 * (H a b c₁ x + H a b c₁ y)
    ∃ (X : Fin 8 → ℕ × ℕ × ℕ) (P : Fin 8 → Fin 8 → ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      (let A := P 0 1
       let B := P 4 5
       let E := P 6 7
       H A B E (X 2) = 193 ∧ H A B E (X 3) = 188 ∧
       H B E (X 2) (X 3) = 192 ∧ H A E (X 2) (X 3) = 224 ∧
       H A B (X 2) (X 3) = 224) ∧
      ∀ a b c₁ d e f x y : Fin 8, [a,b,c₁,d,e,f,x,y].Nodup →
        a < b → c₁ < d → e < f → a < c₁ → c₁ < e → x < y →
        (a,b,c₁,d,e,f,x,y) = (0,1,4,5,6,7,2,3) ∨
        low (P a b) (P c₁ d) (P e f) (X x) (X y) := by
  refine ⟨SubsidyLinearCheck.X, SubsidyLinearCheck.P, by decide, by decide, ?_⟩
  intro a b c₁ d e f x y h ab cd ef ac ce xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyLinearCheck.check a b ab c₁ ac (by grind) d cd (by grind) e ce
    (by grind) (by grind) f ef (by grind) (by grind) x (by simp; grind) y xy (by simp; grind)
