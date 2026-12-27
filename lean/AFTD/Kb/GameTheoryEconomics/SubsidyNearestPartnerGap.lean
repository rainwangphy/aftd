import AFTD.Prelude

/-!
# subsidy_nearest_partner_gap

Topic: fair_division   Node: c8ea09c94eb1

Provenance: original. Related work: OP-4525, IN-2974, experiment 82896. Failure of the sufficient test of avoiding cheapest partners at both faces of every six-good menu.

For triples of natural numbers define D(x,y,z) to be the maximum of all six sums selecting the first coordinate of one triple, second of another and third of the remaining one. Define bad(U,c,d,x,y) by D(U,x,y) < max(min(D(U,x,c), D(U,x,d)), min(D(U,y,c), D(U,y,d))). There exist functions X on {0,...,5} and P on its Cartesian square, both with values in triples of natural numbers, satisfying P(i,j)=P(j,i) and P(i,j)≤X(i) componentwise for all i,j including equal indices, and also the following condition. For all distinct a,b,c,d,x,y in {0,...,5} with a<b, c<d, a<c and x<y, either bad(P(a,b),X(c),X(d),X(x),X(y)) or bad(P(c,d),X(a),X(b),X(x),X(y)) holds.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 8192
namespace SubsidyNearestCheck
def X : Fin 6 → ℕ × ℕ × ℕ :=
  ![(46,42,43),(43,46,42),(42,43,46),(54,41,41),(41,54,41),(41,41,54)]
def P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ := ![
  ![(0,0,0),(40,36,0),(36,0,40),(30,35,40),(0,0,40),(40,0,0)],
  ![(40,36,0),(0,0,0),(0,40,36),(0,40,0),(40,30,35),(40,0,0)],
  ![(36,0,40),(0,40,36),(0,0,0),(0,40,0),(0,0,40),(35,40,30)],
  ![(30,35,40),(0,40,0),(0,40,0),(0,0,0),(35,0,40),(0,40,35)],
  ![(0,0,40),(40,30,35),(0,0,40),(35,0,40),(0,0,0),(40,35,0)],
  ![(40,0,0),(40,0,0),(35,40,30),(0,40,35),(40,35,0),(0,0,0)]]
def D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
abbrev bad := fun (U c d x y : ℕ × ℕ × ℕ) =>
      D U x y < max (min (D U x c) (D U x d)) (min (D U y c) (D U y d))
lemma check : ∀ a b : Fin 6, a < b → ∀ c : Fin 6, a < c → c ≠ b →
    ∀ d : Fin 6, c < d → d ≠ b → ∀ x : Fin 6, x ∉ [a,b,c,d] →
    ∀ y : Fin 6, x < y → y ∉ [a,b,c,d] →
      bad (P a b) (X c) (X d) (X x) (X y) ∨
      bad (P c d) (X a) (X b) (X x) (X y) := by
  decide +kernel
end SubsidyNearestCheck

theorem subsidy_nearest_partner_gap :
    let D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let bad := fun (U c d x y : ℕ × ℕ × ℕ) =>
      D U x y < max (min (D U x c) (D U x d)) (min (D U y c) (D U y d))
    ∃ (X : Fin 6 → ℕ × ℕ × ℕ) (P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      ∀ a b c d x y : Fin 6, [a,b,c,d,x,y].Nodup →
        a < b → c < d → a < c → x < y →
        bad (P a b) (X c) (X d) (X x) (X y) ∨
        bad (P c d) (X a) (X b) (X x) (X y) := by
  refine ⟨SubsidyNearestCheck.X,SubsidyNearestCheck.P,by decide,?_⟩
  intro a b c d x y h ab cd ac xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyNearestCheck.check a b ab c ac (by grind) d cd (by grind)
    x (by simp; grind) y xy (by simp; grind)
