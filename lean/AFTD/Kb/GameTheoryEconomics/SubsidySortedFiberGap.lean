import AFTD.Prelude

/-!
# subsidy_sorted_fiber_gap

Topic: fair_division   Node: 63d00ba21f9f

Provenance: original. Related work: OP-4525, IN-2974. Six-good obstruction to choosing a menu by minimizing the two sorted retained scores with the free goods fixed. Experiments 83071, 83085, 83105, 83109 and 83121.

For triples of natural numbers put D(x,y,z) equal to the maximum of all six sums taking a first coordinate from one triple, a second coordinate from a different triple and a third coordinate from the remaining triple. Put M(a,b,x,y) = (min(D(a,b,x),D(a,b,y)), max(D(a,b,x),D(a,b,y)), min(D(a,x,y),D(b,x,y))). For triples p,q say p beats q if p3<p2 and p1<q1 and p2<q2, with subscripts starting at one. There exist functions X on {0,...,5} and P on its Cartesian square, both taking values in triples of natural numbers, such that P(i,j)=P(j,i) and P(i,j)≤X(i) componentwise for all i,j including equal indices and the following holds for every six distinct a,b,c,d,x,y in {0,...,5} with a<b, c<d, a<c and x<y. Write q=M(P(a,b),P(c,d),X(x),X(y)). Then either q3<q2 or M(P(a,c),P(b,d),X(x),X(y)) beats q or M(P(a,d),P(b,c),X(x),X(y)) beats q.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 8192
namespace SubsidyFiberCheck
def X : Fin 6 → ℕ × ℕ × ℕ := ![(21,21,14),(15,11,23),(14,16,12),(20,20,13),(16,16,22),(14,27,14)]
def P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ := ![
  ![(0,0,0),(15,0,14),(14,0,4),(20,0,7),(16,0,0),(13,17,0)],
  ![(15,0,14),(0,0,0),(0,0,9),(15,0,13),(13,0,15),(0,11,14)],
  ![(14,0,4),(0,0,9),(0,0,0),(0,13,0),(10,10,3),(4,0,12)],
  ![(20,0,7),(15,0,13),(0,13,0),(0,0,0),(16,13,13),(0,17,0)],
  ![(16,0,0),(13,0,15),(10,10,3),(16,13,13),(0,0,0),(14,16,12)],
  ![(13,17,0),(0,11,14),(4,0,12),(0,17,0),(14,16,12),(0,0,0)]]
def D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
abbrev M := fun (a b x y : ℕ × ℕ × ℕ) =>
      (min (D a b x) (D a b y), max (D a b x) (D a b y), min (D a x y) (D b x y))
abbrev beats := fun (p q : ℕ × ℕ × ℕ) =>
      p.2.2 < p.2.1 ∧ p.1 < q.1 ∧ p.2.1 < q.2.1
lemma check : ∀ a b : Fin 6, a < b → ∀ c : Fin 6, a < c → c ≠ b →
    ∀ d : Fin 6, c < d → d ≠ b → ∀ x : Fin 6, x ∉ [a,b,c,d] →
    ∀ y : Fin 6, x < y → y ∉ [a,b,c,d] →
        let q := M (P a b) (P c d) (X x) (X y)
        q.2.2 < q.2.1 ∨ beats (M (P a c) (P b d) (X x) (X y)) q ∨
          beats (M (P a d) (P b c) (X x) (X y)) q := by
  decide +kernel
end SubsidyFiberCheck

theorem subsidy_sorted_fiber_gap :
    let D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let M := fun (a b x y : ℕ × ℕ × ℕ) =>
      (min (D a b x) (D a b y), max (D a b x) (D a b y), min (D a x y) (D b x y))
    let beats := fun (p q : ℕ × ℕ × ℕ) =>
      p.2.2 < p.2.1 ∧ p.1 < q.1 ∧ p.2.1 < q.2.1
    ∃ (X : Fin 6 → ℕ × ℕ × ℕ) (P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      ∀ a b c d x y : Fin 6, [a,b,c,d,x,y].Nodup →
        a < b → c < d → a < c → x < y →
        let q := M (P a b) (P c d) (X x) (X y)
        q.2.2 < q.2.1 ∨ beats (M (P a c) (P b d) (X x) (X y)) q ∨
          beats (M (P a d) (P b c) (X x) (X y)) q := by
  refine ⟨SubsidyFiberCheck.X,SubsidyFiberCheck.P,by decide,?_⟩
  intro a b c d x y h ab cd ac xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyFiberCheck.check a b ab c ac (by grind) d cd (by grind)
    x (by simp; grind) y xy (by simp; grind)
