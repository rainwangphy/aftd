import AFTD.Prelude

/-!
# subsidy_designated_pair_gap

Topic: fair_division   Node: 824b874a4c31

Provenance: original. Related work: OP-4525, IN-3117. Experiments 89188, 89194, 89198, 89199 and 89204 on varying an entire column of pair scores.

For three triples of natural numbers let D be the maximum of the six sums taking the first coordinate of one triple, the second of another and the third of the remaining triple. There exist functions X on {0,...,5} and P on its Cartesian square, both with values in triples of natural numbers, satisfying P(i,j)=P(j,i) and P(i,j)≤X(i) componentwise for all i,j including equal indices, with the following property. For every six distinct a,b,c,d,x,y in {0,...,5} with a<b, c<d and x<y put v=P(c,d), s=X(x), t=X(y). At least one of the three triples u obtained by taking the coordinatewise minimum of X(a) and X(b) and setting two of its coordinates to zero satisfies min(D(u,s,t),D(v,s,t)) < max(D(u,v,s),D(u,v,t)).
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 8192
namespace SubsidyDesignated
def X : Fin 6 → ℕ × ℕ × ℕ := ![(3,5,4),(5,3,2),(4,1,5),(5,3,3),(4,1,5),(3,5,4)]
def P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ := ![
  ![(0,0,0),(1,3,2),(1,1,4),(1,3,1),(3,1,4),(1,5,1)],
  ![(1,3,2),(0,0,0),(4,1,2),(5,1,1),(4,1,1),(1,3,1)],
  ![(1,1,4),(4,1,2),(0,0,0),(4,1,3),(1,1,5),(3,1,4)],
  ![(1,3,1),(5,1,1),(4,1,3),(0,0,0),(4,1,3),(1,3,2)],
  ![(3,1,4),(4,1,1),(1,1,5),(4,1,3),(0,0,0),(3,1,4)],
  ![(1,5,1),(1,3,1),(3,1,4),(1,3,2),(3,1,4),(0,0,0)]]
def D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
lemma check : ∀ a b : Fin 6, a < b → ∀ c : Fin 6, c ∉ [a,b] →
    ∀ d : Fin 6, c < d → d ∉ [a,b] → ∀ x : Fin 6, x ∉ [a,b,c,d] →
    ∀ y : Fin 6, x < y → y ∉ [a,b,c,d] →
        let bad := fun u =>
          min (D u (X x) (X y)) (D (P c d) (X x) (X y)) <
          max (D u (P c d) (X x)) (D u (P c d) (X y))
        bad (min (X a).1 (X b).1,0,0) ∨
        bad (0,min (X a).2.1 (X b).2.1,0) ∨
        bad (0,0,min (X a).2.2 (X b).2.2) := by
  decide +kernel
end SubsidyDesignated

theorem subsidy_designated_pair_gap :
    let D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    ∃ (X : Fin 6 → ℕ × ℕ × ℕ) (P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      ∀ a b c d x y : Fin 6, [a,b,c,d,x,y].Nodup →
        a < b → c < d → x < y →
        let bad := fun u =>
          min (D u (X x) (X y)) (D (P c d) (X x) (X y)) <
          max (D u (P c d) (X x)) (D u (P c d) (X y))
        bad (min (X a).1 (X b).1,0,0) ∨
        bad (0,min (X a).2.1 (X b).2.1,0) ∨
        bad (0,0,min (X a).2.2 (X b).2.2) := by
  refine ⟨SubsidyDesignated.X, SubsidyDesignated.P, by decide, ?_⟩
  intro a b c d x y h ab cd xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyDesignated.check a b ab c (by simp; grind) d cd (by simp; grind)
    x (by simp; grind) y xy (by simp; grind)
