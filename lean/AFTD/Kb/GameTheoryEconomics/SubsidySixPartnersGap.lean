import AFTD.Prelude

/-!
# subsidy_six_partners_gap

Topic: fair_division   Node: d52bb7842dd0

Provenance: original. Related work: OP-4525, IN-3117. Six partners for a designated good. Experiments 89466, 89469, 89471, 89472 and 89477.

For four quadruples of natural numbers let W be the maximum of the 24 sums using the first coordinate of one quadruple, the second coordinate of a different quadruple, the third coordinate of a third and the fourth coordinate of the remaining one. There are functions X and A from the seven indices 0 through 6 to quadruples of natural numbers and a symmetric function P from pairs of indices to such quadruples. For all indices i and j including equal indices, A(i) and P(i,j) are each at most X(i) coordinatewise. For five columns A(i), P(a,b), P(c,d), X(x), X(y) in this order, let L be the minimum W after deleting one of the first three columns, and let R be the maximum W after deleting one of the last two. For i,a,b,c,d,x,y equal to 6,2,3,4,5,0,1 respectively, R is at most L. For every seven distinct indices i,a,b,c,d,x,y with i less than 6, a less than b, c less than d, a less than c and x less than y, L is strictly less than R.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
namespace SubsidyForcedPartner
def X : Fin 7 → ℕ × ℕ × ℕ × ℕ := ![(2,0,13,4),(11,9,11,4),(3,15,0,3),(2,0,12,4),(8,12,5,7),(3,15,0,3),(5,5,5,4)]
def A : Fin 7 → ℕ × ℕ × ℕ × ℕ := ![(0,0,13,4),(0,0,11,2),(0,15,0,0),(2,0,12,3),(0,12,0,0),(0,15,0,0),(5,5,5,4)]
def P : Fin 7 → Fin 7 → ℕ × ℕ × ℕ × ℕ := ![
  ![(0,0,0,0),(0,0,5,4),(1,0,0,3),(0,0,4,4),(0,0,4,4),(1,0,0,3),(0,0,4,4)],
  ![(0,0,5,4),(0,0,0,0),(3,9,0,3),(0,0,4,4),(5,0,0,0),(3,9,0,3),(5,0,0,0)],
  ![(1,0,0,3),(3,9,0,3),(0,0,0,0),(1,0,0,3),(3,1,0,3),(3,0,0,3),(3,3,0,3)],
  ![(0,0,4,4),(0,0,4,4),(1,0,0,3),(0,0,0,0),(2,0,5,4),(1,0,0,3),(2,0,4,4)],
  ![(0,0,4,4),(5,0,0,0),(3,1,0,3),(2,0,5,4),(0,0,0,0),(3,1,0,3),(5,5,5,4)],
  ![(1,0,0,3),(3,9,0,3),(3,0,0,3),(1,0,0,3),(3,1,0,3),(0,0,0,0),(3,3,0,3)],
  ![(0,0,4,4),(5,0,0,0),(3,3,0,3),(2,0,4,4),(5,5,5,4),(3,3,0,3),(0,0,0,0)]]
def H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
def W := fun (u v s t : ℕ × ℕ × ℕ × ℕ) =>
      max (max (u.1 + H v.2 s.2 t.2) (v.1 + H u.2 s.2 t.2))
          (max (s.1 + H u.2 v.2 t.2) (t.1 + H u.2 v.2 s.2))
lemma check : ∀ i : Fin 7, i.val < 6 →
    ∀ a : Fin 7, a ≠ i → ∀ b : Fin 7, a < b → b ≠ i →
    ∀ c : Fin 7, a < c → c ∉ [i,b] →
    ∀ d : Fin 7, c < d → d ∉ [i,b] →
    ∀ x : Fin 7, x ∉ [i,a,b,c,d] →
    ∀ y : Fin 7, x < y → y ∉ [i,a,b,c,d] →
        let C := A i
        let U := P a b
        let V := P c d
        let S := X x
        let T := X y
        min (W U V S T) (min (W C V S T) (W C U S T)) <
          max (W C U V S) (W C U V T) := by
  decide +kernel
end SubsidyForcedPartner

theorem subsidy_six_partners_gap :
    let H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let W := fun (u v s t : ℕ × ℕ × ℕ × ℕ) =>
      max (max (u.1 + H v.2 s.2 t.2) (v.1 + H u.2 s.2 t.2))
          (max (s.1 + H u.2 v.2 t.2) (t.1 + H u.2 v.2 s.2))
    ∃ (X A : Fin 7 → ℕ × ℕ × ℕ × ℕ) (P : Fin 7 → Fin 7 → ℕ × ℕ × ℕ × ℕ),
      (∀ i, A i ≤ X i) ∧
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      (max (W (A 6) (P 2 3) (P 4 5) (X 0)) (W (A 6) (P 2 3) (P 4 5) (X 1)) ≤
        min (W (P 2 3) (P 4 5) (X 0) (X 1))
          (min (W (A 6) (P 4 5) (X 0) (X 1)) (W (A 6) (P 2 3) (X 0) (X 1)))) ∧
      ∀ i a b c d x y : Fin 7, [i,a,b,c,d,x,y].Nodup →
        i.val < 6 → a < b → c < d → a < c → x < y →
        let C := A i
        let U := P a b
        let V := P c d
        let S := X x
        let T := X y
        min (W U V S T) (min (W C V S T) (W C U S T)) <
          max (W C U V S) (W C U V T) := by
  refine ⟨SubsidyForcedPartner.X, SubsidyForcedPartner.A, SubsidyForcedPartner.P,
    by decide, by decide, by decide, ?_⟩
  intro i a b c d x y h hi ab cd ac xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyForcedPartner.check i hi a (by grind) b ab (by grind)
    c ac (by simp; grind) d cd (by simp; grind)
    x (by simp; grind) y xy (by simp; grind)
