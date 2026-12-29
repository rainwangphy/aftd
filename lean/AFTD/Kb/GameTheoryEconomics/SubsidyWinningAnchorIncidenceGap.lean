import AFTD.Prelude

/-!
# subsidy_winning_anchor_incidence_gap

Topic: fair_division   Node: 3ed4876ab12b

Provenance: original. Related work: OP-4525, IN-3117. Maximizing free label on six goods. Experiments 89235 and 89236.

For six goods let X score each singleton and P score each pair, with three natural coordinates, one per row. Write D for the best assignment of three columns to the three rows. There are X and symmetric P with P(i,j)≤X(i) componentwise for all i,j, such that every menu of two pairs and two free goods has the following obstruction. Exactly one free good gives the higher assignment score together with the two pairs. Retain it. There is a donor pair with the following property. Replacing that pair by the other free good together with either donor endpoint strictly lowers the best assignment score on the two pairs and retained good. Menus are enumerated by six distinct indices a,b,c,d,x,y with a<b, c<d, a<c, x<y, giving pairs ab and cd and free goods x,y.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 8192
namespace SubsidyWinningIncidence
def X : Fin 6 → ℕ × ℕ × ℕ := ![(8,8,13),(7,13,9),(12,7,5),(13,10,7),(0,8,10),(11,9,12)]
def P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ := ![
  ![(0,0,0),(7,5,0),(6,0,0),(5,0,7),(0,8,6),(8,0,3)],
  ![(7,5,0),(0,0,0),(3,6,0),(3,6,0),(0,8,7),(2,6,4)],
  ![(6,0,0),(3,6,0),(0,0,0),(4,6,5),(0,0,5),(0,7,0)],
  ![(5,0,7),(3,6,0),(4,6,5),(0,0,0),(0,0,5),(0,7,0)],
  ![(0,8,6),(0,8,7),(0,0,5),(0,0,5),(0,0,0),(0,8,0)],
  ![(8,0,3),(2,6,4),(0,7,0),(0,7,0),(0,8,0),(0,0,0)]]
def D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
lemma check : ∀ a b : Fin 6, a < b → ∀ c : Fin 6, a < c → c ≠ b →
    ∀ d : Fin 6, c < d → d ≠ b → ∀ x : Fin 6, x ∉ [a,b,c,d] →
    ∀ y : Fin 6, x < y → y ∉ [a,b,c,d] →
        let A := P a b
        let B := P c d
        let S := X x
        let T := X y
        (D A B T < D A B S ∧
          (max (D (P y a) B S) (D (P y b) B S) < D A B S ∨
           max (D A (P y c) S) (D A (P y d) S) < D A B S)) ∨
        (D A B S < D A B T ∧
          (max (D (P x a) B T) (D (P x b) B T) < D A B T ∨
           max (D A (P x c) T) (D A (P x d) T) < D A B T)) := by
  decide +kernel
end SubsidyWinningIncidence

theorem subsidy_winning_anchor_incidence_gap :
    let D := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    ∃ (X : Fin 6 → ℕ × ℕ × ℕ) (P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      ∀ a b c d x y : Fin 6, [a,b,c,d,x,y].Nodup →
        a < b → c < d → a < c → x < y →
        let A := P a b
        let B := P c d
        let S := X x
        let T := X y
        (D A B T < D A B S ∧
          (max (D (P y a) B S) (D (P y b) B S) < D A B S ∨
           max (D A (P y c) S) (D A (P y d) S) < D A B S)) ∨
        (D A B S < D A B T ∧
          (max (D (P x a) B T) (D (P x b) B T) < D A B T ∨
           max (D A (P x c) T) (D A (P x d) T) < D A B T)) := by
  refine ⟨SubsidyWinningIncidence.X,SubsidyWinningIncidence.P,by decide,?_⟩
  intro a b c d x y h ab cd ac xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyWinningIncidence.check a b ab c ac (by grind) d cd (by grind)
    x (by simp; grind) y xy (by simp; grind)
