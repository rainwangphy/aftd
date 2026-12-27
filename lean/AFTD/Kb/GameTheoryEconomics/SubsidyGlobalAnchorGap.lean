import AFTD.Prelude

/-!
# subsidy_global_anchor_gap

Topic: fair_division   Node: b2e98f6606e9

Provenance: original. Related work: OP-4525, IN-2862. Counterexample to global anchor minimization for the two-short deletion criterion. Experiments 82028, 82040, 82041.

There is a symmetric table on six goods with entries triples of natural numbers. Each coordinate is a known row. Diagonal entries score singletons and each pair entry is componentwise at most the entry at either endpoint. Write H for maximum assignment welfare of three columns on the three rows. For any fixed singleton x, partition the other goods into a singleton y and pairs ab, cd so as to minimize H(x,ab,cd). For every minimizer, H(y,ab,cd) strictly exceeds at least one of H(x,y,ab) and H(x,y,cd). Thus no choice of anchor and no tie breaking in this rule yields the two-short deletion inequalities.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096
namespace SubsidyAnchorCheck
def H := fun (u v z : ℕ × ℕ × ℕ) =>
      max (u.1 + max (v.2.1 + z.2.2) (z.2.1 + v.2.2))
        (max (v.1 + max (u.2.1 + z.2.2) (z.2.1 + u.2.2))
             (z.1 + max (u.2.1 + v.2.2) (v.2.1 + u.2.2)))
def w : Fin 6 → Fin 6 → ℕ × ℕ × ℕ :=
  ![![(8,8,3), (0,6,0), (0,8,3), (8,0,0), (7,0,0), (5,6,0)],
    ![(0,6,0), (2,7,9), (0,7,3), (0,0,6), (0,0,6), (2,6,1)],
    ![(0,8,3), (0,7,3), (6,11,5), (6,0,5), (6,0,4), (5,5,3)],
    ![(8,0,0), (0,0,6), (6,0,5), (11,2,6), (0,0,6), (8,2,0)],
    ![(7,0,0), (0,0,6), (6,0,4), (0,0,6), (11,0,6), (8,0,3)],
    ![(5,6,0), (2,6,1), (5,5,3), (8,2,0), (8,0,3), (8,6,3)]]
def cutoff : Fin 6 → ℕ := ![18,17,18,18,19,17]

lemma witness (x : Fin 6) : ∃ y a b c d : Fin 6,
    [x,y,a,b,c,d].Nodup ∧ H (w x x) (w a b) (w c d) ≤ cutoff x := by
  fin_cases x
  · exact ⟨3,1,5,2,4, by decide, by decide⟩
  · exact ⟨5,0,2,3,4, by decide, by decide⟩
  · exact ⟨5,0,1,3,4, by decide, by decide⟩
  · exact ⟨1,0,4,2,5, by decide, by decide⟩
  · exact ⟨1,0,3,2,5, by decide, by decide⟩
  · exact ⟨3,0,4,1,2, by decide, by decide⟩

lemma check : ∀ x y : Fin 6, y ≠ x →
    ∀ a : Fin 6, a ∉ [y,x] → ∀ b : Fin 6, b ∉ [a,y,x] →
    ∀ c : Fin 6, c ∉ [b,a,y,x] → ∀ d : Fin 6, d ∉ [c,b,a,y,x] →
    H (w x x) (w a b) (w c d) ≤ cutoff x →
    min (H (w x x) (w y y) (w a b)) (H (w x x) (w y y) (w c d)) <
      H (w y y) (w a b) (w c d) := by
  decide +kernel
end SubsidyAnchorCheck

theorem subsidy_global_anchor_gap :
    let H := fun (u v z : ℕ × ℕ × ℕ) =>
      max (u.1 + max (v.2.1 + z.2.2) (z.2.1 + v.2.2))
        (max (v.1 + max (u.2.1 + z.2.2) (z.2.1 + u.2.2))
             (z.1 + max (u.2.1 + v.2.2) (v.2.1 + u.2.2)))
    ∃ w : Fin 6 → Fin 6 → ℕ × ℕ × ℕ,
      (∀ i j, w i j = w j i ∧ w i j ≤ w i i) ∧
      ∀ x y a b c d : Fin 6, [x,y,a,b,c,d].Nodup →
      (∀ z i j k l : Fin 6, [x,z,i,j,k,l].Nodup →
        H (w x x) (w a b) (w c d) ≤ H (w x x) (w i j) (w k l)) →
      min (H (w x x) (w y y) (w a b)) (H (w x x) (w y y) (w c d)) <
        H (w y y) (w a b) (w c d) := by
  refine ⟨SubsidyAnchorCheck.w, by decide, ?_⟩
  intro x y a b c d hd hmin
  obtain ⟨z,i,j,k,l,hn,h⟩ := SubsidyAnchorCheck.witness x
  have rev : [d,c,b,a,y,x].Nodup := List.nodup_reverse.mpr hd
  simp only [List.nodup_cons] at rev
  rcases rev with ⟨hd',hc,hb,ha,hy,_⟩
  exact SubsidyAnchorCheck.check x y (by simpa using hy) a ha b hb c hc d hd'
    ((hmin z i j k l hn).trans h)
