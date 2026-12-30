import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapMarkedRank
import AFTD.Kb.Tcs.KneserOverlapPrefixMixture
import AFTD.Kb.Tcs.KneserOverlapNestedDensity

/-!
# kneser_marked_shadow_bound

Topic: combinatorics   Node: 16a944bf835a

Provenance: original. Related work: OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Shadow bound in the marked-head reduction.

Let U be a finite set of natural numbers of size m, w a member and s,t natural numbers with s positive. Call B eligible when |B|≤t or when w is absent and |B|+t<m. Let X be a down-set of eligible subsets of U with |A∪B|+s<m for each A,B in X. Let a finite family Y contain every eligible B in U disjoint from some A in X with |A|+|B|+s=m. Write x(j),y(j) for the counts of all members of X,Y of size j. For any nonnegative rational function v on natural ranks, the sum of v(j)(x(j)−y(m−s−j)) over 0≤j≤m−s is at most the sum over 0≤j<a of v(j) times binomial(m,j) minus v(j) times binomial(m−1,m−s−j) if m−s−j+t<m, with this second term zero otherwise, for some natural a≤min(t+1,m−s−t). All subtractions within natural indices and bounds truncate at zero.
-/

open Finset in
theorem kneser_marked_shadow_bound (U : Finset ℕ) {w t s : ℕ} (hw : w ∈ U) (hs : 0 < s)
    (X Y : Finset (Finset ℕ)) (v : ℕ → ℚ) (nonneg : ∀ j, 0 ≤ v j)
    (sub : ∀ A ∈ X, A ⊆ U)
    (rej : ∀ A ∈ X, A.card ≤ t ∨ (w ∉ A ∧ A.card+t < U.card))
    (down : ∀ A ∈ X, ∀ B ⊆ A, B ∈ X)
    (full : ∀ A ∈ X, ∀ B ∈ X, (A ∪ B).card + s < U.card)
    (pay : ∀ A ∈ X, ∀ B ⊆ U, Disjoint A B → A.card+B.card+s = U.card →
      (B.card ≤ t ∨ (w ∉ B ∧ B.card+t < U.card)) → B ∈ Y) :
    let m := U.card
    let x (j) := (X.filter fun A => A.card = j).card
    let y (j) := (Y.filter fun A => A.card = j).card
    ∃ a ≤ min (t+1) (m-s-t),
      (∑ j ∈ range (m-s+1), v j * ((x j : ℚ) - y (m-s-j))) ≤
      ∑ j ∈ range a, v j * ((m.choose j : ℚ) -
        (if m-s-j+t < m then ((m-1).choose (m-s-j) : ℚ) else 0)) := by
  intro m x y
  let n := min (t+1) (m-s-t)
  let F (j) := X.filter fun A => A.card = j
  let G (j) := Y.filter fun A => A.card = j
  let g (j) := v j * ((x j : ℚ) - y (m-s-j))
  let L (j) := if m-s-j+t < m then (m-1).choose (m-s-j) else 0
  let f (j) := v j * ((m.choose j : ℚ) - L j)
  let r (j) := (x j : ℚ) / m.choose j
  have size (j) : F j ⊆ U.powersetCard j := by
    intro A ha
    obtain ⟨p,c⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨sub A p,c⟩
  have frac (j) (hj : j < n) : r j ≤ 1 := by
    have h : x j ≤ m.choose j := by
      change (F j).card ≤ U.card.choose j
      rw [← card_powersetCard]
      exact card_le_card (size j)
    have p : 0 < (m.choose j : ℚ) := by exact_mod_cast Nat.choose_pos (by unfold n at hj; omega : j ≤ m)
    unfold r
    rw [div_le_iff₀ p,one_mul]
    exact_mod_cast h
  have ant (i j) (ij : i ≤ j) (hj : j < n) : r j ≤ r i := by
    have sj : j ≤ U.card := by unfold n m at hj; omega
    have b := kneser_overlap_nested_density U ij sj (F j) (F i) (size j)
      (fun A ha T ht q => mem_filter.mpr
        ⟨down A (mem_filter.mp ha).1 T q,(mem_powersetCard.mp ht).2⟩)
    have pj : 0 < (m.choose j : ℚ) := by exact_mod_cast Nat.choose_pos sj
    have pi : 0 < (m.choose i : ℚ) := by exact_mod_cast Nat.choose_pos (ij.trans sj)
    unfold r
    rw [div_le_div_iff₀ pj pi]
    change x j * m.choose i ≤ x i * m.choose j at b
    exact_mod_cast b
  obtain ⟨a,ha,h⟩ := kneser_overlap_prefix_mixture n r f
    (fun i _ => by unfold r; positivity) frac ant
  have bound (j) (hj : j < m-s+1) :
      g j ≤ if j < n then r j * f j else 0 := by
    by_cases out : m < s
    · have z : F j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A q
        have := full A (mem_filter.mp q).1 A (mem_filter.mp q).1
        unfold m at out
        omega
      have e : x j = 0 := by change (F j).card = _; rw [z,card_empty]
      rw [if_neg (by unfold n; omega : ¬j < n)]
      unfold g
      apply mul_nonpos_of_nonneg_of_nonpos (nonneg j)
      rw [e,Nat.cast_zero]
      exact sub_nonpos.mpr (Nat.cast_nonneg _)
    let d := m-s-j
    have eq : j+d+s = U.card := by change j + d + s = m; unfold d; omega
    have B := kneser_overlap_marked_rank (t := t) (j := j) (d := d) U hw (by omega)
      (F j) (G d) (size j)
      (fun A ha => by
        obtain ⟨p,c⟩ := mem_filter.mp ha
        rw [← c]
        exact rej A p)
      (fun A ha B hb => by
        have := full A (mem_filter.mp ha).1 B (mem_filter.mp hb).1
        omega)
      (fun A ha T ht q e => by
        obtain ⟨p,c⟩ := mem_filter.mp ha
        obtain ⟨u,b⟩ := mem_powersetCard.mp ht
        exact mem_filter.mpr ⟨pay A p T u q (by omega) (by rw [b]; exact e),b⟩)
    by_cases small : j < n
    · rw [if_pos small]
      rw [if_pos (by unfold n at small; unfold d; omega : j ≤ t ∧ t < d)] at B
      change x j * L j ≤ y d * m.choose j at B
      have p : 0 < (m.choose j : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ m)
      have pc : (x j : ℚ)*L j ≤ (y d : ℚ)*m.choose j := by exact_mod_cast B
      have key : (x j : ℚ) - y d ≤ r j * ((m.choose j : ℚ) - L j) := by
        unfold r
        rw [div_mul_eq_mul_div,le_div_iff₀ p]
        linarith only [pc]
      unfold g f
      rw [mul_left_comm (r j)]
      exact mul_le_mul_of_nonneg_left key (nonneg j)
    rw [if_neg small]
    rw [if_neg (by unfold n at small; unfold d; omega : ¬(j ≤ t ∧ t < d))] at B
    change x j ≤ y d at B
    exact mul_nonpos_of_nonneg_of_nonpos (nonneg j) (sub_nonpos.mpr (by exact_mod_cast B))
  refine ⟨a,ha,?_⟩
  change (∑ j ∈ range (m-s+1), g j) ≤ _
  have step := sum_le_sum (s := range (m-s+1)) (fun j hj => bound j (mem_range.mp hj))
  rw [← sum_filter] at step
  have ss : (range (m-s+1)).filter (fun j => j < n) = range n := by
    ext j
    simp only [mem_filter,mem_range,n]
    omega
  rw [ss] at step
  refine (step.trans h).trans_eq ?_
  apply sum_congr rfl
  intro j hj
  unfold f L
  split <;> simp
