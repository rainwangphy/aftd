import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_splice

Topic: combinatorics   Node: 2fd362ef20b2

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Two serving chains respecting common pins can be spliced at any shared even rank, preserving the pins. The new chain copies the first on earlier even ranks and the second on later ones.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_splice {d : ℕ} (F : Finset (Finset (Fin (2*d))))
    (P Q : Finset (Fin (2*d))) :
    let valid := fun w : Finset (Fin (2*d)) × (Fin (2*d+1) → Finset (Fin (2*d))) =>
      w.1.card = d ∧ P ⊆ w.1 ∧ Disjoint Q w.1 ∧ Monotone w.2 ∧
      ∀ i, w.2 i ∈ F ∧ (w.2 i).card = i.val ∧
        i.val ≤ 2*(w.2 i ∩ w.1).card + 1 ∧ 2*(w.2 i ∩ w.1).card ≤ i.val + 1
    let step := fun (w : Finset (Fin (2*d)) × (Fin (2*d+1) → Finset (Fin (2*d)))) (i : ℕ) =>
      w.2 ⟨min (2*i) (2*d),by omega⟩
    ∀ a b, valid a → valid b → ∀ i, i ≤ d → step a i = step b i →
      ∃ c, valid c ∧ (∀ j, j ≤ i → step c j = step a j) ∧
        (∀ j, i ≤ j → step c j = step b j) := by
  intro valid step a b va vb i hi meet
  obtain ⟨_,pa,qa,ma,ga⟩ := va
  obtain ⟨cb,pb,qb,mb,gb⟩ := vb
  let idx := fun j : ℕ => (⟨min (2*j) (2*d),by omega⟩ : Fin (2*d+1))
  have inc : Monotone idx := by
    intro j k hjk
    change min (2*j) (2*d) ≤ min (2*k) (2*d)
    omega
  let r := idx i
  have rv : r.val = 2*i := by
    change min (2*i) (2*d) = 2*i
    omega
  have same : a.2 r = b.2 r := meet
  let U := b.2 r
  -- At an even rank the two one-sided bounds force the same exact count.
  have agree : (U ∩ a.1).card = (U ∩ b.1).card := by
    obtain ⟨_,_,la,ua⟩ := ga r
    obtain ⟨_,_,lb,ub⟩ := gb r
    rw [same] at la ua
    rw [rv] at la ua lb ub
    unfold U
    omega
  let C := (a.1 ∩ U) ∪ (b.1 \ U)
  have inside (x : Fin (2*d)) (hx : x ∈ U) : x ∈ C ↔ x ∈ a.1 := by
    simp [C,hx]
  have outside (x : Fin (2*d)) (hx : x ∉ U) : x ∈ C ↔ x ∈ b.1 := by
    simp [C,hx]
  have pc : P ⊆ C := by
    intro x hx
    by_cases hu : x ∈ U
    · exact (inside x hu).mpr (pa hx)
    · exact (outside x hu).mpr (pb hx)
  have qc : Disjoint Q C := by
    apply disjoint_left.mpr
    intro x hx hc
    by_cases hu : x ∈ U
    · exact disjoint_left.mp qa hx ((inside x hu).mp hc)
    · exact disjoint_left.mp qb hx ((outside x hu).mp hc)
  have early (T : Finset (Fin (2*d))) (ht : T ⊆ U) : T ∩ C = T ∩ a.1 := by
    ext x
    by_cases hx : x ∈ T
    · simp only [mem_inter,inside x (ht hx)]
    · simp [hx]
  have late (T : Finset (Fin (2*d))) (ht : U ⊆ T) :
      (T ∩ C).card = (T ∩ b.1).card := by
    have leftEq : (T ∩ C) ∩ U = U ∩ a.1 := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx,ht hx,inside x hx]
      · simp [hx]
    have rightEq : (T ∩ b.1) ∩ U = U ∩ b.1 := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx,ht hx]
      · simp [hx]
    have diff : (T ∩ C) \ U = (T ∩ b.1) \ U := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [hx,outside x hx]
    have ca := card_inter_add_card_sdiff (T ∩ C) U
    have cc := card_inter_add_card_sdiff (T ∩ b.1) U
    rw [leftEq,agree,diff] at ca
    rw [rightEq] at cc
    exact ca.symm.trans cc
  have size : C.card = d := by
    have eq := late univ (subset_univ U)
    rw [univ_inter,univ_inter] at eq
    exact eq.trans cb
  let W := fun j => if j ≤ r then a.2 j else b.2 j
  have first (j) (h : j ≤ r) : W j = a.2 j := if_pos h
  have last (j) (h : r ≤ j) : W j = b.2 j := by
    rcases h.eq_or_lt with e | lt
    · subst j
      exact (first r le_rfl).trans same
    · exact if_neg lt.not_ge
  have before (j) (h : j ≤ r) : a.2 j ⊆ U := by
    unfold U
    rw [← same]
    exact ma h
  have mono : Monotone W := by
    intro j k hjk
    rcases le_total k r with hk | hk
    · rw [first j (hjk.trans hk), first k hk]
      exact ma hjk
    rw [last k hk]
    rcases le_total r j with hj | hj
    · rw [last j hj]
      exact mb hjk
    · rw [first j hj]
      exact (before j hj).trans (mb hk)
  refine ⟨(C,W),?_,fun j hj => first (idx j) (inc hj),fun j hj => last (idx j) (inc hj)⟩
  refine ⟨size,pc,qc,mono,?_⟩
  intro j
  change W j ∈ F ∧ (W j).card = j.val ∧
    j.val ≤ 2*(W j ∩ C).card + 1 ∧ 2*(W j ∩ C).card ≤ j.val + 1
  rcases le_total j r with hj | hj
  · rw [first j hj, early _ (before j hj)]
    exact ga j
  · rw [last j hj, late _ (mb hj)]
    exact gb j
