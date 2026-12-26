import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyAssignmentExchange

/-!
# subsidy_iff_duplicate_welfare

Topic: fair_division   Node: f770e390e2ff

Provenance: helper lemma. OP-4525, IN-2862. Assignment reformulation for the arbitrary number of agents case.

Given any real n by n matrix of bundle values and any real cap B, there is a permutation and a payment per row between zero and B that eliminate all envy if and only if every assignment duplicating one column and omitting one has welfare at most B above some permutation. This includes coincident duplicated and omitted columns. The multiplicity identity is expressed by summing an arbitrary real function of the column.
-/

namespace SubsidyAssignment
lemma edit {n : ℕ} (v : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (∑ l, v l (Function.update π i (π j) l)) + v i (π i) =
    (∑ l, v l (π l)) + v i (π j) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun l => v l (π l)) (Finset.mem_univ i)]
  have h : (∑ l ∈ Finset.univ.erase i, v l (Function.update π i (π j) l)) =
      ∑ l ∈ Finset.univ.erase i, v l (π l) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  rw [h,Function.update_self]
  ring
end SubsidyAssignment

theorem subsidy_iff_duplicate_welfare {n : ℕ} (w : Fin n → Fin n → ℝ) (B : ℝ) :
    (∃ (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ B) ∧
      ∀ i j, w i (π j) + p j ≤ w i (π i) + p i) ↔
    ∀ (a b : Fin n) (d : Fin n → Fin n),
      (∀ r : Fin n → ℝ, (∑ i, r (d i)) + r a = (∑ i, r i) + r b) →
        ∃ π : Equiv.Perm (Fin n), (∑ i, w i (d i)) ≤ (∑ i, w i (π i)) + B := by
  classical
  constructor
  · rintro ⟨π,p,hp,hef⟩ a b d hd
    refine ⟨π,?_⟩
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hef i (π.symm (d i))
    simp only [π.apply_symm_apply, Finset.sum_add_distrib] at h
    have e := hd (fun k => p (π.symm k))
    rw [Equiv.sum_comp π.symm p] at e
    linarith only [h,e,(hp (π.symm a)).2,(hp (π.symm b)).1]
  · intro bound
    let W (f : Fin n → Fin n) := ∑ i, w i (f i)
    obtain ⟨π,_,hπ⟩ := Finset.exists_max_image Finset.univ
      (fun τ : Equiv.Perm (Fin n) => W τ) Finset.univ_nonempty
    let S (i : Fin n) := Finset.univ.filter fun d : Fin n → Fin n =>
      ∃ b : Fin n, ∀ r : Fin n → ℝ, (∑ l, r (d l)) + r (π i) = (∑ l, r l) + r b
    have init (i : Fin n) : (π : Fin n → Fin n) ∈ S i := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,π i,fun r => by rw [Equiv.sum_comp π r]⟩
    choose D hd opt using fun i => Finset.exists_max_image (S i) W ⟨_,init i⟩
    let p := fun i => W (D i) - W π
    refine ⟨π,p,?_,?_⟩
    · intro i
      obtain ⟨b,hb⟩ := (Finset.mem_filter.mp (hd i)).2
      obtain ⟨τ,hτ⟩ := bound _ _ _ hb
      have hs : W (D i) ≤ W τ + B := hτ
      have hmax : W τ ≤ W π := hπ τ (Finset.mem_univ _)
      exact ⟨sub_nonneg.mpr (opt i _ (init i)),by unfold p; linarith only [hs,hmax]⟩
    · intro i j
      obtain ⟨b,hb⟩ := (Finset.mem_filter.mp (hd j)).2
      let f := Function.update π i (π j)
      have he (r : Fin n → ℝ) : (∑ l, (r (f l) + r (D j l))) + r (π i) =
          (∑ l, (r l + r l)) + r b := by
        have e := SubsidyAssignment.edit (fun _ x => r x) π i j
        rw [Equiv.sum_comp π r] at e
        change (∑ l, r (f l)) + r (π i) = _ at e
        simp only [Finset.sum_add_distrib]
        linarith only [e,hb r]
      obtain ⟨τ,d,hd',eq⟩ := subsidy_assignment_exchange w (π i) b f (D j) he
      have hm : W τ ≤ W π := hπ τ (Finset.mem_univ _)
      have ho : W d ≤ W (D i) :=
        opt i d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hd'⟩)
      change W τ + W d = W f + W (D j) at eq
      have ed : W f + w i (π i) = W π + w i (π j) := SubsidyAssignment.edit w π i j
      unfold p
      linarith only [hm,ho,eq,ed]
