import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyClosedTransferPressure

/-!
# subsidy_two_donor_escape

Topic: fair_division   Node: 1c48fccb7140

Provenance: helper lemma. OP-4525, IN-2974. The two movable donors after freezing all other pairs. Experiments 82789 and 82797.

Let S be a nonempty finite set of states. Each state a in S has a set F(a) of exactly two indices, a designated index f(a) in F(a), a set X(a) of two goods marked by p(a) in X(a), and a real number r(a). Each j in F(a) has a set G(j) of four goods containing X(a). If a,b are distinct states in S with f(a) in F(b) and p(b) in X(a), assume r(b)<r(a). Then for some a in S a two-element subset Y of G(f(a)) containing p(a) is different from X(b) for every b in S with f(a) in F(b).
-/

open Finset

theorem subsidy_two_donor_escape {α β ι : Type}
    (S : Finset α) (F : α → Finset ι) (G : ι → Finset β)
    (X : α → Finset β) (p : α → β) (r : α → ℝ) (f : α → ι)
    (hs : S.Nonempty)
    (hf : ∀ a ∈ S, (F a).card = 2 ∧ f a ∈ F a)
    (hg : ∀ a ∈ S, ∀ j ∈ F a, (G j).card = 4 ∧ X a ⊆ G j)
    (hshape : ∀ a ∈ S, (X a).card = 2 ∧ p a ∈ X a)
    (hlow : ∀ a ∈ S, ∀ b ∈ S, f a ∈ F b → b ≠ a → p b ∈ X a → r b < r a) :
    ∃ a ∈ S, ∃ Y : Finset β, Y ⊆ G (f a) ∧ Y.card = 2 ∧ p a ∈ Y ∧
      ∀ b ∈ S, f a ∈ F b → X b ≠ Y := by
  classical
  by_contra! closed
  let I := S.biUnion F
  let D := fun j => S.filter fun a => j ∈ F a
  have inc : ∀ a ∈ S, F a ⊆ I :=
    fun a ha _ h => mem_biUnion.mpr ⟨a,ha,h⟩
  have count : (∑ j ∈ I, (D j).card) = S.card * 2 := by
    simp only [D,card_filter]
    rw [sum_comm]
    have eq (a) (ha : a ∈ S) : (∑ j ∈ I, if j ∈ F a then 1 else 0 : ℕ) = 2 := by
      rw [← card_filter]
      have h : (I.filter (· ∈ F a)) = F a := by
        ext j
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨inc a ha h,h⟩⟩
      rw [h,(hf a ha).1]
    rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  have press : 4 * S.card < 2 * ∑ j ∈ I, (D j).card := by
    apply subsidy_closed_transfer_pressure S I D G X p r f 4 hs
    · intro a ha
      obtain ⟨sz,h⟩ := hf a ha
      obtain ⟨j,hj,ne⟩ := exists_mem_ne (s:=F a) (by omega) (f a)
      exact ⟨inc a ha h,mem_filter.mpr ⟨ha,h⟩,j,inc a ha hj,ne,mem_filter.mpr ⟨ha,hj⟩⟩
    · intro j hj
      obtain ⟨a,ha,h⟩ := mem_biUnion.mp hj
      exact (hg a ha j h).1
    · exact fun _ _ => filter_subset _ _
    · intro j _ a ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact ⟨(hg a ha j h).2,hshape a ha⟩
    · intro a ha Y hy cy py
      obtain ⟨b,hb,fab,eq⟩ := closed a ha Y hy cy py
      exact ⟨b,mem_filter.mpr ⟨hb,fab⟩,eq⟩
    · intro a ha b hb
      exact hlow a ha b (mem_filter.mp hb).1 (mem_filter.mp hb).2
  rw [count] at press
  omega
