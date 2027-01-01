import AFTD.Prelude
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.UnconditionalSupportFiberLowerBound

/-!
# unconditional_lattice_size_of_all_supports

Topic: combinatorics   Node: 2faa2b525bf7

Provenance: formalization of a published result. Source: arXiv:2612.45590, Section 2 before Theorem 2.1 and Section 7 between Questions 7.1 and 7.2. The support-counting implication uses no homology assumption.

Let d be any natural number, L a finite bounded lattice of arbitrary universe level with a Fintype instance, and s : Fin d → L ≃o L satisfy is_unconditional_lattice s. Suppose that for every nonempty J : Finset (Fin d) there exists x : L with lattice_involution_support s x = J. Then 3^d + 1 ≤ Fintype.card L.
-/

theorem unconditional_lattice_size_of_all_supports {d : ℕ} {L : Type*} [Fintype L]
    [Lattice L] [BoundedOrder L] {s : Fin d → L ≃o L} (h : is_unconditional_lattice s)
    (full : ∀ J : Finset (Fin d), J.Nonempty → ∃ x : L, lattice_involution_support s x = J) :
    3 ^ d + 1 ≤ Fintype.card L := by
  classical
  let F (J : Finset (Fin d)) := Finset.univ.filter fun y : L => lattice_involution_support s y = J
  have two : 2 ≤ (F ∅).card := by
    obtain ⟨r, rb, rt, _⟩ := h.2.2.2 ∅
    have ne : (⊥ : L) ≠ ⊤ := by
      intro eq
      rw [eq] at rb
      omega
    have lo : lattice_involution_support s ⊥ = ∅ := by
      ext i
      simp [lattice_involution_support_mem]
    have hi : lattice_involution_support s ⊤ = ∅ := by
      ext i
      simp [lattice_involution_support_mem]
    have sub : ({⊥, ⊤} : Finset L) ⊆ F ∅ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hz with rfl | rfl
      · exact lo
      · exact hi
    simpa [ne] using Finset.card_le_card sub
  have tot : Fintype.card L = ∑ J, (F J).card :=
    Finset.card_eq_sum_card_fiberwise (f := lattice_involution_support s)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have bin : (∑ J : Finset (Fin d), 2 ^ J.card : ℕ) = 3 ^ d := by
    simpa using Fintype.sum_pow_mul_eq_add_pow (Fin d) (2 : ℕ) 1
  change 3 ^ d < Fintype.card L
  rw [tot, ← bin]
  apply Finset.sum_lt_sum
  · intro J _
    rcases J.eq_empty_or_nonempty with rfl | pos
    · simpa using Nat.le_trans (show 1 ≤ 2 by decide) two
    obtain ⟨x,hx⟩ := full J pos
    exact unconditional_support_fiber_lower_bound h J x hx
  · exact ⟨∅, Finset.mem_univ _, by simpa using (show 1 < (F ∅).card from two)⟩
