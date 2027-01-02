import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.UnconditionalWeightedAvoidanceFromRank
import AFTD.Kb.Tcs.UnconditionalOrbitWeightSum

/-!
# unconditional_weighted_flag_count

Topic: combinatorics   Node: e2c0f9dc6239

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Top cycles in the ambient lattice.

In an unconditional lattice ranked from zero to d+1, take a full-support vertex x on a d-element interior chain in a family admitting every single-rank exchange. Set m to the greater distance in rank from x to either endpoint. Then 9^m 5^d ≤ 5^m 3^d (|L|−1).
-/

open Finset
open scoped Classical

namespace CmSides
variable {L : Type*} [Fintype L] [Lattice L] [BoundedOrder L]

lemma dual {d : ℕ} {s : Fin d → L ≃o L} (h : is_unconditional_lattice s) :
    is_unconditional_lattice (fun i => (s i).dual) := by
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro J
    obtain ⟨r,rb,rt,inc⟩ := h.2.2.2 J
    refine ⟨(fun z => J.card + 1 - r z),?_,?_,?_⟩
    · change J.card + 1 - r ⊤ = 0
      omega
    · change J.card + 1 - r ⊥ = J.card + 1
      omega
    intro y x sy sx xy
    have ti : lattice_involution_support s ⊤ ⊆ J := by
      intro i hi
      exact False.elim ((lattice_involution_support_mem _ _ _).mp hi (map_top _))
    have le : r y ≤ J.card + 1 := by
      rcases eq_or_ne (show L from y) ⊤ with ey|ey
      · rw [ey,rt]
      · exact (inc _ _ sy ti (lt_top_iff_ne_top.mpr ey)).1.le.trans_eq rt
    obtain ⟨lt,mid⟩ := inc x y sx sy xy
    dsimp only
    refine ⟨by omega,?_⟩
    intro gap
    obtain ⟨z,sz,xz,zy⟩ := mid (by omega)
    exact ⟨z,sz,zy,xz⟩

lemma no_le {d : ℕ} {s : Fin d → L ≃o L} (h : is_unconditional_lattice s)
    (x : L) (full : lattice_involution_support s x = univ) (i : Fin d) :
    ¬ s i x ≤ x := by
  intro le
  have rev := (s i).monotone le
  rw [h.1 i] at rev
  exact (lattice_involution_support_mem s x i).mp
    (by rw [full]; exact mem_univ _) (le_antisymm le rev)

end CmSides
open CmSides

theorem unconditional_weighted_flag_count {d : ℕ} {L : Type*}
    [Fintype L] [Lattice L] [BoundedOrder L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) (hd : 1 ≤ d)
    (F : Finset (Finset L)) (ne : F.Nonempty)
    (valid : ∀ C ∈ F, C.card = d ∧ (∀ z ∈ C, ⊥ < z ∧ z < ⊤) ∧ IsChain (· ≤ ·) (C : Set L))
    (swap : ∀ C ∈ F, ∀ x ∈ C, ∃ y, y ∉ C ∧ insert y (C.erase x) ∈ F)
    (x : L) (hx : ∃ C ∈ F, x ∈ C) (full : lattice_involution_support s x = univ)
    (r : L → ℕ) (rb : r ⊥ = 0) (rt : r ⊤ = d + 1) (mono : StrictMono r) :
    9^(max (r x) (d+1-r x)) * 5^d ≤
      5^(max (r x) (d+1-r x)) * 3^d * (Fintype.card L - 1) := by
  obtain ⟨C,hc,xc⟩ := hx
  obtain ⟨bx,xt⟩ := (valid C hc).2.1 x xc
  rcases le_total (r x) (d+1-r x) with le|le
  · rw [max_eq_right le]
    have w := unconditional_weighted_avoidance_from_rank h hd F ne valid swap x ⟨C,hc,xc⟩
      r rb rt mono (fun i => s i x) (no_le h x full)
    exact w.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt
      (unconditional_orbit_weight_sum h x bx full)))
  rw [max_eq_left le]
  let t : Fin d → Lᵒᵈ ≃o Lᵒᵈ := fun i => (s i).dual
  have ht : is_unconditional_lattice t := CmSides.dual h
  let r' : Lᵒᵈ → ℕ := fun z => d+1-r z
  have bound (z : L) : r z ≤ d+1 := (mono.monotone le_top).trans_eq rt
  have mr : StrictMono r' := by
    intro z w lt
    have lt' : r w < r z := mono lt
    have bz := bound z
    change d+1-r z < d+1-r w
    omega
  have v : ∀ C ∈ (show Finset (Finset Lᵒᵈ) from F), C.card = d ∧
      (∀ z ∈ C, ⊥ < z ∧ z < ⊤) ∧ IsChain (· ≤ ·) (C : Set Lᵒᵈ) := by
    intro S hs
    obtain ⟨sz,p,q⟩ := valid S hs
    exact ⟨sz,fun z hz => (p z hz).symm,fun _ ha _ hb nb => (q ha hb nb).symm⟩
  have rx : d+1-r' x = r x := by
    have := bound x
    dsimp [r']
    omega
  have w := unconditional_weighted_avoidance_from_rank ht hd F ne v swap x ⟨C,hc,xc⟩ r'
    (by change d+1-r ⊤ = 0; omega) (by change d+1-r ⊥ = d+1; omega) mr
    (fun i => t i x) (no_le ht x full)
  have w' := w.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt
      (unconditional_orbit_weight_sum ht x xt full)))
  rw [rx] at w'
  exact w'
