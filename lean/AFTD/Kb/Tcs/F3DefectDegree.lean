import AFTD.Prelude
import AFTD.Kb.Tcs.F3Defect
import AFTD.Kb.Tcs.F3LineEqThird

/-!
# f3_defect_degree

Topic: combinatorics   Node: 9839827a5ca5

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For x in S, its defect plus twice the number of lines in S through x plus one equals the size of S.
-/

theorem f3_defect_degree {n : ℕ} {S : Finset (Fin n → ZMod 3)} {x : Fin n → ZMod 3}
    (hx : x ∈ S) :
    f3_defect S x + 2 * (((S.powersetCard 3).filter (fun T => ∑ u ∈ T, u = 0)).filter
      (fun T => x ∈ T)).card + 1 = S.card := by
  let Y := S.filter (fun y => -(x+y) ∈ S)
  let L := ((S.powersetCard 3).filter (fun T => ∑ u ∈ T, u = 0)).filter (fun T => x ∈ T)
  let F := fun y : Fin n → ZMod 3 => ({x,y,-(x+y)} : Finset (Fin n → ZMod 3))
  have hd (y : Fin n → ZMod 3) : -(y+y) = y := by
    funext i
    exact (show ∀ a : ZMod 3, -(a+a) = a by decide) (y i)
  have hxy : x ∈ Y := Finset.mem_filter.mpr ⟨hx, by rw [hd]; exact hx⟩
  have hf : ∀ y ∈ Y.erase x, F y ∈ L := by
    intro y hy
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy,hz⟩ := Finset.mem_filter.mp hy
    have hxz : x ≠ -(x+y) := by
      intro h
      have he : -(x+x) = -(x+y) := (hd x).trans h
      exact hne (add_left_cancel (neg_injective he)).symm
    have hyz : y ≠ -(x+y) := by
      intro h
      have he : -(y+y) = -(x+y) := (hd y).trans h
      exact hne (add_right_cancel (neg_injective he))
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨?_,Finset.card_eq_three.mpr ⟨x,y,-(x+y),hne.symm,hxz,hyz,rfl⟩⟩,?_⟩,by simp [F]⟩
    · intro z hz'
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    · unfold F
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, hne.symm, hxz, or_self, not_false_eq_true]), Finset.sum_insert (by simpa only [Finset.mem_singleton] using hyz),
        Finset.sum_singleton, ← add_assoc, add_neg_cancel]
  have hc : (Y.erase x).card = 2 * L.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := F) (s := Y.erase x) (t := L) hf, mul_comm]
    apply Finset.sum_const_nat
    intro T hT
    obtain ⟨hT,hxT⟩ := Finset.mem_filter.mp hT
    obtain ⟨hT,hs⟩ := Finset.mem_filter.mp hT
    obtain ⟨hsub,ht⟩ := Finset.mem_powersetCard.mp hT
    have hfib : (Y.erase x).filter (fun y => F y = T) = T.erase x := by
      ext y
      constructor
      · intro hy
        obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, by rw [← he]; simp [F]⟩
      · intro hy
        obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
        have he := f3_line_eq_third ht hs hxT hy hne
        have hz : -(x+y) ∈ T := by rw [he]; simp
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,
          Finset.mem_filter.mpr ⟨hsub hy,hsub hz⟩⟩,he.symm⟩
    rw [hfib,Finset.card_erase_of_mem hxT,ht]
  change f3_defect S x + 2 * L.card + 1 = S.card
  rw [← hc, add_assoc, Finset.card_erase_add_one hxy, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := S) (fun y => -(x+y) ∈ S)
