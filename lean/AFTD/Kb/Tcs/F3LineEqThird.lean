import AFTD.Prelude

/-!
# f3_line_eq_third

Topic: combinatorics   Node: eaaa44f01a6f

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

A three-element zero-sum set containing distinct points x and y is exactly the set of x, y and −(x+y).
-/

theorem f3_line_eq_third {n : ℕ} {T : Finset (Fin n → ZMod 3)} {x y : Fin n → ZMod 3}
    (ht : T.card = 3) (hs : ∑ u ∈ T, u = 0) (hx : x ∈ T) (hy : y ∈ T) (hne : y ≠ x) :
    T = {x,y,-(x+y)} := by
  have hy' := Finset.mem_erase.mpr ⟨hne,hy⟩
  have hc : ((T.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, ht]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  have ht' : T = {x,y,z} := by
    rw [← hz, Finset.insert_erase hy', Finset.insert_erase hx]
  have hxz : x ≠ z := by
    have h := (Finset.mem_erase.mp (Finset.mem_erase.mp
      (show z ∈ (T.erase x).erase y by rw [hz]; simp)).2).1
    exact h.symm
  have hyz : y ≠ z := by
    have h := (Finset.mem_erase.mp (show z ∈ (T.erase x).erase y by rw [hz]; simp)).1
    exact h.symm
  rw [ht', Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, hne.symm, hxz, or_self, not_false_eq_true]), Finset.sum_insert (by simpa only [Finset.mem_singleton] using hyz),
    Finset.sum_singleton, ← add_assoc] at hs
  have he : z = -(x+y) := by
    calc
      z = -(x+y) + ((x+y)+z) := by abel
      _ = -(x+y) := by rw [hs, add_zero]
  rw [ht', he]
