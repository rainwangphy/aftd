import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056UnitLocatorSystematicTemplate
import AFTD.Kb.Tcs.Op1056CarryCompressionPreservesSeparation

/-!
# op1056_unit_locator_carry_template

Topic: combinatorics   Node: 0a5cfdd5a066

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; combination of op1056_unit_locator_systematic_template and op1056_carry_compression_preserves_separation.

Let j and d be positive and m at least two. Suppose every positive integer below j+s+1 is coprime to m, and each information alphabet has size at most both d and m. Then there are s checks whose check k takes values below (k+2)m such that, for any two distinct information words, fewer than j of their information digits, their digit sums modulo d, and their checks agree.
-/

theorem op1056_unit_locator_carry_template (j s d m : ℕ) (hj : 0 < j) (hd : 0 < d) (hm : 2 ≤ m)
    (hu : ∀ k : ℕ, 1 ≤ k → k < j+s+1 → Nat.Coprime k m)
    (a : Fin j → ℕ) (had : ∀ i, a i ≤ d) (ham : ∀ i, a i ≤ m) :
    ∃ g : Fin s → ((i : Fin j) → Fin (a i)) → ℕ,
      (∀ k x, g k x < (k.val+2)*m) ∧ ∀ x y, x ≠ y →
      (Finset.univ.filter (fun i => x i=y i)).card +
      (Finset.univ.filter (fun k => g k x=g k y)).card +
      (if (∑ i,(x i).val)%d=(∑ i,(y i).val)%d then 1 else 0) < j := by
  classical
  obtain ⟨f,hf,hs⟩ := op1056_unit_locator_systematic_template j s m hj hm hu a ham
  let tag (k : Fin s) (x : (i : Fin j) → Fin (a i)) := ((∑ i,(x i).val)/d)%(k.val+2)
  let g (k : Fin s) (x : (i : Fin j) → Fin (a i)) := f k x+m*tag k x
  refine ⟨g,?_,?_⟩
  · intro k x
    have H : tag k x < k.val+2 := Nat.mod_lt _ (by omega)
    have M := Nat.mul_le_mul_left m (show tag k x+1 ≤ k.val+2 by omega)
    have := hf k x
    dsimp only [g]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m (k.val+2)] at M
    omega
  · intro x y ne
    have H := op1056_carry_compression_preserves_separation d m hd a had f hs x y ne
    have eq (k : Fin s) : g k x=g k y ↔ f k x=f k y ∧ tag k x=tag k y := by
      constructor
      · intro e
        have h := congrArg (fun v : ℕ => v%m) e
        have fEq : f k x=f k y := by
          simpa [g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf k x),Nat.mod_eq_of_lt (hf k y)] using h
        refine ⟨fEq,?_⟩
        change f k x+m*tag k x=f k y+m*tag k y at e
        rw [fEq] at e
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel e)
      · rintro ⟨h,h'⟩; simp only [g,h,h']
    simpa only [eq,tag] using H
