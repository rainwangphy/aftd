import AFTD.Prelude

/-!
# mms_window_indices

Topic: fair_division   Node: 4ede90fa99f9

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

On a circle of N=x b ticks, x equally spaced marks can supply k distinct indices at every start, with starts separated by at least r in each direction using disjoint indices, provided x and b are positive, k ≤ x and k b ≤ r.
-/

theorem mms_window_indices {x b k N r : ℕ} (_hx : 0 < x) (hb : 0 < b)
    (hk : k ≤ x) (hn : N = x*b) (hr : k*b ≤ r) :
    ∃ f : Fin N → Fin k → Fin x, (∀ t, Function.Injective (f t)) ∧
      ∀ t u : Fin N, t.val+r ≤ u.val → u.val+r ≤ t.val+N →
        ∀ i j, f t i ≠ f u j := by
  have choose (t : Fin N) :
      ∃ f : Fin k → Fin x, Function.Injective f ∧
        ∀ i, (t.val ≤ (f i).val*b ∧ (f i).val*b < t.val+r) ∨
          (t.val ≤ (f i).val*b + N ∧ (f i).val*b + N < t.val+r) := by
    let a := (t.val+b-1)/b
    have ha : a*b ≤ t.val+b-1 := Nat.div_mul_le_self _ _
    have ha' : t.val+b-1 < a*b+b := by
      have ht := Nat.mod_add_div (t.val+b-1) b
      have hl := Nat.mod_lt (t.val+b-1) hb
      change (t.val+b-1)%b + b*a = _ at ht
      rw [mul_comm b a] at ht
      omega
    have ax : a ≤ x := by
      by_contra! H
      have hh := Nat.mul_le_mul_right b (show x+1 ≤ a by omega)
      rw [Nat.add_mul,one_mul] at hh
      omega
    let f : Fin k → Fin x := fun i =>
      ⟨if a+i.val < x then a+i.val else a+i.val-x,by split <;> omega⟩
    refine ⟨f,?_,?_⟩
    · intro i j h
      have he := congrArg Fin.val h
      dsimp [f] at he
      apply Fin.ext
      split_ifs at he <;> omega
    · intro i
      have hi := Nat.mul_le_mul_right b (show i.val+1 ≤ k by omega)
      rw [Nat.add_mul,one_mul] at hi
      have he : t.val ≤ (a+i.val)*b ∧ (a+i.val)*b < t.val+r := by
        rw [Nat.add_mul]
        omega
      dsimp [f]
      split
      · exact Or.inl he
      · right
        have haux : (a+i.val-x)*b+N = (a+i.val)*b := by
          calc
            _ = (a+i.val-x)*b+x*b := congrArg ((a+i.val-x)*b + ·) hn
            _ = _ := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
        rw [haux]
        exact he
  choose f hinj hw using choose
  refine ⟨f,hinj,?_⟩
  intro t u ht hu i j hij
  have H := hw t i
  rw [hij] at H
  have := hw u j
  omega
