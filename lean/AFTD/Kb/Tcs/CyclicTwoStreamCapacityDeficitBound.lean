import AFTD.Prelude

/-!
# cyclic_two_stream_capacity_deficit_bound

Topic: graphs   Node: 685ef0cb1cca

Provenance: helper lemma. Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

For two nonnegative profiles on a finite cycle with P(v)+Q(v) and P(v+1)+Q(v) both at most s, the capacity s is at most P(u)+Q(w) plus the total unfilled capacity, for any two sites u and w.
-/

open SimpleGraph Finset Fin.CommRing

theorem cyclic_two_stream_capacity_deficit_bound {n s : ℕ} [NeZero n] (P Q : Fin n→ℕ)
    (row : ∀ v, P v+Q v ≤ s) (col : ∀ v, P (v+1)+Q v ≤ s) (u w : Fin n) :
    s ≤ P u+Q w+∑ v, (s-(P v+Q v)) := by
  classical
  let h (v : Fin n) := s-(P v+Q v)
  let f (i : ℕ) := u+(i:Fin n)
  have step (v : Fin n) : P (v+1) ≤ P v+h v := by
    have := row v
    have := col v
    dsimp [h]; omega
  have path (d : ℕ) : P (f d) ≤ P u + ∑ j ∈ range d, h (f j) := by
    induction d with
    | zero => simp [f]
    | succ d ih =>
      rw [sum_range_succ]
      have e := step (f d)
      have eq : f (d+1) = f d+1 := by simp [f,Nat.cast_succ,add_assoc]
      rw [eq]; omega
  let d := (w-u).val
  have hd : d < n := (w-u).isLt
  have fw : f d=w := by simp [d,f]
  have inc : Set.InjOn f (↑(range (d+1)) : Set ℕ) := by
    intro i hi j hj eq
    have iv : i < n := by have := mem_range.mp hi; omega
    have jv : j < n := by have := mem_range.mp hj; omega
    have hcast : (i:Fin n)=(j:Fin n) := add_left_cancel eq
    have v := congrArg Fin.val hcast
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt iv,Nat.mod_eq_of_lt jv] using v
  have part : (∑ j ∈ range (d+1), h (f j)) ≤ ∑ v,h v := by
    rw [← sum_image inc]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [sum_range_succ,fw] at part
  have e := path d
  rw [fw] at e
  have hh : s=P w+Q w+h w := by have := row w; dsimp [h]; omega
  change s ≤ P u+Q w+∑ v,h v
  omega
