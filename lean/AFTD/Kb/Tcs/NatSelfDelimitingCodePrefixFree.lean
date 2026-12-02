import AFTD.Prelude
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.C

/-!
# nat_self_delimiting_code_prefix_free

Topic: algorithms   Node: c1c0cc43277c

Provenance: helper lemma. Sanity lemma for the knowledge-base number code nat_self_delimiting_code, used in the main statement of OP-2564 (arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard)).

The number code is a prefix code: if nat_self_delimiting_code m ++ s1 = nat_self_delimiting_code n ++ s2 then m = n and s1 = s2.
-/

theorem nat_self_delimiting_bits_code_prefix_free (l1 l2 : List Bool) (s1 s2 : List Bool)
    (h : l1.flatMap (fun c => [true, c]) ++ [false] ++ s1 = l2.flatMap (fun c => [true, c]) ++ [false] ++ s2) :
    l1 = l2 ∧ s1 = s2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with
    | nil => simpa using h
    | cons a l2 => simp at h
  | cons a l1 ih => cases l2 with
    | nil => simp at h
    | cons a2 l2 =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih l2 (by simpa using h)
      exact ⟨rfl, rfl⟩

theorem nat_self_delimiting_code_prefix_free (m n : ℕ) (s1 s2 : List Bool)
    (h : nat_self_delimiting_code m ++ s1 = nat_self_delimiting_code n ++ s2) : m = n ∧ s1 = s2 := by
  unfold nat_self_delimiting_code at h
  obtain ⟨h1, h2⟩ := nat_self_delimiting_bits_code_prefix_free _ _ _ _ h
  refine ⟨?_, h2⟩
  have h3 : Nat.digits 2 m = Nat.digits 2 n := by
    rw [Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h1]
  exact Nat.digits_inj_iff.1 h3
