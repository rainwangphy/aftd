import AFTD.Prelude

/-!
# mod3_dense_incidence_subset

Topic: graphs   Node: 575ebb0e4f3d

Provenance: helper lemma. Auxiliary lemma for the refutation of the universal statement of OP-4300. The graph-independent bounds in arXiv:2612.35798, Section 1 motivate the fixed modulus.

For a finite set F of objects with an incidence predicate I indexed by a finite set S, if |F| > 2|S| there is a nonempty subset T of F incident to each index in S a multiple of three times.
-/

open Finset MvPolynomial in
theorem mod3_dense_incidence_subset {E V : Type} [DecidableEq E] (I : V → E → Prop) [∀ v, DecidablePred (I v)]
    (F : Finset E) (S : Finset V) (h : 2 * S.card < F.card) :
    ∃ T ⊆ F, T.Nonempty ∧ ∀ v ∈ S, (T.filter (I v)).card % 3 = 0 := by
  classical
  let f : V → MvPolynomial F (ZMod 3) := fun v =>
    ∑ e ∈ (univ : Finset F).filter (fun e => I v e.val), X e ^ (3 - 1 : ℕ)
  have hd : (∑ v ∈ S, (f v).totalDegree) < Fintype.card F := by
    calc
      _ ≤ ∑ _v ∈ S, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro v _
        apply totalDegree_finsetSum_le
        intro e _
        exact (totalDegree_X_pow ..).le
      _ = 2 * S.card := by simp [Nat.mul_comm]
      _ < Fintype.card F := by simpa using h
  let z : {x : F → ZMod 3 // ∀ v ∈ S, eval x (f v) = 0} :=
    ⟨0, by simp [f, map_sum]⟩
  have hdvd := char_dvd_card_solutions_of_sum_lt 3 (f := f) hd
  have hp := Nat.le_of_dvd (@Fintype.card_pos _ _ ⟨z⟩) hdvd
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (lt_of_lt_of_le (by decide : 1 < 3) hp) z
  refine ⟨((univ : Finset F).filter fun e => x.val e ≠ 0).map
    ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact i.property
  · apply Finset.map_nonempty.mpr
    rw [← Subtype.coe_ne_coe, Function.ne_iff] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro v hv
    rw [Finset.filter_map, Finset.card_map, Finset.filter_comm, ← Nat.dvd_iff_mod_eq_zero,
      ← CharP.cast_eq_zero_iff (ZMod 3), ← Finset.sum_boole]
    simpa only [f, map_sum, map_pow, eval_X, ZMod.pow_card_sub_one, Function.comp_def, Function.Embedding.coeFn_mk] using! x.property v hv
