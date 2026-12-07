import AFTD.Prelude
import AFTD.Kb.Tcs.TargetRamseyProperty
import AFTD.Kb.Tcs.TargetRamseyNumber
import AFTD.Kb.Tcs.MulticolorRamseyNumber
import AFTD.Kb.Tcs.MonoColorSubgraph
import AFTD.Kb.Tcs.MulticolorRamseyProperty

/-!
# not_op_2884_partial_target_ramsey_ge_ramsey

Topic: combinatorics   Node: 215f9e11fe15

Provenance: original. Related work: refutes `op_2884_partial_target_ramsey_ge_ramsey`

The statement `op_2884_partial_target_ramsey_ge_ramsey` is false: The statement is false as stated because it lacks the hypothesis that G has at least one edge (or has no isolated vertices, as is standard in the Ramsey literature). 

Specifically, let V = Fin 2 and G = ⊥ (the empty graph on 2 vertices).
1. Since Nat.card G.edgeSet = 0, target_ramsey_property G 0 holds vacuously (the chain has length 0 and the final condition `SimpleGraph.IsContained G ...` is guarded by `0 < Nat.card G.edgeSet`, which is false).
2. Hence target_ramsey_number G = 0.
3. On the other hand, multicolor_ramsey_property G 2 N requires G to be contained in a monochromatic subgraph on Fin N, which requires an injective vertex map from V = Fin 2 into Fin N, so N ≥ 2. Thus multicolor_ramsey_number G 2 ≥ 2.
4. Hence multicolor_ramsey_number G 2 ≤ target_ramsey_number G would imply 2 ≤ 0, a contradiction.
-/

theorem not_op_2884_partial_target_ramsey_ge_ramsey : ¬ (∀ {V : Type*} (G : SimpleGraph V) (hprop : ∃ n, target_ramsey_property G n), multicolor_ramsey_number G 2 ≤ target_ramsey_number G) := by
  intro h
  let V : Type _ := ULift (Fin 2)
  let G : SimpleGraph V := ⊥
  have hprop : ∃ n, target_ramsey_property G n := by
    use 0
    intro c
    have hc : Nat.card G.edgeSet = 0 := by simp [G]
    refine ⟨fun i => (isEmptyElim (i.cast hc)), ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact (isEmptyElim (i.cast hc))
    · intro i; exact (isEmptyElim (i.cast hc))
    · intro i; exact (isEmptyElim (i.cast hc))
    · intro i; exact (isEmptyElim (i.cast hc))
    · intro h0; exfalso; rw [hc] at h0; exact Nat.lt_irrefl 0 h0
  have htrn : target_ramsey_number G = 0 := by
    have h0 : (0 : ℕ) ∈ {n : ℕ | target_ramsey_property G n} := by
      intro c
      have hc : Nat.card G.edgeSet = 0 := by simp [G]
      refine ⟨fun i => (isEmptyElim (i.cast hc)), ?_, ?_, ?_, ?_, ?_⟩
      · intro i; exact (isEmptyElim (i.cast hc))
      · intro i; exact (isEmptyElim (i.cast hc))
      · intro i; exact (isEmptyElim (i.cast hc))
      · intro i; exact (isEmptyElim (i.cast hc))
      · intro h0; exfalso; rw [hc] at h0; exact Nat.lt_irrefl 0 h0
    dsimp [target_ramsey_number]
    have hle : sInf {n : ℕ | target_ramsey_property G n} ≤ 0 := csInf_le (OrderBot.bddBelow _) h0
    exact Nat.le_zero.mp hle
  have hmr_prop_two : multicolor_ramsey_property G 2 2 := by
    intro c
    use 0
    refine ⟨⟨⟨ULift.down, fun hadj => False.elim hadj⟩, ?_⟩⟩
    intro a b hab
    exact ULift.ext _ _ hab
  have hmr_nonempty : {N : ℕ | multicolor_ramsey_property G 2 N}.Nonempty := ⟨2, hmr_prop_two⟩
  have hmr_ge_two : 2 ≤ multicolor_ramsey_number G 2 := by
    dsimp [multicolor_ramsey_number]
    apply le_csInf hmr_nonempty
    intro N hN
    by_contra! hlt
    interval_cases N
    · -- N = 0
      have hc : (⊤ : SimpleGraph (Fin 0)).edgeSet → Fin 2 := fun e => 0
      obtain ⟨col, ⟨f⟩⟩ := hN hc
      have hinj := f.injective'
      have h1 : Fintype.card V ≤ Fintype.card (Fin 0) := Fintype.card_le_of_injective f.toHom.toFun hinj
      simp [V] at h1
    · -- N = 1
      have hc : (⊤ : SimpleGraph (Fin 1)).edgeSet → Fin 2 := fun e => 0
      obtain ⟨col, ⟨f⟩⟩ := hN hc
      have hinj := f.injective'
      have h1 : Fintype.card V ≤ Fintype.card (Fin 1) := Fintype.card_le_of_injective f.toHom.toFun hinj
      simp [V] at h1
  have hle := @h V G hprop
  rw [htrn] at hle
  omega
