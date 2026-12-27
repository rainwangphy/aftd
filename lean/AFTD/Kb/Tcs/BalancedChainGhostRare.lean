import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_ghost_rare

Topic: combinatorics   Node: 6b96ad6448f7

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

For a finite alphabet and a subset S of at most a 1/(2l) fraction of it, at least half the length-l words avoid S entirely. At length zero assume only that twice l times the size of S is at most the alphabet size.
-/

theorem balanced_chain_ghost_rare {β : Type} [Fintype β] [DecidableEq β]
    (l : ℕ) (S : Finset β) (hr : 2*l*S.card ≤ Fintype.card β) :
    (Fintype.card β)^l ≤ 2 * (Finset.univ.filter (fun y : Fin l → β => ∀ i, y i ∉ S)).card := by
  let e : {y : Fin l → β // ∀ i, y i ∉ S} ≃ (Fin l → ↥(Sᶜ)) :=
    { toFun := fun y i => ⟨y.val i, Finset.mem_compl.mpr (y.property i)⟩
      invFun := fun y => ⟨fun i => (y i).val, fun i => Finset.mem_compl.mp (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Finset.card_compl]
  let n := Fintype.card β
  let d := n - S.card
  change n^l ≤ 2*d^l
  change 2*l*S.card ≤ n at hr
  have hd : d + S.card = n := Nat.sub_add_cancel (Finset.card_le_univ S)
  have estimate (m : ℕ) : n*n^m ≤ n*d^m + m*S.card*n^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        n*n^(m+1) = n*n^m*d + n*n^m*S.card := by
          rw [← Nat.mul_add, hd, pow_succ, Nat.mul_assoc]
        _ ≤ (n*d^m + m*S.card*n^m)*d + n*n^m*S.card :=
          Nat.add_le_add_right (Nat.mul_le_mul_right d ih) _
        _ = n*d^m*d + m*S.card*n^m*d + n*n^m*S.card := by rw [Nat.add_mul]
        _ ≤ n*d^m*d + m*S.card*n^m*n + n*n^m*S.card :=
          Nat.add_le_add_right (Nat.add_le_add_left
            (Nat.mul_le_mul_left _ (Nat.sub_le n S.card)) _) _
        _ = n*d^(m+1) + (m+1)*S.card*n^(m+1) := by ring
  by_cases hn : 0 < n
  · refine Nat.le_of_mul_le_mul_left ?_ hn
    nlinarith only [estimate l, Nat.mul_le_mul_right (n^l) hr]
  · have hzero : n = d := by omega
    rw [hzero]
    omega
