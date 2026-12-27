import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainAffineCover
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_pinned_avoid

Topic: combinatorics   Node: 53bd060cabdf

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

On 2(p+t) labels in a universal balanced-chain family, pin t positives and t negatives. Suppose all states in the chosen even window require strictly between zero and p additional positives. If p is prime, some compatible chain avoids any prescribed fewer than p states at those ranks.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_pinned_avoid {p t d : ℕ} [Fact p.Prime]
    (hd : d = p+t) {l u : ℕ} (ud : u ≤ d)
    (F : Finset (Finset (Fin (2*d))))
    (cover : ∀ Y : Finset (Fin (2*d)), Y.card = d →
      ∃ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A ∧
        ∀ i, A i ∈ F ∧ (A i).card = i.val ∧
          i.val ≤ 2*(A i ∩ Y).card + 1 ∧ 2*(A i ∩ Y).card ≤ i.val + 1)
    (P Q : Finset (Fin (2*d))) (cp : P.card = t) (cq : Q.card = t) (dis : Disjoint P Q)
    (interior : ∀ S ∈ F, l ≤ S.card / 2 → S.card / 2 ≤ u → S.card % 2 = 0 →
      (P ∩ S).card < S.card / 2 ∧ S.card / 2 < (P ∩ S).card + p) :
    let valid := fun w : Finset (Fin (2*d)) × (Fin (2*d+1) → Finset (Fin (2*d))) =>
      w.1.card = d ∧ P ⊆ w.1 ∧ Disjoint Q w.1 ∧ Monotone w.2 ∧
      ∀ i, w.2 i ∈ F ∧ (w.2 i).card = i.val ∧
        i.val ≤ 2*(w.2 i ∩ w.1).card + 1 ∧ 2*(w.2 i ∩ w.1).card ≤ i.val + 1
    let step := fun (w : Finset (Fin (2*d)) × (Fin (2*d+1) → Finset (Fin (2*d)))) (i : ℕ) =>
      w.2 ⟨min (2*i) (2*d),by omega⟩
    ∀ D : Finset (Finset (Fin (2*d))), D.card < p →
      ∃ a, valid a ∧ ∀ i, l ≤ i → i ≤ u → step a i ∉ D := by

  classical
  intro valid step D hD
  let V := (P ∪ Q)ᶜ
  have size : V.card = 2*p := by
    unfold V
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint dis, cp, cq]
    omega
  let I := D.filter (fun S => 0 < S.card / 2 - (P ∩ S).card ∧ S.card / 2 - (P ∩ S).card < p)
  let a (S : Finset (Fin (2*d))) (x : Fin (2*d)) : ZMod p := if x ∈ S then 1 else 0
  let b (S : Finset (Fin (2*d))) : ZMod p :=
    ((S.card / 2 - (P ∩ S).card : ℕ) : ZMod p)
  have small : I.card < p := (card_filter_le _ _).trans_lt hD
  by_contra bad
  apply (not_le.mpr small)
  refine balanced_chain_affine_cover V size I a b ?_ ?_
  · intro S hS
    obtain ⟨hlo,hhi⟩ := (mem_filter.mp hS).2
    have he : S.card / 2 - (P ∩ S).card < p := hhi
    intro h0
    have hz := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact (Nat.not_dvd_of_pos_of_lt (by omega) he) hz
  · intro Y hy hY
    have dy : Disjoint Y (P ∪ Q) := disjoint_left.mpr (fun x hx => mem_compl.mp (hy hx))
    obtain ⟨dp, dq⟩ := disjoint_union_right.mp dy
    have total : (Y ∪ P).card = d := by rw [card_union_of_disjoint dp, hY, cp, hd]
    obtain ⟨A, mono, ok⟩ := cover (Y ∪ P) total
    let w := (Y ∪ P, A)
    have vw : valid w :=
      ⟨total, subset_union_right, disjoint_union_right.mpr ⟨dq.symm, dis.symm⟩, mono, ok⟩
    have hit : ∃ i : ℕ, l ≤ i ∧ i ≤ u ∧ step w i ∈ D := by
      by_contra none
      exact bad ⟨w, vw, fun i hi hj hm => none ⟨i, hi, hj, hm⟩⟩
    obtain ⟨i, hi, hj, hm⟩ := hit
    let j : Fin (2*d+1) := ⟨min (2*i) (2*d), by omega⟩
    change A j ∈ D at hm
    have idx : j.val = 2*i := min_eq_left (by omega)
    obtain ⟨mem, hc, lo, up⟩ := ok j
    obtain ⟨il,iu⟩ := interior _ mem (by omega) (by omega) (by omega)
    have hc' : (A j).card / 2 = i := by omega
    have hei : ((Y ∪ P) ∩ A j).card = i := by
      rw [inter_comm]
      omega
    refine ⟨A j, mem_filter.mpr ⟨hm, by omega, by omega⟩, ?_⟩
    rw [union_inter_distrib_right, card_union_of_disjoint
      (dp.mono inter_subset_left inter_subset_left)] at hei
    have hdiff : (A j).card / 2 - (P ∩ A j).card = (Y ∩ A j).card := by omega
    have seteq : Y.filter (· ∈ A j) = Y ∩ A j := by ext; simp
    simp only [a, b, sum_boole, seteq, hdiff]
