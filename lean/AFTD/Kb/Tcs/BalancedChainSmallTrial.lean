import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainTrialWindows
import AFTD.Kb.Tcs.BalancedChainWindowSampling
import AFTD.Kb.Tcs.BalancedChainDifferenceSupport
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_small_trial

Topic: combinatorics   Node: 7a060ef10e82

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For a sufficiently long trial of positive product widths with bounded average D, random zero labels of an eight-coloring can be supplemented by at most D/H labels on average for H positive to prevent any serving pair of nested trajectories. The conclusion is expressed after multiplying through by H, also covering H zero.
-/

open Finset in
set_option maxHeartbeats 1800000 in
theorem balanced_chain_small_trial (M H : ℕ) :
    ∃ n : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α] {d D : ℕ},
    n ≤ d → 0 < D → D ≤ M →
    ∀ A B : ℕ → Finset (Finset α),
    (∀ i ≤ d, 0 < (A i).card * (B i).card) →
    (∑ i ∈ range (d+1), (A i).card * (B i).card) ≤ d*D →
    ∃ U : (α → Fin 8) → Finset α, H * (∑ f, (U f).card) ≤ D * Fintype.card (α → Fin 8) ∧
      ∀ f, ∀ Y : Finset α, (∀ x, f x = 0 → x ∈ Y) → U f ⊆ Y →
        ∀ a b : ℕ → Finset α, Monotone a → Monotone b → Disjoint (a d) (b d) →
        (∀ i ≤ d, a i ∈ A i ∧ b i ∈ B i) →
        (∀ i j, i < j → j ≤ d →
          (a j \ a i).card = j-i ∧ (b j \ b i).card = j-i ∧
          ((a j \ a i) ∩ Y).card + ((b j \ b i) ∩ Y).card ≤ j-i) → False := by
  classical
  let K := 2048*M
  obtain ⟨N,bound⟩ := balanced_chain_window_sampling K (H*K)
  refine ⟨64*(N+1),?_⟩
  intro α _ _ d D nd pd dm A B pos cost
  obtain ⟨s,t,ends,sep,P,Q,ord,width⟩ :=
    balanced_chain_trial_windows A B (L := 1) (N := N+1) (by decide) (by omega)
      (by omega) pos cost
  let F := fun i => (A (s i) ∪ B (s i)) ∪ (A (t i) ∪ B (t i))
  have fc (i) : (F i).card * 32 ≤ K := by
    have both (k : ℕ) (hk : k ∈ ({s i,t i} : Finset ℕ)) :
        (A k ∪ B k).card ≤ 32*M := by
      obtain ⟨h,g⟩ := width i k hk
      have v : (P k).card ≤ 16*D := by nlinarith
      apply (card_union_le _ _).trans
      rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have u := both (s i) (by simp)
    have v := both (t i) (by simp)
    have w := (card_union_le (A (s i) ∪ B (s i)) (A (t i) ∪ B (t i))).trans
      (Nat.add_le_add u v)
    unfold F K
    omega
  choose W cw hw using fun i => balanced_chain_difference_support (F i) 32
  let R : Finset (Fin (N+1)) := univ
  let E := univ.filter (fun f : α → Fin 8 => ∀ J ⊆ R,
    J.card ≤ ((J.biUnion W).filter (fun x => f x ≠ 0)).card)
  let U := fun f : α → Fin 8 => if f ∈ E then W 0 else ∅
  have size (i) : (W i).card ≤ K := (cw i).trans (fc i)
  have rare : H*K * E.card ≤ Fintype.card (α → Fin 8) :=
    bound R W (by simp [R]) fun i _ => size i
  refine ⟨U,?_,?_⟩
  · have le : (∑ f, (U f).card) ≤ K*E.card := by
      simp only [U,apply_ite Finset.card,card_empty,← sum_filter,
        filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_left _ (size 0)).trans_eq (mul_comm _ _)
    rw [mul_assoc] at rare
    exact (Nat.mul_le_mul_left H le).trans
      (rare.trans (Nat.le_mul_of_pos_left _ pd))
  intro f Y hf hu a b ma mb dis mem bal
  let Dlt := fun i => (a (t i) \ a (s i)) ∪ (b (t i) \ b (s i))
  have sub (i) : Dlt i ⊆ W i := by
    obtain ⟨lo,hi,td⟩ := ends i
    obtain ⟨a₁,b₁⟩ := mem (s i) (by omega)
    obtain ⟨a₂,b₂⟩ := mem (t i) td
    obtain ⟨ca,cb,-⟩ := bal _ _ (show s i < t i by omega) td
    exact union_subset
      (hw i _ (mem_union_left _ (mem_union_left _ a₁))
        _ (mem_union_right _ (mem_union_left _ a₂)) (ma (by omega)) (by omega))
      (hw i _ (mem_union_left _ (mem_union_right _ b₁))
        _ (mem_union_right _ (mem_union_right _ b₂)) (mb (by omega)) (by omega))
  have neg (i) : ∃ x ∈ Dlt i, x ∉ Y := by
    by_contra! bad
    obtain ⟨lo,_,td⟩ := ends i
    obtain ⟨ca,cb,h⟩ := bal _ _ (show s i < t i by omega) td
    rw [inter_eq_left.mpr (subset_union_left.trans (show Dlt i ⊆ Y from bad)),
        inter_eq_left.mpr (subset_union_right.trans (show Dlt i ⊆ Y from bad))] at h
    omega
  choose x hx nx using neg
  have unique (i j) (lt : i < j) : x i ≠ x j := by
    intro eq
    have le := sep i j lt
    have it := (ends i).2.2
    have jt := (ends j).2.2
    have hit := hx i
    rw [eq] at hit
    rcases mem_union.mp hit with ha | hb <;> rcases mem_union.mp (hx j) with hc | hd
    · exact (mem_sdiff.mp hc).2 (ma le (mem_sdiff.mp ha).1)
    · exact disjoint_left.mp dis (ma it (mem_sdiff.mp ha).1) (mb jt (mem_sdiff.mp hd).1)
    · exact disjoint_left.mp dis (ma jt (mem_sdiff.mp hc).1) (mb it (mem_sdiff.mp hb).1)
    · exact (mem_sdiff.mp hd).2 (mb le (mem_sdiff.mp hb).1)
  have inE : f ∈ E := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro J _
    apply card_le_card_of_injOn x
    · intro i hi
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,sub i (hx i)⟩,fun z => nx i (hf _ z)⟩
    intro i _ j _ eq
    exact le_antisymm (le_of_not_gt fun l => unique j i l eq.symm)
      (le_of_not_gt fun l => unique i j l eq)
  rw [show U f = W 0 from if_pos inE] at hu
  exact nx 0 (hu (sub 0 (hx 0)))
