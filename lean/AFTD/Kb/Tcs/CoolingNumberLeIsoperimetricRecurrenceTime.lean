import AFTD.Prelude
import AFTD.Kb.Tcs.CoolingNumber
import AFTD.Kb.Tcs.IsoperimetricRecurrenceTime
import AFTD.Kb.Tcs.IsCoolingSequence
import AFTD.Kb.Tcs.IsoperimetricRecurrenceSeq
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.VertexIsoperimetricProfile
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cooling_number_le_isoperimetric_recurrence_time

Topic: combinatorics   Node: 7b5e1be4cd25

Provenance: formalization of a published result. Source: arXiv:2612.06458 Sec. 2, Thm. 1

For every nonempty finite simple graph G with decidable adjacency, the cooling number CL(G) is at most the isoperimetric recurrence time T(G).
-/

def cooling_number_le_isoperimetric_recurrence_time_extBnd {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  Finset.filter (fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v) Finset.univ

def cooling_number_le_isoperimetric_recurrence_time_closedNbd {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  X ∪ cooling_number_le_isoperimetric_recurrence_time_extBnd G X

theorem cooling_number_le_isoperimetric_recurrence_time_closedNbd_mono {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (h : Y ⊆ X) :
    cooling_number_le_isoperimetric_recurrence_time_closedNbd G Y ⊆
      cooling_number_le_isoperimetric_recurrence_time_closedNbd G X := by
  intro v hv
  rw [cooling_number_le_isoperimetric_recurrence_time_closedNbd, Finset.mem_union] at hv ⊢
  rcases hv with hv | hv
  · exact Or.inl (h hv)
  · rw [cooling_number_le_isoperimetric_recurrence_time_extBnd, Finset.mem_filter] at hv
    rcases hv.2.2 with ⟨u, huY, hadj⟩
    have huX : u ∈ X := h huY
    by_cases hvX : v ∈ X
    · exact Or.inl hvX
    · right
      rw [cooling_number_le_isoperimetric_recurrence_time_extBnd, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hvX, u, huX, hadj⟩

theorem cooling_number_le_isoperimetric_recurrence_time_disjoint_extBnd {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Disjoint X (cooling_number_le_isoperimetric_recurrence_time_extBnd G X) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  dsimp [cooling_number_le_isoperimetric_recurrence_time_extBnd] at hx'
  rw [Finset.mem_filter] at hx'
  exact hx'.2.1 hx

theorem cooling_number_le_isoperimetric_recurrence_time_card_closedNbd {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (cooling_number_le_isoperimetric_recurrence_time_closedNbd G X).card =
      X.card + (cooling_number_le_isoperimetric_recurrence_time_extBnd G X).card := by
  rw [cooling_number_le_isoperimetric_recurrence_time_closedNbd,
    Finset.card_union_of_disjoint (cooling_number_le_isoperimetric_recurrence_time_disjoint_extBnd G X)]

theorem cooling_number_le_isoperimetric_recurrence_time_vertexIsoperimetricProfile_le_extBnd {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) :
    vertexIsoperimetricProfile G Y.card ≤ (cooling_number_le_isoperimetric_recurrence_time_extBnd G Y).card := by
  dsimp [vertexIsoperimetricProfile, cooling_number_le_isoperimetric_recurrence_time_extBnd]
  split_ifs with h
  · apply Finset.min'_le
    rw [Finset.mem_image]
    refine ⟨Y, ?_, rfl⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, rfl⟩
  · exact Nat.zero_le _

theorem cooling_number_le_isoperimetric_recurrence_time_card_closedNbd_ge {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) :
    Y.card + vertexIsoperimetricProfile G Y.card ≤
      (cooling_number_le_isoperimetric_recurrence_time_closedNbd G Y).card := by
  rw [cooling_number_le_isoperimetric_recurrence_time_card_closedNbd G Y]
  exact Nat.add_le_add_left (cooling_number_le_isoperimetric_recurrence_time_vertexIsoperimetricProfile_le_extBnd G Y) Y.card

theorem cooling_number_le_isoperimetric_recurrence_time_le_card_closedNbd_of_le {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {s : ℕ} (hs : s ≤ X.card) :
    s + vertexIsoperimetricProfile G s ≤ (cooling_number_le_isoperimetric_recurrence_time_closedNbd G X).card := by
  obtain ⟨Y, hYX, rfl⟩ := Finset.le_card_iff_exists_subset_card.mp hs
  have h_mono := cooling_number_le_isoperimetric_recurrence_time_closedNbd_mono G hYX
  have h_le := Finset.card_le_card h_mono
  exact (cooling_number_le_isoperimetric_recurrence_time_card_closedNbd_ge G Y).trans h_le

lemma cooling_number_le_isoperimetric_recurrence_time_cooling_step_cases {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {C : Fin (k + 1) → Finset V}
    (hC : IsCoolingSequence G k C) (i : Fin k) :
    C i.succ = Finset.univ ∨
    ∃ s, s ∉ cooling_number_le_isoperimetric_recurrence_time_closedNbd G (C i.castSucc) ∧
      C i.succ = cooling_number_le_isoperimetric_recurrence_time_closedNbd G (C i.castSucc) ∪ {s} := by
  have h_step := (hC.2.2 i).2
  change (let N_C := cooling_number_le_isoperimetric_recurrence_time_closedNbd G (C i.castSucc);
    if N_C = Finset.univ then C i.succ = Finset.univ
    else ∃ s, s ∉ N_C ∧ C i.succ = N_C ∪ {s}) at h_step
  by_cases h : cooling_number_le_isoperimetric_recurrence_time_closedNbd G (C i.castSucc) = Finset.univ
  · left
    change (if cooling_number_le_isoperimetric_recurrence_time_closedNbd G (C i.castSucc) = Finset.univ
      then C i.succ = Finset.univ else _) at h_step
    rwa [if_pos h] at h_step
  · right
    change (if cooling_number_le_isoperimetric_recurrence_time_closedNbd G (C i.castSucc) = Finset.univ
      then C i.succ = Finset.univ else _) at h_step
    rwa [if_neg h] at h_step

lemma cooling_number_le_isoperimetric_recurrence_time_card_cooling_step {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {C : Fin (k + 1) → Finset V}
    (hC : IsCoolingSequence G k C) (i : Fin k) :
    (C i.succ).card = Fintype.card V ∨
    (C i.succ).card = (cooling_number_le_isoperimetric_recurrence_time_closedNbd G (C i.castSucc)).card + 1 := by
  cases cooling_number_le_isoperimetric_recurrence_time_cooling_step_cases G hC i with
  | inl h =>
    left
    rw [h, Finset.card_univ]
  | inr h =>
    right
    rcases h with ⟨s, hs, heq⟩
    rw [heq, Finset.card_union_of_disjoint, Finset.card_singleton]
    rw [Finset.disjoint_singleton_right]
    exact hs

lemma cooling_number_le_isoperimetric_recurrence_time_seq_le_card {V : Type*}
    [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    isoperimetricRecurrenceSeq G t ≤ Fintype.card V := by
  cases t with
  | zero =>
    dsimp [isoperimetricRecurrenceSeq]
    exact Fintype.card_pos
  | succ t =>
    dsimp [isoperimetricRecurrenceSeq]
    exact min_le_left _ _

lemma cooling_number_le_isoperimetric_recurrence_time_step {V : Type*}
    [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {C : Fin (k + 1) → Finset V}
    (hC : IsCoolingSequence G k C) (i : Fin k) (t : ℕ)
    (ht : isoperimetricRecurrenceSeq G t ≤ (C i.castSucc).card) :
    isoperimetricRecurrenceSeq G (t + 1) ≤ (C i.succ).card := by
  cases cooling_number_le_isoperimetric_recurrence_time_card_cooling_step G hC i with
  | inl h =>
    rw [h]
    exact cooling_number_le_isoperimetric_recurrence_time_seq_le_card G (t + 1)
  | inr h =>
    rw [h]
    dsimp [isoperimetricRecurrenceSeq]
    have h_bnd := cooling_number_le_isoperimetric_recurrence_time_le_card_closedNbd_of_le G ht
    have : isoperimetricRecurrenceSeq G t + vertexIsoperimetricProfile G (isoperimetricRecurrenceSeq G t) + 1 ≤
      (cooling_number_le_isoperimetric_recurrence_time_closedNbd G (C i.castSucc)).card + 1 := by omega
    exact (min_le_right _ _).trans this

lemma cooling_number_le_isoperimetric_recurrence_time_zero {V : Type*}
    [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {C : Fin (k + 1) → Finset V}
    (hC : IsCoolingSequence G k C) (hk : 0 < k) :
    isoperimetricRecurrenceSeq G 0 ≤ (C ⟨1, Nat.succ_lt_succ hk⟩).card := by
  have hi : (⟨0, hk⟩ : Fin k).succ = ⟨1, Nat.succ_lt_succ hk⟩ := by apply Fin.ext; rfl
  have hcard := cooling_number_le_isoperimetric_recurrence_time_card_cooling_step G hC ⟨0, hk⟩
  rw [hi] at hcard
  dsimp [isoperimetricRecurrenceSeq]
  cases hcard with
  | inl h =>
    rw [h]
    exact Fintype.card_pos
  | inr h =>
    omega

lemma cooling_number_le_isoperimetric_recurrence_time_le_cooling {V : Type*}
    [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {C : Fin (k + 1) → Finset V}
    (hC : IsCoolingSequence G k C) :
    ∀ (m : ℕ) (hm : m < k), isoperimetricRecurrenceSeq G m ≤ (C ⟨m + 1, Nat.succ_lt_succ hm⟩).card
  | 0, hm => cooling_number_le_isoperimetric_recurrence_time_zero G hC hm
  | m + 1, hm => by
    have hm_prev : m < k := Nat.lt_of_succ_lt hm
    have ih := cooling_number_le_isoperimetric_recurrence_time_le_cooling G hC m hm_prev
    have hi_cast : (⟨m + 1, hm⟩ : Fin k).castSucc = ⟨m + 1, Nat.succ_lt_succ hm_prev⟩ := by apply Fin.ext; rfl
    have hi_succ : (⟨m + 1, hm⟩ : Fin k).succ = ⟨m + 2, Nat.succ_lt_succ hm⟩ := by apply Fin.ext; rfl
    have h_step := cooling_number_le_isoperimetric_recurrence_time_step G hC ⟨m + 1, hm⟩ m (by rwa [hi_cast])
    rwa [hi_succ] at h_step

lemma cooling_number_le_isoperimetric_recurrence_time_succ_ge {V : Type*}
    [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    min (Fintype.card V) (isoperimetricRecurrenceSeq G t + 1) ≤ isoperimetricRecurrenceSeq G (t + 1) := by
  dsimp [isoperimetricRecurrenceSeq]
  apply min_le_min le_rfl
  linarith

lemma cooling_number_le_isoperimetric_recurrence_time_ge_min {V : Type*}
    [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    min (Fintype.card V) (t + 1) ≤ isoperimetricRecurrenceSeq G t := by
  induction t with
  | zero =>
    dsimp [isoperimetricRecurrenceSeq]
    omega
  | succ t ih =>
    have h1 := cooling_number_le_isoperimetric_recurrence_time_succ_ge G t
    have h2 : min (Fintype.card V) (t + 2) ≤ min (Fintype.card V) (isoperimetricRecurrenceSeq G t + 1) := by
      omega
    exact h2.trans h1

lemma cooling_number_le_isoperimetric_recurrence_time_mem {V : Type*}
    [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    1 ≤ isoperimetricRecurrenceTime G ∧
    isoperimetricRecurrenceSeq G (isoperimetricRecurrenceTime G - 1) = Fintype.card V := by
  have hne : {t : ℕ | 1 ≤ t ∧ isoperimetricRecurrenceSeq G (t - 1) = Fintype.card V}.Nonempty := by
    refine ⟨Fintype.card V, Fintype.card_pos, ?_⟩
    have h1 := cooling_number_le_isoperimetric_recurrence_time_ge_min G (Fintype.card V - 1)
    have h2 := cooling_number_le_isoperimetric_recurrence_time_seq_le_card G (Fintype.card V - 1)
    have : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
    rw [this, min_self] at h1
    exact le_antisymm h2 h1
  exact Nat.sInf_mem hne

theorem cooling_number_le_isoperimetric_recurrence_time_cooling_le {V : Type*}
    [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {C : Fin (k + 1) → Finset V} (hC : IsCoolingSequence G k C) :
    k ≤ isoperimetricRecurrenceTime G := by
  by_contra! h_lt
  have hT := cooling_number_le_isoperimetric_recurrence_time_mem G
  have hT1 : 1 ≤ isoperimetricRecurrenceTime G := hT.1
  have hT_eq : isoperimetricRecurrenceSeq G (isoperimetricRecurrenceTime G - 1) = Fintype.card V := hT.2
  have hm : isoperimetricRecurrenceTime G - 1 < k := by omega
  have h_bound := cooling_number_le_isoperimetric_recurrence_time_le_cooling G hC (isoperimetricRecurrenceTime G - 1) hm
  rw [hT_eq] at h_bound
  have h_sub_add : isoperimetricRecurrenceTime G - 1 + 1 = isoperimetricRecurrenceTime G :=
    Nat.sub_add_cancel hT1
  have h_fin_eq : (⟨isoperimetricRecurrenceTime G - 1 + 1, Nat.succ_lt_succ hm⟩ : Fin (k + 1)) =
      ⟨isoperimetricRecurrenceTime G, by omega⟩ := by
    ext
    exact h_sub_add
  rw [h_fin_eq] at h_bound
  have h_card_univ : (C ⟨isoperimetricRecurrenceTime G, by omega⟩).card = Fintype.card V :=
    le_antisymm (Finset.card_le_univ _) h_bound
  have h_eq_univ : C ⟨isoperimetricRecurrenceTime G, by omega⟩ = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp h_card_univ
  have hi_cast : (⟨isoperimetricRecurrenceTime G, h_lt⟩ : Fin k).castSucc =
      ⟨isoperimetricRecurrenceTime G, by omega⟩ := by
    ext
    rfl
  have h_not_univ := (hC.2.2 ⟨isoperimetricRecurrenceTime G, h_lt⟩).1
  rw [hi_cast, h_eq_univ] at h_not_univ
  exact h_not_univ rfl

/-- The cooling number is upper bounded by the isoperimetric recurrence time for any nonempty graph. -/
theorem cooling_number_le_isoperimetric_recurrence_time {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    coolingNumber G ≤ isoperimetricRecurrenceTime G := by
  dsimp [coolingNumber]
  apply csSup_le'
  intro k hk
  rcases hk with ⟨C, hC⟩
  exact cooling_number_le_isoperimetric_recurrence_time_cooling_le G hC
