import AFTD.Prelude
import AFTD.Kb.Tcs.CarpoolEdgeCrosses

/-!
# op_2130_path_crossing_interval_count

Topic: online_algorithms   Node: 4d4718411586

Provenance: helper lemma. OP-2130, first crossing of a quadratic interval bound for greedy path requests. Related backward witness argument in arXiv:2611.00388, Section 4.

At most two distinct path intervals of the same size can be crossed by a fixed path edge.
-/

lemma op_2130_path_crossing_interval_count_one_sided {n : ℕ} {u v : Fin n}
    (hadj : (SimpleGraph.pathGraph n).Adj u v) (I : Finset (Fin n))
    (hI_conv : ∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I)
    (hu : u ∈ I) (hv : v ∉ I) :
    (u.val + 1 = v.val ∧ ∀ x ∈ I, x ≤ u) ∨ (v.val + 1 = u.val ∧ ∀ x ∈ I, u ≤ x) := by
  rw [SimpleGraph.pathGraph_adj] at hadj
  cases hadj with
  | inl h =>
    left
    refine ⟨h, fun x hx => ?_⟩
    by_contra! hlt
    have hle : v ≤ x := by
      rw [Fin.le_def]
      omega
    have h_u_le_v : u ≤ v := by
      rw [Fin.le_def]
      omega
    have : v ∈ I := hI_conv u v x hu hx h_u_le_v hle
    exact hv this
  | inr h =>
    right
    refine ⟨h, fun x hx => ?_⟩
    by_contra! hlt
    have hle : x ≤ v := by
      rw [Fin.le_def]
      omega
    have h_v_le_u : v ≤ u := by
      rw [Fin.le_def]
      omega
    have : v ∈ I := hI_conv x v u hx hu hle h_v_le_u
    exact hv this

lemma op_2130_path_crossing_interval_count_unique {n : ℕ} {u v : Fin n}
    (hadj : (SimpleGraph.pathGraph n).Adj u v) (I J : Finset (Fin n))
    (hI_card : I.card = J.card)
    (hI_conv : ∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I)
    (hJ_conv : ∀ x y z : Fin n, x ∈ J → z ∈ J → x ≤ y → y ≤ z → y ∈ J)
    (huI : u ∈ I) (hvI : v ∉ I)
    (huJ : u ∈ J) (hvJ : v ∉ J) :
    I = J := by
  have hI_side := op_2130_path_crossing_interval_count_one_sided hadj I hI_conv huI hvI
  have hJ_side := op_2130_path_crossing_interval_count_one_sided hadj J hJ_conv huJ hvJ
  have hsub : I ⊆ J ∨ J ⊆ I := by
    by_contra hnot
    rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
    rcases hnot with ⟨⟨x, hxI, hxJ⟩, ⟨y, hyJ, hyI⟩⟩
    rcases hI_side with (⟨huv, hI_le⟩ | ⟨hvu, hI_ge⟩)
    · rcases hJ_side with (⟨-, hJ_le⟩ | ⟨hvu', -⟩)
      · rcases le_total x y with hxy | hyx
        · have : y ∈ I := hI_conv x y u hxI huI hxy (hJ_le y hyJ)
          exact hyI this
        · have : x ∈ J := hJ_conv y x u hyJ huJ hyx (hI_le x hxI)
          exact hxJ this
      · omega
    · rcases hJ_side with (⟨huv', -⟩ | ⟨-, hJ_ge⟩)
      · omega
      · rcases le_total x y with hxy | hyx
        · have : x ∈ J := hJ_conv u x y huJ hyJ (hI_ge x hxI) hxy
          exact hxJ this
        · have : y ∈ I := hI_conv u y x huI hxI (hJ_ge y hyJ) hyx
          exact hyI this
  rcases hsub with hIJ | hJI
  · exact Finset.eq_of_subset_of_card_le hIJ hI_card.ge
  · exact (Finset.eq_of_subset_of_card_le hJI hI_card.le).symm

theorem op_2130_path_crossing_interval_count {n : ℕ} (K : ℕ) (a b : Fin n)
    (hab : (SimpleGraph.pathGraph n).Adj a b) (F : Finset (Finset (Fin n)))
    (hF : ∀ I ∈ F, I.card = K ∧
      (∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I) ∧
      carpool_edge_crosses a b I) :
    F.card ≤ 2 := by
  let f : Finset (Fin n) → Bool := fun I => decide (a ∈ I)
  have h_inj : Set.InjOn f ↑F := by
    intro I hI J hJ hf_eq
    have hI_spec := hF I hI
    have hJ_spec := hF J hJ
    dsimp [f] at hf_eq
    have h_cross_I := hI_spec.2.2
    have h_cross_J := hJ_spec.2.2
    rw [carpool_edge_crosses] at h_cross_I h_cross_J
    have h_card_eq : I.card = J.card := by rw [hI_spec.1, hJ_spec.1]
    by_cases haI : a ∈ I
    · have haJ : a ∈ J := by
        revert hf_eq
        simp [haI]
      have hbI : b ∉ I := by
        rcases h_cross_I with ⟨-, hb⟩ | ⟨-, ha⟩
        · exact hb
        · exact (ha haI).elim
      have hbJ : b ∉ J := by
        rcases h_cross_J with ⟨-, hb⟩ | ⟨-, ha⟩
        · exact hb
        · exact (ha haJ).elim
      exact op_2130_path_crossing_interval_count_unique hab I J h_card_eq hI_spec.2.1 hJ_spec.2.1 haI hbI haJ hbJ
    · have haJ : a ∉ J := by
        revert hf_eq
        simp [haI]
      have hbI : b ∈ I := by
        rcases h_cross_I with ⟨ha, -⟩ | ⟨hb, -⟩
        · exact (haI ha).elim
        · exact hb
      have hbJ : b ∈ J := by
        rcases h_cross_J with ⟨ha, -⟩ | ⟨hb, -⟩
        · exact (haJ ha).elim
        · exact hb
      exact op_2130_path_crossing_interval_count_unique hab.symm I J h_card_eq hI_spec.2.1 hJ_spec.2.1 hbI haI hbJ haJ
  have h_map : Set.MapsTo f ↑F (Finset.univ : Finset Bool) := fun _ _ => Finset.mem_univ _
  have h_le := Finset.card_le_card_of_injOn f h_map h_inj
  have h_bool_card : (Finset.univ : Finset Bool).card = 2 := by decide
  rwa [h_bool_card] at h_le
