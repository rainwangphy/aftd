import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsCircleCliqueBound
import AFTD.Kb.GameTheoryEconomics.MmsPackFamily
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_cyclic_cut

Topic: fair_division   Node: 69b98f6eb2e0

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Suppose each of N cyclically indexed pools can pack the same requests, and pools separated by at least r positions both ways are disjoint, with 2r ≤ N. If the added type has a monotone winning rule and d disjoint cut classes, one can append c unrestricted wins for it when c ≤ d and d r < N (d+1−c).
-/

theorem mms_cyclic_cut {α ι : Type} [DecidableEq α] [Fintype α] {d N r c : ℕ}
    {W : ι → Finset α → Prop} {C : ι → Fin d → Finset α}
    {L : List (ι × Bool)} (h : mms_cut_blocks W C) (i : ι)
    (hm : ∀ X Y, X ⊆ Y → W i X → W i Y)
    (P : Fin N → Finset α) (hr : 2*r ≤ N) (hc : d*r < N*(d+1-c)) (hcd : c ≤ d)
    (hd : ∀ u v : Fin N, u.val + r ≤ v.val → v.val + r ≤ u.val + N → Disjoint (P u) (P v))
    (hp : ∀ u, mms_pack_slots W ∅ (P u) L) :
    mms_pack_slots W ∅ Finset.univ (L ++ List.replicate c (i,false)) := by
  classical
  let bad := fun (u : Fin N) (j : Fin d) => ¬ W i (C i j \ P u)
  have freq (j : Fin d) : (Finset.univ.filter (fun u => bad u j)).card ≤ r := by
    apply mms_circle_clique_bound hr
    intro u hu v hv huv hvu
    have hw := ((h i).2 j (P u)).resolve_right (Finset.mem_filter.mp hu).2
    apply (Finset.mem_filter.mp hv).2
    refine hm _ _ ?_ hw
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨h1,Finset.disjoint_left.mp (hd u v huv hvu) h2⟩
  have small : ∃ u, (Finset.univ.filter (bad u)).card ≤ d-c := by
    by_contra! no
    have er : N*(d+1-c) ≤ d*r := calc
      N*(d+1-c) = ∑ _u : Fin N, (d+1-c) := by simp
      _ ≤ ∑ u : Fin N, (Finset.univ.filter (bad u)).card := by
        exact Finset.sum_le_sum fun u _ => by have := no u; omega
      _ = ∑ j : Fin d, (Finset.univ.filter (fun u => bad u j)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _j : Fin d, r := Finset.sum_le_sum fun j _ => freq j
      _ = d*r := by simp
    exact (Nat.not_lt_of_le er) hc
  obtain ⟨u,hu⟩ := small
  let S := Finset.univ \ Finset.univ.filter (bad u)
  have le : c ≤ S.card := by
    have hle := Finset.le_card_sdiff (Finset.univ.filter (bad u)) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hle
    dsimp [S]
    omega
  obtain ⟨J,hJ,hcJ⟩ := Finset.exists_subset_card_eq le
  have pf : mms_pack_slots W ∅ (Finset.univ \ P u) (List.replicate c (i,false)) := by
    rw [← hcJ]
    apply mms_pack_family.mpr
    let e : Fin J.card → Fin d := fun j => J.orderEmbOfFin rfl j
    refine ⟨fun j => C i (e j) \ P u,?_,?_⟩
    · intro j
      have hj : e j ∈ J := J.orderEmbOfFin_mem rfl j
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _),?_⟩
      exact Classical.byContradiction fun hh =>
        (Finset.mem_sdiff.mp (hJ hj)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    · intro j k he
      exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
        ((h i).1 ((J.orderEmbOfFin rfl).injective.ne he))
  exact mms_pack_slots_mono (mms_pack_slots_append (hp u) pf Finset.disjoint_sdiff)
    (Finset.subset_univ _) (Finset.Subset.refl _)
