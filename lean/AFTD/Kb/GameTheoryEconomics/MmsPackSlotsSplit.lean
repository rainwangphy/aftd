import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_pack_slots_split

Topic: fair_division   Node: 03914f1d8b49

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A packing of a concatenation splits into disjoint subpools. A subpool whose requests all require avoidance can itself be chosen to avoid the forbidden set.
-/

theorem mms_pack_slots_split {α ι : Type} [DecidableEq α] {W : ι → Finset α → Prop}
    {U M : Finset α} {L K : List (ι × Bool)} (h : mms_pack_slots W U M (L ++ K)) :
    ∃ X Y : Finset α, X ⊆ M ∧ Y ⊆ M ∧ Disjoint X Y ∧
      mms_pack_slots W U X L ∧ mms_pack_slots W U Y K ∧
      ((∀ a ∈ L, a.2 = true) → Disjoint X U) ∧
      ((∀ a ∈ K, a.2 = true) → Disjoint Y U) := by
  have trim (Z : Finset α) (D : List (ι × Bool)) (hh : mms_pack_slots W U Z D) :
      ∃ Y ⊆ Z, mms_pack_slots W U Y D ∧ ((∀ a ∈ D, a.2 = true) → Disjoint Y U) := by
    induction D generalizing Z with
    | nil => exact ⟨∅, Finset.empty_subset _, trivial, fun _ => disjoint_bot_left⟩
    | cons a D ih =>
      rcases a with ⟨i,b⟩
      obtain ⟨S,hs,hw,hd,ht⟩ := hh
      obtain ⟨Y,hy,hk,hd'⟩ := ih _ ht
      refine ⟨S ∪ Y, Finset.union_subset hs (hy.trans Finset.sdiff_subset), ?_, ?_⟩
      · refine ⟨S, Finset.subset_union_left, hw, hd, ?_⟩
        exact mms_pack_slots_mono hk (fun x hx => Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right _ hx, (Finset.mem_sdiff.mp (hy hx)).2⟩) (Finset.Subset.refl _)
      · intro hp
        exact Finset.disjoint_union_left.mpr ⟨hd (hp _ (List.mem_cons_self ..)),
          hd' (fun a ha => hp a (List.mem_cons_of_mem _ ha))⟩
  induction L generalizing M with
  | nil =>
    obtain ⟨Y,hy,hk,hd⟩ := trim M K h
    exact ⟨∅,Y,Finset.empty_subset _,hy,disjoint_bot_left,trivial,hk,fun _ => disjoint_bot_left,hd⟩
  | cons a L ih =>
    rcases a with ⟨i,b⟩
    obtain ⟨S,hs,hw,hd,ht⟩ := h
    obtain ⟨X,Y,hx,hy,hxy,hl,hk,hdx,hdy⟩ := ih ht
    refine ⟨S ∪ X, Y, Finset.union_subset hs (hx.trans Finset.sdiff_subset),
      hy.trans Finset.sdiff_subset, Finset.disjoint_union_left.mpr ⟨?_,hxy⟩,?_,hk,?_,hdy⟩
    · exact Finset.disjoint_left.mpr fun _ hm he => (Finset.mem_sdiff.mp (hy he)).2 hm
    · refine ⟨S, Finset.subset_union_left, hw, hd, ?_⟩
      exact mms_pack_slots_mono hl (fun x he => Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ he, (Finset.mem_sdiff.mp (hx he)).2⟩) (Finset.Subset.refl _)
    · intro hp
      exact Finset.disjoint_union_left.mpr ⟨hd (hp _ (List.mem_cons_self ..)),
        hdx (fun a ha => hp a (List.mem_cons_of_mem _ ha))⟩
