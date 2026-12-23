import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsWindowIndices
import AFTD.Kb.GameTheoryEconomics.MmsPackFamily
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_stock_windows

Topic: fair_division   Node: edca70e13bb6

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Given x disjoint wins of the same type in a pool, put them at equally spaced marks on a circle of N=x b ticks. If x and b are positive, k ≤ x and k b ≤ r, each tick can select a subpool packing k wins, disjoint from subpools at least r steps away both ways.
-/

theorem mms_stock_windows {α ι : Type} [DecidableEq α] {x b k N r : ℕ}
    {W : ι → Finset α → Prop} {M : Finset α} {i : ι}
    (h : mms_pack_slots W ∅ M (List.replicate x (i,false)))
    (hx : 0 < x) (hb : 0 < b) (hk : k ≤ x) (hn : N = x*b) (hr : k*b ≤ r) :
    ∃ P : Fin N → Finset α, (∀ t, P t ⊆ M) ∧
      (∀ t u : Fin N, t.val+r ≤ u.val → u.val+r ≤ t.val+N → Disjoint (P t) (P u)) ∧
      ∀ t, mms_pack_slots W ∅ (P t) (List.replicate k (i,false)) := by
  obtain ⟨F,hf,hd⟩ := mms_pack_family.mp h
  obtain ⟨f,hi,he⟩ := mms_window_indices hx hb hk hn hr
  let P := fun t => Finset.univ.biUnion (fun j => F (f t j))
  refine ⟨P,?_,?_,?_⟩
  · intro t z hz
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hz
    exact (hf (f t j)).1 hj
  · intro t u ht hu
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hz'
    exact Finset.disjoint_left.mp (hd (he t u ht hu j l)) hj hl
  · intro t
    apply mms_pack_family.mpr
    exact ⟨fun j => F (f t j),fun j => ⟨fun _ hx =>
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩,(hf _).2⟩,
      fun _ _ hne => hd ((hi t).ne hne)⟩
