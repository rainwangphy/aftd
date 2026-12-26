import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrEight
import AFTD.Kb.GameTheoryEconomics.MmsEightStockSort
import AFTD.Kb.GameTheoryEconomics.MmsTightFourTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsReplaceWins
import AFTD.Kb.GameTheoryEconomics.MmsPackFamily
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsFiveSixClassPacking

/-!
# mms_five_or_two_doubles

Topic: fair_division   Node: d994fb09d60d

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. The four-row alternative in state/campaigns/subadditive_half_mms_five/lifetimes.md. Compare mms_five_or_three_pairs. Experiments 80591 and 80615.

Five rows each partition the same finite ground set into five classes with monotone self-dual winning rules on individual classes. A win of a row is a winning subset of one of its classes. Either all five rows can receive pairwise disjoint wins, or there are four distinct rows a,b,c,d which can receive two, two, one and one wins respectively, all six wins pairwise disjoint.
-/

namespace MmsDoubleSix
open Finset
abbrev Slot := Fin 5 × Bool
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
def No (W : Fin 5 → Finset α → Prop) (L : List Slot) := ¬ mms_pack_slots W ∅ univ L

theorem cutAt (cut : mms_cut_blocks W C)
    {X Y : List Slot} (x : No W X) (y : No W Y) (i : Fin 5) (a b : ℕ)
    (L K J : List Slot) (num : a + b ≤ 6)
    (p : (L ++ List.replicate a (i,false)).Perm X)
    (r : (List.replicate b (i,false) ++ K).Perm Y)
    (e : J.Perm (L ++ K)) : No W J := by
  intro s
  exact y (mms_pack_slots_perm r (mms_replace_wins cut i a b num
    (fun t => x (mms_pack_slots_perm p t)) (mms_pack_slots_perm e s)))


def Doubles (W : Fin 5 → Finset α → Prop) :=
  ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    mms_pack_slots W ∅ univ [(a,false),(a,false),(b,false),(b,false),(c,false),(d,false)]

theorem blocked (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ a, x ∈ C i a) (no : ¬ Doubles W) :
    No W [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false)] ∧
    No W [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(1,false)] ∧
    No W [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(2,false)] ∧
    No W [(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(2,false)] ∧
    No W [(0,false),(0,false),(0,false),(1,false),(1,false),(2,false),(2,false)] ∧
    No W [(0,false),(0,false),(0,false),(0,false),(1,false),(2,false),(3,false)] ∧
    No W [(0,false),(0,false),(1,false),(1,false),(2,false),(3,false)] := by
  have small (i j k l : Fin 5) (hi : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) :
      No W [(i,false),(i,false),(j,false),(j,false),(k,false),(l,false)] :=
    fun q => no ⟨i,j,k,l,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2,q⟩
  have big (i j k : Fin 5) (hi : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
      No W [(i,false),(i,false),(i,false),(i,false),(j,false),(j,false),(k,false)] :=
    fun q => no (mms_tight_four_two_one cut ne cov hi.1 hi.2.1 hi.2.2 q)
  have h2211 := small 0 1 2 3 (by decide)
  have h421 := big 0 1 2 (by decide)
  have h331 := cutAt cut (small 0 3 1 2 (by decide)) (big 3 1 0 (by decide)) 3 2 4
    [(0,false),(0,false),(1,false),(2,false)] [(0,false),(1,false),(1,false)]
    [(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(2,false)] (by decide) (by decide) (by decide) (by decide)
  have h4111 := cutAt cut (small 0 4 1 2 (by decide)) (big 4 0 3 (by decide)) 4 2 4
    [(0,false),(0,false),(1,false),(2,false)] [(0,false),(0,false),(3,false)]
    [(0,false),(0,false),(0,false),(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide) (by decide) (by decide)
  have h322 := cutAt cut (small 1 3 0 2 (by decide)) (big 3 0 2 (by decide)) 3 2 4
    [(0,false),(1,false),(1,false),(2,false)] [(0,false),(0,false),(2,false)]
    [(0,false),(0,false),(0,false),(1,false),(1,false),(2,false),(2,false)] (by decide) (by decide) (by decide) (by decide)
  have h53 := cutAt cut (big 2 1 0 (by decide)) (big 0 2 1 (by decide)) 2 4 2
    [(0,false),(1,false),(1,false)] [(0,false),(0,false),(0,false),(0,false),(1,false)]
    [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false)] (by decide) (by decide) (by decide) (by decide)
  have h322alt := cutAt cut (small 0 3 1 2 (by decide)) (big 3 2 1 (by decide)) 3 2 4
    [(0,false),(0,false),(1,false),(2,false)] [(1,false),(2,false),(2,false)]
    [(2,false),(2,false),(2,false),(0,false),(0,false),(1,false),(1,false)] (by decide) (by decide) (by decide) (by decide)
  have h44 := cutAt cut h322alt h322alt 2 3 3
    [(0,false),(0,false),(1,false),(1,false)] [(0,false),(0,false),(1,false),(1,false)]
    [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(1,false)] (by decide) (by decide) (by decide) (by decide)
  exact ⟨h53,h44,h421,h331,h322,h4111,h2211⟩

end MmsDoubleSix

open Finset MmsDoubleSix HalfCertificate

theorem mms_five_or_two_doubles {m : ℕ}
    {C : Fin 5 → Fin 5 → Finset (Fin m)} {R : Fin 5 → Fin 5 → Finset (Fin m) → Prop}
    (hc : ∀ i, Pairwise (fun j k => Disjoint (C i j) (C i k)))
    (cov : ∀ i x, ∃ a, x ∈ C i a)
    (hr : ∀ i j, mms_self_dual (C i j) (R i j)) :
    let W := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
    mms_pack_slots W ∅ univ [(0,false),(1,false),(2,false),(3,false),(4,false)] ∨
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ univ [(a,false),(a,false),(b,false),(b,false),(c,false),(d,false)] := by
  classical
  intro W
  rcases mms_five_or_eight hc hr with yes|⟨T,stock⟩
  · exact Or.inl yes
  have h : mms_cut_blocks W C := by
    refine fun i => ⟨hc i,fun j S => ?_⟩
    by_cases he : R i j (C i j \ S)
    · exact Or.inr ⟨j,sdiff_subset,he⟩
    exact Or.inl ⟨j,inter_subset_left,
        (mms_self_dual_local (hr i j) S).mpr (((hr i j).2 S).mpr he)⟩
  have ne (i) : ¬ W i ∅ := by
    rintro ⟨j,_,q⟩
    exact (mms_self_dual_full (hr i j)).1 q
  have six (i) : ¬ mms_pack_slots W ∅ univ (List.replicate 6 (i,false)) := by
    intro p
    obtain ⟨F,hF,d⟩ := mms_pack_family.mp p
    choose f hf using fun j => (show W i (F j) from (hF j).2)
    have inj : Function.Injective f := by
      intro a b e
      by_contra ab
      apply ((hr i (f a)).2 (F a)).mp (hf a).2
      apply (hr i (f a)).1 (F b) _ _ (by rw [e]; exact (hf b).2)
      exact fun _ hx => mem_sdiff.mpr ⟨by rw [e]; exact (hf b).1 hx,disjoint_left.mp (d ab).symm hx⟩
    have := Fintype.card_le_of_injective f inj
    simp at this
  obtain ⟨e,choices⟩ := mms_eight_stock_sort stock
  by_contra bad
  have no : ¬ Doubles (W ∘ e) := by
    rintro ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,u⟩
    exact bad (.inr ⟨e a,e b,e c,e d,e.injective.ne ab,e.injective.ne ac,e.injective.ne ad,
      e.injective.ne bc,e.injective.ne bd,e.injective.ne cd,(packChange e).mp u⟩)
  obtain ⟨r,s,t,u,v,w,z⟩ := blocked (W := W ∘ e) (C := C ∘ e)
    (fun i => h (e i)) (fun i => ne (e i)) (fun i => cov (e i)) no
  rcases choices with p|p|p|p|p|p|p|p|p
  · exact six (e 0) p
  · exact r ((packChange e).mpr p)
  · exact s ((packChange e).mpr p)
  · exact t ((packChange e).mpr p)
  · exact u ((packChange e).mpr p)
  · exact v ((packChange e).mpr p)
  · exact w ((packChange e).mpr p)
  · exact z ((packChange e).mpr p)
  have pe : (change e goal).Perm goal := Equiv.Perm.ofFn_comp_perm e (fun x => (x,false))
  exact bad (.inl (mms_pack_slots_perm pe p))
