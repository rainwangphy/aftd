import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsReplaceWins
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_five_double_pivot

Topic: fair_division   Node: 8cb56f4f0249

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. Experiment 80505, certificate generated with block_cuts at target (2,1,1,1) and five classes. This supplies starting pools for the five-agent question.

Each of a family of rows with arbitrary winning predicates on a finite ground set has five internally disjoint classes, each giving a win on at least one side of every cut. For any four rows a,b,c,d, possibly repeated, there exist five pairwise disjoint winning sets for a,a,b,c,d respectively.
-/

namespace MmsPivotFour
open Finset
abbrev Slot := Fin 4 × Bool
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 4 → Finset α → Prop} {C : Fin 4 → Fin 5 → Finset α}
def No (W : Fin 4 → Finset α → Prop) (L : List Slot) := ¬ mms_pack_slots W ∅ univ L

theorem cutAt (cut : mms_cut_blocks W C)
    {X Y : List Slot} (x : No W X) (y : No W Y) (i : Fin 4) (a b : ℕ)
    (L K : List Slot) (num : a + b ≤ 6)
    (p : (L ++ List.replicate a (i,false)).Perm X)
    (r : (List.replicate b (i,false) ++ K).Perm Y) : No W (L ++ K) := by
  intro s
  exact y (mms_pack_slots_perm r (mms_replace_wins cut i a b num
    (fun t => x (mms_pack_slots_perm p t)) s))

theorem pivot (cut : mms_cut_blocks W C) :
    mms_pack_slots W ∅ univ [(0,false),(0,false),(1,false),(2,false),(3,false)] := by
  by_contra h0
  change No W [(0,false),(0,false),(1,false),(2,false),(3,false)] at h0
  have h1 := cutAt cut h0 h0 0 2 2 [(1,false),(2,false),(3,false)] [(1,false),(2,false),(3,false)] (by decide) (by decide) (by decide)
  have h2 := cutAt cut h1 h1 2 2 2 [(1,false),(3,false),(1,false),(3,false)] [(1,false),(3,false),(1,false),(3,false)] (by decide) (by decide) (by decide)
  have h3 := cutAt cut h0 h2 3 1 4 [(0,false),(0,false),(1,false),(2,false)] [(1,false),(1,false),(1,false),(1,false)] (by decide) (by decide) (by decide)
  have h4 := cutAt cut h0 h3 1 1 5 [(0,false),(0,false),(2,false),(3,false)] [(0,false),(0,false),(2,false)] (by decide) (by decide) (by decide)
  have h5 := cutAt cut h0 h4 0 2 4 [(1,false),(2,false),(3,false)] [(2,false),(3,false),(2,false)] (by decide) (by decide) (by decide)
  have h6 := cutAt cut h5 h5 2 3 3 [(1,false),(3,false),(3,false)] [(1,false),(3,false),(3,false)] (by decide) (by decide) (by decide)
  have h7 := cutAt cut h0 h2 1 1 4 [(0,false),(0,false),(2,false),(3,false)] [(3,false),(3,false),(3,false),(3,false)] (by decide) (by decide) (by decide)
  have h8 := cutAt cut h0 h7 3 1 5 [(0,false),(0,false),(1,false),(2,false)] [(0,false),(0,false),(2,false)] (by decide) (by decide) (by decide)
  have h9 := cutAt cut h0 h8 0 2 4 [(1,false),(2,false),(3,false)] [(1,false),(2,false),(2,false)] (by decide) (by decide) (by decide)
  have h10 := cutAt cut h5 h9 2 3 3 [(1,false),(3,false),(3,false)] [(1,false),(3,false),(1,false)] (by decide) (by decide) (by decide)
  have h11 := cutAt cut h6 h10 3 4 2 [(1,false),(1,false)] [(1,false),(1,false),(3,false),(1,false)] (by decide) (by decide) (by decide)
  have h12 := cutAt cut h0 h11 1 1 5 [(0,false),(0,false),(2,false),(3,false)] [(3,false)] (by decide) (by decide) (by decide)
  have h13 := cutAt cut h0 h1 1 1 2 [(0,false),(0,false),(2,false),(3,false)] [(2,false),(3,false),(2,false),(3,false)] (by decide) (by decide) (by decide)
  have h14 := cutAt cut h0 h13 3 1 3 [(0,false),(0,false),(1,false),(2,false)] [(0,false),(0,false),(2,false),(2,false),(2,false)] (by decide) (by decide) (by decide)
  have h15 := cutAt cut h0 h14 0 2 4 [(1,false),(2,false),(3,false)] [(1,false),(2,false),(2,false),(2,false),(2,false)] (by decide) (by decide) (by decide)
  have h16 := cutAt cut h0 h15 2 1 5 [(0,false),(0,false),(1,false),(3,false)] [(1,false),(3,false),(1,false)] (by decide) (by decide) (by decide)
  have h17 := cutAt cut h6 h16 3 4 2 [(1,false),(1,false)] [(0,false),(0,false),(1,false),(1,false),(1,false)] (by decide) (by decide) (by decide)
  have h18 := cutAt cut h0 h17 1 1 5 [(0,false),(0,false),(2,false),(3,false)] [(0,false),(0,false)] (by decide) (by decide) (by decide)
  have h19 := cutAt cut h12 h18 0 2 4 [(2,false),(3,false),(3,false)] [(2,false),(3,false)] (by decide) (by decide) (by decide)
  have h20 := cutAt cut h1 h1 1 2 2 [(2,false),(3,false),(2,false),(3,false)] [(2,false),(3,false),(2,false),(3,false)] (by decide) (by decide) (by decide)
  have h21 := cutAt cut h0 h20 3 1 4 [(0,false),(0,false),(1,false),(2,false)] [(2,false),(2,false),(2,false),(2,false)] (by decide) (by decide) (by decide)
  have h22 := cutAt cut h0 h21 2 1 5 [(0,false),(0,false),(1,false),(3,false)] [(0,false),(0,false),(1,false)] (by decide) (by decide) (by decide)
  have h23 := cutAt cut h0 h22 0 2 4 [(1,false),(2,false),(3,false)] [(1,false),(3,false),(1,false)] (by decide) (by decide) (by decide)
  have h24 := cutAt cut h6 h23 3 4 2 [(1,false),(1,false)] [(1,false),(2,false),(1,false),(1,false)] (by decide) (by decide) (by decide)
  have h25 := cutAt cut h0 h24 1 1 5 [(0,false),(0,false),(2,false),(3,false)] [(2,false)] (by decide) (by decide) (by decide)
  have h26 := cutAt cut h9 h9 2 3 3 [(1,false),(3,false),(1,false)] [(1,false),(3,false),(1,false)] (by decide) (by decide) (by decide)
  have h27 := cutAt cut h0 h26 1 1 4 [(0,false),(0,false),(2,false),(3,false)] [(3,false),(3,false)] (by decide) (by decide) (by decide)
  have h28 := cutAt cut h27 h27 3 3 3 [(0,false),(0,false),(2,false)] [(0,false),(0,false),(2,false)] (by decide) (by decide) (by decide)
  have h29 := cutAt cut h25 h28 0 2 4 [(2,false),(3,false),(2,false)] [(2,false),(2,false)] (by decide) (by decide) (by decide)
  have h30 := cutAt cut h19 h29 2 2 4 [(3,false),(3,false),(3,false)] [(3,false)] (by decide) (by decide) (by decide)
  have h31 := cutAt cut h30 h30 3 4 2 [] [(3,false),(3,false)] (by decide) (by decide) (by decide)
  have h32 := cutAt cut h31 h31 3 2 2 [] [] (by decide) (by decide) (by decide)
  exact h32 trivial
end MmsPivotFour
open Finset

theorem mms_five_double_pivot {α ι : Type} [DecidableEq α] [Fintype α]
    {W : ι → Finset α → Prop} {C : ι → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (a b c d : ι) :
    mms_pack_slots W ∅ univ [(a,false),(a,false),(b,false),(c,false),(d,false)] := by
  let u : Fin 4 → ι := ![a,b,c,d]
  have h := MmsPivotFour.pivot (W := W ∘ u) (C := C ∘ u) (fun i => cut (u i))
  simp only [mms_pack_slots] at h ⊢
  exact h
