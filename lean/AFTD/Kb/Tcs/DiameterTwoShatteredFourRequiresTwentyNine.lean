import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphShatteredByThreeColorings
import AFTD.Kb.Tcs.Bit

/-!
# diameter_two_shattered_four_requires_twenty_nine

Topic: combinatorics   Node: 2fc62ece45dc

Provenance: helper lemma. OP-4125, arXiv:2612.30951, Section 5, paragraph 4. Finite obstruction for op_4125_diameter_two_shattered_set_log_lower_bound. Experiments 73340 and 73342.

Every finite simple graph of extended diameter at most two in which the proper three-colorings shatter at least four vertices has at least 29 vertices. In particular, an upper construction on 3^(k−1) vertices for every k cannot work at k=4.
-/

namespace FourProfiles
open SimpleGraph
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

abbrev Mask := Fin 8
def accepts (a : Mask) (x : Fin 3) : Prop := a.val.testBit x.val = true
def fixed (a : Mask) : ℕ := if a.val=1 ∨ a.val=2 ∨ a.val=4 then a.val else 0
def combine (a b : Mask) : Mask := Fin.ofNat 8 (7 ^^^ (fixed a ||| fixed b))

lemma rule : ∀ (a b : Mask) (x y z : Fin 3), accepts a x → accepts b y →
    x ≠ z → y ≠ z → accepts (combine a b) z := by
  unfold accepts
  decide +kernel

lemma unique : ∀ (a b : Mask) (x y : Fin 3), accepts a x → accepts b y →
    fixed a = fixed b → fixed a ≠ 0 → x=y := by
  unfold accepts
  decide +kernel

lemma separate : ∀ (a b : Mask) (x : Fin 3), accepts a x → accepts b x →
    a.val &&& b.val ≠ 0 := by
  unfold accepts
  decide +kernel

/-- One representative of each equality pattern of four colors drawn from three. -/
def sample : Fin 14 → Fin 4 → Fin 3 := ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 1],
  ![0, 0, 1, 0],
  ![0, 0, 1, 1],
  ![0, 0, 1, 2],
  ![0, 1, 0, 0],
  ![0, 1, 0, 1],
  ![0, 1, 0, 2],
  ![0, 1, 1, 0],
  ![0, 1, 1, 1],
  ![0, 1, 1, 2],
  ![0, 1, 2, 0],
  ![0, 1, 2, 1],
  ![0, 1, 2, 2]]

/-- Each column uses three bits, one bit for each possible color of the vertex. -/
def packed : Fin 29 → ℕ := ![628292358729, 1256584712777, 2510712775817, 2349641286737, 2513169444278, 1259043768630, 633198496054, 1428719610278, 929528424870, 1736984173350, 1882425219958, 1738562419630, 3136562832566, 931109745326, 3769744565430, 1429928751790, 2866045961622, 787279991638, 2393893607135, 3735327163798, 1336436937558, 2553825564383, 3752501931158, 3071600422038, 1797899808479, 2047193004974, 1801300106102, 2557212028214, 2395364551990]
def row (i : Fin 29) (j : Fin 14) : Mask := Fin.ofNat 8 (packed i >>> (3*j.val))
def l : Fin 29 → Fin 29 := ![0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 2, 3, 1, 3, 0, 3, 1, 2, 6, 0, 2, 5, 0, 1, 4, 3, 2, 1, 0]
def r : Fin 29 → Fin 29 := ![0, 0, 0, 0, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 11, 13, 15]

lemma initial : ∀ (i : Fin 29) (h : i.val < 4) (j : Fin 14),
    accepts (row i j) (sample j ⟨i.val,h⟩) := by
  unfold accepts
  decide +kernel

lemma branches : ∀ i : Fin 29, 4 ≤ i.val →
    l i < i ∧ r i < i ∧
    (∃ j, fixed (row (l i) j) = fixed (row (r i) j) ∧ fixed (row (l i) j) ≠ 0) ∧
    ∀ j, row i j = combine (row (l i) j) (row (r i) j) := by
  decide +kernel

lemma different : ∀ i k : Fin 29, i ≠ k → ∃ j, (row i j).val &&& (row k j).val = 0 := by
  decide +kernel

variable {V : Type} {G : SimpleGraph V}
def matchesRow (C : Fin 14 → G.Coloring (Fin 3)) (i : Fin 29) (v : V) :=
  ∀ j, accepts (row i j) (C j v)

lemma distinct {C : Fin 14 → G.Coloring (Fin 3)} {i k : Fin 29} {x y : V}
    (hx : matchesRow C i x) (hy : matchesRow C k y) (h : i ≠ k) : x ≠ y := by
  obtain ⟨j,hj⟩ := different i k h
  rintro rfl
  exact separate _ _ _ (hx j) (hy j) hj

lemma lr : ∀ i : Fin 29, 4 ≤ i.val → l i ≠ r i := by decide +kernel

lemma realize (diam : G.ediam ≤ 2) (C : Fin 14 → G.Coloring (Fin 3)) (x : Fin 4 → V)
    (hx : ∀ j i, C j (x i) = sample j i) (i : Fin 29) :
    ∃ v : V, matchesRow C i v := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases small : i.val < 4
    · refine ⟨x ⟨i.val,small⟩, fun j => ?_⟩
      rw [hx]
      exact initial i small j
    have big : 4 ≤ i.val := by omega
    obtain ⟨hl,hr,⟨j,eq,nz⟩,he⟩ := branches i big
    obtain ⟨a,ha⟩ := ih (l i) hl
    obtain ⟨b,hb⟩ := ih (r i) hr
    have ne := distinct ha hb (lr i big)
    have na : ¬G.Adj a b := fun hab =>
      (C j).valid hab (unique _ _ _ _ (ha j) (hb j) eq nz)
    have nn : (G.commonNeighbors a b).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro empty
      exact (not_lt_of_ge (G.edist_le_ediam.trans diam)) (two_lt_edist_iff.mpr ⟨ne,na,empty⟩)
    obtain ⟨v,hv⟩ := nn
    rw [mem_commonNeighbors] at hv
    refine ⟨v,fun t => ?_⟩
    rw [he]
    exact rule _ _ _ _ _ (ha t) (hb t) ((C t).valid hv.1) ((C t).valid hv.2)

end FourProfiles

open FourProfiles in
theorem diameter_two_shattered_four_requires_twenty_nine {V : Type} [Fintype V]
    (G : SimpleGraph V) (hd : G.ediam ≤ 2) (X : Set V)
    (hx : simple_graph_shattered_by_three_colorings G X) (hX : 4 ≤ X.ncard) :
    29 ≤ Fintype.card V := by
  classical
  have h : Fintype.card (Fin 4) ≤ Fintype.card X := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq];exact hX
  let x : Fin 4 ↪ X := Classical.choice (Function.Embedding.nonempty_of_card_le h)
  let b (j : Fin 14) := Function.extend x (sample j) (fun _ => (0 : Fin 3))
  choose C hC using fun j => hx (b j)
  have hcol (j : Fin 14) (i : Fin 4) : C j (x i).val = sample j i := by
    rw [hC]
    exact x.injective.extend_apply _ _ _
  choose w hw using realize hd C (fun i => (x i).val) hcol
  have hi : Function.Injective w := fun i j e => by_contra fun ne =>
    distinct (hw i) (hw j) ne e
  simpa using Fintype.card_le_of_injective w hi
