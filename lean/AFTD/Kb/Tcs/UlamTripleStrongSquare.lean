import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeKernelGap
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_triple_strong_square

Topic: combinatorics   Node: 36c7950994e0

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. A second obstruction beyond ulam_three_kernel_gap at t=3. Experiments 97692, 97693 and 97696. This is a construction for pairs of permutations and leaves the conjecture on single permutations open.

For n≥5 the strong square of the graph joining distinct permutations with no common ordered triple has an independent set of size at least 101(n!)²/3600. Thus it beats the square of the cylinder size by at least one percent. For every two distinct pairs a coordinate must have different words sharing an ordered triple.
-/

namespace UFive
open UBound Finset
abbrev X := Fin 5
abbrev Raw := X → X
abbrev W := Word 5
def deck : Finset (List X) := (List.finRange 5).permutations'.toFinset
def read (l : List X) : Raw := fun x => l[x.val]?.getD 0
def vol (s : Raw → Bool) : ℕ := (deck.filter fun l => s (read l)).card
def asList (p : W) : List X := List.ofFn p
lemma recover (p : W) : read (asList p) = p.toFun := by
  funext x
  fin_cases x <;> rfl

lemma permSize : Fintype.card W = 120 := by
  rw [Fintype.card_perm,Fintype.card_fin]
  rfl

lemma listInj : Function.Injective asList := by
  intro a b e
  have g := congrArg read e
  rw [recover,recover] at g
  exact Equiv.ext (congrFun g)

lemma cards (s : Raw → Bool) : (univ.filter fun g : W => s g).card = vol s := by
  have sub : univ.image asList ⊆ deck := by
    apply image_subset_iff.mpr
    intro p _
    rw [deck,List.mem_toFinset,List.mem_permutations',asList,List.ofFn_eq_map]
    exact Equiv.Perm.map_finRange_perm p
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ listInj,card_univ,permSize]
    exact (List.toFinset_card_le _).trans (by decide +kernel))
  rw [vol,← eq,filter_image,card_image_of_injective _ listInj]
  congr 1
  apply filter_congr
  intro p _
  rw [recover]
  rfl

variable {ι : Type} [Fintype ι]
def label (p : ι → W) (g : W) (a : ι) : Raw := fun i => (p a).symm (g i)
def cell (p : ι → W) (g : W) (s : Raw → Bool) := univ.filter fun a => s (label p g a)

lemma mass (p : ι → W) (s : Raw → Bool) :
    (∑ g : W, (cell p g s).card) = Fintype.card ι * vol s := by
  have freq (a : ι) : (univ.filter fun g : W => s (label p g a)).card = vol s := by
    rw [← cards]
    let e : W ≃ W := ⟨fun g => g.trans (p a).symm,fun g => g.trans (p a),
      fun g => by ext; simp,fun g => by ext; simp⟩
    exact card_equiv e (fun g => by simp only [mem_filter,mem_univ,true_and]; rfl)
  simp only [cell,card_filter]
  rw [sum_comm]
  simp_rw [← card_filter,freq]
  simp

lemma pick {m : ℕ} (p : ι → W) (s : Fin m → Raw → Bool) (w : Fin m → ℕ) :
    ∃ g : W, Fintype.card ι * (∑ i, w i * vol (s i)) ≤
      120 * ∑ i, w i * (cell p g (s i)).card := by
  let h (g : W) := ∑ i, w i * (cell p g (s i)).card
  obtain ⟨g,_,high⟩ := exists_max_image univ h univ_nonempty
  refine ⟨g,?_⟩
  calc
    _ = ∑ g, h g := by
      unfold h
      rw [sum_comm (s:= (univ : Finset W))]
      simp_rw [← mul_sum,mass]
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    _ ≤ ∑ _k : W, h g := sum_le_sum high
    _ = 120 * h g := by simp [permSize]

end UFive

namespace UFive.UDoubleCut
open UBound Finset
abbrev Idx := Fin 17
abbrev Bit := Fin 4
def val (i : Bit) : X := i.castSucc
def left : Idx → ℕ := ![1,2,3,4,4,5,5,5,6,6,9,10,12,12,13,13,14]
def right : Idx → ℕ := ![1,9,12,5,13,8,12,13,9,11,1,9,5,13,8,10,9]

def matchCut (k : ℕ) (p : Raw) : Bool :=
  decide (∀ i : Bit, k.testBit i.val = decide (p (val i) < p 4))

def linked (s t : ℕ) : Bool :=
  decide ((∃ i : Bit, s.testBit i.val ≠ t.testBit i.val) ∧
    (∃ i : Bit, s.testBit i.val = true ∧ t.testBit i.val = true) ∧
    (∃ i : Bit, s.testBit i.val = false ∧ t.testBit i.val = false))

lemma cert : ∀ i j : Idx, i ≠ j →
    linked (left i) (left j) = true ∨ linked (right i) (right j) = true := by
  decide +kernel

lemma mass17 : (∑ i : Idx, vol (matchCut (right i)) * vol (matchCut (left i))) = 404 := by
  decide +kernel

variable {n : ℕ} {p : Word n → W}
def Good (p : Word n → W) := ∀ (a b : Word n) (x y z : X),
    ((p a).symm x < (p a).symm y ∧ (p a).symm y < (p a).symm z) →
    ((p b).symm x < (p b).symm y ∧ (p b).symm y < (p b).symm z) →
    3 ≤ ulam_lcs n a b

def conn (a b : Word n) := a ≠ b ∧ 3 ≤ ulam_lcs n a b

lemma share {g : W} {s t : ℕ} {a b : Word n}
    (hp : Good p)
    (a1 : a ∈ cell p g (matchCut s)) (b1 : b ∈ cell p g (matchCut t))
    (hit : ∃ i : Bit, s.testBit i.val = true ∧ t.testBit i.val = true)
    (miss : ∃ i : Bit, s.testBit i.val = false ∧ t.testBit i.val = false) :
    3 ≤ ulam_lcs n a b := by
  obtain ⟨i,h,k⟩ := hit
  obtain ⟨j,u,v⟩ := miss
  have step (c : Word n) (r : ℕ) (hc : c ∈ cell p g (matchCut r))
      (one : r.testBit i.val = true) (two : r.testBit j.val = false) :
      (p c).symm (g (val i)) < (p c).symm (g 4) ∧
      (p c).symm (g 4) < (p c).symm (g (val j)) := by
    have eq : ∀ l : Bit, r.testBit l.val = decide (label p g c (val l) < label p g c 4) :=
      of_decide_eq_true (mem_filter.mp hc).2
    rw [eq] at one two
    have ne : (p c).symm (g 4) ≠ (p c).symm (g (val j)) :=
      (p c).symm.injective.ne (g.injective.ne (by fin_cases j <;> decide))
    exact ⟨of_decide_eq_true one,lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false two)) ne⟩
  exact hp _ _ _ _ _ (step a s a1 h u) (step b t b1 k v)

lemma cross {g : W} {s t : ℕ} {a b : Word n}
    (hp : Good p)
    (a1 : a ∈ cell p g (matchCut s)) (b1 : b ∈ cell p g (matchCut t))
    (diff : linked s t) : conn a b := by
  obtain ⟨⟨i,ne⟩,hit,miss⟩ := of_decide_eq_true diff
  refine ⟨?_,share hp a1 b1 hit miss⟩
  rintro rfl
  exact ne ((of_decide_eq_true (mem_filter.mp a1).2 i).trans
    (of_decide_eq_true (mem_filter.mp b1).2 i).symm)

lemma within {g : W} {s : ℕ} {a b : Word n}
    (hp : Good p) (a1 : a ∈ cell p g (matchCut s)) (b1 : b ∈ cell p g (matchCut s))
    (valid : (∃ i : Bit, s.testBit i.val = true) ∧ (∃ i : Bit, s.testBit i.val = false)) :
    3 ≤ ulam_lcs n a b := by
  obtain ⟨⟨i,h⟩,⟨j,u⟩⟩ := valid
  exact share hp a1 b1 ⟨i,h,h⟩ ⟨j,u,u⟩

def box (p : Word n → W) (g h : W) (i : Idx) :=
  cell p g (matchCut (left i)) ×ˢ cell p h (matchCut (right i))

def family (p : Word n → W) (g h : W) := univ.biUnion (box p g h)

lemma separate (hp : Good p) (g h : W) {i j : Idx} {a b : Word n × Word n}
    (ha : a ∈ box p g h i) (hb : b ∈ box p g h j) (ne : i ≠ j) :
    conn a.1 b.1 ∨ conn a.2 b.2 := by
  obtain ⟨a1,a2⟩ := mem_product.mp ha
  obtain ⟨b1,b2⟩ := mem_product.mp hb
  exact (cert _ _ ne).imp (cross hp a1 b1) (cross hp a2 b2)

lemma family_size (hp : Good p) (g h : W) : (family p g h).card =
    ∑ i, (cell p g (matchCut (left i))).card * (cell p h (matchCut (right i))).card := by
  have disj : (↑(univ : Finset Idx) : Set Idx).PairwiseDisjoint (box p g h) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a ai aj
    rcases separate hp g h ai aj ne with hh|hh <;> exact hh.1 rfl
  rw [family,card_biUnion disj]
  simp only [box,card_product]

lemma big (hp : Good p) :
    ∃ g h : W, 101 * n.factorial ^ 2 ≤ 3600 * (family p g h).card := by
  obtain ⟨g,hg⟩ := pick p (fun i => matchCut (left i)) (fun i => vol (matchCut (right i)))
  obtain ⟨h,hh⟩ := pick p (fun i => matchCut (right i))
    (fun i => (cell p g (matchCut (left i))).card)
  rw [mass17] at hg
  simp only [Word,Fintype.card_perm,Fintype.card_fin] at hg hh
  have aux := Nat.mul_le_mul_left n.factorial hg
  have e : (∑ i, vol (matchCut (right i)) * (cell p g (matchCut (left i))).card) =
      ∑ i, (cell p g (matchCut (left i))).card * vol (matchCut (right i)) :=
    sum_congr rfl (fun i _ => mul_comm _ _)
  rw [e,mul_left_comm n.factorial 120] at aux
  have bound := aux.trans (Nat.mul_le_mul_left _ hh)
  refine ⟨g,h,?_⟩
  rw [family_size hp]
  rw [← mul_assoc,← mul_assoc] at bound
  nlinarith

end UFive.UDoubleCut

open UBound Finset

theorem ulam_triple_strong_square (n : ℕ) (hn : 5 ≤ n) :
    ∃ S : Finset (Word n × Word n), 101 * n.factorial ^ 2 ≤ 3600 * S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        (a.1 ≠ b.1 ∧ 3 ≤ ulam_lcs n a.1 b.1) ∨
        (a.2 ≠ b.2 ∧ 3 ≤ ulam_lcs n a.2 b.2) := by
  obtain ⟨p,hm⟩ := UTheta.five n hn
  have hp : UFive.UDoubleCut.Good p := hm
  obtain ⟨g,h,sz⟩ := UFive.UDoubleCut.big hp
  refine ⟨UFive.UDoubleCut.family p g h,sz,?_⟩
  intro a ha b hb ne
  obtain ⟨i,_,ai⟩ := mem_biUnion.mp ha
  obtain ⟨j,_,bj⟩ := mem_biUnion.mp hb
  by_cases ij : i = j
  · subst j
    obtain ⟨a1,a2⟩ := mem_product.mp ai
    obtain ⟨b1,b2⟩ := mem_product.mp bj
    by_cases e : a.1 = b.1
    · have ok : ∀ k, (∃ i : UFive.UDoubleCut.Bit, (UFive.UDoubleCut.right k).testBit i.val = true) ∧
          (∃ i : UFive.UDoubleCut.Bit, (UFive.UDoubleCut.right k).testBit i.val = false) := by decide +kernel
      exact Or.inr ⟨fun f => ne (Prod.ext e f),UFive.UDoubleCut.within hp a2 b2 (ok i)⟩
    · have ok : ∀ k, (∃ i : UFive.UDoubleCut.Bit, (UFive.UDoubleCut.left k).testBit i.val = true) ∧
          (∃ i : UFive.UDoubleCut.Bit, (UFive.UDoubleCut.left k).testBit i.val = false) := by decide +kernel
      exact Or.inl ⟨e,UFive.UDoubleCut.within hp a1 b1 (ok i)⟩
  exact UFive.UDoubleCut.separate hp g h ai bj ij
