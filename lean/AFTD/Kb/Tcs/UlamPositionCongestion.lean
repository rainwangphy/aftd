import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_position_congestion

Topic: combinatorics   Node: 98eaf330426d

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Tests of encoding via the set of omitted positions in one or both rows. Experiments 97499, 97508, 97515 and 97516.

Two diameter-two examples on six symbols obstruct using the two omitted positions with capacity two. Among seven words, every reference member has three distinct words forced to the same omitted positions on their own side. In the second family, comparing the nine specified words with the identity permits only four position pairs even if either side may be used.
-/

namespace UCong
open UBound Finset
abbrev X := Fin 6
abbrev I := Fin 7
abbrev J := Fin 9
def first : I → X → X :=
  ![![0,1,2,3,4,5],
   ![0,5,2,3,4,1],
   ![5,0,2,3,4,1],
   ![1,2,0,4,5,3],
   ![3,4,0,1,2,5],
   ![1,2,4,0,5,3],
   ![1,2,4,5,0,3]]
def second : J → X → X :=
  ![![0,4,2,3,1,5],
   ![0,5,2,3,1,4],
   ![1,0,2,3,5,4],
   ![4,0,2,3,1,5],
   ![5,0,2,3,1,4],
   ![1,4,2,3,0,5],
   ![1,5,2,3,0,4],
   ![4,1,2,3,0,5],
   ![5,1,2,3,0,4]]

def fit (p q : X → X) (x y : X) : Bool :=
  decide (∀ i j : X, i ≠ x → i ≠ y → j ≠ x → j ≠ y → (p i < p j ↔ q i < q j))

lemma restrict {a b : Word 6} {x y : X} :
    Same a b (univ \ {x,y}) ↔ fit a.symm b.symm x y := by
  unfold fit
  rw [decide_eq_true_eq]
  constructor
  · exact fun h i j ix iy jx jy => h i (by simp [ix,iy]) j (by simp [jx,jy])
  · intro h i hi j hj
    simp at hi hj
    exact h i j hi.1 hi.2 hj.1 hj.2

lemma from_fit {a b : Word 6} (h : ∃ x y, fit a.symm b.symm x y) :
    6-2 ≤ ulam_lcs 6 a b := by
  obtain ⟨x,y,hf⟩ := h
  have le := dist_le (restrict.mpr hf)
  have sz : ({x,y} : Pool 6).card ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  rw [dist_univ] at le
  omega

lemma bij1 (i : I) : Function.Bijective (first i) := by
  have h : ∀ i x y, first i x = first i y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun _ _ => h i _ _
lemma bij2 (i : J) : Function.Bijective (second i) := by
  have h : ∀ i x y, second i x = second i y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun _ _ => h i _ _

noncomputable def A (i : I) : Word 6 := (Equiv.ofBijective (first i) (bij1 i)).symm
noncomputable def B (i : J) : Word 6 := (Equiv.ofBijective (second i) (bij2 i)).symm

def pair (x y : X) := (min x y,max x y)
def forced : I → X × X := ![(0,3),(0,2),(0,1),(2,5),(0,1),(3,5),(4,5)]
def triple (i : I) (k : Fin 3) : I :=
  if i.val < 3 then ![3,5,6] k else ![0,1,2] k
def four (p : X × X) : Prop := p.1.val ≤ 1 ∧ 4 ≤ p.2.val

end UCong
open UBound Finset UCong

theorem ulam_position_congestion :
    (∃ f : Fin 7 → Word 6, Function.Injective f ∧ Anti (univ.image f) 2 ∧
      ∀ i, ∃ g : Fin 3 → Fin 7, Function.Injective g ∧
        ∃ p, ∀ k x y, x ≠ y → Same (f (g k)) (f i) (univ \ {x,y}) →
        UCong.pair ((f (g k)).symm x) ((f (g k)).symm y) = p) ∧
    (∃ f : Fin 9 → Word 6, Function.Injective f ∧ Anti (insert 1 (univ.image f)) 2 ∧
      ∀ i x y, x ≠ y → Same (f i) 1 (univ \ {x,y}) →
        four (UCong.pair ((f i).symm x) ((f i).symm y)) ∧ four (UCong.pair x y)) := by
  constructor
  · refine ⟨UCong.A,?_,?_,?_⟩
    · intro i j eq
      have h : ∀ i j, (∀ x, first i x = first j x) → i = j := by decide +kernel
      exact h i j fun x => congrArg (fun a : Word 6 => a.symm x) eq
    · have h : ∀ i j, ∃ x y, fit (first i) (first j) x y := by decide +kernel
      intro a ha b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact from_fit (h i j)
    · intro i
      have inj : ∀ j k l, triple j k = triple j l → k = l := by decide +kernel
      have h : ∀ j k x y, x ≠ y → fit (first (triple j k)) (first j) x y →
          UCong.pair (first (triple j k) x) (first (triple j k) y) = forced j := by
        decide +kernel
      exact ⟨triple i,fun _ _ => inj i _ _,forced i,fun k x y ne a =>
        h i k x y ne (restrict.mp a)⟩
  · refine ⟨UCong.B,?_,?_,?_⟩
    · intro i j eq
      have h : ∀ i j, (∀ x, second i x = second j x) → i = j := by decide +kernel
      exact h i j fun x => congrArg (fun a : Word 6 => a.symm x) eq
    · have h : ∀ i j, ∃ x y, fit (second i) (second j) x y := by decide +kernel
      have h1 : ∀ i, ∃ x y, fit (second i) id x y := by decide +kernel
      have h2 : ∀ i, ∃ x y, fit id (second i) x y := by decide +kernel
      intro a ha b hb
      apply from_fit
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact ⟨0,1,by decide +kernel⟩
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hb
        exact h2 j
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        exact h1 i
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp hb
        exact h i j
    · have h : ∀ i x y, x ≠ y → fit (second i) id x y →
          four (UCong.pair (second i x) (second i y)) ∧ four (UCong.pair x y) := by
        unfold four
        decide +kernel
      exact fun i x y ne a => h i x y ne (restrict.mp a)
