import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_fixed_pair_obstruction

Topic: combinatorics   Node: f68699fd7c0c

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/three-marks.md. The auxiliary statement is not asserted by those papers.

There exists a family A of 17 permutations on Fin 5 with UBound.Anti A 2 such that for every two labels x<y and every subfamily G of A, if every two words in G (including equal words) agree on the order of some set {x,y,z} with z distinct from both x and y, then G has at most twelve words.
-/

open UBound Finset
namespace UMarkLoss
set_option maxRecDepth 4000
set_option maxHeartbeats 670000
abbrev V := Fin 5
def build (f g : V → V) (h : ∀ i, g (f i) = i) (k : ∀ i, f (g i) = i) : Word 5 :=
  ⟨f,g,h,k⟩
def row : Fin 17 → Word 5 :=
  ![
    build ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),
    build ![0,1,2,4,3] ![0,1,2,4,3] (by decide) (by decide),
    build ![0,1,3,2,4] ![0,1,3,2,4] (by decide) (by decide),
    build ![0,1,4,2,3] ![0,1,3,4,2] (by decide) (by decide),
    build ![0,1,4,3,2] ![0,1,4,3,2] (by decide) (by decide),
    build ![0,2,1,4,3] ![0,2,1,4,3] (by decide) (by decide),
    build ![0,2,4,1,3] ![0,3,1,4,2] (by decide) (by decide),
    build ![0,2,4,3,1] ![0,4,1,3,2] (by decide) (by decide),
    build ![0,4,1,2,3] ![0,2,3,4,1] (by decide) (by decide),
    build ![1,0,2,4,3] ![1,0,2,4,3] (by decide) (by decide),
    build ![1,2,0,4,3] ![2,0,1,4,3] (by decide) (by decide),
    build ![1,2,4,0,3] ![3,0,1,4,2] (by decide) (by decide),
    build ![1,2,4,3,0] ![4,0,1,3,2] (by decide) (by decide),
    build ![2,0,1,4,3] ![1,2,0,4,3] (by decide) (by decide),
    build ![2,0,4,1,3] ![1,3,0,4,2] (by decide) (by decide),
    build ![2,4,0,1,3] ![2,3,0,4,1] (by decide) (by decide),
    build ![4,0,1,2,3] ![1,2,3,4,0] (by decide) (by decide)]
def arr : Fin 10 → V × V × V :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]
def cert : Fin 17 → Fin 17 → Fin 10 :=
  ![
    ![0,0,0,0,0,1,1,3,0,3,6,6,6,1,1,1,0],
    ![0,0,0,0,0,1,1,3,0,3,5,6,6,1,1,1,0],
    ![0,0,0,0,0,1,1,4,0,4,7,7,7,1,1,1,0],
    ![0,0,0,0,0,1,1,3,0,3,5,6,6,1,1,1,0],
    ![0,0,0,0,0,1,1,5,0,5,5,8,8,1,1,1,0],
    ![1,1,1,1,1,0,0,0,1,3,5,8,8,1,1,1,1],
    ![1,1,1,1,1,0,0,0,1,3,5,9,9,1,1,1,1],
    ![3,3,4,3,5,0,0,0,2,3,5,9,9,5,2,7,3],
    ![0,0,0,0,0,1,1,2,0,3,5,6,6,1,1,1,0],
    ![3,3,4,3,5,3,3,3,3,0,1,1,6,5,5,9,3],
    ![6,5,7,5,5,5,5,5,5,1,0,0,0,3,3,3,6],
    ![6,6,7,6,8,8,9,9,6,1,0,0,0,3,3,3,5],
    ![6,6,7,6,8,8,9,9,6,6,0,0,0,8,9,4,6],
    ![1,1,1,1,1,1,1,5,1,5,3,3,8,0,0,0,1],
    ![1,1,1,1,1,1,1,2,1,5,3,3,9,0,0,0,1],
    ![1,1,1,1,1,1,1,7,1,9,3,3,4,0,0,0,1],
    ![0,0,0,0,0,1,1,3,0,3,6,5,6,1,1,1,0]]
def marks : Fin 10 → V × V :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def pairs : Fin 10 → Fin 5 → Fin 17 × Fin 17 :=
  ![
    ![(12,0),(13,11),(14,10),(15,9),(16,7)],
    ![(0,11),(4,9),(12,3),(13,2),(14,1)],
    ![(9,2),(11,0),(14,12),(15,7),(16,10)],
    ![(0,8),(12,3),(13,11),(14,2),(15,1)],
    ![(10,7),(11,6),(12,4),(13,2),(14,1)],
    ![(11,6),(12,2),(14,10),(15,9),(16,7)],
    ![(11,8),(12,7),(13,6),(14,2),(15,1)],
    ![(4,12),(13,8),(14,3),(15,0),(16,2)],
    ![(0,14),(3,1),(12,8),(13,4),(15,2)],
    ![(0,1),(2,14),(12,8),(15,3),(16,13)]]

def F : Fam 5 := univ.image row
lemma size : F.card = 17 := by decide +kernel
lemma one : Function.Injective row := by
  have h : Set.InjOn row (↑(univ : Finset (Fin 17))) := card_image_iff.mp (by
    rw [show (univ.image row).card = 17 from size]
    simp)
  exact fun i j e => h (mem_univ i) (mem_univ j) e
def trio (t : Fin 10) : Pool 5 := {(arr t).1, (arr t).2.1, (arr t).2.2}
lemma count : ∀ t, (trio t).card = 3 := by decide
lemma meet : ∀ i j, Same (row i) (row j) (trio (cert i j)) := by
  unfold Same
  decide +kernel
lemma shared : Anti F 2 := by
  intro a af b bf
  obtain ⟨i,_,rfl⟩ := mem_image.mp af
  obtain ⟨j,_,rfl⟩ := mem_image.mp bf
  unfold ulam_lcs
  refine le_trans (show 5 - 2 ≤ (trio (cert i j)).card by rw [count]) ?_
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,meet i j⟩)

lemma listed : ∀ x y : V, x < y → ∃ t, marks t = (x,y) := by decide
def pick (t : Fin 10) (i : V) (b : Bool) : Fin 17 :=
  if b then (pairs t i).1 else (pairs t i).2

lemma disj : ∀ t i j b d, pick t i b = pick t j d → i = j := by decide +kernel
lemma bad : ∀ t i z, z ≠ (marks t).1 → z ≠ (marks t).2 →
    ¬ Same (row (pick t i true)) (row (pick t i false)) {(marks t).1,(marks t).2,z} := by
  unfold Same
  decide +kernel

end UMarkLoss
open UMarkLoss

theorem ulam_fixed_pair_obstruction :
    ∃ A : Fam 5, A.card = 17 ∧ Anti A 2 ∧ ∀ x y : Fin 5, x < y → ∀ G ⊆ A,
      (∀ a ∈ G, ∀ b ∈ G, ∃ z, z ≠ x ∧ z ≠ y ∧ Same a b {x,y,z}) → G.card ≤ 12 := by
  refine ⟨UMarkLoss.F, size, shared, fun x y hxy G hG hSame => ?_⟩
  obtain ⟨t, ht⟩ := listed x y hxy
  have hx : (marks t).1 = x := by rw [ht]
  have hy : (marks t).2 = y := by rw [ht]
  let choice (i : V) : Bool := if row (pick t i true) ∈ G then false else true
  let f (i : V) : Word 5 := row (pick t i (choice i))
  have hf_not_G : ∀ i : V, f i ∉ G := by
    intro i
    dsimp [f, choice]
    split_ifs with h1
    · intro h2
      obtain ⟨z, hzx, hzy, hsame⟩ := hSame (row (pick t i true)) h1 (row (pick t i false)) h2
      have hz1 : z ≠ (marks t).1 := by rw [hx]; exact hzx
      have hz2 : z ≠ (marks t).2 := by rw [hy]; exact hzy
      have hbad := bad t i z hz1 hz2
      rw [hx, hy] at hbad
      exact hbad hsame
    · exact h1
  have hf_in_F : ∀ i : V, f i ∈ UMarkLoss.F := by
    intro i
    dsimp [f, UMarkLoss.F]
    exact mem_image.mpr ⟨pick t i (choice i), mem_univ _, rfl⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hrow : pick t i (choice i) = pick t j (choice j) := one hij
    exact disj t i j (choice i) (choice j) hrow
  have h_img_sub : univ.image f ⊆ UMarkLoss.F \ G := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact mem_sdiff.mpr ⟨hf_in_F i, hf_not_G i⟩
  have h_card_le : (univ.image f).card ≤ (UMarkLoss.F \ G).card := card_le_card h_img_sub
  rw [card_image_of_injective univ hf_inj, card_univ, Fintype.card_fin] at h_card_le
  rw [card_sdiff_of_subset hG, size] at h_card_le
  have hG_le_F : G.card ≤ UMarkLoss.F.card := card_le_card hG
  rw [size] at hG_le_F
  omega
