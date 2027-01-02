import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_all_deletion_obstruction

Topic: combinatorics   Node: 74cc7cd21b10

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/all-deletions.md. The auxiliary statement is not asserted by those papers.

There exists a family F of permutations on seven labels with UBound.Anti F 4 such that for each label x there is a subfamily G of F of cardinality eight with the following property. For all a,b in G and every set s of three labels omitting x, agreement on the order of s implies agreement on the entire order after deleting x.
-/

open UBound Finset
namespace UAllDrop
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
abbrev V := Fin 7
def build (f g : V → V) (h : ∀ i, g (f i) = i) (k : ∀ i, f (g i) = i) : Word 7 :=
  ⟨f,g,h,k⟩
def seed : Fin 8 → Word 7 :=
  ![build ![1,4,2,5,3,6,0] ![6,0,2,4,1,3,5] (by decide) (by decide),
    build ![2,4,6,0,1,3,5] ![3,4,0,5,1,6,2] (by decide) (by decide),
    build ![5,6,2,3,0,1,4] ![4,5,2,3,6,0,1] (by decide) (by decide),
    build ![5,6,2,0,3,1,4] ![3,5,2,4,6,0,1] (by decide) (by decide),
    build ![5,6,0,2,3,1,4] ![2,5,3,4,6,0,1] (by decide) (by decide),
    build ![3,6,4,5,0,1,2] ![4,5,6,0,2,3,1] (by decide) (by decide),
    build ![3,6,4,0,5,1,2] ![3,5,6,0,2,4,1] (by decide) (by decide),
    build ![0,1,4,2,5,3,6] ![0,1,3,5,2,4,6] (by decide) (by decide)]
def labels : Fin 35 → V × V × V :=
  ![(0, 1, 2),(0, 1, 3),(0, 1, 4),(0, 1, 5),(0, 1, 6),(0, 2, 3),(0, 2, 4),(0, 2, 5),(0, 2, 6),(0, 3, 4),(0, 3, 5),(0, 3, 6),(0, 4, 5),(0, 4, 6),(0, 5, 6),(1, 2, 3),(1, 2, 4),(1, 2, 5),(1, 2, 6),(1, 3, 4),(1, 3, 5),(1, 3, 6),(1, 4, 5),(1, 4, 6),(1, 5, 6),(2, 3, 4),(2, 3, 5),(2, 3, 6),(2, 4, 5),(2, 4, 6),(2, 5, 6),(3, 4, 5),(3, 4, 6),(3, 5, 6),(4, 5, 6)]
def cert : V → Fin 8 → Fin 8 → Fin 35 :=
  ![![![0,8,5,14,14,11,11,15],![8,0,0,0,4,2,2,1],![5,0,0,0,2,1,1,2],![14,0,0,0,1,3,4,2],![14,4,2,1,0,3,4,2],![11,2,1,3,3,0,0,0],![11,2,1,4,4,0,0,0],![15,1,2,2,2,0,0,0]],
    ![![5,18,17,16,16,15,15,0],![0,29,3,3,1,1,1,6],![0,1,4,2,2,24,26,5],![0,2,1,1,2,24,26,14],![3,2,1,1,2,5,5,14],![1,0,0,0,0,0,0,9],![1,0,0,0,0,0,0,9],![26,0,0,0,0,0,0,15]],
    ![![11,0,15,15,15,4,0,5],![2,13,1,1,1,11,5,0],![1,5,2,2,2,12,6,0],![4,8,2,2,2,9,5,0],![4,27,2,2,2,5,9,4],![0,10,0,0,0,7,17,1],![0,16,0,0,0,8,17,1],![0,15,0,0,0,5,15,27]],
    ![![15,27,0,0,0,22,22,34],![1,16,6,6,6,0,0,2],![26,3,5,5,5,0,0,1],![26,1,14,14,14,0,0,30],![5,0,14,14,14,2,1,30],![0,3,9,9,9,4,4,0],![0,19,9,9,9,4,4,0],![0,5,15,15,15,1,2,0]],
    ![![0,1,5,5,5,17,16,0],![5,20,0,0,0,3,3,5],![6,11,0,0,0,2,2,7],![5,23,0,0,0,1,1,5],![9,7,4,4,4,1,1,10],![17,5,1,1,1,0,0,12],![17,5,1,1,1,0,0,16],![15,16,12,27,27,0,0,15]],
    ![![22,26,24,34,12,0,0,14],![0,1,2,2,2,8,8,0],![0,24,1,1,1,5,5,0],![0,24,30,30,3,14,14,0],![1,0,30,30,3,14,14,1],![4,22,0,0,0,10,11,3],![4,3,0,0,0,11,11,4],![2,1,0,0,0,15,15,2]],
    ![![16,1,0,0,0,5,5,16],![3,20,5,5,5,0,0,3],![2,9,7,7,7,0,0,2],![1,12,5,5,5,0,0,1],![1,6,10,10,10,3,3,1],![0,5,12,12,12,1,1,0],![0,5,16,16,16,1,1,0],![0,21,15,15,15,26,26,0]]]
def three (t : Fin 35) : Pool 7 := {(labels t).1,(labels t).2.1,(labels t).2.2}
def move (x : V) (w : Word 7) : Word 7 := w.trans (Equiv.addRight x)
def sectionAt (x : V) : Fam 7 := (univ.image seed).image (move x)
def allRows : Fam 7 := univ.biUnion sectionAt

lemma count : ∀ t, (three t).card = 3 := by decide +kernel
lemma seedSize : (univ.image seed).card = 8 := by decide +kernel
lemma meet : ∀ x i j, Same (seed i) (move x (seed j)) (three (cert x i j)) := by
  unfold Same
  decide +kernel
lemma separate : ∀ i j, Same (seed i) (seed j) (univ.erase 0) ∨
    ∀ s ∈ (univ.erase 0 : Pool 7).powersetCard 3, ¬ Same (seed i) (seed j) s := by
  unfold Same
  decide +kernel

lemma atMoved (x y : V) (w : Word 7) : pos (move x w) (y+x) = pos w y := by
  exact congrArg (fun z => (w.symm z).val) ((Equiv.addRight x).symm_apply_apply y)

lemma together (x : V) {a b : Word 7} {s : Pool 7} (h : Same a b s) :
    Same (move x a) (move x b) (s.image (· + x)) := by
  intro u hu v hv
  obtain ⟨u,hu0,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv0,rfl⟩ := mem_image.mp hv
  simp only [atMoved]
  exact h u hu0 v hv0

lemma back (x : V) {a b : Word 7} {s : Pool 7} (h : Same (move x a) (move x b) s) :
    Same a b (s.image (· - x)) := by
  intro u hu v hv
  obtain ⟨u,hu0,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv0,rfl⟩ := mem_image.mp hv
  have eq (w : Word 7) (u : V) : pos (move x w) u = pos w (u-x) := by
    simpa only [sub_add_cancel] using atMoved x (u-x) w
  simpa only [eq] using h u hu0 v hv0

lemma memRows {w : Word 7} {x : V} (h : w ∈ sectionAt x) :
    ∃ i, move x (seed i) = w := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  exact ⟨i,rfl⟩

lemma joint : Anti allRows 4 := by
  intro a ha b hb
  obtain ⟨x,_,h⟩ := mem_biUnion.mp ha
  obtain ⟨y,_,k⟩ := mem_biUnion.mp hb
  obtain ⟨i,rfl⟩ := memRows h
  obtain ⟨j,rfl⟩ := memRows k
  let s := three (cert (y-x) i j)
  have hm : Same (move x (seed i)) (move x (move (y-x) (seed j))) (s.image (· + x)) :=
    together x (meet _ _ _)
  have idn : move x (move (y-x) (seed j)) = move y (seed j) := by
    apply Equiv.ext
    intro z
    change seed j z + (y-x) + x = seed j z + y
    rw [add_assoc,sub_add_cancel]
  rw [idn] at hm
  unfold ulam_lcs
  refine le_trans (show 7 - 4 ≤ (s.image (· + x)).card from ?_) ?_
  · rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    exact (count _).ge
  · exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,hm⟩)

lemma block (x : V) (a : Word 7) (ha : a ∈ sectionAt x) (b : Word 7) (hb : b ∈ sectionAt x)
    (s : Pool 7) (hs : s.card = 3) (hx : x ∉ s) (hab : Same a b s) :
    Same a b (univ.erase x) := by
  obtain ⟨i,rfl⟩ := memRows ha
  obtain ⟨j,rfl⟩ := memRows hb
  rcases separate i j with h | h
  · apply (together x h).mono
    intro z hz
    have zx := (mem_erase.mp hz).1
    exact mem_image.mpr ⟨z-x,mem_erase.mpr ⟨sub_ne_zero.mpr zx,mem_univ _⟩,sub_add_cancel _ _⟩
  apply False.elim
  refine h _ ?_ (back x hab)
  apply mem_powersetCard.mpr
  constructor
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (fun e => hx (e ▸ hw)),mem_univ _⟩
  · rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h),hs]

lemma eight (x : V) : (sectionAt x).card = 8 := by
  have hin : Function.Injective (move x) := by
    intro a b he
    apply Equiv.ext
    intro i
    exact (Equiv.addRight x).injective (congrArg (fun f : Word 7 => f i) he)
  unfold sectionAt
  rw [card_image_of_injective _ hin, seedSize]

end UAllDrop

theorem ulam_all_deletion_obstruction :
    ∃ F : Fam 7, Anti F 4 ∧ ∀ x : Fin 7, ∃ G ⊆ F, G.card = 8 ∧
      ∀ a ∈ G, ∀ b ∈ G, ∀ s : Pool 7, s.card = 3 → x ∉ s → Same a b s →
        Same a b (univ.erase x) := by
  refine ⟨UAllDrop.allRows,UAllDrop.joint,?_⟩
  intro x
  refine ⟨UAllDrop.sectionAt x,?_,UAllDrop.eight x,UAllDrop.block x⟩
  exact fun w hw => mem_biUnion.mpr ⟨x,mem_univ _,hw⟩
