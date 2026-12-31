import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_transposition_rigid_ball

Topic: combinatorics   Node: 57ed7dcb2922

Provenance: helper lemma. IN-3717, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Failed route to ulam_relabeling_anticode via compression by a single transposition of labels. Experiments 97247–97250.

The radius-one ball about the identity on six letters is a maximal family of diameter at most two and has size 26. For every transposition of labels its image differs from the original ball. In the union of the ball and its image, every diameter-two-or-less family of at least 26 rows is the ball or its whole image.
-/

namespace UFlip
open Finset UBound

lemma rotate (L R : Fin 26 → Word 6) (k : ℕ) (hk : 0 < k) (top : k ≤ 26)
    (tail : ∀ i : Fin 26, k ≤ i.val → L i = R i) (G : Fam 6)
    (sub : G ⊆ (univ.image L ∪ univ.image R)) (big : 26 ≤ G.card)
    (diag : ∀ i : Fin 26, i.val < k → L i ∈ G → R i ∉ G)
    (step : ∀ i j : Fin 26, i.val < k → j.val = (i.val + 1) % k →
      L i ∈ G → R j ∉ G) : G = univ.image L ∨ G = univ.image R := by
  classical
  let Y (i : Fin 26) := if L i ∈ G then L i else R i
  have cover : G ⊆ univ.image Y := by
    intro w hw
    rcases mem_union.mp (sub hw) with hl | hr
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hl
      exact mem_image.mpr ⟨i, mem_univ _, show Y i = L i from if_pos hw⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
      by_cases hi : i.val < k
      · have no : L i ∉ G := fun h => diag i hi h hw
        exact if_neg no
      · simp [Y, tail i (le_of_not_gt hi)]
  have cap : (univ.image Y).card ≤ 26 := by
    calc
      _ ≤ (univ : Finset (Fin 26)).card := card_image_le
      _ = 26 := by rw [card_univ, Fintype.card_fin]
  have full := eq_of_subset_of_card_le cover (cap.trans big)
  have chosen (i : Fin 26) : Y i ∈ G := by
    rw [full]
    exact mem_image_of_mem Y (mem_univ i)
  have advance (i j : Fin 26) (hi : i.val < k) (hj : j.val = (i.val + 1) % k)
      (left : L i ∈ G) : L j ∈ G := by
    by_contra no
    have h := chosen j
    rw [show Y j = R j from if_neg no] at h
    exact step i j hi hj left h
  by_cases seed : ∃ i : Fin 26, i.val < k ∧ L i ∈ G
  · obtain ⟨i, hi, hit⟩ := seed
    have walk (n : ℕ) : ∀ j : Fin 26, j.val = (i.val + n) % k → L j ∈ G := by
      induction n with
      | zero =>
        intro j hj
        have e : j = i := Fin.ext (by simpa [Nat.mod_eq_of_lt hi] using hj)
        rw [e]
        exact hit
      | succ n ih =>
        intro j hj
        let y : Fin 26 := ⟨(i.val + n) % k, lt_of_lt_of_le (Nat.mod_lt _ hk) top⟩
        refine advance y j (Nat.mod_lt _ hk) ?_ (ih y rfl)
        change j.val = ((i.val + n) % k + 1) % k
        rw [Nat.mod_add_mod, Nat.add_assoc]
        exact hj
    have same : Y = L := by
      funext j
      by_cases hj : j.val < k
      · have hit' : L j ∈ G := by
          apply walk (k - i.val + j.val) j
          rw [show i.val + (k - i.val + j.val) = j.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        exact if_pos hit'
      · simp [Y, tail j (le_of_not_gt hj)]
    left
    rw [full, same]
  · have same : Y = R := by
      funext i
      by_cases hi : i.val < k
      · have no : L i ∉ G := fun h => seed ⟨i, hi, h⟩
        exact if_neg no
      · simp [Y, tail i (le_of_not_gt hi)]
    right
    rw [full, same]

end UFlip

namespace UFlip
open Finset UBound
abbrev Idx := Fin 26
abbrev S := Fin 15
abbrev X := Fin 6
abbrev P := X → X

-- Inverse permutations of the 26 rows, followed by the transpositions in lexicographic order.
private def position : Idx → P :=
  ![![0,1,2,3,4,5],
   ![1,0,2,3,4,5],
   ![2,0,1,3,4,5],
   ![3,0,1,2,4,5],
   ![4,0,1,2,3,5],
   ![5,0,1,2,3,4],
   ![0,2,1,3,4,5],
   ![0,3,1,2,4,5],
   ![0,4,1,2,3,5],
   ![0,5,1,2,3,4],
   ![1,2,0,3,4,5],
   ![0,1,3,2,4,5],
   ![0,1,4,2,3,5],
   ![0,1,5,2,3,4],
   ![1,2,3,0,4,5],
   ![0,2,3,1,4,5],
   ![0,1,2,4,3,5],
   ![0,1,2,5,3,4],
   ![1,2,3,4,0,5],
   ![0,2,3,4,1,5],
   ![0,1,3,4,2,5],
   ![0,1,2,3,5,4],
   ![1,2,3,4,5,0],
   ![0,2,3,4,5,1],
   ![0,1,3,4,5,2],
   ![0,1,2,4,5,3]]
private def a : S → X :=
  ![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
private def b : S → X :=
  ![1,2,3,4,5,2,3,4,5,3,4,5,4,5,5]
private def k : S → ℕ :=
  ![16,22,22,22,22,16,22,22,22,16,22,22,16,22,16]
-- List the two copies along their alternating cycle, then list the common rows.
private def leftCode : S → Idx → Idx :=
  ![![10,11,15,14,16,17,12,13,20,18,19,21,24,23,25,22,0,1,2,3,4,5,6,7,8,9],
   ![0,7,3,4,8,9,11,5,13,12,17,15,14,16,20,19,24,23,18,25,21,22,1,2,6,10],
   ![0,1,4,11,7,10,16,5,17,6,19,20,21,18,12,25,13,22,8,9,23,24,2,3,14,15],
   ![0,2,20,1,5,16,10,14,21,15,8,9,7,6,12,13,17,11,22,23,24,25,3,4,18,19],
   ![0,3,24,2,25,1,21,10,6,16,17,9,8,14,7,15,12,19,20,13,18,11,4,5,22,23],
   ![2,20,16,21,17,15,18,19,24,22,23,25,3,14,4,5,0,1,6,7,8,9,10,11,12,13],
   ![0,12,10,14,9,8,1,13,16,17,19,3,2,5,20,25,24,21,18,22,4,23,6,7,11,15],
   ![0,18,9,6,1,16,21,15,11,24,12,10,13,25,17,14,23,2,3,4,22,5,7,8,19,20],
   ![0,22,21,25,7,6,1,13,4,19,20,5,16,3,2,17,10,14,11,15,18,12,8,9,23,24],
   ![1,2,7,9,4,5,3,8,22,24,21,20,23,25,19,18,0,6,10,11,12,13,14,15,16,17],
   ![0,15,17,19,14,6,18,10,13,21,25,24,7,3,2,1,23,8,9,5,4,22,11,12,16,20],
   ![0,23,11,21,17,6,10,22,15,20,19,16,7,14,8,18,9,3,4,1,2,5,12,13,24,25],
   ![1,6,7,8,9,12,10,13,24,25,22,23,5,3,2,4,0,11,14,15,16,17,18,19,20,21],
   ![0,20,24,23,11,22,18,19,14,15,12,10,13,6,7,8,4,1,9,3,2,5,16,17,21,25],
   ![1,8,15,6,17,11,12,14,13,10,5,7,9,3,2,4,0,16,18,19,20,21,22,23,24,25]]
private def rightCode : S → Idx → Idx :=
  ![![19,20,25,21,12,22,24,17,23,14,10,15,11,13,18,16,1,0,6,7,8,9,2,3,4,5],
   ![18,21,23,22,25,20,19,17,16,15,24,12,13,8,0,11,5,7,4,14,9,3,2,1,10,6],
   ![8,19,7,12,23,21,22,6,24,13,9,10,11,16,5,18,17,0,25,1,20,4,3,2,15,14],
   ![23,25,12,17,6,7,11,5,10,24,1,15,13,2,22,21,16,8,14,20,9,0,4,3,19,18],
   ![7,15,12,13,19,16,8,20,18,25,21,3,2,1,11,0,17,14,24,10,9,6,5,4,23,22],
   ![25,22,2,5,3,4,23,17,14,19,16,20,15,21,24,18,6,10,0,11,12,13,1,7,8,9],
   ![3,23,24,19,21,2,5,25,22,20,18,0,8,1,16,4,14,17,10,13,12,9,7,6,15,11],
   ![23,10,11,2,25,14,5,3,4,1,6,9,18,0,16,13,17,22,21,15,12,24,8,7,20,19],
   ![11,17,18,2,3,12,15,14,6,25,21,13,19,5,7,0,4,20,1,16,22,10,9,8,24,23],
   ![23,25,21,19,18,24,8,20,5,1,3,9,2,7,4,22,11,15,14,0,16,17,10,6,12,13],
   ![4,24,5,2,22,1,9,23,7,3,8,19,6,13,10,14,21,25,18,17,0,15,12,11,20,16],
   ![1,2,4,9,7,5,19,18,14,22,23,6,10,11,0,20,15,17,16,21,8,3,13,12,25,24],
   ![10,23,3,22,2,5,1,25,9,4,6,8,12,24,7,13,16,20,18,19,0,21,14,15,11,17],
   ![1,5,8,4,6,9,13,2,3,12,7,15,0,14,10,24,20,23,11,22,18,19,17,16,25,21],
   ![10,13,2,3,5,1,7,9,4,17,8,11,12,14,15,6,21,25,22,23,24,0,18,19,20,16]]

private lemma perm (i : Idx) : Function.Bijective (position i) := by
  have e : ∀ i : Idx, ∀ x y, position i x = position i y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun _ _ => e i _ _
private noncomputable def row (i : Idx) : Word 6 :=
  (Equiv.ofBijective _ (perm i)).symm
private noncomputable def family : Fam 6 := univ.image row
private def swap (s : S) : Word 6 := Equiv.swap (a s) (b s)

private lemma size : family.card = 26 := by
  have test : ∀ i j : Idx, (∀ x, position i x = position j x) → i = j := by decide +kernel
  have inj : Function.Injective row := by
    intro i j h
    exact test i j (fun x => congrArg (fun w : Word 6 => w.symm x) h)
  rw [family,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

private lemma inside (u : Word 6) (hu : u ∈ family) :
    UBound.dist u (Equiv.refl _) univ ≤ 1 := by
  have test : ∀ i : Idx, ∃ x : X, Same (row i) (Equiv.refl _) (univ \ {x}) := by
    unfold Same
    decide +kernel
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨x,hx⟩ := test i
  exact (dist_le hx).trans (card_singleton x).le

private lemma both {u v : Word 6}
    (hu : UBound.dist u (Equiv.refl _) univ ≤ 1)
    (hv : UBound.dist v (Equiv.refl _) univ ≤ 1) : 4 ≤ ulam_lcs 6 u v := by
  have e := UBound.dist_triangle u (Equiv.refl _) v univ
  rw [UBound.dist_symm (Equiv.refl _) v,dist_univ u v] at e
  omega
private lemma anti : Anti family 2 := fun u hu v hv => both (inside u hu) (inside v hv)

private def hit (f g : P) : Bool := decide (∃ T ∈ (univ : Pool 6).powersetCard 4,
    ∀ x ∈ T, ∀ y ∈ T, f x < f y ↔ g x < g y)
private lemma witness {u v : Word 6} (h : 4 ≤ ulam_lcs 6 u v) :
    hit u.symm v.symm = true := by
  obtain ⟨D,sub,ed,agree⟩ := deletion u v univ
  rw [dist_univ] at ed
  obtain ⟨T,ht,c⟩ := exists_subset_card_eq (show 4 ≤ (univ \ D).card by
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]; omega)
  exact decide_eq_true ⟨T,mem_powersetCard.mpr ⟨subset_univ _,c⟩,agree.mono ht⟩

-- For each position map give either its row number or the number of an incompatible row.
private def blockers : List Idx := [
  0,1,10,14,18,22,6,2,14,10,10,10,15,18,18,1,1,1,19,10,1,1,1,1,23,10,1,1,1,1,11,18,18,2,2,2,
  7,3,15,6,6,6,3,7,11,0,0,0,2,6,0,0,0,0,2,6,0,0,0,0,20,10,1,1,1,1,2,6,0,0,0,0,
  3,7,11,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,24,10,1,1,1,1,2,6,0,0,0,0,1,0,0,0,0,0,
  1,0,0,0,0,0,1,0,0,0,0,0,16,10,1,1,1,1,2,6,0,0,0,0,3,7,11,0,0,0,1,0,0,0,0,0,
  1,0,0,0,0,0,12,14,14,2,2,2,8,4,14,6,6,6,3,7,11,0,0,0,2,6,0,0,0,0,2,6,0,0,0,0,
  1,0,0,0,0,0,2,6,0,0,0,0,3,7,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,
  2,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,10,1,1,1,1,2,6,0,0,0,0,
  1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,2,6,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,6,0,0,0,0,3,7,11,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  21,10,1,1,1,1,2,6,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,
  2,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,6,0,0,0,0,
  3,7,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,17,10,1,1,1,1,2,6,0,0,0,0,3,7,11,0,0,0,1,0,0,0,0,0,
  1,0,0,0,0,0,13,14,14,2,2,2,9,5,14,6,6,6,3,7,11,0,0,0,2,6,0,0,0,0,2,6,0,0,0,0,
  1,0,0,0,0,0,2,6,0,0,0,0,3,7,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,
  2,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,6,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,6,0,0,0,0,3,7,11,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def readPos (p : List X) : P := fun x => p[x.val]?.getD 0
private lemma complete (w : Word 6) (h : ∀ v ∈ family, 4 ≤ ulam_lcs 6 w v) :
    w ∈ family := by
  let all := (List.finRange 6).permutations'
  have test : ∀ z ∈ all.zip blockers,
      (∀ x, readPos z.1 x = position z.2 x) ∨ hit (readPos z.1) (position z.2) ≠ true := by
    unfold all
    decide +kernel
  have mem : List.ofFn w.symm ∈ (all.zip blockers).map Prod.fst := by
    rw [List.map_fst_zip]
    · apply List.mem_permutations'.mpr
      rw [List.ofFn_eq_map]
      exact Equiv.Perm.map_finRange_perm w.symm
    · unfold all
      decide +kernel
  obtain ⟨⟨p,i⟩,m,e⟩ := List.mem_map.mp mem
  change p = _ at e
  subst p
  have get : readPos (List.ofFn w.symm) = w.symm.toFun := by
    funext x
    fin_cases x <;> rfl
  have t := test _ m
  simp only [get] at t
  have hi : row i ∈ family := mem_image_of_mem _ (mem_univ i)
  rcases t with eq|bad
  · have a : w.symm = (row i).symm := Equiv.ext eq
    have e : w = row i := congrArg Equiv.symm a
    rw [e]
    exact hi
  · exact (bad (witness (h _ hi))).elim

private lemma maximal (w : Word 6) (h : w ∉ family) : ¬Anti (insert w family) 2 :=
  fun m => h (complete _ (fun i hi => m _ (mem_insert_self _ _) i (mem_insert_of_mem hi)))

private noncomputable def L (s : S) (i : Idx) := row (leftCode s i)
private noncomputable def R (s : S) (i : Idx) := (row (rightCode s i)).trans (swap s)

private lemma enumerate (s : S) : univ.image (L s) = family ∧
    univ.image (R s) = family.image (fun w => w.trans (swap s)) := by
  have test : ∀ t : S, ∀ i : Idx,
      (∃ j, leftCode t j = i) ∧ (∃ j, rightCode t j = i) := by decide +kernel
  have l : univ.image (leftCode s) = univ := eq_univ_of_forall fun i => by
    obtain ⟨j,e⟩ := (test s i).1
    exact mem_image.mpr ⟨j,mem_univ j,e⟩
  have r : univ.image (rightCode s) = univ := eq_univ_of_forall fun i => by
    obtain ⟨j,e⟩ := (test s i).2
    exact mem_image.mpr ⟨j,mem_univ j,e⟩
  constructor
  · exact (image_image (s:=univ) (f:=leftCode s) (g:=row)).symm.trans
      (congrArg (image row) l)
  · have aux : (univ.image (rightCode s)).image row = family :=
      congrArg (image row) r
    rw [← aux,image_image,image_image]
    rfl

private lemma tail (s : S) (i : Idx) (h : k s ≤ i.val) : L s i = R s i := by
  have check : ∀ t : S, ∀ j : Idx, k t ≤ j.val → ∀ x,
      position (leftCode t j) x = position (rightCode t j) ((swap t).symm x) := by
    decide +kernel
  have e : (L s i).symm = (R s i).symm := Equiv.ext (check s i h)
  exact congrArg Equiv.symm e

private lemma first (s : S) (i : Idx) (h : i.val < k s) :
    ¬ 4 ≤ ulam_lcs 6 (L s i) (R s i) := by
  have test : ∀ t : S, ∀ j : Idx, j.val < k t →
      hit (position (leftCode t j)) (fun x => position (rightCode t j) ((swap t).symm x)) ≠
      true := by decide +kernel
  exact fun f => test s i h (witness f)

private lemma next (s : S) (i j : Idx) (h : i.val < k s) (e : j.val = (i.val + 1) % k s) :
    ¬ 4 ≤ ulam_lcs 6 (L s i) (R s j) := by
  have test : ∀ t : S, ∀ u v : Idx, u.val < k t → v.val = (u.val + 1) % k t →
      hit (position (leftCode t u)) (fun x => position (rightCode t v) ((swap t).symm x)) ≠
      true := by decide +kernel
  exact fun f => test s i j h e (witness f)

end UFlip

open Finset UBound UFlip

theorem ulam_transposition_rigid_ball :
    ∃ F : Fam 6, F.card = 26 ∧
      (∀ w, w ∈ F ↔ UBound.dist w (Equiv.refl _) univ ≤ 1) ∧
      Anti F 2 ∧ (∀ w ∉ F, ¬Anti (insert w F) 2) ∧
      ∀ x y : Fin 6, x ≠ y →
        let H := F.image (fun w => w.trans (Equiv.swap x y))
        F ≠ H ∧ ∀ G ⊆ F ∪ H, Anti G 2 → F.card ≤ G.card → G = F ∨ G = H := by
  refine ⟨family,size,fun w => ⟨inside w, fun h => complete w (fun v hv => both h (inside v hv))⟩,
    anti,maximal,?_⟩
  intro x y ne
  have tested : ∀ i j : X, i ≠ j → ∃ s : S, (i = a s ∧ j = b s) ∨ (j = a s ∧ i = b s) := by
    decide +kernel
  obtain ⟨s,hs⟩ := tested x y ne
  have eq : Equiv.swap x y = UFlip.swap s := by
    rcases hs with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f]; rfl
    · rw [e,f]; exact Equiv.swap_comm _ _
  dsimp only
  rw [eq,← (UFlip.enumerate s).2]
  have bound : ∀ t : S, 0 < k t ∧ k t ≤ 26 := by decide +kernel
  obtain ⟨lo,hi⟩ := bound s
  constructor
  · intro h
    have ml : L s 0 ∈ family := by
      rw [← (UFlip.enumerate s).1]
      exact mem_image_of_mem _ (mem_univ _)
    have mr : R s 0 ∈ family := by
      rw [h]
      exact mem_image_of_mem _ (mem_univ _)
    exact UFlip.first s 0 lo (anti _ ml _ mr)
  · intro G sub good big
    rw [size] at big
    rw [← (UFlip.enumerate s).1] at sub ⊢
    exact UFlip.rotate (L s) (R s) (k s) lo hi (UFlip.tail s) G sub big
      (fun i h m n => UFlip.first s i h (good _ m _ n))
      (fun i j h e m n => UFlip.next s i j h e (good _ m _ n))
