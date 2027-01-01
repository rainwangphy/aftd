import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# not_ulam_swappable_contraction

Topic: combinatorics   Node: 25daa91405bf

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Testing ulam_no_drop_projection_gain under a transposition symmetry. Experiments 97629, 97631.

Even in a maximal anticode where no deletion lowers the diameter, invariance under exchanging x and y does not ensure that the rows with x immediately before y number at least the family size divided by n.
-/

namespace UAdjPair
open UBound Finset
abbrev Idx := Fin 16
abbrev P := Fin 5 → Fin 5

-- Experiment 97629. In each consecutive pair of rank lists the first two entries exchange.
private def p : Idx → P :=
  ![![0,1,2,3,4], ![1,0,2,3,4], ![0,2,1,3,4], ![2,0,1,3,4],
    ![0,3,1,2,4], ![3,0,1,2,4], ![0,4,1,2,3], ![4,0,1,2,3],
    ![1,3,0,2,4], ![3,1,0,2,4], ![2,3,0,1,4], ![3,2,0,1,4],
    ![2,4,0,1,3], ![4,2,0,1,3], ![1,2,3,0,4], ![2,1,3,0,4]]

private lemma bij (i : Idx) : Function.Bijective (p i) := by
  apply Finite.injective_iff_bijective.mp
  have test : ∀ j : Idx, ∀ a b : Fin 5, p j a = p j b → a = b := by decide +kernel
  exact fun _ _ => test i _ _

private noncomputable def row (i : Idx) : Word 5 := (Equiv.ofBijective (p i) (bij i)).symm

private lemma inj : Function.Injective row := by
  have test : ∀ i j : Idx, (∀ x, p i x = p j x) → i = j := by decide +kernel
  intro i j h
  exact test i j (fun x => congrArg (fun w : Word 5 => w.symm x) h)

-- The Boolean test has only ten possible witness triples.
private def hit (f g : P) (S : Pool 5) : Bool :=
  decide (∃ T ∈ S.powersetCard 3, ∀ x ∈ T, ∀ y ∈ T, f x < f y ↔ g x < g y)

private lemma hit_iff (a b : Word 5) (S : Pool 5) :
    hit a.symm b.symm S = true ↔ 3 + UBound.dist a b S ≤ S.card := by
  unfold hit
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨T,ht,agree⟩
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    have eq : Same a b T := agree
    have e : Same a b (S \ (S \ T)) := by
      apply eq.mono
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact by_contradiction (fun h => hn (mem_sdiff.mpr ⟨hx,h⟩))
    have lt := dist_le e
    rw [card_sdiff_of_subset sub,card] at lt
    have := card_le_card sub
    omega
  · intro le
    obtain ⟨D,sub,ed,agree⟩ := deletion a b S
    obtain ⟨T,ht,c⟩ := exists_subset_card_eq (show 3 ≤ (S \ D).card by
      rw [card_sdiff_of_subset sub,ed]
      omega)
    exact ⟨T,mem_powersetCard.mpr ⟨ht.trans sdiff_subset,c⟩,agree.mono ht⟩

private noncomputable def family := univ.image row

private lemma member (i : Idx) : row i ∈ family := mem_image_of_mem _ (mem_univ _)
private lemma size : family.card = 16 := by
  rw [family, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private lemma anti : Anti family 2 := by
  have test : ∀ i j : Idx, hit (p i) (p j) univ = true := by decide +kernel
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have h := (hit_iff (row i) (row j) univ).mp (test i j)
  rw [dist_univ,card_univ,Fintype.card_fin] at h
  omega

private def lookup (w : List (Fin 5)) : P := fun x => w[x.val]?.getD 0

private lemma maximal : ∀ a ∉ family, ¬ Anti (insert a family) 2 := by
  have test : ∀ w ∈ (List.finRange 5).permutations', ∃ i : Idx,
      (∀ x, lookup w x = p i x) ∨ hit (lookup w) (p i) univ ≠ true := by
    decide +kernel
  intro a ha ok
  have perm : List.ofFn a.symm ∈ (List.finRange 5).permutations' := by
    apply List.mem_permutations'.mpr
    rw [List.ofFn_eq_map]
    exact Equiv.Perm.map_finRange_perm a.symm
  have get : lookup (List.ofFn a.symm) = a.symm.toFun := by
    funext x
    fin_cases x <;> rfl
  obtain ⟨i,hi⟩ := test _ perm
  rw [get] at hi
  rcases hi with h|h
  · have eq : a.symm = (row i).symm := Equiv.ext h
    have e : a = row i := congrArg Equiv.symm eq
    rw [e] at ha
    exact ha (member i)
  · apply h
    apply (hit_iff a (row i) univ).mpr
    have le := dist_of_lcs (ok _ (mem_insert_self _ _) _ (mem_insert_of_mem (member i)))
    rw [card_univ,Fintype.card_fin]
    omega

private lemma nodrop (x : Fin 5) :
    ∃ i ∈ family, ∃ j ∈ family, UBound.dist i j (univ \ {x}) = 2 := by
  have test : ∀ z : Fin 5, ∃ i j : Idx, hit (p i) (p j) (univ \ {z}) ≠ true := by
    decide +kernel
  obtain ⟨i,j,hj⟩ := test x
  refine ⟨row i,member i,row j,member j,?_⟩
  have le := (dist_mono (row i) (row j) (subset_univ (univ \ {x}))).trans
    (dist_of_lcs (anti _ (member i) _ (member j)))
  have gt := mt (hit_iff (row i) (row j) (univ \ {x})).mpr hj
  rw [card_sdiff_of_subset (subset_univ _),card_singleton,card_univ,Fintype.card_fin] at gt
  omega

private lemma invariant (a : Word 5) (ha : a ∈ family) :
    a.trans (Equiv.swap 0 1) ∈ family := by
  have test : ∀ i : Idx, ∃ j : Idx, ∀ x : Fin 5,
      p i ((Equiv.swap (0 : Fin 5) 1).symm x) = p j x := by decide +kernel
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj⟩ := test i
  have eq : ((row i).trans (Equiv.swap 0 1)).symm = (row j).symm := Equiv.ext hj
  rw [show (row i).trans (Equiv.swap 0 1) = row j from congrArg Equiv.symm eq]
  exact member j

private lemma adjacent :
    (family.filter fun a => pos a 1 = pos a 0 + 1).card = 3 := by
  rw [family,filter_image,card_image_of_injective _ inj]
  change (univ.filter fun i : Idx => (p i 1).val = (p i 0).val + 1).card = 3
  decide +kernel

end UAdjPair

open UBound Finset UAdjPair

theorem not_ulam_swappable_contraction :
    ¬ (∀ (n d : ℕ) (hd : 0 < d) (hn : d+2 < n) (F : Fam n)
      (anti : Anti F d) (maximal : ∀ i ∉ F, ¬ Anti (insert i F) d)
      (nodrop : ∀ z : Fin n, ∃ i ∈ F, ∃ j ∈ F, UBound.dist i j (univ \ {z}) = d)
      (x y : Fin n) (ne : x ≠ y) (swap : ∀ a ∈ F, a.trans (Equiv.swap x y) ∈ F),
      F.card ≤ n * (F.filter fun a => pos a y = pos a x + 1).card) := by
  intro h
  have bad := h 5 2 (by decide) (by decide) family anti maximal nodrop 0 1 (by decide) invariant
  rw [size,adjacent] at bad
  omega
