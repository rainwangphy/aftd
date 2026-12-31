import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_fixed_maximal_projection

Topic: combinatorics   Node: 7aebe860be9f

Provenance: helper lemma. IN-3717, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Maximal counterexample to the prescribed-label strengthening of ulam_no_drop_projection_gain, experiments 97208 and 97224.

Even for an inclusion-maximal family of permutations of five symbols of Ulam diameter at most two, with every deletion leaving a pair at distance two, one cannot always find at least a fifth of the family whose restrictions off the prescribed symbol 0 have pairwise distance at most one. Here the restrictions are even allowed to coincide.
-/

namespace UFixed
open UBound Finset
abbrev Idx := Fin 12
abbrev P := Fin 5 → Fin 5

private def p : Idx → P :=
  ![![0,1,2,3,4], ![0,1,2,4,3], ![0,4,2,3,1], ![0,4,2,1,3],
    ![0,1,4,3,2], ![0,1,4,2,3], ![0,3,4,2,1], ![0,3,4,1,2],
    ![0,3,2,4,1], ![0,3,1,4,2], ![0,3,2,1,4], ![0,3,1,2,4]]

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
private lemma size : family.card = 12 := by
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
  have test : ∀ z : Fin 5, ∃ j : Idx, hit (p 0) (p j) (univ \ {z}) ≠ true := by
    decide +kernel
  obtain ⟨j,hj⟩ := test x
  refine ⟨row 0,member 0,row j,member j,?_⟩
  have le := (dist_mono (row 0) (row j) (subset_univ (univ \ {x}))).trans
    (dist_of_lcs (anti _ (member 0) _ (member j)))
  have gt := mt (hit_iff (row 0) (row j) (univ \ {x})).mpr hj
  rw [card_sdiff_of_subset (subset_univ _),card_singleton,card_univ,Fintype.card_fin] at gt
  omega

private lemma small (G : Fam 5) (sub : G ⊆ family)
    (good : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → UBound.dist a b (univ \ {0}) ≤ 1) :
    G.card ≤ 2 := by
  have test : ∀ i j k : Idx, i ≠ j → i ≠ k → j ≠ k →
      hit (p i) (p j) (univ \ {0}) = true → hit (p i) (p k) (univ \ {0}) = true →
      hit (p j) (p k) (univ \ {0}) ≠ true := by decide +kernel
  have hit' (a) (ha : a ∈ G) (b) (hb : b ∈ G) (ne : a ≠ b) :
      hit a.symm b.symm (univ \ {0}) = true := by
    apply (hit_iff a b _).mpr
    rw [card_sdiff_of_subset (subset_univ _),card_singleton,card_univ,Fintype.card_fin]
    have := good a ha b hb ne
    omega
  by_contra! lt
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp lt
  obtain ⟨i,_,rfl⟩ := mem_image.mp (sub ha)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hb)
  obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hc)
  exact test i j k (mt (congrArg row) ab) (mt (congrArg row) ac) (mt (congrArg row) bc)
    (hit' _ ha _ hb ab) (hit' _ ha _ hc ac) (hit' _ hb _ hc bc)

end UFixed

open UBound Finset UFixed

theorem not_ulam_fixed_maximal_projection :
    ¬ ∀ F : Fam 5, Anti F 2 → (∀ a ∉ F, ¬ Anti (insert a F) 2) →
      (∀ x : Fin 5, ∃ i ∈ F, ∃ j ∈ F, UBound.dist i j (univ \ {x}) = 2) →
      ∃ G ⊆ F, F.card ≤ 5*G.card ∧
        ∀ a ∈ G, ∀ b ∈ G, a ≠ b → UBound.dist a b (univ \ {0}) ≤ 1 := by
  intro h
  obtain ⟨G,sub,big,good⟩ := h family anti maximal nodrop
  have le := small G sub good
  rw [size] at big
  omega
