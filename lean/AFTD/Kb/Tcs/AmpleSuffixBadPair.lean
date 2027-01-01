import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleSuffixCopyConflict
import AFTD.Kb.Tcs.AmpleSuffixProjectionCertificate
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp

/-!
# ample_suffix_bad_pair

Topic: learning   Node: 24ed5065df50

Provenance: helper lemma. OP-4774, IN-3821. Construction for the compression alternative of arXiv:2612.41877 Question 5.2. Uses only the projections from ample_suffix_copy_conflict, with the implication paths from OP-4584. The forcing step concerns the signs of pair predictions, without a copying assumption.

Let P be a predicate on four natural numbers including the 120 specified tuples of SuffixDefect.Marks. For every tuple in P form its coordinate mask and designated word on the twenty positions. Suppose the same decoder from subsets to arbitrary Boolean words gives all patterns on each subquery via subsets of that subquery after assigning the designated word to the full mask for this test. Then at least one of the twelve specified pair messages predicts false at the switch x.
-/

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace SuffixDefect
open TightFace Finset SuffixMatrix
open scoped Classical
noncomputable section

def pair (i : Fin 12) : Finset K :=
  tile (![5, 6, 9, 10, 20, 33, 48, 96, 132, 258, 384, 768] i) 0

/-- Only the specified masks are needed. The predicate can describe any realization. -/
structure Marks (P : ℕ → ℕ → ℕ → ℕ → Prop) : Prop where
  h31 : P 31 0 29 0
  h55 : P 55 0 4 0
  h118 : P 118 0 68 0
  h117 : P 117 0 48 0
  h121 : P 121 0 48 0
  h109 : P 109 0 73 0
  h47 : P 47 0 13 0
  h143 : P 143 0 130 0
  h391 : P 391 0 4 0
  h901 : P 901 0 516 0
  h902 : P 902 0 384 0
  h906 : P 906 0 392 0
  h782 : P 782 0 514 0
  h271 : P 271 0 6 0
  h271408 : P 48 265 32 265
  h265264 : P 48 259 32 259
  h267312 : P 48 261 32 261
  h272432 : P 48 266 32 266
  h274480 : P 48 268 32 268
  h268336 : P 48 262 32 262
  h9268 : P 52 9 36 0
  h6196 : P 52 6 36 0
  h9328 : P 112 9 32 0
  h6256 : P 112 6 32 0
  h271393 : P 33 265 33 265
  h265249 : P 33 259 33 259
  h267297 : P 33 261 33 261
  h272417 : P 33 266 33 266
  h274465 : P 33 268 33 268
  h268321 : P 33 262 33 262
  h9313 : P 97 9 33 0
  h6241 : P 97 6 33 0
  h9257 : P 41 9 41 0
  h6185 : P 41 6 41 0
  h271492 : P 132 265 4 265
  h265348 : P 132 259 4 259
  h267396 : P 132 261 4 261
  h272516 : P 132 266 4 266
  h274564 : P 132 268 4 268
  h268420 : P 132 262 4 262
  h9349 : P 133 9 5 0
  h6277 : P 133 6 5 0
  h9604 : P 388 9 260 0
  h6532 : P 388 6 260 0
  h271456 : P 96 265 32 265
  h265312 : P 96 259 32 259
  h267360 : P 96 261 32 261
  h272480 : P 96 266 32 266
  h274528 : P 96 268 32 268
  h268384 : P 96 262 32 262
  h410368 : P 768 400 256 400
  h312064 : P 768 304 256 304
  h344832 : P 768 336 256 336
  h426752 : P 768 416 256 416
  h459520 : P 768 448 256 448
  h361216 : P 768 352 256 352
  h148352 : P 896 144 256 0
  h99200 : P 896 96 256 0
  h148226 : P 770 144 258 0
  h99074 : P 770 96 258 0
  h409984 : P 384 400 256 400
  h311680 : P 384 304 256 304
  h344448 : P 384 336 256 336
  h426368 : P 384 416 256 416
  h459136 : P 384 448 256 448
  h360832 : P 384 352 256 352
  h147844 : P 388 144 260 0
  h98692 : P 388 96 260 0
  h409858 : P 258 400 256 400
  h311554 : P 258 304 256 304
  h344322 : P 258 336 256 336
  h426242 : P 258 416 256 416
  h459010 : P 258 448 256 448
  h360706 : P 258 352 256 352
  h147722 : P 266 144 258 0
  h98570 : P 266 96 258 0
  h409620 : P 20 400 4 400
  h311316 : P 20 304 4 304
  h344084 : P 20 336 4 336
  h426004 : P 20 416 4 416
  h458772 : P 20 448 4 448
  h360468 : P 20 352 4 352
  h147478 : P 22 144 6 0
  h98326 : P 22 96 6 0
  h147508 : P 52 144 36 0
  h98356 : P 52 96 36 0
  h409605 : P 5 400 1 400
  h311301 : P 5 304 1 304
  h344069 : P 5 336 1 336
  h425989 : P 5 416 1 416
  h458757 : P 5 448 1 448
  h360453 : P 5 352 1 352
  h147469 : P 13 144 13 0
  h98317 : P 13 96 13 0
  h147463 : P 7 144 7 0
  h98311 : P 7 96 7 0
  h147589 : P 133 144 5 0
  h98437 : P 133 96 5 0
  h409606 : P 6 400 0 400
  h311302 : P 6 304 0 304
  h344070 : P 6 336 0 336
  h425990 : P 6 416 0 416
  h458758 : P 6 448 0 448
  h360454 : P 6 352 0 352
  h147470 : P 14 144 6 0
  h98318 : P 14 96 6 0
  h409609 : P 9 400 9 400
  h311305 : P 9 304 9 304
  h344073 : P 9 336 9 336
  h425993 : P 9 416 9 416
  h458761 : P 9 448 9 448
  h360457 : P 9 352 9 352
  h147497 : P 41 144 41 0
  h98345 : P 41 96 41 0
  h409610 : P 10 400 2 400
  h311306 : P 10 304 2 304
  h344074 : P 10 336 2 336
  h425994 : P 10 416 2 416
  h458762 : P 10 448 2 448
  h360458 : P 10 352 2 352

lemma holeMarks : Marks Hole :=
  ⟨h31, h55, h118, h117, h121, h109, h47, h143,
   h391, h901, h902, h906, h782, h271, h271408, h265264,
   h267312, h272432, h274480, h268336, h9268, h6196, h9328, h6256,
   h271393, h265249, h267297, h272417, h274465, h268321, h9313, h6241,
   h9257, h6185, h271492, h265348, h267396, h272516, h274564, h268420,
   h9349, h6277, h9604, h6532, h271456, h265312, h267360, h272480,
   h274528, h268384, h410368, h312064, h344832, h426752, h459520, h361216,
   h148352, h99200, h148226, h99074, h409984, h311680, h344448, h426368,
   h459136, h360832, h147844, h98692, h409858, h311554, h344322, h426242,
   h459010, h360706, h147722, h98570, h409620, h311316, h344084, h426004,
   h458772, h360468, h147478, h98326, h147508, h98356, h409605, h311301,
   h344069, h425989, h458757, h360453, h147469, h98317, h147463, h98311,
   h147589, h98437, h409606, h311302, h344070, h425990, h458758, h360454,
   h147470, h98318, h409609, h311305, h344073, h425993, h458761, h360457,
   h147497, h98345, h409610, h311306, h344074, h425994, h458762, h360458⟩

variable {P : ℕ → ℕ → ℕ → ℕ → Prop} {f : MapK}
variable {s y p q : ℕ} {S T : Finset K} {i a b c d : K} {u : Bool}

def Faces (P : ℕ → ℕ → ℕ → ℕ → Prop) (f : MapK) : Prop :=
  ∀ s y p q, P s y p q → Onto (up f (tile s y) (bits p q)) (tile s y)

lemma dCols (hf : Faces P f) (h : P s y p q) (A B : Finset K) (i j : K)
    (m : A ⊂ tile s y ∧ B ⊂ tile s y ∧ A ≠ B ∧
      ∀ k ∈ A ∪ B, k ∉ A ∩ B → k = i ∨ k = j) : swap f A B i j := by
  obtain ⟨ma,mb,ne,e⟩ := m
  unfold swap
  by_contra! same
  apply ne
  apply sep (hf s y p q h) ma.1 mb.1
  intro k hk nk
  simp only [up,if_neg (ne_of_ssubset ma),if_neg (ne_of_ssubset mb)]
  rcases e k hk nk with rfl|rfl
  · exact same.1
  exact same.2

lemma dRows (hf : Faces P f) (h : P s y p q) (A : Finset K) (i j : K) (u v : Bool)
    (m : A ⊂ tile s y ∧ bits p q i = u ∧ bits p q j = v ∧
      ∀ k ∈ tile s y, k ∉ A → k = i ∨ k = j) : row f A i j u v := by
  obtain ⟨ma,rfl,rfl,e⟩ := m
  unfold row
  by_contra! same
  apply ne_of_ssubset ma
  apply sep (hf s y p q h) ma.1 (Subset.refl _)
  intro k hk nk
  have kt := union_subset ma.1 (Subset.refl _) hk
  simp only [up,if_neg (ne_of_ssubset ma),if_pos rfl]
  rcases e k kt (fun a => nk (mem_inter.mpr ⟨a,kt⟩)) with rfl|rfl
  · exact same.1
  exact same.2

lemma dTriple (hf : Faces P f) (h : P s y p q) (A : Finset K)
    (i j l : K) (u v w : Bool)
    (m : A ⊂ tile s y ∧ bits p q i = u ∧ bits p q j = v ∧ bits p q l = w ∧
      ∀ k ∈ tile s y, k ∉ A → k = i ∨ k = j ∨ k = l) :
    f A i ≠ u ∨ f A j ≠ v ∨ f A l ≠ w := by
  obtain ⟨ma,rfl,rfl,rfl,e⟩ := m
  by_contra! same
  apply ne_of_ssubset ma
  apply sep (hf s y p q h) ma.1 (Subset.refl _)
  intro k hk nk
  have kt := union_subset ma.1 (Subset.refl _) hk
  simp only [up,if_neg (ne_of_ssubset ma),if_pos rfl]
  rcases e k kt (fun z => nk (mem_inter.mpr ⟨z,kt⟩)) with rfl|rfl|rfl
  · exact same.1
  · exact same.2.1
  exact same.2.2

/-- A true suffix bit excludes simultaneous hits from the two auxiliary pairs. -/
lemma freePair (hx : f S x = true)
    (ac : f S x ≠ true ∨ f S a ≠ true ∨ f S c ≠ true)
    (ad : f S x ≠ true ∨ f S a ≠ true ∨ f S d ≠ true)
    (bc : f S x ≠ true ∨ f S b ≠ true ∨ f S c ≠ true)
    (bd : f S x ≠ true ∨ f S b ≠ true ∨ f S d ≠ true) :
    (f S a = false ∧ f S b = false) ∨ (f S c = false ∧ f S d = false) := by
  have ct (i j : K) (e : f S x ≠ true ∨ f S i ≠ true ∨ f S j ≠ true)
      (h : f S i = true) : f S j = false := by
    exact Bool.eq_false_iff.mpr
      ((e.resolve_left (not_not.mpr hx)).resolve_left (not_not.mpr h))
  by_cases ha : f S a = true
  · exact Or.inr ⟨ct a c ac ha,ct a d ad ha⟩
  by_cases hb : f S b = true
  · exact Or.inr ⟨ct b c bc hb,ct b d bd hb⟩
  exact Or.inl ⟨Bool.eq_false_iff.mpr ha,Bool.eq_false_iff.mpr hb⟩

lemma forceBit (z : (f S a = false ∧ f S b = false) ∨ (f S c = false ∧ f S d = false))
    (ab : f S i ≠ u ∨ f S a ≠ false ∨ f S b ≠ false)
    (cd : f S i ≠ u ∨ f S c ≠ false ∨ f S d ≠ false)
    (edge : swap f S T i i) : f T i = u := by
  have out : f S i ≠ u := by
    intro he
    rcases z with ⟨ha,hb⟩ | ⟨hc,hd⟩
    · exact ((ab.resolve_left (not_not.mpr he)).resolve_left (not_not.mpr ha)) hb
    · exact ((cd.resolve_left (not_not.mpr he)).resolve_left (not_not.mpr hc)) hd
  exact (by decide : ∀ p q r : Bool, p ≠ q → p ≠ r → q = r) _ _ _ (or_self_iff.mp edge) out

section

variable (m : Marks P) (hf : Faces P f) (hc : ∀ n : Fin 12, f (pair n) x = true)
include m hf hc

lemma branch5 :
    (f (tile 5 0) (Sum.inr 4) = false ∧ f (tile 5 0) (Sum.inr 7) = false) ∨
    (f (tile 5 0) (Sum.inr 5) = false ∧ f (tile 5 0) (Sum.inr 6) = false) :=
  freePair (show f (tile 5 0) x = true from hc 0)
    (dTriple hf m.h311301 (tile 5 0) x (Sum.inr 4) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h344069 (tile 5 0) x (Sum.inr 4) (Sum.inr 6) true true true (by decide +kernel))
    (dTriple hf m.h425989 (tile 5 0) x (Sum.inr 7) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h458757 (tile 5 0) x (Sum.inr 7) (Sum.inr 6) true true true (by decide +kernel))

lemma dpin7_2 : f (tile 7 0) (Sum.inl 1) = true :=
  forceBit (branch5 m hf hc)
    (dTriple hf m.h147463 (tile 5 0) (Sum.inl 1) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98311 (tile 5 0) (Sum.inl 1) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147463 (tile 5 0) (tile 7 0) (Sum.inl 1) (Sum.inl 1) (by decide +kernel))

lemma dpin13_8 : f (tile 13 0) (Sum.inl 3) = true :=
  forceBit (branch5 m hf hc)
    (dTriple hf m.h147469 (tile 5 0) (Sum.inl 3) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98317 (tile 5 0) (Sum.inl 3) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147469 (tile 5 0) (tile 13 0) (Sum.inl 3) (Sum.inl 3) (by decide +kernel))

lemma dpin133_128 : f (tile 133 0) (Sum.inl 7) = false :=
  forceBit (branch5 m hf hc)
    (dTriple hf m.h147589 (tile 5 0) (Sum.inl 7) (Sum.inr 4) (Sum.inr 7) false false false
      (by decide +kernel))
    (dTriple hf m.h98437 (tile 5 0) (Sum.inl 7) (Sum.inr 5) (Sum.inr 6) false false false
      (by decide +kernel))
    (dCols hf m.h147589 (tile 5 0) (tile 133 0) (Sum.inl 7) (Sum.inl 7) (by decide +kernel))

lemma branch6 :
    (f (tile 6 0) (Sum.inr 4) = false ∧ f (tile 6 0) (Sum.inr 7) = false) ∨
    (f (tile 6 0) (Sum.inr 5) = false ∧ f (tile 6 0) (Sum.inr 6) = false) :=
  freePair (show f (tile 6 0) x = true from hc 1)
    (dTriple hf m.h311302 (tile 6 0) x (Sum.inr 4) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h344070 (tile 6 0) x (Sum.inr 4) (Sum.inr 6) true true true (by decide +kernel))
    (dTriple hf m.h425990 (tile 6 0) x (Sum.inr 7) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h458758 (tile 6 0) x (Sum.inr 7) (Sum.inr 6) true true true (by decide +kernel))

lemma dpin7_1 : f (tile 7 0) (Sum.inl 0) = true :=
  forceBit (branch6 m hf hc)
    (dTriple hf m.h147463 (tile 6 0) (Sum.inl 0) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98311 (tile 6 0) (Sum.inl 0) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147463 (tile 6 0) (tile 7 0) (Sum.inl 0) (Sum.inl 0) (by decide +kernel))

lemma dpin14_8 : f (tile 14 0) (Sum.inl 3) = false :=
  forceBit (branch6 m hf hc)
    (dTriple hf m.h147470 (tile 6 0) (Sum.inl 3) (Sum.inr 4) (Sum.inr 7) false false false
      (by decide +kernel))
    (dTriple hf m.h98318 (tile 6 0) (Sum.inl 3) (Sum.inr 5) (Sum.inr 6) false false false
      (by decide +kernel))
    (dCols hf m.h147470 (tile 6 0) (tile 14 0) (Sum.inl 3) (Sum.inl 3) (by decide +kernel))

lemma dpin22_16 : f (tile 22 0) (Sum.inl 4) = false :=
  forceBit (branch6 m hf hc)
    (dTriple hf m.h147478 (tile 6 0) (Sum.inl 4) (Sum.inr 4) (Sum.inr 7) false false false
      (by decide +kernel))
    (dTriple hf m.h98326 (tile 6 0) (Sum.inl 4) (Sum.inr 5) (Sum.inr 6) false false false
      (by decide +kernel))
    (dCols hf m.h147478 (tile 6 0) (tile 22 0) (Sum.inl 4) (Sum.inl 4) (by decide +kernel))

lemma branch9 :
    (f (tile 9 0) (Sum.inr 4) = false ∧ f (tile 9 0) (Sum.inr 7) = false) ∨
    (f (tile 9 0) (Sum.inr 5) = false ∧ f (tile 9 0) (Sum.inr 6) = false) :=
  freePair (show f (tile 9 0) x = true from hc 2)
    (dTriple hf m.h311305 (tile 9 0) x (Sum.inr 4) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h344073 (tile 9 0) x (Sum.inr 4) (Sum.inr 6) true true true (by decide +kernel))
    (dTriple hf m.h425993 (tile 9 0) x (Sum.inr 7) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h458761 (tile 9 0) x (Sum.inr 7) (Sum.inr 6) true true true (by decide +kernel))

lemma dpin13_4 : f (tile 13 0) (Sum.inl 2) = true :=
  forceBit (branch9 m hf hc)
    (dTriple hf m.h147469 (tile 9 0) (Sum.inl 2) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98317 (tile 9 0) (Sum.inl 2) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147469 (tile 9 0) (tile 13 0) (Sum.inl 2) (Sum.inl 2) (by decide +kernel))

lemma dpin41_32 : f (tile 41 0) (Sum.inl 5) = true :=
  forceBit (branch9 m hf hc)
    (dTriple hf m.h147497 (tile 9 0) (Sum.inl 5) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98345 (tile 9 0) (Sum.inl 5) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147497 (tile 9 0) (tile 41 0) (Sum.inl 5) (Sum.inl 5) (by decide +kernel))

lemma branch10 :
    (f (tile 10 0) (Sum.inr 4) = false ∧ f (tile 10 0) (Sum.inr 7) = false) ∨
    (f (tile 10 0) (Sum.inr 5) = false ∧ f (tile 10 0) (Sum.inr 6) = false) :=
  freePair (show f (tile 10 0) x = true from hc 3)
    (dTriple hf m.h311306 (tile 10 0) x (Sum.inr 4) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h344074 (tile 10 0) x (Sum.inr 4) (Sum.inr 6) true true true (by decide +kernel))
    (dTriple hf m.h425994 (tile 10 0) x (Sum.inr 7) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h458762 (tile 10 0) x (Sum.inr 7) (Sum.inr 6) true true true (by decide +kernel))

lemma dpin14_4 : f (tile 14 0) (Sum.inl 2) = true :=
  forceBit (branch10 m hf hc)
    (dTriple hf m.h147470 (tile 10 0) (Sum.inl 2) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98318 (tile 10 0) (Sum.inl 2) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147470 (tile 10 0) (tile 14 0) (Sum.inl 2) (Sum.inl 2) (by decide +kernel))

lemma dpin266_256 : f (tile 266 0) (Sum.inl 8) = true :=
  forceBit (branch10 m hf hc)
    (dTriple hf m.h147722 (tile 10 0) (Sum.inl 8) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98570 (tile 10 0) (Sum.inl 8) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147722 (tile 10 0) (tile 266 0) (Sum.inl 8) (Sum.inl 8) (by decide +kernel))

lemma branch20 :
    (f (tile 20 0) (Sum.inr 4) = false ∧ f (tile 20 0) (Sum.inr 7) = false) ∨
    (f (tile 20 0) (Sum.inr 5) = false ∧ f (tile 20 0) (Sum.inr 6) = false) :=
  freePair (show f (tile 20 0) x = true from hc 4)
    (dTriple hf m.h311316 (tile 20 0) x (Sum.inr 4) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h344084 (tile 20 0) x (Sum.inr 4) (Sum.inr 6) true true true (by decide +kernel))
    (dTriple hf m.h426004 (tile 20 0) x (Sum.inr 7) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h458772 (tile 20 0) x (Sum.inr 7) (Sum.inr 6) true true true (by decide +kernel))

lemma dpin22_2 : f (tile 22 0) (Sum.inl 1) = true :=
  forceBit (branch20 m hf hc)
    (dTriple hf m.h147478 (tile 20 0) (Sum.inl 1) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98326 (tile 20 0) (Sum.inl 1) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147478 (tile 20 0) (tile 22 0) (Sum.inl 1) (Sum.inl 1) (by decide +kernel))

lemma dpin52_32 : f (tile 52 0) (Sum.inl 5) = true :=
  forceBit (branch20 m hf hc)
    (dTriple hf m.h147508 (tile 20 0) (Sum.inl 5) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98356 (tile 20 0) (Sum.inl 5) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147508 (tile 20 0) (tile 52 0) (Sum.inl 5) (Sum.inl 5) (by decide +kernel))

lemma branch33 :
    (f (tile 33 0) (Sum.inr 0) = false ∧ f (tile 33 0) (Sum.inr 3) = false) ∨
    (f (tile 33 0) (Sum.inr 1) = false ∧ f (tile 33 0) (Sum.inr 2) = false) :=
  freePair (show f (tile 33 0) x = true from hc 5)
    (dTriple hf m.h265249 (tile 33 0) x (Sum.inr 0) (Sum.inr 1) true true true (by decide +kernel))
    (dTriple hf m.h267297 (tile 33 0) x (Sum.inr 0) (Sum.inr 2) true true true (by decide +kernel))
    (dTriple hf m.h272417 (tile 33 0) x (Sum.inr 3) (Sum.inr 1) true true true (by decide +kernel))
    (dTriple hf m.h274465 (tile 33 0) x (Sum.inr 3) (Sum.inr 2) true true true (by decide +kernel))

lemma dpin41_8 : f (tile 41 0) (Sum.inl 3) = true :=
  forceBit (branch33 m hf hc)
    (dTriple hf m.h9257 (tile 33 0) (Sum.inl 3) (Sum.inr 0) (Sum.inr 3) true false false
      (by decide +kernel))
    (dTriple hf m.h6185 (tile 33 0) (Sum.inl 3) (Sum.inr 1) (Sum.inr 2) true false false
      (by decide +kernel))
    (dCols hf m.h9257 (tile 33 0) (tile 41 0) (Sum.inl 3) (Sum.inl 3) (by decide +kernel))

lemma dpin97_64 : f (tile 97 0) (Sum.inl 6) = false :=
  forceBit (branch33 m hf hc)
    (dTriple hf m.h9313 (tile 33 0) (Sum.inl 6) (Sum.inr 0) (Sum.inr 3) false false false
      (by decide +kernel))
    (dTriple hf m.h6241 (tile 33 0) (Sum.inl 6) (Sum.inr 1) (Sum.inr 2) false false false
      (by decide +kernel))
    (dCols hf m.h9313 (tile 33 0) (tile 97 0) (Sum.inl 6) (Sum.inl 6) (by decide +kernel))

lemma branch48 :
    (f (tile 48 0) (Sum.inr 0) = false ∧ f (tile 48 0) (Sum.inr 3) = false) ∨
    (f (tile 48 0) (Sum.inr 1) = false ∧ f (tile 48 0) (Sum.inr 2) = false) :=
  freePair (show f (tile 48 0) x = true from hc 6)
    (dTriple hf m.h265264 (tile 48 0) x (Sum.inr 0) (Sum.inr 1) true true true (by decide +kernel))
    (dTriple hf m.h267312 (tile 48 0) x (Sum.inr 0) (Sum.inr 2) true true true (by decide +kernel))
    (dTriple hf m.h272432 (tile 48 0) x (Sum.inr 3) (Sum.inr 1) true true true (by decide +kernel))
    (dTriple hf m.h274480 (tile 48 0) x (Sum.inr 3) (Sum.inr 2) true true true (by decide +kernel))

lemma dpin52_4 : f (tile 52 0) (Sum.inl 2) = true :=
  forceBit (branch48 m hf hc)
    (dTriple hf m.h9268 (tile 48 0) (Sum.inl 2) (Sum.inr 0) (Sum.inr 3) true false false
      (by decide +kernel))
    (dTriple hf m.h6196 (tile 48 0) (Sum.inl 2) (Sum.inr 1) (Sum.inr 2) true false false
      (by decide +kernel))
    (dCols hf m.h9268 (tile 48 0) (tile 52 0) (Sum.inl 2) (Sum.inl 2) (by decide +kernel))

lemma dpin112_64 : f (tile 112 0) (Sum.inl 6) = false :=
  forceBit (branch48 m hf hc)
    (dTriple hf m.h9328 (tile 48 0) (Sum.inl 6) (Sum.inr 0) (Sum.inr 3) false false false
      (by decide +kernel))
    (dTriple hf m.h6256 (tile 48 0) (Sum.inl 6) (Sum.inr 1) (Sum.inr 2) false false false
      (by decide +kernel))
    (dCols hf m.h9328 (tile 48 0) (tile 112 0) (Sum.inl 6) (Sum.inl 6) (by decide +kernel))

lemma branch96 :
    (f (tile 96 0) (Sum.inr 0) = false ∧ f (tile 96 0) (Sum.inr 3) = false) ∨
    (f (tile 96 0) (Sum.inr 1) = false ∧ f (tile 96 0) (Sum.inr 2) = false) :=
  freePair (show f (tile 96 0) x = true from hc 7)
    (dTriple hf m.h265312 (tile 96 0) x (Sum.inr 0) (Sum.inr 1) true true true (by decide +kernel))
    (dTriple hf m.h267360 (tile 96 0) x (Sum.inr 0) (Sum.inr 2) true true true (by decide +kernel))
    (dTriple hf m.h272480 (tile 96 0) x (Sum.inr 3) (Sum.inr 1) true true true (by decide +kernel))
    (dTriple hf m.h274528 (tile 96 0) x (Sum.inr 3) (Sum.inr 2) true true true (by decide +kernel))

lemma dpin97_1 : f (tile 97 0) (Sum.inl 0) = true :=
  forceBit (branch96 m hf hc)
    (dTriple hf m.h9313 (tile 96 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 3) true false false
      (by decide +kernel))
    (dTriple hf m.h6241 (tile 96 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) true false false
      (by decide +kernel))
    (dCols hf m.h9313 (tile 96 0) (tile 97 0) (Sum.inl 0) (Sum.inl 0) (by decide +kernel))

lemma dpin112_16 : f (tile 112 0) (Sum.inl 4) = false :=
  forceBit (branch96 m hf hc)
    (dTriple hf m.h9328 (tile 96 0) (Sum.inl 4) (Sum.inr 0) (Sum.inr 3) false false false
      (by decide +kernel))
    (dTriple hf m.h6256 (tile 96 0) (Sum.inl 4) (Sum.inr 1) (Sum.inr 2) false false false
      (by decide +kernel))
    (dCols hf m.h9328 (tile 96 0) (tile 112 0) (Sum.inl 4) (Sum.inl 4) (by decide +kernel))

lemma branch132 :
    (f (tile 132 0) (Sum.inr 0) = false ∧ f (tile 132 0) (Sum.inr 3) = false) ∨
    (f (tile 132 0) (Sum.inr 1) = false ∧ f (tile 132 0) (Sum.inr 2) = false) :=
  freePair (show f (tile 132 0) x = true from hc 8)
    (dTriple hf m.h265348 (tile 132 0) x (Sum.inr 0) (Sum.inr 1) true true true (by decide +kernel))
    (dTriple hf m.h267396 (tile 132 0) x (Sum.inr 0) (Sum.inr 2) true true true (by decide +kernel))
    (dTriple hf m.h272516 (tile 132 0) x (Sum.inr 3) (Sum.inr 1) true true true (by decide +kernel))
    (dTriple hf m.h274564 (tile 132 0) x (Sum.inr 3) (Sum.inr 2) true true true (by decide +kernel))

lemma dpin133_1 : f (tile 133 0) (Sum.inl 0) = true :=
  forceBit (branch132 m hf hc)
    (dTriple hf m.h9349 (tile 132 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 3) true false false
      (by decide +kernel))
    (dTriple hf m.h6277 (tile 132 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) true false false
      (by decide +kernel))
    (dCols hf m.h9349 (tile 132 0) (tile 133 0) (Sum.inl 0) (Sum.inl 0) (by decide +kernel))

lemma dpin388_256 : f (tile 388 0) (Sum.inl 8) = true :=
  forceBit (branch132 m hf hc)
    (dTriple hf m.h9604 (tile 132 0) (Sum.inl 8) (Sum.inr 0) (Sum.inr 3) true false false
      (by decide +kernel))
    (dTriple hf m.h6532 (tile 132 0) (Sum.inl 8) (Sum.inr 1) (Sum.inr 2) true false false
      (by decide +kernel))
    (dCols hf m.h9604 (tile 132 0) (tile 388 0) (Sum.inl 8) (Sum.inl 8) (by decide +kernel))

lemma branch258 :
    (f (tile 258 0) (Sum.inr 4) = false ∧ f (tile 258 0) (Sum.inr 7) = false) ∨
    (f (tile 258 0) (Sum.inr 5) = false ∧ f (tile 258 0) (Sum.inr 6) = false) :=
  freePair (show f (tile 258 0) x = true from hc 9)
    (dTriple hf m.h311554 (tile 258 0) x (Sum.inr 4) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h344322 (tile 258 0) x (Sum.inr 4) (Sum.inr 6) true true true (by decide +kernel))
    (dTriple hf m.h426242 (tile 258 0) x (Sum.inr 7) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h459010 (tile 258 0) x (Sum.inr 7) (Sum.inr 6) true true true (by decide +kernel))

lemma dpin266_8 : f (tile 266 0) (Sum.inl 3) = false :=
  forceBit (branch258 m hf hc)
    (dTriple hf m.h147722 (tile 258 0) (Sum.inl 3) (Sum.inr 4) (Sum.inr 7) false false false
      (by decide +kernel))
    (dTriple hf m.h98570 (tile 258 0) (Sum.inl 3) (Sum.inr 5) (Sum.inr 6) false false false
      (by decide +kernel))
    (dCols hf m.h147722 (tile 258 0) (tile 266 0) (Sum.inl 3) (Sum.inl 3) (by decide +kernel))

lemma dpin770_512 : f (tile 770 0) (Sum.inl 9) = false :=
  forceBit (branch258 m hf hc)
    (dTriple hf m.h148226 (tile 258 0) (Sum.inl 9) (Sum.inr 4) (Sum.inr 7) false false false
      (by decide +kernel))
    (dTriple hf m.h99074 (tile 258 0) (Sum.inl 9) (Sum.inr 5) (Sum.inr 6) false false false
      (by decide +kernel))
    (dCols hf m.h148226 (tile 258 0) (tile 770 0) (Sum.inl 9) (Sum.inl 9) (by decide +kernel))

lemma branch384 :
    (f (tile 384 0) (Sum.inr 4) = false ∧ f (tile 384 0) (Sum.inr 7) = false) ∨
    (f (tile 384 0) (Sum.inr 5) = false ∧ f (tile 384 0) (Sum.inr 6) = false) :=
  freePair (show f (tile 384 0) x = true from hc 10)
    (dTriple hf m.h311680 (tile 384 0) x (Sum.inr 4) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h344448 (tile 384 0) x (Sum.inr 4) (Sum.inr 6) true true true (by decide +kernel))
    (dTriple hf m.h426368 (tile 384 0) x (Sum.inr 7) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h459136 (tile 384 0) x (Sum.inr 7) (Sum.inr 6) true true true (by decide +kernel))

lemma dpin388_4 : f (tile 388 0) (Sum.inl 2) = true :=
  forceBit (branch384 m hf hc)
    (dTriple hf m.h147844 (tile 384 0) (Sum.inl 2) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h98692 (tile 384 0) (Sum.inl 2) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h147844 (tile 384 0) (tile 388 0) (Sum.inl 2) (Sum.inl 2) (by decide +kernel))

lemma dpin896_512 : f (tile 896 0) (Sum.inl 9) = false :=
  forceBit (branch384 m hf hc)
    (dTriple hf m.h148352 (tile 384 0) (Sum.inl 9) (Sum.inr 4) (Sum.inr 7) false false false
      (by decide +kernel))
    (dTriple hf m.h99200 (tile 384 0) (Sum.inl 9) (Sum.inr 5) (Sum.inr 6) false false false
      (by decide +kernel))
    (dCols hf m.h148352 (tile 384 0) (tile 896 0) (Sum.inl 9) (Sum.inl 9) (by decide +kernel))

lemma branch768 :
    (f (tile 768 0) (Sum.inr 4) = false ∧ f (tile 768 0) (Sum.inr 7) = false) ∨
    (f (tile 768 0) (Sum.inr 5) = false ∧ f (tile 768 0) (Sum.inr 6) = false) :=
  freePair (show f (tile 768 0) x = true from hc 11)
    (dTriple hf m.h312064 (tile 768 0) x (Sum.inr 4) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h344832 (tile 768 0) x (Sum.inr 4) (Sum.inr 6) true true true (by decide +kernel))
    (dTriple hf m.h426752 (tile 768 0) x (Sum.inr 7) (Sum.inr 5) true true true (by decide +kernel))
    (dTriple hf m.h459520 (tile 768 0) x (Sum.inr 7) (Sum.inr 6) true true true (by decide +kernel))

lemma dpin770_2 : f (tile 770 0) (Sum.inl 1) = true :=
  forceBit (branch768 m hf hc)
    (dTriple hf m.h148226 (tile 768 0) (Sum.inl 1) (Sum.inr 4) (Sum.inr 7) true false false
      (by decide +kernel))
    (dTriple hf m.h99074 (tile 768 0) (Sum.inl 1) (Sum.inr 5) (Sum.inr 6) true false false
      (by decide +kernel))
    (dCols hf m.h148226 (tile 768 0) (tile 770 0) (Sum.inl 1) (Sum.inl 1) (by decide +kernel))

lemma dpin896_128 : f (tile 896 0) (Sum.inl 7) = false :=
  forceBit (branch768 m hf hc)
    (dTriple hf m.h148352 (tile 768 0) (Sum.inl 7) (Sum.inr 4) (Sum.inr 7) false false false
      (by decide +kernel))
    (dTriple hf m.h99200 (tile 768 0) (Sum.inl 7) (Sum.inr 5) (Sum.inr 6) false false false
      (by decide +kernel))
    (dCols hf m.h148352 (tile 768 0) (tile 896 0) (Sum.inl 7) (Sum.inl 7) (by decide +kernel))

lemma pathConflict : False := by
  cases e0 : f (tile 7 0) (Sum.inl 3) with
  | false =>
    have e1 := row_step (dRows hf m.h143 (tile 7 0) (Sum.inl 3) (Sum.inl 7) false true (by decide +kernel)) e0
    have e2 := col_step (dCols hf m.h143 (tile 7 0) (tile 133 0) (Sum.inl 7) (Sum.inl 1) (by decide +kernel))
      (e1.trans (dpin133_128 m hf hc).symm) (dpin7_2 m hf hc)
    have e3 := row_step (dRows hf m.h391 (tile 133 0) (Sum.inl 1) (Sum.inl 8) false false (by decide +kernel)) e2
    have e4 := col_step (dCols hf m.h391 (tile 133 0) (tile 388 0) (Sum.inl 8) (Sum.inl 0) (by decide +kernel))
      (e3.trans (dpin388_256 m hf hc).symm) (dpin133_1 m hf hc)
    have e5 := row_step (dRows hf m.h901 (tile 388 0) (Sum.inl 0) (Sum.inl 9) false true (by decide +kernel)) e4
    have e6 := col_step (dCols hf m.h901 (tile 388 0) (tile 896 0) (Sum.inl 9) (Sum.inl 2) (by decide +kernel))
      (e5.trans (dpin896_512 m hf hc).symm) (dpin388_4 m hf hc)
    have e7 := row_step (dRows hf m.h902 (tile 896 0) (Sum.inl 2) (Sum.inl 1) false false (by decide +kernel)) e6
    have e8 := col_step (dCols hf m.h902 (tile 896 0) (tile 770 0) (Sum.inl 1) (Sum.inl 7) (by decide +kernel))
      (e7.trans (dpin770_2 m hf hc).symm) (dpin896_128 m hf hc)
    have e9 := row_step (dRows hf m.h906 (tile 770 0) (Sum.inl 7) (Sum.inl 3) true true (by decide +kernel)) e8
    have e10 := col_step (dCols hf m.h906 (tile 770 0) (tile 266 0) (Sum.inl 3) (Sum.inl 9) (by decide +kernel))
      (e9.trans (dpin266_8 m hf hc).symm) (dpin770_512 m hf hc)
    have e11 := row_step (dRows hf m.h782 (tile 266 0) (Sum.inl 9) (Sum.inl 2) true false (by decide +kernel)) e10
    have e12 := col_step (dCols hf m.h782 (tile 266 0) (tile 14 0) (Sum.inl 2) (Sum.inl 8) (by decide +kernel))
      (e11.trans (dpin14_4 m hf hc).symm) (dpin266_256 m hf hc)
    have e13 := row_step (dRows hf m.h271 (tile 14 0) (Sum.inl 8) (Sum.inl 0) false false (by decide +kernel)) e12
    have e14 := col_step (dCols hf m.h271 (tile 14 0) (tile 7 0) (Sum.inl 0) (Sum.inl 3) (by decide +kernel))
      (e13.trans (dpin7_1 m hf hc).symm) (dpin14_8 m hf hc)
    rw [e0] at e14
    contradiction
  | true =>
    have e1 := row_step (dRows hf m.h31 (tile 7 0) (Sum.inl 3) (Sum.inl 4) true true (by decide +kernel)) e0
    have e2 := col_step (dCols hf m.h31 (tile 7 0) (tile 22 0) (Sum.inl 4) (Sum.inl 0) (by decide +kernel))
      (e1.trans (dpin22_16 m hf hc).symm) (dpin7_1 m hf hc)
    have e3 := row_step (dRows hf m.h55 (tile 22 0) (Sum.inl 0) (Sum.inl 5) false false (by decide +kernel)) e2
    have e4 := col_step (dCols hf m.h55 (tile 22 0) (tile 52 0) (Sum.inl 5) (Sum.inl 1) (by decide +kernel))
      (e3.trans (dpin52_32 m hf hc).symm) (dpin22_2 m hf hc)
    have e5 := row_step (dRows hf m.h118 (tile 52 0) (Sum.inl 1) (Sum.inl 6) false true (by decide +kernel)) e4
    have e6 := col_step (dCols hf m.h118 (tile 52 0) (tile 112 0) (Sum.inl 6) (Sum.inl 2) (by decide +kernel))
      (e5.trans (dpin112_64 m hf hc).symm) (dpin52_4 m hf hc)
    have e7 := row_step (dRows hf m.h117 (tile 112 0) (Sum.inl 2) (Sum.inl 0) false false (by decide +kernel)) e6
    have e8 := col_step (dCols hf m.h117 (tile 112 0) (tile 97 0) (Sum.inl 0) (Sum.inl 4) (by decide +kernel))
      (e7.trans (dpin97_1 m hf hc).symm) (dpin112_16 m hf hc)
    have e9 := row_step (dRows hf m.h121 (tile 97 0) (Sum.inl 4) (Sum.inl 3) true false (by decide +kernel)) e8
    have e10 := col_step (dCols hf m.h121 (tile 97 0) (tile 41 0) (Sum.inl 3) (Sum.inl 6) (by decide +kernel))
      (e9.trans (dpin41_8 m hf hc).symm) (dpin97_64 m hf hc)
    have e11 := row_step (dRows hf m.h109 (tile 41 0) (Sum.inl 6) (Sum.inl 2) true false (by decide +kernel)) e10
    have e12 := col_step (dCols hf m.h109 (tile 41 0) (tile 13 0) (Sum.inl 2) (Sum.inl 5) (by decide +kernel))
      (e11.trans (dpin13_4 m hf hc).symm) (dpin41_32 m hf hc)
    have e13 := row_step (dRows hf m.h47 (tile 13 0) (Sum.inl 5) (Sum.inl 1) false false (by decide +kernel)) e12
    have e14 := col_step (dCols hf m.h47 (tile 13 0) (tile 7 0) (Sum.inl 1) (Sum.inl 3) (by decide +kernel))
      (e13.trans (dpin7_2 m hf hc).symm) (dpin13_8 m hf hc)
    rw [e0] at e14
    contradiction

end

lemma defectOf (m : Marks P) (f : MapK)
    (hf : ∀ s y p q, P s y p q → Onto (up f (tile s y) (bits p q)) (tile s y)) :
    ∃ i : Fin 12, f (pair i) x = false := by
  by_contra no
  exact pathConflict m (f := f) hf (fun i =>
    (by decide : ∀ b : Bool, b ≠ false → b = true) _ (fun h => no ⟨i,h⟩))

lemma defect (f : MapK)
    (hf : ∀ s y p q, Hole s y p q → Onto (up f (tile s y) (bits p q)) (tile s y)) :
    ∃ i : Fin 12, f (pair i) x = false :=
  defectOf holeMarks f hf

end
end SuffixDefect

theorem ample_suffix_bad_pair (P : ℕ → ℕ → ℕ → ℕ → Prop) (m : SuffixDefect.Marks P)
    (f : Finset SuffixMatrix.K → SuffixMatrix.K → Bool) (hf : SuffixDefect.Faces P f) :
    ∃ i : Fin 12, f (SuffixDefect.pair i) SuffixMatrix.x = false := by
  exact SuffixDefect.defectOf m f hf
