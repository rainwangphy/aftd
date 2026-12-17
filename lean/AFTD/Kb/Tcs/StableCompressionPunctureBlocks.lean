import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.G

/-!
# stable_compression_puncture_blocks

Topic: learning   Node: 5387092e9354

Provenance: helper lemma. OP-3800. AFTD question motivated by arXiv:2612.23478, Lemma 39 and Theorem 2, and arXiv:2612.21318, Proposition 2. A counted direction brings its entire block with it. On a full word with a stable certificate, each block incident to the uncovered coordinates equals their set. An extra direction would have a block meeting that set, which would force the direction into it.

On 2p+1 coordinates assume the learner is consistent and stable with budget p on every sample obtained by omitting one coordinate. For a word w count the coordinates i for which deleting i predicts w. This count is zero or at least p+1. If w has a set of at least p+1 directions where any pair of deletions predicts w, then the count is nonzero and any two counted deletions together also predict w.
-/

open Finset
namespace StablePuncture
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {p : ℕ} {A : Learner X}

lemma capture (hn : Fintype.card X=2*p+1) (a : Good A p) (w : Word X) (i j : X)
    (m : j ∈ block A w i) : onPair A w i j=out A w i :=
  (stable_compression_puncture_saturation hn a w i).2 {i,j} (by simp) (by
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · simp
    rwa [mem_singleton.mp h])
lemma counted (hn : Fintype.card X=2*p+1) (a : Good A p) (w : Word X) (i j : X)
    (e : onPair A w i j=w) : i ∈ dirs A w ∧ j ∈ block A w i := by
  have m : j ∈ block A w i := by simp [e]
  exact ⟨(mem_dirs _ _ _).mpr ((capture hn a w i j m).symm.trans e),m⟩
lemma inside (hn : Fintype.card X=2*p+1) (a : Good A p) (w : Word X)
    {i : X} (hi : i ∈ dirs A w) : block A w i ⊆ dirs A w := by
  intro j hj
  have t := (capture hn a w i j hj).trans ((mem_dirs _ _ _).mp hi)
  exact (counted hn a w j i ((onSwap _ _ _ _).trans t)).1

lemma agreeAll (hn : Fintype.card X=2*p+1) (a : Good A p) (w : Word X)
    (f : Full A p w) : (dirs A w).Nonempty ∧ ∀ i ∈ dirs A w, ∀ j ∈ dirs A w, onPair A w i j=w := by
  obtain ⟨K,hK,cl⟩ := f
  have sub (j : X) (hj : j ∈ K) : block A w j ⊆ K := by
    have t : K ⊆ block A w j := fun i hi => (counted hn a w j i (cl j hj i hi)).2
    rw [eq_of_subset_of_card_le t ((stable_compression_puncture_saturation hn a w j).1.le.trans hK)]
  have inv : dirs A w ⊆ K := by
    intro i hi
    have u := card_union_add_card_inter (block A w i) K
    have v := card_le_univ (block A w i ∪ K)
    rw [(stable_compression_puncture_saturation hn a w i).1] at u
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (block A w i ∩ K).card by omega)
    obtain ⟨m,jk⟩ := mem_inter.mp hj
    have e := (capture hn a w i j m).trans ((mem_dirs _ _ _).mp hi)
    exact sub j jk (counted hn a w j i ((onSwap _ _ _ _).trans e)).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<K.card by omega)
  exact ⟨⟨i,(counted hn a w i i (cl i hi i hi)).1⟩,fun j hj k hk => cl j (inv hj) k (inv hk)⟩

lemma out_flip (a : Good A p) (w : Word X) (i : X) :
    i ∈ dirs A (flip i w) ↔ i ∉ dirs A w := by
  have s : out A (flip i w) i=out A w i := by
    unfold out;rw [cut_flip _ (mem_singleton_self i)]
  rw [mem_dirs,s,mem_dirs]
  constructor
  · intro e g
    have z := congrFun (e.symm.trans g) i
    rw [same] at z
    cases e₀ : w i <;> simp [e₀] at z
  intro ne
  funext j
  by_cases e : j=i
  · subst j
    rw [same]
    have r : out A w i i≠w i := by
      intro r
      apply ne
      exact funext fun j => if h : j=i then h.symm ▸ r else (a w i).1 j h
    revert r;cases out A w i i <;> cases w i <;> decide
  rw [other e,(a w i).1 j e]
end
end StablePuncture

open StablePuncture in

theorem stable_compression_puncture_blocks {X : Type*} [Fintype X] {p : ℕ}
    (hn : Fintype.card X=2*p+1) {A : Learner X} (a : Good A p) :
    (∀ w, (dirs A w).Nonempty → p+1≤(dirs A w).card) ∧
    (∀ w, Full A p w → (dirs A w).Nonempty ∧
      ∀ i ∈ dirs A w, ∀ j ∈ dirs A w, onPair A w i j=w) := by
  refine ⟨?_,fun w h => agreeAll hn a w h⟩
  rintro w ⟨i,hi⟩
  rw [← (stable_compression_puncture_saturation hn a w i).1]
  exact card_le_card (inside hn a w hi)
