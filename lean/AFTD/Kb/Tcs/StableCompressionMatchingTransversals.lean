import AFTD.Prelude
import AFTD.Kb.Tcs.StableCompressionAdaptivePair
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.G

/-!
# stable_compression_matching_transversals

Topic: learning   Node: ef5025529125

Provenance: helper lemma. OP-3800. Sufficient condition for simultaneous use of stable_compression_adaptive_pair in the pairing strategy.

Let X,I be finite types, H a binary class on X, U a finite subset of X and k a natural number. Suppose the family of pairs (p i false, p i true) indexed by I has distinct endpoints within each pair and covers every point outside U. Pairs may overlap. Suppose the projection of H on U has a stable learner of size k+1. For all maps a,b from I to Bool, assume that the projection on U of the concepts h in H satisfying h(p i (a i)) = b i for every i admits a stable learner of size k. Then H has a stable learner of size k+|I|. A stable learner of size k assigns one total Boolean prediction to each finite labeled sample. On every sample S realizable by the class it agrees with S, and some C ⊆ S of size at most k keeps the entire prediction fixed on every intermediate sample R with C ⊆ R ⊆ S. Predictions need not belong to the class.
-/

set_option maxHeartbeats 3100000
set_option maxRecDepth 3000

namespace StableBranch
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I] (U : Finset X) (p : I → Bool → X)

def branches (p : I → Bool → X) (S : Samp X) (i : I) := key (p i false) (p i true) S
abbrev Token (I X : Type*) := I → Option (X × Bool)
def marks (a : Token I X) := univ.biUnion (fun i => mark (a i))
def touchedSet (a : Token I X) := univ.filter fun i => a i ≠ none
def answers (a : Token I X) (z : X) :=
  if h : ∃ i, z=p i false ∨ z=p i true then
    front (p h.choose false) (p h.choose true) (a h.choose) z
  else false

lemma count (a : Token I X) : (marks a).card ≤ (touchedSet a).card := by
  have same : marks a = (touchedSet a).biUnion (fun i => mark (a i)) := by
    ext z
    simp only [marks,touchedSet,mem_biUnion,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ => ⟨i,fun n => by rw [n] at h; exact notMem_empty _ h,h⟩,
      fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
  rw [same]
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ touchedSet a, 1 := sum_le_sum (fun i _ => by cases a i <;> simp [mark])
    _ = _ := by simp

def slice (H : Set (X → Bool)) (a : Token I X) :=
  {h ∈ H | ∀ i, ∀ e, a i=some e → h e.1=e.2}

def charge (a : Token I X) (k : ℕ) := if ∀ i,a i≠none then k else k+1

lemma budget (a : Token I X) (k : ℕ) : (marks a).card + charge a k ≤ k + Fintype.card I := by
  have m := count a
  have h := card_le_univ (touchedSet a)
  unfold charge
  split
  · omega
  next s =>
    push Not at s
    obtain ⟨i,v⟩ := s
    have r : (touchedSet a).card < (univ : Finset I).card :=
      card_lt_card ⟨subset_univ _,fun g => (mem_filter.mp (g (mem_univ i))).2 v⟩
    rw [card_univ] at r
    omega

end
end StableBranch

open StableBranch Finset in
open scoped Classical in
theorem stable_compression_matching_transversals {X I : Type*} [Fintype X] [Fintype I]
    (H : Set (X → Bool)) (U : Finset X) (p : I → Bool → X)
    (distinct : ∀ i,p i false ≠ p i true)
    (cover : ∀ z,z∉U → ∃ i,z=p i false ∨ z=p i true)
    (k : ℕ) (all : has_stable_sample_compression (U.restrict '' H) (k+1))
    (each : ∀ a b : I → Bool, has_stable_sample_compression
      (U.restrict '' {h ∈ H | ∀ i,h (p i (a i)) = b i}) k) :
    has_stable_sample_compression H (k+Fintype.card I) := by
  let ok := fun a : Token I X => ∀ i e,a i=some e → e.1=p i false ∨ e.1=p i true
  let K := fun a : Token I X =>
    if ∀ i,a i≠none then (if ok a then U.restrict '' slice H a else ∅) else U.restrict '' H
  apply glue H U _ (branches p) marks (answers p) K (fun a => charge a k)
  · intro a
    by_cases u : ∀ i,a i≠none
    · by_cases v : ok a
      · have g (i : I) : ∃ w t : Bool,a i=some (p i w,t) := by
          obtain ⟨⟨z,t⟩,h⟩ := Option.ne_none_iff_exists'.mp (u i)
          rcases v i _ h with q|q
          · exact ⟨false,t,by change z=_ at q; rwa [←q]⟩
          · exact ⟨true,t,by change z=_ at q; rwa [←q]⟩
        choose w t ht using g
        have eq : slice H a = {h ∈ H | ∀ i,h (p i (w i)) = t i} := by
          ext h
          exact ⟨fun l => ⟨l.1,fun i => l.2 i _ (ht i)⟩, fun l => ⟨l.1,by
            intro i e he
            rw [ht i,Option.some.injEq] at he
            subst e
            exact l.2 i⟩⟩
        simpa only [K,if_pos v,charge,if_pos u,eq] using each w t
      · simp only [K,if_neg v,charge,if_pos u]
        exact ⟨fun _ _ => false,fun S h => by obtain ⟨g,hg,_⟩ := h; contradiction⟩
    · simpa [K,charge,u] using all
  intro S h hh m
  have q (i : I) := key_ok (p i false) (p i true) (distinct i) S h m
  refine ⟨?_,?_,?_,?_,budget _ k⟩
  · intro z hz
    obtain ⟨i,_,g⟩ := mem_biUnion.mp hz
    exact (q i).1 g
  · intro R r t
    funext i
    exact (q i).2.1 R (fun z hz => r (mem_biUnion.mpr ⟨i,mem_univ _,hz⟩)) t
  · intro z hz n
    unfold answers
    rw [dif_pos (cover _ n)]
    exact (q _).2.2.1 z hz (cover _ n).choose_spec
  · unfold K
    split
    · have o : ok (branches p S) := fun i e w => ((q i).2.2.2 e w).1
      rw [if_pos o]
      exact ⟨h,⟨hh,fun i e w => ((q i).2.2.2 e w).2⟩,rfl⟩
    exact ⟨h,hh,rfl⟩
