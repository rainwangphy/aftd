import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapForcedDefect

/-!
# kneser_overlap_defect_triples

Topic: combinatorics   Node: 8dac4691dcd9

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Minimal deficient sets for last-visit disjointness charges. Experiment 94620.

On triples of [0,7), reject those with total weight at most two for weights (2,1,1,1,0,0,0). Let D be the rejected triples. Counting disjointness neighbors inside D, the 13 triples with at most one of the first four points have just nine neighbors. Every subfamily of D with size at least four more than its neighborhood contains two triples meeting in exactly one point.
-/

open Finset in
theorem kneser_overlap_defect_triples :
    let K := (range 7).powersetCard 3
    let D := K.filter fun X => (if 0 ∈ X then 1 else 0) + (X ∩ range 4).card ≤ 2
    let X := D.filter fun T => (T ∩ range 4).card ≤ 1
    let n (W : Finset (Finset ℕ)) := (D.filter fun y => ∃ x ∈ W, Disjoint x y).card
    X.card = 13 ∧ n X = 9 ∧
    ∀ W ⊆ D, n W + 4 ≤ W.card →
      ∃ x ∈ W, ∃ y ∈ W, (x ∩ y).card = 1 := by
  intro K D X n
  let p : Finset ℕ := {0,4,5}
  let q : Finset ℕ := {1,5,6}
  let f (y : Finset ℕ) := range 7 \ insert 0 y
  let g (y : Finset ℕ) := if f y = q then ({0,5,6} : Finset ℕ) else f y
  have test : X.card = 13 ∧ n X = 9 ∧ (D \ X).card = 9 ∧ p ∈ X ∧ q ∈ X ∧
      (p ∩ q).card = 1 ∧
      (∀ y ∈ D \ X, f y ∈ X.erase p ∧ Disjoint y (f y)) ∧
      (∀ x ∈ D \ X, ∀ y ∈ D \ X, f x = f y → x = y) ∧
      (∀ y ∈ D \ X, g y ∈ X.erase q ∧ Disjoint y (g y)) ∧
      (∀ x ∈ D \ X, ∀ y ∈ D \ X, g x = g y → x = y) := by
    unfold n X D K g f p q
    decide +kernel
  obtain ⟨sz,c,t,hp,hq,o,a,b,d,e⟩ := test
  refine ⟨sz,c,?_⟩
  intro W ws ht
  have h : n W + X.card ≤ (D \ X).card + W.card := by omega
  have force := kneser_overlap_forced_defect D X (filter_subset _ _) Disjoint
    (fun x y h => h.symm)
  exact ⟨p,force p hp f a b W ws h,q,force q hq g d e W ws h,o⟩
