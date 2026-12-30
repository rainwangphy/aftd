import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapWalkEncode
import AFTD.Kb.Tcs.KneserOverlapPrefixMajority

/-!
# kneser_overlap_set_majority

Topic: combinatorics   Node: ee2ae17e3272

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

A finite domain D consists of pairs of a label and a subset of [0,N). For each occurring label, all subsets of a fixed rank at most k avoiding a prescribed initial interval occur. Assume 0<2k≤N. Suppose for every two pairs of a subfamily B, including an equal pair, there is t≤N where the two subsets together have more than t elements counted with multiplicities in the first t positions. Then at some odd prefix of length 2j+1 below 2k, at least |B| pairs of D have more than j elements in that prefix.
-/

open Finset in
theorem kneser_overlap_set_majority {ι : Type*} {N k : ℕ} (hk : 0 < k) (hn : 2*k ≤ N)
    (D B : Finset (ι × Finset ℕ)) (sub : B ⊆ D) (p a : ι → ℕ)
    (legal : ∀ x ∈ D, a x.1 ≤ k ∧ p x.1 ≤ N ∧ x.2 ⊆ range N ∧
      x.2.card = a x.1 ∧ ∀ i ∈ x.2, p x.1 ≤ i)
    (full : ∀ x ∈ D, ∀ U ⊆ range N, U.card = a x.1 →
      (∀ i ∈ U, p x.1 ≤ i) → (x.1,U) ∈ D)
    (hit : ∀ x ∈ B, ∀ y ∈ B, ∃ t ≤ N, t < (x.2 ∩ range t).card + (y.2 ∩ range t).card) :
    ∃ t < k, B.card ≤ (D.filter fun x => t < (x.2 ∩ range (2*t+1)).card).card := by
  classical
  let P (T : Finset ℕ) (j : ℕ) := 2*((T ∩ range j).card : ℤ) - j
  obtain ⟨step,inj,make⟩ := kneser_overlap_walk_encode N
  have initial (T : Finset ℕ) (m i : ℕ) (lt : ∀ j ∈ T, m ≤ j) (hi : i ≤ m) :
      P T i = -(i : ℤ) := by
    have e : T ∩ range i = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      exact disjoint_left.mpr (fun j hj h => by have := lt j hj; have := mem_range.mp h; omega)
    simp [P,e]
  have finish (T : Finset ℕ) (ht : T ⊆ range N) (i) (hi : N ≤ i) :
      P T i = 2*(T.card : ℤ)-i := by
    have sub : T ⊆ range i := Subset.trans ht (range_mono hi)
    rw [show P T i = 2*((T ∩ range i).card : ℤ) - i by rfl,inter_eq_left.mpr sub]
  let c (i) := N-2*a i
  have proper (x) (hx : x ∈ D) : N ≤ 2*k+c x.1 ∧ p x.1 ≤ N ∧
      P x.2 0 = 0 ∧ P x.2 N = -(c x.1 : ℤ) ∧
      (∀ t < N, P x.2 (t+1) = P x.2 t+1 ∨ P x.2 (t+1) = P x.2 t-1) ∧
      ∀ t ≤ p x.1, P x.2 t = -(t : ℤ) := by
    obtain ⟨ak,pn,tn,eq,lo⟩ := legal x hx
    refine ⟨by unfold c; omega,pn,(step x.2).1,?_,?_,fun t ht => initial _ _ _ lo ht⟩
    · rw [finish _ tn N le_rfl,eq]
      unfold c
      omega
    · intro t _
      have e : P x.2 (t+1) = P x.2 t + (if t ∈ x.2 then 1 else -1) := (step x.2).2 t
      split at e <;> omega
  have lift (x) (hx : x ∈ D) (v : ℕ → ℤ) (vz : v 0 = 0)
      (vn : ∀ t ≥ N, v t = P x.2 t)
      (vs : ∀ t < N, v (t+1) = v t+1 ∨ v (t+1) = v t-1)
      (vp : ∀ t ≤ p x.1, v t = -(t : ℤ)) :
      ∃ y ∈ D, y.1 = x.1 ∧ P y.2 = v := by
    obtain ⟨_,pn,tn,eq,_⟩ := legal x hx
    have final (j : ℕ) (hj : N ≤ j) : v j = v N - ((j : ℤ) - N) := by
      rw [vn j hj,vn N le_rfl,finish _ tn _ hj,finish _ tn _ le_rfl]
      omega
    obtain ⟨U,us,up⟩ := make v vz vs final
    change P U = v at up
    have sz : U.card = a x.1 := by
      have e := vn N le_rfl
      rw [← up,finish U us _ le_rfl,finish _ tn _ le_rfl] at e
      omega
    have low (i) (hi : i ∈ U) : p x.1 ≤ i := by
      by_contra! small
      have e := vp (i+1) small
      rw [← up] at e
      have pos : 0 < (U ∩ range (i+1)).card :=
        card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,mem_range.mpr (by omega)⟩⟩
      unfold P at e
      omega
    exact ⟨(x.1,U),full x hx U us sz low,rfl,up⟩
  have cross (x) (hx : x ∈ B) (y) (hy : y ∈ B) :
      ∃ t ≤ N, 0 < P x.2 t + P y.2 t := by
    obtain ⟨t,ht,h⟩ := hit x hx y hy
    exact ⟨t,ht,by unfold P; omega⟩
  obtain ⟨t,ht,top⟩ := kneser_overlap_prefix_majority hk hn D B sub Prod.fst
    (fun x => P x.2) p c (fun x _ y _ e d => Prod.ext e (inj x.2 y.2 d))
    proper lift cross
  refine ⟨t,ht,top.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hx,lt⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by unfold P at lt; omega⟩
