import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapWalkMajority
import AFTD.Kb.Tcs.KneserOverlapWalkLocal
import AFTD.Kb.Tcs.KneserOverlapWalkRatio

/-!
# kneser_weighted_walk_majority

Topic: combinatorics   Node: a69935c0a923

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Let 1≤k and 2k≤N. Take a finite collection of nonempty finite classes of integer walks from zero, with unit steps through N and a nonnegative real weight per class. Class i ends at a fixed nonpositive height and returns to zero at 2l(i) and 2r(i), where 0≤l(i)≤r(i)≤k. Through N, positive heights occur only strictly between these two times. From each walk the class must include every other unit walk from zero with those returns, identical from N onward and weakly lower outside the open interval. Suppose any two accepted walks, also when equal, have strictly positive sum at some common time through N. Then some odd time in 1,…,2k−1 gives at least as much total weight by accepting every walk positive there. Weights count memberships in each class separately.
-/

open Finset in
theorem kneser_weighted_walk_majority {ι : Type*} [Fintype ι] {N k : ℕ}
    (hk : 0 < k) (hN : 2*k ≤ N)
    (S : ι → Finset (ℕ → ℤ)) (l r : ι → ℕ) (c : ι → ℕ)
    (w : ι → ℝ) (F : (ℕ → ℤ) → Prop) [DecidablePred F]
    (mass : ∀ i, 0 ≤ w i) (ne : ∀ i, (S i).Nonempty)
    (ends : ∀ i, l i ≤ r i ∧ r i ≤ k)
    (walk : ∀ i, ∀ x ∈ S i, x 0 = 0 ∧ x (2*l i) = 0 ∧ x (2*r i) = 0 ∧
      x N = -(c i : ℤ) ∧ (∀ t < N, x (t+1) = x t + 1 ∨ x (t+1) = x t - 1) ∧
      ∀ t ≤ N, 0 < x t → 2*l i < t ∧ t < 2*r i)
    (closed : ∀ i, ∀ x ∈ S i, ∀ y : ℕ → ℤ,
      y 0 = 0 → y (2*l i) = 0 → y (2*r i) = 0 → (∀ t ≥ N, y t = x t) →
      (∀ t < N, y (t+1) = y t + 1 ∨ y (t+1) = y t - 1) →
      (∀ t ≤ N, t ≤ 2*l i ∨ 2*r i ≤ t → y t ≤ x t) → y ∈ S i)
    (hit : ∀ i, ∀ x ∈ S i, F x → ∀ j, ∀ y ∈ S j, F y →
      ∃ t ≤ N, 0 < x t + y t) :
    ∃ t < k, (∑ i, w i * ((S i).filter F).card) ≤
      ∑ i, w i * ((S i).filter fun x => 0 < x (2*t+1)).card := by
  classical
  let flip (i : ι) (x : ℕ → ℤ) (t : ℕ) :=
    if 2*l i < t ∧ t < 2*r i then -x t else x t
  have d (i) : l i ≤ r i ∧ r i ≤ k ∧ 2*r i ≤ N :=
    ⟨(ends i).1,(ends i).2,by have := ends i; omega⟩
  have W (i) (x) (hx : x ∈ S i) : x 0 = 0 ∧ x (2*l i) = 0 ∧ x (2*r i) = 0 ∧
      (∀ t < N, x (t+1) = x t + 1 ∨ x (t+1) = x t - 1) ∧
      ∀ t ≤ N, 0 < x t → 2*l i < t ∧ t < 2*r i :=
    ⟨(walk i x hx).1,(walk i x hx).2.1,(walk i x hx).2.2.1,(walk i x hx).2.2.2.2⟩
  have sym (i) (x) (hx : x ∈ S i) : flip i x ∈ S i ∧ flip i (flip i x) = x ∧
      ∀ t ≤ N, flip i x t = if 2*l i < t ∧ t < 2*r i then -x t else x t := by
    refine ⟨?_,?_,fun _ _ => rfl⟩
    · obtain ⟨e₀,el,er,step,_⟩ := W i x hx
      have bound := d i
      refine closed i x hx (flip i x) (by simp [flip,e₀]) (by simp [flip,el])
        (by simp [flip,er]) ?_ ?_ ?_
      · intro t ht
        exact if_neg (by omega)
      · intro t ht
        have s := step t ht
        have a : t = 2*l i → x t = 0 := fun h => h.symm ▸ el
        have b : t+1 = 2*r i → x (t+1) = 0 := fun h => h.symm ▸ er
        unfold flip
        split_ifs <;> omega
      · intro t ht he
        unfold flip
        split <;> omega
    · funext t
      unfold flip
      split_ifs <;> simp
  apply kneser_overlap_walk_majority (N := N) hk S (fun x => x) F l r w flip mass ne d
    (fun i x hx => ⟨(W i x hx).1,(W i x hx).2.1,(W i x hx).2.2.2⟩) sym hit
  intro i j sep t ht st endi x hx y hy same
  let C (i : ι) (t : ℕ) (x : ℕ → ℤ) :=
    (S i).filter fun y => ∀ u ∈ range (t+1), (y u).natAbs = (x u).natAbs
  let A (i : ι) (t : ℕ) (x : ℕ → ℤ) :=
    (C i t x).filter fun y => (y t).natAbs < (y (t+1)).natAbs
  change (A i t x).card * (C j t y).card ≤ (A j t y).card * (C i t x).card
  let z := (x t).natAbs
  change (x t).natAbs = (y t).natAbs at same
  by_cases zero : z = 0
  · have out (i) (v : ℕ → ℤ) (ev : (v t).natAbs = 0) :
        A i t v = C i t v := by
      refine filter_true_of_mem fun u hu => ?_
      simp only [C,mem_filter] at hu
      have e : (u t).natAbs = (v t).natAbs := hu.2 t (mem_range.mpr (by omega))
      have := (W i u hu.1).2.2.2.1 t ht
      change (u t).natAbs < (u (t+1)).natAbs
      omega
    rw [out i x zero,out j y (same.symm.trans zero),mul_comm]
  have hz : 0 < z := Nat.pos_of_ne_zero zero
  let m := 2*r i-t
  have hm : t+m = 2*r i := by unfold m; omega
  have hm' : 0 < m := by omega
  have stop := d i
  have left : 2 * (m : ℤ) * (A i t x).card ≤ (C i t x).card * ((m : ℤ)-z) :=
    kneser_overlap_walk_local (l := 2*l i) (r := 2*r i) (N := N) (t := t)
      (m := m) (S i) 0 z true (by omega) stop.2.2 ht hm' (by omega)
      (by simp only [if_true]; exact ⟨st,hm,True.intro⟩) hz (W i) (closed i) x rfl
      (fun u hu => by rw [hm,(W i u hu).2.2.1]; simp)
  have sep' : ∃ n b : ℕ, m ≤ n ∧ t+n ≤ N ∧ (t+n = 2*l j ∨ 2*r j ≤ t) ∧
      ∀ v ∈ S j, v (t+n) = -(b : ℤ) := by
    have dj := d j
    rcases sep with a|b
    · refine ⟨2*l j-t,0,by omega,by omega,Or.inl (by omega),fun v hv => ?_⟩
      rw [show t+(2*l j-t)=2*l j by omega,(W j v hv).2.1]
      simp
    · refine ⟨N-t,c j,by omega,by omega,Or.inr (by omega),fun v hv => ?_⟩
      rw [show t+(N-t)=N by omega]
      exact (walk j v hv).2.2.2.1
  obtain ⟨n,b,mn,tn,loc,last⟩ := sep'
  have dj := d j
  have right : (C j t y).card * ((n : ℤ)-z) ≤ 2 * (n : ℤ) * (A j t y).card :=
    kneser_overlap_walk_local (l := 2*l j) (r := 2*r j) (N := N) (t := t)
      (m := n) (S j) b z false (by omega) dj.2.2 ht (by omega) tn
      (by simpa using loc) hz (W j) (closed j) y same.symm last
  exact kneser_overlap_walk_ratio hm' mn left right
