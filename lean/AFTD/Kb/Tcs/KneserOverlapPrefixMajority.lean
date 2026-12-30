import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapFiberMajority
import AFTD.Kb.Tcs.KneserOverlapWalkSpan
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_overlap_prefix_majority

Topic: combinatorics   Node: 5d6e63e679bf

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Suppose a finite domain is partitioned into classes, each consisting of all unit walks from zero to −c through N beginning with p prescribed down steps. The nonnegative integers c,p may depend on the class, with p≤N and 2k≤N≤2k+c for fixed k>0. Formally an item is determined by its class and trajectory, and every walk with the same start, prescribed prefix, and same values from N onward has a representative in that class. If a subset consists of walks any two of which have positive sum somewhere through N, some common odd time below 2k is positive for at least as many items of the domain.
-/

open Finset in
theorem kneser_overlap_prefix_majority {Ω ι : Type*} {N k : ℕ} (hk : 0 < k) (hn : 2*k ≤ N)
    (D B : Finset Ω) (sub : B ⊆ D) (I : Ω → ι) (P : Ω → ℕ → ℤ)
    (p c : ι → ℕ)
    (inj : ∀ x ∈ D, ∀ y ∈ D, I x = I y → P x = P y → x = y)
    (walk : ∀ x ∈ D, N ≤ 2*k+c (I x) ∧ p (I x) ≤ N ∧ P x 0 = 0 ∧ P x N = -(c (I x) : ℤ) ∧
      (∀ t < N, P x (t+1) = P x t + 1 ∨ P x (t+1) = P x t - 1) ∧
      ∀ t ≤ p (I x), P x t = -(t : ℤ))
    (closed : ∀ x ∈ D, ∀ v : ℕ → ℤ,
      v 0 = 0 → (∀ t ≥ N, v t = P x t) →
      (∀ t < N, v (t+1) = v t + 1 ∨ v (t+1) = v t - 1) →
      (∀ t ≤ p (I x), v t = -(t : ℤ)) → ∃ y ∈ D, I y = I x ∧ P y = v)
    (hit : ∀ x ∈ B, ∀ y ∈ B, ∃ t ≤ N, 0 < P x t + P y t) :
    ∃ t < k, B.card ≤ (D.filter fun x => 0 < P x (2*t+1)).card := by
  classical
  let ok (x : Ω) (u : ℕ × ℕ) := u.1 ≤ u.2 ∧ u.2 ≤ k ∧
    P x (2*u.1) = 0 ∧ P x (2*u.2) = 0 ∧
    (p (I x) = 0 → u.1 = 0) ∧ (u.2 = 0 ∨ p (I x) ≤ 2*u.1) ∧
    ∀ t ≤ N, 0 < t → 0 ≤ P x t → 2*u.1 ≤ t ∧ t ≤ 2*u.2
  have unique (x) (hx : x ∈ D) : ∃! u, ok x u := by
    obtain ⟨b,_,z,n,s,f⟩ := walk x hx
    exact kneser_overlap_walk_span hn b _ z n s f
  have choices (x) : ∃ u, x ∈ D → ok x u := by
    by_cases hx : x ∈ D
    · obtain ⟨u,hu,_⟩ := unique x hx
      exact ⟨u,fun _ => hu⟩
    exact ⟨(0,0),fun h => (hx h).elim⟩
  choose span valid using choices
  let T (x : Ω) := (I x,span x)
  refine kneser_overlap_fiber_majority hk hn D B sub T P
    (fun i => i.2.1) (fun i => i.2.2) (fun i => c i.1)
    (fun x hx y hy h => inj x hx y hy (congrArg Prod.fst h)) ?_ ?_ hit
  · intro x hx
    obtain ⟨_,_,z,n,s,_⟩ := walk x hx
    obtain ⟨lr,rk,el,er,_,_,b⟩ := valid x hx
    refine ⟨lr,rk,z,el,er,n,s,?_⟩
    intro t ht h
    change 2*(span x).1 < t ∧ t < 2*(span x).2
    have tp : 0 < t := by
      by_contra! e
      rw [show t = 0 by omega,z] at h
      omega
    have cmp := b t ht tp h.le
    have a : t ≠ 2*(span x).1 := by intro e; rw [e,el] at h; omega
    have d : t ≠ 2*(span x).2 := by intro e; rw [e,er] at h; omega
    omega
  intro x hx v vz vl vr vn vs le
  obtain ⟨_,pn,_,_,_,first⟩ := walk x hx
  obtain ⟨lr,rk,el,er,pz,st,ub⟩ := valid x hx
  change ∀ t ≤ N, t ≤ 2*(span x).1 ∨ 2*(span x).2 ≤ t → v t ≤ P x t at le
  have first' (t) (ht : t ≤ p (I x)) : v t = -(t : ℤ) := by
    have low (a : ℕ) (ha : a ≤ N) : -(a : ℤ) ≤ v a := by
      induction a with
      | zero => simp [vz]
      | succ a ih =>
        have := ih (by omega)
        have := vs a ha
        omega
    have h := low t (by omega)
    have d := le t (by omega) (by omega)
    rw [first t ht] at d
    omega
  obtain ⟨y,hy,e,ve⟩ := closed x hx v vz vn vs first'
  have alt : ok y (span x) := by
    unfold ok
    rw [e,ve]
    refine ⟨lr,rk,vl,vr,pz,st,?_⟩
    intro t ht pt h
    by_cases side : t ≤ 2*(span x).1 ∨ 2*(span x).2 ≤ t
    · exact ub t ht pt (h.trans (le t ht side))
    omega
  exact ⟨y,hy,Prod.ext e ((unique y hy).unique (valid y hy) alt),ve⟩
