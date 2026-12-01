import AFTD.Prelude

/-!
# cube_rips_antipodal_matching_exists

Topic: combinatorics   Node: f050437c7207

Provenance: helper lemma. https://arxiv.org/html/2611.20820v1, Theorem 3.2, coordinate subcube matching construction.

For every pair of natural numbers r<n, the binary n-cube contains pairs indexed by r-bit words. Each pair has distance greater than r, and every choice of endpoints from distinct pairs has distance at most r.
-/

namespace CubeMatchingObstruction

private def pad {s n : ℕ} (x : Fin s → Bool) (i : Fin n) : Bool :=
  if hi : i.val < s then x ⟨i.val,hi⟩ else false

private theorem pad_dist {s n : ℕ} (hs : s ≤ n) (x y : Fin s → Bool) :
    hammingDist (pad (n := n) x) (pad y) = hammingDist x y := by
  classical
  unfold hammingDist
  apply Eq.symm
  apply Finset.card_bij (fun i _ => Fin.castLE hs i)
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [pad,Fin.castLE,i.isLt] using (Finset.mem_filter.mp hi).2
  · intro i _ j _ eq
    exact Fin.ext (congrArg (fun z : Fin n => z.val) eq)
  · intro i hi
    have neq := (Finset.mem_filter.mp hi).2
    by_cases h : i.val < s
    · exact ⟨⟨i.val,h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [pad,h] using neq⟩,Fin.ext rfl⟩
    · simp [pad,h] at neq

private def endpoint {r : ℕ} (x : Fin r → Bool) (b : Bool) : Fin (r+1) → Bool :=
  Fin.cons b (fun j => xor b (x j))

private theorem close_of_not_opposite {s : ℕ} {x y : Fin (s+1) → Bool}
    (h : ¬∀ i, x i ≠ y i) : hammingDist x y ≤ s := by
  classical
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hsub : (Finset.univ.filter (fun j => x j ≠ y j)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun e => by
      have hm : i ∈ Finset.univ.filter (fun j => x j ≠ y j) := by rw [e]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hm).2 hi⟩
  have hc := Finset.card_lt_card hsub
  simpa [hammingDist] using hc

private theorem endpoint_close {r : ℕ} {x y : Fin r → Bool} (hxy : x ≠ y) (a b : Bool) :
    hammingDist (endpoint x a) (endpoint y b) ≤ r := by
  apply close_of_not_opposite
  intro hall
  have h0 := hall 0
  have hn : a ≠ b := by simpa [endpoint] using h0
  apply hxy
  funext j
  have hj := hall j.succ
  cases a <;> cases b <;> cases hx : x j <;> cases hy : y j <;>
    simp_all [endpoint]

private theorem endpoint_far {r : ℕ} (x : Fin r → Bool) :
    r < hammingDist (endpoint x false) (endpoint x true) := by
  have h (j : Fin (r+1)) : endpoint x false j ≠ endpoint x true j := by
    refine Fin.cases (by simp [endpoint]) (fun k => ?_) j
    cases hx : x k <;> simp [endpoint,hx]
  simp [hammingDist,h]

end CubeMatchingObstruction

theorem cube_rips_antipodal_matching_exists {n r : ℕ} (hn : r < n) :
    ∃ p : (Fin r → Bool) → Bool → Fin n → Bool,
      (∀ a, r < hammingDist (p a false) (p a true)) ∧
      (∀ a b, a ≠ b → ∀ x y, hammingDist (p a x) (p b y) ≤ r) := by
  let p (a : Fin r → Bool) (b : Bool) := CubeMatchingObstruction.pad (n := n) (CubeMatchingObstruction.endpoint a b)
  refine ⟨p, ?_, ?_⟩
  · intro a
    simpa only [p,CubeMatchingObstruction.pad_dist hn] using CubeMatchingObstruction.endpoint_far a
  · intro a b hne x y
    simpa only [p,CubeMatchingObstruction.pad_dist hn] using CubeMatchingObstruction.endpoint_close hne x y
