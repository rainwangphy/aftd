import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_weak_site

Topic: combinatorics   Node: b8105a4e3022

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

A site for a nondecreasing assignment to at least d+1 homogeneous points yields an insertion witness with a strictly increasing assignment. The site may be an unused point.
-/

set_option maxHeartbeats 1600000

/-- A site for a nondecreasing assignment to at least d+1 homogeneous points yields an insertion witness with a strictly increasing assignment. The site may be an unused point. -/
theorem alternating_tverberg_weak_site {d r m n : ℕ} (hm : d+1 ≤ m)
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (a : Fin n → Fin m) (ha : Monotone a)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (he : ∀ x : Fin d → ℝ, ∃ i, L i x ≤ b i)
    (hg : ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → b i < L i (p (a k)))
    (s : Fin m) (c : Fin r) (hs : ∀ i, i ≠ c → b i < L i (p s)) :
    alternating_tverberg_insertion_witness d r n := by
  classical
  let N := m*(n+1)
  have pos : 0 < n+1 := by omega
  let π (x : Fin N) : Fin m :=
    ⟨x.val/(n+1),(Nat.div_lt_iff_lt_mul pos).mpr x.isLt⟩
  have hπ : Monotone π := fun _ _ h => Nat.div_le_div_right h
  have bound (j : Fin m) : j.val*(n+1)+(n+1) ≤ N := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  have sur : Function.Surjective π := by
    intro j
    refine ⟨⟨j.val*(n+1),by have := bound j; omega⟩,Fin.ext ?_⟩
    exact Nat.mul_div_cancel _ pos
  let g (j : Fin n) : Fin N :=
    ⟨(a j).val*(n+1)+j.val,by have := bound (a j); omega⟩
  have hmono : StrictMono g := by
    intro i j hij
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (ha hij.le)) hij
  have back (j : Fin n) : π (g j) = a j := by
    apply Fin.ext
    change ((a j).val*(n+1)+j.val)/(n+1) = (a j).val
    rw [Nat.mul_comm (a j).val, Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega : j.val < n+1),add_zero]
  let H (i : Fin r) := {x : Fin d → ℝ | b i < L i x}
  let U (l : Fin N) := ⋂ i : Fin r, if p (π l) ∈ H i then H i else Set.univ
  have ho : ∀ l, IsOpen (U l) := by
    intro l
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_lt continuous_const (L i).continuous
    · exact isOpen_univ
  have hu (l) : p (π l) ∈ U l := by
    apply Set.mem_iInter.mpr
    intro i
    split
    · assumption
    · trivial
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_smoothing hm p hp π hπ sur U ho hu
  have lift (l) (i) (h : p (π l) ∈ H i) : b i < L i (q l) := by
    have hv := Set.mem_iInter.mp (hU l) i
    rwa [if_pos h] at hv
  obtain ⟨z,hz⟩ := sur s
  have hN : m ≤ N := by unfold N; rw [Nat.mul_succ]; omega
  refine ⟨N,q,OrderEmbedding.ofStrictMono g hmono,L,b,z,c,hm.trans hN,hq,he,?_,?_⟩
  · intro k i hi
    apply lift (g k)
    rw [back]
    exact hg k i hi
  · intro i hi
    apply lift z
    rw [hz]
    exact hs i hi
