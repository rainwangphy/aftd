import AFTD.Prelude
import AFTD.Kb.Tcs.CoordinateLine
import AFTD.Kb.Tcs.HammingIncidenceGraph
import AFTD.Kb.Tcs.HammingBoundaryLoops
import AFTD.Kb.Tcs.HammingLoopDimensionExtension
import AFTD.Kb.Tcs.HammingGridPlanePath
import AFTD.Kb.Tcs.SimpleGraphCycleOfInjectiveSequence

/-!
# hamming_incidence_cycle_lengths

Topic: graphs   Node: e1fddecc2d9a

Provenance: original. Related work: Yang, Cai, Zhang and Sun, https://arxiv.org/pdf/2612.38329, Proposition 2.3 and Corollary 3.9. AFTD https://rainwangphy.github.io/aftd-platform/blog/2026-12-29-op-4398-5/ handles the prime-power boundary via Wenger graphs. The all-alphabet question is proposed here.

For every finite alphabet α with q = |α| ≥ 3, every natural dimension d ≥ q and every natural k with 4 ≤ k ≤ q^d and k ≠ 5, the word and coordinate-line incidence graph hammingIncidenceGraph d α contains a vertex v and a closed walk at v that is a simple cycle of length exactly 2k.
-/

set_option maxHeartbeats 1500000
theorem hamming_incidence_of_loop {F : Type*} [Nontrivial F] {d k : ℕ} (hk : 4 ≤ k)
    (loop : WGS.Loop F d k) :
    ∃ (v : (Fin d → F) ⊕ CoordinateLine d F) (w : (hammingIncidenceGraph d F).Walk v v),
      w.IsCycle ∧ w.length = 2*k := by
  obtain ⟨x,t,hclose,hx,route⟩ := loop
  let y (i : ℕ) : CoordinateLine d F :=
    ⟨{z | WGS.same z (x i) (t i)}, t i, x i, rfl⟩
  have hy : Set.InjOn y (Set.Iio k) := by
    intro i hi j hj e
    have mem (z : Fin d → F) (hz : WGS.same z (x i) (t i)) : WGS.same z (x j) (t j) := by
      change z ∈ (y i).1 at hz
      rw [e] at hz
      exact hz
    have ht : t i = t j := by
      by_contra h
      obtain ⟨v,hv⟩ := exists_ne (x j (t i))
      have he := mem (Function.update (x i) (t i) v)
        (fun l hl => Function.update_of_ne hl _ _) (t i) h
      exact hv (by simpa using he)
    apply route.lines i hi j hj ht
    rw [ht]
    exact mem (x i) (fun _ _ => rfl)
  let f : ℕ → (Fin d → F) ⊕ CoordinateLine d F :=
    fun i => if i%2 = 0 then Sum.inl (x (i/2)) else Sum.inr (y (i/2))
  refine ⟨f 0, simple_graph_cycle_of_injective_sequence _ f (2*k) (by omega) ?_ ?_ ?_⟩
  · intro i hi
    by_cases ei : i%2 = 0
    · simp only [f, if_pos ei, if_neg (show (i+1)%2 ≠ 0 by omega),
        show (i+1)/2 = i/2 by omega]
      exact fun _ _ => rfl
    · simp only [f, if_neg ei, if_pos (show (i+1)%2 = 0 by omega),
        show (i+1)/2 = i/2 + 1 by omega]
      exact fun l hl => (route.step (i/2) (by omega) l hl).symm
  · simp [f,hclose]
  · intro i hi j hj hij
    change i < 2*k at hi
    change j < 2*k at hj
    simp only [f] at hij
    split at hij <;> split at hij <;> simp only [Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq] at hij
    · have e := hx (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
      omega
    · have e := hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
      omega

theorem hamming_incidence_cycle_lengths (α : Type*) [Fintype α]
    (hq : 3 ≤ Fintype.card α) (d : ℕ) (hd : Fintype.card α ≤ d)
    (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ Fintype.card α ^ d) (hne : k ≠ 5) :
    ∃ (v : (Fin d → α) ⊕ CoordinateLine d α) (w : (hammingIncidenceGraph d α).Walk v v),
      w.IsCycle ∧ w.length = 2 * k := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hamming_incidence_of_loop lo (hamming_loop_dimension_extension α hq
    (hamming_boundary_loops α hq) d hd k lo hi hne)
