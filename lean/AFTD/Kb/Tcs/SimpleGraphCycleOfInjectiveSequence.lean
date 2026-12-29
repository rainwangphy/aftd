import AFTD.Prelude

/-!
# simple_graph_cycle_of_injective_sequence

Topic: graphs   Node: 8c174dbe2e20

Provenance: helper lemma. OP-4398, arXiv:2612.38329, (1), (7). Cycle construction via matching labels. Walk assembly adapted from OP-3475.

An adjacent sequence of length n at least three returning to its start, with the initial n vertices distinct, gives a simple cycle of length n from its start.
-/

open SimpleGraph SimpleGraph.Walk

private theorem wg_mk_walk {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (n : ℕ)
    (ha : ∀ i < n, G.Adj (f i) (f (i+1))) :
    ∃ p : G.Walk (f 0) (f n), p.length = n ∧ ∀ i ≤ n, p.getVert i = f i := by
  induction n generalizing f with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih (fun i => f (i+1)) (fun i hi => ha (i+1) (by omega))
    refine ⟨.cons (ha 0 (by omega)) p, by simp [hp], ?_⟩
    rintro (_|i) hi
    · rfl
    · simpa using he i (by omega)

theorem simple_graph_cycle_of_injective_sequence {V : Type*} (G : SimpleGraph V)
    (f : ℕ → V) (n : ℕ) (hn : 3 ≤ n) (ha : ∀ i < n, G.Adj (f i) (f (i+1)))
    (h : f n = f 0) (hf : Set.InjOn f (Set.Iio n)) :
    ∃ p : G.Walk (f 0) (f 0), p.IsCycle ∧ p.length = n := by
  obtain ⟨w,hw,he⟩ := wg_mk_walk G f n ha
  let q := w.copy rfl h
  have hq : q.length = n := by simpa [q] using hw
  have hg : ∀ i ≤ n, q.getVert i = f i := by simpa [q] using he
  refine ⟨q, ?_, hq⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨(IsPath.getVert_injOn_iff _).mp ?_, by omega⟩
  intro i hi j hj hij
  change i ≤ q.tail.length at hi
  change j ≤ q.tail.length at hj
  rw [length_tail,hq] at hi hj
  rw [getVert_tail,getVert_tail,hg _ (by omega),hg _ (by omega)] at hij
  by_cases ei : i+1 = n
  · by_cases ej : j+1 = n
    · omega
    rw [ei,h] at hij
    have := hf (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
    omega
  by_cases ej : j+1 = n
  · rw [ej,h] at hij
    have := hf (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
    omega
  have := hf (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
  omega
