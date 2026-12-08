import AFTD.Prelude

/-!
# recaman_deep_peeling_step

Topic: combinatorics   Node: e2837461db22

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, sections 3 and 7. Iterated assignments and their invariant are internal reductions.

Given remaining targets and previously assigned descents, simultaneously assign the first remaining descent in each two-descent window. Remove those targets and record the new assignments.
-/

noncomputable def recaman_deep_peeling_step {N : ℕ} (W : Fin N → Finset (Fin N))
    (q : Finset (Fin N) × Finset (Fin N)) : Finset (Fin N) × Finset (Fin N) := by
  classical
  let R := fun t => W t \ q.2
  let small := q.1.filter (fun t => (R t).card=2)
  let pay := (Finset.univ : Finset (Fin N)).filter (fun d =>
    ∃ t∈small, d∈R t ∧ ∀ e∈R t,d≤e)
  exact (q.1 \ small,q.2 ∪ pay)
