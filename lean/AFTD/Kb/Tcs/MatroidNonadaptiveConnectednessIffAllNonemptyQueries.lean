import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidSingleQueryConnectednessWitness
import AFTD.Kb.Tcs.MatroidConnected

/-!
# matroid_nonadaptive_connectedness_iff_all_nonempty_queries

Topic: algorithms   Node: be28670ab484

Provenance: original. Related work: https://arxiv.org/abs/2611.23624, Section 3 and the open deterministic decision question OP-1998. Original fixed-list consequence of the published example, checked in experiment 44335.

On n labeled elements with n at least two, a fixed family of independence queries determines connectedness for every full-ground matroid if and only if it includes every nonempty subset. Hence the exact deterministic nonadaptive query complexity is two to the nth power minus one.
-/

open Set

theorem matroid_nonadaptive_connectedness_iff_all_nonempty_queries (n : ℕ) (hn : 2 ≤ n) (F : Finset (Finset (Fin n))) :
    (∀ M N : Matroid (Fin n), M.E = Set.univ → N.E = Set.univ →
      (∀ Q ∈ F, M.Indep (Q : Set (Fin n)) ↔ N.Indep (Q : Set (Fin n))) →
      (matroid_connected M ↔ matroid_connected N)) ↔
    ∀ Q : Finset (Fin n), Q.Nonempty → Q ∈ F := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  constructor
  · intro hd Q hQ
    by_contra hmiss
    obtain ⟨M,N,he,he',hc,hc',ho,_⟩ :=
      matroid_single_query_connectedness_witness (Q : Set (Fin n)) (by simpa using hQ)
    apply hc'
    exact (hd M N he he' (fun P hP => ho _ (fun e => hmiss (Finset.coe_injective e ▸ hP)))).mp hc
  · intro h M N he he' ho
    suffices hMN : M = N by rw [hMN]
    apply Matroid.ext_indep (he.trans he'.symm)
    intro I _
    by_cases hI : I.Nonempty
    · simpa using ho I.toFinset (h I.toFinset (by simpa))
    · simp [Set.not_nonempty_iff_eq_empty.mp hI]
