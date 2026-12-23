import AFTD.Prelude
import AFTD.Kb.Tcs.FaceSubcube

/-!
# is_auso

Topic: combinatorics   Node: c452dd3a6129

Provenance: formalization of a published result. Source: arXiv:2612.31706 Section 2

An out-map $\Psi$ on $\{0,1\}^d$ is an acyclic unique sink orientation (AUSO) if: (1) it is consistent on all edges, meaning $\Psi(\mathrm{update}(v, i, \neg v(i)))_i = \neg \Psi(v)_i$; (2) every face $f$ has a unique sink in $F(f)$, meaning a unique vertex $v \in F(f)$ with $\Psi(v)_i = \mathrm{false}$ for all free coordinates $i$ ($f(i) = \mathrm{none}$); and (3) it contains no directed cycles, meaning no vertex can reach itself in one or more steps along directed edges where $\Psi(u)_i = \mathrm{true}$.
-/

/-- An acyclic unique sink orientation (AUSO) is a consistent orientation that is a USO and acyclic. -/
def is_auso (d : ℕ) (Ψ : (Fin d → Bool) → (Fin d → Bool)) : Prop := (∀ v i, Ψ (Function.update v i (!v i)) i = !Ψ v i) ∧
  (∀ f : Fin d → Option Bool, ∃! v, v ∈ face_subcube f ∧ ∀ i, f i = none → Ψ v i = false) ∧
  (∀ v, ¬ Relation.TransGen (fun u w => ∃ i, w = Function.update u i (!u i) ∧ Ψ u i = true) v v)
