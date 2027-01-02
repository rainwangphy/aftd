import AFTD.Prelude
import AFTD.Kb.Tcs.StPermutedChoice
import AFTD.Kb.Tcs.StOrderedCutGain
import AFTD.Kb.Tcs.StClearPair

/-!
# st_permuted_triples

Topic: graphs   Node: 8265dad567e7

Provenance: original. Related work: IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. This sufficient condition for strict extension of a path handles the row-local version of st_crowded_triples with up to one extra donor. Compare arXiv:2406.07942 on rotation parity and arXiv:0903.4405 on circuit partitions. Experiments 104610 and 104614.

Let G be a finite simple graph and P a simple path between distinct endpoints x,y. Suppose m is positive, n ≤ m+1, and there are two disjoint families of distinct vertices outside P, m middle vertices and n donors. Assign three internal positions of P to each middle vertex, all assigned positions across all rows separated by at least three steps. Each middle vertex is adjacent to its three positions. At each assigned position choose one donor adjacent to the preceding vertex of P and one adjacent to the following vertex. Within each row every donor chosen on the right must be among that row’s three left choices. The choices need not be injective. Then there is a strictly longer simple path with the same endpoints containing all vertices of P.
-/

open SimpleGraph SimpleGraph.Walk STJoin STSplice
open scoped Classical

theorem st_permuted_triples :
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} (_ : x ≠ y)
    (P : G.Walk x y), P.IsPath →
    ∀ (m n : ℕ), 0 < m → n ≤ m+1 →
    ∀ (s : Fin m → V) (t : Fin n → V),
      Function.Injective s → Function.Injective t → (∀ i j, s i ≠ t j) →
      (∀ i, s i ∉ P.support) → (∀ j, t j ∉ P.support) →
    ∀ (p : Fin m → Fin 3 → ℕ) (a b : Fin m → Fin 3 → Fin n),
      (∀ i j, ∃ k, b i j = a i k) →
      (∀ i j, 0 < p i j ∧ p i j < P.length) →
      (∀ i j k l, (i ≠ k ∨ j ≠ l) → p i j + 3 ≤ p k l ∨ p k l + 3 ≤ p i j) →
      (∀ i j, G.Adj (s i) (P.getVert (p i j)) ∧
        G.Adj (t (a i j)) (P.getVert (p i j - 1)) ∧
        G.Adj (t (b i j)) (P.getVert (p i j + 1))) →
      ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  intro V _ G x y xy P hp m n pos mn s t hs ht sep sn tn p a b loc bound apart adj
  obtain ⟨D,f,ok,allow⟩ := st_permuted_choice (p := p) (N := P.length) ⟨bound,apart⟩ m
    Finset.univ (Finset.univ : Finset (Fin n)) a b (by simp)
    ⟨⟨0,pos⟩,Finset.mem_univ _⟩ (by simpa using mn)
    (by intro i _ j; simp) (fun i _ => loc i)
  let g : Fin m ⊕ Fin n → V := Sum.elim s t
  have inj : Function.Injective g := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (hs e)
    · exact (sep i j e).elim
    · exact (sep j i e.symm).elim
    · exact congrArg Sum.inr (ht e)
  let legal := fun u => g (f u) ∉ P.support ∧ G.Adj (P.getVert u) (g (f u))
  have step (u) (h : D u (u+1)) : legal u ∧ legal (u+1) := by
    obtain ⟨i,_,j,⟨e,h1,h2⟩|⟨e,h1,h2⟩⟩ := allow u h
    · have e' : u = p i j - 1 := by omega
      unfold legal
      rw [h1,h2,e,e']
      exact ⟨⟨tn _,(adj i j).2.1.symm⟩,sn i,(adj i j).1.symm⟩
    · unfold legal
      rw [h1,h2,e]
      exact ⟨⟨sn i,(adj i j).1.symm⟩,tn _,(adj i j).2.2.symm⟩
  refine st_ordered_cut_gain xy P hp D f g inj ok ?_
  rintro u ⟨v,h⟩
  rcases (ok.edge h).2.2 with e|e
  · subst v
    exact (step _ h).1
  · subst u
    exact (step _ (ok.sym h)).2
