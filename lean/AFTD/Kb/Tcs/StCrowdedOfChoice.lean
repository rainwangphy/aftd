import AFTD.Prelude
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_crowded_of_choice

Topic: graphs   Node: 1870e5dff2d2

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

Assume STJoin.CrowdedChoice, the purely ordered assertion that for m separated middle triples and fewer donors with distinct assignments per side of each triple there is a connected choice of permitted disjoint cuts with each used label occurring twice. Then the full graph conclusion of st_crowded_triples follows, retaining every position and gaining length between the same endpoints.
-/

open STJoin

namespace STJoin

def CrowdedChoice : Prop :=
  ∀ (N m n : ℕ), n < m →
    ∀ (p : Fin m → Fin 3 → ℕ) (a b : Fin m → Fin 3 → Fin n),
      (∀ i, Function.Injective (a i)) → (∀ i, Function.Injective (b i)) →
      (∀ i j, 0 < p i j ∧ p i j < N) →
      (∀ i j k l, (i ≠ k ∨ j ≠ l) → p i j + 3 ≤ p k l ∨ p k l + 3 ≤ p i j) →
      ∃ (D : ℕ → ℕ → Prop) (f : ℕ → Fin m ⊕ Fin n), Good N D f ∧
        ∀ u, D u (u+1) → ∃ i j,
          (u+1 = p i j ∧ f u = Sum.inr (a i j) ∧ f (u+1) = Sum.inl i) ∨
          (u = p i j ∧ f u = Sum.inl i ∧ f (u+1) = Sum.inr (b i j))

end STJoin

theorem st_crowded_of_choice (chooseCuts : STJoin.CrowdedChoice) :
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} (_ : x ≠ y)
    (P : G.Walk x y), P.IsPath →
    ∀ (m n : ℕ), n < m →
    ∀ (s : Fin m → V) (t : Fin n → V),
      Function.Injective s → Function.Injective t → (∀ i j, s i ≠ t j) →
      (∀ i, s i ∉ P.support) → (∀ j, t j ∉ P.support) →
    ∀ (p : Fin m → Fin 3 → ℕ) (a b : Fin m → Fin 3 → Fin n),
      (∀ i, Function.Injective (a i)) → (∀ i, Function.Injective (b i)) →
      (∀ i j, 0 < p i j ∧ p i j < P.length) →
      (∀ i j k l, (i ≠ k ∨ j ≠ l) → p i j + 3 ≤ p k l ∨ p k l + 3 ≤ p i j) →
      (∀ i j, G.Adj (s i) (P.getVert (p i j)) ∧
        G.Adj (t (a i j)) (P.getVert (p i j - 1)) ∧
        G.Adj (t (b i j)) (P.getVert (p i j + 1))) →
      ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  intro V _ G x y xy P hp m n mn s t hs ht sep sn tn p a b ha hb bound apart adj
  obtain ⟨D,f,ok,allow⟩ := chooseCuts P.length m n mn p a b ha hb bound apart
  let g : Fin m ⊕ Fin n → V := Sum.elim s t
  have inj : Function.Injective g := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (hs e)
    · exact (sep i j e).elim
    · exact (sep j i e.symm).elim
    · exact congrArg Sum.inr (ht e)
  let legal := fun u => g (f u) ∉ P.support ∧ G.Adj (P.getVert u) (g (f u))
  have step (u) (h : D u (u+1)) : legal u ∧ legal (u+1) := by
    obtain ⟨i,j,⟨e,h1,h2⟩|⟨e,h1,h2⟩⟩ := allow u h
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
