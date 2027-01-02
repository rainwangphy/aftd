import AFTD.Prelude
import AFTD.Kb.Tcs.StRectangleGain
import AFTD.Kb.Tcs.StGridOrder

/-!
# st_grid_gain

Topic: graphs   Node: 134c566f446b

Provenance: original. Related work: IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. See also the endpoint technique in state/techniques/2026-12-29-op-4398-5.md. Experiments 103307,103308,103310.

Let G be a simple graph on a type V and P a simple path from x to y. Let s and t each be an injective function from Fin 3 into V, with disjoint images, all six vertices outside P. Let f be a map from ordered pairs of indices in Fin 3 to natural numbers, with f(i,j) = f(k,l) implying i=k and j=l. For every i,j assume f(i,j) is strictly less than the length of P, s(i) is adjacent to the vertex at position f(i,j) of P, and t(j) is adjacent to the vertex at position f(i,j)+1 of P. Then there exists a simple path Q from x to y of length exactly the length of P plus four that contains every vertex of P.
-/

open SimpleGraph STGrid

theorem st_grid_gain {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (hp : P.IsPath)
    (s t : Fin 3 → V) (hs : Function.Injective s) (ht : Function.Injective t)
    (sep : ∀ i j, s i ≠ t j) (os : ∀ i, s i ∉ P.support) (ot : ∀ i, t i ∉ P.support)
    (f : Fin 3 → Fin 3 → ℕ)
    (inj : ∀ i j k l, f i j = f k l → i = k ∧ j = l)
    (bound : ∀ i j, f i j < P.length)
    (left : ∀ i j, G.Adj (s i) (P.getVert (f i j)))
    (right : ∀ i j, G.Adj (t j) (P.getVert (f i j + 1))) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.length = P.length + 4 ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  obtain ⟨i,j,k,l,ij,kl,h⟩ := st_grid_order f inj
  refine st_rectangle_gain P hp (f i k) (f i l) (f j k) (f j l) ?_ h ?_ (s i) (s j) (t k) (t l)
    ?_ ?_ ⟨left i k,left i l⟩ ⟨left j k,left j l⟩ ⟨right i k,right j k⟩ ⟨right i l,right j l⟩
  · exact ⟨fun e => kl (inj _ _ _ _ e).2,fun e => ij (inj _ _ _ _ e).1,
      fun e => ij (inj _ _ _ _ e).1,fun e => ij (inj _ _ _ _ e).1,
      fun e => ij (inj _ _ _ _ e).1,fun e => kl (inj _ _ _ _ e).2⟩
  · simp [bound]
  · simp [hs.ne ij,ht.ne kl,sep]
  · simp [os,ot]
