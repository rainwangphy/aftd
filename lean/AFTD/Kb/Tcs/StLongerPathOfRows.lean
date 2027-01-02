import AFTD.Prelude
import AFTD.Kb.Tcs.StLongerPathOfSequence

/-!
# st_longer_path_of_rows

Topic: graphs   Node: 55ddc6b16bf5

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

Suppose every finite cover of positions 0 through n for n positive by rows of at least three positions has an injective longer route from 0 to n along consecutive positions and row incidences. Then a finite graph path between distinct ends can be lengthened with its endpoints fixed if every position sees an exterior vertex and each exterior vertex sees at least three positions.
-/

open SimpleGraph SimpleGraph.Walk

namespace STRoute

-- Left labels are path positions. Right labels are exterior rows.
def Step {ι : Type*} (R : ι → Finset ℕ) : ℕ ⊕ ι → ℕ ⊕ ι → Prop
  | .inl i, .inl j => i+1 = j ∨ j+1 = i
  | .inl i, .inr r => i ∈ R r
  | .inr r, .inl i => i ∈ R r
  | .inr _, .inr _ => False

def Gain {ι : Type*} (n : ℕ) (R : ι → Finset ℕ) : Prop :=
  ∃ (m : ℕ) (z : ℕ → ℕ ⊕ ι), n < m ∧ z 0 = .inl 0 ∧ z m = .inl n ∧
    (∀ i ≤ m, ∀ k, z i = .inl k → k ≤ n) ∧
    (∀ i < m, Step R (z i) (z (i+1))) ∧
    (∀ i j, i < j → j ≤ m → z i ≠ z j)

-- The incidence assumption only goes one way, so rows may be thinned.
theorem lift {V ι : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (hp : P.IsPath) (R : ι → Finset ℕ)
    (t : ι → V) (ht : Function.Injective t) (off : ∀ r, t r ∉ P.support)
    (hit : ∀ r, ∀ i ∈ R r, G.Adj (t r) (P.getVert i))
    (gain : Gain P.length R) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length := by
  obtain ⟨m,z,long,start,stop,bound,step,inj⟩ := gain
  let f : ℕ ⊕ ι → V := Sum.elim P.getVert t
  have adj (a b : ℕ ⊕ ι) (ha : ∀ k, a = .inl k → k ≤ P.length)
      (hb : ∀ k, b = .inl k → k ≤ P.length) (h : Step R a b) : G.Adj (f a) (f b) := by
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change i+1 = j ∨ j+1 = i at h
        rcases h with h|h
        · subst j
          exact P.adj_getVert_succ (i:=i) (hb _ rfl)
        · subst i
          exact (P.adj_getVert_succ (i:=j) (ha _ rfl)).symm
      | inr r => exact (hit r i h).symm
    | inr r =>
      cases b with
      | inl i => exact hit r i h
      | inr _ => exact False.elim h
  have unique (a b : ℕ ⊕ ι) (ha : ∀ k, a = .inl k → k ≤ P.length)
      (hb : ∀ k, b = .inl k → k ≤ P.length) (e : f a = f b) : a = b := by
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have eq : i = j := hp.getVert_injOn (ha i rfl) (hb j rfl) e
        exact congrArg Sum.inl eq
      | inr r =>
        change P.getVert i = t r at e
        exact (off r (e ▸ P.getVert_mem_support i)).elim
    | inr r =>
      cases b with
      | inl i =>
        change t r = P.getVert i at e
        exact (off r (e.symm ▸ P.getVert_mem_support i)).elim
      | inr s => exact congrArg Sum.inr (ht e)
  apply st_longer_path_of_sequence P (fun i => f (z i)) m long
  · change f (z 0) = x
    rw [start]
    exact P.getVert_zero
  · change f (z m) = y
    rw [stop]
    exact P.getVert_length
  · exact fun i hi => adj _ _ (bound i hi.le) (bound (i+1) hi) (step i hi)
  · exact fun i j hij hj e => inj i j hij hj
      (unique _ _ (bound i (hij.le.trans hj)) (bound j hj) e)

end STRoute

universe u

theorem st_longer_path_of_rows {V : Type u} [Fintype V] {G : SimpleGraph V}
    {x y : V} (hne : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (hc : ∀ v ∈ P.support, ∃ t ∉ P.support, G.Adj v t)
    (hd : ∀ t ∉ P.support, 3 ≤ {v : V | v ∈ P.support ∧ G.Adj t v}.ncard)
    (reroute : ∀ (ι : Type u) [Finite ι] (n : ℕ) (R : ι → Finset ℕ),
      0 < n → (∀ r, R r ⊆ Finset.range (n+1)) → (∀ r, 3 ≤ (R r).card) →
      (∀ i ≤ n, ∃ r, i ∈ R r) → STRoute.Gain n R) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length := by
  classical
  let T := {t : V // t ∉ P.support}
  let R : T → Finset ℕ := fun t =>
    (Finset.range (P.length+1)).filter fun i => G.Adj t.val (P.getVert i)
  have hn : 0 < P.length := by
    by_contra! h
    have e := P.getVert_length
    rw [show P.length = 0 by omega, P.getVert_zero] at e
    exact hne e
  apply STRoute.lift P hp R (fun t => t.val) Subtype.val_injective (fun t => t.property)
  · exact fun _ _ hi => (Finset.mem_filter.mp hi).2
  apply reroute T P.length R hn (fun _ => Finset.filter_subset _ _)
  · intro t
    have sub : {v : V | v ∈ P.support ∧ G.Adj t.val v} ⊆
        P.getVert '' (↑(R t) : Set ℕ) := by
      intro v hv
      obtain ⟨i,rfl,hi⟩ := mem_support_iff_exists_getVert.mp hv.1
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hv.2⟩,rfl⟩
    have h := (hd t.val t.property).trans (Set.ncard_le_ncard sub)
    have lim := Set.ncard_image_le (f := P.getVert) (Finset.finite_toSet (R t))
    rw [Set.ncard_coe_finset] at lim
    exact h.trans lim
  · intro i hi
    obtain ⟨t,ht,hadj⟩ := hc _ (P.getVert_mem_support i)
    exact ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hadj.symm⟩⟩
