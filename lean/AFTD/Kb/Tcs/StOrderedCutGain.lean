import AFTD.Prelude
import AFTD.Kb.Tcs.StContactPatch

/-!
# st_ordered_cut_gain

Topic: graphs   Node: 998fcd96f8f0

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

Suppose STJoin.Good holds on positions of a simple path between distinct endpoints. It marks a nonempty matching of cuts, each used label appears twice, and every position is reached from zero by uncut edges or by joining equally labelled cut ends. If the labels inject into vertices such that each used vertex is exterior and adjacent to its two labelled positions, a longer path between the same endpoints visits every original vertex.
-/

open SimpleGraph SimpleGraph.Walk
open scoped Classical

namespace STJoin

def Hit (D : ℕ → ℕ → Prop) (u : ℕ) : Prop := ∃ v, D u v

-- D gives both orientations of the chosen cuts, f labels their ends.
structure Good {α : Type*} (n : ℕ) (D : ℕ → ℕ → Prop) (f : ℕ → α) : Prop where
  sym : ∀ {u v}, D u v → D v u
  edge : ∀ {u v}, D u v → u ≤ n ∧ v ≤ n ∧ (u + 1 = v ∨ v + 1 = u)
  single : ∀ {u v w}, D u v → D u w → v = w
  used : ∃ u v, D u v
  twice : ∀ u, Hit D u → {w | Hit D w ∧ f w = f u}.ncard = 2
  connected : ∀ A : Set ℕ, 0 ∈ A →
    (∀ i < n, ¬ D i (i+1) → (i ∈ A ↔ i+1 ∈ A)) →
    (∀ i ∈ A, Hit D i → ∀ j, Hit D j → f i = f j → j ∈ A) →
    ∀ i ≤ n, i ∈ A

end STJoin

open STJoin

theorem st_ordered_cut_gain {V α : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (D : ℕ → ℕ → Prop) (f : ℕ → α) (g : α → V) (inj : Function.Injective g)
    (ok : Good P.length D f)
    (fresh : ∀ i, Hit D i → g (f i) ∉ P.support ∧ G.Adj (P.getVert i) (g (f i))) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  classical
  let K : V → V → Prop := fun u v => ∃ i j, D i j ∧ P.getVert i = u ∧ P.getVert j = v
  let idx : Fin (P.length+1) → V := fun i => P.getVert i.val
  have hi : Function.Injective idx := fun i j h =>
    Fin.ext (hp.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h)
  let pos : V → ℕ := fun u => (Function.invFun idx u).val
  have loc {i : ℕ} (h : i ≤ P.length) : pos (P.getVert i) = i :=
    congrArg Fin.val (Function.leftInverse_invFun hi (⟨i,Nat.lt_succ_of_le h⟩ : Fin (P.length+1)))
  have bound {i} (h : Hit D i) : i ≤ P.length := by
    obtain ⟨j, hj⟩ := h
    exact (ok.edge hj).1
  have hit (u : V) (h : ∃ v, K u v) : Hit D (pos u) ∧ P.getVert (pos u) = u := by
    obtain ⟨v, i, j, hij, rfl, rfl⟩ := h
    rw [loc (ok.edge hij).1]
    exact ⟨⟨j,hij⟩,rfl⟩
  have use {i} (h : Hit D i) : ∃ v, K (P.getVert i) v := by
    obtain ⟨j, hj⟩ := h
    exact ⟨_,i,j,hj,rfl,rfl⟩
  have off (i : ℕ) (bi : i < P.length) (no : ¬D i (i+1)) :
      ¬ K (P.getVert i) (P.getVert (i+1)) := by
    rintro ⟨u,v,h,hu,hv⟩
    have e : u = i := hp.getVert_injOn (ok.edge h).1 bi.le hu
    have e' : v = i+1 := hp.getVert_injOn (ok.edge h).2.1 bi hv
    subst u v
    exact no h
  refine st_contact_patch xy P hp K (fun u => g (f (pos u))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ _ ⟨i,j,h,rfl,rfl⟩
    exact ⟨j,i,ok.sym h,rfl,rfl⟩
  · rintro _ _ ⟨i,j,h,rfl,rfl⟩
    obtain ⟨bi,bj,eq⟩ := ok.edge h
    rcases eq with eq|eq
    · subst j
      exact P.toSubgraph_adj_getVert bj
    · subst i
      exact (P.toSubgraph_adj_getVert bi).symm
  · rintro _ _ _ ⟨i,j,h,rfl,rfl⟩ ⟨a,b,h',e,rfl⟩
    have ai : a = i := hp.getVert_injOn (ok.edge h').1 (ok.edge h).1 e
    subst a
    exact congrArg P.getVert (ok.single h h')
  · obtain ⟨i,j,h⟩ := ok.used
    exact ⟨_,_,i,j,h,rfl,rfl⟩
  · intro u hu
    obtain ⟨h,e⟩ := hit u hu
    have fact := fresh _ h
    rwa [e] at fact
  · intro u hu
    let T := {j | Hit D j ∧ f j = f (pos u)}
    have eq : {w | (∃ v, K w v) ∧ g (f (pos w)) = g (f (pos u))} =
        P.getVert '' T := by
      ext w
      constructor
      · rintro ⟨hw,he⟩
        exact ⟨pos w, ⟨(hit w hw).1,inj he⟩,(hit w hw).2⟩
      · rintro ⟨j,⟨hj,he⟩,rfl⟩
        exact ⟨use hj,congrArg g ((congrArg f (loc (bound hj))).trans he)⟩
    have uniq : Set.InjOn P.getVert T :=
      fun _ h _ h' he => hp.getVert_injOn (bound h.1) (bound h'.1) he
    rw [eq, uniq.ncard_image]
    exact ok.twice _ (hit u hu).1
  · intro A ha close join u hu
    obtain ⟨i,rfl,bi⟩ := mem_support_iff_exists_getVert.mp hu
    refine ok.connected {j | P.getVert j ∈ A} (by simpa using ha) ?_ ?_ i bi
    · intro j bj no
      have h := P.toSubgraph_adj_getVert bj
      refine ⟨fun hj => close _ hj _ h (off j bj no),fun hj => close _ hj _ h.symm ?_⟩
      rintro ⟨a,b,d,e,e'⟩
      exact off j bj no ⟨b,a,ok.sym d,e',e⟩
    · intro j hj uj k uk e
      refine join _ hj (use uj) _ (use uk) ?_
      rw [loc (bound uj), loc (bound uk), e]
