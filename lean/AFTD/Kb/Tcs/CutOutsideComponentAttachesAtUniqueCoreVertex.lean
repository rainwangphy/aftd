import AFTD.Prelude
import AFTD.Kb.Tcs.CutNonseparableSetExtendsToCoreWithRootedFibers
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.F

/-!
# cut_outside_component_attaches_at_unique_core_vertex

Topic: graphs   Node: d9ff058adf92

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

A connected component outside a maximal nonseparable induced block has neighbors at only one of its core vertices.
-/

section
namespace CutSeparator1491
variable {V : Type} [Fintype V] [DecidableEq V]
theorem weak_path {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} (f : A → B)
    (h : ∀ x y, G.Adj x y → f x=f y ∨ H.Adj (f x) (f y)) {a b : A} (p : G.Walk a b) :
    H.Reachable (f a) (f b) := by
  induction p with
  | nil => exact .refl _
  | cons ha _ ih =>
    rcases h _ _ ha with he|hb
    · rwa [he]
    · exact hb.reachable.trans ih

theorem fiber_connected (G : SimpleGraph V) (hg : G.Connected) (U : Finset V) (label : V → V)
    (fixed : ∀ v∈U, label v=v) (cross : ∀ x y, G.Adj x y → label x≠label y → x∈U ∧ y∈U)
    (u : V) (hu : u∈U) : (G.induce {x | label x=u}).Connected := by
  classical
  let F := {x : V // label x=u}
  let root : F := ⟨u,fixed u hu⟩
  let f (x : V) : F := if h:label x=u then ⟨x,h⟩ else root
  have left (x y : V) (h : G.Adj x y) (hx : label x=u) (hy : label y≠u) : f x=f y := by
    have neq : label x≠label y := fun e => hy (e ▸ hx)
    have hxu : x=u := (fixed x (cross x y h neq).1).symm.trans hx
    apply Subtype.ext; simp only [f,dif_pos hx,dif_neg hy,root]; exact hxu
  have step (x y : V) (ha : G.Adj x y) : f x=f y ∨ (G.induce {x | label x=u}).Adj (f x) (f y) := by
    by_cases hx : label x=u
    · by_cases hy : label y=u
      · right; simp only [f,dif_pos hx,dif_pos hy]; exact ha
      · left; exact left x y ha hx hy
    · by_cases hy : label y=u
      · left; exact (left y x ha.symm hy hx).symm
      · left; simp only [f,dif_neg hx,dif_neg hy]
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨root,fun v => ?_⟩
  obtain ⟨p⟩ := hg u v.val
  have hh := weak_path f step p
  have hv : label v.val=u := v.property
  have h1 : f u=root := by apply Subtype.ext; simp only [f,dif_pos (fixed u hu),root]
  have h2 : f v.val=v := by apply Subtype.ext; simp only [f,dif_pos hv]
  rw [h1,h2] at hh
  exact hh

theorem maximal_connected_fibers (G : SimpleGraph V) (hg : G.Connected) (B : Finset V)
    (hB : Nonseparable G B) (hmax : ∀ D : Finset V, B⊆D → Nonseparable G D → D=B) :
    ∃ label : V → V, (∀ x, label x∈B) ∧ (∀ u∈B,label u=u) ∧
      (∀ u∈B,(G.induce {x | label x=u}).Connected) ∧
      (∀ x y, G.Adj x y → label x≠label y → x∈B ∧ y∈B) := by
  obtain ⟨label,hmem,hfix,hcross⟩ := maximal_fibers G hg B hB hmax
  exact ⟨label,hmem,hfix,fiber_connected G hg B label hfix hcross,hcross⟩

theorem outside_component_has_unique_port (G : SimpleGraph V) (hg : G.Connected) (B : Finset V)
    (hB : Nonseparable G B) (hmax : ∀ D : Finset V, B⊆D → Nonseparable G D → D=B)
    (x y : V) (hx : x∉B) (hy : y∉B) (p : (G.induce ((B:Set V)ᶜ)).Reachable ⟨x,hx⟩ ⟨y,hy⟩)
    (u v : V) (hu : u∈B) (hv : v∈B) (hux : G.Adj u x) (hvy : G.Adj v y) : u=v := by
  obtain ⟨f,_,fixed,cross⟩ := maximal_fibers G hg B hB hmax
  have inside (a b : ((B:Set V)ᶜ : Set V)) (h : (G.induce ((B:Set V)ᶜ)).Adj a b) : f a.val=f b.val := by
    by_contra hn; exact a.property (cross _ _ h hn).1
  obtain ⟨walk⟩ := p
  have same {a b : ((B:Set V)ᶜ : Set V)} (w : (G.induce ((B:Set V)ᶜ)).Walk a b) : f a.val=f b.val := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (inside _ _ h).trans ih
  have l : f u=f x := by by_contra hn; exact hx (cross _ _ hux hn).2
  have r : f v=f y := by by_contra hn; exact hy (cross _ _ hvy hn).2
  exact (fixed u hu).symm.trans (l.trans ((same walk).trans (r.symm.trans (fixed v hv))))
end CutSeparator1491
end

theorem cut_outside_component_attaches_at_unique_core_vertex {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (B : Finset V)
    (hB : CutSeparator1491.Nonseparable G B) (hmax : ∀ D : Finset V, B⊆D → CutSeparator1491.Nonseparable G D → D=B)
    (x y : V) (hx : x∉B) (hy : y∉B) (p : (G.induce ((B:Set V)ᶜ)).Reachable ⟨x,hx⟩ ⟨y,hy⟩)
    (u v : V) (hu : u∈B) (hv : v∈B) (hux : G.Adj u x) (hvy : G.Adj v y) : u=v := by exact CutSeparator1491.outside_component_has_unique_port G hg B hB hmax x y hx hy p u v hu hv hux hvy
