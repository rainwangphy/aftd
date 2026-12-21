import AFTD.Prelude
import AFTD.Kb.Tcs.NeighborLocatingFiveLocalBound
import AFTD.Kb.Tcs.HoffmanSingletonGraph
import AFTD.Kb.Tcs.HoffmanSingletonGraphAdjDecidable
import AFTD.Kb.Tcs.HasNeighborLocatingColoring
import AFTD.Kb.Tcs.G

/-!
# op_3874_single_deletion_six

Topic: graphs   Node: c3f3eedf187f

Provenance: original. Related work: OP-3874, arXiv:2612.25442, Proposition 4 and Open Question 4. The six-color table comes from the one-collision search on the original graph recorded in the handed-up attempt #71292. Experiments #71973 and #71975 check one-edit repairs and find the symmetry used to transport them.

Deleting any single vertex, or any single edge, from the 50-vertex graph of OP-3874 gives a graph admitting a neighbor-locating coloring with six colors and none with five colors.
-/

namespace Op3874Deletion

open SimpleGraph
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev X := (ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)
abbrev H := hoffman_singleton_graph
def a : X := .inl (2, 2)
def b : X := .inl (2, 3)

def rotate : X → X
  | .inl (x,y) =>
    match x.val, y.val with
    | 0, 0 => .inr (2, 1)
    | 0, 1 => .inl (1, 3)
    | 0, 2 => .inr (1, 2)
    | 0, 3 => .inl (3, 0)
    | 0, 4 => .inr (2, 4)
    | 1, 0 => .inl (4, 3)
    | 1, 1 => .inr (2, 0)
    | 1, 2 => .inl (0, 0)
    | 1, 3 => .inr (4, 0)
    | 1, 4 => .inr (4, 2)
    | 2, 0 => .inr (0, 4)
    | 2, 1 => .inr (0, 2)
    | 2, 2 => .inl (2, 2)
    | 2, 3 => .inl (2, 1)
    | 2, 4 => .inr (0, 1)
    | 3, 0 => .inl (4, 0)
    | 3, 1 => .inr (1, 1)
    | 3, 2 => .inr (1, 3)
    | 3, 3 => .inl (0, 3)
    | 3, 4 => .inr (3, 3)
    | 4, 0 => .inr (3, 2)
    | 4, 1 => .inr (3, 4)
    | 4, 2 => .inl (3, 3)
    | 4, 3 => .inr (4, 1)
    | 4, 4 => .inl (1, 0)
    | _, _ => .inl (0, 0)
  | .inr (x,y) =>
    match x.val, y.val with
    | 0, 0 => .inl (4, 4)
    | 0, 1 => .inl (1, 2)
    | 0, 2 => .inr (1, 0)
    | 0, 3 => .inr (4, 3)
    | 0, 4 => .inl (1, 1)
    | 1, 0 => .inr (2, 3)
    | 1, 1 => .inr (3, 0)
    | 1, 2 => .inl (4, 1)
    | 1, 3 => .inl (3, 4)
    | 1, 4 => .inl (4, 2)
    | 2, 0 => .inl (0, 1)
    | 2, 1 => .inl (1, 4)
    | 2, 2 => .inl (0, 2)
    | 2, 3 => .inr (3, 1)
    | 2, 4 => .inr (2, 2)
    | 3, 0 => .inl (3, 2)
    | 3, 1 => .inr (4, 4)
    | 3, 2 => .inr (1, 4)
    | 3, 3 => .inl (3, 1)
    | 3, 4 => .inl (0, 4)
    | 4, 0 => .inl (2, 0)
    | 4, 1 => .inr (0, 3)
    | 4, 2 => .inl (2, 4)
    | 4, 3 => .inr (0, 0)
    | 4, 4 => .inl (2, 3)
    | _, _ => .inl (0, 0)

def color : X → Fin 6
  | .inl (x,y) =>
    match x.val, y.val with
    | 0, 0 => 3
    | 0, 1 => 4
    | 0, 2 => 0
    | 0, 3 => 4
    | 0, 4 => 2
    | 1, 0 => 1
    | 1, 1 => 2
    | 1, 2 => 3
    | 1, 3 => 1
    | 1, 4 => 0
    | 2, 0 => 4
    | 2, 1 => 2
    | 2, 2 => 3
    | 2, 3 => 1
    | 2, 4 => 2
    | 3, 0 => 3
    | 3, 1 => 1
    | 3, 2 => 0
    | 3, 3 => 2
    | 3, 4 => 1
    | 4, 0 => 4
    | 4, 1 => 3
    | 4, 2 => 2
    | 4, 3 => 0
    | 4, 4 => 5
    | _, _ => 0
  | .inr (x,y) =>
    match x.val, y.val with
    | 0, 0 => 2
    | 0, 1 => 0
    | 0, 2 => 5
    | 0, 3 => 5
    | 0, 4 => 4
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 5
    | 1, 3 => 3
    | 1, 4 => 3
    | 2, 0 => 4
    | 2, 1 => 3
    | 2, 2 => 1
    | 2, 3 => 0
    | 2, 4 => 5
    | 3, 0 => 0
    | 3, 1 => 2
    | 3, 2 => 3
    | 3, 3 => 1
    | 3, 4 => 5
    | 4, 0 => 2
    | 4, 1 => 0
    | 4, 2 => 3
    | 4, 3 => 1
    | 4, 4 => 5
    | _, _ => 0

def shift : X → X
  | .inl (x,y) => .inl (x, y + 1)
  | .inr (m,j) => .inr (m, j + 1)

noncomputable def isoOf (f : X → X) (hi : ∀ x y, f x = f y → x = y)
    (ha : ∀ x y, H.Adj (f x) (f y) ↔ H.Adj x y) : H ≃g H where
  toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (fun {x y} => hi x y))
  map_rel_iff' := by intro x y; exact ha x y

noncomputable def R : H ≃g H := isoOf rotate (by decide) (by decide)
noncomputable def T : H ≃g H := isoOf shift (by decide) (by decide)

lemma star (x : X) (hx : H.Adj a x) : ∃ g : H ≃g H, g a = a ∧ g b = x := by
  have h : ∀ y : X, H.Adj a y → ∃ i : Fin 7, (rotate^[i.val]) b = y := by decide
  obtain ⟨i, rfl⟩ := h x hx
  suffices ∀ n : ℕ, ∃ g : H ≃g H, g a = a ∧ g b = (rotate^[n]) b from this i
  intro n
  induction n with
  | zero => exact ⟨RelIso.refl _,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨g,h₁,h₂⟩ := ih
    refine ⟨g.trans R, ?_, ?_⟩
    · change rotate (g a) = a
      rw [h₁]
      decide
    · change rotate (g b) = _
      rw [h₂, Function.iterate_succ_apply']

lemma step (x : X) (hx : H.Adj a x) : ∃ g : H ≃g H, g a = x := by
  obtain ⟨g,_,hg⟩ := star x hx
  exact ⟨T.trans g, by change g (shift a) = x; rw [show shift a = b by decide, hg]⟩

lemma vertex (x : X) : ∃ g : H ≃g H, g a = x := by
  by_cases h : H.Adj a x
  · exact step x h
  have htwo : ∀ y : X, ¬ H.Adj a y → ∃ z, H.Adj a z ∧ H.Adj y z := by decide
  obtain ⟨y,h₁,h₂⟩ := htwo x h
  obtain ⟨g,rfl⟩ := step y h₁
  have hx : H.Adj a (g.symm x) := by
    apply g.map_rel_iff.mp
    rw [g.apply_symm_apply]
    exact h₂.symm
  obtain ⟨j,hj⟩ := step _ hx
  exact ⟨j.trans g, by change g (j a) = x; rw [hj,g.apply_symm_apply]⟩

lemma arc (x y : X) (h : H.Adj x y) :
    ∃ g : H ≃g H, g x = a ∧ g y = b := by
  obtain ⟨f,hf⟩ := vertex x
  have hx : f.symm x = a := by rw [← hf,f.symm_apply_apply]
  have hy : H.Adj a (f.symm y) := by
    rw [← hx]
    exact f.symm.map_rel_iff.mpr h
  obtain ⟨g,ha,hb⟩ := star _ hy
  refine ⟨f.symm.trans g.symm, ?_, ?_⟩
  · change g.symm (f.symm x) = a
    rw [hx]
    exact g.symm_apply_eq.mpr ha.symm
  · change g.symm (f.symm y) = b
    rw [← hb,g.symm_apply_apply]

lemma common (x y : X) (h : ¬ H.Adj x y) : ∃ z, H.Adj x z ∧ H.Adj y z := by
  have htwo : ∀ v : X, ¬ H.Adj a v → ∃ z, H.Adj a z ∧ H.Adj v z := by decide
  obtain ⟨g,rfl⟩ := vertex x
  obtain ⟨z,hz,hv⟩ := htwo (g.symm y) (fun e => h (by
    have := g.map_rel_iff.mpr e
    rwa [g.apply_symm_apply] at this))
  exact ⟨g z, g.map_rel_iff.mpr hz, by
    have := g.map_rel_iff.mpr hv
    rwa [g.apply_symm_apply] at this⟩

def good (x : X) : Prop := x ≠ a ∧ ¬ H.Adj a x

instance (x : X) : Decidable (good x) := by unfold good; infer_instance

lemma lower {V : Type} (G : SimpleGraph V) (f : V → X)
    (hr : ∀ x, x ≠ a → ∃ v, f v = x)
    (ha : ∀ u v, f u ≠ a → f v ≠ a → (G.Adj u v ↔ H.Adj (f u) (f v))) :
    ¬ has_neighbor_locating_coloring G 5 := by
  have h : ∀ x : {x // good x}, ∃ v, f v = x.val := fun x => hr _ x.property.1
  choose j hj using h
  have hinj : Function.Injective j := by
    intro u v he
    apply Subtype.ext
    rw [← hj u, ← hj v, he]
  intro hn
  have hle := neighbor_locating_five_local_bound G j hinj (by
    intro u v hne
    have hu : f (j u) ≠ a := (hj u).symm ▸ u.property.1
    have hv : f (j v) ≠ a := (hj v).symm ▸ v.property.1
    obtain ⟨z,hz,hz'⟩ := common _ _ (mt (ha _ _ hu hv).mpr hne)
    have hza : z ≠ a := by
      rintro rfl
      rw [hj u] at hz
      exact u.property.2 hz.symm
    obtain ⟨w,rfl⟩ := hr z hza
    exact ⟨w, (ha _ _ hu hza).mpr hz, (ha _ _ hv hza).mpr hz'⟩) hn
  have hsize : Fintype.card {x // good x} = 42 := by decide
  omega

def kept (edge : Bool) (u : X) : Prop := edge = true ∨ u ≠ a

def rel (edge : Bool) (u v : X) : Prop :=
  H.Adj u v ∧ (edge = false ∨ ¬ (u = a ∧ v = b ∨ u = b ∧ v = a))

instance (e : Bool) (u : X) : Decidable (kept e u) := by unfold kept; infer_instance
instance (e : Bool) (u v : X) : Decidable (rel e u v) := by unfold rel; infer_instance

def sees (e : Bool) (u : X) (i : Fin 6) : Prop :=
  ∃ w, kept e w ∧ rel e u w ∧ color w = i

instance (e : Bool) (u : X) (i : Fin 6) : Decidable (sees e u i) := by
  unfold sees; infer_instance

lemma proper : ∀ u v : X, H.Adj u v → color u ≠ color v := by decide

lemma splitVertex : ∀ u v : X, kept false u → kept false v → color u = color v →
    (∀ i, sees false u i ↔ sees false v i) → u = v := by decide

lemma splitEdge : ∀ u v : X, kept true u → kept true v → color u = color v →
    (∀ i, sees true u i ↔ sees true v i) → u = v := by decide

lemma transfer {V : Type} (G : SimpleGraph V) (e : Bool) (f : V → X)
    (hi : Function.Injective f) (hr : ∀ x, kept e x ↔ ∃ v, f v = x)
    (ha : ∀ u v, G.Adj u v ↔ rel e (f u) (f v)) :
    has_neighbor_locating_coloring G 6 ∧ ¬ has_neighbor_locating_coloring G 5 := by
  have keep (u : V) := (hr (f u)).mpr ⟨u,rfl⟩
  let C : G.Coloring (Fin 6) :=
    ⟨fun u => color (f u), fun {u v} h => proper _ _ ((ha u v).mp h).1⟩
  have sig (u : V) (i : Fin 6) : i ∈ C '' G.neighborSet u ↔ sees e (f u) i := by
    constructor
    · rintro ⟨w,hw,hw'⟩
      exact ⟨f w, keep w, (ha u w).mp hw, hw'⟩
    · rintro ⟨w,hw,h₁,h₂⟩
      obtain ⟨v,rfl⟩ := (hr w).mp hw
      exact ⟨v, (ha u v).mpr h₁, h₂⟩
  constructor
  · refine ⟨C, ?_⟩
    intro u v hc he
    have hs (i : Fin 6) : sees e (f u) i ↔ sees e (f v) i := by rw [← sig, ← sig, he]
    have test : ∀ x y, kept e x → kept e y → color x = color y →
        (∀ i, sees e x i ↔ sees e y i) → x = y := by
      cases e
      · exact splitVertex
      · exact splitEdge
    exact hi (test _ _ (keep u) (keep v) hc hs)
  · apply lower G f (fun x hx => (hr x).mp (Or.inr hx))
    intro u v hu hv
    rw [ha]
    simp [rel, hu, hv]

end Op3874Deletion

open Op3874Deletion

theorem op_3874_single_deletion_six :
    (∀ x, has_neighbor_locating_coloring (hoffman_singleton_graph.induce {v | v ≠ x}) 6 ∧
      ¬ has_neighbor_locating_coloring (hoffman_singleton_graph.induce {v | v ≠ x}) 5) ∧
    ∀ x y, hoffman_singleton_graph.Adj x y →
      has_neighbor_locating_coloring (hoffman_singleton_graph.deleteEdges {s(x,y)}) 6 ∧
      ¬ has_neighbor_locating_coloring (hoffman_singleton_graph.deleteEdges {s(x,y)}) 5 := by
  constructor
  · intro x
    obtain ⟨g,rfl⟩ := vertex x
    apply transfer _ false (fun v => g.symm v.val)
    · exact fun u v he => Subtype.ext (g.symm.injective he)
    · intro u
      constructor
      · intro hu
        have h : u ≠ a := by simpa [kept] using hu
        exact ⟨⟨g u, fun he => h (g.injective he)⟩, g.symm_apply_apply _⟩
      · rintro ⟨v,rfl⟩
        exact Or.inr (fun he => v.property (g.symm_apply_eq.mp he))
    · intro u v
      change H.Adj u.val v.val ↔ rel false (g.symm u.val) (g.symm v.val)
      simp only [rel, true_or, and_true, g.symm.map_rel_iff]
  · intro x y hxy
    obtain ⟨g,hx,hy⟩ := arc x y hxy
    apply transfer _ true g
    · exact g.injective
    · intro u
      exact ⟨fun _ => g.surjective u, fun _ => Or.inl rfl⟩
    · intro u v
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      change H.Adj u v ∧ _ ↔ _
      simp only [rel, ← hx, ← hy, g.map_rel_iff, g.injective.eq_iff,
        Bool.true_eq_false, false_or]
