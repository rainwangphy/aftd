import AFTD.Prelude
import AFTD.Kb.Tcs.Op3874SingleDeletionSix
import AFTD.Kb.Tcs.HoffmanSingletonGraph
import AFTD.Kb.Tcs.HoffmanSingletonGraphAdjDecidable
import AFTD.Kb.Tcs.G

/-!
# op_3874_prescribed_exception

Topic: graphs   Node: 5c300268447b

Provenance: original. Related work: OP-3874, arXiv:2612.25442, Open Question 4. The table is the one-collision vector from #71292. The stabilizer permutation is constructed in #72000.

For any two distinct nonadjacent vertices x and y of the graph in OP-3874, there exists a proper six-coloring of the entire graph in which the only distinct vertices sharing both a color and a neighborhood color set are x and y.
-/

namespace Op3874Deletion
open SimpleGraph
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def d : X := .inr (1,4)
def t : X := .inr (1,0)

def cycleSix : X → X
  | .inl (x,y) =>
    match x.val, y.val with
    | 0, 0 => .inr (2, 0)
    | 0, 1 => .inl (3, 1)
    | 0, 2 => .inr (1, 3)
    | 0, 3 => .inl (1, 4)
    | 0, 4 => .inr (2, 2)
    | 1, 0 => .inl (0, 1)
    | 1, 1 => .inr (2, 1)
    | 1, 2 => .inl (4, 4)
    | 1, 3 => .inr (4, 3)
    | 1, 4 => .inr (4, 1)
    | 2, 0 => .inr (0, 0)
    | 2, 1 => .inr (0, 2)
    | 2, 2 => .inl (2, 2)
    | 2, 3 => .inl (2, 3)
    | 2, 4 => .inr (0, 3)
    | 3, 0 => .inl (0, 4)
    | 3, 1 => .inr (1, 4)
    | 3, 2 => .inr (1, 2)
    | 3, 3 => .inl (4, 1)
    | 3, 4 => .inr (3, 4)
    | 4, 0 => .inr (3, 0)
    | 4, 1 => .inr (3, 3)
    | 4, 2 => .inl (1, 1)
    | 4, 3 => .inr (4, 2)
    | 4, 4 => .inl (3, 4)
    | _, _ => .inl (0, 0)
  | .inr (x,y) =>
    match x.val, y.val with
    | 0, 0 => .inl (0, 0)
    | 0, 1 => .inl (3, 2)
    | 0, 2 => .inr (1, 0)
    | 0, 3 => .inr (4, 0)
    | 0, 4 => .inl (3, 3)
    | 1, 0 => .inr (2, 3)
    | 1, 1 => .inr (3, 2)
    | 1, 2 => .inl (0, 3)
    | 1, 3 => .inl (1, 0)
    | 1, 4 => .inl (0, 2)
    | 2, 0 => .inl (4, 3)
    | 2, 1 => .inl (3, 0)
    | 2, 2 => .inl (4, 2)
    | 2, 3 => .inr (3, 1)
    | 2, 4 => .inr (2, 4)
    | 3, 0 => .inl (1, 2)
    | 3, 1 => .inr (4, 4)
    | 3, 2 => .inr (1, 1)
    | 3, 3 => .inl (1, 3)
    | 3, 4 => .inl (4, 0)
    | 4, 0 => .inl (2, 4)
    | 4, 1 => .inr (0, 1)
    | 4, 2 => .inl (2, 0)
    | 4, 3 => .inr (0, 4)
    | 4, 4 => .inl (2, 1)
    | _, _ => .inl (0, 0)

noncomputable def U : H ≃g H := isoOf cycleSix (by decide) (by decide)

lemma around (x : X) (hx : H.Adj a x) (hb : x ≠ b) :
    ∃ g : H ≃g H, g b = b ∧ g t = x := by
  have h : ∀ y : X, H.Adj a y → y ≠ b →
      ∃ i : Fin 6, (cycleSix^[i.val]) t = y := by decide
  obtain ⟨i, rfl⟩ := h x hx hb
  suffices ∀ n : ℕ, ∃ g : H ≃g H, g b = b ∧ g t = (cycleSix^[n]) t from this i
  intro n
  induction n with
  | zero => exact ⟨RelIso.refl _,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨g,h₁,h₂⟩ := ih
    refine ⟨g.trans U, ?_, ?_⟩
    · change cycleSix (g b) = b
      rw [h₁]
      decide
    · change cycleSix (g t) = _
      rw [h₂, Function.iterate_succ_apply']

lemma pair (x y : X) (h : x ≠ y) (hne : ¬ H.Adj x y) :
    ∃ g : H ≃g H, g x = a ∧ g y = d := by
  obtain ⟨z,hx,hy⟩ := common x y hne
  obtain ⟨g,hz,hb⟩ := arc z x hx.symm
  obtain ⟨j,hj,ht⟩ := around (g y) (by rw [← hz]; exact g.map_rel_iff.mpr hy.symm)
    (by rw [← hb]; exact g.injective.ne h.symm)
  have h₁ : T a = b := by change shift a = b; decide
  have h₂ : T d = t := by change shift d = t; decide
  refine ⟨(g.trans j.symm).trans T.symm, ?_, ?_⟩
  · change T.symm (j.symm (g x)) = a
    rw [hb, T.symm_apply_eq, h₁, j.symm_apply_eq, hj]
  · change T.symm (j.symm (g y)) = d
    rw [T.symm_apply_eq, h₂, j.symm_apply_eq, ht]

def present (u : X) (i : Fin 6) : Prop := ∃ w, H.Adj u w ∧ color w = i

instance (u : X) (i : Fin 6) : Decidable (present u i) := by
  unfold present
  infer_instance

def exception (u v : X) : Prop := u = a ∧ v = d ∨ u = d ∧ v = a

instance (u v : X) : Decidable (exception u v) := by
  unfold exception
  infer_instance

def equalProfile (u v : X) : Prop := ∀ i : Fin 6, present u i ↔ present v i

instance (u v : X) : Decidable (equalProfile u v) := by
  unfold equalProfile
  infer_instance

lemma table : ∀ u v : X, u ≠ v → color u = color v →
    (equalProfile u v ↔ exception u v) := by decide

end Op3874Deletion
open Op3874Deletion

theorem op_3874_prescribed_exception
    (x y : (ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5))
    (h : x ≠ y) (hne : ¬ hoffman_singleton_graph.Adj x y) :
    ∃ C : hoffman_singleton_graph.Coloring (Fin 6), ∀ u v, u ≠ v →
      ((C u = C v ∧ C '' hoffman_singleton_graph.neighborSet u =
          C '' hoffman_singleton_graph.neighborSet v) ↔
        (u = x ∧ v = y ∨ u = y ∧ v = x)) := by
  obtain ⟨g,hx,hy⟩ := pair x y h hne
  let C : H.Coloring (Fin 6) :=
    ⟨fun u => color (g u), fun {u v} e => proper _ _ (g.map_rel_iff.mpr e)⟩
  have sig (u : X) (i : Fin 6) :
      i ∈ C '' H.neighborSet u ↔ ∃ w, H.Adj (g u) w ∧ color w = i := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact ⟨g w, g.map_rel_iff.mpr hw, he⟩
    · rintro ⟨w,hw,he⟩
      obtain ⟨v,rfl⟩ := g.surjective w
      exact ⟨v, g.map_rel_iff.mp hw, he⟩
  refine ⟨C, ?_⟩
  intro u v huv
  have e : (C '' H.neighborSet u = C '' H.neighborSet v) ↔
      equalProfile (g u) (g v) := by
    rw [Set.ext_iff]
    simp only [sig, equalProfile, present]
  have hc : C x = C y := by
    change color (g x) = color (g y)
    rw [hx,hy]
    decide
  have ht (he : C u = C v) : C '' H.neighborSet u = C '' H.neighborSet v ↔
      u = x ∧ v = y ∨ u = y ∧ v = x := by
    rw [e, table _ _ (g.injective.ne huv) he, exception, ← hx, ← hy]
    simp only [g.injective.eq_iff]
  constructor
  · exact fun hh => (ht hh.1).mp hh.2
  · intro hh
    have hu : C u = C v := by
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hc
      · exact hc.symm
    exact ⟨hu,(ht hu).mpr hh⟩
