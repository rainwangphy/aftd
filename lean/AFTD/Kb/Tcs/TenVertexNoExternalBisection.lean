import AFTD.Prelude
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.Op2378PetersenEdges

/-!
# ten_vertex_no_external_bisection

Topic: graphs   Node: 80bf6184aa3d

Provenance: helper lemma. OP-3848, the proposed external bisection triple question. Step towards the criterion for cyclically four-edge-connected cubic graphs.

The order-ten graph formed by an outer pentagon, an inner pentagram and their five spokes has no external bisection.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace CutTriple
variable {V : Type} [DecidableEq V]
abbrev Steps (V : Type) := List (V × List (V × V × V))

def keys (s : Steps V) := s.map Prod.fst

def test (c : V → Bool) (w : V × V × V) : Bool :=
  (c w.1 != c w.2.1) || (c w.1 != c w.2.2)

def rows : Steps V → List (V → Bool)
  | [] => [fun _ => false]
  | (v,W)::s =>
    ((rows s).flatMap fun c => [Function.update c v true, Function.update c v false]).filter
      fun c => W.all (test c)

def cuts (s : Steps V) :=
  (rows s).filter (fun c => 2 * (keys s).countP c == (keys s).length)

def valid (G : SimpleGraph V) [DecidableRel G.Adj] : Steps V → Bool
  | [] => true
  | (v,W)::s => valid G s && W.all fun w =>
      decide (G.Adj w.1 w.2.1 ∧ G.Adj w.1 w.2.2 ∧ w.2.1 ≠ w.2.2 ∧
        w.1 ∈ v :: keys s ∧ w.2.1 ∈ v :: keys s ∧ w.2.2 ∈ v :: keys s)

def share (e : List (V × V)) (c d : V → Bool) :=
  e.any fun p => c p.1 == c p.2 && d p.1 == d p.2

def overlaps (s : Steps V) (e : List (V × V)) : Bool :=
  (cuts s).all fun c => (cuts s).all fun d => share e c d

end CutTriple

namespace CutTriple
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma rows_complete (s : Steps V) (ok : valid G s = true)
    {c : V → Bool} (h : is_external_bisection G c) :
    ∃ d ∈ rows s, ∀ v ∈ keys s, d v = c v := by
  induction s with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp [keys]⟩
  | cons p s ih =>
    obtain ⟨v,W⟩ := p
    rw [valid,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨d,hd,eq⟩ := ih ok.1
    let f := Function.update d v (c v)
    have same : ∀ x ∈ keys ((v,W)::s), f x = c x := by
      intro x hx
      change x ∈ v :: keys s at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [f]
      by_cases e : x=v
      · simp [f,e]
      simp [f,e,eq x hx]
    refine ⟨f,?_,same⟩
    rw [rows,List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨d,hd,?_⟩,List.all_eq_true.mpr ?_⟩
    · unfold f
      cases c v <;> simp
    intro w hw
    obtain ⟨a,b,ne,x,y,z⟩ := of_decide_eq_true (ok.2 w hw)
    unfold test
    rw [same _ x,same _ y,same _ z]
    by_cases e : c w.1 = c w.2.1
    · have u : c w.1 ≠ c w.2.2 := fun t => ne (h.2 _ _ _ a b e t)
      simp [u]
    simp [e]

lemma complete (s : Steps V) (ok : valid G s = true) (nd : (keys s).Nodup)
    (all : (keys s).toFinset = Finset.univ)
    {c : V → Bool} (h : is_external_bisection G c) : c ∈ cuts s := by
  obtain ⟨d,hd,eq⟩ := rows_complete s ok h
  have dc : d=c := funext fun v => eq v (List.mem_toFinset.mp (by rw [all];simp))
  subst d
  have b := h.1
  rw [← Finset.card_univ,← all,nd.card_eq_countP,List.toFinset_card_of_nodup nd] at b
  exact List.mem_filter.mpr ⟨hd,beq_iff_eq.mpr (by simpa using b)⟩

end CutTriple

namespace CutTriple
def ten : Steps (Fin 10) :=
  [(9, [(4, 0, 9), (4, 3, 9), (6, 1, 9), (6, 8, 9), (7, 2, 9), (7, 5, 9), (9, 4, 6), (9, 4, 7), (9, 6, 7)]),
   (8, [(3, 2, 8), (3, 4, 8), (5, 0, 8), (5, 7, 8), (6, 1, 8), (8, 3, 5), (8, 3, 6), (8, 5, 6)]),
   (7, [(2, 1, 7), (2, 3, 7), (5, 0, 7), (7, 2, 5)]),
   (6, [(1, 0, 6), (1, 2, 6)]),
   (5, [(0, 1, 5), (0, 4, 5)]),
   (4, [(0, 1, 4), (3, 2, 4), (4, 0, 3)]),
   (3, [(2, 1, 3)]),
   (2, [(1, 0, 2)]),
   (1, []),
   (0, [])]
end CutTriple

open CutTriple in
theorem ten_vertex_no_external_bisection (c : Fin 10 → Bool) :
    ¬ is_external_bisection op_2378_petersen_graph c := by
  letI : DecidableRel op_2378_petersen_graph.Adj := by unfold op_2378_petersen_graph; infer_instance
  intro h
  have he := complete ten (G:=op_2378_petersen_graph) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h
  have hz : (cuts ten).length = 0 := by decide +kernel
  rw [List.eq_nil_of_length_eq_zero hz] at he
  exact List.not_mem_nil he
