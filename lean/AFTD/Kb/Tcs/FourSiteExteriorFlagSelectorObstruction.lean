import AFTD.Prelude
import AFTD.Kb.Tcs.V

/-!
# four_site_exterior_flag_selector_obstruction

Topic: graphs   Node: 4bc70b6b54de

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

Two different three-term mixtures of rooted four-site exterior forests have identical flagged monotone birth-time tables, including the number of components born at each of four levels, and differ on having two small components.
-/

open Finset
namespace FourVertexFringe
abbrev V := Fin 4
abbrev Forest := V → Option V
def fA : Forest := ![none,none,some 1,some 1]
def fB : Forest := ![none,some 0,none,some 2]
def fC : Forest := ![none,some 0,some 0,some 0]
def fD : Forest := ![none,some 0,some 0,some 2]
def fE : Forest := ![none,some 0,some 1,some 1]
def monotoneTime (F : Forest) (t : V → V) : Bool := decide (∀ x y : V,F x=some y → t y≤t x)
def newBlock (F : Forest) (t : V → V) (x : V) : Bool :=
  match F x with | none => true | some y => decide (t y<t x)
def letter (F : Forest) (t : V → V) (j : V) : ℕ×ℕ :=
  ((univ.filter (fun x : V => t x=j)).card,(univ.filter (fun x : V => t x=j ∧ newBlock F t x)).card)
def table (F : Forest) : Multiset (List (ℕ×ℕ)) :=
  ∑ t : V → V,if monotoneTime F t then {List.ofFn (letter F t)} else 0
def rootedAt (F : Forest) (x y : V) : Bool :=
  let next (z : V) := (F z).getD z
  decide (next (next (next x))=y ∧ F y=none)
def smallPair (F : Forest) : ℕ :=
  if (univ.filter (fun y : V => F y=none)).card=2 ∧
    ∀ y : V,(univ.filter (fun x : V => rootedAt F x y)).card≤2 then 1 else 0
end FourVertexFringe

set_option maxRecDepth 18000 in
set_option maxHeartbeats 600000 in
open Finset SimpleGraph  FourVertexFringe in
theorem four_site_exterior_flag_selector_obstruction :
    FourVertexFringe.table FourVertexFringe.fB+FourVertexFringe.table FourVertexFringe.fC+FourVertexFringe.table FourVertexFringe.fE=FourVertexFringe.table FourVertexFringe.fA+FourVertexFringe.table FourVertexFringe.fD+FourVertexFringe.table FourVertexFringe.fD ∧
    FourVertexFringe.smallPair FourVertexFringe.fB+FourVertexFringe.smallPair FourVertexFringe.fC+FourVertexFringe.smallPair FourVertexFringe.fE≠FourVertexFringe.smallPair FourVertexFringe.fA+FourVertexFringe.smallPair FourVertexFringe.fD+FourVertexFringe.smallPair FourVertexFringe.fD := by
  decide
