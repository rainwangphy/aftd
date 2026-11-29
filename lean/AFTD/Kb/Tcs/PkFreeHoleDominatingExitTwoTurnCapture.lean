import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.PkFreeHoleTailAttachmentOutsideShortArc
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_dominating_exit_two_turn_capture

Topic: graphs   Node: 4c5a3de28063

Provenance: helper lemma. OP-606, longest-hole campaign in arXiv:2610.36290. Experiments 44743, 44746, 44748 and 44749.

In a P_k-free graph with an induced k-cycle, k at least six, let D be a connected far region whose boundary vertices have neighbors on the cycle. Start cops on sites 3 through k−1. Suppose a gate a belongs to the exits left uncovered by sites 4 through k−1, and every such exit is equal or adjacent to a. The cops have a single legal joint move after which every possible robber reply from every start in D is within one move of capture.
-/

def op606ExposedExits {V : Type*} {k : ℕ} (G : SimpleGraph V) (f : SimpleGraph.cycleGraph k ↪g G) (D : Set V) : Set V :=
  {a | (∃ u∈D, G.Adj u a) ∧ (∃ j, G.Adj a (f j)) ∧
    ∀ j : Fin k, 4 ≤ j.val → a ≠ f j ∧ ¬G.Adj a (f j)}

theorem pk_free_hole_dominating_exit_two_turn_capture {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : 6 ≤ k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (far : ∀ x∈D, ∀ j, x ≠ f j ∧ ¬G.Adj x (f j))
    (boundary : ∀ u∈D, ∀ z, G.Adj u z → z∈D ∨ ∃ j, G.Adj z (f j))
    (a : V) (ha : a∈op606ExposedExits G f D)
    (dom : ∀ b∈op606ExposedExits G f D, a=b ∨ G.Adj a b) :
    ∃ C' : Fin (k-3) → V,
      (∀ i, C' i=f ⟨i.val+3,by have := i.isLt; omega⟩ ∨ G.Adj (f ⟨i.val+3,by have := i.isLt; omega⟩) (C' i)) ∧
      ∀ r∈D, ∀ z, z=r ∨ G.Adj r z → ∃ i, C' i=z ∨ G.Adj (C' i) z := by
  classical
  obtain ⟨hmeet,htouch,hfree⟩ := ha
  obtain ⟨u,hu,huA⟩ := hmeet
  have hAway (j : Fin k) : a ≠ f j := by
    intro h
    exact (far u hu j).2 (h ▸ huA)
  have complete := pk_free_hole_four_site_gate_complete G (by omega) hp f D hD far a hAway htouch
      (fun j h => by by_contra! hh; exact (hfree j hh).2 h) ⟨u,hu,huA.symm⟩
  let p : SimpleGraph.pathGraph 2 ↪g G := {
    toFun := ![u,a]
    inj' := by
      have h₁ := huA.ne
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    map_rel_iff' := by
      have h₁ := huA.symm
      intro i j
      change G.Adj (![u,a] i) (![u,a] j) ↔ (SimpleGraph.pathGraph 2).Adj i j
      fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj] <;> first | assumption | decide }
  have apart (i : Fin 2) (j : Fin k) : p i ≠ f j := by
    fin_cases i
    · exact (far u hu j).1
    · exact hAway j
  have onlyEnd (i : Fin 2) (j : Fin k) (h : G.Adj (p i) (f j)) : i=1 := by
    fin_cases i
    · exact ((far u hu j).2 h).elim
    · rfl
  obtain ⟨j,hj,hja⟩ := pk_free_hole_tail_attachment_outside_short_arc G (by decide : 0<2) (by omega)
      hp f p apart 1 (by decide) onlyEnd htouch
  change G.Adj a (f j) at hja
  have hj₃ : j.val=3 := by
    by_contra h
    exact (hfree j (by omega)).2 hja
  let ix (i : Fin (k-3)) : Fin k := ⟨i.val+3,by have := i.isLt; omega⟩
  let z₀ : Fin (k-3) := ⟨0,by omega⟩
  let C (i : Fin (k-3)) := f (ix i)
  let C' := Function.update C z₀ a
  have hc₀ : C' z₀=a := Function.update_self ..
  refine ⟨C',?_,?_⟩
  · intro i
    by_cases hi : i=z₀
    · subst i
      have heq : ix z₀ = j := Fin.ext (by change 0+3=j.val; omega)
      right
      change G.Adj (f (ix z₀)) (C' z₀)
      rwa [heq,hc₀,G.adj_comm]
    · exact Or.inl (Function.update_of_ne hi _ _)
  · intro r hr z hz
    by_cases hD' : z∈D
    · exact ⟨z₀,.inr (hc₀ ▸ complete z hD')⟩
    have hadj : G.Adj r z := hz.resolve_left (fun h => hD' (h ▸ hr))
    have near := (boundary r hr z hadj).resolve_left hD'
    by_cases hcovered : ∃ j : Fin k, 4 ≤ j.val ∧ (z=f j ∨ G.Adj z (f j))
    · obtain ⟨j,hj,h⟩ := hcovered
      let i : Fin (k-3) := ⟨j.val-3,by have := j.isLt; omega⟩
      have hi : i ≠ z₀ := by
        intro hi
        have hh := congrArg Fin.val hi
        change j.val-3=0 at hh
        omega
      have hix : ix i=j := Fin.ext (by change j.val-3+3=j.val; omega)
      have hc : C' i=f j := (Function.update_of_ne hi _ _).trans (congrArg f hix)
      exact ⟨i,hc ▸ h.imp Eq.symm (fun edge => edge.symm)⟩
    · have hfree' (j : Fin k) (hj : 4≤j.val) : z≠f j ∧ ¬G.Adj z (f j) :=
        ⟨fun he => hcovered ⟨j,hj,.inl he⟩,fun he => hcovered ⟨j,hj,.inr he⟩⟩
      exact ⟨z₀,hc₀ ▸ dom z ⟨⟨r,hr,hadj⟩,near,hfree'⟩⟩
