import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatingExitTwoTurnCapture
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete

/-!
# pk_free_hole_capture_after_refilling_exposed_site

Topic: graphs   Node: 7216217c0540

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

Consider a connected far region at a k-hole. Suppose the exits exposed by releasing the cop at site 3 include a gate a. Once another cop refills site 3 from site 4, assume that a or the remaining cycle guards cover every neighbor outside the exposed class of every exposed exit. Then k minus three cops can capture from the original block. The criterion applies in particular when the exposed exits form a module, including independent false twins.
-/

theorem pk_free_hole_capture_after_refilling_exposed_site {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : 6≤k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (D : Set V)
    (conn : (G.induce D).Preconnected) (far : ∀ x∈D, ∀ j, x≠f j ∧ ¬G.Adj x (f j))
    (boundary : ∀ x∈D, ∀ z, G.Adj x z → z∈D ∨ ∃ j, G.Adj z (f j))
    (a : V) (ha : a∈op606ExposedExits G f D)
    (outer : ∀ q∈op606ExposedExits G f D, ∀ w∉op606ExposedExits G f D, G.Adj q w →
      (a=w ∨ G.Adj a w) ∨ ∃ j : Fin k, (j.val=3 ∨ 5 ≤ j.val) ∧ (f j=w ∨ G.Adj (f j) w)) :
    ∀ r∈D, CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  classical
  let A := op606ExposedExits G f D
  let s : Fin k := ⟨3,by omega⟩
  let i : Fin (k-3) := ⟨0,by omega⟩
  let j : Fin (k-3) := ⟨1,by omega⟩
  have ji : j≠i := fun eq => by have h:=congrArg Fin.val eq; change 1=0 at h; omega
  let C := Op606Rotation.block f
  have atSite (z : V) (hz : z∈A) : G.Adj (f s) z := by
    obtain ⟨⟨u,hu,uz⟩,touch,miss⟩ := hz
    obtain ⟨t,az⟩ := Op606Rotation.boundary_cover hk hp f (far u hu) uz touch
    let index : Fin k := ⟨t.val+3,by have := t.isLt; omega⟩
    change G.Adj (f index) z at az
    have val : index.val=3 := by
      by_contra ne
      exact (miss index (by dsimp [index] at *; omega)).2 az.symm
    exact (show index=s from Fin.ext val) ▸ az
  obtain ⟨⟨u,hu,ua⟩,touch,miss⟩ := ha
  have allD := pk_free_hole_four_site_gate_complete G (by omega) hp f D conn far a
    (fun t eq => (far u hu t).2 (eq ▸ ua)) touch
    (fun t e => by by_contra! hi; exact (miss t hi).2 e) ⟨u,hu,ua.symm⟩
  have ain : a∈A := ⟨⟨u,hu,ua⟩,touch,miss⟩
  let C₁ := Function.update C i a
  let C₂ := Function.update C₁ j (f s)
  have ai : C₁ i=a := Function.update_self ..
  have ai' : C₂ i=a := (Function.update_of_ne (Ne.symm ji) _ _).trans ai
  have js : C₂ j=f s := Function.update_self ..
  have occupied (t : Fin k) (ht : 5 ≤ t.val) : ∃ c, C₂ c=f t := by
    let c : Fin (k-3) := ⟨t.val-3,by have := t.isLt; omega⟩
    have ci : c≠i := fun eq => by have h:=congrArg Fin.val eq; change t.val-3=0 at h; omega
    have cj : c≠j := fun eq => by have h:=congrArg Fin.val eq; change t.val-3=1 at h; omega
    refine ⟨c,(Function.update_of_ne cj _ _).trans ((Function.update_of_ne ci _ _).trans ?_)⟩
    exact congrArg f (Fin.ext (by change t.val-3+3=t.val; omega))
  intro r hr
  apply CopsCanWinFrom.step _ _ C₁
  · intro c; by_cases eq : c=i
    · subst c; exact .inr (ai ▸ atSite a ain)
    · exact .inl (Function.update_of_ne eq _ _)
  intro q mq
  by_cases hit : Op606Train.covered G C₁ q
  · exact Op606Rotation.covered_win hit
  have out : q∉D := fun h => hit ⟨i,.inr (ai ▸ allD q h)⟩
  have rq := mq.resolve_left (fun eq => out (eq ▸ hr))
  have close := (boundary r hr q rq).resolve_left out
  have aq : q∈A := by
    refine ⟨⟨r,hr,rq⟩,close,?_⟩
    intro t ht
    let c : Fin (k-3) := ⟨t.val-3,by have := t.isLt; omega⟩
    have ci : c≠i := fun eq => by have h:=congrArg Fin.val eq; change t.val-3=0 at h; omega
    have pos : C₁ c=f t := (Function.update_of_ne ci _ _).trans (congrArg f (Fin.ext (by change t.val-3+3=t.val; omega)))
    exact ⟨fun eq => hit ⟨c,.inl (pos.trans eq.symm)⟩,fun e => hit ⟨c,.inr (pos ▸ e.symm)⟩⟩
  apply CopsCanWinFrom.step _ _ C₂
  · intro c; by_cases eq : c=j
    · subst c; right
      have t : C₁ j=f ⟨4,by omega⟩ := Function.update_of_ne ji _ _
      rw [t,js]
      exact f.map_rel_iff.mpr ((Op606Canonical.cycle_nat _ _).mpr (.inr (.inl rfl)))
    · exact .inl (Function.update_of_ne eq _ _)
  intro w mw
  apply Op606Rotation.covered_win
  by_cases aw : w∈A
  · exact ⟨j,.inr (js ▸ atSite w aw)⟩
  have qw := mw.resolve_left (fun eq => aw (eq ▸ aq))
  rcases outer q aq w aw qw with h|⟨t,ht,h⟩
  · exact ⟨i,ai' ▸ h⟩
  · rcases ht with eq|large
    · have te : t=s := Fin.ext eq
      exact ⟨j,js ▸ te ▸ h⟩
    · obtain ⟨c,pc⟩ := occupied t large
      exact ⟨c,pc ▸ h⟩
