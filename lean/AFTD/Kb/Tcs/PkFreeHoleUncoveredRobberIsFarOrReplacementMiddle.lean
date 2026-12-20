import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.PkFreeHoleTightArcHasBothEndpoints
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.IsPkFree

/-!
# pk_free_hole_uncovered_robber_is_far_or_replacement_middle

Topic: graphs   Node: fccaccbf3abf

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

At a k-hole with all but three consecutive sites occupied, a robber beyond immediate capture is either outside the closed neighborhood of the entire hole or can serve as the middle site of a k-hole with all the other original sites unchanged.
-/

theorem pk_free_hole_uncovered_robber_is_far_or_replacement_middle {V : Type*} (G : SimpleGraph V)
    {k : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (r : V)
    (safe : ¬Op606Train.covered G (Op606Rotation.block f) r) :
    (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∨
    ∃ g : SimpleGraph.cycleGraph k ↪g G, g ⟨1,by omega⟩=r ∧ ∀ t, t.val≠1 → g t=f t := by
  have away (i : Fin k) (h : 3≤ i.val) : r≠f i ∧ ¬G.Adj r (f i) := by
    let j : Fin (k-3):=⟨i.val-3,by have:=i.isLt;omega⟩
    have eq : Op606Rotation.block f j=f i:=by
      unfold Op606Rotation.block;apply congrArg f;apply Fin.ext;dsimp [j];omega
    exact ⟨fun e => safe ⟨j,.inl (eq.trans e.symm)⟩,
      fun e => safe ⟨j,.inr (eq.symm ▸ e.symm)⟩⟩
  by_cases same : r=f ⟨1,by omega⟩
  · exact .inr ⟨f,same.symm,fun i _ => rfl⟩
  have off (i) : r≠f i := by
    intro e
    by_cases b : 3≤ i.val
    · exact (away i b).1 e
    by_cases a : i.val=1
    · exact same (e.trans (congrArg f (Fin.ext a)))
    let j : Fin k:=⟨if i.val=0 then k-1 else 3,by split <;> omega⟩
    apply (away j (by dsimp [j];split <;> omega)).2
    rw [e,f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
    dsimp [j,Op606Long.cyclic];split <;> omega
  by_cases yes : ∃ i, G.Adj r (f i)
  · right
    let p : SimpleGraph.pathGraph 1 ↪g G:={
      toFun:=fun _ => r
      inj':=fun _ _ _ => Subsingleton.elim .. 
      map_rel_iff':=by
        intro i j
        rw [Subsingleton.elim i j]
        exact iff_of_false (G.loopless.irrefl _) ((SimpleGraph.pathGraph 1).loopless.irrefl _) }
    have ends:=pk_free_hole_tight_arc_has_both_endpoints G (by decide : 0<1) (by omega)
      hp f p (fun _ i => off i) 0 rfl (fun _ _ _ => Subsingleton.elim ..) yes
      (fun i e => by by_contra! bad; exact (away i (by omega)).2 e)
    have shape (i : Fin k) (ne : i.val≠1) : G.Adj r (f i) ↔ i.val=0 ∨ i.val=2 := by
      constructor
      · intro e;by_contra! bad;exact (away i (by omega)).2 e
      · rintro (a|a)
        · rw [show i=⟨0,by omega⟩ from Fin.ext a];exact ends.1
        · rw [show i=⟨2,by omega⟩ from Fin.ext a];exact ends.2
    obtain ⟨g,eg,og⟩:=Op606Double.swapHole f ⟨1,by omega⟩ r off (by
      intro t ne
      have h : t.val≠1:=fun e => ne (Fin.ext e)
      rw [shape _ h,Op606Long.cycle_adjacency (by omega)]
      dsimp [Op606Long.cyclic];omega)
    exact ⟨g,eg,fun i n => og i (fun e => n (congrArg Fin.val e))⟩
  · exact .inl (fun i => ⟨off i,fun e => yes ⟨i,e⟩⟩)
