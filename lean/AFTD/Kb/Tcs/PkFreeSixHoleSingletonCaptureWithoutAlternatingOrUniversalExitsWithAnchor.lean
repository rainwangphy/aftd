import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossEveryExitMissesEachPureType
import AFTD.Kb.Tcs.PkFreeSixHoleMask27ForcesIndependentPureGuards
import AFTD.Kb.Tcs.PkFreeSixHoleMask31ForcesIndependentPureGuards
import AFTD.Kb.Tcs.PkFreeSixHolePureExitChasedFromTwoPureGuards
import AFTD.Kb.Tcs.PkFreeSixHoleMask27IndependentGateChase
import AFTD.Kb.Tcs.PkFreeSixHoleMask23IndependentGateChaseUnderOriginalLoss
import AFTD.Kb.Tcs.PkFreeSixHoleMask31IndependentGateChaseUnderOriginalLoss
import AFTD.Kb.Tcs.PkFreeSixHoleDegreeEightDisjointNonpureExitWins
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pk_free_six_hole_singleton_capture_without_alternating_or_universal_exits_with_anchor

Topic: graphs   Node: 1cc5294248dc

Provenance: helper lemma. Proposed reduction for OP-606, arXiv:2610.36290, Conjecture 1.1; experiments 46359, 46360, 46363, 46419 and 46420.

In a finite connected graph without an induced six-vertex path, three consecutive cycle cops capture a singleton far robber if every exit both misses a cycle site and does not see exactly one whole parity class, and some exit has, after a cycle rotation, the four-contact mask 27 or the five-contact mask 31.
-/

namespace Op606AnchoredChase

def shift (b : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun := fun i => i+b
  invFun := fun i => i-b
  left_inv := fun _ => add_sub_cancel_right _ _
  right_inv := fun _ => sub_add_cancel _ _

theorem restore {V : Type*} {G : SimpleGraph V} {z : V} (P : Fin 3 → V) (b : Fin 3)
    (win : CopsCanWinFrom G 3 ![P (0+b),P (1+b),P (2+b)] z) : CopsCanWinFrom G 3 P z := by
  let e := shift b
  have rearrange : ![P (0+b),P (1+b),P (2+b)] = fun i => P (e i) := by
    funext i; fin_cases i <;> rfl
  rw [rearrange] at win
  simpa only [Equiv.apply_symm_apply] using Op606Triangle.reindex e.symm win

theorem rotated {V : Type*} {G : SimpleGraph V} {f : SimpleGraph.cycleGraph 6 ↪g G}
    {P : Fin 3 → V} (sig : ∀ j, Op606Pure.signature f j (P j)) (s : Fin 6) (j : Fin 3) :
    Op606Pure.signature (Op606Rotation.turn f s) j (P (j+Op606Pure.grp s)) := by
  intro i
  have eq : ∀ (i s : Fin 6) (j : Fin 3),
      (Op606Pure.grp (i+s)=j+Op606Pure.grp s ↔ Op606Pure.grp i=j) := by decide
  exact (sig _ (i+s)).trans (eq i s j)

theorem independent {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (s : Fin 6) (P : Fin 3 → V) (y : V)
    (sig : ∀ j, Op606Pure.signature f j (P j)) (avoid : ∀ j, ¬G.Adj y (P j))
    (anchor : Op606Force.sign (Op606Rotation.turn f s) y 27 ∨ Op606Force.sign (Op606Rotation.turn f s) y 31) :
    ∀ i j, i≠j → ¬G.Adj (P i) (P j) := by
  let b := Op606Pure.grp s
  let Q (i : Fin 3) := P (i+b)
  let g := Op606Rotation.turn f s
  have guards : ¬G.Adj (Q 0) (Q 1) ∧ ¬G.Adj (Q 0) (Q 2) ∧ ¬G.Adj (Q 1) (Q 2) := by
    rcases anchor with m|m
    · exact pk_free_six_hole_mask27_forces_independent_pure_guards G hp g _ _ _ y
        (rotated sig s 0) (rotated sig s 1) (rotated sig s 2) m (avoid _) (avoid _) (avoid _)
    · exact pk_free_six_hole_mask31_forces_independent_pure_guards G hp g _ _ _ y
        (rotated sig s 0) (rotated sig s 1) (rotated sig s 2) m (avoid _) (avoid _) (avoid _)
  have indep (i j : Fin 3) (ne : i≠j) : ¬G.Adj (Q i) (Q j) := by
    rcases guards with ⟨a,c,d⟩
    have back01 : ¬G.Adj (Q 1) (Q 0) := fun e => a e.symm
    have back02 : ¬G.Adj (Q 2) (Q 0) := fun e => c e.symm
    have back12 : ¬G.Adj (Q 2) (Q 1) := fun e => d e.symm
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | assumption
  intro i j ne
  have diff : i-b ≠ j-b := by intro eq; exact ne (by simpa only [sub_add_cancel] using congrArg (fun x : Fin 3 => x+b) eq)
  simpa only [Q,sub_add_cancel] using indep (i-b) (j-b) diff

theorem high {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r z : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ x, G.Adj r x → ∃ i, G.Adj x (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r)
    (P : Fin 3 → V) (near : ∀ j, G.Adj r (P j)) (sig : ∀ j, Op606Pure.signature f j (P j))
    (indep : ∀ i j, i≠j → ¬G.Adj (P i) (P j)) (away : ∀ j, ¬G.Adj z (P j))
    (rz : G.Adj r z) (s : Fin 6)
    (profile : Op606Force.sign (Op606Rotation.turn f s) z 23 ∨
      Op606Force.sign (Op606Rotation.turn f s) z 27 ∨ Op606Force.sign (Op606Rotation.turn f s) z 31) :
    CopsCanWinFrom G 3 P z := by
  let b := Op606Pure.grp s
  let g := Op606Rotation.turn f s
  let Q (i : Fin 3) := P (i+b)
  have far' (i) : r≠g i ∧ ¬G.Adj r (g i) := far (i+s)
  have single' x (h : G.Adj r x) : ∃ i, G.Adj x (g i) := by
    obtain ⟨j,e⟩ := single x h
    exact ⟨j-s,by change G.Adj x (f (j-s+s)); simpa using e⟩
  have loss := Op606GateCount.turn_loses G (by decide) hp f r far single lose s
  have masks : ∀ (a : Fin 3) (i : Fin 6),
      (Op606Pure.grp i=a ↔ ((![9,18,36] : Fin 3 → Nat) a).testBit i.val=true) := by decide
  have ss (a : Fin 3) : Op606Force.sign g (Q a) ((![9,18,36] : Fin 3 → Nat) a) :=
    fun i => (rotated sig s a i).trans (masks a i)
  have neq : ∀ b : Fin 3, (0+b≠1+b) ∧ (0+b≠2+b) ∧ (1+b≠2+b) := by decide
  have n01 := indep _ _ (neq b).1
  have n02 := indep _ _ (neq b).2.1
  have n12 := indep _ _ (neq b).2.2
  apply restore P b
  rcases profile with m|m|m
  · exact pk_free_six_hole_mask23_independent_gate_chase_under_original_loss G hc hp g r (Q 0) (Q 1) (Q 2) z
      far' single' loss (near _) (near _) (near _) rz (ss 0) (ss 1) (ss 2) m n01 n02 n12 (away _) (away _) (away _)
  · exact pk_free_six_hole_mask27_independent_gate_chase G hp g r (Q 0) (Q 1) (Q 2) z
      far' single' (near _) (near _) (near _) rz (ss 0) (ss 1) (ss 2) m n01 n02 n12 (away _) (away _) (away _)
  · exact pk_free_six_hole_mask31_independent_gate_chase_under_original_loss G hc hp g r (Q 0) (Q 1) (Q 2) z
      far' single' loss (near _) (near _) (near _) rz (ss 0) (ss 1) (ss 2) m n01 n02 n12 (away _) (away _) (away _)

theorem classify {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (z : V)
    (consec : ∀ i : Fin 6, G.Adj z (f i) ∨ G.Adj z (f (1+i)))
    (miss : ∃ i, ¬G.Adj z (f i))
    (noAlt : ¬∃ e : Fin 2, ∀ i : Fin 6, G.Adj z (f i) ↔ i.val%2=e.val) :
    ∃ s : Fin 6, Op606Force.sign (Op606Rotation.turn f s) z 23 ∨
      Op606Force.sign (Op606Rotation.turn f s) z 27 ∨ Op606Force.sign (Op606Rotation.turn f s) z 31 := by
  classical
  let b (i : Fin 6) := decide (G.Adj z (f i))
  have check : ∀ m : Fin 6 → Bool, (∀ i, m i=true ∨ m (1+i)=true) →
      (∃ i, m i=false) → (¬∃ e : Fin 2, ∀ i : Fin 6, m i=true ↔ i.val%2=e.val) →
      ∃ s : Fin 6, (∀ i, m (i+s)=true ↔ (23:Nat).testBit i.val=true) ∨
        (∀ i, m (i+s)=true ↔ (27:Nat).testBit i.val=true) ∨
        (∀ i, m (i+s)=true ↔ (31:Nat).testBit i.val=true) := by decide
  have res := check b (by simpa [b] using consec) (by simpa [b] using miss) (by simpa [b] using noAlt)
  obtain ⟨s,one|two|three⟩ := res
  · refine ⟨s,.inl (fun i => ?_)⟩
    change G.Adj z (f (i+s)) ↔ _
    simpa only [b,decide_eq_true_eq] using one i
  · refine ⟨s,.inr (.inl (fun i => ?_))⟩
    change G.Adj z (f (i+s)) ↔ _
    simpa only [b,decide_eq_true_eq] using two i
  · refine ⟨s,.inr (.inr (fun i => ?_))⟩
    change G.Adj z (f (i+s)) ↔ _
    simpa only [b,decide_eq_true_eq] using three i

end Op606AnchoredChase

theorem pk_free_six_hole_singleton_capture_without_alternating_or_universal_exits_with_anchor {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (types : ∀ z, G.Adj r z → (∃ i, ¬G.Adj z (f i)) ∧
      ¬(∃ e : Fin 2, ∀ i : Fin 6, G.Adj z (f i) ↔ i.val % 2=e.val))
    (anchor : ∃ y s, G.Adj r y ∧ (Op606Force.sign (Op606Rotation.turn f s) y 27 ∨
      Op606Force.sign (Op606Rotation.turn f s) y 31)) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  classical
  by_contra lose
  obtain ⟨y,s,ry,tag⟩ := anchor
  choose P diff non near sig using fun j =>
    pk_free_six_hole_singleton_loss_every_exit_misses_each_pure_type G hc hp f r far single lose j y ry
  have indep := Op606AnchoredChase.independent G hp f s P y sig non tag
  apply lose
  apply CopsCanWinFrom.step _ _ P
  · intro i
    apply Or.inr
    apply SimpleGraph.Adj.symm
    apply (sig i ⟨i.val+3,by have := i.isLt; omega⟩).mpr
    exact (by decide : ∀ j : Fin 3, Op606Pure.grp ⟨j.val+3,by have := j.isLt; omega⟩=j) i
  · intro z hz
    rcases hz with rfl|rz
    · exact Op606Rotation.covered_win ⟨0,Or.inr (near 0).symm⟩
    by_cases cov : ∃ i, P i=z ∨ G.Adj (P i) z
    · exact Op606Rotation.covered_win cov
    have away (i) : ¬G.Adj z (P i) := fun h => cov ⟨i,.inr h.symm⟩
    by_cases pure : ∃ a : Fin 3, Op606Pure.signature f a z
    · obtain ⟨a,pa⟩ := pure
      have neq : ∀ b : Fin 3, (0+b≠1+b) ∧ (2+b≠0+b) ∧ (2+b≠1+b) := by decide
      apply Op606AnchoredChase.restore P a
      exact pk_free_six_hole_pure_exit_chased_from_two_pure_guards G hp f r _ z _ _
        (0+a) (1+a) (2+a) (neq a).1 (neq a).2.1 (neq a).2.2 (fun i => (far i).2)
        (sig _) (by simpa using pa) (sig _) (near _) rz (near _) (near _)
        (fun h => away _ h.symm) (indep _ _ (neq a).1) (away _)
    · obtain ⟨s',shape⟩ := Op606AnchoredChase.classify f z
        (Op606Harvest.consecutive G hc hp f r far single lose rz pure) (types z rz).1 (types z rz).2
      exact Op606AnchoredChase.high G hc hp f r z far single lose P near sig indep away rz s' shape
