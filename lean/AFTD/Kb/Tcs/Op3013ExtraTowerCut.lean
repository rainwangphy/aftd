import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LateMarkerReduction
import AFTD.Kb.Tcs.Op3013TowerMarkerReduction
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover

/-!
# op_3013_extra_tower_cut

Topic: automata   Node: 678b33db09d9

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, three timer argument in the late marker case. Uses the full wait reduction of op_3013_late_marker_reduction once more.

In the late case with p the binary logarithm of M rounded down and j its difference from the corresponding suffix exponent, 810001 n admissible factors force p at least 2^(24j+100).
-/

open GateWidth GateWidth.Tower in

theorem op_3013_extra_tower_cut {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Forces f n d (810001*n) (fun w =>
      ∀ e r D, GateWidth.Ready f t w n d e r D → GateWidth.Cycle.Prepared f n w →
      0 < D → ∀ hw : n+D < w.length, r < t w[n+D] → t w[n+D] ≤ d →
      4*(d-r) < n-(d+1) → ¬GateWidth.Share.covered t n d w e r →
      GateWidth.Tower.late t w n d e r →
      let m := Nat.log 2 (n-(d+1))
      let j := m-Nat.log 2 (d-r)
      2^(24*j+100) ≤ m) := by
  let M := n-(d+1)
  let m := Nat.log 2 M
  let k := Nat.log 2 m
  let u := Nat.log 2 k
  let v := u+1
  have full := noLate_force f t n d d (d-base m v) M hd le_rfl hf
  have reduce := op_3013_tower_marker_reduction f t n d hd hf
  refine (reduce.joint full).mono (by unfold M; omega) ?_
  rintro w ⟨test,wait⟩ e r D ready _ pos hw rt td small uncovered late
  let j := m-Nat.log 2 (d-r)
  change 2^(24*j+100) ≤ m
  have lower : 2^32 ≤ j := late.1
  have upper : j ≤ 8*k := late.2.1
  have hk : 2^29 ≤ k := by omega
  have hu : 29 ≤ u := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr hk
  have tight : j ≤ 8*v := by
    by_contra! bad
    obtain ⟨_,_,hard⟩ := test e r D ready pos hw rt.le td small uncovered
    have ku : k < 2^v := Nat.lt_pow_succ_log_self Nat.one_lt_two _
    apply (hard v (by unfold v; omega) bad (by change j ≤ 8*2^v; omega)).2
    have size : d-r < base m v :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self Nat.one_lt_two (d-r))
        (Nat.pow_le_pow_right Nat.zero_lt_two (by unfold j at bad; omega))
    have eq := ready.eqn
    have rd := ready.hr
    obtain ⟨p,hp,dp,pt,pl,pe,_⟩ := wait e r D (n+D) ready rd hw
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨p,hp,dp,pe,pt,by omega⟩
  have grow (i : ℕ) (hi : 29 ≤ i) : 192*(i+1)+100 ≤ 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have enough : 192*(u+1)+100 ≤ k :=
    (grow u hu).trans (Nat.pow_log_le_self 2 (by omega))
  have hm : m ≠ 0 := by unfold j at lower; omega
  exact (Nat.pow_le_pow_right Nat.zero_lt_two (show 24*j+100 ≤ k by unfold v at tight; omega)).trans
    (Nat.pow_log_le_self 2 hm)
