import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TowerMarkerReduction
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013LinearMiddleTailCover
import AFTD.Kb.Tcs.Op3013ShortTailReduction
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_iterated_logarithmic_width

Topic: automata   Node: f272a38e3fd6

Provenance: original. Related work: OP-3013, arXiv:2612.05989 §§4–5. Improves the general quadratic-logarithmic upper bound of Theorem 4.1 and the double-logarithmic overhead in op_3013_double_logarithmic_width. The open question asks for an absolute linear bound.

There is an absolute positive integer A such that for every natural number h and every composite finite language L over any finite alphabet, if the binary logarithm of its Myhill–Nerode index N rounded down is at most the h-fold iterate of z ↦ 2^z applied to 16, the intersection width of L is at most (A+h)N.
-/

namespace GateWidth.Tower
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 2000000

lemma locate (v : ℕ → ℕ) (seed : v 0=16) (exp : ∀ i, v (i+1)=2^(v i)) (h j : ℕ)
    (big : 2^32 ≤ j) (le : j ≤ 8*v h) :
    ∃ i < h, 16 ≤ v i ∧ 8*v i < j ∧ j ≤ 8*2^(v i) := by
  have grow (i : ℕ) : 16 ≤ v i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have : v i < 2^(v i) := Nat.lt_two_pow_self
      rw [exp]
      omega
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases high : 8*v h < j
    · rw [exp] at le
      exact ⟨h,by omega,grow h,high,le⟩
    obtain ⟨i,hi,a⟩ := ih (by omega)
    exact ⟨i,by omega,a⟩

lemma cover (v : ℕ → ℕ) (seed : v 0=16) (exp : ∀ i, v (i+1)=2^(v i)) (h : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (big : Nat.log 2 (n+2) ≤ v h) :
    Forces f n d ((100000000000000000000000000810000+h)*n)
      (Cycle.Test f t n d (fun _ r _ => 4*(d-r) < n-(d+1))) := by
  let M := n-(d+1)
  let m := Nat.log 2 M
  have mn : d+1+M=n := by unfold M; omega
  have lim : m ≤ v h := (Nat.log_mono_right (show M ≤ n+2 by omega)).trans big
  have tests := Forces.ranged h (M+1)
    (fun i => noLate f t n d d (d-base m (v i)) M)
    (fun _ _ => noLate_force f t n d d _ M hd le_rfl hf)
  have early := op_3013_early_marker_cover f t n d hd hf
  have reduce := op_3013_tower_marker_reduction f t n d hd hf
  refine ((early.joint reduce).joint tests).mono ?_ ?_
  · have := Nat.mul_le_mul_left h (show M+1 ≤ n by omega)
    rw [Nat.add_mul]
    omega
  rintro w ⟨⟨easy,step⟩,checks⟩ e r D ready prep pos hw rt td small
  by_cases good : Share.covered t n d w e r
  · exact easy e r D ready prep pos hw rt td good
  obtain ⟨ne,gap,hard⟩ := step e r D ready pos hw rt td small good
  let j := m-Nat.log 2 (d-r)
  change 2^32 ≤ j at gap
  obtain ⟨i,ih,lv,low,top⟩ := locate v seed exp h j gap (by unfold j; omega)
  have xu : d-r < 2^(Nat.log 2 (d-r)+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have bound : d-r ≤ base m (v i) := le_trans xu.le
    (Nat.pow_le_pow_right Nat.zero_lt_two (by unfold j at low; omega))
  have rd := ready.hr
  have eqn := ready.eqn
  obtain ⟨p,hp,dp,pt,pl,pe,_⟩ := checks i ih e r D (n+D) ready rd hw
    (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (hard (v i) lv low top).2 ⟨p,hp,dp,pe,pt,by omega⟩

end GateWidth.Tower

theorem op_3013_iterated_logarithmic_width :
    ∃ A : ℕ, 0 < A ∧ ∀ h : ℕ, ∀ {α : Type} [Finite α] (L : Language α),
      (L : Set (List α)).Finite → is_composite_language L →
      Nat.log 2 (myhill_nerode_index L) ≤ (fun z : ℕ => 2^z)^[h] 16 →
      language_width L ≤ (A+h)*myhill_nerode_index L := by
  classical
  obtain ⟨K,_,middle⟩ := op_3013_linear_middle_tail_cover
  let B := 100000000000000000000000000810000
  refine ⟨343+K+B,by omega,?_⟩
  intro h α _ L fin comp tower
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  rw [hi] at tower ⊢
  have base : 342*n+1+(K*n+(B+h)*n) ≤ (343+K+B+h)*(n+2) := by
    ring_nf
    omega
  by_cases safe : ∀ i < n, i ∈ F
  · obtain ⟨_,hc⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
    obtain ⟨B',hne,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
    obtain ⟨i,hni,cut⟩ := hc safe
    obtain ⟨G,hg,hG,hr⟩ := op_3013_progress_safety_cover f n i hf hni cut
    refine (GateWidth.union_width L n hi B' G hne ?_ ?_ ?_).trans (le_trans ?_ base)
    · exact fun K hk => ⟨(hB K hk).1,(hB K hk).2.1,fun w hw =>
        (hB K hk).2.2 w ((hL w).mp hw)⟩
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · omega
  push Not at safe
  obtain ⟨d,hd,hr⟩ := safe
  have small (t : α → ℕ) :
      GateWidth.Forces f n d (K*n+(B+h)*n) (GateWidth.Cycle.Narrow f t n d) := by
    let v := fun i : ℕ => (fun z : ℕ => 2^z)^[i] 16
    have exp (i : ℕ) : v (i+1) = 2^(v i) := Function.iterate_succ_apply' _ i _
    have lo := GateWidth.Tower.cover (t:=t) v rfl exp h hd hf tower
    refine ((middle f t n d hd hf).joint lo).mono le_rfl ?_
    rintro w ⟨a,b⟩ e r D ready ok pos hw rt td short
    rcases le_or_gt (n-(d+1)) (4*(d-r)) with m|m
    · exact a e r D ready ok pos hw rt td ⟨short,m⟩
    exact b e r D ready ok pos hw rt td m
  refine (GateWidth.Cycle.internal hi hf hF hn hL comp hd hr small).trans base
