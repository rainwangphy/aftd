import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ShortTailReduction
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013LocalLatticeComparison
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013TwoPassGate

/-!
# op_3013_rejected_prefix_width

Topic: automata   Node: a07158333ddb

Provenance: original. Related work: OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. The paper gives O(N² log N). This refinement of op_3013_logarithmic_width confines its logarithmic penalty to the distance from a rejected live prefix to the length bound.

For every finite alphabet α and every finite composite language L over α, and words u and v with u outside L but uv in L, put N equal to the Myhill–Nerode index of L and m = N − (length(u) + 3) using natural number subtraction. The width of L is at most 40000343 N + 1000000000000000 m (⌊log₂ m⌋+1), with log₂ 0 taken as zero.
-/

namespace GateWidth.Cycle
variable {α : Type}
set_option maxHeartbeats 1500000

lemma narrow_bound {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q x, q+1 ≤ f q x) :
    let M := n-(d+1)
    Forces f n d (40000000*n + 1000000000000000*M*(Nat.log 2 M+1)) (Narrow f t n d) := by
  let M := n-(d+1)
  have mn : d+1+M=n := by unfold M; omega
  let m := Nat.log 2 M
  have main : Forces f n d (1000000000000000*M*(m+1))
      (fun w => 1 ≤ M → oracle f t n d M m w) := by
    by_cases mp : 1 ≤ M
    · exact (bulk hd hf (op_3013_calibrated_window_comparison f t n d)
        (op_3013_local_lattice_comparison f t n d) M m mn mp rfl).mono le_rfl (fun _ p _ => p)
    exact Forces.pure fun _ h => False.elim (mp h)
  refine ((marginal t hd hf).joint main).mono le_rfl ?_
  intro w h e r D ready _ _ hw rT td narrow
  obtain ⟨⟨zero,short⟩,data⟩ := h
  change d-r < M at narrow
  have hr := ready.hr
  have he := ready.eqn
  have contradict (J Q : ℕ) (q : Q < w.length) (dq : d < Q) (rq : r ≤ t w[Q])
      (tq : t w[Q] ≤ d) (qJ : Q ≤ e+1+r+J) (qM : Q ≤ n+D)
      (nl : noLate f t n d r r J w) : False := by
    obtain ⟨p,pw,_,pr,pt,early,_⟩ :=
      nl e r D Q ready le_rfl q dq rq (by omega) qJ (by omega)
    omega
  by_cases rz : r=0
  · subst r
    exact contradict n (n+D) hw (by omega) rT td (by omega) le_rfl zero
  by_cases hx : d-r < 16777216
  · exact contradict M (n+D) hw (by omega) rT td (by omega) le_rfl ((short r hr).2 hx)
  by_cases hm : M < 16777216
  · exact contradict 16777216 (n+D) hw (by omega) rT td (by omega) le_rfl (short r hr).1
  have mp : 2^m ≤ M := Nat.pow_log_le_self 2 (by omega)
  let x := Nat.log 2 (d-r)
  have xm : x ≤ m := Nat.log_mono_right (by omega)
  have low : 24 ≤ x :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega : d-r ≠ 0)).mpr (by norm_num; omega)
  have xp : 2^x ≤ d-r := Nat.pow_log_le_self _ (by omega)
  have xr : d-r < 2*2^x := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  obtain ⟨ge,_,eq⟩ := crush ready M m x mn mp low xm xp xr hw rT td (by omega) (data (by omega))
  have hv := eq 0 (Nat.zero_le _)
  have hq : e+1+r+8 < w.length := by have := ready.len; omega
  simp only [Nat.mul_one,Nat.zero_mul,Nat.add_zero] at hv
  have lb : r ≤ bucket t w d 1 (e+1+r+8) := ge.trans_eq hv.symm
  have v : r ≤ t w[e+1+r+8] ∧ t w[e+1+r+8] ≤ d := by
    by_contra! bad
    have ub : bucket t w d 1 (e+1+r+8) ≤ r-1 := by
      apply bucket_bound le_rfl
      intro i hi ih hi' hd'
      have : i=e+1+r+8 := by omega
      subst i
      rw [Nat.mul_one]
      by_contra! fail
      exact (Nat.not_lt_of_ge hd') (bad (by omega))
    omega
  exact contradict 16777216 _ hq (by omega) v.1 v.2 (by omega) (by omega) (short r hr).1


end GateWidth.Cycle

theorem op_3013_rejected_prefix_width {α : Type} [Finite α] (L : Language α)
    (fin : (L : Set (List α)).Finite) (comp : is_composite_language L)
    (u v : List α) (hu : u ∉ L) (huv : u ++ v ∈ L) :
    let N := myhill_nerode_index L
    let m := N-(u.length+3)
    language_width L ≤ 40000343*N + 1000000000000000*m*(Nat.log 2 m+1) := by
  classical
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  let d := u.foldl f 0
  have hr : d ∉ F := mt (hL u).mpr hu
  have grow (w : List α) (i : ℕ) : i+w.length ≤ w.foldl f i := by
    induction w generalizing i with
    | nil => simp
    | cons a w ih =>
      have h := ih (f i a)
      have := hf i a
      rw [List.foldl_cons,List.length_cons]
      omega
  have ld : u.length ≤ d := by simpa [d] using grow u 0
  have hd : d < n := by
    have ub := hF _ ((hL _).mp huv)
    rw [List.foldl_append] at ub
    have vb : d+v.length ≤ n := (grow v d).trans ub
    have : d ≠ n := fun e => hr (e.symm ▸ hn)
    omega
  let M := n-(d+1)
  let m := myhill_nerode_index L-(u.length+3)
  have le : M ≤ m := by unfold M m; omega
  have edge : 1000000000000000*M*(Nat.log 2 M+1) ≤ 1000000000000000*m*(Nat.log 2 m+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ le) (Nat.succ_le_succ (Nat.log_mono_right le))
  have ans := GateWidth.Cycle.internal hi hf hF hn hL comp hd hr
    (C:=40000000*n+1000000000000000*M*(Nat.log 2 M+1))
    (fun t => GateWidth.Cycle.narrow_bound (t:=t) hd hf)
  change language_width L ≤ 40000343*myhill_nerode_index L + 1000000000000000*m*(Nat.log 2 m+1)
  omega
