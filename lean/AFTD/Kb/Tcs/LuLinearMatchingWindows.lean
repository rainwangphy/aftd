import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuCyclicPhaseBound
import AFTD.Kb.Tcs.LuCyclicPhaseFirst
import AFTD.Kb.Tcs.LuTraceWindowGroup
import AFTD.Kb.Tcs.LuMissingValueCharacter
import AFTD.Kb.Tcs.LuCyclicPhaseRows
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_linear_matching_windows

Topic: graphs   Node: dab8b69141e8

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

Over a finite field of size q≥5 take r≥1, L≥r−1 with q^(L+r+1)<(q−1)^(2(L−r+1)). Attach any fixed final list of at least r−1 field elements, zeros allowed. By choosing L preceding nonzero weights one may prescribe the coefficients of X through X^r in the trace of the product of edge matrices arbitrarily. The constant term must be one.
-/

set_option maxHeartbeats 3000000
namespace LUPhase
open Finset Polynomial

lemma budget {q r L s : ℕ} (hq : 5 ≤ q) (hr : 1 ≤ r) (hl : r-1 ≤ L)
    (room : q^(L+r+1)<(q-1)^(2*(L-(r-1)))) (hs : s ≤ r-1) :
    (q^r)^2 * ((q-1)^(2*s)*q^(L-s)) < ((q-1)^L)^2 := by
  have square : q ≤ (q-1)^2 := by
    have h : q-1+1=q := by omega
    nlinarith [show 4 ≤ q-1 by omega]
  calc
    _ = q^(L+r+1)*q^(r-1-s)*(q-1)^(2*s) := by
      rw [←pow_mul,←pow_add,show L+r+1+(r-1-s)=r*2+(L-s) by omega,pow_add]
      ring
    _ ≤ q^(L+r+1)*((q-1)^2)^(r-1-s)*(q-1)^(2*s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left square _))
    _ = q^(L+r+1)*(q-1)^(2*(r-1)) := by
      rw [←pow_mul,mul_assoc,←pow_add,show 2*(r-1-s)+2*s=2*(r-1) by omega]
    _ < (q-1)^(2*(L-(r-1)))*(q-1)^(2*(r-1)) :=
      Nat.mul_lt_mul_of_pos_right room (pow_pos (by omega) _)
    _ = _ := by rw [←pow_add,←pow_mul,show 2*(L-(r-1))+2*(r-1)=L*2 by omega]

variable {F : Type} [Field F] {χ : F[X] → ℂ}

lemma minimal {r : ℕ}
    (norm : ∀ P, unit P → ‖χ P‖=1)
    (mul : ∀ P Q, unit P → unit Q → χ (P*Q)=χ P*χ Q)
    (modulo : ∀ P Q, unit P → unit Q → X^(r+1) ∣ P-Q → χ P=χ Q)
    (diff : ∃ P, unit P ∧ χ P≠1) : ∃ d, 1 ≤ d ∧ d ≤ r ∧ primitive d χ := by
  classical
  let can := fun d : ℕ => ∀ P Q, unit P → unit Q → X^(d+1) ∣ P-Q → χ P=χ Q
  have ok : ∃ d, can d := ⟨r,modulo⟩
  let d := Nat.find ok
  have known : can d := Nat.find_spec ok
  have one : unit (1:F[X]) := by simp [unit]
  have cone : χ 1=1 := by
    have e := mul _ _ one one
    rw [one_mul] at e
    have nz : χ 1≠0 := norm_ne_zero_iff.mp (by rw [norm _ one]; norm_num)
    exact mul_left_cancel₀ nz (e.symm.trans (mul_one _).symm)
  have pos : 1 ≤ d := by
    by_contra! small
    rw [show d=0 by omega] at known
    obtain ⟨P,u,ne⟩ := diff
    apply ne
    apply Eq.trans _ cone
    apply known _ _ u one
    rw [zero_add,pow_one]
    exact underX (by simp [show eval 0 P=1 from u])
  refine ⟨d,pos,Nat.find_min' ok modulo,norm,mul,known,?_⟩
  by_contra! all
  apply Nat.find_min ok (show d-1<d by omega)
  intro P Q p q dv
  rw [Nat.sub_add_cancel pos] at dv
  obtain ⟨t,e⟩ := dv
  have u : unit (1+X^d*C (eval 0 t)) := by simp [unit,zero_pow (by omega : d≠0)]
  have eq : χ P=χ (Q*(1+X^d*C (eval 0 t))) := by
    apply known _ _ p (prodUnit q u)
    rw [pow_succ,show P-Q*(1+X^d*C (eval 0 t))=X^d*(t-Q*C (eval 0 t)) by linear_combination e]
    exact mul_dvd_mul dvd_rfl (underX (by simp [show eval 0 Q=1 from q]))
  rw [eq,mul _ _ q u,all,mul_one]
end LUPhase

open Polynomial LUPhase in
theorem lu_linear_matching_windows {F : Type} [Field F] [Fintype F]
    {L r : ℕ} (hq : 5 ≤ Nat.card F) (hr : 1 ≤ r) (hl : r-1 ≤ L)
    (room : Nat.card F^(L+r+1)<(Nat.card F-1)^(2*(L-(r-1))))
    (fixed : List F) (hf : r-1 ≤ fixed.length) (P : F[X]) (hp : eval 0 P=1) :
    ∃ w ∈ words F L, X^(r+1) ∣ cycle (w++fixed)-P := by
  classical
  have hl2 : 2 ≤ L := by
    by_contra! bad
    have a : Nat.card F-1 ≤ Nat.card F := by omega
    exact (not_le.mpr room) ((Nat.pow_le_pow_left a _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have all (w : List F) (hw : w ∈ words F L) : unit (cycle (w++fixed)) := by
    apply LUPhase.const
    intro e
    have len := (mem.mp hw).1
    have h := congrArg List.length e
    rw [List.length_append,List.length_nil] at h
    omega
  obtain ⟨G,grp,fin,θ,card,onto,mul,equiv⟩ := lu_trace_window_group F r
  letI : AddCommGroup G := grp
  letI : Finite G := fin
  by_contra! no
  have miss (w : List F) (hw : w ∈ words F L) : θ (cycle (w++fixed)) ≠ θ P :=
    fun e => no w hw ((equiv _ _ (all w hw) hp).mp e)
  have nonempty : (words F L).Nonempty :=
    Finset.card_pos.mp (by rw [size]; exact pow_pos (by omega) _)
  obtain ⟨ψ,ne,large⟩ := lu_missing_value_character (words F L)
    (fun w => θ (cycle (w++fixed))) (θ P) nonempty miss
  let χ : F[X] → ℂ := fun v => ψ (θ v)
  have diff : ∃ v : F[X], unit v ∧ χ v≠1 := by
    by_contra! same
    apply ne
    apply AddChar.ext
    intro g
    obtain ⟨v,hv,rfl⟩ := onto g
    exact same v hv
  obtain ⟨d,hd,le,hc⟩ := minimal (r:=r) (χ:=χ)
    (fun v _ => ψ.norm_apply _)
    (fun u v a b => by unfold χ; rw [mul _ _ a b,AddChar.map_add_eq_mul])
    (fun u v a b dv => congrArg ψ ((equiv _ _ a b).mpr dv)) diff
  let z := ∑ w ∈ words F L, χ (cycle (w++fixed))
  have upper : ‖z‖ ^ 2 ≤
      (↑(Nat.card F-1):ℝ)^(2*(d-1)) * (Nat.card F:ℝ)^(L-(d-1)) := by
    by_cases h : 2 ≤ d
    · exact lu_cyclic_phase_bound h (by omega) hc fixed (by omega)
    have he : d=1 := by omega
    subst d
    have us : ‖z‖ ≤ 1 := lu_cyclic_phase_first L hc fixed (by omega)
    simp only [Nat.sub_self,mul_zero,pow_zero,one_mul,Nat.sub_zero]
    exact (pow_le_pow_left₀ (norm_nonneg z) us 2).trans
      (by rw [one_pow]; exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ Nat.card F by omega)))
  rw [size,Nat.cast_pow] at large
  have cut : (↑(Nat.card F-1):ℝ)^L ≤ (Nat.card F:ℝ)^r * ‖z‖ :=
    large.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (norm_nonneg _))
  have lo := pow_le_pow_left₀ (by positivity) cut 2
  rw [mul_pow] at lo
  have too := lo.trans (mul_le_mul_of_nonneg_left upper (sq_nonneg _))
  exact (not_le_of_gt (budget hq hr hl room (show d-1 ≤ r-1 by omega))) (by exact_mod_cast too)
