import AFTD.Prelude
import AFTD.Kb.Tcs.LuPermutationPhaseBound
import AFTD.Kb.Tcs.LuLinearMatchingWindows
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuCyclicPhaseRows
import AFTD.Kb.Tcs.LuTraceWindowGroup
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_matching_permutation_windows

Topic: graphs   Node: 723e9a164dfe

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Matching coefficients and weighted Jacobi transfers. Experiments 65011, 65028, 65033, 65052.

Let q≥5 and let nonzero letters prepend by permutations of a finite label space. In any fiber containing at least (q−1)^L/q^h length L nonzero words, prescribe slots 2 through r of the cyclic matching trace with a fixed suffix of length at least r−1. Require that the first slot, the total weight including the suffix, already agrees for every member. The numerical condition is q^(L+r+1+2h)<(q−1)^(2(L−r+1)).
-/

set_option maxHeartbeats 2800000
namespace LUPhase
open Finset Polynomial

lemma detectFiber {G : Type} [AddCommGroup G] [Finite G] {α : Type} (S : Finset α)
    (f : α → G) (a : G) (nonempty : S.Nonempty) (miss : ∀ x ∈ S, f x ≠ a) :
    ∃ χ : AddChar G ℂ, (∃ x ∈ S, χ (f x) ≠ χ a) ∧
      (S.card:ℝ) ≤ (Nat.card G:ℝ) * ‖∑ x ∈ S, χ (f x)‖ := by
  classical
  letI := Fintype.ofFinite G
  let z (χ : AddChar G ℂ) := ∑ x ∈ S, χ (f x-a)
  have h0 : ∑ χ, z χ=0 := by
    unfold z
    rw [sum_comm]
    exact sum_eq_zero fun x hx => AddChar.sum_apply_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr (miss x hx))
  let A := (univ : Finset (AddChar G ℂ)).erase 0
  have pos : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr nonempty
  have h1 : ∑ χ ∈ A, -(z χ).re = (S.card:ℝ) := by
    unfold A
    rw [sum_neg_distrib,←Complex.re_sum,sum_erase_eq_sub (mem_univ _),h0]
    simp [z]
  have hA : A.Nonempty := by
    by_contra! e
    rw [e,sum_empty] at h1
    exact pos.ne h1
  obtain ⟨χ,hχ,best⟩ := A.exists_max_image (fun χ => -(z χ).re) hA
  have bound : (S.card:ℝ) ≤ A.card * -(z χ).re := by
    rw [←h1]
    exact sum_le_card_nsmul _ _ _ best |>.trans_eq (nsmul_eq_mul _ _)
  have neg : 0 < -(z χ).re := by
    by_contra! bad
    exact (not_lt.mpr (bound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad))) pos
  refine ⟨χ,?_,?_⟩
  · by_contra! same
    have eq : z χ=↑S.card := by
      unfold z
      calc
        _ = ∑ _x ∈ S, (1:ℂ) := by
          refine sum_congr rfl fun x hx => ?_
          rw [sub_eq_add_neg,AddChar.map_add_eq_mul,same x hx,←AddChar.map_add_eq_mul,
            add_neg_cancel,AddChar.map_zero_eq_one]
        _ = _ := by simp
    rw [eq,Complex.natCast_re] at neg
    linarith
  refine bound.trans (mul_le_mul ?_ ?_ neg.le (by positivity))
  · have e : A.card ≤ Nat.card G := by
      rw [Nat.card_eq_fintype_card,←AddChar.card_eq]
      exact card_le_univ _
    exact_mod_cast e
  have eq : z χ=(∑ x ∈ S, χ (f x))*χ (-a) := by
    simp only [z,sub_eq_add_neg,AddChar.map_add_eq_mul,Finset.sum_mul]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm (z χ)).trans_eq ?_)
  rw [eq,norm_mul,χ.norm_apply,mul_one]
end LUPhase
namespace LUPhase
open Polynomial Finset Matrix
variable {F : Type} [Field F]

lemma cornerFiber (w : List F) : (block w 0 0).coeff 1=w.sum := by
  induction w with
  | nil => simp [block,coeff_one]
  | cons a w ih =>
    rw [block,Matrix.mul_apply,Fin.sum_univ_two,e00,e01,add_mul,one_mul,
      mul_assoc X,mul_assoc X,coeff_add,coeff_add,ih,coeff_X_mul,coeff_X_mul,
      coeff_C_mul,coeff_C_mul,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,
      (base w).1,(base w).2.2.1,List.sum_cons]
    ring

lemma cycleFiber {w : List F} (h : 2 ≤ w.length) : (cycle w).coeff 1=w.sum := by
  rw [cycle,trace_fin_two,coeff_add,cornerFiber]
  suffices (block w 1 1).coeff 1=0 by rw [this,add_zero]
  match w with
  | [] => simp at h
  | [a] => simp at h
  | a::b::w =>
    rw [block,Matrix.mul_apply,Fin.sum_univ_two,e10,e11,neg_mul,neg_mul,
      mul_assoc X,mul_assoc X,coeff_add,coeff_neg,coeff_neg,coeff_X_mul,coeff_X_mul,
      coeff_C_mul,coeff_C_mul,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,
      (base (b::w)).2.1,(base (b::w)).2.2.2]
    simp

lemma sameFiber {w : List F} (len : 2 ≤ w.length) (P : F[X]) (hp : unit P)
    (hs : w.sum=P.coeff 1) : X^(1+1) ∣ cycle w-P := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub,sub_eq_zero]
  interval_cases n
  · rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
    exact (show eval 0 (cycle w)=1 from LUPhase.const _ (by intro h;simp [h] at len)).trans
      (show eval 0 P=1 from hp).symm
  rw [cycleFiber len,hs]

end LUPhase
set_option maxHeartbeats 3000000
namespace LUPhase
open Finset Polynomial

lemma budget_more {q r L s h : ℕ} (hq : 5 ≤ q) (hr : 1 ≤ r) (hl : r-1 ≤ L)
    (room : q^(L+r+1+2*h)<(q-1)^(2*(L-(r-1)))) (hs : s ≤ r-1) :
    (q^h*q^r)^2 * ((q-1)^(2*s)*q^(L-s)) < ((q-1)^L)^2 := by
  have square : q ≤ (q-1)^2 := by
    have h : q-1+1=q := by omega
    nlinarith [show 4 ≤ q-1 by omega]
  calc
    _ = q^(L+r+1+2*h)*q^(r-1-s)*(q-1)^(2*s) := by
      rw [←pow_add,←pow_mul,←pow_add,show L+r+1+2*h+(r-1-s)=(h+r)*2+(L-s) by omega,pow_add]
      ring
    _ ≤ q^(L+r+1+2*h)*((q-1)^2)^(r-1-s)*(q-1)^(2*s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left square _))
    _ = q^(L+r+1+2*h)*(q-1)^(2*(r-1)) := by
      rw [←pow_mul,mul_assoc,←pow_add,show 2*(r-1-s)+2*s=2*(r-1) by omega]
    _ < (q-1)^(2*(L-(r-1)))*(q-1)^(2*(r-1)) :=
      Nat.mul_lt_mul_of_pos_right room (pow_pos (by omega) _)
    _ = _ := by rw [←pow_add,←pow_mul,show 2*(L-(r-1))+2*(r-1)=L*2 by omega]

end LUPhase

open Polynomial LUPhase Classical in
theorem lu_matching_permutation_windows {F Y : Type} [Field F] [Fintype F] [Fintype Y]
    {L r h : ℕ} (hq : 5 ≤ Nat.card F) (hr : 1 ≤ r) (len : 2 ≤ L) (hl : r-1 ≤ L)
    (room : Nat.card F^(L+r+1+2*h)<(Nat.card F-1)^(2*(L-(r-1))))
    (label : List F → Y) (act : F → Y → Y)
    (inj : ∀ a, a ≠ 0 → Function.Injective (act a))
    (cons : ∀ a w, label (a::w)=act a (label w)) (y : Y)
    (big : (Nat.card F-1)^L ≤ Nat.card F^h *
      ((words F L).filter (fun w => label w=y)).card)
    (fixed : List F) (hf : r-1 ≤ fixed.length) (P : F[X]) (hp : eval 0 P=1)
    (slot : ∀ w ∈ words F L, label w=y → (w++fixed).sum = P.coeff 1) :
    ∃ w ∈ words F L, label w=y ∧ X^(r+1) ∣ cycle (w++fixed)-P := by
  classical
  let S := (words F L).filter (fun w => label w=y)
  have all (w : List F) (hw : w ∈ S) : unit (cycle (w++fixed)) := by
    apply LUPhase.const
    intro e
    have l := (mem.mp (Finset.mem_filter.mp hw).1).1
    have eq := congrArg List.length e
    rw [List.length_append,List.length_nil] at eq
    omega
  obtain ⟨G,grp,fin,θ,card,onto,mul,equiv⟩ := lu_trace_window_group F r
  letI : AddCommGroup G := grp
  letI : Finite G := fin
  by_contra! no
  have miss (w : List F) (hw : w ∈ S) : θ (cycle (w++fixed)) ≠ θ P := by
    obtain ⟨hw',e⟩ := Finset.mem_filter.mp hw
    exact fun t => no w hw' e ((equiv _ _ (all w hw) hp).mp t)
  have nonempty : S.Nonempty := by
    apply Finset.card_pos.mp
    have t : 0 < Nat.card F^h*S.card := lt_of_lt_of_le (pow_pos (by omega) _) big
    exact Nat.pos_of_mul_pos_left t
  obtain ⟨ψ,⟨v,hv,ne⟩,large⟩ := detectFiber S
    (fun w => θ (cycle (w++fixed))) (θ P) nonempty miss
  let χ : F[X] → ℂ := fun v => ψ (θ v)
  have diff : ∃ Q : F[X], unit Q ∧ χ Q≠1 := by
    by_contra! same
    exact ne ((same _ (all v hv)).trans (same P hp).symm)
  obtain ⟨d,hd,le,hc⟩ := minimal (r:=r) (χ:=χ)
    (fun v _ => ψ.norm_apply _)
    (fun u v a b => by unfold χ; rw [mul _ _ a b,AddChar.map_add_eq_mul])
    (fun u v a b dv => congrArg ψ ((equiv _ _ a b).mpr dv)) diff
  have hi : 2 ≤ d := by
    by_contra! l
    have he : d=1 := by omega
    subst d
    obtain ⟨hw,eq⟩ := Finset.mem_filter.mp hv
    have t := (mem.mp hw).1
    exact ne (hc.2.2.1 _ _ (all v hv) hp
      (sameFiber (w:=v++fixed) (by rw [List.length_append];omega) P hp (slot v hw eq)))
  let z := ∑ w ∈ S, χ (cycle (w++fixed))
  have upper : ‖z‖ ^ 2 ≤
      (↑(Nat.card F-1):ℝ)^(2*(d-1)) * (Nat.card F:ℝ)^(L-(d-1)) :=
    lu_permutation_phase_bound hi (by omega) hc fixed (by omega) label act inj cons y
  have cut : (↑(Nat.card F-1):ℝ)^L ≤ ((Nat.card F:ℝ)^h*(Nat.card F:ℝ)^r) * ‖z‖ := by
    have b : (↑(Nat.card F-1):ℝ)^L ≤ (Nat.card F:ℝ)^h * S.card := by exact_mod_cast big
    rw [mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left
      (large.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (norm_nonneg _)))
      (by positivity))
  have lo := pow_le_pow_left₀ (by positivity) cut 2
  rw [mul_pow] at lo
  have too := lo.trans (mul_le_mul_of_nonneg_left upper (sq_nonneg _))
  exact (not_le_of_gt (budget_more hq hr hl room (show d-1 ≤ r-1 by omega))) (by exact_mod_cast too)
