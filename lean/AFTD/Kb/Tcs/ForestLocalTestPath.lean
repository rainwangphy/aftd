import AFTD.Prelude
import AFTD.Kb.Tcs.ForestLocalTest
import AFTD.Kb.Tcs.ForestDifferenceRules
import AFTD.Kb.Tcs.ForestRankAffine
import AFTD.Kb.Tcs.RCLikeInstOrderClosed

/-!
# forest_local_test_path

Topic: combinatorics   Node: 57df8c09bde3

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Expand all three functions as exact cubics. Use the inequality for both signs of t, dividing by successive powers and taking limits at zero.

Suppose forest_local_test F G H. Along t times a sum of three symmetric rank-one matrices a vvᵀ+b wwᵀ+c zzᵀ, write L and Q for the linear and quadratic coefficients given by weighted first and mixed second differences at zero. Then L(F)=0. If L(G)=0 then Q(F)≤0, and if also Q(F)=0 then abc Dᵥ D_w D_z F(0)=0.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_difference_expand (f : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (hf : forest_rank_affine f)
    (v w z : Fin 4 → ℝ) (a b c t : ℝ) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    f (X + (t*a) • forest_square v + (t*b) • forest_square w + (t*c) • forest_square z) =
      f X + t * (a*forest_difference v f X + b*forest_difference w f X + c*forest_difference z f X) +
      t^2 * (a*b*forest_difference v (forest_difference w f) X + a*c*forest_difference v (forest_difference z f) X + b*c*forest_difference w (forest_difference z f) X) +
      t^3 * (a*b*c*forest_difference v (forest_difference w (forest_difference z f)) X) := by
  have hv := forest_difference_rules f hf v
  have hw := forest_difference_rules f hf w
  have hz := forest_difference_rules f hf z
  have hwz := forest_difference_rules _ hz.1 w
  rw [hz.2.1,hw.2.1,hv.2.1,hwz.2.1,(forest_difference_rules _ hw.1 v).2.1,
    (forest_difference_rules _ hz.1 v).2.1,(forest_difference_rules _ hwz.1 v).2.1]
  ring

theorem forest_cubic_bound (a b c d e f g h i : ℝ)
    (he : ∀ᶠ t : ℝ in 𝓝 0, (t*a+t^2*b+t^3*c)*(2+t*g+t^2*h+t^3*i) ≤
        (t*d+t^2*e+t^3*f)^2) :
    a = 0 ∧ (d = 0 → b ≤ 0 ∧ (b = 0 → c = 0)) := by
  have odd (u : ℝ → ℝ) (hc : Continuous u) (h : ∀ᶠ t : ℝ in 𝓝 0, t*u t ≤ 0) :
      u 0 = 0 := by
    apply le_antisymm
    · apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with t ht he
      exact nonpos_of_mul_nonpos_right he ht
    · apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Iio 0) (x := 0))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with t ht he
      exact le_of_not_gt (fun hu => (mul_pos_of_neg_of_neg ht hu).not_ge he)
  have ha := odd (fun t => (a+t*b+t^2*c)*(2+t*g+t^2*h+t^3*i)-t*(d+t*e+t^2*f)^2)
    (by fun_prop) (by filter_upwards [he] with t ht; linarith only [ht])
  norm_num at ha
  have h0 : a = 0 := by linarith
  refine ⟨h0,fun hd => ?_⟩
  subst a d
  let u := fun t : ℝ => (b+t*c)*(2+t*g+t^2*h+t^3*i)-t^2*(e+t*f)^2
  have hc : Continuous u := by unfold u; fun_prop
  have hu : u 0 ≤ 0 := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with t ht hh
    have ht' : 0 < t := ht
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < t^2)
    unfold u
    linarith only [hh]
  refine ⟨by simp [u] at hu; linarith,fun hb => ?_⟩
  subst b
  have hw := odd (fun t => c*(2+t*g+t^2*h+t^3*i)-t*(e+t*f)^2) (by fun_prop) (by
    filter_upwards [he] with t ht
    by_cases h0 : t = 0
    · simp [h0]
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < t^2)
    linarith only [ht])
  norm_num at hw
  linarith

theorem forest_local_test_path {F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (h : forest_local_test F G H)
    (v w z : Fin 4 → ℝ) (a b c : ℝ) :
    let L := fun f : Matrix (Fin 4) (Fin 4) ℝ → ℝ => a*forest_difference v f 0 + b*forest_difference w f 0 + c*forest_difference z f 0
    let Q := fun f : Matrix (Fin 4) (Fin 4) ℝ → ℝ => a*b*forest_difference v (forest_difference w f) 0 +
      a*c*forest_difference v (forest_difference z f) 0 + b*c*forest_difference w (forest_difference z f) 0
    L F = 0 ∧ (L G = 0 → Q F ≤ 0 ∧ (Q F = 0 → a*b*c*forest_difference v (forest_difference w (forest_difference z F)) 0 = 0)) := by
  intro L Q
  let C := fun f : Matrix (Fin 4) (Fin 4) ℝ → ℝ => a*b*c*forest_difference v (forest_difference w (forest_difference z f)) 0
  obtain ⟨hf,hg,hh,hf0,hg0,hh0,he⟩ := h
  let X := a • forest_square v+b • forest_square w+c • forest_square z
  have hx : X.IsSymm := by
    ext i j
    simp only [X,forest_square,Matrix.transpose_apply,Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
    ring
  apply forest_cubic_bound (L F) (Q F) (C F) (L G) (Q G) (C G) (L H) (Q H) (C H)
  filter_upwards [he X hx] with t ht
  have hstep (f) (hf : forest_rank_affine (E := ℝ) f) :
      f (t • X) = f 0 + t*L f+t^2*Q f+t^3*C f := by
    simpa only [X,smul_add,smul_smul,zero_add,L,Q,C] using
      forest_difference_expand f hf v w z a b c t 0
  rwa [hstep F hf,hstep G hg,hstep H hh,hf0,hg0,hh0,zero_add,zero_add] at ht
