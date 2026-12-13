import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonHighOrderMoments
import AFTD.Kb.Tcs.FinitePositiveMomentAdjustment
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.C

/-!
# prior_blind_poisson_high_order_trial_laws

Topic: online_algorithms   Node: 551dc9319117

Provenance: helper lemma. OP-3532, higher-order lattice splitting in prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.

For order five or six, along any sequence of natural capacities kₙ diverging to infinity with signed displacement of the square root from its nearest integer tending to f in [−1/2,1/2], let L(kₙ) eventually be the least upper bound of the finite Poisson losses. For every positive epsilon, the scaled correction x³(1/(2x)−L(kₙ)), x=√kₙ, admits an eventual upper bound tending to a constant strictly below the predicted coefficient at |f| plus epsilon.
-/

set_option maxHeartbeats 3000000
namespace PBHigh
open Finset Filter Matrix
open scoped Topology Matrix
noncomputable section
private theorem cost_upper {I : Type} [Fintype I] (t k : ℕ) (ht : t = 5 ∨ t = 6)
    (x : ℝ) (xp : 0 < x) (hx : x^2 = k) (a : I → ℕ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ j : Fin 6, j.val < t → ∑ i, w i * col x (a i-k) j = goal x j)
    (L : ℝ) (hl : L ∈ upperBounds (prior_blind_poisson_losses t k)) :
    x^3 * (1/(2*x)-L) ≤ ∑ i, w i * fee x (a i-k) := by
  classical
  rw [cost_eq t k ht x xp hx a w h]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (hl ?_) _) (by positivity)
  let T := {i // 0 < w i}
  let e := (Fintype.equivFin T).symm
  have cut (f : I → ℝ) : ∑ j, w (e j).val * f (e j).val = ∑ i, w i * f i := by
    rw [e.sum_comp (fun i => w i.val * f i.val)]
    rw [← sum_subtype (univ.filter (fun i => 0 < w i))
      (show ∀ i, i ∈ univ.filter (fun j => 0 < w j) ↔ 0 < w i from fun i => by simp) (fun i => w i * f i)]
    refine sum_subset (filter_subset _ _) fun i _ hi => ?_
    simp at hi
    rw [le_antisymm hi (hw i),zero_mul]
  refine ⟨Fintype.card T,fun j => a (e j).val,fun j => w (e j).val,
    fun j => (e j).property,fun j => ?_,?_⟩
  · exact (cut fun i => ((a i).choose j.val:ℝ)).trans ((prior_blind_poisson_high_order_moments t k ht x xp hx a w).mpr h j)
  · exact (cut (fun i => max 0 ((a i:ℝ)+1-k)/((a i:ℝ)+1))).symm

private abbrev Row := Fin 6 → ℝ
private abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ
private abbrev Entry := Row × ℝ

private def Reach (k : ℕ → ℕ) (e : Entry) : Prop :=
  ∃ (a : ℕ → ℕ) (b : ℕ → ℝ), (∀ n, 0 ≤ b n) ∧
    (∀ j, Tendsto (fun n => b n * col (rad (k n)) (a n-k n) j) atTop (𝓝 (e.1 j))) ∧
    Tendsto (fun n => b n * fee (rad (k n)) (a n-k n)) atTop (𝓝 e.2)

private def localE (s d : ℝ) : Entry := (![1,s,s*d,d,0,0],baseCost s d)
private def tailE (r : ℝ) : Entry := (![0,0,0,r^3/2,r^4,r^5],r^2/4)

theorem rad_sq (k : ℕ) : (rad k)^2 = k := Real.sq_sqrt (by positivity)
theorem rad_infty {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => rad (k n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)

private def localRow (s y d : ℝ) : Row :=
  ![1, s+y*d, s*d+y*d^2/2, (s+y*d)*(s*d+y*d^2/2),
    (2*s*y*d+y^2*d^2)^2,(s*y+y^2*d)*(2*s*y*d+y^2*d^2)^2]

private theorem local_row (x s d : ℝ) (hx : 0 < x) (hs : s=1 ∨ s= -1) :
    col x (s*x+d) = localRow s (1/x) d := by
  funext i
  rcases hs with rfl|rfl <;> fin_cases i <;> norm_num [col,localRow] <;> field_simp <;> ring

private theorem reach_local {k : ℕ → ℕ} {f : ℝ} (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun n => phase (rad (k n))) atTop (𝓝 f))
    (s : ℝ) (hs : s=1 ∨ s= -1) (m : ℤ) :
    Reach k (localE s (m-s*f)) := by
  let x (n : ℕ) := rad (k n)
  let d (n : ℕ) := (m:ℝ)-s*phase (x n)
  let D := (m:ℝ)-s*f
  let a (n : ℕ) := ((k n:ℤ) + (if s=1 then (center (x n):ℤ) else -(center (x n):ℤ)) + m).toNat
  have xt : Tendsto x atTop atTop := rad_infty hk
  have yt : Tendsto (fun n => 1/x n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop xt
  have dt : Tendsto d atTop (𝓝 D) := tendsto_const_nhds.sub (tendsto_const_nhds.mul hf)
  have ev : ∀ᶠ n in atTop, 1 ≤ x n ∧ (a n:ℝ)-k n = s*x n + d n ∧
      ((s=1 ∧ 0 ≤ (a n:ℝ)-k n) ∨ (s= -1 ∧ (a n:ℝ)-k n ≤ -1)) := by
    filter_upwards [xt.eventually (eventually_ge_atTop (|D|+3)),dt.eventually (lt_mem_nhds (show D-1<D by linarith)),
      dt.eventually (gt_mem_nhds (show D<D+1 by linarith))] with n hn hl hu
    have l : 2 ≤ x n := by linarith [abs_nonneg D]
    have p : -x n+1 ≤ d n ∧ d n ≤ x n-1 := by
      constructor <;> linarith [le_abs_self D,neg_le_abs D]
    let i := (k n:ℤ)+(if s=1 then (center (x n):ℤ) else -(center (x n):ℤ))+m
    have e : (i:ℝ) = k n + s*x n + d n := by
      dsimp [d,i,phase]
      rcases hs with rfl|rfl <;> norm_num <;> ring
    have kn : (x n)^2 = k n := rad_sq _
    have pi : (0:ℝ) ≤ i := by
      rw [e,← kn]
      rcases hs with rfl|rfl <;> nlinarith [p.1]
    have hi : 0 ≤ i := by exact_mod_cast pi
    have eq : (a n:ℝ)-k n = s*x n+d n := by
      change (i.toNat:ℝ)-k n = _
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hi]
      linarith
    refine ⟨by linarith,eq,?_⟩
    rw [eq]
    rcases hs with rfl|rfl
    · exact .inl ⟨rfl,by linarith⟩
    · exact .inr ⟨rfl,by linarith⟩
  refine ⟨a, fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
  · intro j
    have ct : Continuous (fun b : ℝ × ℝ => localRow s b.1 b.2 j) := by
      fin_cases j <;> norm_num [localRow] <;> fun_prop
    have id : localRow s 0 D j = (localE s D).1 j := by
      rcases hs with rfl|rfl <;> fin_cases j <;> norm_num [localRow,localE]
    change Tendsto _ _ (𝓝 ((localE s D).1 j))
    rw [←id]
    apply ((ct.tendsto (0,D)).comp (yt.prodMk_nhds dt)).congr'
    filter_upwards [ev] with n h
    change localRow s (1/x n) (d n) j = 1 * col (x n) (a n-k n) j
    rw [one_mul,h.2.1,local_row _ _ _ (by linarith [h.1]) hs]
  · have ct : Tendsto (fun n => baseCost s (d n)) atTop (𝓝 (baseCost s D)) :=
      (show Continuous (baseCost s) by unfold baseCost; fun_prop).continuousAt.tendsto.comp dt
    have sm : Tendsto (fun n => 10*(1+(d n)^2)/x n) atTop (𝓝 0) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (dt.pow 2))).div_atTop xt
    have E : Tendsto (fun n => fee (x n) (a n-k n) - baseCost s (d n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ sm
      filter_upwards [ev] with n h
      exact fee_approx _ _ _ _ h.1 (by linarith [h.2.1]) h.2.2
    simpa only [sub_add_cancel,zero_add,one_mul,localE,D,x] using E.add ct

private def tailRow (y r : ℝ) : Row :=
  ![y^4,r*y^3,(r^2-y^2)*y/2,r*(r^2-y^2)/2,(r^2-y^2)^2,r*(r^2-y^2)^2]

private theorem tail_row (x z : ℝ) (hx : 0 < x) (j : Fin 6) :
    (1/x)^4 * col x z j = tailRow (1/x) (z/x^2) j := by
  fin_cases j <;> norm_num [col,tailRow] <;> field_simp <;> ring

private theorem reach_tail {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (r : ℝ)
    (hr : -1 ≤ r) : Reach k (tailE r) := by
  let a (n : ℕ) := ⌊(r+1)*(k n:ℝ)⌋₊
  let x (n : ℕ) := rad (k n)
  let z (n : ℕ) := (a n:ℝ)-k n
  have xt : Tendsto x atTop atTop := rad_infty hk
  have yt : Tendsto (fun n => 1/x n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop xt
  have rt : Tendsto (fun n => z n/(x n)^2) atTop (𝓝 r) := by
    have t : Tendsto (fun n => (a n:ℝ)/k n) atTop (𝓝 (r+1)) :=
      (tendsto_nat_floor_mul_div_atTop (by linarith : 0 ≤ r+1)).comp
        (tendsto_natCast_atTop_atTop.comp hk)
    have tt := t.sub (tendsto_const_nhds (x:=(1:ℝ)))
    rw [add_sub_cancel_right] at tt
    apply tt.congr'
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n h
    have hn : (k n:ℝ) ≠ 0 := by exact_mod_cast (show k n ≠ 0 by omega)
    dsimp [x,z]
    rw [rad_sq,sub_div,div_self hn]
  refine ⟨a,fun n => (1/x n)^4,fun _ => by positivity,?_,?_⟩
  · intro j
    have ct : Continuous (fun b : ℝ × ℝ => tailRow b.1 b.2 j) := by
      fin_cases j <;> norm_num [tailRow] <;> fun_prop
    have id : tailRow 0 r j = (tailE r).1 j := by
      fin_cases j <;> norm_num [tailRow,tailE] <;> ring
    rw [←id]
    apply ((ct.tendsto (0,r)).comp (yt.prodMk_nhds rt)).congr'
    filter_upwards [xt.eventually (eventually_gt_atTop 0)] with n h
    exact (tail_row (x n) (z n) h j).symm
  · let g (n : ℕ) := (1/x n) * (max 0 (z n+1)/((x n)^2+z n+1))
    have gt : Tendsto g atTop (𝓝 0) := by
      have pp (n : ℕ) : 0 < (x n)^2+z n+1 := by
        dsimp [x,z]
        rw [rad_sq]
        linarith [Nat.cast_nonneg (α:=ℝ) (a n)]
      apply squeeze_zero' _ _ yt
      · filter_upwards [xt.eventually (eventually_gt_atTop 0)] with n h
        exact mul_nonneg (by positivity) (div_nonneg (le_max_left _ _) (pp n).le)
      · filter_upwards [xt.eventually (eventually_gt_atTop 0)] with n h
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (pp n)]
        exact max_le (pp n).le (by linarith [sq_nonneg (x n)])
    have t := (((rt.add yt).pow 2).div_const 4).sub gt
    rw [add_zero,sub_zero] at t
    apply t.congr'
    filter_upwards [xt.eventually (eventually_gt_atTop 0)] with n h
    change (z n/(x n)^2+1/x n)^2/4 - g n = (1/x n)^4*fee (x n) (z n)
    unfold g fee
    field_simp
    <;> ring

private def rows (e : Fin 6 → Entry) : Mat := Matrix.of (fun i j => (e i).1 j)
private def total (w : Row) (e : Fin 6 → Entry) : ℝ := ∑ i, w i*(e i).2
private def ideal : Row := ![1,0,0,1/2,2,0]

private def Plan (k : ℕ → ℕ) (t : ℕ) (w : Row) (e : Fin 6 → Entry) : Prop :=
  (∀ i, Reach k (e i)) ∧ (∀ j : Fin 6, j.val < t → (w ᵥ* rows e) j = ideal j)

private theorem reserve {k : ℕ → ℕ} {f : ℝ} (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun n => phase (rad (k n))) atTop (𝓝 f))
    (h : |f| ≤ 1/2) (t : ℕ) :
    ∃ (w : Row) (e : Fin 6 → Entry), Plan k t w e ∧ (∀ i, 0 < w i) ∧ IsUnit (rows e).det := by
  let e : Fin 6 → Entry := ![localE 1 (-2-f),localE 1 (2-f),
    localE (-1) (-2+f),localE (-1) (2+f),tailE (-1),tailE 1]
  let w : Row := ![(2-f-1/2)/8,(1/2+2+f)/8,(2+f-1/2)/8,(1/2+2-f)/8,1,1]
  refine ⟨w,e,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [e] using reach_local hk hf 1 (.inl rfl) (-2)
    · simpa [e] using reach_local hk hf 1 (.inl rfl) 2
    · simpa [e,sub_neg_eq_add] using reach_local hk hf (-1) (.inr rfl) (-2)
    · simpa [e,sub_neg_eq_add] using reach_local hk hf (-1) (.inr rfl) 2
    · exact reach_tail hk (-1) (by norm_num)
    · exact reach_tail hk 1 (by norm_num)
  · intro j _
    fin_cases j <;> norm_num [vecMul,dotProduct,rows,w,e,ideal,localE,tailE,Fin.sum_univ_succ] <;> ring
  · intro i
    rw [abs_le] at h
    fin_cases i <;> norm_num [w] <;> linarith
  · apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.vecMul_injective_iff_isUnit.mp
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    have h2 := congrFun hab 2
    have h3 := congrFun hab 3
    have h4 := congrFun hab 4
    have h5 := congrFun hab 5
    norm_num [vecMul,dotProduct,rows,e,localE,tailE,sumSix,indexSix2,indexSix3,indexSix4,indexSix5] at h0 h1 h2 h3 h4 h5
    have hA : a 4 = b 4 := by linarith only [h4,h5]
    have hB : a 5 = b 5 := by linarith only [h4,h5]
    have hC : a 0+a 1 = b 0+b 1 := by linarith only [h0,h1]
    have hD : a 2+a 3 = b 2+b 3 := by linarith only [h0,h1]
    have hE := congrArg (fun z => z*f) hC
    have hF := congrArg (fun z => z*f) hD
    have hI : a 0 = b 0 := by linarith only [h2,h3,hA,hB,hC,hD,hE,hF]
    have hJ : a 1 = b 1 := by linarith only [hC,hI]
    have hK : a 2 = b 2 := by linarith only [h2,h3,hA,hB,hC,hD,hE,hF]
    have hL : a 3 = b 3 := by linarith only [hD,hK]
    funext i
    fin_cases i
    · exact hI
    · exact hJ
    · exact hK
    · exact hL
    · exact hA
    · exact hB

private theorem ideal5 {k : ℕ → ℕ} {f : ℝ} (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun n => phase (rad (k n))) atTop (𝓝 f))
    (q u : ℝ) (hq : q = 1 ∨ q = -1) (hu : 0 ≤ u) (hh : u ≤ 1/2) (eq : f = q*u) :
    ∃ (w : Row) (e : Fin 6 → Entry), Plan k 5 w e ∧ (∀ i, 0 ≤ w i) ∧ total w e = mark 5 u := by
  let g := gam 5 u
  let c := 1/2-g
  let e : Fin 6 → Entry := ![localE (-q) (u-1),localE (-q) u,
    localE q (-1-u),localE q (-u),tailE (1/g),tailE 2]
  let w : Row := ![(u-c)/2,(c-u+1)/2,(-u-c)/2,(c+1+u)/2,2*g^4,0]
  have hg : 3/4 ≤ g ∧ g ≤ 1 ∧ 1/2+u ≤ g := by
    change 3/4 ≤ max (3/4) (1/2+u) ∧ max (3/4) (1/2+u) ≤ 1 ∧ 1/2+u ≤ max (3/4) (1/2+u)
    exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith),le_max_right _ _⟩
  have gp : 0 < g := by linarith
  have mq : -q=1 ∨ -q= -1 := by rcases hq with rfl|rfl <;> norm_num
  have sq : q*f = u := by rw [eq];rcases hq with rfl|rfl <;> ring
  refine ⟨w,e,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [e,neg_mul,sq,sub_neg_eq_add,sub_eq_add_neg,add_comm] using reach_local hk hf (-q) mq (-1)
    · simpa [e,neg_mul,sq] using reach_local hk hf (-q) mq 0
    · simpa [e,sq] using reach_local hk hf q hq (-1)
    · simpa [e,sq] using reach_local hk hf q hq 0
    · exact reach_tail hk (1/g) (by linarith [show 0 < 1/g by positivity])
    · exact reach_tail hk _ (by norm_num)
  · intro j hj
    fin_cases j <;> try contradiction
    all_goals norm_num [vecMul,dotProduct,rows,w,e,ideal,localE,tailE,Fin.sum_univ_succ,c] <;>
      field_simp <;> ring
  · intro i
    fin_cases i <;> norm_num [w,c] <;> first | positivity | linarith
  · have obj : total w e = 1-g + ((u/2-1/4)*c + u*(1-u)/4 +
        (-u/2-1/4)*c + u^2/4+(-u/2-1/4)*u)/2 + g^2/2 := by
      rcases hq with rfl|rfl <;>
        norm_num [total,w,e,c,localE,baseCost,tailE,Fin.sum_univ_succ] <;> field_simp <;> ring
    rw [obj]
    by_cases h : u ≤ 1/4
    · have e : g = 3/4 := by rw [show g = max (3/4) (1/2+u) by rfl,max_eq_left (by linarith)]
      norm_num [c,e,mark,h]
      <;> ring
    · have e : g = 1/2+u := by rw [show g = max (3/4) (1/2+u) by rfl,max_eq_right (by linarith)]
      norm_num [c,e,mark,h]
      <;> ring

private theorem ideal6 {k : ℕ → ℕ} {f : ℝ} (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun n => phase (rad (k n))) atTop (𝓝 f))
    (q u : ℝ) (hq : q = 1 ∨ q = -1) (hu : 0 ≤ u) (hh : u ≤ 1/2) (eq : f = q*u) :
    ∃ (w : Row) (e : Fin 6 → Entry), Plan k 6 w e ∧ (∀ i, 0 ≤ w i) ∧ total w e = mark 6 u := by
  let e : Fin 6 → Entry := ![localE (-q) (u-1),localE (-q) u,
    localE q (-u),localE q (1-u),tailE (-1),tailE (2/3)]
  let w : Row := ![u/2,(1-u)/2,(1-u)/2,u/2,4/5,243/40]
  have mq : -q=1 ∨ -q= -1 := by rcases hq with rfl|rfl <;> norm_num
  have sq : q*f = u := by rw [eq];rcases hq with rfl|rfl <;> ring
  refine ⟨w,e,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [e,neg_mul,sq,sub_neg_eq_add,sub_eq_add_neg,add_comm] using reach_local hk hf (-q) mq (-1)
    · simpa [e,neg_mul,sq] using reach_local hk hf (-q) mq 0
    · simpa [e,sq] using reach_local hk hf q hq 0
    · simpa [e,sq] using reach_local hk hf q hq 1
    · exact reach_tail hk _ (by norm_num)
    · exact reach_tail hk _ (by norm_num)
  · intro j _
    fin_cases j <;> norm_num [vecMul,dotProduct,rows,w,e,ideal,localE,tailE,Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> norm_num [w] <;> linarith
  · norm_num [total,w,e,mark,localE,baseCost,tailE,Fin.sum_univ_succ] <;> ring
private theorem goal_limit {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (j) :
    Tendsto (fun n => goal (rad (k n)) j) atTop (𝓝 (ideal j)) := by
  have yt : Tendsto (fun n => 1/rad (k n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (rad_infty hk)
  have A : Tendsto (fun n => 1/rad (k n)^2) atTop (𝓝 0) := by
    simpa [div_pow] using yt.pow 2
  have B : Tendsto (fun n => 1/rad (k n)^4) atTop (𝓝 0) := by
    simpa [div_pow] using yt.pow 4
  fin_cases j <;> norm_num [goal,ideal] <;> try exact tendsto_const_nhds
  · simpa using (tendsto_const_nhds (x:=(2:ℝ))).add A
  · simpa [div_eq_mul_inv] using (A.const_mul (8:ℝ)).add B

private theorem mix_limit {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (t : ℕ) (ht : t = 5 ∨ t = 6) (L : ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, L n ∈ upperBounds (prior_blind_poisson_losses t (k n)))
    (w r : Row) (e g : Fin 6 → Entry)
    (P : Plan k t w e) (Q : Plan k t r g) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 < r i) (hg : IsUnit (rows g).det)
    (y : ℝ) (hy : 0 < y) (hy1 : y < 1) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 ((1-y)*total w e + y*total r g)) ∧
      ∀ᶠ n in atTop, (rad (k n))^3*(1/(2*rad (k n))-L n) ≤ z n := by
  have fromE : ∀ i, Reach k (e i) := P.1
  have fromG : ∀ i, Reach k (g i) := Q.1
  unfold Reach at fromE fromG
  choose a b hb ca fa using fromE
  choose c d hd cc fc using fromG
  let x (n : ℕ) := rad (k n)
  let A (n : ℕ) : Mat := Matrix.of fun i j => d i n * col (x n) (c i n-k n) j
  let B (n : ℕ) : Mat := Matrix.of fun i j => b i n * col (x n) (a i n-k n) j
  let v (i : Fin 6) := y*r i
  let p (i : Fin 6) := (1-y)*w i
  let D (n : ℕ) (j : Fin 6) :=
    if j.val < t then goal (x n) j - (p ᵥ* B n) j else (v ᵥ* rows g) j
  have lim (j) : Tendsto (fun n => D n j) atTop (𝓝 ((v ᵥ* rows g) j)) := by
    dsimp [D]
    by_cases hj : j.val < t
    · simp only [if_pos hj]
      have tp : Tendsto (fun n => (p ᵥ* B n) j) atTop (𝓝 ((p ᵥ* rows e) j)) :=
        tendsto_finsetSum Finset.univ fun i _ => (tendsto_const_nhds (x:=p i)).mul (ca i j)
      have ep : (p ᵥ* rows e) j = (1-y)*ideal j := by
        rw [← P.2 j hj]
        simp only [vecMul,dotProduct,p,mul_sum,mul_assoc]
      have ev : (v ᵥ* rows g) j = y*ideal j := by
        rw [← Q.2 j hj]
        simp only [vecMul,dotProduct,v,mul_sum,mul_assoc]
      rw [ep] at tp
      rw [ev,show y*ideal j=ideal j-(1-y)*ideal j by ring]
      exact (goal_limit hk j).sub tp
    · simp only [if_neg hj]
      exact tendsto_const_nhds
  obtain ⟨u,hu,eu⟩ := finite_positive_moment_adjustment (A:=A) (d:=D) (v:=v) hg (fun i => mul_pos hy (hr i)) cc lim
  let z (n : ℕ) := (∑ i, p i * (b i n * fee (x n) (a i n-k n))) +
    ∑ i, u n i * (d i n * fee (x n) (c i n-k n))
  refine ⟨z,?_,?_⟩
  · have left : Tendsto (fun n => ∑ i, p i * (b i n * fee (x n) (a i n-k n))) atTop
        (𝓝 (∑ i, p i * (e i).2)) :=
      tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (fa i)
    have right : Tendsto (fun n => ∑ i, u n i * (d i n * fee (x n) (c i n-k n))) atTop
        (𝓝 (∑ i, v i * (g i).2)) :=
      tendsto_finsetSum _ fun i _ => (hu i).mul (fc i)
    simpa only [z,p,v,total,mul_assoc,mul_sum] using left.add right
  · filter_upwards [eu,hL,(rad_infty hk).eventually (eventually_gt_atTop 0)] with n H hL' xp
    let α : Fin 6 ⊕ Fin 6 → ℕ := Sum.elim (fun i => a i n) (fun i => c i n)
    let β : Fin 6 ⊕ Fin 6 → ℝ := Sum.elim (fun i => p i*b i n) (fun i => u n i*d i n)
    have hβ (i) : 0 ≤ β i := by
      rcases i with i|i
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hy1.le) (hw i)) (hb i n)
      · exact mul_nonneg (H.1 i).le (hd i n)
    have law (j : Fin 6) (hj : j.val < t) :
        (∑ i, β i * col (x n) (α i-k n) j) = goal (x n) j := by
      rw [Fintype.sum_sum_type]
      simp only [α,β,Sum.elim_inl,Sum.elim_inr,mul_assoc]
      change (p ᵥ* B n) j + (u n ᵥ* A n) j = _
      rw [H.2]
      dsimp [D]
      rw [if_pos hj,add_sub_cancel]
    have fin := cost_upper t (k n) ht (x n) xp (rad_sq _) α β hβ law _ hL'
    simpa only [z,α,β,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,x] using fin

end
end PBHigh

open PBHigh Filter
open scoped Topology

theorem prior_blind_poisson_high_order_trial_laws (t : ℕ) (ht : t = 5 ∨ t = 6) (L : ℕ → ℝ)
    (k : ℕ → ℕ) (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (f : ℝ) (ft : Filter.Tendsto (fun n => PBHigh.phase (PBHigh.rad (k n))) Filter.atTop (nhds f))
    (hh : |f| ≤ 1/2)
    (op : ∀ᶠ n in Filter.atTop, IsLUB (prior_blind_poisson_losses t (k n)) (L (k n)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (z : ℕ → ℝ) (c : ℝ), c-PBHigh.mark t |f| < ε ∧ Filter.Tendsto z Filter.atTop (nhds c) ∧
      ∀ᶠ n in Filter.atTop, (PBHigh.rad (k n))^3*(1/(2*PBHigh.rad (k n))-L (k n)) ≤ z n := by
    obtain ⟨s,hs,hf⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ f = s*|f| := by
      by_cases h : 0 ≤ f
      · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_nonneg h]⟩
      · exact ⟨-1,.inr rfl,by rw [abs_of_neg (not_le.mp h)];ring⟩
    obtain ⟨w,e,P,hw,he⟩ : ∃ (w : Row) (e : Fin 6 → Entry),
        Plan k t w e ∧ (∀ i, 0 ≤ w i) ∧ total w e = mark t |f| := by
      rcases ht with rfl|rfl
      · exact ideal5 hk ft s _ hs (abs_nonneg _) hh hf
      · exact ideal6 hk ft s _ hs (abs_nonneg _) hh hf
    obtain ⟨r,g,Q,hr,hg⟩ := reserve hk ft hh t
    obtain ⟨y,hy,hy1,hyε⟩ : ∃ y : ℝ, 0 < y ∧ y < 1 ∧
        (1-y)*total w e + y*total r g - mark t |f| < ε := by
      have lim : Tendsto (fun y : ℝ => (1-y)*total w e + y*total r g - mark t |f|)
          (𝓝[>] 0) (𝓝 0) := by
        have ct : Continuous (fun y : ℝ => (1-y)*total w e + y*total r g - mark t |f|) := by fun_prop
        simpa [he] using (ct.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
      exact (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ y < 1 ∧
          (1-y)*total w e + y*total r g - mark t |f| < ε from
        (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds zero_lt_one)).and (lim.eventually (gt_mem_nhds hε)))).exists
    obtain ⟨z,hz,H⟩ := mix_limit hk t ht (L ∘ k) (op.mono fun _ h => h.1) w r e g P Q hw hr hg y hy hy1
    exact ⟨z,_,hyε,hz,H⟩
