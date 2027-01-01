import AFTD.Prelude

/-!
# sign_sweep_grid_stability

Topic: submodular   Node: 10b5a8cfb3aa

Provenance: helper lemma. OP-4635, IN-3594. Step towards refuting tightness for Algorithm 2 in arXiv:2612.43047, the question after Lemma 3.8. Finite argument in state/campaigns/op_4635_sign_sweep_sqrt_two_sub_one_tight/grid.md.

On the grid with M=10^16 slots and d=1/M, suppose p is bounded between zero and one, and u,v and U,V are nonnegative cut and slot rates satisfying the drift, ordering, addition, deletion and total constraints in SSGrid.Input. Put c=4142135623730951/M and τ=10^(-6). If the positive total W is less than c then it is at least c−4d. At a=2928932188134525 one has p(a)≥a/M−2τ. For a≤i≤3M/5 the deletion slack is at most 2τ and p(i) is within 20τ of x(1−x)/(1−a/M), where x=i/M.
-/

namespace SSGrid
open Finset
noncomputable section

-- Cuts run from 0 to gridSize. Slot i lies between cuts i and i+1, starting at i=0.
def gridSize : ℕ := 10000000000000000
def a : ℕ := 2928932188134525
def b : ℕ := 7071067811865475
def L : ℕ := 10000000000
def d : ℝ := 1 / 10000000000000000
def τ : ℝ := 1 / 1000000
def gridTarget : ℝ := 4142135623730951 / 10000000000000000
def x (i : ℕ) : ℝ := (i : ℝ) * d
def K : ℝ := 1 / (1 - x a)

lemma gridTarget_strict : Real.sqrt 2 - 1 < gridTarget := by
  have h : Real.sqrt 2 < 1 + gridTarget := by
    apply (Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num [gridTarget] : 0 ≤ 1+gridTarget)).mpr
    norm_num [gridTarget]
  linarith

lemma dpos : 0 < d := by norm_num [d]
lemma tpos : 0 < τ := by norm_num [τ]
lemma ab : a ≤ b := by norm_num [a,b]
lemma bm : b ≤ gridSize := by norm_num [b,gridSize]
lemma xa : x a = 2928932188134525 / 10000000000000000 := by norm_num [x,a,d]
lemma xb : x b = 7071067811865475 / 10000000000000000 := by norm_num [x,b,d]
lemma xc : x b - x a + d = gridTarget := by norm_num [xb,xa,gridTarget,d]
lemma xzero : x 0 = 0 := by simp [x]
lemma xstep (i : ℕ) : x (i+1) = x i + d := by simp [x, add_mul]
lemma xshift (i : ℕ) : x (i+L) = x i + τ := by
  unfold x
  rw [Nat.cast_add, add_mul]
  norm_num [L,d,τ]
lemma xmono : StrictMono x := by
  exact strictMono_nat_of_lt_succ (fun i => by rw [xstep]; linarith only [dpos])
lemma xpos (i : ℕ) : 0 ≤ x i := by
  simpa only [xzero] using xmono.monotone (Nat.zero_le i)
lemma Kmul : K * (1 - x a) = 1 := by
  unfold K
  exact div_mul_cancel₀ _ (by rw [xa]; norm_num)
lemma Kbounds : 1 ≤ K ∧ K ≤ 2 := by norm_num [K,xa]

structure Input (p u v U V : ℕ → ℝ) (W : ℝ) : Prop where
  lo : ∀ i ≤ gridSize, 0 ≤ p i
  hi : ∀ i ≤ gridSize, p i ≤ 1
  un : ∀ i < gridSize, 0 ≤ U i
  vn : ∀ i < gridSize, 0 ≤ V i
  nonneg : ∀ i ≤ gridSize, 0 ≤ v i
  drift : ∀ i < gridSize, p (i+1) - p i = d * (U i - V i)
  up : ∀ i < gridSize, u (i+1) ≤ U i
  vl : ∀ i < gridSize, v i ≤ V i
  vr : ∀ i < gridSize, V i ≤ v (i+1)
  add : ∀ i ≤ gridSize, 1 - x i ≤ p i + (1 - x i) * u i
  del : ∀ i ≤ gridSize, x i ≤ p i + x i * v i
  total : W = p 0 + d * ∑ i ∈ range gridSize, U i

private def paid (p U : ℕ → ℝ) (i : ℕ) := p 0 + d * ∑ j ∈ range i, U j
private def q (p : ℕ → ℝ) (i : ℕ) := p i / (x i * (1 - x i))
private def R (z : ℝ) := 1/4 - z^2/2
private def pot (p U : ℕ → ℝ) (i : ℕ) :=
  paid p U i - x i - R (x i) * q p i + 3*d*x i
private def J (p V : ℕ → ℝ) (i : ℕ) := p i + x i * V i - x i

private lemma ladder (f : ℕ → ℝ) {i j : ℕ} (ij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → f k ≤ f (k+1)) : f i ≤ f j := by
  have loop (k : ℕ) (hk : i ≤ k) : k ≤ j → f i ≤ f k := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih =>
      intro hkj
      exact (ih (by omega)).trans (step k hk hkj)
  exact loop j ij le_rfl

private lemma mid {i : ℕ} (ai : a ≤ i) (ib : i ≤ b) :
    29/100 ≤ x i ∧ x i ≤ 71/100 ∧ 1/5 ≤ x i * (1-x i) := by
  have h := xmono.monotone ai
  have g := xmono.monotone ib
  rw [xa] at h
  rw [xb] at g
  have h1 : 29/100 ≤ x i := by linarith only [h]
  have h2 : x i ≤ 71/100 := by linarith only [g]
  refine ⟨h1,h2,?_⟩
  linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private lemma potentialBounds {i : ℕ} (ai : a ≤ i) (ib : i ≤ b) :
    0 ≤ R (x i) ∧ R (x i) ≤ x i * (1-x i) := by
  have low := xmono.monotone ai
  have high := xmono.monotone ib
  rw [xa] at low
  rw [xb] at high
  unfold R
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr high) (add_nonneg
        (by norm_num : (0:ℝ) ≤ 7071067811865475 / 10000000000000000) (xpos i))]
  · have hh : 0 ≤ 2 - x i - 2928932188134525 / 10000000000000000 := by
      linarith only [high]
    linarith only [mul_nonneg (sub_nonneg.mpr low) hh]

variable {p u v U V : ℕ → ℝ} {W : ℝ}

private lemma paid_step (p U : ℕ → ℝ) (i : ℕ) :
    paid p U (i+1) - paid p U i = d * U i := by
  unfold paid
  rw [sum_range_succ]
  ring

private lemma loss_step (h : Input p u v U V W) {i : ℕ} (hi : i < gridSize) :
    (paid p U (i+1) - p (i+1)) - (paid p U i - p i) = d * V i := by
  linarith only [paid_step p U i, h.drift i hi]

private lemma paid_mono (h : Input p u v U V W) {i j : ℕ}
    (ij : i ≤ j) (jm : j ≤ gridSize) : paid p U i ≤ paid p U j := by
  apply ladder (paid p U) ij
  intro k _ kj
  apply sub_nonneg.mp
  rw [paid_step]
  exact mul_nonneg dpos.le (h.un k (kj.trans_le jm))

private lemma loss_pos (h : Input p u v U V W) {i : ℕ} (im : i ≤ gridSize) :
    0 ≤ paid p U i - p i := by
  have hz : paid p U 0 - p 0 = 0 := by simp [paid]
  rw [← hz]
  apply ladder (fun j => paid p U j - p j) (Nat.zero_le i)
  intro k _ ki
  have hm := ki.trans_le im
  apply sub_nonneg.mp
  rw [loss_step h hm]
  exact mul_nonneg dpos.le (h.vn k hm)

private lemma qfacts (h : Input p u v U V W) {i : ℕ}
    (ai : a ≤ i) (ib : i ≤ b) :
    x i * (1-x i) * q p i = p i ∧ 0 ≤ q p i ∧ q p i ≤ 5 := by
  have hden := (mid ai ib).2.2
  have hd : 0 < x i * (1 - x i) := by linarith only [hden]
  have hm := ib.trans bm
  unfold q
  exact ⟨mul_div_cancel₀ _ hd.ne', div_nonneg (h.lo i hm) hd.le,
    (div_le_iff₀ hd).mpr (by linarith only [h.hi i hm,hden])⟩

-- Multiplying out the one-slot identities removes the need for rational weights.
-- The two lower bounds are the addition and deletion inequalities respectively.
private lemma potential_step (h : Input p u v U V W) {i : ℕ}
    (ai : a ≤ i) (ib : i < b) :
    -R (x i) * (q p (i+1) - q p i) ≤ pot p U (i+1) - pot p U i ∧
    d * J p V i + (x (i+1)*(1-x i) - R (x i)) * (q p (i+1) - q p i)
      ≤ pot p U (i+1) - pot p U i := by
  have im := ib.trans_le bm
  have aj : a ≤ i+1 := by omega
  have q0 := (qfacts h ai ib.le).1
  obtain ⟨q1,_,qhi⟩ := qfacts h aj ib
  have hz := (mid ai ib.le).2.1
  have hx := (mid aj ib).2.1
  have had : 0 ≤ U i - 1 + x (i+1) * q p (i+1) := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 1-x (i+1) by linarith only [hx])
    linarith only [q1, h.add (i+1) im,
      mul_le_mul_of_nonneg_left (h.up i im) (show 0 ≤ 1-x (i+1) by linarith only [hx])]
  have hdel : J p V i ≤ V i - 1 + (1-x i) * q p i := by
    let B := V i - 1 + (1-x i) * q p i
    have eq : J p V i = x i * B := by
      unfold J B
      linarith only [q0]
    have pos : 0 ≤ J p V i := by
      unfold J
      linarith only [h.del i im.le, mul_le_mul_of_nonneg_left (h.vl i im) (xpos i)]
    have bn : 0 ≤ B := nonneg_of_mul_nonneg_right (eq ▸ pos : 0 ≤ x i * B)
      (by linarith only [(mid ai ib.le).1] : 0 < x i)
    rw [eq]
    exact mul_le_of_le_one_left bn (by linarith only [hz])
  have err : 0 ≤ d^2 * (3 - q p (i+1)/2) :=
    mul_nonneg (sq_nonneg _) (by linarith only [qhi])
  have eqa : pot p U (i+1) - pot p U i =
      d*(U i - 1 + x (i+1) * q p (i+1)) - R (x i)*(q p (i+1)-q p i)
      + d^2 * (3 - q p (i+1)/2) := by
    unfold pot R
    rw [xstep]
    linarith only [paid_step p U i]
  have eqb : d*(U i - 1 + x (i+1) * q p (i+1)) =
      d*(V i - 1 + (1-x i) * q p i) + x (i+1)*(1-x i)*(q p (i+1)-q p i) := by
    have drift := h.drift i im
    rw [xstep] at q1 ⊢
    linarith only [drift,q1,q0]
  rw [eqa]
  constructor
  · linarith only [mul_nonneg dpos.le had,err]
  · rw [eqb]
    linarith only [mul_le_mul_of_nonneg_left hdel dpos.le,err]

private lemma Jpos (h : Input p u v U V W) {i : ℕ} (im : i < gridSize) :
    0 ≤ J p V i := by
  unfold J
  linarith only [h.del i im.le, mul_le_mul_of_nonneg_left (h.vl i im) (xpos i)]

private lemma pot_mono (h : Input p u v U V W) {i j : ℕ}
    (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b) : pot p U i ≤ pot p U j := by
  apply ladder (pot p U) ij
  intro k ik kj
  have ak := ai.trans ik
  have kb := kj.trans_le jb
  obtain ⟨l,r⟩ := potential_step h ak kb
  obtain ⟨rn,ru⟩ := potentialBounds ak kb.le
  apply sub_nonneg.mp
  rcases le_total (q p (k+1)) (q p k) with left | right
  · exact le_trans (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr rn)
      (sub_nonpos.mpr left)) l
  · have pin : R (x k) ≤ x (k+1)*(1-x k) :=
      ru.trans (mul_le_mul_of_nonneg_right (xmono.monotone (Nat.le_succ k))
        (by linarith only [(mid ak kb.le).2.1]))
    exact le_trans (add_nonneg (mul_nonneg dpos.le (Jpos h (kb.trans_le bm)))
      (mul_nonneg (sub_nonneg.mpr pin) (sub_nonneg.mpr right))) r

private lemma master (h : Input p u v U V W) :
    (pot p U b - pot p U a) + (paid p U a - p a) ≤ W - gridTarget + 4*d := by
  have early : paid p U a - p a - x a ≤ pot p U a := by
    have f := qfacts h (le_refl a) ab
    have g := mul_le_mul_of_nonneg_right (potentialBounds (le_refl a) ab).2 f.2.1
    unfold pot
    linarith only [g, f.1, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) dpos.le)
      (xpos a)]
  have late : pot p U b ≤ W - x b + 3*d := by
    have f := qfacts h ab (le_refl b)
    have g := mul_nonneg (potentialBounds ab (le_refl b)).1 f.2.1
    have pay : paid p U b ≤ W := by
      rw [h.total]
      exact paid_mono h bm le_rfl
    unfold pot
    linarith only [g,pay, mul_le_mul_of_nonneg_left (show x b ≤ 1 by rw [xb]; norm_num)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) dpos.le)]
  linarith only [early,late,xc]

private lemma sub_budget (h : Input p u v U V W) (hc : W < gridTarget)
    {i j : ℕ} (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b) :
    pot p U j - pot p U i ≤ 4*d := by
  have l := pot_mono h le_rfl ai (ij.trans jb)
  have r := pot_mono h (ai.trans ij) jb le_rfl
  linarith only [l,r,master h,loss_pos h (ab.trans bm),hc]

private lemma early_budget (h : Input p u v U V W) (hc : W < gridTarget) :
    paid p U a - p a ≤ 4*d := by
  linarith only [master h,pot_mono h le_rfl ab le_rfl,hc]

private lemma V_mono (h : Input p u v U V W) {i j : ℕ}
    (ij : i ≤ j) (jm : j < gridSize) : V i ≤ V j := by
  apply ladder V ij
  intro k _ kj
  exact (h.vr k (kj.trans jm)).trans (h.vl (k+1) (lt_of_le_of_lt kj jm))

private lemma J_mono (h : Input p u v U V W) {i j : ℕ}
    (ij : i ≤ j) (jm : j < gridSize) :
    J p V i + x i ≤ J p V j + x j := by
  apply ladder (fun k => J p V k + x k) ij
  intro k _ kj
  have km := kj.trans jm
  have hh := mul_le_mul_of_nonneg_left
    (V_mono h (Nat.le_succ k) (lt_of_le_of_lt kj jm)) (xpos (k+1))
  unfold J
  rw [xstep] at hh ⊢
  linarith only [hh,h.drift k km,mul_nonneg dpos.le (h.un k km)]

private lemma before_b {i : ℕ} (hi : x i ≤ 61/100) : i < b := by
  apply xmono.lt_iff_lt.mp
  rw [xb]
  linarith only [hi]

private lemma drop_bound (h : Input p u v U V W) {i : ℕ}
    (ai : a ≤ i) (hi : x i ≤ 61/100) :
    q p i - q p (i+1) ≤ 20 * (pot p U (i+1) - pot p U i) := by
  have ib := before_b hi
  have pm := pot_mono h ai (Nat.le_succ i) ib
  have r : 1/20 ≤ R (x i) := by
    unfold R
    linarith only [mul_nonneg (sub_nonneg.mpr hi)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 61/100) (xpos i))]
  rcases le_total (q p i) (q p (i+1)) with l | l
  · linarith only [pm,l]
  · linarith only [(potential_step h ai ib).1, mul_le_mul_of_nonneg_right r (sub_nonneg.mpr l)]

private lemma J_step (h : Input p u v U V W) {i : ℕ}
    (ai : a ≤ i) (hi : x i ≤ 61/100) :
    d * J p V i ≤ 21 * (pot p U (i+1) - pot p U i) := by
  have ib := before_b hi
  have pm := pot_mono h ai (Nat.le_succ i) ib
  have pr := (potential_step h ai ib).2
  have rn := potentialBounds ai ib.le
  have lx := (mid (ai.trans (Nat.le_succ i)) ib).2.1
  have lower : 0 ≤ x (i+1)*(1-x i) - R (x i) := by
    exact sub_nonneg.mpr (rn.2.trans (mul_le_mul_of_nonneg_right
      (xmono.monotone (Nat.le_succ i)) (by linarith only [hi])))
  have upper : x (i+1)*(1-x i) - R (x i) ≤ 1 := by
    linarith only [lx,rn.1,mul_nonneg (xpos (i+1)) (xpos i)]
  rcases le_total (q p i) (q p (i+1)) with l | l
  · linarith only [pr,pm,mul_nonneg lower (sub_nonneg.mpr l)]
  · linarith only [pr,drop_bound h ai hi,
      mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr l)]

private lemma J_bound (h : Input p u v U V W) (hc : W < gridTarget)
    {i : ℕ} (ai : a ≤ i) (hi : x i ≤ 3/5) : J p V i ≤ 2*τ := by
  have top : x (i+L) ≤ 61/100 := by
    rw [xshift]
    linarith only [hi,show τ ≤ 1/100 by norm_num [τ]]
  have jb := before_b top
  have ij : i ≤ i+L := Nat.le_add_right _ _
  have budget := sub_budget h hc ai ij jb.le
  have path := ladder (fun k => 21 * pot p U k - x k * (J p V i - τ)) ij
  have hl : 21 * pot p U i - x i * (J p V i - τ) ≤
      21 * pot p U (i+L) - x (i+L) * (J p V i - τ) := by
    apply path
    intro k ik kj
    have km := (kj.trans jb).trans_le bm
    have kj' := xmono.monotone kj.le
    have bound := J_step h (ai.trans ik) (kj'.trans top)
    have avg : J p V i - τ ≤ J p V k := by
      rw [xshift] at kj'
      linarith only [kj', J_mono h ik km]
    rw [xstep]
    linarith only [bound,mul_le_mul_of_nonneg_left avg dpos.le]
  rw [xshift] at hl
  refine le_of_mul_le_mul_left ?_ tpos
  linarith only [hl,budget,show 84*d ≤ τ^2 by norm_num [d,τ]]

private lemma scalar_cut (h : Input p u v U V W) (hc : W < gridTarget)
    {i : ℕ} (ai : a ≤ i) (hi : x i ≤ 3/5) : p i + x i * v i - x i ≤ 2*τ := by
  have im := (before_b (by linarith only [hi] : x i ≤ 61/100)).trans_le bm
  have bound := J_bound h hc ai hi
  unfold J at bound
  linarith only [bound, mul_le_mul_of_nonneg_left (h.vl i im) (xpos i)]

private lemma start_lower (h : Input p u v U V W) (hc : W < gridTarget) :
    x a - 2*τ ≤ p a := by
  let j := a-L
  have jL : j+L=a := Nat.sub_add_cancel (by norm_num [L,a] : L ≤ a)
  have ja : j ≤ a := Nat.sub_le _ _
  have am := ab.trans bm
  have jm := ja.trans am
  have shift : x a = x j + τ := (congrArg x jL.symm).trans (xshift j)
  have bu := early_budget h hc
  have np := loss_pos h jm
  have rise : paid p U j - p j - x j * v j ≤ paid p U a - p a - x a * v j := by
    apply ladder (fun k => paid p U k - p k - x k * v j) ja
    intro k jk ka
    have km := ka.trans_le am
    have vj := (h.vl j (jk.trans_lt km)).trans (V_mono h jk km)
    rw [xstep]
    linarith only [loss_step h km,mul_le_mul_of_nonneg_left vj dpos.le]
  have small : v j ≤ τ := by
    refine le_of_mul_le_mul_left ?_ tpos
    have prod : x a * v j = (x j + τ) * v j := by rw [shift]
    linarith only [bu,np,rise,prod,show 4*d ≤ τ^2 by norm_num [d,τ]]
  have xj : x j ≤ 1/2 := by
    have temp := xmono.monotone ja
    rw [xa] at temp
    linarith only [temp]
  have vs : x j * v j ≤ τ/2 := by
    linarith only [mul_le_mul_of_nonneg_left small (xpos j),
      mul_le_mul_of_nonneg_right xj tpos.le]
  linarith only [vs, shift, h.del j jm, np, bu, paid_mono h ja am,
    show 4*d ≤ τ/2 by norm_num [d,τ]]

private lemma ratio_lower (h : Input p u v U V W) (hc : W < gridTarget)
    {i : ℕ} (ai : a ≤ i) (hi : x i ≤ 3/5) : K - 11*τ ≤ q p i := by
  have ib := before_b (by linarith only [hi] : x i ≤ 61/100)
  have qa : K - 10*τ ≤ q p a := by
    have den := (mid le_rfl ab).2.2
    have prod : x a * (K * (1 - x a)) = x a * 1 := by rw [Kmul]
    refine le_of_mul_le_mul_left ?_ (show 0 < x a*(1-x a) by linarith only [den])
    linarith only [prod,(qfacts h le_rfl ab).1,start_lower h hc,
      mul_le_mul_of_nonneg_right den tpos.le]
  have path : q p a + 20 * pot p U a ≤ q p i + 20 * pot p U i := by
    apply ladder (fun k => q p k + 20 * pot p U k) ai
    intro k ak ki
    have hki := xmono.monotone ki.le
    linarith only [drop_bound h ak (by linarith only [hki,hi] : x k ≤ 61/100)]
  linarith only [qa,path,sub_budget h hc le_rfl ai ib.le,
    show 80*d ≤ τ by norm_num [d,τ]]

private lemma near_upper (h : Input p u v U V W) (hc : W < gridTarget)
    {i : ℕ} (ai : a ≤ i) (iy : i ≤ a+L) : q p i ≤ K + 14*τ := by
  have u0 := xmono.monotone iy
  rw [xshift] at u0
  have hi : x i ≤ 1/2 := by
    linarith only [u0,xa,show τ ≤ 1/100 by norm_num [τ]]
  have ib := before_b (by linarith only [hi] : x i ≤ 61/100)
  have small : p i ≤ x i + 2*τ := by
    linarith only [scalar_cut h hc ai (by linarith only [hi] : x i ≤ 3/5),
      mul_nonneg (xpos i) (h.nonneg i (ib.le.trans bm))]
  have pK : 1 ≤ (K+4*τ)*(1-x i) := by
    have Kn : 0 ≤ K := by linarith only [Kbounds.1]
    linarith only [Kmul,mul_le_mul_of_nonneg_left u0 Kn,
      mul_le_mul_of_nonneg_right hi tpos.le,mul_le_mul_of_nonneg_right Kbounds.2 tpos.le]
  have den := (mid ai ib.le).2.2
  refine le_of_mul_le_mul_left ?_ (show 0 < x i*(1-x i) by linarith only [den])
  linarith only [small, (qfacts h ai ib.le).1, mul_le_mul_of_nonneg_right den tpos.le,
    mul_le_mul_of_nonneg_left pK (xpos i)]

private lemma gain_bound (h : Input p u v U V W) {i : ℕ}
    (yi : a+L ≤ i) (hi : x i ≤ 3/5) :
    τ * (q p (i+1) - q p i) ≤ 4 * (pot p U (i+1) - pot p U i) := by
  have ai : a ≤ i := (Nat.le_add_right a L).trans yi
  have ib := before_b (by linarith only [hi] : x i ≤ 61/100)
  have pm := pot_mono h ai (Nat.le_succ i) ib
  have coeff : τ/4 ≤ x (i+1)*(1-x i) - R (x i) := by
    have yl := xmono.monotone yi
    rw [xshift] at yl
    have l : τ ≤ x i - x a := by linarith only [yl]
    have r : 1/4 ≤ 1-(x i+x a)/2 := by linarith only [hi,xa]
    have gap := mul_le_mul l r (by norm_num : (0:ℝ) ≤ 1/4) (tpos.le.trans l)
    have aw : 0 ≤ x a - (x a)^2/2 - 1/4 := by rw [xa]; norm_num
    have incr := mul_le_mul_of_nonneg_right (xmono.monotone (Nat.le_succ i))
      (by linarith only [hi] : 0 ≤ 1-x i)
    unfold R
    linarith only [gap,aw,incr]
  rcases le_total (q p i) (q p (i+1)) with l | l
  · linarith only [(potential_step h ai ib).2,
      mul_le_mul_of_nonneg_right coeff (sub_nonneg.mpr l),
      mul_nonneg dpos.le (Jpos h (ib.trans_le bm))]
  · linarith only [pm, mul_nonpos_of_nonneg_of_nonpos tpos.le (sub_nonpos.mpr l)]

private lemma ratio_upper (h : Input p u v U V W) (hc : W < gridTarget)
    {i : ℕ} (ai : a ≤ i) (hi : x i ≤ 3/5) : q p i ≤ K + 15*τ := by
  rcases le_total i (a+L) with iy | yi
  · linarith only [near_upper h hc ai iy,tpos]
  have ay : a ≤ a+L := Nat.le_add_right _ _
  have ib := before_b (by linarith only [hi] : x i ≤ 61/100)
  have path : 4 * pot p U (a+L) - τ * q p (a+L) ≤ 4 * pot p U i - τ * q p i := by
    apply ladder (fun k => 4 * pot p U k - τ * q p k) yi
    intro k yk ki
    linarith only [gain_bound h yk ((xmono.monotone ki.le).trans hi)]
  refine le_of_mul_le_mul_left ?_ tpos
  linarith only [path,sub_budget h hc ay yi ib.le,
    mul_le_mul_of_nonneg_left (near_upper h hc ay le_rfl) tpos.le,
    show 16*d ≤ τ^2 by norm_num [d,τ]]

theorem lower (h : Input p u v U V W) : gridTarget - 4*d ≤ W := by
  linarith only [master h,pot_mono h le_rfl ab le_rfl,loss_pos h (ab.trans bm)]

theorem scalar (h : Input p u v U V W) (hc : W < gridTarget) :
    gridTarget - 4*d ≤ W ∧ x a - 2*τ ≤ p a ∧
    ∀ i : ℕ, a ≤ i → x i ≤ 3/5 →
      0 ≤ p i + x i * v i - x i ∧ p i + x i * v i - x i ≤ 2*τ ∧
      |p i - K * x i * (1-x i)| ≤ 20*τ := by
  refine ⟨lower h,start_lower h hc,?_⟩
  intro i ai hi
  have ib := before_b (by linarith only [hi] : x i ≤ 61/100)
  have den := mid ai ib.le
  have low : 0 ≤ x i * (1-x i) := by linarith only [den.2.2]
  have high : x i * (1-x i) ≤ 1 := by linarith only [hi,sq_nonneg (x i)]
  have qeq := (qfacts h ai ib.le).1
  refine ⟨sub_nonneg.mpr (h.del i (ib.le.trans bm)),scalar_cut h hc ai hi,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [qeq,mul_le_mul_of_nonneg_right (ratio_lower h hc ai hi) low,
      mul_le_mul_of_nonneg_right high tpos.le,tpos]
  · linarith only [qeq,mul_le_mul_of_nonneg_right (ratio_upper h hc ai hi) low,
      mul_le_mul_of_nonneg_right high tpos.le,tpos]

end
end SSGrid

open SSGrid

theorem sign_sweep_grid_stability {p u v U V : ℕ → ℝ} {W : ℝ} (h : Input p u v U V W) (hc : W < gridTarget) :
    gridTarget - 4*d ≤ W ∧ x a - 2*τ ≤ p a ∧
    ∀ i : ℕ, a ≤ i → x i ≤ 3/5 →
      0 ≤ p i + x i * v i - x i ∧ p i + x i * v i - x i ≤ 2*τ ∧
      |p i - K * x i * (1-x i)| ≤ 20*τ := by
  exact SSGrid.scalar h hc
