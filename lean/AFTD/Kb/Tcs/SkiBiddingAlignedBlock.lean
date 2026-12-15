import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingExtendPath
import AFTD.Kb.Tcs.SkiBiddingScaledRowLower
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.GameTheoryEconomics.Game
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F

/-!
# ski_bidding_aligned_block

Topic: online_algorithms   Node: 5f3a10fce2b7

Provenance: helper lemma. OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. A step in the aligned construction for the sharp deficit.

For a game with a path reaching X at m, take R at least 16, a positive integer lag L, a positive rise D per lag and a positive cap g on log steps. Under the stated bounds on the reset, the width, the endpoint b=a+R D, the remaining predecessor margin and the history gain throughout [a,b], there is a path reaching b at m+R L.
-/

namespace SkiWin.Game
open Real
noncomputable section
set_option maxHeartbeats 1200000
variable (G : SkiWin.Game)

lemma gain (x : ℝ) (hr : G.r ≠ x) : (G.V x - x)*(G.r-x) = G.F x + G.t^2*(x-G.center)
    := by
  have e : G.A*x - (G.r-x)*(x-G.B) =
      (x-G.center)^2+G.t^2*(x+1-G.center) :=
    SharpSki.identity (by change 0 < G.r; linarith [G.rp]) x
  unfold SkiWin.Game.V SkiWin.Game.F
  rw [sub_mul,add_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hr)]
  linarith only [e]

lemma rough {x : ℝ} (l : 0 ≤ x) (u : x ≤ G.r-1) : x + G.F x/8 ≤ G.V x := by
  have a : 0 ≤ G.F x + 2*G.t*(x-G.center) := by
    unfold SkiWin.Game.F; nlinarith [sq_nonneg (G.t + (x-G.center))]
  have e := G.gain x (by linarith)
  have v := mul_nonneg G.pos.le a
  have w := mul_nonneg (sub_nonneg.mpr G.sm.le) (G.fp x).le
  apply le_of_mul_le_mul_right _ (show 0 < G.r-x by linarith)
  nlinarith only [v,w,e,mul_nonneg (show 0 ≤ 4-(G.r-x) by linarith [G.ru]) (G.fp x).le,G.fp x]

lemma slab {X Y d a : ℝ} {k : ℕ} (l : 0 ≤ X) (u : Y ≤ G.r-1)
    (xy : X ≤ Y) (step : Y ≤ X + d) (small : 1000*d ≤ G.F X)
    (pd : 0 < d) (size : 4 ≤ (k:ℝ)*d) :
    ∃ s x, s 0 = a ∧ G.Piece X Y k s x ∧ (∀ i, i < k → x i = X) := by
  have kp : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at size; norm_num at size)
  let s := fun i : ℕ => a + (i:ℝ)*d
  let x := fun i : ℕ => if i < k then X else Y
  have xx (i) (hi : i < k) : x i = X := if_pos hi
  have bd (i) (hi : i ≤ k) : 0 ≤ x i ∧ x i ≤ G.r-1 := by
    unfold x;split <;> constructor <;> linarith
  have gg := G.rough l (xy.trans u)
  have wa : 0 ≤ G.wall X := by unfold wall;linarith [G.fp X]
  have wb := G.wall_le l (xy.trans u)
  have gain : G.wall X ≤ G.V X := by unfold wall;linarith
  have rise (j) : s (j+1) - s j ≤ d := by unfold s;push_cast;linarith
  have cost (j) : x j ≤ G.wall X-4*d := by unfold wall x;split <;> linarith
  refine ⟨s,x,by simp [s],⟨kp,?_,bd,(xx 0 kp).le,by simp [x],?_,?_,?_,?_⟩,xx⟩
  · intro i j ij _
    unfold s;gcongr
  · intro i j ij jk h
    rw [xx _ (ij.trans_lt jk)] at h ⊢
    apply G.pay_loose l (xy.trans u) _ gain wa wb (rise j) (cost _) pd.le
    rcases h with rfl|h
    · exact le_add_of_nonneg_right (log_nonneg (by linarith))
    exact h.le
  · intro j _ _ z w zl zu h hv
    exact G.pay_loose zl zu h.le hv wa wb (rise j) (cost _) pd.le
  · simp only [s,Nat.cast_zero,zero_mul,add_zero];linarith
  · intro i hi _
    rw [xx _ hi]
    have q : G.F Y ≤ G.F X + 6*d := by
      unfold SkiWin.Game.F
      nlinarith only [mul_nonneg (sub_nonneg.mpr xy)
        (show 0 ≤ 6-(Y+X-2*G.center) by linarith [G.cent.1,G.ru]),step]
    unfold wall; linarith

lemma ramp {X Y d : ℝ} {m k : ℕ} (P : G.Reach m X)
    (l : 0 ≤ X) (u : Y ≤ G.r-1) (xy : X ≤ Y)
    (away : ∀ z, X ≤ z → z ≤ Y → 1000*d ≤ G.F z)
    (pd : 0 < d) (size : 4 ≤ (k:ℝ)*d) :
    G.Reach (m+k*k) Y := by
  suffices ∀ (i : ℕ) (m : ℕ) (x : ℝ), G.Reach m x → X ≤ x → x ≤ Y → Y-x ≤ (i:ℝ)*d →
      G.Reach (m+i*k) Y from this k m X P le_rfl xy (by linarith [G.ru])
  intro i
  induction i with
  | zero =>
    intro m x p _ xu e
    simp at e
    have : x = Y := by linarith
    simpa [this] using p
  | succ i ih =>
    intro m x p xl xu e
    let y := min Y (x+d)
    have yx : x ≤ y := le_min xu (by linarith)
    have yu : y ≤ Y := min_le_left .. 
    have q : G.Reach (m+k) y := by
      apply ski_bidding_extend_path G p
      intro a
      obtain ⟨s,z,h,t,_⟩ := G.slab (a:=a) (l.trans xl) (yu.trans u) yx
        (min_le_right ..) (away _ xl xu) pd size
      exact ⟨s,z,h,t⟩
    have w : Y-y ≤ (i:ℝ)*d := by
      push_cast at e
      unfold y;rcases le_total Y (x+d) with h|h
      · rw [min_eq_left h,sub_self];positivity
      · rw [min_eq_right h];nlinarith
    rw [Nat.succ_mul, Nat.add_comm (i*k), ← Nat.add_assoc]
    exact ih _ y q (xl.trans yx) yu w

lemma terminate {m k : ℕ} {d : ℝ} (P : G.Reach m (G.r-1))
    (pd : 0 < d) (small : 1000*d ≤ G.F (G.r-1)) (size : 4 ≤ (k:ℝ)*d) :
    G.r ≤ ski_bidding_max_radius G.ski (m+k+1) := by
  obtain ⟨s,x,T,e,f⟩ := P
  obtain ⟨u,y,h,Q,w⟩ := G.slab (X:=G.r-1) (Y:=G.r-1) (a:=s m) (by linarith [G.rp]) le_rfl le_rfl
    (by linarith) small pd size
  obtain ⟨S,Z,U,v,z⟩ := G.glue T e f h Q
  apply G.finish U v
  intro i hi b
  obtain ⟨j,hj,hj'⟩ := (z i hi b).2
  rw [w j hj] at hj'
  have bad : u k < u j := by simpa [hit] using hj'
  exact bad.not_ge (Q.mono _ _ hj.le le_rfl)

end
end SkiWin.Game


namespace SkiWin.Game
open Real
noncomputable section
set_option maxHeartbeats 1500000
variable (G : SkiWin.Game)

def levels (L : ℕ) (pl : 0 < L) (x : ℕ → ℝ) (a h : ℝ) (i : ℕ) : ℝ :=
  if hi : i < L then a + i*h else
    have : i-L < i := by omega
    levels L pl x a h (i-L) + log (G.r-x (i-L))
  termination_by i

lemma ladder {L N : ℕ} {x : ℕ → ℝ} {h d a : ℝ}
    (pl : 0 < L) (ln : L ≤ N) (xm : Monotone x)
    (xd : ∀ i, x (i+1) = x i + d)
    (xu : x N ≤ G.r-1) (ds : (N:ℝ)*d ≤ (L:ℝ)*h) (pd : 0 ≤ d)
    (ph : (L:ℝ)*h = log (G.r-x 0)) :
    ∃ s : ℕ → ℝ, s 0 = a ∧ (∀ i, s (i+L) = s i + log (G.r-x i)) ∧
      (∀ i j, i ≤ j → j ≤ N → s i ≤ s j) ∧ (∀ j, j < N → s (j+1)-s j ≤ h) := by
  let S := G.levels L pl x a h
  have recu (i : ℕ) : S (i+L) = S i + log (G.r-x i) := by
    unfold S
    rw [levels];simp [show ¬i+L < L by omega]
  have S0 : S 0 = a := by
    unfold S
    rw [levels];simp [pl]
  have start (i : ℕ) (il : i ≤ L) : S i = a+i*h := by
    rcases il.eq_or_lt with rfl|il
    · have := recu 0
      rw [zero_add,S0] at this
      simpa [ph] using this
    unfold S
    rw [levels];simp [il]
  have bounds (j : ℕ) (hj : j < N) :
      (j:ℝ)*d + (L:ℝ)*(S (j+1)-S j) ≥ L*h ∧ S (j+1)-S j ≤ h := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases l : j < L
      · rw [start (j+1) l,start j l.le]
        push_cast
        constructor
        · nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) pd]
        · linarith
      obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
      rw [add_comm] at e
      subst j
      obtain ⟨ih1,ih2⟩ := ih i (by omega) (by omega)
      have y : 1 ≤ G.r-x (i+1) := by linarith [xm (show i+1 ≤ N by omega)]
      have z : 0 < G.r-x i := by linarith [xm (show i ≤ N by omega)]
      have down := log_le_log (by linarith : 0 < G.r-x (i+1))
        (sub_le_sub_left (xm (Nat.le_succ i)) G.r)
      have err : log (G.r-x i) - log (G.r-x (i+1)) ≤ d := by
        have b : 0 < G.r-x (i+1) := by linarith
        rw [← log_div z.ne' b.ne']
        refine (log_le_sub_one_of_pos (div_pos z b)).trans ?_
        apply sub_le_iff_le_add.mpr
        rw [div_le_iff₀ b]
        nlinarith [xd i,mul_le_mul_of_nonneg_left y pd]
      rw [show i+L+1 = i+1+L by omega,recu,recu]
      push_cast
      constructor
      · nlinarith only [ih1,mul_le_mul_of_nonneg_left err (Nat.cast_nonneg (α:=ℝ) L)]
      · linarith
  refine ⟨S,by simpa using start 0 (Nat.zero_le _),recu,?_,fun i hi => (bounds i hi).2⟩
  intro i j ij jn
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine (ih (by omega)).trans ?_
    have v := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ N by exact_mod_cast (show j ≤ N by omega)) pd
    apply le_of_mul_le_mul_left _ (by exact_mod_cast pl : 0 < (L:ℝ))
    nlinarith only [v,ds,(bounds j jn).1]

lemma pay_aligned {x u v w y g : ℝ} (a : 0 ≤ x) (b : x ≤ G.r-1)
    (h : w ≤ u + log (G.r-x)) (slow : w-v ≤ g)
    (cost : y + G.B*g ≤ G.V x) : G.pay x u v w y := by
  have d : 0 < G.r-x := by linarith
  have hh : 1/(G.r-x) ≤ exp (u-w) := by
    rw [one_div, ← exp_log d, ← exp_neg,exp_le_exp]
    linarith
  have m := mul_le_mul_of_nonneg_left hh (mul_nonneg G.ap.le a)
  have n := mul_le_mul_of_nonneg_left
    (show 1-g ≤ exp (v-w) by linarith [add_one_le_exp (v-w)]) G.bp.le
  unfold SkiWin.Game.V at cost
  unfold pay
  rw [← mul_div_assoc,mul_one] at m
  linarith only [cost,m,n]

end
end SkiWin.Game

set_option maxHeartbeats 1800000

open Real in
theorem ski_bidding_aligned_block (G : SkiWin.Game) {X a b g D : ℝ} {L R m : ℕ}
    (P : G.Reach m X) (pl : 0 < L) (rr : 16 ≤ R)
    (pd : 0 < D) (pg : 0 < g) (pa : 0 ≤ a) (ub : b ≤ G.r-1)
    (first : a + 16*D + 4*g ≤ X) (last : b = a + R*D)
    (extra : b+D ≤ G.r-1) (len : R*D+D ≤ log (G.r-a)) (slow : log (G.r-a) ≤ L*g)
    (rise : 1/4 ≤ log (G.r-b)) (hwall : G.wall b ≤ b+G.B*g)
    (cost : ∀ y, a ≤ y → y ≤ b → y + D + G.B*g ≤ G.V y) :
    G.Reach (m+R*L) b := by
  have lp : 0 < (L:ℝ) := by exact_mod_cast pl
  have rp : 0 < R := by omega
  let N := R*L
  let d := D / L
  let h := log (G.r-a)/L
  let x := fun i : ℕ => a + (i:ℝ)*d
  have Lh : (L:ℝ)*h = log (G.r-a) := mul_div_cancel₀ _ lp.ne'
  have Ld : (L:ℝ)*d = D := mul_div_cancel₀ _ lp.ne'
  have Nd : (N:ℝ)*d = R*D := by unfold N;rw [Nat.cast_mul,mul_assoc,Ld]
  have dp : 0 ≤ d := by unfold d; positivity
  have xm : Monotone x := by intro i j ij;unfold x;gcongr
  have xd (i) : x (i+1) = x i + d := by unfold x;push_cast;ring
  have z0 : x 0 = a := by simp [x]
  have zn : x N = b := by unfold x;rw [Nd,last]
  have rng (j : ℕ) (hj : j ≤ N) : a ≤ x j ∧ x j ≤ b :=
    ⟨z0.symm.le.trans (xm (Nat.zero_le _)),(xm hj).trans zn.le⟩
  have bd (j) (hj : j ≤ N) : 0 ≤ x j ∧ x j ≤ G.r-1 :=
    ⟨pa.trans (rng j hj).1,(rng j hj).2.trans ub⟩
  have drift (i j : ℕ) (ij : j ≤ i+L) : x j ≤ x i + D := by
    refine (xm ij).trans ?_
    unfold x;push_cast;nlinarith only [Ld]
  have hg : h ≤ g := (div_le_iff₀ lp).mpr (by linarith only [slow])
  have ln : L ≤ N := by unfold N;exact Nat.le_mul_of_pos_left _ rp
  apply ski_bidding_extend_path G P
  intro o
  have xex : x (N+L) ≤ G.r-1 := (drift N _ le_rfl).trans (by rw [zn]; exact extra)
  obtain ⟨s,so,e,sm',su'⟩ := G.ladder (a:=o) (h:=h) pl (by omega : L ≤ N+L) xm xd xex
    (by rw [Nat.cast_add,add_mul,Nd,Ld,Lh];exact len) dp (by rw [z0,Lh])
  have sm (i j) (ij : i ≤ j) (jn : j ≤ N) : s i ≤ s j := sm' _ _ ij (by omega)
  have su (j) (jn : j < N) : s (j+1)-s j ≤ h := su' _ (by omega)
  have wide (j) (hj : j ≤ N) (lo : 16*L ≤ j) : s 0+4 ≤ s j := by
    suffices ∀ k : ℕ, k*L ≤ N → s 0 + (k:ℝ)/4 ≤ s (k*L) by
      have t := this 16 (lo.trans hj)
      norm_num at t
      exact t.trans (sm _ _ lo hj)
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,e]
      intro u
      have kn : k*L ≤ N := by omega
      have w := log_le_log (show 0 < G.r-b by linarith)
        (sub_le_sub_left (rng _ kn).2 G.r)
      push_cast
      linarith [ih kn]
  have xl : 0 ≤ X := by linarith
  have xu : X ≤ G.r-1 := by
    obtain ⟨_,_,Q,hx,_⟩ := P
    exact hx ▸ (Q.bounds m le_rfl).2
  refine ⟨s,x,so,⟨Nat.mul_pos rp pl,sm,bd,z0.le.trans (by linarith),zn,?_,?_,
    wide N le_rfl (Nat.mul_le_mul_right L rr),?_⟩⟩
  · intro i j ij jn hit
    have iN : i ≤ N := by omega
    have jl : j+1 ≤ i+L := by
      rcases hit with hj|hj
      · omega
      by_contra! bad
      have w := sm (i+L) j (by omega) (by omega)
      rw [e] at w
      exact hj.not_ge w
    apply G.pay_aligned (bd _ iN).1 (bd _ iN).2 _ ((su j jn).trans hg)
    · have u := cost _ (rng _ iN).1 (rng _ iN).2
      linarith only [drift i (j+1) jl,u]
    exact (sm' _ _ jl (by omega)).trans (e i).le
  · intro j jn small z u zl zu hit gain
    have js : j+1 ≤ 16*L := by
      by_contra! bad
      exact small.not_ge (wide j (by omega) (by omega))
    have w : x (j+1) ≤ a+16*D := by
      refine (xm js).trans ?_
      unfold x;push_cast;nlinarith only [Ld]
    have f := G.fp X
    apply G.pay_loose zl zu hit.le gain (by unfold SkiWin.Game.wall;linarith) (G.wall_le xl xu)
      ((su _ jn).trans hg) _ pg.le
    unfold SkiWin.Game.wall;linarith
  · intro i hi hit
    have il : N ≤ i+L := by
      by_contra! bad
      have w := sm _ _ bad.le le_rfl
      rw [e] at w
      exact hit.not_ge w
    have u := cost _ (rng _ hi.le).1 (rng _ hi.le).2
    linarith only [drift i N il,zn,hwall,u]
