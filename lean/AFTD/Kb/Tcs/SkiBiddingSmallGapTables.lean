import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingBlockCost
import AFTD.Kb.Tcs.SkiBiddingScaledRowLower
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.GameTheoryEconomics.Game
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# ski_bidding_small_gap_tables

Topic: online_algorithms   Node: 0c0d20d0f1b2

Provenance: helper lemma. OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. A step in the aligned construction for the sharp deficit.

For either model and each M above 8π log(2) times the model factor, all sufficiently small positive t and all n with M at most n t cubed admit a spectral maximum at least the limiting radius minus t squared.
-/

namespace SkiWin.Game
open Real Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
open SharpSki

lemma beta0 (s : Bool) : β s 0 = factor s ∧ 1/3 ≤ factor s := by
  cases s <;> norm_num [β,factor,radius,SharpSki.c]

lemma rates {s : Bool} {C : ℝ} (hc : 16*log 2*factor s < C) : Nonempty (Rates s C) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have pf : 0 < factor s := by linarith [(beta0 s).2]
  have pc : 0 < C := lt_trans (by positivity) hc
  have lim : max ((1/8:ℝ)^2) (log 2*factor s/C) < (1/4:ℝ)^2 := by
    rw [max_lt_iff, div_lt_iff₀ pc]
    constructor
    · norm_num
    · linarith
  obtain ⟨δ,d0,lo,hi⟩ := exists_pow_btwn (by decide : (2:ℕ) ≠ 0) lim (by norm_num)
  obtain ⟨dl,ds⟩ := max_lt_iff.mp lo
  have du : δ < 1/4 := (sq_lt_sq₀ d0.le (by norm_num)).mp hi
  let g := δ/factor s
  have gp : 0 < g := div_pos d0 pf
  have gu : g < 1 := (div_lt_iff₀ pf).mpr (by linarith [(beta0 s).2])
  have v : 0 < C*δ - log 2/g := by
    rw [sub_pos,div_lt_iff₀ gp]
    unfold g
    rw [← mul_div_assoc,lt_div_iff₀ pf]
    linarith [(div_lt_iff₀ pc).mp ds]
  obtain ⟨R,hr,h⟩ := ((eventually_ge_atTop (16:ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (10*C/(C*δ-log 2/g))))).exists
  have r0 : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have near : (R:ℝ)*(log 2/g) < C*((R:ℝ)*δ-10) := by
    linarith only [(div_lt_iff₀ v).mp h]
  have speed : 0 < (R:ℝ)*δ-10 := pos_of_mul_pos_right (lt_trans (by positivity) near) pc.le
  exact ⟨⟨R,δ,g,hr,(sq_lt_sq₀ (by norm_num) d0.le).mp dl,du,gp,gu,
    by rw [(beta0 s).1];exact mul_div_cancel₀ δ pf.ne',speed,pc,near⟩⟩

lemma uniform {s : Bool} {C : ℝ} (W : Rates s C) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1/10 ∧
      ∀ (t : ℝ) (pt : 0 < t) (st : t < 1/10), t < σ →
      ∀ X, |X-SharpSki.c s| ≤ σ → (SkiWin.Game.mk s t pt st).cond W X := by
  let c0 := SharpSki.c s
  let z : ℝ × ℝ := (0,c0)
  let r := fun p : ℝ × ℝ => radius s p.1
  let B := fun p : ℝ × ℝ => β s p.1
  let f := fun p : ℝ × ℝ => p.1^2+(p.2-c0)^2
  let a := fun p : ℝ × ℝ => p.2-10*f p
  let b := fun p : ℝ × ℝ => p.2+W.P*f p
  let E := fun p : ℝ × ℝ => 2*W.K*|p.2-c0|+W.K^2*f p
  have rc : ContinuousAt r z := ContinuousAt.comp (f:=Prod.fst) (x:=z) (cr s) continuousAt_fst
  have bc : ContinuousAt B z := ContinuousAt.comp (f:=Prod.fst) (x:=z) (cb s) continuousAt_fst
  have fc : ContinuousAt f z := by unfold f; fun_prop
  have ac : ContinuousAt a z := by unfold a;fun_prop
  have xc : ContinuousAt b z := by unfold b;fun_prop
  have ec : ContinuousAt E z := by unfold E;fun_prop
  have fz : f z = 0 := by simp [f,z]
  have az : a z = c0 := by simp [a,fz,z]
  have bz : b z = c0 := by simp [b,fz,z]
  have ez : E z = 0 := by simp [E,fz,z]
  have rz : r z = c0+2 := by simp [r,radius,c0,z]
  have xa : r z-a z = 2 := by rw [rz,az];ring
  have xb : r z-b z = 2 := by rw [rz,bz];ring
  have bb : B z * W.γ = W.δ := W.eq
  have la : ContinuousAt (fun p => log (r p-a p)) z :=
    (rc.sub ac).log (by change r z-a z ≠ 0;rw [xa];norm_num)
  have lb : ContinuousAt (fun p => log (r p-b p)) z :=
    (rc.sub xc).log (by change r z-b z ≠ 0;rw [xb];norm_num)
  have all : ∀ᶠ p in 𝓝 z,
      0 < a p ∧ b p+W.δ*f p < r p-1 ∧
      W.R*(W.δ*f p)+W.δ*f p < log (r p-a p) ∧ 1/4 < log (r p-b p) ∧
      (1+E p)/100 < B p*W.γ ∧
      (W.δ+B p*W.γ)*(r p-a p) < 1-E p-(|p.2-c0|+W.K*f p) ∧
      W.R*(log (r p-a p)/W.γ+f p)*(1+E p)^2 < C*W.P := by
    refine Filter.Eventually.and (continuousAt_const.eventually_lt ac ?_) ?_
    · rw [az];exact cp _
    refine Filter.Eventually.and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_) ?_
    · rw [bz,fz,rz];linarith
    refine Filter.Eventually.and (ContinuousAt.eventually_lt (by fun_prop) la ?_) ?_
    · rw [fz,xa];linarith [log_two_gt_d9]
    refine Filter.Eventually.and (continuousAt_const.eventually_lt lb ?_) ?_
    · rw [xb];linarith [log_two_gt_d9]
    refine Filter.Eventually.and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_) ?_
    · rw [ez,bb];linarith [W.dl]
    refine Filter.Eventually.and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_) ?_
    · rw [bb,xa,ez,fz,show z.2=c0 from rfl,sub_self,abs_zero];linarith [W.du]
    refine ContinuousAt.eventually_lt (by fun_prop (disch := exact W.gl.ne')) continuousAt_const ?_
    rw [xa,fz,ez];simpa [Rates.P] using W.near
  obtain ⟨d,pd,step⟩ := Metric.eventually_nhds_iff.mp all
  obtain ⟨σ,pσ,sσ⟩ := exists_between (show (0:ℝ) < min d (1/10) by positivity)
  obtain ⟨sd,sh⟩ := lt_min_iff.mp sσ
  refine ⟨σ,pσ,sh,fun t pt _ st X hx => step (y:=(t,X)) ?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  simpa only [z,Real.dist_eq,sub_zero,abs_of_pos pt] using
    And.intro (st.trans sd) (hx.trans_lt sd)

end
end SkiWin.Game



namespace SkiWin.Game
open Real Filter Topology SharpSki
noncomputable section
set_option maxHeartbeats 1800000
variable (G : SkiWin.Game)

lemma cross {C σ : ℝ} {m : ℕ} (W : Rates G.ski C)
    (blocks : ∀ X, |X-G.center| ≤ σ → G.cond W X)
    (P : G.Reach m (G.center-σ)) :
    ∃ (k : ℕ) (Y : ℝ), G.Reach (m+k) Y ∧ G.center+σ ≤ Y ∧
      (k:ℝ)*G.t^3 ≤ C*(π/2) := by
  let l := G.center-σ
  let u := G.center+σ
  let d := W.P*G.t^2
  have pp : 0 < W.P := W.speed
  have pt := G.pos
  have pd : 0 < d := by unfold d;positivity
  have go (i : ℕ) (n : ℕ) (X : ℝ) (Q : G.Reach n X) (left : l ≤ X) (dist : u-X ≤ i*d) :
      ∃ (k : ℕ) (Y : ℝ), G.Reach (n+k) Y ∧ u ≤ Y ∧
        (k:ℝ)*G.t^3 ≤ C*(G.pot Y-G.pot X) := by
    induction i generalizing n X with
    | zero =>
      simp at dist
      exact ⟨0,X,by simpa,by linarith,by simp⟩
    | succ i ih =>
      rcases le_or_gt u X with done|more
      · exact ⟨0,X,by simpa,done,by simp⟩
      have ok : |X-G.center| ≤ σ := by
        unfold l at left;unfold u at more
        rw [abs_le];constructor <;> linarith
      obtain ⟨k,K,h⟩ := ski_bidding_block_cost G W Q (blocks X ok)
      have d0 : d ≤ W.P*G.F X := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sq_nonneg _)) pp.le
      push_cast at dist
      obtain ⟨j,Y,R,ry,hj⟩ := ih _ _ K (by linarith) (by linarith)
      refine ⟨k+j,Y,by rwa [← Nat.add_assoc],ry,?_⟩
      push_cast;linarith only [h,hj]
  obtain ⟨i,hi⟩ := exists_nat_gt ((u-l)/d)
  obtain ⟨k,Y,q,hy,hk⟩ := go i _ _ P le_rfl ((div_lt_iff₀ pd).mp hi).le
  exact ⟨k,Y,q,hy,hk.trans (mul_le_mul_of_nonneg_left (Jbound _ _) W.pc.le)⟩

lemma build {C σ d : ℝ} {k n : ℕ} (W : Rates G.ski C)
    (ps : 0 < σ) (sm : σ < 1/10) (blocks : ∀ X, |X-G.center| ≤ σ → G.cond W X)
    (pd : 0 < d) (sd : 1000*d ≤ σ^2) (large : 4 ≤ (k:ℝ)*d)
    (size : C*(π/2) + ((2*k*k+k+1:ℕ):ℝ)*G.t^3 ≤ n*G.t^3) :
    G.r ≤ ski_bidding_max_radius G.ski n := by
  have lo : 0 ≤ G.center-σ := by linarith [G.cent.1]
  have hi : G.center+σ ≤ G.r-1 := by nlinarith [G.pos,G.sm,G.rad]
  have inlet (x : ℝ) (_ : 0 ≤ x) (h : x ≤ G.center-σ) : 1000*d ≤ G.F x := by
    unfold SkiWin.Game.F
    nlinarith [sq_nonneg G.t]
  have outlet (x : ℝ) (h : G.center+σ ≤ x) : 1000*d ≤ G.F x := by
    unfold SkiWin.Game.F
    nlinarith [sq_nonneg G.t]
  have first := G.ramp G.init le_rfl (show G.center-σ ≤ G.r-1 by linarith)
    lo inlet pd large
  obtain ⟨j,Y,q,hy,hj⟩ := G.cross W blocks first
  have yr : Y ≤ G.r-1 := by
    obtain ⟨s,x,T,e,_⟩ := q
    rw [← e];exact (T.bounds _ le_rfl).2
  have last := G.ramp q (by linarith) le_rfl yr
    (fun z l _ => outlet z (hy.trans l)) pd large
  have n0 : j + (2*k*k+k+1) ≤ n := by
    have pt := G.pos
    have : ((j+(2*k*k+k+1):ℕ):ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ (pow_pos pt 3)
      rw [Nat.cast_add];linarith only [size,hj]
    exact_mod_cast this
  let N := 0+k*k+j+k*k
  have kn : k ≤ n-(N+1) := by
    rw [show 2*k*k = k*k+k*k by ring] at n0
    unfold N;omega
  have kl : 4 ≤ ((n-(N+1):ℕ):ℝ)*d :=
    large.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast kn) pd.le)
  have e : N+(n-(N+1))+1 = n := by
    rw [show 2*k*k = k*k+k*k by ring] at n0
    unfold N;omega
  have fin := G.terminate last pd (outlet _ hi) kl
  exact e ▸ (show G.r ≤ ski_bidding_max_radius G.ski (N+(n-(N+1))+1) from fin)

end
end SkiWin.Game

open Real Filter Topology SharpSki SkiWin.Game in
theorem ski_bidding_small_gap_tables (s : Bool) {M : ℝ} (hm : 8*π*log 2*factor s < M) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℕ, M ≤ n*t^3 → radius s t ≤ ski_bidding_max_radius s n := by
  obtain ⟨C,hc,cm⟩ := exists_between
    (show 16*log 2*factor s < M/(π/2) by
      rw [lt_div_iff₀ (by positivity)];linarith only [hm])
  obtain ⟨W⟩ := rates hc
  obtain ⟨σ,pσ,sσ,u⟩ := uniform W
  let d := σ^2/1000
  have pd : 0 < d := by unfold d;positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (4/d)
  have l : 4 ≤ (k:ℝ)*d := ((div_lt_iff₀ pd).mp hk).le
  have e : ∀ᶠ t in 𝓝 (0:ℝ), C*(π/2)+((2*k*k+k+1:ℕ):ℝ)*t^3 < M := by
    apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    simpa using (lt_div_iff₀ (by positivity : 0 < π/2)).mp cm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pσ),
    mem_nhdsWithin_of_mem_nhds e] with t pt ht h
  change 0 < t at pt
  change t < σ at ht
  intro n hn
  exact (SkiWin.Game.mk s t pt (ht.trans sσ)).build W pσ sσ (u t pt _ ht)
    pd (by unfold d;linarith) l (h.le.trans hn)
