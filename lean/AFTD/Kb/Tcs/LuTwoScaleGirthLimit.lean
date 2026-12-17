import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthSmoothParts
import AFTD.Kb.Tcs.LuGirthNormOneDivisors
import AFTD.Kb.Tcs.LuTraceProductPrimePowers
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuTransferCycleBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphEgirthLowerBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# lu_two_scale_girth_limit

Topic: graphs   Node: 99bbafb81999

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2611.32201 on lifting and arXiv:2611.16470 on exact lengths. Experiments 65098, 65100, 65106 and 65107. Reuses the periodic multipliers of lu_girth_reflected_powers.

Fix a finite field of characteristic p. If an integer b>1 prime to p admits arbitrarily long finite runs of pure words of lengths m, mb, …, mb^h with the seed m allowed to depend on h, the girth of the Lambda graph divided by k tends to one as k grows.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
namespace LUGap
open Real Filter LUSplice

lemma block {p b : ℕ} (hp : Nat.Prime p) (hb : 1< b) (hc : ¬ p ∣ b)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ i j : ℕ, 0 < (i:ℝ)*log b ∧ 0 < (j:ℝ)*log p ∧
      (i:ℝ)*log b ≠ (j:ℝ)*log p ∧ |(i:ℝ)*log b-(j:ℝ)*log p|<δ := by
  have lb : 0 < log b := log_pos (by exact_mod_cast hb)
  have lp : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  let t := min δ (log b)
  have ht : 0< t := lt_min hd lb
  obtain ⟨n,hn⟩ := exists_nat_gt (log p / t)
  have hn' : 0 < n := by exact_mod_cast (div_pos lp ht).trans hn
  obtain ⟨j,i,hi,_,h⟩ := Real.exists_int_int_abs_mul_sub_le (log b/log p) hn'
  have e : |(i:ℝ)*log b - (j:ℝ)*log p| < t := by
    have hg : (1/((n:ℝ)+1))*log p< t := by
      rw [one_div,inv_mul_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀ ht).mp (hn.trans (lt_add_one _))
    have hh := (mul_le_mul_of_nonneg_right h lp.le).trans_lt hg
    nth_rw 2 [←abs_of_pos lp] at hh
    rw [←abs_mul] at hh
    rwa [sub_mul,mul_assoc,div_mul_cancel₀ _ lp.ne'] at hh
  have hi' : (1:ℝ)≤ i := by exact_mod_cast (show (1:ℤ)≤ i by omega)
  have hj : 0 < j := by
    have h' := (abs_lt.mp (e.trans_le (min_le_right _ _))).2
    have l : 0 < (j:ℝ)*log p := by nlinarith [mul_le_mul_of_nonneg_right hi' lb.le]
    exact_mod_cast (pos_of_mul_pos_left l lp.le)
  have ei : 0 < i.toNat := by omega
  have ej : 0 < j.toNat := by omega
  refine ⟨i.toNat,j.toNat,by positivity,by positivity,?_,?_⟩
  · intro eq
    rw [←Real.log_pow,←Real.log_pow] at eq
    have hpp : 0< p := hp.pos
    have same := (Real.log_injOn_pos (by positivity : 0<(b:ℝ)^i.toNat)
      (by positivity : 0<(p:ℝ)^j.toNat) eq)
    have same' : b^i.toNat=p^j.toNat := by exact_mod_cast same
    apply hc
    exact hp.dvd_of_dvd_pow (same'.symm ▸ dvd_pow_self p ej.ne' : p ∣ b^i.toNat)
  · have ci : (i.toNat:ℝ) = (i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi.le
    have cj : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj.le
    rw [ci,cj]
    exact e.trans_le (min_le_left _ _)

lemma lattice {A B : ℝ} (ha : 0< A) (ab : A< B) :
    ∃ M : ℝ, ∀ x ≥ M, ∃ i j : ℕ,
      x ≤ (i:ℝ)*A+(j:ℝ)*B ∧ (i:ℝ)*A+(j:ℝ)*B < x+(B-A) := by
  have g := sub_pos.mpr ab
  obtain ⟨n,hn⟩ := exists_nat_gt (A/(B-A))
  refine ⟨n*A,?_⟩
  intro x hx
  let m := ⌊x/A⌋₊
  have ge : n≤ m := Nat.le_floor ((le_div_iff₀ ha).mpr hx)
  have lo : (m:ℝ)*A ≤ x := (le_div_iff₀ ha).mp (Nat.floor_le (by
    exact div_nonneg ((by positivity : 0≤(n:ℝ)*A).trans hx) ha.le))
  have up : x < (m:ℝ)*A+A := by
    simpa only [add_mul,one_mul] using (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (x/A))
  have far : A < (m:ℝ)*(B-A) :=
    (div_lt_iff₀ g).mp (hn.trans_le (by exact_mod_cast ge))
  let j := ⌈(x-m*A)/(B-A)⌉₊
  have jm : j≤ m := Nat.ceil_le.mpr ((div_le_iff₀ g).mpr (by linarith))
  have l : x-m*A ≤ j*(B-A) := (div_le_iff₀ g).mp (Nat.le_ceil _)
  have u : (j:ℝ)*(B-A)< x-m*A+(B-A) := by
    have b := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr lo) g.le)) g
    rwa [add_mul,one_mul,div_mul_cancel₀ _ g.ne'] at b
  refine ⟨m-j,j,?_⟩
  rw [Nat.cast_sub jm]
  constructor <;> linarith

lemma smooth {p b : ℕ} (hp : Nat.Prime p) (hb : 1< b) (hc : ¬ p ∣ b)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℝ, ∀ x ≥ M, ∃ i j : ℕ, x ≤ log ((b:ℝ)^i*p^j) ∧ log ((b:ℝ)^i*p^j)< x+δ := by
  have hpp : 0< p := hp.pos
  obtain ⟨a,c,ha,hc',ne,less⟩ := block hp hb hc hd
  rcases lt_or_gt_of_ne ne with le|gt
  · obtain ⟨M,hM⟩ := lattice ha le
    refine ⟨M,fun x hx => ?_⟩
    obtain ⟨i,j,l,u⟩ := hM x hx
    refine ⟨i*a,j*c,?_⟩
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc (j:ℝ)]
    exact ⟨l,u.trans (add_lt_add_right (by linarith [(abs_lt.mp less).1]) _)⟩
  obtain ⟨M,hM⟩ := lattice hc' gt
  refine ⟨M,fun x hx => ?_⟩
  obtain ⟨j,i,l,u⟩ := hM x hx
  refine ⟨i*a,j*c,?_⟩
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc (j:ℝ),add_comm]
  exact ⟨l,u.trans (add_lt_add_right (abs_lt.mp less).2 _)⟩

lemma project (F : Type) [Field F] {k n : ℕ} (hk : 2≤ k) (hn : k+4≤2*n)
    (high : (lazebnik_ustimenko_lambda_graph F (2*n-4)).girth=2*n) :
    k+4≤(lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth≤2*n := by
  have hna : ¬ (lazebnik_ustimenko_lambda_graph F (2*n-4)).IsAcyclic := by
    rw [←SimpleGraph.girth_eq_zero,high];omega
  obtain ⟨v,w,hw,e⟩ := SimpleGraph.exists_girth_eq_length.mpr hna
  obtain ⟨l,len,hz,he⟩ := LUFrac.identity_of_cycle (by omega : 2≤2*n-4)
    (by omega : 2*n-4+4=2*n) w hw
  have ll : l.length=2*n := by omega
  have h := lu_transfer_cycle_bound F k n hk hn l (by intro q; simp [q] at ll;omega) hz he
  rw [ll] at h
  have low := lazebnik_ustimenko_lambda_graph_egirth_lower_bound F k hk
  have below : ((k+4:ℕ):ℕ∞) ≤ (lazebnik_ustimenko_lambda_graph F k).egirth :=
    le_trans (by split <;> norm_cast <;> omega) low
  have nt := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  exact ⟨by simpa only [SimpleGraph.girth,ENat.toNat_natCast] using ENat.toNat_le_toNat below nt,
         by simpa [SimpleGraph.girth] using ENat.toNat_le_toNat h (ENat.natCast_ne_top _)⟩

end LUGap

open Filter LUSplice in
theorem lu_two_scale_girth_limit (F : Type) [Field F] [Finite F]
    (p b : ℕ) [Fact p.Prime] [CharP F p] (hb : 1< b) (hc : ¬ p ∣ b)
    (hs : ∀ h : ℕ, ∃ m : ℕ, 0< m ∧ ∀ i : ℕ, i≤ h →
      ∃ w : List F, w.length=m*b^i ∧ LUJac.Valid w) :
    Tendsto (fun k : ℕ => ((lazebnik_ustimenko_lambda_graph F k).girth:ℝ)/k)
      atTop (nhds 1) := by
  have pp : Nat.Prime p := Fact.out
  have hp := pp.pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c := 1+ε/2
  have cg : 1< c := by unfold c;linarith
  obtain ⟨M,mesh⟩ := LUGap.smooth pp hb hc (Real.log_pos cg)
  have lp : 0< Real.log p := Real.log_pos (by exact_mod_cast pp.one_lt)
  have lb : 0< Real.log b := Real.log_pos (by exact_mod_cast hb)
  obtain ⟨h,hh⟩ := exists_nat_gt ((M + Real.log p + Real.log c) / Real.log b)
  obtain ⟨m,hm,ladder⟩ := hs h
  let B := M+Real.log m
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2*Real.exp B) (8*c/ε))
  refine ⟨N+2,fun k hk => ?_⟩
  have kp : (0:ℝ)< k := by exact_mod_cast (by omega : 0< k)
  have top : max (2*Real.exp B) (8*c/ε)< k :=
    hN.trans_le (by exact_mod_cast (by omega : N≤ k))
  have lo := (max_lt_iff.mp top).1
  have bound := (div_lt_iff₀ hε).mp (max_lt_iff.mp top).2
  let x := ((k:ℝ)+4)/2
  have hx : 0< x := by unfold x;positivity
  have start : B≤ Real.log x :=
    ((Real.lt_log_iff_exp_lt hx).mpr (by unfold x;linarith)).le
  let t := ⌊(Real.log x - B) / Real.log p⌋₊
  have tlo : (t:ℝ)*Real.log p ≤ Real.log x - B :=
    (le_div_iff₀ lp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr start) lp.le))
  have thi : Real.log x - B < ((t:ℝ)+1)*Real.log p :=
    (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one _)
  unfold B at tlo thi
  let y := Real.log x - Real.log m - t*Real.log p
  obtain ⟨i,j,u,v⟩ := mesh y (by unfold y;linarith)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at u v
  unfold y at u v
  have ih : i≤ h := by
    have l : (M + Real.log p + Real.log c) < h*Real.log b := (div_lt_iff₀ lb).mp hh
    have g : (i:ℝ)< h := by
      apply lt_of_mul_lt_mul_right _ lb.le
      linarith [show 0≤(j:ℝ)*Real.log p by positivity]
    exact_mod_cast g.le
  let n := m*b^i*p^(j+t)
  have hn : x≤(n:ℝ) ∧ (n:ℝ)< c*x := by
    dsimp [n];push_cast
    refine ⟨(Real.log_le_log_iff hx (by positivity)).mp ?_,
      (Real.log_lt_log_iff (by positivity) (mul_pos (by linarith : 0< c) hx)).mp ?_⟩
    all_goals
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_pow,Nat.cast_add]
    · linarith
    rw [Real.log_mul (by linarith) hx.ne']
    linarith
  have ample : k+4 ≤ 2*n := by
    have t : (k:ℝ)+4 ≤ 2*n := by unfold x at hn; linarith
    exact_mod_cast t
  obtain ⟨w,len,hw⟩ := ladder i ih
  have l : (List.replicate (p^(j+t)) w).flatten.length=n := by
    rw [(LUWalk.replicate_info w hw.1 _).1,len]
  have big := LUTorus.graph_of_valid _ (LUTorus.repeat_valid w hw p (j+t)) (2*n-4)
    (by omega) (Or.inl (by rw [l];omega))
  rw [l] at big
  obtain ⟨h₁,h₂⟩ := LUGap.project F (by omega : 2≤ k) ample big
  let g := (lazebnik_ustimenko_lambda_graph F k).girth
  have a : (k:ℝ)+4 ≤ g := by exact_mod_cast h₁
  have z : (g:ℝ)≤2*n := by exact_mod_cast h₂
  rw [Real.dist_eq]
  change |(g:ℝ)/k-1|<ε
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ kp).mpr (by linarith))),
    sub_lt_iff_lt_add,div_lt_iff₀ kp]
  unfold x c at hn
  unfold c at bound
  nlinarith [hn.2]
