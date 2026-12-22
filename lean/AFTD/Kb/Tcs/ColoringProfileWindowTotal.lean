import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfilePlaneBundle
import AFTD.Kb.Tcs.ColoringProfileDenseCover
import AFTD.Kb.Tcs.ColoringProfileDenseGrid
import AFTD.Kb.Tcs.ColoringProfileDenseCheck
import AFTD.Kb.Tcs.ColoringProfileDenseGap
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.Tcs.ColoringProfileDenseMid
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.G

/-!
# coloring_profile_window_total

Topic: information   Node: f2a8126c33a8

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

On a band of row counts at least 23, a rational radius table, a power bound and two verified interval chains imply the factor test for every allowed c and 1.387<M≤tcz under the core tests.
-/

set_option maxHeartbeats 3000000
namespace ColoringWindow
open ColoringDense

def upper (E : ℚ) (b : Band) (m : ℚ) : ℚ :=
  E*(1-(m-1)/((b.J:ℚ)-1))^(b.J-1)

def stripOK (E : ℚ) (b : Band) (c : Cell) : Prop :=
  4/3 ≤ c.m ∧ c.m ≤ c.n ∧ c.n < b.l ∧ c.eb ≤ c.ea ∧
  upper E b c.m ≤ c.ea ∧ upper E b c.n ≤ c.eb ∧
  check b.h b.r (1/b.N) c.n b.l 1 (b.J/2) ((1-b.r)/b.J)
    ⟨c.m,c.n⟩ ⟨b.l-c.m,b.l-c.n⟩ ⟨(1-b.p)*c.ea,(1-b.p)*c.eb⟩
    ⟨c.ea*(1-c.m/b.J),c.eb*(1-c.n/b.J)⟩ c.w
instance (E : ℚ) (b : Band) (c : Cell) : Decidable (stripOK E b c) := by unfold stripOK; infer_instance

lemma estimate {t : ℕ} {E : ℚ} {R M Q x : ℝ} {b : Band} {c : Cell}
    (hE : 0 ≤ (E:ℝ))
    (he : 1 ≤ (E:ℝ)*t*((1-R)*t/((t:ℝ)-1))^(t-1))
    (hb : Bound t R b) (hm : 4/3 ≤ M) (hm' : M ≤ t*R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hM : mix ⟨c.m,c.n⟩ x = M)
    (hQ : Q = (1-R)*t/(t-M)) (hc : stripOK E b c) :
    (Q^t)⁻¹*Q/t ≤ mix ⟨c.ea,c.eb⟩ x := by
  have ht := hb.hn.trans hb.hnt
  have ht' : (23:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have htj : (t:ℝ) ≤ b.J := by exact_mod_cast hb.htj
  have hj : 0 < (b.J:ℝ)-1 := by linarith
  have hm7 := hm'.trans (hb.hhi.trans hb.hh)
  have hr := hb.hrr.trans hb.hr
  have hr1 : R < 1 := by linarith
  have hq : 0 < Q := by rw [hQ]; exact div_pos (mul_pos (sub_pos.mpr hr1) ht0) (by linarith)
  have h1 : 1 ≤ (E:ℝ)*(1-(M-1)/((t:ℝ)-1))^(t-1) * (t*Q^(t-1)) := by
    have ht1 : 0 < (t:ℝ)-1 := by linarith
    have htm : 0 < (t:ℝ)-M := by linarith
    have hh : (1-R)*t/((t:ℝ)-1)=(1-(M-1)/((t:ℝ)-1))*Q := by
      rw [hQ]
      field_simp
      ring
    rw [hh,mul_pow] at he
    linarith only [he]
  have h2 := coloring_profile_dense_grid ht hb.htj (by linarith : 1 ≤ M) hm7
  have hm0 : 0 ≤ 1-(c.m-1 : ℝ)/(b.J-1) := by
    rw [sub_nonneg,div_le_iff₀ hj]
    have hmn := (Rat.cast_le (K:=ℝ)).mpr hc.2.1
    have := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.1
    linarith [hb.hlo,hb.hhi,hb.hh]
  have hn0 : 0 ≤ 1-(c.n-1 : ℝ)/(b.J-1) := by
    rw [sub_nonneg,div_le_iff₀ hj]
    have := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.1
    linarith [hb.hlo,hb.hhi,hb.hh]
  have hl := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.2.1
  have hu := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.2.2.1
  unfold upper at hl hu
  push_cast at hl hu
  have h3 := blend_power (n:=b.J-1) hx hx' hm0 hn0 le_rfl le_rfl
  have hmx : (1-x)*(1-(c.m-1 : ℝ)/(b.J-1))+x*(1-(c.n-1 : ℝ)/(b.J-1)) =
      1-(M-1)/((b.J:ℝ)-1) := by rw [← hM]; simp only [mix]; ring
  rw [hmx] at h3
  have h4 : (E:ℝ)*(1-(M-1)/((t:ℝ)-1))^(t-1) ≤ mix ⟨c.ea,c.eb⟩ x := by
    simp only [mix]
    linarith only [mul_le_mul_of_nonneg_left (h2.trans h3) hE,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx'),
      mul_le_mul_of_nonneg_left hu hx]
  have heq : (Q^t)⁻¹*Q/t*(t*Q^(t-1)) = 1 := by
    rw [show Q^t=Q^(t-1)*Q by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]]
    field_simp
  apply le_of_mul_le_mul_right _ (show 0 < t*Q^(t-1) by positivity)
  rw [heq]
  exact h1.trans (mul_le_mul_of_nonneg_right h4 (by positivity))

end ColoringWindow

set_option maxHeartbeats 3000000
open ColoringDense ColoringWindow

theorem coloring_profile_window_mid {t : ℕ} {E : ℚ} {R M : ℝ} {b : Band} {c : Cell}
    (hE : 0 ≤ (E:ℝ))
    (he : 1 ≤ (E:ℝ)*t*((1-R)*t/((t:ℝ)-1))^(t-1))
    (hb : Bound t R b) (hc : stripOK E b c)
    (hmin : (c.m:ℝ) ≤ M) (hmax : M ≤ c.n) :
    coloring_profile_factor_limit t R M := by
  have ht := hb.hn.trans hb.hnt
  have ht' : (23:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have htj : (t:ℝ) ≤ b.J := by exact_mod_cast hb.htj
  have hj : 0 < (b.J:ℝ) := ht0.trans_le htj
  have hn : (23:ℝ) ≤ b.N := by exact_mod_cast hb.hn
  have hn0 : 0 < (b.N:ℝ) := by linarith
  have hm1 := (Rat.cast_le (K:=ℝ)).mpr hc.1
  push_cast at hm1
  have hm := hm1.trans hmin
  have hnl := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.1
  have hm' := (hmax.trans hnl.le).trans hb.hlo
  have hn7 := hnl.le.trans (hb.hlo.trans (hb.hhi.trans hb.hh))
  have hr := hb.hrr.trans hb.hr
  have hrr : (b.r:ℝ) < 1 := by linarith [hb.hr]
  have hR : 0 < R := hb.hp.trans_le hb.hpr
  have hs : 0 < 1-R := by linarith
  have hsp : 0 ≤ 1-(b.p:ℝ) := by linarith [hb.hpr]
  have htm : 0 < (t:ℝ)-M := by linarith [mul_pos ht0 hs]
  obtain ⟨x,hx,hx',hM⟩ := coordinate hmin hmax
  let Q := (1-R)*t/(t-M)
  let D := (Q^t)⁻¹
  have hQ := div_pos (mul_pos hs ht0) htm
  have hQe : Q*(t-M) = t-t*R := by unfold Q; rw [div_mul_cancel₀ _ htm.ne']; ring
  have heq := scaled (D:=D) ht0 hQ hQe
  have hpow := ColoringWindow.estimate hE he hb hm hm' hx hx' hM (show Q=_ from rfl) hc
  have hpow' : 0 < D*Q/(t:ℝ) := by unfold D Q; positivity
  have hpc : (1-R)/t*D ≤ (1-x)*(c.ea:ℝ)*(1-(c.m:ℝ)/b.J)+x*(c.eb:ℝ)*(1-(c.n:ℝ)/b.J) := by
    rw [heq]
    have hle := one_div_le_one_div_of_le ht0 htj
    have hmu : 1-M/t ≤ 1-M/b.J := by
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_left (by linarith) ht0 htj
    refine (mul_le_mul hpow hmu (sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith)))
      (hpow'.le.trans hpow)).trans ?_
    have hdiff := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.1
    rw [← hM]
    simp only [mix]
    have hcor := mul_nonneg (mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx'))
      (sub_nonneg.mpr hdiff)) (sub_nonneg.mpr (hmin.trans hmax))
    apply le_of_mul_le_mul_right _ hj
    field_simp
    linarith only [hcor]
  refine coloring_profile_dense_check ht hm' hx hx' ?_ hc.2.2.2.2.2.2
  dsimp only
  rw [hM]
  push_cast
  refine ⟨ht0,hR,hb.hhi,hb.hrr,hrr,?_,hm,le_rfl,hmax,?_,?_,?_,Or.inl rfl,?_,?_⟩
  · exact one_div_le_one_div_of_le hn0 (by exact_mod_cast hb.hnt)
  · rw [one_div,inv_mul_le_iff₀ hn0]
    linarith
  · linarith [hb.hr]
  · linarith
  · have h0 : D*Q/t*(1-R) ≤ mix ⟨c.ea,c.eb⟩ x*(1-(b.p:ℝ)) :=
      mul_le_mul hpow (sub_le_sub_left hb.hpr _) hs.le (hpow'.le.trans hpow)
    change D*(1-R)*Q/t ≤ _
    simp only [mix,Rat.cast_mul,Rat.cast_sub,Rat.cast_one] at h0 ⊢
    rw [show D*(1-R)*Q/t=D*Q/t*(1-R) by ring]
    linarith only [h0]
  intro v B hv hvm hB heB L g f k hL hg hf hk h
  have hw : (1-(b.r:ℝ))/b.J ≤ (1-R)/t := div_le_div₀
    hs.le (sub_le_sub_left hb.hrr _) ht0 htj
  have h1 := midprice ht0 hB hL hg hf hk (hmax.trans_lt hnl) hb.hlo hvm heB hpc hw
  simp only [mix,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_natCast,Rat.cast_div] at h
  have h2 : (1-x)*((b.l:ℝ)-c.m)+x*((b.l:ℝ)-c.n) = b.l-M := by
    rw [← hM]; simp only [mix]; ring
  rw [h2] at h
  refine (h1 (by linarith only [h])).trans ?_
  rw [one_mul]
  gcongr

set_option maxHeartbeats 3000000
namespace ColoringWindow
open ColoringDense

def radius (b : Band) (E : ℚ) (t : ℕ) (R X : ℚ) : Prop :=
  fits t R X ∧ b.l ≤ t*R ∧ t*R ≤ b.h ∧ b.p ≤ R ∧ R ≤ b.r ∧
    1 ≤ E*t*((1-R)*t/((t:ℚ)-1))^(t-1)
instance (b : Band) (E : ℚ) (t : ℕ) (R X : ℚ) : Decidable (radius b E t R X) := by
  unfold radius; infer_instance

def scan (b : Band) (E : ℚ) (i : ℕ) : List (ℚ × ℚ) → Bool
  | [] => decide (b.J < i)
  | (R,X)::ps => decide (radius b E i R X) && scan b E (i+1) ps

lemma locate {b : Band} {E : ℚ} {t i : ℕ} {ps : List (ℚ × ℚ)}
    (ht : i ≤ t) (ht' : t ≤ b.J) (h : scan b E i ps = true) :
    ∃ R X, radius b E t R X := by
  induction ps generalizing i with
  | nil => simp [scan] at h; omega
  | cons p ps ih =>
    obtain ⟨R,X⟩ := p
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases ht.eq_or_lt with he|he
    · subst i; exact ⟨_,_,h.1⟩
    exact ih he h.2

def total (b : Band) (E : ℚ) (ps : List (ℚ × ℚ)) (s : ℚ) (m k : List Cell) : Prop :=
  23 ≤ b.N ∧ 3 ≤ b.l ∧ b.h ≤ 7 ∧ 0 < b.p ∧ b.r ≤ 1/4 ∧ 0 ≤ E ∧
  scan b E b.N ps = true ∧
  chain (fun u => decide (stripOK E b u)) (1387/1000) s m = true ∧
  chain (fun u => decide (gap b u)) 0 (b.h-s) k = true
instance (b : Band) (E : ℚ) (ps : List (ℚ × ℚ)) (s : ℚ) (m k : List Cell) :
    Decidable (total b E ps s m k) := by unfold total; infer_instance
end ColoringWindow
open ColoringDense

theorem coloring_profile_window_total {t c : ℕ} {b : Band} {E s : ℚ}
    {ps : List (ℚ × ℚ)} {m k : List Cell} {z M : ℝ}
    (h : ColoringWindow.total b E ps s m k) (hnt : b.N ≤ t) (htj : t ≤ b.J)
    (hc : ColoringWindow.allowed t c) (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t)
    (hm : 1387/1000 < M) (hm' : M ≤ t*(c*z)) :
    coloring_profile_factor_test t c z M := by
  obtain ⟨hn,hl,hh,hp,hr,hE,hg,hmid,hgap⟩ := h
  obtain ⟨R,X,hfit,hlo,hhi,hpr,hrr,hscale⟩ := ColoringWindow.locate hnt htj hg
  have hr' := coloring_profile_calibrated (show 4 ≤ t by omega) hc hfit hz hcz hcore
  have hb : Bound t R b :=
    ⟨hn,hnt,htj,by exact_mod_cast hl,by exact_mod_cast hlo,by exact_mod_cast hhi,
      by exact_mod_cast hh,by exact_mod_cast hp,by exact_mod_cast hpr,by exact_mod_cast hrr,
      by simpa using (Rat.cast_le (K:=ℝ)).mpr hr⟩
  have hM := hm'.trans (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _))
  refine coloring_profile_factor_of_limit hz hr' (by exact_mod_cast hfit.2.1) ?_
  rcases le_or_gt M (s:ℝ) with h1|h1
  · obtain ⟨u,hu,hmin,hmax⟩ := chain_member hmid (by push_cast; exact hm.le) h1
    refine coloring_profile_window_mid (E:=E) (by exact_mod_cast hE) ?_ hb
      (of_decide_eq_true hu) hmin hmax
    simpa using (Rat.cast_le (K:=ℝ)).mpr hscale
  obtain ⟨u,hu,hmin,hmax⟩ := chain_member hgap
    (show ((0:ℚ):ℝ) ≤ t*(R:ℝ)-M by push_cast; linarith)
    (by push_cast; linarith only [hb.hhi,h1])
  exact coloring_profile_dense_gap hb (of_decide_eq_true hu) hmin hmax
