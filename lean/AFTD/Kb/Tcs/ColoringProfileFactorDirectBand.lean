import AFTD.Prelude

/-!
# coloring_profile_factor_direct_band

Topic: information   Node: e183d6fbb36f

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Let 4≤N≤t≤U, p>0, tp^(t−1)=1, tR=t(1−p)+p+1/10000 and 51/50≤M≤23/20. Under the displayed rational bounds at N and U, the load and derivative bounds of the direct test hold with the supplied k, and p≥3/5, R<1 and 2≤tR≤7.
-/

namespace ColoringFactor

lemma grid_power {n m : ℕ} (hn : 0 < n) (hm : n ≤ m)
    {a : ℝ} (ha : a ≤ n) :
    ((n : ℝ)+1)*(1-a/n)^n ≤ ((m : ℝ)+1)*(1-a/m)^m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := hn'.trans_le hm'
  have h0 : 0 ≤ 1-a/n := sub_nonneg.mpr ((div_le_one hn').mpr ha)
  have h1 : 0 ≤ 1-a/m := sub_nonneg.mpr ((div_le_one hm0).mpr (ha.trans hm'))
  have hh := one_add_mul_self_le_rpow_one_add (show -1 ≤ -(a/m) by linarith)
    ((one_le_div hn').mpr hm')
  rw [show 1+((m : ℝ)/n) * -(a/m) = 1-a/n by field_simp; ring,← sub_eq_add_neg] at hh
  have hpow := pow_le_pow_left₀ h0 hh n
  rw [← Real.rpow_mul_natCast h1,div_mul_cancel₀ _ hn'.ne',Real.rpow_natCast] at hpow
  exact mul_le_mul (by linarith) hpow (pow_nonneg h0 _) (by positivity)

lemma grid_bounds {t N U : ℕ} {p l h : ℝ} (hn : 4 ≤ N) (hnt : N ≤ t) (htu : t ≤ U)
    (hp : 0 < p) (he : t*p^(t-1)=1)
    (hb : h ≤ N) (hl : l ≤ h)
    (h1 : 1 ≤ (N : ℝ)*(1-(l-1)/(N-1 : ℝ))^(N-1))
    (h2 : (U : ℝ)*(1-(h-1)/(U-1 : ℝ))^(U-1) ≤ 1) :
    l ≤ t*(1-p)+p ∧ t*(1-p)+p ≤ h := by
  have hn' : (4 : ℝ) ≤ N := by exact_mod_cast hn
  have hnt' : (N : ℝ) ≤ t := by exact_mod_cast hnt
  have ht : 0 < (t : ℝ) := by linarith
  have ht1 : 0 < (t : ℝ)-1 := by linarith
  have hle := grid_power (n:=N-1) (m:=t-1) (by omega) (by omega)
    (a:=l-1) (by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith)
  have hge := grid_power (n:=t-1) (m:=U-1) (by omega) (by omega)
    (a:=h-1) (by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith)
  simp only [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_sub (by omega : 1 ≤ t),
    Nat.cast_sub (by omega : 1 ≤ U),Nat.cast_one,sub_add_cancel] at hle hge
  constructor
  · by_contra! h'
    have hu : 1-(l-1)/(t-1 : ℝ) < p := by
      have : 1-p < (l-1)/(t-1 : ℝ) := (lt_div_iff₀ ht1).mpr (by linarith)
      linarith
    exact (h1.trans hle).not_gt ((mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hu (sub_nonneg.mpr ((div_le_one ht1).mpr (by linarith)))
        (by omega : t-1 ≠ 0)) ht).trans_eq he)
  by_contra! h'
  have hu : p < 1-(h-1)/(t-1 : ℝ) := by
    have : (h-1)/(t-1 : ℝ) < 1-p := (div_lt_iff₀ ht1).mpr (by linarith)
    linarith
  exact (hge.trans h2).not_gt (he.symm.trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hu hp.le (by omega : t-1 ≠ 0)) ht))

end ColoringFactor

theorem coloring_profile_factor_direct_band {t N U : ℕ} {p l h R M k : ℝ}
    (hn : 4 ≤ N) (hnt : N ≤ t) (htu : t ≤ U)
    (hp : 0 < p) (he : t*p^(t-1)=1) (hT : t*R=t*(1-p)+p+1/10000)
    (hm : 51/50 ≤ M) (hm' : M ≤ 23/20)
    (hl : 2 ≤ l) (hlh : l ≤ h) (hh : h+1/10000 ≤ 7) (hh' : h+1/10000 < N)
    (hp' : h ≤ 1+2/5*((N : ℝ)-1))
    (h1 : 1 ≤ (N : ℝ)*(1-(l-1)/(N-1 : ℝ))^(N-1))
    (h2 : (U : ℝ)*(1-(h-1)/(U-1 : ℝ))^(U-1) ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 1/2)
    (hd : k ≤ 20/23+1/((U : ℝ)-1)-1/(l-23/20))
    (ha : 0 < 2*(1-k*(23/20))-(1-2*k)*(h+1/10000))
    (hb : (2*k*((N : ℝ)-(h+1/10000))-N)^2 <
      8*((N : ℝ)-(h+1/10000))*(1-k*(23/20))) :
    3/5 ≤ p ∧ R < 1 ∧ 2 ≤ t*R ∧ t*R ≤ 7 ∧
    0 ≤ k ∧ k*M ≤ 1 ∧ k*M*(t-M)*(t*R-M) ≤ t*(t*R-M)-M*(t-M) ∧
    ∀ a : ℝ, 0 < a → a ≤ R →
      t*a < 2*(1-R+a)^2*(1+k*(t*(a/(1-R+a))-M)) := by
  obtain ⟨hlo,hhi⟩ := ColoringFactor.grid_bounds hn hnt htu hp he (by linarith only [hh']) hlh h1 h2
  have hn' : (4 : ℝ) ≤ N := by exact_mod_cast hn
  have hnt' : (N : ℝ) ≤ t := by exact_mod_cast hnt
  have htu' : (t : ℝ) ≤ U := by exact_mod_cast htu
  have ht : 0 < (t : ℝ) := by linarith
  have hr : R < 1 := lt_of_mul_lt_mul_left (by linarith) ht.le
  have hpm : 3/5 ≤ p := by
    apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ)-1 by linarith)
    linarith only [hhi,hp',hnt']
  have hkm : k*M ≤ 1 := by linarith only [hk',mul_le_mul_of_nonneg_left hm' hk]
  refine ⟨hpm,hr,by linarith,by linarith,hk,hkm,?_,?_⟩
  · have hM : 0 < M := by linarith
    have htm : 0 < (t : ℝ)-M := by linarith
    have hTm : 0 < t*R-M := by linarith
    have ha' : 20/23 ≤ 1/M := (le_div_iff₀ hM).mpr (by linarith)
    have hb' := one_div_le_one_div_of_le htm (show (t : ℝ)-M ≤ U-1 by linarith)
    have hc' := one_div_le_one_div_of_le (show 0 < l-23/20 by linarith)
      (show l-23/20 ≤ t*R-M by linarith)
    have hi : k ≤ 1/M+1/((t : ℝ)-M)-1/(t*R-M) := by linarith only [hd,ha',hb',hc']
    field_simp at hi
    linarith only [hi]
  intro a hpos hle
  let q := 1-R+a
  let v := t*(a/q)
  let W := h+1/10000
  have hq : 0 < q := by unfold q; linarith
  have htW : t*R ≤ W := by unfold W; linarith
  have hvr : v ≤ t*R := by
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [div_le_iff₀ hq]
    unfold q
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hr.le)]
  have hv := hvr.trans htW
  have hlinear : 0 ≤ 2*(1+k*(v-23/20))-v := by
    change 0 < 2*(1-k*(23/20))-(1-2*k)*W at ha
    linarith only [ha,mul_nonneg (show 0 ≤ 1-2*k by linarith) (sub_nonneg.mpr hv)]
  have hbase : 0 < 1+k*(v-23/20) := by
    have hv' : 0 < v := by unfold v; positivity
    linarith
  have hquad : v*((N : ℝ)-v) < 2*(N-W)*(1+k*(v-23/20)) := by
    change (2*k*((N : ℝ)-W)-N)^2 < 8*(N-W)*(1-k*(23/20)) at hb
    linarith only [hb,sq_nonneg (2*v+2*k*((N : ℝ)-W)-N)]
  have hfinal : v*((t : ℝ)-v) < 2*((t : ℝ)-t*R)*(1+k*(v-M)) := by
    linarith only [hquad,mul_nonneg (sub_nonneg.mpr hnt') hlinear,
      mul_nonneg (sub_nonneg.mpr htW) hbase.le,
      mul_nonneg (show 0 ≤ (t : ℝ)-t*R by linarith)
        (mul_nonneg hk (sub_nonneg.mpr hm'))]
  have hqv : q*v = t*a := by unfold v; field_simp
  have hqe : q*((t : ℝ)-v) = t-t*R := by rw [mul_sub,hqv]; unfold q; ring
  rw [← hqe] at hfinal
  have htv : 0 < (t : ℝ)-v := by unfold W at hv; linarith
  apply lt_of_mul_lt_mul_right _ htv.le
  change t*a*(t-v) < 2*q^2*(1+k*(v-M))*(t-v)
  rw [← hqv]
  linarith only [mul_lt_mul_of_pos_left hfinal hq]
