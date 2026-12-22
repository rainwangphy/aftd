import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDenseCheck
import AFTD.Kb.Tcs.ColoringProfileDensePower
import AFTD.Kb.Tcs.ColoringProfileDenseGrid
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit

/-!
# coloring_profile_dense_mid

Topic: information   Node: 845df02489c8

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

At 23≤t in a bounded row range and tR=t(1−p)+p+1/10000, tp^(t−1)=1, a checked middle interval implies the continuous test for every mass in it.
-/

set_option maxHeartbeats 2000000
namespace ColoringDense

structure Band where
  N : ℕ
  J : ℕ
  l : ℚ
  h : ℚ
  r : ℚ
  p : ℚ

def probe (t : ℕ) (x : ℚ) : ℚ :=
  (t:ℚ)*(((t:ℚ)+1/10000-x)/((t:ℚ)-1))^(t-1)

def grid (b : Band) : Prop :=
  23 ≤ b.N ∧ b.N ≤ b.J ∧ 3 ≤ b.l ∧ b.l ≤ b.h ∧ b.h ≤ 7 ∧
  0 < b.p ∧ b.p ≤ b.r ∧ b.r ≤ 1/4 ∧
  ((List.range (b.J+1)).all fun t =>
    decide (t < b.N ∨ (1 ≤ probe t b.l ∧ probe t b.h ≤ 1 ∧
      1 ≤ probe t (t*b.p) ∧ probe t (t*b.r) ≤ 1))) = true
instance (b : Band) : Decidable (grid b) := by unfold grid; infer_instance

structure Bound (t : ℕ) (R : ℝ) (b : Band) : Prop where
  hn : 23 ≤ b.N
  hnt : b.N ≤ t
  htj : t ≤ b.J
  hl : 3 ≤ (b.l:ℝ)
  hlo : (b.l:ℝ) ≤ t*R
  hhi : t*R ≤ (b.h:ℝ)
  hh : (b.h:ℝ) ≤ 7
  hp : 0 < (b.p:ℝ)
  hpr : (b.p:ℝ) ≤ R
  hrr : R ≤ (b.r:ℝ)
  hr : (b.r:ℝ) ≤ 1/4

lemma bound {t : ℕ} {p R : ℝ} {b : Band} (hp : 0 < p)
    (he : t*p^(t-1) = 1) (hT : t*R=t*(1-p)+p+1/10000)
    (hnt : b.N ≤ t) (htj : t ≤ b.J) (hb : grid b) : Bound t R b := by
  obtain ⟨hn,_,hl,hlh,hh,hp',hpr,hr,ht⟩ := hb
  have h := of_decide_eq_true (List.all_eq_true.mp ht t
    (List.mem_range.mpr (Nat.lt_succ_of_le htj)))
  obtain ⟨h1,h2,h3,h4⟩ := h.resolve_left (not_lt.mpr hnt)
  have ht' : (23 : ℝ) ≤ t := by exact_mod_cast hn.trans hnt
  have ht0 : 0 < (t : ℝ) := by linarith
  have htp : 0 < (t : ℝ)-1 := by linarith
  have hpos : t-1 ≠ 0 := by omega
  have low (x : ℚ) (hle : (x:ℝ) ≤ (t:ℝ)+1/10000) (hx : 1 ≤ probe t x) : (x:ℝ) ≤ t*R := by
    have hy : 1 ≤ (probe t x:ℝ) := by exact_mod_cast hx
    simp only [probe,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_div,Rat.cast_sub,
      Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] at hy
    by_contra! hf
    have ha : ((t:ℝ)+1/10000-x)/((t:ℝ)-1) < p :=
      (div_lt_iff₀ htp).mpr (by linarith only [hT,hf])
    have hc := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ ha (div_nonneg (sub_nonneg.mpr hle) htp.le) hpos) ht0
    exact (he.trans_le hy).not_gt hc
  have high (x : ℚ) (hx : probe t x ≤ 1) : t*R ≤ (x:ℝ) := by
    have hy : (probe t x:ℝ) ≤ 1 := by exact_mod_cast hx
    simp only [probe,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_div,Rat.cast_sub,
      Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] at hy
    by_contra! hf
    have ha : p < ((t:ℝ)+1/10000-x)/((t:ℝ)-1) :=
      (lt_div_iff₀ htp).mpr (by linarith only [hT,hf])
    have hc := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha hp.le hpos) ht0
    exact (hy.trans_eq he.symm).not_gt hc
  have h7 : (b.l:ℝ) ≤ 7 := by exact_mod_cast hlh.trans hh
  refine ⟨hn,hnt,htj,by exact_mod_cast hl,low _ (by linarith) h1,high _ h2,by exact_mod_cast hh,
    by exact_mod_cast hp',?_,?_,by simpa using (Rat.cast_le (K:=ℝ)).mpr hr⟩
  · have hle : (b.p:ℝ) ≤ 1/4 := by simpa using (Rat.cast_le (K:=ℝ)).mpr (hpr.trans hr)
    have hlp := low _ (by push_cast; linarith only [ht0,mul_le_mul_of_nonneg_left hle ht0.le]) h3
    push_cast at hlp
    exact le_of_mul_le_mul_left hlp ht0
  have hh' := high _ h4
  push_cast at hh'
  exact le_of_mul_le_mul_left hh' ht0

end ColoringDense

set_option maxHeartbeats 2200000
namespace ColoringDense
lemma blend_power {x a b c d : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a^n ≤ c) (hd : b^n ≤ d) :
    ((1-x)*a+x*b)^n ≤ (1-x)*c+x*d := by
  have hm := (convexOn_pow n).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (sub_nonneg.mpr hx') hx (by ring)
  simp only [smul_eq_mul] at hm
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hx'))
    (mul_le_mul_of_nonneg_left hd hx))

lemma coordinate {m n : ℚ} {M : ℝ} (hm : (m:ℝ) ≤ M) (hn : M ≤ n) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ mix ⟨m,n⟩ x = M := by
  rcases (hm.trans hn).eq_or_lt with eq|lt
  · exact ⟨0,le_rfl,zero_le_one,by simpa [mix] using (by linarith : (m:ℝ)=M)⟩
  have hp := sub_pos.mpr lt
  refine ⟨(M-m)/(n-m),div_nonneg (sub_nonneg.mpr hm) hp.le,(div_le_one hp).mpr (by linarith),?_⟩
  simp only [mix]
  field_simp
  ring

lemma interpolate {x a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hab : a ≤ b) :
    a ≤ (1-x)*a+x*b ∧ (1-x)*a+x*b ≤ b := by
  constructor
  · linarith only [mul_nonneg hx (sub_nonneg.mpr hab)]
  linarith only [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hab)]

lemma scaled {t R M D Q : ℝ} (ht : 0 < t) (hQ : 0 < Q)
    (he : Q*(t-M)=t-t*R) :
    (1-R)/t*D = D*Q/t * (1-M/t) := by
  field_simp
  linarith only [congrArg (fun x => x*D) he]

lemma midprice {t R M l b v D f c g L P W : ℝ} (ht : 0 < t)
    (hb : 2 ≤ b) (hL : 0 ≤ L) (hg : 0 ≤ g) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlM : M < l) (hle : l ≤ t*R) (hvm : v ≤ M)
    (he : b*(t*R-v)=t*(t*R-M))
    (hp : (1-R)/t*D ≤ P) (hw : W ≤ (1-R)/t)
    (h : g*P ≤ (l-M)*f+c+L*W) :
    (g*D-L)*((1-R)/b) ≤ f*(l-v)+t/2*c := by
  have hb0 : 0 < b := by linarith
  have hbt : b ≤ t := by
    apply le_of_mul_le_mul_right _ (show 0 < t*R-v by linarith)
    linarith only [he,mul_le_mul_of_nonneg_left hvm ht.le]
  have hz : (l-M)*t ≤ (l-v)*b := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hbt)]
  have hh : (1-R)/t*(g*D-L) ≤ (l-M)*f+c :=
    by linarith only [h,mul_le_mul_of_nonneg_left hp hg,mul_le_mul_of_nonneg_left hw hL]
  have hi := mul_le_mul_of_nonneg_left hh ht.le
  rw [← mul_assoc,mul_div_cancel₀ _ ht.ne'] at hi
  rw [← mul_div_assoc,div_le_iff₀ hb0]
  linarith only [hi,mul_le_mul_of_nonneg_right hz hf,
    mul_nonneg (mul_nonneg ht.le hc) (sub_nonneg.mpr hb)]
end ColoringDense

set_option maxHeartbeats 3000000
namespace ColoringDense

structure Cell where
  m : ℚ
  n : ℚ
  ea : ℚ
  eb : ℚ
  w : Ticket

def midBound (b : Band) (m : ℚ) : ℚ :=
  (6000/5999)*(1-(m-1)/((b.J:ℚ)-1))^(b.J-1)

def mid (b : Band) (c : Cell) : Prop :=
  4/3 ≤ c.m ∧ c.m ≤ c.n ∧ c.n < b.l ∧ c.eb ≤ c.ea ∧
  midBound b c.m ≤ c.ea ∧ midBound b c.n ≤ c.eb ∧
  check b.h b.r (1/b.N) c.n b.l 1 (b.J/2) ((1-b.r)/b.J)
    ⟨c.m,c.n⟩ ⟨b.l-c.m,b.l-c.n⟩ ⟨(1-b.p)*c.ea,(1-b.p)*c.eb⟩
    ⟨c.ea*(1-c.m/b.J),c.eb*(1-c.n/b.J)⟩ c.w
instance (b : Band) (c : Cell) : Decidable (mid b c) := by unfold mid; infer_instance

lemma mid_power {t : ℕ} {p R M Q x : ℝ} {b : Band} {c : Cell}
    (hp : 0 < p) (he : t*p^(t-1) = 1) (hT : t*R=t*(1-p)+p+1/10000)
    (hb : Bound t R b) (hm : 4/3 ≤ M) (hm' : M ≤ t*R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hM : mix ⟨c.m,c.n⟩ x = M)
    (hQ : Q = (1-R)*t/(t-M)) (hc : mid b c) :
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
  have hp' : 3/5 ≤ p := by
    apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ)-1 by linarith)
    linarith only [hT,ht',hb.hhi,hb.hh]
  have h1 := coloring_profile_dense_power ht hp' he hT hr1 (by linarith) hm'
  rw [← hQ] at h1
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
  unfold midBound at hl hu
  push_cast at hl hu
  have h3 := blend_power (n:=b.J-1) hx hx' hm0 hn0 le_rfl le_rfl
  have hmx : (1-x)*(1-(c.m-1 : ℝ)/(b.J-1))+x*(1-(c.n-1 : ℝ)/(b.J-1)) =
      1-(M-1)/((b.J:ℝ)-1) := by rw [← hM]; simp only [mix]; ring
  rw [hmx] at h3
  have h4 : 6000/5999*(1-(M-1)/((t:ℝ)-1))^(t-1) ≤ mix ⟨c.ea,c.eb⟩ x := by
    simp only [mix]
    linarith only [h2,h3,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx'),
      mul_le_mul_of_nonneg_left hu hx]
  have heq : (Q^t)⁻¹*Q/t*(t*Q^(t-1)) = 1 := by
    rw [show Q^t=Q^(t-1)*Q by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]]
    field_simp
  apply le_of_mul_le_mul_right _ (show 0 < t*Q^(t-1) by positivity)
  rw [heq]
  exact h1.trans (mul_le_mul_of_nonneg_right h4 (by positivity))

end ColoringDense

set_option maxHeartbeats 3000000
open ColoringDense

theorem coloring_profile_dense_mid {t : ℕ} {p R M : ℝ} {b : Band} {c : Cell}
    (hp : 0 < p) (he : t*p^(t-1) = 1) (hT : t*R=t*(1-p)+p+1/10000)
    (hb : Bound t R b) (hc : mid b c)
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
  have hpow := mid_power hp he hT hb hm hm' hx hx' hM (show Q=_ from rfl) hc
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
