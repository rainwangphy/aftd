import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorBridge
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDirect
import AFTD.Kb.Tcs.ColoringProfileFactorPair
import AFTD.Kb.Tcs.ColoringProfileFactorWindow
import AFTD.Kb.Tcs.ColoringProfileKnotCharge
import AFTD.Kb.Tcs.ColoringProfileLongScalar
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.NatSegment

/-!
# coloring_profile_factor_middle

Topic: information   Node: 7a7441643250

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

Under the integer core inequalities with at least one equality, the factor test holds at 4≤t<256, c≥2 and 1≤M≤4/3, or up to 1.387 if t≥5.
-/

set_option maxHeartbeats 3000000
namespace ColoringKnot

lemma interpolate {t b : ℕ} {R a M k C : ℝ} (ht : 4 ≤ t) (hb : 2 ≤ b) (hbt : b ≤ t)
    (hr : R < 1) (ha : 0 < a) (hMT : M < t*R)
    (hmax : M ≤ b*(a/(1-R+a))+((t:ℝ)-b)*R)
    (hk : k+1/(t*R-M) < t/(t-M))
    (h2 : 1 < 2*(1-R+a)^2*C)
    (hbig : let v := t*(a/(1-R+a))
            M ≤ v → 1 ≤ t*(1-R+a)^t*C)
    (hlow : let v := t*(a/(1-R+a))
            v < M → 1+(t/(t-M)-k)*(M-v) ≤ t*((1-R)*t/(t-M))^t*C) :
    1 ≤ b*(1-R+a)^b*C ∧ (b<t → 1 < b*(1-R+a)^b*C) := by
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  let T := (t:ℝ)*R
  have hTt : T < t := mul_lt_of_lt_one_right ht0 hr
  have hs := sub_pos.mpr hr
  have htm := sub_pos.mpr (hMT.trans hTt)
  let q := 1-R+a
  have hq : 0 < q := add_pos hs ha
  let Q := (1-R)*t/(t-M)
  have hQ : 0 < Q := div_pos (mul_pos hs ht0) htm
  have hQe : Q*(t-M) = t-T := by
    unfold Q T
    rw [div_mul_cancel₀ _ htm.ne']
    ring
  let v := (t:ℝ)*(a/q)
  have hqe : q*(t-v) = t-T := by
    rw [mul_sub,show q*v=t*a by unfold v; field_simp]
    unfold q T
    ring
  have hc := pos_of_mul_pos_right (zero_lt_one.trans h2) (by positivity)
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  rcases le_or_gt M v with h|h
  · have ht1 := hbig h
    rcases hbt.eq_or_lt with he|he
    · subst b; exact ⟨ht1,fun h => (lt_irrefl _ h).elim⟩
    have haux := coloring_profile_long_scalar t 2 b (by decide) hb he q 1
      (1/(t*C)) hq zero_lt_one (by positivity)
      (by rw [one_pow,mul_one,Nat.cast_ofNat,← mul_div_assoc,div_lt_iff₀ (by positivity)]
          change 1 < 2*q^2*C at h2
          linarith only [mul_lt_mul_of_pos_left h2 ht0])
      (by rw [div_le_iff₀ (by positivity)]
          change 1 ≤ t*q^t*C at ht1
          linarith only [ht1])
    rw [one_pow,mul_one,← mul_div_assoc,div_lt_iff₀ (by positivity)] at haux
    have hlt : 1 < b*q^b*C := lt_of_mul_lt_mul_left
      (by linarith only [haux] : (t:ℝ)*1 < t*(b*q^b*C)) ht0.le
    exact ⟨hlt.le,fun _ => hlt⟩
  let B := (t : ℝ)*(T-M)/(T-v)
  have hmT : 0 < T-M := sub_pos.mpr hMT
  have hvT : 0 < T-v := sub_pos.mpr (h.trans hMT)
  have hB : 0 < B := by unfold B; positivity
  have heB : B*(T-v) = t*(T-M) := div_mul_cancel₀ _ hvT.ne'
  have hBt : B ≤ (t : ℝ) := (div_le_iff₀ hvT).mpr
    (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
  have hbB : (b : ℝ) ≤ B := by
    apply (le_div_iff₀ hvT).mpr
    change M ≤ b*(a/q)+((t : ℝ)-b)*R at hmax
    unfold T v
    linarith only [mul_le_mul_of_nonneg_left hmax ht0.le]
  have hmain : 1 < B*Q^t*C := by
    have hslope : 1/(T-M) < t/(t-M)-k := by linarith
    rw [div_lt_iff₀ hmT] at hslope
    have hl : 1+(t/(t-M)-k)*(M-v) ≤ t*Q^t*C := hlow h
    unfold B
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ hvT]
    linarith only [mul_lt_mul_of_pos_right hslope (sub_pos.mpr h),
      mul_le_mul_of_nonneg_right hl hmT.le]
  have h1 := Real.log_lt_log zero_lt_one hmain
  change 1 < 2*q^2*C at h2
  have h0 := Real.log_lt_log zero_lt_one h2
  rw [Real.log_one,Real.log_mul (by positivity) hc.ne',Real.log_mul hB.ne'
    (by positivity),Real.log_pow] at h1
  rw [Real.log_one,Real.log_mul (by positivity) hc.ne',Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Nat.cast_ofNat] at h0
  have h3 := ColoringFactor.log_segment ht0 hB hBt hq hQ hTt hqe hQe heB
  have hlog := ColoringFactor.segment hb' hbB h0 (by linarith only [h1,h3])
  rw [← Real.log_pow,← Real.log_mul hb0.ne' (by positivity),← Real.log_mul (by positivity) hc.ne',
    ← Real.log_one,Real.log_lt_log_iff (by positivity) (by positivity)] at hlog
  exact ⟨hlog.le,fun _ => hlog⟩

end ColoringKnot

set_option maxHeartbeats 3000000

theorem coloring_profile_knot_test {t c : ℕ} {k M z : ℝ}
    (ht : 4 ≤ t) (ht' : t < 256) (hz : 0 < z) (hcz : c*z < 1)
    (hc : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t)
    (hk : 0 ≤ k) (hk' : k ≤ 221/500) (hM : 1 ≤ M) (hM' : M ≤ 1387/1000)
    (hMT : M < t*(c*z))
    (hslope : k+1/(t*(c*z)-M) < t/(t-M))
    (hshort : ∀ a : ℝ, 0 < a → a ≤ c*z →
      t*a < 2*(1-c*z+a)^2*(1+k*(t*(a/(1-c*z+a))-M))) :
    coloring_profile_factor_test t c z M := by
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  let s := 1-(c:ℝ)*z
  have hs : 0 < s := sub_pos.mpr hcz
  let r := (1-k*M)/t
  have hr : 0 ≤ r := div_nonneg (by linarith only [mul_le_mul_of_nonneg_left hM' hk,hk']) ht0.le
  refine ⟨r,0,k,0,hr,le_rfl,le_rfl,?_,?_⟩
  · unfold r; rw [div_mul_cancel₀ _ ht0.ne']; linarith
  intro b hb hbt a y X hzy hya hsa _ hmin hmax _ _ _
  let q := s+a
  have ha := (hz.trans_le hzy).trans_le hya
  have hq : 0 < q := add_pos hs ha
  let v := (t:ℝ)*(a/q)
  have hvt : v ≤ t := mul_le_of_le_one_right ht0.le ((div_le_one hq).mpr (by unfold q; linarith))
  have hMt : M < t := hMT.trans (mul_lt_of_lt_one_right ht0 hcz)
  let m := max M v
  let P (C p : ℝ) := ∀ j : ℕ, 0 < j → j ≤ c →
      C+p*((s+j*z)⁻¹-q⁻¹) ≤ r*(j*z)⁻¹+k*(s+j*z)⁻¹
  let C₁ := r*a⁻¹+k*q⁻¹
  have h1 : P C₁ (r*(q/a)^2+k) := by
    intro j hj _
    have hx : 0 < (j:ℝ)*z := by positivity
    have h := ColoringFactor.inverse_line hs ha hx
    unfold C₁ q
    linarith only [mul_le_mul_of_nonneg_left h hr]
  obtain ⟨C₂,p₂,he,hp⟩ := coloring_profile_knot_charge ht ht' hz hcz hc hk hk' hM hM' ha
    (le_max_left M v) (max_le hMt.le hvt)
  let C := max C₁ C₂
  obtain ⟨p,hp'⟩ : ∃ p, P C p := by
    rcases le_total C₁ C₂ with h|h
    · unfold C; rw [max_eq_right h]; exact ⟨_,hp⟩
    unfold C; rw [max_eq_left h]; exact ⟨_,h1⟩
  refine ⟨C,p,hp',?_⟩
  have hc1 : C₁ ≤ C := le_max_left _ _
  have hc2 : C₂ ≤ C := le_max_right _ _
  have h2 : 1 < 2*q^2*C := by
    have h1 := hshort a ha (by linarith only [hsa])
    have hC : C₁*(t*a) = 1+k*(v-M) := by unfold C₁ v r; field_simp; ring
    apply lt_of_mul_lt_mul_right _ (mul_pos ht0 ha).le
    rw [one_mul,mul_assoc _ C]
    exact h1.trans_le (mul_le_mul_of_nonneg_left (hC.ge.trans
      (mul_le_mul_of_nonneg_right hc1 (by positivity))) (by positivity))
  have hh := he.trans_le (mul_le_mul_of_nonneg_right hc2 (by positivity))
  change (1+k*(m-M))*(1-m/t)^t+(1-m/t)^(t-1)*(k*(1-m/t)-(1+k*(m-M)))*(v-m) ≤
    C*(t*s^t) at hh
  have hl : 1 ≤ b*q^b*C ∧ (b<t → 1 < b*q^b*C) := by
    refine ColoringKnot.interpolate ht hb hbt hcz ha hMT (by simpa using hmax)
      hslope h2 ?_ ?_
    · intro _ h
      have hmv : m=v := max_eq_right h
      have hvq : 1-v/t=s/q := by unfold v q; field_simp; ring
      rw [hmv,sub_self,mul_zero,add_zero,hvq,div_pow,← mul_div_assoc,
        div_le_iff₀ (by positivity)] at hh
      change 1 ≤ t*q^t*C
      apply le_of_mul_le_mul_right _ (pow_pos hs t)
      linarith only [hh,mul_nonneg (mul_nonneg hk (sub_nonneg.mpr (show M ≤ v from h)))
        (pow_nonneg hs.le t)]
    intro _ h
    have htm := sub_pos.mpr hMt
    let Q := s*t/(t-M)
    have hQ : 0 < Q := by unfold Q; positivity
    have hq1 : 1-M/t=s/Q := by unfold Q; field_simp
    have hm0 : m=M := max_eq_left (le_of_lt h)
    have hme : (1-M/t)^(t-1)*(k*(1-M/t)-(1+k*(M-M))) =
        (1-M/t)^t*(k-t/(t-M)) := by
      conv => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ t),pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]
      field_simp
      ring
    rw [hm0,hme,show (1+k*(M-M))*(1-M/t)^t+(1-M/t)^t*(k-t/(t-M))*(v-M) =
        (1+(t/(t-M)-k)*(M-v))*(1-M/t)^t by ring,hq1,div_pow,← mul_div_assoc,
        div_le_iff₀ (by positivity)] at hh
    change 1+(t/(t-M)-k)*(M-v) ≤ t*Q^t*C
    apply le_of_mul_le_mul_right _ (pow_pos hs t)
    linarith only [hh]
  have hphi : ColoringHarmonic.phi (X-b*a+((b:ℝ)-1)*y) ≤ 1 := by
    by_cases h : 0 ≤ X-b*a+((b:ℝ)-1)*y
    · exact (ColoringPairs.anti h).trans (by simp [ColoringHarmonic.phi])
    rw [ColoringHarmonic.phi,if_pos (le_of_not_ge h)]
  simp only [zero_mul,one_mul,add_zero]
  change ColoringHarmonic.phi _/q^b ≤ b*C ∧ (b<t → ColoringHarmonic.phi _/q^b < b*C)
  rw [div_le_iff₀ (by positivity),mul_right_comm]
  refine ⟨hphi.trans hl.1,?_⟩
  intro h
  rw [div_lt_iff₀ (by positivity),mul_right_comm]
  exact hphi.trans_lt (hl.2 h)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace ColoringKnot

def lower {K : Type} [Field K] (t : ℕ) (p : K) := t*((1-p)*(t*p^(t-1))+p^t)
def posquad {K : Type} [Field K] [LinearOrder K] (A B C r : K) : Prop :=
  0 < A ∧ 0 < C ∧ 0 < A*r*r+B*r+C ∧ (0 ≤ B ∨ B+2*A*r ≤ 0 ∨ B*B < 4*A*C)
def valid {K : Type} [Field K] [LinearOrder K] (t : ℕ) (p a W H k : K) : Prop :=
  let N := lower t p
  let s := 1-W/t
  4/3 ≤ H ∧ H ≤ 1387/1000 ∧ (5 ≤ t → 1387/1000 ≤ H) ∧ 0 ≤ k ∧ k ≤ 221/500 ∧
  0 < p ∧ t*p^(t-1) ≤ 1 ∧ 2 < N ∧ 0 < a ∧ a < 1 ∧ t*(H/2)^t ≤ 2*a ∧
  H^t ≤ t*(2*a)^(t-1) ∧ W < t ∧ t*(1+(a-W)/t)^t < a ∧ t*(1+(2*a-W)/t)^t < 2*a ∧
  (t-k*((t:K)-1))*(N-1) > (t:K)-1 ∧
  (t-k*(t-H))*(N-H) > t-H ∧
  posquad (2*(1-k*H)+2*k*t) (4*s*(1-k*H)+2*k*t*s-t) (2*s*s*(1-k*H)) (W/t)

instance (t : ℕ) (p a W H k : ℚ) : Decidable (valid t p a W H k) := by
  unfold valid posquad
  infer_instance

lemma cast_valid {t : ℕ} {p a W H k : ℚ} (h : valid t p a W H k) :
    valid t (p:ℝ) a W H k := by
  simp only [valid,posquad,lower] at h ⊢
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,hX⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h0
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h1
  · intro ht; simpa using (Rat.cast_le (K:=ℝ)).mpr (h2 ht)
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h3
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h4
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h5
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h6
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h7
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h8
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h9
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h10
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h11
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h12
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h13
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h14
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h15
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h16
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h17
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h18
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr h19
  rcases hX with h|h|h
  · left; simpa using (Rat.cast_le (K:=ℝ)).mpr h
  · right; left; simpa using (Rat.cast_le (K:=ℝ)).mpr h
  right; right; simpa using (Rat.cast_lt (K:=ℝ)).mpr h

def scan (t : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (256 ≤ t)
  | (p,a,W)::zs =>
    let H : ℚ := if t=4 then 4/3 else 1387/1000
    let k : ℚ := if t=4 then 1/5 else if t=5 then 3/10 else if t=6 then 39/100 else 221/500
    decide (valid t (p/10000000 : ℚ) (a/10000000) (W/10000000) H k) && scan (t+1) zs

lemma extract {t i : ℕ} {zs : List (ℕ × ℕ × ℕ)}
    (hi : i ≤ t) (ht : t < 256) (h : scan i zs = true) :
    ∃ p a W H k : ℝ, valid t p a W H k := by
  induction zs generalizing i with
  | nil => simp [scan] at h; omega
  | cons z zs ih =>
    obtain ⟨p,a,W⟩ := z
    rw [scan] at h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases hi.eq_or_lt with e|e
    · subst i; exact ⟨_,_,_,_,_,cast_valid h.1⟩
    exact ih e h.2

end ColoringKnot

theorem coloring_profile_knot_data {t : ℕ} (ht : 4 ≤ t) (ht' : t < 256) :
    ∃ p a W H k : ℝ, ColoringKnot.valid t p a W H k := by
  apply ColoringKnot.extract (zs:=[
    (6299605,4622409,21510390),(6687403,5032956,23779310),(6988271,5174061,25583380),(7230200,5295125,27142730),(7429971,5399211,28514840),(7598356,5489411,29739200),
    (7742636,5568288,30844070),(7867934,5637868,31850320),(7977973,5699741,32773850),(8075536,5755163,33626990),(8162746,5805128,34419540),(8241257,5850437,35159370),
    (8312378,5891740,35852950),(8377162,5929570,36505610),(8436463,5964367,37121830),(8490986,5996499,37705390),(8541314,6026275,38259510),(8587940,6053957,38786970),
    (8631278,6079770,39290160),(8671680,6103906,39771190),(8709451,6126530,40231880),(8744852,6147788,40673860),(8778110,6167805,41098560),(8809424,6186692,41507250),
    (8838967,6204548,41901080),(8866893,6221458,42281060),(8893337,6237499,42648130),(8918420,6252739,43003120),(8942249,6267241,43346770),(8964920,6281058,43679790),
    (8986520,6294241,44002800),(9007125,6306835,44316360),(9026808,6318879,44621020),(9045630,6330411,44917240),(9063650,6341464,45205490),(9080920,6352069,45486160),
    (9097488,6362254,45759640),(9113399,6372045,46026290),(9128691,6381464,46286420),(9143403,6390534,46540360),(9157568,6399275,46788370),(9171217,6407705,47030730),
    (9184379,6415841,47267680),(9197081,6423699,47499450),(9209348,6431293,47726270),(9221202,6438638,47948340),(9232666,6445746,48165840),(9243758,6452628,48378960),
    (9254498,6459296,48587880),(9264902,6465760,48792740),(9274987,6472030,48993710),(9284768,6478114,49190920),(9294258,6484022,49384510),(9303472,6489761,49574610),
    (9312422,6495338,49761340),(9321119,6500760,49944820),(9329574,6506035,50125160),(9337798,6511169,50302450),(9345801,6516166,50476810),(9353591,6521034,50648320),
    (9361177,6525776,50817070),(9368568,6530398,50983160),(9375771,6534905,51146660),(9382794,6539302,51307640),(9389643,6543591,51466190),(9396326,6547778,51622380),
    (9402848,6551866,51776280),(9409216,6555859,51927940),(9415434,6559760,52077440),(9421510,6563573,52224830),(9427446,6567300,52370180),(9433249,6570944,52513530),
    (9438923,6574509,52654940),(9444473,6577997,52794460),(9449902,6581411,52932140),(9455215,6584752,53068030),(9460416,6588024,53202170),(9465508,6591229,53334610),
    (9470494,6594368,53465390),(9475379,6597445,53594550),(9480165,6600460,53722120),(9484855,6603415,53848150),(9489453,6606314,53972680),(9493961,6609156,54095730),
    (9498381,6611944,54217350),(9502717,6614680,54337560),(9506972,6617365,54456390),(9511146,6620000,54573880),(9515243,6622587,54690060),(9519265,6625128,54804960),
    (9523214,6627623,54918600),(9527092,6630073,55031010),(9530901,6632481,55142210),(9534643,6634847,55252230),(9538320,6637172,55361110),(9541933,6639458,55468850),
    (9545484,6641705,55575480),(9548975,6643915,55681020),(9552408,6646088,55785510),(9555783,6648225,55888950),(9559103,6650328,55991370),(9562368,6652396,56092780),
    (9565581,6654432,56193210),(9568742,6656435,56292680),(9571853,6658407,56391200),(9574915,6660349,56488790),(9577929,6662260,56585470),(9580896,6664142,56681260),
    (9583818,6665996,56776160),(9586695,6667822,56870200),(9589529,6669620,56963400),(9592320,6671392,57055760),(9595070,6673138,57147300),(9597780,6674859,57238040),
    (9600450,6676555,57327990),(9603081,6678227,57417170),(9605675,6679875,57505580),(9608231,6681499,57593230),(9610751,6683101,57680160),(9613236,6684681,57766350),
    (9615686,6686239,57851830),(9618103,6687776,57936610),(9620486,6689292,58020700),(9622837,6690787,58104100),(9625156,6692263,58186840),(9627444,6693719,58268920),
    (9629701,6695156,58350350),(9631929,6696574,58431140),(9634128,6697974,58511310),(9636297,6699356,58590850),(9638439,6700720,58669790),(9640553,6702067,58748120),
    (9642641,6703397,58825870),(9644702,6704710,58903030),(9646737,6706007,58979620),(9648746,6707288,59055640),(9650731,6708553,59131100),(9652691,6709803,59206020),
    (9654627,6711038,59280390),(9656540,6712258,59354230),(9658430,6713463,59427540),(9660297,6714654,59500330),(9662142,6715831,59572620),(9663965,6716994,59644390),
    (9665766,6718144,59715670),(9667547,6719281,59786460),(9669307,6720404,59856770),(9671046,6721515,59926600),(9672766,6722613,59995950),(9674466,6723699,60064840),
    (9676147,6724772,60133270),(9677809,6725834,60201250),(9679452,6726884,60268780),(9681078,6727922,60335870),(9682685,6728949,60402530),(9684274,6729965,60468750),
    (9685847,6730970,60534550),(9687402,6731964,60599940),(9688940,6732948,60664900),(9690462,6733921,60729460),(9691968,6734884,60793620),(9693458,6735837,60857370),
    (9694932,6736780,60920730),(9696391,6737713,60983710),(9697835,6738637,61046300),(9699263,6739551,61108510),(9700677,6740456,61170340),(9702077,6741351,61231800),
    (9703462,6742238,61292900),(9704833,6743116,61353630),(9706191,6743985,61414010),(9707535,6744845,61474030),(9708865,6745698,61533710),(9710183,6746541,61593040),
    (9711487,6747377,61652020),(9712779,6748204,61710670),(9714058,6749023,61768990),(9715325,6749835,61826970),(9716579,6750639,61884630),(9717822,6751435,61941970),
    (9719052,6752224,61998980),(9720271,6753005,62055680),(9721479,6753779,62112070),(9722675,6754546,62168150),(9723860,6755305,62223920),(9725034,6756058,62279390),
    (9726197,6756804,62334560),(9727350,6757543,62389440),(9728492,6758276,62444020),(9729623,6759001,62498320),(9730745,6759721,62552320),(9731856,6760434,62606050),
    (9732957,6761140,62659490),(9734049,6761840,62712650),(9735131,6762535,62765540),(9736203,6763223,62818160),(9737266,6763905,62870510),(9738319,6764581,62922590),
    (9739363,6765251,62974410),(9740399,6765916,63025960),(9741425,6766575,63077260),(9742442,6767228,63128300),(9743451,6767876,63179090),(9744452,6768518,63229620),
    (9745443,6769155,63279910),(9746427,6769787,63329950),(9747402,6770413,63379750),(9748369,6771035,63429300),(9749328,6771651,63478620),(9750279,6772262,63527700),
    (9751223,6772868,63576540),(9752158,6773469,63625160),(9753086,6774066,63673540),(9754006,6774657,63721690),(9754919,6775244,63769620),(9755825,6775826,63817320),
    (9756723,6776403,63864800),(9757614,6776976,63912060),(9758498,6777545,63959110),(9759375,6778109,64005940),(9760246,6778668,64052550),(9761109,6779224,64098950),
    (9761966,6779774,64145140),(9762816,6780321,64191130),(9763659,6780864,64236910),(9764496,6781402,64282480),(9765326,6781936,64327850),(9766150,6782466,64373020),
    (9766968,6782993,64417990),(9767780,6783515,64462760),(9768585,6784033,64507340),(9769385,6784548,64551720),(9770178,6785058,64595910),(9770966,6785565,64639910),
    (9771747,6786068,64683720),(9772523,6786568,64727350),(9773293,6787064,64770780),(9774058,6787556,64814040),(9774817,6788044,64857110),(9775570,6788530,64900000),
    (9776318,6789011,64942710),(9777061,6789489,64985240),(9777798,6789964,65027590),(9778530,6790436,65069770),(9779257,6790904,65111780),(9779978,6791368,65153610),
    (9780695,6791830,65195270),(9781406,6792288,65236760),(9782112,6792743,65278090),(9782814,6793195,65319240),(9783510,6793644,65360230),(9784202,6794090,65401060)]) ht ht'
  decide +kernel

set_option maxHeartbeats 2600000
namespace ColoringKnot

lemma quad {A B C r a : ℝ} (h : posquad A B C r) (ha : 0 < a) (har : a ≤ r) :
    0 < A*a*a+B*a+C := by
  obtain ⟨hA,hC,hR,hB|hB|hB⟩ := h
  · positivity
  · have h : A*(r+a)+B ≤ 0 := by linarith only [hB,mul_le_mul_of_nonneg_left har hA.le]
    linarith only [hR,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr har)]
  apply pos_of_mul_pos_left _ (show 0 ≤ 4*A by positivity)
  linarith only [hB,sq_nonneg (2*A*a+B)]

lemma short {t : ℕ} {M H R W k : ℝ} (ht : 4 ≤ t) (hw : W < t)
    (hR : t*R < W) (hk : 0 ≤ k) (hk' : k*H < 1) (hm : M ≤ H)
    (hc : let s := 1-W/t
          posquad (2*(1-k*H)+2*k*t) (4*s*(1-k*H)+2*k*t*s-t) (2*s*s*(1-k*H)) (W/t))
    (a : ℝ) (ha : 0 < a) (har : a ≤ R) :
    t*a < 2*(1-R+a)^2*(1+k*(t*(a/(1-R+a))-M)) := by
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hr : R < W/t := (lt_div_iff₀ ht0).mpr (by linarith)
  have h := quad hc ha (har.trans hr.le)
  let s := 1-W/t
  have hs : 0 < s := sub_pos.mpr ((div_lt_one ht0).mpr (by linarith))
  have hs' : s+a ≤ 1-R+a := by unfold s; linarith
  have hq := (add_pos hs ha).trans_le hs'
  have h1 : t*a < 2*(s+a)^2*(1-k*H)+2*k*t*a*(s+a) := by unfold s; linarith only [h]
  have h2 : 2*(s+a)^2*(1-k*H) ≤ 2*(1-R+a)^2*(1-k*M) := by
    have : 0 ≤ 1-k*H := sub_nonneg.mpr hk'.le
    have : 0 ≤ 1-k*M := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hm hk).trans hk'.le)
    gcongr
  have h3 := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2*k*t*a by positivity)
  refine (h1.trans_le (add_le_add h2 h3)).trans_eq ?_
  field_simp
  ring

lemma threshold {t : ℕ} {T H M k N : ℝ} (ht : 4 ≤ t)
    (hh : H ≤ 1387/1000) (hn : 2 < N) (hk : 0 ≤ k) (hT : N ≤ T)
    (hm : 1 ≤ M) (hm' : M ≤ H)
    (hl : (t-k*((t:ℝ)-1))*(N-1) > (t:ℝ)-1)
    (hu : (t-k*(t-H))*(N-H) > t-H) :
    k+1/(T-M) < t/(t-M) := by
  have ht4 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have htm : 0 < (t:ℝ)-M := by linarith
  have hmN : 0 < N-M := by linarith
  suffices k+1/(N-M) < t/(t-M) from
    lt_of_le_of_lt (add_le_add_right (one_div_le_one_div_of_le hmN
      (sub_le_sub_right hT _)) k) this
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hmN]
  field_simp
  rcases hm.eq_or_lt with h|h
  · subst M; linarith only [hl]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ H-1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hm'),
    mul_lt_mul_of_pos_left hu (sub_pos.mpr h),
    mul_nonneg (mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hm)) (sub_nonneg.mpr hm'))
      (show 0 ≤ H-1 by linarith)]

lemma radius {t c : ℕ} {z p : ℝ} (ht : 4 ≤ t) (hz : 0 < z) (hcz : c*z < 1)
    (he : ∃ x : ℕ, x < c ∧ (x:ℝ)*z = (1-((c:ℝ)-x)*z)^t)
    (hp : 0 < p) (hp' : t*p^(t-1) ≤ 1) :
    lower t p ≤ t*(c*z) := by
  obtain ⟨x,hx,he⟩ := he
  have hxc : (x:ℝ) < c := by exact_mod_cast hx
  let q := 1-((c:ℝ)-x)*z
  have hq : 0 < q := by unfold q; linarith only [hcz,mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) hz.le]
  have hq' : q ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hxc.le) hz.le)
  have h1 := one_add_mul_le_pow (show -2 ≤ (q-p)/p by
    rw [le_div_iff₀ hp]; linarith) t
  rw [show 1+(q-p)/p=q/p by field_simp; ring,div_pow,le_div_iff₀ (by positivity)] at h1
  have h2 : p^t+t*p^(t-1)*(q-p) ≤ q^t := by
    refine le_trans (le_of_eq ?_) h1
    rw [show p^t=p^(t-1)*p by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]]
    field_simp
  unfold lower
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change (x:ℝ)*z=q^t at he
  have h3 : c*z=1-q+q^t := by rw [← he]; unfold q; ring
  linarith only [h2,h3,mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')]

end ColoringKnot

set_option maxHeartbeats 2600000
namespace ColoringKnot

lemma floor {t c : ℕ} {z M H a : ℝ} (ht : 4 ≤ t) (hc : 2 ≤ c)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t)
    (hm : 1 ≤ M) (hm' : M ≤ H) (hs : t*(H/2)^t ≤ 2*a)
    (hl : H^t ≤ t*(2*a)^(t-1)) (hz' : 2*a < t*z) :
    coloring_profile_factor_test t c z M := by
  let s := 1-(c:ℝ)*z
  have hs0 : 0 < s := sub_pos.mpr hcz
  have hm0 : 0 < M := by linarith
  have hh0 : 0 < H := by linarith
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hzq : z ≤ (s+z)^t := by simpa [s] using (core ht hz hcz hcore 1)
  have hshort : H/2 < s+z := by
    by_contra! h
    have hv := pow_le_pow_left₀ (add_pos hs0 hz).le h t
    linarith only [hs,hz',mul_le_mul_of_nonneg_left (hzq.trans hv) ht0.le]
  have hlong : H < (t:ℝ)*(s+z)^(t-1) := by
    have ht1 : t-1 ≠ 0 := by omega
    have ht2 : 0 ≤ 2*a := le_trans (by positivity) hs
    have h1 := pow_lt_pow_left₀ (hz'.trans_le (mul_le_mul_of_nonneg_left hzq ht0.le)) ht2 ht1
    have h2 : H^t < ((t:ℝ)*(s+z)^(t-1))^t := by
      refine (hl.trans_lt (mul_lt_mul_of_pos_left h1 ht0)).trans_eq ?_
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm t (t-1),← mul_assoc,← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ t)]
    exact lt_of_pow_lt_pow_left₀ t (by positivity) h2
  refine ⟨0,0,1/M,0,le_rfl,le_rfl,le_rfl,by rw [one_div,inv_mul_cancel₀ hm0.ne']; simp,?_⟩
  intro b hb hbt x y X hzy hyx _ _ _ _ _ _ _
  let q := s+x
  have hqx : s+z ≤ q := add_le_add_right (hzy.trans hyx) s
  have hq := (add_pos hs0 hz).trans_le hqx
  have h2 : M*q < 2*q^2 := by
    have h : M < 2*q := by linarith
    linarith only [mul_lt_mul_of_pos_right h hq]
  have hfull : M*q < t*q^t := by
    have h := hm'.trans_lt (hlong.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_pos hs0 hz).le hqx (t-1)) ht0.le))
    rw [show (t:ℝ)*q^t=t*q^(t-1)*q by
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]]
    exact mul_lt_mul_of_pos_right h hq
  have hall : M*q < b*q^b := by
    rcases hbt.eq_or_lt with e|e
    · rwa [e]
    have h := coloring_profile_long_scalar t 2 b (by decide) hb e q 1 (M*q/t) hq
      zero_lt_one (by positivity)
      (by rw [mul_div_cancel₀ _ ht0.ne',one_pow,mul_one,Nat.cast_ofNat]; exact h2)
      (by rw [div_le_iff₀ ht0,mul_comm (q^t)]; exact hfull.le)
    rwa [one_pow,mul_one,mul_div_cancel₀ _ ht0.ne'] at h
  refine ⟨(1/M)*q⁻¹,1/M,?_,?_⟩
  · intro j _ _
    simp only [zero_mul,zero_add]
    unfold q
    exact le_of_eq (by ring)
  have hphi : ColoringHarmonic.phi (X-b*x+((b:ℝ)-1)*y) ≤ 1 := by
    by_cases h : 0 ≤ X-b*x+((b:ℝ)-1)*y
    · exact (ColoringPairs.anti h).trans (by simp [ColoringHarmonic.phi])
    rw [ColoringHarmonic.phi,if_pos (le_of_not_ge h)]
  have h1 : 1/q^b < b*((1/M)*q⁻¹) := by
    field_simp
    linarith only [hall]
  have hh := (div_le_div_of_nonneg_right hphi (pow_pos hq b).le).trans_lt h1
  simp only [zero_mul,one_mul,add_zero]
  exact ⟨hh.le,fun _ => hh⟩
end ColoringKnot

theorem coloring_profile_factor_middle {t c : ℕ} {z M : ℝ}
    (ht : 4 ≤ t) (ht' : t < 256) (hc : 2 ≤ c)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t)
    (he : ∃ x : ℕ, x < c ∧ (x:ℝ)*z = (1-((c:ℝ)-x)*z)^t)
    (hm : 1 ≤ M) (hm' : M ≤ 4/3 ∨ (5 ≤ t ∧ M ≤ 1387/1000)) :
    coloring_profile_factor_test t c z M := by
  obtain ⟨p,a,W,H,k,h0,h1,h2,hk,hk',hp,hp',hn,ha,ha',hs,hl,hw,hw1,hw2,hD,hD',hq⟩ :=
    coloring_profile_knot_data ht ht'
  have hH : M ≤ H := hm'.elim (fun h => h.trans h0) (fun h => h.2.trans (h2 h.1))
  rcases le_or_gt (t*z) (2*a) with h|h
  · have hT := ColoringKnot.radius ht hz hcz he hp hp'
    have ht2 := hn.trans_le hT
    have hhigh := coloring_profile_factor_window ht hz hcz ht2 ha ha' hw.le h hcore hw1 hw2
    exact coloring_profile_knot_test ht ht' hz hcz hcore hk hk' hm (hH.trans h1)
      (by linarith) (ColoringKnot.threshold ht h1 hn hk hT hm hH hD hD')
      (ColoringKnot.short ht hw hhigh hk
        (by linarith only [mul_le_mul_of_nonneg_left h1 hk,hk']) hH hq)
  exact ColoringKnot.floor ht hc hz hcz hcore hm hH hs hl h
