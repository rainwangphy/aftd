import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.C

/-!
# lu_edge_divisor_mean

Topic: graphs   Node: 13d6412b44a3

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

Uniformly for finite fields of odd characteristic, 1≤r≤n≤q, and b zero or b one with n even, sum over all nonzero K and monic degree-r D the number of reduced residues P modulo X^b D solving X^(n mod 2) P (X^floor(n/2)−P)=K. The distance from q^(r+1) is at most an absolute constant times n q^r.
-/

set_option maxHeartbeats 2800000

namespace LUPoly
open Polynomial Finset Classical LUCount
variable {F : Type} [Field F] [Fintype F] {n j m r : ℕ} {K : F}
noncomputable section


def model (n : ℕ) (K : F) (b r : ℕ) :=
  (∑ D ∈ mons F r, rho n K (X^b*D)) / (Nat.card F:ℝ)^r

theorem pref_pos (n : ℕ) (K : F) (S : Finset F[X]) (D : F[X]) :
    0 ≤ pref (rho n K) S D := prod_nonneg fun _ _ => rho_pos .. 

theorem allX (h2 : (2:F) ≠ 0) (hn : 0 < n) (hk : K ≠ 0) (l : ℕ) :
    rho n K (X^l) ≤ 2 := by
  cases l with
  | zero => rw [pow_zero,rho_one];norm_num
  | succ l => exact x_bound h2 hn hk l

theorem fullX (b : ℕ) {D : F[X]} (hd : D.Monic) (hd' : D.natDegree ≤ m) (n : ℕ) (K : F) :
    rho n K (X^b*D) = rho n K (X^(b+multiplicity X D)) * pref (rho n K) (incl F m) D := by
  have hx : (X:F[X]).Monic ∧ Irreducible (X:F[X]) := ⟨monic_X,irreducible_X⟩
  obtain ⟨E,he,hv⟩ := (fm hx hd).exists_eq_pow_mul_and_not_dvd
  have hm := (hx.1.pow (multiplicity X D)).of_mul_monic_left
    (show ((X:F[X])^multiplicity X D*E).Monic by rwa [←he])
  have hs : primeSet (incl F m) := fun p hp => allP_set F m p (mem_of_mem_erase hp)
  have hE : E ∣ D := ⟨X^multiplicity X D,he.trans (mul_comm _ _)⟩
  have f : pref (rho n K) (incl F m) D = rho n K E := by
    rw [he,pref_inv _ _ hs hx (notMem_erase _ _) _ hm]
    apply full_pref _ (rho_one n K) (rho_mul n K) _ hs hm
    intro p hp hi h
    exact mem_erase.mpr ⟨by rintro rfl;contradiction,mem_allP.mpr
      ⟨⟨hp,hi⟩,(natDegree_le_of_dvd (h.trans hE) hd.ne_zero).trans hd'⟩⟩
  rw [f]
  conv_lhs => rw [he,←mul_assoc,←pow_add]
  exact rho_mul n K _ _ (monic_X.pow _) hm (irreducible_X.coprime_iff_not_dvd.mpr hv).pow_left

theorem mass_diff (h2 : (2:F) ≠ 0) (hn : 0 < n) (hk : K ≠ 0)
    (hr : 0 < r) (hrm : r ≤ m) (b : ℕ) :
    |model n K b r - rho n K (X^b)*avg0 n K m r| ≤ 2/Nat.card F*avg0 n K m (r-1) := by
  let S := incl F m
  let G := rho n K
  let q : ℝ := Nat.card F
  have hq : 0 < q := card_posR F
  have point (D) (hD : D ∈ mons F r) :
      |G (X^b*D)-G (X^b)*pref G S D| ≤ 2*(if X^1 ∣ D then pref G S D else 0) := by
    obtain ⟨hd,hdeg⟩ := mem_mons.mp hD
    rw [show G (X^b*D)=G (X^(b+multiplicity X D))*pref G S D from
      fullX b hd (hdeg.trans_le hrm) n K,←sub_mul,abs_mul,
      abs_of_nonneg (pref_pos n K S D),pow_one]
    split
    next =>
      apply mul_le_mul_of_nonneg_right _ (pref_pos ..)
      rw [abs_le]
      constructor <;> linarith only [allX h2 hn hk b,allX h2 hn hk (b+multiplicity X D),
        rho_pos n K (X^b),rho_pos n K (X^(b+multiplicity X D))]
    next h =>
      have he : multiplicity X D=0 := multiplicity_eq_of_dvd_of_not_dvd (by simp) (by simpa)
      simp [he]
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum point)
  have hs : primeSet S := fun p hp => allP_set F m p (mem_of_mem_erase hp)
  rw [sum_sub_distrib,←mul_sum,←mul_sum,div_sum _ _ hs ⟨monic_X,irreducible_X⟩
    (notMem_erase _ _) 1 r,natDegree_X,one_mul,if_pos (show 1 ≤ r by omega)] at h
  unfold model avg0 avg
  rw [←mul_div_assoc,←sub_div,abs_div,abs_of_pos (pow_pos (card_posR F) r)]
  apply (div_le_div_of_nonneg_right h (pow_pos hq r).le).trans
  change _ ≤ 2/q*((∑ D ∈ mons F (r-1), pref G S D)/q^(r-1))
  conv_lhs =>
    arg 2
    rw [←Nat.sub_add_cancel hr,pow_succ]
  exact le_of_eq (by field_simp)

theorem absB (n : ℕ) (K : F) : |LUChi.total n K/(Nat.card F:ℝ)| ≤ 1 := by
  rw [abs_div,abs_of_pos (card_posR F),div_le_iff₀ (card_posR F),one_mul]
  exact LUChi.total_le ..

theorem E_bound (n : ℕ) (K : F) (hq : n ≤ Nat.card F) :
    |LUChi.total n K/(Nat.card F:ℝ)|+500*n/(Nat.card F:ℝ) ≤ 501 := by
  have h : (n:ℝ) ≤ Nat.card F := by exact_mod_cast hq
  have hh : 500*(n:ℝ)/(Nat.card F:ℝ) ≤ 500 := (div_le_iff₀ (card_posR F)).mpr (by linarith)
  linarith [absB n K]

theorem avg0_bound (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hm : 0 < m)
    (hmn : m ≤ n) (hq : n ≤ Nat.card F) (hrm : r ≤ m) :
    |avg0 n K m r| ≤ Real.exp 501 := by
  have e := (all_data hk n m).sub (erase_subset (X:F[X]) _)
  apply ((LUSieve.tight hm e).bound e hm r hrm).trans
  apply Real.exp_le_exp.mpr
  apply (price_upper h2 hk hn hm hmn).trans
  rw [bias1 h2 hm]
  exact E_bound n K hq

theorem mass_error (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hq : n ≤ Nat.card F)
    (hr : 0 < r) (hrn : r ≤ n) (b : ℕ) :
    |model n K b r - rho n K (X^b)*(1+LUChi.total n K/Nat.card F)| ≤
    2*Real.exp 501*((LUChi.total n K/Nat.card F)^2 + 501*n/(Nat.card F:ℝ)) := by
  let q : ℝ := Nat.card F
  have hq' : 0 < q := card_posR F
  have h := (mass_diff h2 hn hk hr hrn b).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (avg0_bound h2 hk hn hn le_rfl hq (by omega : r-1 ≤ n))) (by positivity))
  have e := (avg0_error h2 hk hn hn le_rfl hr hrn).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (E_bound n K hq)) (by positivity))
  apply (abs_sub_le _ (rho n K (X^b)*avg0 n K n r) _).trans
  rw [←mul_sub,abs_mul,abs_of_nonneg (rho_pos ..),←sub_sub]
  apply (add_le_add h (mul_le_mul (allX h2 hn hk _) e (abs_nonneg _) (by norm_num))).trans
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp 501/(Nat.card F:ℝ))
  simp only [div_eq_mul_inv] at h2' ⊢
  linarith only [h2']


def baseline (n : ℕ) (K : F) (b : ℕ) :=
  rho n K (X^b)*(1+LUChi.total n K/Nat.card F)

theorem baseline_sum (h2 : (2:F) ≠ 0) (hn : 0 < n) {b : ℕ} (hb : b ≤ c n) :
    |(∑ K : F, baseline n K b) - (Nat.card F:ℝ)| ≤ 1 := by
  have h : (∑ K : F, (1+LUChi.total n K/Nat.card F)) = (Nat.card F:ℝ) := by
    rw [sum_add_distrib,←sum_div,LUChi.total_zero h2]
    simp [Nat.card_eq_fintype_card]
  by_cases he : b=0
  · simp only [he,baseline,pow_zero,rho_one,one_mul,h,sub_self,abs_zero,zero_le_one]
  unfold LUCount.c at hb
  have hn' : n%2=0 := by omega
  have h1 (K : F) : rho n K (X^b) = 1 + LUChi.chi (0-4*K) := by
    have hd := (mem_primes.mp (MP (0:F))).2.2.trans (Module.finrank_self F).symm
    have e := rho_char h2 K n 0 (by rw [hn',pow_zero];exact one_ne_zero) hd
    rw [show b=1 by omega,pow_one]
    simpa [minpoly.eq_X_sub_C',zero_pow hn.ne',hn',LUChi.chi,add_comm] using e
  simp only [baseline,h1,add_mul,one_mul]
  rw [sum_add_distrib,h,add_sub_cancel_left]
  simp_rw [mul_add,mul_one,←mul_div_assoc]
  rw [sum_add_distrib,LUChi.centered h2,zero_add,←sum_div,abs_div,abs_of_pos (card_posR F),
    div_le_iff₀ (card_posR F),one_mul]
  exact LUChi.total_first h2 n

theorem B2_sum (h2 : (2:F) ≠ 0) (hn : 0 < n) :
    ∑ K : F, (LUChi.total n K/Nat.card F)^2 ≤ 2*(n:ℝ) := by
  simp only [div_pow,←sum_div]
  rw [div_le_iff₀ (pow_pos (card_posR F) 2)]
  exact LUChi.variance h2 hn

theorem model_sum (h2 : (2:F) ≠ 0) (hn : 0 < n) (hq : n ≤ Nat.card F)
    (hr : 0 < r) (hrn : r ≤ n) {b : ℕ} (hb : b ≤ c n) :
    |(∑ K ∈ univ.erase (0:F), model n K b r) - (Nat.card F:ℝ)| ≤
      1024*Real.exp 501*(n:ℝ) := by
  let f (K : F) := (LUChi.total n K/Nat.card F)^2+501*n/(Nat.card F:ℝ)
  have e : (∑ K : F, f K) ≤ 503*(n:ℝ) := by
    unfold f
    rw [sum_add_distrib,sum_const,card_univ,←Nat.card_eq_fintype_card,nsmul_eq_mul,
      mul_div_cancel₀ _ (card_posR F).ne']
    linarith [B2_sum h2 hn]
  have h : |(∑ K ∈ univ.erase (0:F), model n K b r) -
      ∑ K ∈ univ.erase (0:F), baseline n K b| ≤ 2*Real.exp 501*(503*(n:ℝ)) := by
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset (0:F) univ)
      (fun i _ _ => by dsimp [f];positivity))
    exact sum_le_sum (fun K hK => mass_error h2 (mem_erase.mp hK).1 hn hq hr hrn b)
  have h0 : |baseline n (0:F) b| ≤ 4 := by
    have h1 : |1+LUChi.total n (0:F)/Nat.card F| ≤ 2 :=
      (abs_add_le ..).trans (by rw [abs_one]; linarith [absB n (0:F)])
    rw [baseline,abs_mul,abs_of_nonneg (rho_pos ..)]
    apply le_trans (b:=(2:ℝ)*2) _ (by norm_num)
    apply mul_le_mul _ h1 (abs_nonneg _) (by norm_num)
    unfold LUCount.c at hb
    have hb' : b=0 ∨ b=1 := by omega
    rcases hb' with rfl|rfl
    · rw [pow_zero,rho_one];norm_num
    · have hd := (mem_primes.mp (MP (0:F))).2.2.trans (Module.finrank_self F).symm
      have hm : n%2=0 := by omega
      have hh := rho_char h2 (0:F) n 0 (by rw [hm,pow_zero];exact one_ne_zero) hd
      rw [pow_one]
      simp [minpoly.eq_X_sub_C',zero_pow hn.ne',LUChi.at_zero] at hh
      linarith
  rw [sum_erase_eq_sub (f:=fun K => baseline n K b) (mem_univ _)] at h
  have ha : 1 ≤ Real.exp 501 * (n:ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (by exact_mod_cast hn)
  rw [abs_le]
  constructor <;> linarith only [ha,abs_le.mp h,abs_le.mp (baseline_sum h2 hn hb),abs_le.mp h0]

theorem model_zero (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (b : ℕ) :
    model n K b 0 ≤ 2 := by
  have hs : mons F 0 = {1} := by
    ext D
    rw [mem_singleton,mem_mons]
    exact ⟨fun hh => hh.1.natDegree_eq_zero.mp hh.2,
      by rintro rfl;exact ⟨monic_one,natDegree_one⟩⟩
  rw [model,hs,sum_singleton,mul_one,pow_zero,div_one]
  exact allX h2 hn hk _

theorem layer_model (n r : ℕ) (K : F) :
    ((layer n K (r+c n)).card:ℝ) = model n K (c n) r * (Nat.card F:ℝ)^r := by
  have H : ∀ w ∈ layer n K (r+c n), w.1 ∈ mons F r := by
    intro w hw
    have h := mem_layer.mp hw
    exact mem_mons.mpr ⟨h.mon,Nat.add_right_cancel h.size⟩
  have h (D) (hD : D ∈ mons F r) :
      ((layer n K (r+c n)).filter fun w => w.1=D).card = (solutions n K (X^(c n)*D)).card := by
    obtain ⟨hd,hdeg⟩ := mem_mons.mp hD
    have hm := ((monic_X.pow (c n)).mul hd).ne_zero
    refine card_bij (fun w _ => w.2) ?_ ?_ ?_
    · rintro ⟨A,P⟩ ha
      obtain ⟨ha,e⟩ := mem_filter.mp ha
      change A=D at e
      subst A
      have hh := mem_layer.mp ha
      rw [mem_sol hm,sizeX hd,hdeg]
      exact ⟨hh.low,hh.div⟩
    · intro v hv w hw e
      exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) e
    · intro P hP
      rw [mem_sol hm,sizeX hd,hdeg] at hP
      exact ⟨(D,P),mem_filter.mpr ⟨mem_layer.mpr ⟨hd,by simp [hdeg],hP.1,hP.2⟩,rfl⟩,rfl⟩
  have hc := sum_fiberwise_of_maps_to H (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hc
  rw [model,div_mul_cancel₀ _ (pow_ne_zero r (card_posR F).ne'),←hc,sum_congr rfl h,Nat.cast_sum]
  rfl


def amount (n : ℕ) (K : F) (b r : ℕ) :=
  ∑ D ∈ mons F r, (solutions n K (X^b*D)).card

def population (F : Type) [Field F] [Fintype F] (n b r : ℕ) :=
  ∑ K ∈ univ.erase (0:F), amount n K b r

theorem amount_eq (n : ℕ) (K : F) (b r : ℕ) :
    (amount n K b r : ℝ) = model n K b r * (Nat.card F:ℝ)^r := by
  rw [amount,Nat.cast_sum,model,div_mul_cancel₀ _ (pow_ne_zero r (card_posR F).ne')]
  rfl

theorem population_zero (h2 : (2:F) ≠ 0) (hn : 0 < n) (b : ℕ) :
    population F n b 0 ≤ 2*Nat.card F := by
  have h (K : F) (hk : K ∈ univ.erase (0:F)) : amount n K b 0 ≤ 2 := by
    have hh : (amount n K b 0:ℝ) ≤ 2 := by
      rw [amount_eq,pow_zero,mul_one]
      exact model_zero h2 (mem_erase.mp hk).1 hn _
    exact_mod_cast hh
  apply (sum_le_sum h).trans
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Nat.card_eq_fintype_card]
  omega

theorem amount_layer (n r : ℕ) (K : F) :
    (layer n K (r+c n)).card = amount n K (c n) r := by
  have h := layer_model n r K
  rw [←amount_eq] at h
  exact_mod_cast h

theorem calcdist {u v d : ℕ} (h : |(u:ℝ)-(v:ℝ)| ≤ d) : Nat.dist u v ≤ d := by
  have h1 : (u:ℝ) ≤ (v:ℝ)+d := by linarith [abs_le.mp h]
  have h2 : (v:ℝ) ≤ (u:ℝ)+d := by linarith [abs_le.mp h]
  have h3 : u ≤ v+d := by exact_mod_cast h1
  have h4 : v ≤ u+d := by exact_mod_cast h2
  unfold Nat.dist;omega

theorem mean (h2 : (2:F) ≠ 0) (hn : 0 < n) (hq : n ≤ Nat.card F)
    (hr : 0 < r) (hrn : r ≤ n) {b : ℕ} (hb : b ≤ c n) {a : ℕ} (ha : 1024*Real.exp 501 ≤ a) :
    Nat.dist (population F n b r) (Nat.card F ^ (r+1)) ≤ a*n*Nat.card F^r := by
  apply calcdist
  rw [population,Nat.cast_sum]
  simp_rw [amount_eq]
  rw [←sum_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,pow_succ',←sub_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Nat.card F:ℝ)^r)]
  exact mul_le_mul_of_nonneg_right ((model_sum h2 hn hq hr hrn hb).trans
    (mul_le_mul_of_nonneg_right ha (by positivity))) (by positivity)


end
end LUPoly

theorem lu_edge_divisor_mean :
    ∃ a : ℕ, 0 < a ∧ ∀ (F : Type) [Field F] [Fintype F], (2:F) ≠ 0 →
      ∀ n : ℕ, 0 < n → n ≤ Nat.card F → ∀ r b : ℕ, 0 < r → r ≤ n → b ≤ LUCount.c n →
      Nat.dist (LUPoly.population F n b r) (Nat.card F^(r+1)) ≤ a*n*Nat.card F^r := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1024*Real.exp 501)
  exact ⟨a,by exact_mod_cast (show (0:ℝ) < (a:ℝ) by exact lt_trans (by positivity) ha),
    fun _ _ _ h2 _ hn hq _ _ hr hrn hb => LUPoly.mean h2 hn hq hr hrn hb ha.le⟩
