import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleSquareRootGapBudget
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.PerfectCradleQuadraticLogDeficit
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# spring_chain_low_mode_phase_bound

Topic: classical_mechanics   Node: f34f46f10f99

Provenance: helper lemma. AFTD helper for the length-dependent log deficit in OP-3551 on arXiv:2008.01685, Sections III–V.

For spectral data of a symmetric free chain with N = n+1 masses, take 1 ≤ L ≤ n, D ≥ 16384, N ≤ DL and strictly increasing squared frequencies xⱼ = 2 − 2 cos θⱼ starting at zero and below 4. Write qⱼ for the last component of mode j normalized at the first mass times cos(Nθⱼ). If qⱼ ≥ 1/2 and (1−qⱼ)(4−xⱼ) is at most both 2048/D² and 32768 L²xⱼ/D², the product of the nonzero squared frequencies plus total mass times total compliance is at most N² + 610000 NL/D².
-/

namespace CradleWindow
open Finset CradleWave
open CradleCuts hiding P
open CradleModes
noncomputable section
variable {n r L : ℕ} {x m : Vec n} {k : Fin n → ℝ}

def firstSites (r L : ℕ) := univ.filter (fun i : Fin r => i.val < L)
theorem inside (i : Fin r) : i ∈ firstSites r L ↔ i.val < L := by simp [firstSites]
theorem count (h : L ≤ r) : (firstSites r L).card = L := by
  have eq : (firstSites r L).image (fun i => i.val) = range L := by
    ext i; rw [mem_range,mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩; exact (inside j).mp hj
    · intro hi; exact ⟨⟨i,hi.trans_le h⟩, (inside _).mpr hi,rfl⟩
  have t := congrArg Finset.card eq
  rwa [card_range,card_image_of_injective _ Fin.val_injective] at t

theorem prefix_bound {f : Fin r → ℝ} (hr : 0 < r) (hf : ∀ i, 0 < f i)
    (h : L ≤ r) (hl : loss f ≤ (L:ℝ)/4) :
    L * avg f ≤ 4 * ∑ i ∈ firstSites r L, f i ∧
    (∑ i ∈ firstSites r L, f i) ≤ 3 * L * avg f := by
  let d := fun i => (Real.sqrt (f i/avg f)-1)^2
  have p := mean_pos hr hf
  have q : (∑ i ∈ firstSites r L, d i) ≤ (L:ℝ)/4 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)).trans
      ((dispersion hr hf).trans hl)
  have a (i) : 1 ≤ 2*d i + 2 * (f i / avg f) ∧ f i / avg f ≤ 2*d i + 2 := by
    unfold d
    have t := Real.sq_sqrt (div_pos (hf i) p).le
    constructor
    · nlinarith [sq_nonneg (2*Real.sqrt (f i/avg f)-1)]
    · nlinarith [sq_nonneg (Real.sqrt (f i/avg f)-2)]
  have b := sum_le_sum (s := firstSites r L) fun i _ => (a i).1
  have c := sum_le_sum (s := firstSites r L) fun i _ => (a i).2
  simp only [sum_add_distrib,sum_const,count h,nsmul_eq_mul,←mul_sum,←sum_div] at b c
  constructor
  · have z : (L:ℝ)/4 ≤ (∑ i ∈ firstSites r L, f i) / avg f := by linarith
    rw [le_div_iff₀ p] at z; linarith
  · exact (div_le_iff₀ p).mp (by linarith)

theorem bridge (u : Vec n) (hk : ∀ i, 0 < k i) (i : Fin (n+1)) (hi : i.val ≤ L) :
    (u i - u 0)^2 ≤ (∑ j ∈ firstSites n L, (k j)⁻¹) * E k u u := by
  have t (l : Fin (n+1)) : ∑ j ∈ firstSites n l.val, (u j.succ-u j.castSucc) = u l - u 0 := by
    induction l using Fin.induction with
    | zero => simp [firstSites]
    | succ l ih =>
      have e : firstSites n l.succ.val = insert l (firstSites n l.castSucc.val) := by
        ext j; rw [mem_insert,inside,inside,Fin.val_succ,Fin.val_castSucc]; omega
      rw [e,sum_insert (by simp [firstSites]),ih]; ring
  let g := fun j : Fin n => k j * (u j.succ-u j.castSucc) * (u j.succ-u j.castSucc)
  have gp (j) : 0 ≤ g j := by unfold g; rw [mul_assoc]; exact mul_nonneg (hk _).le (mul_self_nonneg _)
  have q : firstSites n i.val ⊆ firstSites n L := fun j hj => (inside _).mpr (((inside _).mp hj).trans_le hi)
  rw [←t i]
  have p : ∀ j, 0 ≤ (k j)⁻¹ := fun j => (inv_pos.mpr (hk j)).le
  apply le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul (firstSites n i.val)
    (fun j _ => p j) (fun j _ => gp j) (fun j _ => le_of_eq (by
      unfold g; rw [mul_assoc,←mul_assoc (k j)⁻¹,inv_mul_cancel₀ (hk j).ne',one_mul,sq])))
  exact mul_le_mul (sum_le_sum_of_subset_of_nonneg q fun j _ _ => p j)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => gp j)
    (sum_nonneg fun j _ => gp j) (sum_nonneg fun j _ => p j)

def response (V : Spectral x m k) (a : ℝ) (i : Fin (n+1)) :=
  ∑ j, w V j / (a + x j) * V.v i j

theorem balance (V : Spectral x m k) (hx : StrictMono x) (h0 : x 0 = 0)
    (a : ℝ) (pa : 0 < a) :
    let u := response V a
    E k u u + a*(∑ i, m i*(u i)^2) = (∑ i, m i)*u 0 := by
  intro u
  have c (i : Fin (n+1)) :
      (∑ l, spring_chain_stiffness k i l * u l) + a*m i*u i =
      if i=0 then ∑ l, m l else 0 := by
    calc
      _ = m i * ((∑ j, V.p j * V.v i j * V.v 0 j) / V.p 0) := by
        unfold u response
        simp only [mul_sum,sum_div]
        rw [sum_comm,←sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have d : (∑ l, spring_chain_stiffness k i l * (w V j/(a+x j)*V.v l j)) =
            w V j/(a+x j)*(∑ l, spring_chain_stiffness k i l*V.v l j) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have p : 0 < a+x j := add_pos_of_pos_of_nonneg pa (h0 ▸ hx.monotone (Fin.zero_le j))
        rw [d,V.col j i,V.init,w]
        field_simp [(V.pp 0).ne']
        ring
      _ = _ := by
        rw [V.orth]
        split
        · next h =>
          subst i
          have d : (∑ l, m l)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
          field_simp [(V.pp 0).ne',(V.hm 0).ne']
          linarith
        · simp
  rw [CradleMean.energy,dotProduct,mul_sum,←sum_add_distrib]
  calc
    _ = ∑ i, u i * (if i=0 then ∑ l, m l else 0) := by
      refine sum_congr rfl fun i _ => ?_
      rw [←c i]
      unfold Matrix.mulVec dotProduct; ring
    _ = _ := by simp [mul_ite,mul_comm]


theorem estimate (V : Spectral x m k) (hx : StrictMono x) (h0 : x 0 = 0)
    (pl : 0 < L) (ln : L ≤ n)
    (hm : loss m ≤ (L:ℝ)/4) (hc : loss (fun i => (k i)⁻¹) ≤ (L:ℝ)/4)
    (hv : R m k ≤ 2*((n:ℝ)+1)^2) :
    ∑ j, w V j / (1/(L:ℝ)^2 + x j) ≤ 32*L*((n:ℝ)+1) := by
  let N := (n:ℝ)+1
  let S := ∑ i, m i
  let c := fun i => (k i)⁻¹
  let f := ∑ i ∈ firstSites n L, c i
  let b := ∑ i ∈ firstSites (n+1) L, m i
  let a := 1/(L:ℝ)^2
  let u := response V a
  have pn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have nn : 0 < (n:ℝ) := by linarith
  have pN : 0 < N := by unfold N; positivity
  have ps : 0 < S := sum_pos (fun i _ => V.hm i) univ_nonempty
  have cp (i) : 0 < c i := inv_pos.mpr (V.hk i)
  have pf : 0 ≤ f := sum_nonneg fun i _ => (cp i).le
  have pa : 0 < a := by unfold a;positivity
  have pm := (prefix_bound (show 0 < n+1 by omega) V.hm (show L ≤ n+1 by omega) hm).1
  have pc := (prefix_bound (show 0 < n by omega) cp ln hc).2
  have bm : (L:ℝ)*S ≤ 4*N*b := by
    rw [avg,Nat.cast_add,Nat.cast_one] at pm
    change (L:ℝ)*(S/N) ≤ 4*b at pm
    rw [←mul_div_assoc,div_le_iff₀ pN] at pm; linarith
  have pb : 0 < b := pos_of_mul_pos_right ((mul_pos (Nat.cast_pos.mpr pl) ps).trans_le bm)
    (by positivity)
  have cf : S*f ≤ 12*L*N := by
    change f ≤ 3*L*((∑ i, c i)/(n:ℝ)) at pc
    have t : S*(∑ i, c i) ≤ 2*N^2 := hv
    calc
      _ ≤ S*(3*L*((∑ i, c i)/(n:ℝ))) := mul_le_mul_of_nonneg_left pc ps.le
      _ = 3*L*(S*(∑ i, c i))/n := by ring
      _ ≤ 3*L*(2*N^2)/n := by gcongr
      _ ≤ _ := by
        rw [div_le_iff₀ nn]
        have e : N ≤ 2*n := by unfold N; linarith
        linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ (L:ℝ)*N by positivity)]
  have u0 : u 0 = ∑ j, w V j / (a + x j) := by simp [u,response,V.init]
  have p : 0 < u 0 := by
    rw [u0]
    exact sum_pos (fun j _ => div_pos (wp V j)
      (add_pos_of_pos_of_nonneg pa (h0 ▸ hx.monotone (Fin.zero_le j)))) univ_nonempty
  have d := balance V hx h0 a pa
  have e : 0 ≤ E k u u := sum_nonneg fun i _ => by
    rw [mul_assoc]; exact mul_nonneg (V.hk _).le (mul_self_nonneg _)
  have mp (i) : 0 ≤ m i*(u i)^2 := mul_nonneg (V.hm i).le (sq_nonneg _)
  have ep : E k u u ≤ S*u 0 := by
    apply le_trans (le_add_of_nonneg_right (mul_nonneg pa.le (sum_nonneg fun i _ => mp i)))
    exact d.le
  have t : ∑ i ∈ firstSites (n+1) L, m i*(u i)^2 ≤ (L:ℝ)^2*(S*u 0) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mp i)).trans ?_
    have y : a*(∑ i, m i*(u i)^2) ≤ S*u 0 := (le_add_of_nonneg_left e).trans d.le
    unfold a at y; field_simp at y
    linarith
  have r (i : Fin (n+1)) (hi : i ∈ firstSites (n+1) L) :
      (u 0)^2 ≤ 2*(u i)^2 + 24*L*N*u 0 := by
    have h := bridge u V.hk i ((inside i).mp hi).le
    have g : f*E k u u ≤ 12*L*N*u 0 := by
      rw [mul_comm f]
      exact (mul_le_mul_of_nonneg_right ep pf).trans
        (by rw [mul_right_comm];exact mul_le_mul_of_nonneg_right cf p.le)
    linarith [h.trans g,sq_nonneg (2*u i-u 0)]
  have q : b*(u 0)^2 ≤ 2*(∑ i ∈ firstSites (n+1) L, m i*(u i)^2) + b*(24*L*N*u 0) := by
    unfold b
    rw [sum_mul,mul_sum,sum_mul,←sum_add_distrib]
    exact sum_le_sum fun i hi => by linarith only [mul_le_mul_of_nonneg_left (r i hi) (V.hm i).le]
  have v : u 0 ≤ 32*L*N := by
    apply le_of_mul_le_mul_left _ (mul_pos pb p)
    linarith only [q,t,mul_le_mul_of_nonneg_left bm (mul_pos (Nat.cast_pos.mpr pl) p).le]
  rw [u0] at v
  exact v

end
end CradleWindow


namespace CradleWindow
open Finset CradleWave
open CradleCuts hiding P
noncomputable section
variable {n L D : ℕ} {x m : Vec n} {k : Fin n → ℝ}

theorem coarse (V : Spectral x m k) (hn : 0 < n) (hx : StrictMono x) (h0 : x 0 = 0)
    (est : P x + R m k ≤ (1+2048/(D:ℝ)^2)*((n:ℝ)+1)^2) :
    loss m + loss (fun i => (k i)⁻¹) ≤ 2560*((n:ℝ)+1)/D^2 := by
  let c := fun i => (k i)⁻¹
  have cp (i) : 0 < c i := inv_pos.mpr (V.hk i)
  have z : 0 < ∏ i, m i := prod_pos fun i _ => V.hm i
  have y : 0 < ∏ i, c i := prod_pos fun i _ => cp i
  have pk : 0 < ∏ i, k i := prod_pos fun i _ => V.hk i
  have : NeZero n := ⟨hn.ne'⟩
  have q : ((∑ i, m i)/((n:ℝ)+1))^(n+1)*((∑ i, c i)/n)^n ≤
      Real.exp (2560*((n:ℝ)+1)/D^2) * ((∏ i, m i)*(∏ i, c i)) := by
    refine scalar hn (sum_pos (fun i _ => V.hm i) univ_nonempty)
      (sum_pos (fun i _ => cp i) univ_nonempty) (pp hx h0) (pp hx h0)
      zero_lt_one ?_ (one_mul _).le ?_ est
    · unfold c
      rw [prod_inv_distrib,P,mul_right_comm,←CradleMean.determinant V h0,
        mul_assoc,mul_inv_cancel₀ pk.ne',mul_one]
    · rw [one_mul]
      exact le_mul_of_one_le_left (pp hx h0).le
        (one_le_pow₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have pm := mean_pos (show 0 < n+1 by omega) V.hm
  have pc := mean_pos hn cp
  rw [←show avg m = (∑ i, m i)/((n:ℝ)+1) by simp [avg]] at q
  change (avg m)^(n+1) * (avg c)^n ≤ _ at q
  have e := Real.log_le_log (by positivity) q
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul
        (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_mul z.ne' y.ne'] at e
  change loss m + loss c ≤ _
  unfold loss
  linarith only [e]

theorem lower_product (V : Spectral x m k) (hn : 0 < n) (hx : StrictMono x) (h0 : x 0 = 0) :
    1 ≤ P x / ((n:ℝ)+1) * (R m k / (((n:ℝ)+1)*n))^n := by
  let c := fun i => (k i)⁻¹
  have cp (i) : 0 < c i := inv_pos.mpr (V.hk i)
  have pk : 0 < ∏ i, k i := prod_pos fun i _ => V.hk i
  have z : 0 < ∏ i, m i := prod_pos fun i _ => V.hm i
  have y : 0 < ∏ i, c i := prod_pos fun i _ => cp i
  have a : (∏ i, m i) ≤ (avg m)^(n+1) :=
    (Real.log_le_log_iff z (pow_pos (mean_pos (by omega) V.hm) _)).mp
      (sub_nonneg.mp (loss_nonneg (by omega) V.hm))
  have b : (∏ i, c i) ≤ (avg c)^n :=
    (Real.log_le_log_iff y (pow_pos (mean_pos hn cp) _)).mp
      (sub_nonneg.mp (loss_nonneg hn cp))
  have q := mul_le_mul a b y.le (z.le.trans a)
  have e : (∏ i, m i) * (∏ i, c i) * P x = ∑ i, m i := by
    unfold c
    rw [prod_inv_distrib,P,mul_right_comm,←CradleMean.determinant V h0,
      mul_assoc,mul_inv_cancel₀ pk.ne',mul_one]
  let S := ∑ i, m i
  have ps : 0 < S := sum_pos (fun i _ => V.hm i) univ_nonempty
  apply le_of_mul_le_mul_left _ ps
  rw [mul_one]
  refine (show S ≤ (avg m)^(n+1)*(avg c)^n*P x from e.symm.le.trans
    (mul_le_mul_of_nonneg_right q (pp hx h0).le)).trans_eq ?_
  unfold avg S c R
  push_cast
  rw [pow_succ,div_pow,div_pow,div_pow,mul_pow,mul_pow]
  field_simp

theorem product_ceiling (V : Spectral x m k) (hn : 0 < n) (hx : StrictMono x) (h0 : x 0 = 0)
    (E : ℝ) (h : P x + R m k ≤ (1+E)*((n:ℝ)+1)^2) :
    P x ≤ 2*((n:ℝ)+1) * (1+E*((n:ℝ)+1)) := by
  let N := (n:ℝ)+1
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pN : 0 < N := by unfold N; positivity
  have pm := pp hx h0
  have : NeZero n := ⟨hn.ne'⟩
  have pr : 0 < R m k := mul_pos (sum_pos (fun i _ => V.hm i) univ_nonempty)
    (sum_pos (fun i _ => inv_pos.mpr (V.hk i)) univ_nonempty)
  have e := lower_product V hn hx h0
  change 1 ≤ P x / N * (R m k / (N*n))^n at e
  have t := Real.log_nonneg e
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at t
  have z : Real.log (P x / N) ≤ P x / N / 2 := by
    have b := Real.log_le_sub_one_of_pos (show 0 < P x / N / 2 by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at b
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have c := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < R m k / (N*n) by positivity)) pn.le
  have b : 0 ≤ P x / N / 2 + n*(R m k / (N*n)-1) := by linarith
  field_simp at b
  unfold N at b
  linarith

theorem improve (V : Spectral x m k) (hn : 0 < n) (hd : 16384 ≤ D)
    (pl : 0 < L) (ln : L ≤ n) (hl : (n:ℝ)+1 ≤ D*L)
    (hx : StrictMono x) (h0 : x 0 = 0)
    (θ : Vec n) (ht : ∀ j, x j = 2-2*Real.cos (θ j)) (hu : ∀ j, x j < 4)
    (hc : ∀ j, 1/2 ≤ phase V θ j)
    (he : ∀ j, (1 - phase V θ j) * (4 - x j) ≤ 2048/(D:ℝ)^2)
    (low : ∀ j, (1 - phase V θ j) * (4 - x j) ≤
       (32768/(D:ℝ)^2)*((L:ℝ)^2*x j)) :
    P x + R m k ≤ ((n:ℝ)+1)^2 + 610000 * ((n:ℝ)+1)*L / D^2 := by
  let N := (n:ℝ)+1
  have pd : (16384:ℝ) ≤ D := by exact_mod_cast hd
  have dp : 0 < (D:ℝ) := by linarith
  have pn : 0 < N := by unfold N; positivity
  have dl : 0 < (L:ℝ) := by exact_mod_cast pl
  have er : 2048 / (D:ℝ)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have c := weighted V hn hx h0 θ ht hu hc (by positivity) er he
  have d : P x + R m k ≤ 2*N^2 :=
    c.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have dr : R m k ≤ 2*N^2 := by linarith [pp hx h0]
  have ls := coarse V hn hx h0 c
  have u : 2560*((n:ℝ)+1)/D^2 ≤ (L:ℝ)/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_right pd (mul_pos dp dl).le,mul_pos dp dl]
  have st := estimate V hx h0 pl ln
    (by linarith [loss_nonneg hn (fun i => inv_pos.mpr (V.hk i))])
    (by linarith [loss_nonneg (show 0 < n+1 by omega) V.hm]) dr
  have ht' := high V hn hx h0 θ ht hu hc
  have ph : P x ≤ 3*L*N := by
    refine (product_ceiling V hn hx h0 _ c).trans ?_
    change 2*N*(1+2048/(D:ℝ)^2*N) ≤ _
    have b : 2048/(D:ℝ)^2*N ≤ L/4 := by
      rw [div_mul_eq_mul_div]
      change 2560*N/D^2 ≤ _ at u
      exact le_trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) u
    have ol : (1:ℝ) ≤ L := by exact_mod_cast pl
    linarith only [mul_le_mul_of_nonneg_right b pn.le,mul_le_mul_of_nonneg_right ol pn.le,pn]
  have term (j) : 2 * w V j * (1-phase V θ j) / x j ≤
      (17408/(D:ℝ)^2)*(w V j/(1/(L:ℝ)^2+x j) + w V j/(4-x j)) := by
    have p := wp V j
    have r : 0 < 4-x j := sub_pos.mpr (hu j)
    by_cases hj : j = 0
    · subst j; rw [h0];simp only [div_zero];positivity
    have q : 0 < x j := h0 ▸ hx (Fin.pos_of_ne_zero hj)
    have a : (1-phase V θ j)*(4-x j)*D^2 ≤ 2048 := (le_div_iff₀ (by positivity)).mp (he j)
    have b := low j
    field_simp at b
    have h := mul_le_mul_of_nonneg_right a (show 0 ≤ (L:ℝ)^2*x j by positivity)
    field_simp
    linarith only [b,h,q]
  have z := sum_le_sum (s := univ) fun j _ => term j
  rw [←identity V hn hx h0 θ ht,←mul_sum,sum_add_distrib] at z
  have f : (∑ j, w V j/(1/(L:ℝ)^2+x j)) + (∑ j, w V j/(4-x j)) ≤ 35*L*N := by
    change _ ≤ 32*L*N at st
    linarith
  have h := z.trans (mul_le_mul_of_nonneg_left f (by positivity))
  change P x + R m k - N^2 ≤ _ at h
  change P x + R m k ≤ N^2 + 610000*N*L/D^2
  field_simp at h ⊢
  linarith only [h,mul_pos pn dl]


end
end CradleWindow

theorem spring_chain_low_mode_phase_bound{n D L : ℕ} {x m : Fin (n+1) → ℝ}
    {k : Fin n → ℝ} (V : CradleCuts.Spectral x m k) (hn : 0 < n) (hd : 16384 ≤ D)
    (pl : 0 < L) (ln : L ≤ n) (hl : (n:ℝ)+1 ≤ D*L)
    (hx : StrictMono x) (h0 : x 0 = 0)
    (θ : Fin (n+1) → ℝ) (ht : ∀ j, x j = 2-2*Real.cos (θ j)) (hu : ∀ j, x j < 4)
    (hc : ∀ j, 1/2 ≤ CradleWave.phase V θ j)
    (he : ∀ j, (1 - CradleWave.phase V θ j) * (4 - x j) ≤ 2048/(D:ℝ)^2)
    (low : ∀ j, (1 - CradleWave.phase V θ j) * (4 - x j) ≤
       (32768/(D:ℝ)^2)*((L:ℝ)^2*x j)) :
    CradleWave.P x + CradleWave.R m k ≤ ((n:ℝ)+1)^2 + 610000 * ((n:ℝ)+1)*L / D^2 := by
  exact CradleWindow.improve V hn hd pl ln hl hx h0 θ ht hu hc he low
