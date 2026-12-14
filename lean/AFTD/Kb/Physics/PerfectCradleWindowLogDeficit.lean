import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainLowModePhaseBound
import AFTD.Kb.Physics.CradleRoundingMonotoneCorrection
import AFTD.Kb.Physics.PerfectCradleQuadraticLogDeficit
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.PerfectCradleArithmeticGeometricBound
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Tcs.G

/-!
# perfect_cradle_window_log_deficit

Topic: classical_mechanics   Node: a44c1bea9916

Provenance: original. Related work: AFTD partial result for OP-3551, proposed here on arXiv:2008.01685, Sections III–V. The paper reconstructs positive mirror chains with prescribed odd gaps. AFTD had a bound with exponent 2560 N/D² for N masses. Here L can be the ceiling of the larger of N/D and (ND)^(1/3). The estimate bounds the combined dispersion and allows exceptional components.

For any positive natural numbers n,L and odd natural number D ≥ 16384 with n+1 ≤ DL and D(n+1) ≤ L³, there exist n+1 positive masses m and n positive spring constants k forming a reflection-symmetric free chain with frequencies starting at zero and odd integer gaps at most D. Writing cᵢ = 1/kᵢ and using bars for arithmetic means, (bar m)^(n+1) (bar c)^n ≤ exp(626384 L/D²) (∏ᵢ mᵢ)(∏ᵢ cᵢ).
-/

namespace CradleWindow
open Finset CradleWave
open CradleCuts hiding P
open CradleMean
noncomputable section
variable {n N L D : ℕ}

theorem error_bound {i : ℕ} (hi : i < N) (pl : 0 < L) (hd : 128 ≤ D)
    (hL : (D:ℝ)*N ≤ (L:ℝ)^3)
    {u : ℝ} (upper : u ≤ i*t N)
    (lower : (1-8/((D:ℝ)*N))*Real.sin (i*t N) ≤ u)
    (near : |u - Real.sin (i*t N)| ≤ 2*t N / D) :
    N*|u - Real.sin (i*t N)| ≤ 16*L*(2*u)/D := by
  have pn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have np : 0 < (N:ℝ) := by linarith
  have pd : (128:ℝ) ≤ D := by exact_mod_cast hd
  have dp : 0 < (D:ℝ) := by linarith
  have ol : (1:ℝ) ≤ L := by exact_mod_cast pl
  have ip := Nat.cast_nonneg (α := ℝ) i
  have b : t N ≤ 2/(N:ℝ) := by
    unfold t; field_simp; linarith [Real.pi_lt_four]
  have ib : (i:ℝ)*t N ≤ 2*i/(N:ℝ) := by
    rw [mul_comm (2:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left b ip
  obtain ⟨l,r,_⟩ := angle hi
  have s := Real.mul_le_sin l r.le
  rw [show 2/Real.pi*(i*t N) = (i:ℝ)/N by unfold t;field_simp] at s
  have c : 1/2 ≤ 1 - 8/((D:ℝ)*N) := by
    have d : 8/((D:ℝ)*N) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have v : (i:ℝ)/N ≤ 2*u := by
    linarith [mul_le_mul c s (by positivity) (by linarith)]
  refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left v (show 0 ≤ (16:ℝ)*L by positivity)) dp.le)
  by_cases q : (i:ℝ)*L ≤ N
  · rw [←abs_of_pos np,←abs_mul,abs_le]
    simp only [abs_of_pos np]
    constructor
    · have w : Real.sin (i*t N) ≤ 2*i/N := (Real.sin_le l).trans ib
      have g := mul_le_mul_of_nonneg_left w (show 0 ≤ 8/((D:ℝ)*N) by positivity)
      have e : Real.sin (i*t N)-u ≤ 8/((D:ℝ)*N)*(2*i/N) := by linarith
      have z := mul_le_mul_of_nonneg_left e np.le
      field_simp at z ⊢
      linarith only [z,mul_le_mul_of_nonneg_right ol ip]
    · have w := Real.sin_ge_sub_cube l
      have z : u - Real.sin (i*t N) ≤ (2*i/(N:ℝ))^3/6 := by
        linarith only [w,upper,pow_le_pow_left₀ l ib 3]
      refine (mul_le_mul_of_nonneg_left z np.le).trans ?_
      have g : (D:ℝ)*i^2 ≤ N*L := by
        apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)^2 by positivity)
        linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q 2) dp.le,
          mul_le_mul_of_nonneg_right hL np.le]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right g ip,show 0 ≤ (N:ℝ)*L*i by positivity]
  · refine (mul_le_mul_of_nonneg_left near np.le).trans ?_
    field_simp at b ⊢
    linarith only [mul_le_mul_of_nonneg_right b np.le,q,np]

theorem low_phase {i : ℕ} (hi : i < N) (pl : 0 < L) (hd : 128 ≤ D)
    (hL : (D:ℝ)*N ≤ (L:ℝ)^3)
    (a : ℝ) (pa : 0 ≤ a) (ua : a < Real.pi/2)
    (upper : Real.sin a ≤ i*t N)
    (lower : (1-8/((D:ℝ)*N))*Real.sin (i*t N) ≤ Real.sin a)
    (near : |Real.sin a - Real.sin (i*t N)| ≤ 2*t N / D) :
    (1 - Real.cos (2*N*(a-i*t N))) * (4 - (2 * Real.sin a)^2) ≤
      (32768/(D:ℝ)^2) * ((L:ℝ)^2*(2*Real.sin a)^2) := by
  have b := error_bound hi pl hd hL upper lower near
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨l,r,_⟩ := angle hi
  have cp : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],ua.le⟩
  have cq : 0 ≤ Real.cos (i*t N) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],r.le⟩
  let z := 2*N*(a-i*t N)
  have w : |z| * Real.cos a ≤ 128*L*(2*Real.sin a)/D := by
    unfold z
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)*N),mul_assoc]
    have v := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right cq) (abs_nonneg (a-i*t N))).trans
      (trig a _ pa ua.le l r.le)
    refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℝ)*N)).trans ?_
    field_simp at b ⊢
    linarith
  have k := pow_le_pow_left₀ (by positivity) w 2
  rw [mul_pow,sq_abs,div_pow] at k
  change (1 - Real.cos z) * _ ≤ _
  rw [show 4-(2*Real.sin a)^2 = 4*Real.cos a^2 by nlinarith [Real.sin_sq_add_cos_sq a]]
  calc
    _ ≤ 2*((128*L*(2*Real.sin a))^2 / D^2) := by
      linarith only [mul_le_mul_of_nonneg_right
        (Real.one_sub_sq_div_two_le_cos (x := z)) (sq_nonneg (Real.cos a)),k]
    _ = _ := by ring


theorem tail_product {B : ℕ} (hb : B < n+1)
    (c : D*(((n+1:ℕ):ℝ)-B-1) ≤ 32*((n+1:ℕ):ℝ))
    (hl : ((n+1:ℕ):ℝ) ≤ D*L) (dp : 0 < (D:ℝ))
    (ρ : Fin (n+1) → ℝ) (one : ∀ i, i.val ≤ B → ρ i = 1)
    (rb : ∀ i, 1 ≤ ρ i ∧ ρ i ≤ 1+256/(D:ℝ)^2) :
    ∏ j ∈ univ.erase 0, (ρ j)^2 ≤ Real.exp (16384*(L:ℝ)/D^2) := by
  let I := firstSites (n+1) (B+1)
  have q : I.card = B+1 := count hb
  have cr : ((univ \ I).card:ℝ) ≤ 32*L := by
    have k : I.card + (univ \ I).card = n+1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega
    have e : (B:ℝ)+1+(univ \ I).card = ((n+1:ℕ):ℝ) := by rw [q] at k;exact_mod_cast k
    apply le_of_mul_le_mul_left _ dp
    rw [show ((univ \ I).card:ℝ) = ((n+1:ℕ):ℝ)-B-1 by linarith]
    linarith
  have rp (j) : 0 < ρ j := lt_of_lt_of_le zero_lt_one (rb j).1
  rw [prod_erase _ (f := fun i => (ρ i)^2) (show (ρ 0)^2 = 1 by rw [one 0 (by simp),one_pow])]
  have pi : 0 < ∏ j, (ρ j)^2 := prod_pos fun j _ => sq_pos_of_pos (rp _)
  rw [←Real.log_le_log_iff pi (Real.exp_pos _),Real.log_exp,
    Real.log_prod (fun j _ => (sq_pos_of_pos (rp _)).ne')]
  rw [←sum_sdiff (subset_univ I)]
  have h : ∑ j ∈ I, Real.log ((ρ j)^2) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have v := (inside j).mp hj
    rw [one j (by omega),one_pow,Real.log_one]
  rw [h,add_zero]
  calc
    _ ≤ ∑ _j ∈ univ \ I, (512/(D:ℝ)^2) := by
      refine sum_le_sum fun j _ => ?_
      rw [Real.log_pow,show (512:ℝ)/D^2 = 2*(256/D^2) by ring]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (rp j),(rb j).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
      linarith

theorem fine_normal (n D K : ℕ) (hn : 1 ≤ n) (hd : 128 ≤ D) (odd : Odd D)
    (hl : ((n+1:ℕ):ℝ) ≤ D*K) :
    ∃ (f u ρ : Fin (n+1) → ℝ) (S : ℝ), 0 < S ∧ f 0 = 0 ∧
      (∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f i.succ - f i.castSucc = r) ∧
      StrictMono u ∧ (∀ i, 0 ≤ u i ∧ u i < 1) ∧
      Monotone ρ ∧ (∀ i, 1 ≤ ρ i ∧ ρ i ≤ 1 + 256 / (D:ℝ)^2) ∧
      (∀ i, f i = ρ i * S * (2*u i)) ∧
      (∏ j ∈ univ.erase 0, (ρ j)^2) ≤ Real.exp (16384*(K:ℝ)/D^2) ∧
      (∀ i, u i ≤ i.val*t (n+1) ∧
        (1-8/((D:ℝ)*((n+1:ℕ):ℝ)))*Real.sin (i.val*t (n+1)) ≤ u i) ∧
      ∀ i, u i = Real.sin (i.val * t (n+1)) ∨
        (32*((n+1:ℕ):ℝ) ≤ D*(((n+1:ℕ):ℝ)-i.val) ∧
        |u i - Real.sin (i.val * t (n+1))| ≤ 2*t (n+1) / D) := by
  let N := n+1
  have pn : 2 ≤ N := by unfold N; omega
  have pd : 0 < (D:ℝ) := by exact_mod_cast odd.pos
  obtain ⟨B,hb,nb,c,c'⟩ := choose_cut pn hd
  obtain ⟨f,h0,g,b,r⟩ := round pn hd odd hb nb c c'
  have bp : 0 < B := by omega
  have pt := tp (show 0 < N by omega)
  have yp : 0 < y N B := lt_of_lt_of_le (by positivity) (y_bounds hb).1
  let L := f B / y N B
  have dl : D ≤ L := (le_div_iff₀ yp).mpr (b B le_rfl).1
  have pl := pd.trans_le dl
  let z := fun i => if i ≤ B then f i else L * y N i
  let ρ := fun i => if i ≤ B then (1:ℝ) else f i / y N i / L
  have za (i) (hi : i ≤ B) : z i = f i := if_pos hi
  have zb (i) (hi : B ≤ i) : z i = L * y N i := by
    rcases hi.eq_or_lt with e|e
    · subst i; rw [za _ le_rfl,show L = _ from rfl,div_mul_cancel₀ _ yp.ne']
    exact if_neg e.not_ge
  have inc (i) (hi : i+1 < N) : z i < z (i+1) := by
    by_cases h : i+1 ≤ B
    · rw [za _ (by omega),za _ h]
      obtain ⟨v,l,_,d⟩ := g i hi
      exact sub_pos.mp (d.symm ▸ (Nat.cast_pos (α := ℝ)).mpr l.pos)
    rw [zb _ (by omega),zb _ (by omega)]
    exact mul_lt_mul_of_pos_left (y_up hi).1 pl
  have sm : StrictMono (fun i : Fin (n+1) => z i.val) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i; exact inc i.val (by unfold N;omega)
  have iz : z 0 = 0 := (za _ (Nat.zero_le _)).trans h0
  have zp (i : Fin (n+1)) : 0 ≤ z i.val := by
    have l : z 0 ≤ z i.val := sm.monotone (Fin.zero_le i)
    rwa [iz] at l
  have rs (i) (hi : i < N) : 1 ≤ ρ i ∧ ρ i ≤ 1+256/(D:ℝ)^2 := by
    unfold ρ
    split
    · exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    · next h =>
      obtain ⟨l,u⟩ := r B i le_rfl (by omega) hi
      rw [le_div_iff₀ pl,one_mul,div_le_iff₀ pl,add_mul,one_mul]
      refine ⟨l,u.trans (add_le_add le_rfl ?_)⟩
      calc
        _ = 256 / (D:ℝ)^2 * D := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left dl (by positivity)
  have rm (i j) (l : i ≤ j) (h : j < N) : ρ i ≤ ρ j := by
    by_cases q : i ≤ B
    · rw [show ρ i = 1 from if_pos q]
      exact (rs j h).1
    unfold ρ
    rw [if_neg q,if_neg (by omega)]
    exact div_le_div_of_nonneg_right (r i j (by omega) l h).1 pl.le
  let u := fun i => t N * z i / L
  have eq (i) (hi : B ≤ i) : u i = Real.sin (i * t N) := by
    unfold u
    rw [zb i hi,show y N i = Real.sin (i * t N)/t N from rfl]
    field_simp
  have us : StrictMono (fun i : Fin (n+1) => u i.val) :=
    fun _ _ h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sm h) pt) pl
  refine ⟨fun i => f i.val,fun i => u i.val,fun i => ρ i.val,L/(2*t N),
    by positivity,h0,fun i => g i.val (by unfold N;omega),us,?_,
    fun i j l => rm _ _ l j.isLt,fun i => rs _ i.isLt,?_,?_,?_,?_⟩
  · intro i
    have q (j) (h : j < N) : Real.sin (j*t N) < 1 := by
      obtain ⟨l,d,_⟩ := angle h
      rw [←Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos],d.le⟩
        ⟨by linarith [Real.pi_pos],le_rfl⟩ d
    change 0 ≤ u i.val ∧ u i.val < 1
    refine ⟨div_nonneg (mul_nonneg pt.le (zp i)) pl.le,?_⟩
    by_cases h : B ≤ i.val
    · rw [eq _ h]; exact q _ i.isLt
    have w : u i.val ≤ u B :=
      us.monotone (show i ≤ (⟨B,hb⟩ : Fin (n+1)) from Fin.le_def.mpr (by simp;omega))
    exact w.trans_lt ((eq B le_rfl).trans_lt (q B hb))
  · intro i
    change f i.val = ρ i.val * (L/(2*t N)) * (2*u i.val)
    by_cases h : i.val ≤ B
    · rw [show ρ i.val = 1 from if_pos h]
      unfold u
      rw [za _ h]
      field_simp
    rw [eq i.val (by omega),show ρ i.val = f i.val/y N i.val/L from if_neg h,
      show y N i.val = Real.sin (i.val*t N)/t N from rfl]
    have v : 0 < Real.sin (i.val*t N) := by
      have l := (angle (show i.val < N from i.isLt)).2.1
      have pi : 0 < i.val := by omega
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    field_simp
  · exact tail_product hb c' hl pd _ (fun i h => if_pos h) (fun i => rs i.val i.isLt)
  · intro i
    have nn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have p : 0 ≤ Real.sin (i.val*t N) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by linarith [(angle (show i.val < N from i.isLt)).2.1,Real.pi_pos])
    change u i.val ≤ i.val*t N ∧ (1-8/((D:ℝ)*N))*Real.sin (i.val*t N) ≤ u i.val
    by_cases h : B ≤ i.val
    · rw [eq i.val h]
      exact ⟨Real.sin_le (by positivity),mul_le_of_le_one_left p (by
        linarith [show (0:ℝ) ≤ 8/((D:ℝ)*N) by positivity])⟩
    have ij : i.val ≤ B := by omega
    have yb : (N:ℝ) ≤ 4*y N B := by
      have ne : (N:ℝ) ≤ 2*B := by exact_mod_cast nb
      linarith [(y_bounds hb).1]
    have ld : L ≤ D+8/(N:ℝ) := by
      unfold L
      rw [div_le_iff₀ yp,add_mul]
      exact (b B le_rfl).2.trans (add_le_add le_rfl (by field_simp;linarith))
    have ub : f i.val ≤ (D:ℝ)*i.val := by
      have t (j) (hj : j < N) : f j ≤ (D:ℝ)*j := by
        induction j with
        | zero => simp [h0]
        | succ j ih =>
          obtain ⟨r,_,v,e⟩ := g j hj
          have q : (r:ℝ) ≤ D := by exact_mod_cast v
          push_cast
          linarith [ih (by omega)]
      exact t _ i.isLt
    unfold u
    rw [za _ ij]
    constructor
    · rw [div_le_iff₀ pl]
      linarith only [mul_le_mul_of_nonneg_left (ub.trans
        (mul_le_mul_of_nonneg_right dl (Nat.cast_nonneg i.val))) pt.le]
    · have w : (1-8/((D:ℝ)*N))*L ≤ D := by
        rw [sub_mul,one_mul]
        have e : 8/((D:ℝ)*N) * D = 8/(N:ℝ) := by field_simp
        linarith only [e,ld,mul_le_mul_of_nonneg_left dl (by positivity : 0 ≤ 8/((D:ℝ)*N))]
      rw [le_div_iff₀ pl]
      have q := (b i.val ij).1
      rw [show y N i.val = Real.sin (i.val*t N)/t N from rfl,←mul_div_assoc,div_le_iff₀ pt] at q
      linarith only [q,mul_le_mul_of_nonneg_right w p]
  · intro i
    change u i.val = Real.sin (i.val*t N) ∨ _
    by_cases h : B ≤ i.val
    · exact Or.inl (eq i.val h)
    right
    have ij : i.val ≤ B := by omega
    have ym (j) (h : i.val ≤ j) (v : j < N) : y N i.val ≤ y N j := by
      induction j,h using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (ih (by omega)).trans (y_up v).1.le
    have yl := ym B ij hb
    have yi : 0 ≤ y N i.val := (le_trans (by positivity) (y_bounds i.isLt).1)
    have d : 0 ≤ L - D := sub_nonneg.mpr dl
    have e : (L-D)*y N i.val ≤ 2 := by
      apply (mul_le_mul_of_nonneg_left yl d).trans
      rw [sub_mul,show L * y N B = f B from div_mul_cancel₀ _ yp.ne']
      linarith [(b B le_rfl).2]
    have a : |f i.val - L*y N i.val| ≤ 2 := by
      apply abs_le.mpr
      constructor <;> linarith [(b i.val ij).1,(b i.val ij).2,mul_nonneg d yi]
    have l : (i.val:ℝ) ≤ B := by exact_mod_cast ij
    refine ⟨c.trans (mul_le_mul_of_nonneg_left (by linarith) pd.le),?_⟩
    have ze : u i.val - Real.sin (i.val*t N) = t N * (f i.val - L*y N i.val)/L := by
      unfold u
      rw [za _ ij,show y N i.val = Real.sin (i.val*t N)/t N from rfl]
      field_simp
    change |u i.val - Real.sin (i.val*t N)| ≤ 2*t N / D
    rw [ze,abs_div,abs_mul,abs_of_pos pl,abs_of_pos pt]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*t N) pd dl)
    rw [mul_comm (2:ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a pt.le) pl.le


theorem fine_approx {x m : Vec n} {k : Fin n → ℝ} (V : Spectral x m k) (hn : 1 ≤ n) (hd : 16384 ≤ D)
    (pl : 0 < L) (ln : L ≤ n) (hl : (n:ℝ)+1 ≤ D*L)
    (hL : (D:ℝ)*((n+1:ℕ):ℝ) ≤ (L:ℝ)^3)
    (hx : StrictMono x) (h0 : x 0 = 0) (u : Vec n)
    (ub : ∀ j, 0 ≤ u j ∧ u j < 1) (xx : ∀ j, x j = (2*u j)^2)
    (bound : ∀ i, u i ≤ i.val*t (n+1) ∧
        (1-8/((D:ℝ)*((n+1:ℕ):ℝ)))*Real.sin (i.val*t (n+1)) ≤ u i)
    (ap : ∀ i, u i = Real.sin (i.val * t (n+1)) ∨
        (32*((n+1:ℕ):ℝ) ≤ D*(((n+1:ℕ):ℝ)-i.val) ∧
        |u i - Real.sin (i.val * t (n+1))| ≤ 2*t (n+1) / D)) :
    P x + R m k ≤ ((n:ℝ)+1)^2 + 610000*((n:ℝ)+1)*L/D^2 := by
  have hd0 : 128 ≤ D := by omega
  let a := fun i => Real.arcsin (u i)
  let θ := fun i => 2*a i
  have pd : (128:ℝ) ≤ D := by exact_mod_cast hd0
  have pos : 0 < (D:ℝ) := by linarith
  have b (i) : Real.sin (a i) = u i :=
    Real.sin_arcsin (by linarith [(ub i).1]) (ub i).2.le
  have e (i) : x i = 2-2*Real.cos (θ i) := by
    rw [xx]
    unfold θ
    rw [Real.cos_two_mul_eq_one_sub,b]; ring
  have r (i) : 1/2 ≤ phase V θ i ∧
      (1-phase V θ i)*(4-x i) ≤ 2048/(D:ℝ)^2 ∧
      (1-phase V θ i)*(4-x i) ≤ (32768/(D:ℝ)^2)*((L:ℝ)^2*x i) := by
    have w : phase V θ i =
        Real.cos (2*((n+1:ℕ):ℝ)*(a i - i.val * t (n+1))) := by
      rw [phase,parity V hx,C]
      have z : 0 < ((n+1:ℕ):ℝ) := by positivity
      rw [show 2*((n+1:ℕ):ℝ)*(a i - i.val * t (n+1)) =
          ((n+1:ℕ):ℝ)*θ i - i.val*Real.pi by unfold θ t;field_simp,
        Real.cos_sub,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi]
      ring
    have r := phase_bound (show 0 < n+1 by omega) hd0 i.isLt (a i)
      (Real.arcsin_nonneg.mpr (ub i).1) (Real.arcsin_lt_pi_div_two.mpr (ub i).2)
      (by
        rcases ap i with q|q
        · left
          obtain ⟨l,h,_⟩ := angle i.isLt
          unfold a
          rw [q,Real.arcsin_sin (by linarith [Real.pi_pos]) h.le]
        · right; rw [b]; exact q)
    have lo := low_phase i.isLt pl hd0 hL (a i)
      (Real.arcsin_nonneg.mpr (ub i).1) (Real.arcsin_lt_pi_div_two.mpr (ub i).2)
      (by rw [b]; exact (bound i).1) (by rw [b]; exact (bound i).2)
      (by
        rw [b]
        rcases ap i with q|q
        · rw [q,sub_self,abs_zero]
          have u := tp (show 0 < n+1 by omega)
          positivity
        · exact q.2)
    rw [b] at r lo
    rw [w,xx]
    exact ⟨r.1,r.2,lo⟩
  refine spring_chain_low_mode_phase_bound V hn hd pl ln hl hx h0 θ e (fun i => ?_)
    (fun i => (r i).1) (fun i => (r i).2.1) (fun i => (r i).2.2)
  nlinarith [(ub i).1,(ub i).2,xx i]

end
end CradleWindow

namespace CradleWindow
theorem fine_scalar {n D L : ℕ} (hn : 0 < n) {S T Q P₁ P₂ U A : ℝ}
    (ps : 0 < S) (pt : 0 < T) (p₁ : 0 < P₁) (p₂ : 0 < P₂) (pa : 0 < A)
    (ident : Q*P₁ = S) (lo : A*(S*T) ≤ U)
    (hi : P₁ ≤ (A^n*P₂)*Real.exp (16384*(L:ℝ)/D^2))
    (est : P₂ + U ≤ ((n:ℝ)+1)^2 + 610000*((n:ℝ)+1)*L/D^2) :
    (S/((n:ℝ)+1))^(n+1) * (T/n)^n ≤
      Real.exp (626384*(L:ℝ)/D^2) * Q := by
  let N := (n:ℝ)+1
  let d := Real.exp (16384*(L:ℝ)/D^2)
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pN : 0 < N := by unfold N; positivity
  have pu : 0 < U := (mul_pos pa (mul_pos ps pt)).trans_le lo
  have pd : 0 < d := by unfold d; positivity
  have l : P₂ / N * (U/(N*n))^n * d ≤ Real.exp (626384*(L:ℝ)/D^2) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_mul
        (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow,show Real.log d = _ from Real.log_exp _]
    push_cast
    have a := Real.log_le_sub_one_of_pos (div_pos p₂ pN)
    have b := Real.log_le_sub_one_of_pos (div_pos pu (mul_pos pN pn))
    have eq : (P₂ / N - 1) + n * (U / (N*n) - 1) = (P₂+U)/N - N := by
      field_simp
      unfold N
      ring
    have f : (P₂+U)/N ≤ N+610000*L/D^2 := by
      rw [div_le_iff₀ pN]
      exact est.trans_eq (by unfold N;ring)
    calc
      _ ≤ (P₂+U)/N-N + 16384*L/D^2 := by
        linarith only [eq,a,mul_le_mul_of_nonneg_left b pn.le]
      _ ≤ N+610000*L/D^2-N + 16384*L/D^2 := by linarith
      _ = _ := by ring
  have v : S*T ≤ U/A := (le_div_iff₀ pa).mpr (by rwa [mul_comm])
  apply (mul_le_mul_iff_left₀ p₁).mp
  calc
    _ = (S*T)^n*P₁*(S/(N^(n+1)*(n:ℝ)^n)) := by
      change (S/N)^(n+1)*(T/n)^n*P₁ = _
      rw [pow_succ,div_pow,mul_pow,div_pow,pow_succ]
      field_simp
    _ ≤ (U/A)^n*(A^n*P₂*d)*(S/(N^(n+1)*(n:ℝ)^n)) := by
      change P₁ ≤ A^n*P₂*d at hi
      gcongr
    _ = (P₂ / N * (U/(N*n))^n * d) * S := by
      rw [div_pow,div_pow,mul_pow,pow_succ]
      field_simp <;> ring
    _ ≤ _ := by rw [mul_assoc _ Q P₁,ident]; exact mul_le_mul_of_nonneg_right l ps.le

end CradleWindow

theorem perfect_cradle_window_log_deficit(n D L : ℕ) (hn : 1 ≤ n)
    (odd : Odd D) (hd : 16384 ≤ D)
    (pl : 0 < L) (hl : n+1 ≤ D*L) (hL : D*(n+1) ≤ L^3) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      ((∑ i, m i) / ((n:ℝ)+1))^(n+1) * ((∑ i, (k i)⁻¹)/n)^n ≤
        Real.exp (626384*(L:ℝ)/D^2) * ((∏ i, m i) * ∏ i, (k i)⁻¹) := by
  have hd0 : 128 ≤ D := by omega
  have p : 0 < (D:ℝ) := by exact_mod_cast odd.pos
  by_cases q : n+1 ≤ L
  · obtain ⟨m,k,h,e⟩ := perfect_cradle_quadratic_log_deficit n D hn odd hd0
    refine ⟨m,k,h,e.trans ?_⟩
    have b : 0 < ∏ i, m i := Finset.prod_pos (fun i _ => h.1 i)
    have c : 0 < ∏ i, (k i)⁻¹ := Finset.prod_pos (fun i _ => inv_pos.mpr (h.2.1 i))
    have d : (n:ℝ)+1 ≤ L := by exact_mod_cast q
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))) (mul_pos b c).le
  have l : ((n+1:ℕ):ℝ) ≤ D*L := by exact_mod_cast hl
  have r : (D:ℝ)*((n+1:ℕ):ℝ) ≤ (L:ℝ)^3 := by exact_mod_cast hL
  obtain ⟨f,u,ρ,S,ps,h0,g,us,ub,rh,rb,eq,tail,bd,ap⟩ :=
    CradleWindow.fine_normal n D L hn hd0 odd l
  let x := fun j => (f j)^2
  let y := fun j => (2*u j)^2
  have rp (i) : 0 < ρ i := lt_of_lt_of_le zero_lt_one (rb i).1
  have x0 : x 0 = 0 := by simp [x,h0]
  have y0 : y 0 = 0 := by
    have e := eq 0
    rw [h0] at e
    have v := (mul_eq_zero.mp e.symm).resolve_left (mul_pos (rp _) ps).ne'
    simp [y,v]
  have hy : StrictMono y := by
    intro i j h
    exact (sq_lt_sq₀ (mul_nonneg (by norm_num) (ub i).1)
      (mul_nonneg (by norm_num) (ub j).1)).mpr (mul_lt_mul_of_pos_left (us h) (by norm_num))
  have fp (i) : 0 ≤ f i := (eq i).symm ▸
    mul_nonneg (mul_pos (rp i) ps).le (mul_nonneg (by norm_num) (ub i).1)
  have hx : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain ⟨a,b,_,e⟩ := g i
    exact (sq_lt_sq₀ (fp _) (fp _)).mpr (sub_pos.mp (e.symm ▸ Nat.cast_pos.mpr b.pos))
  obtain ⟨m,k,a,b,c,d,e⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum x x0 hx⟩
  refine ⟨m,k,⟨a,b,c,d,f,h0,e,g⟩,?_⟩
  obtain ⟨V⟩ := CradleCuts.makeSpectral x0 hx.injective a b c d e
  obtain ⟨ma,ka,ha,hb,hc,hd',he⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - y j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum y y0 hy⟩
  obtain ⟨W⟩ := CradleCuts.makeSpectral y0 hy.injective ha hb hc hd' he
  have rel (i) : x i = S^2*(ρ i)^2*y i := by unfold x y; rw [eq];ring
  have yp (i) : 0 ≤ y i := sq_nonneg _
  have low (i) : S^2*y i ≤ x i := by
    rw [rel]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg S)
      (one_le_pow₀ (rb i).1)) (yp i)
  have mon (i j) (h : i < j) : x i*y j ≤ x j*y i := by
    rw [rel,rel,mul_right_comm _ (y j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp i).le (rh h.le) 2) (sq_nonneg _))
      (yp i)) (yp j)
  have z := CradleWindow.fine_approx W hn hd pl (by omega) (by exact_mod_cast hl)
      r hy y0 u ub (fun _ => rfl) bd ap
  have v := CradleMean.compliance_le V W x0 hx y0 hy mon (S^2) (by positivity) low
  have h : CradleWave.P x ≤ (S^2)^n * CradleWave.P y * Real.exp (16384*(L:ℝ)/D^2) := by
    have q : CradleWave.P x = (S^2)^n * CradleWave.P y * ∏ j ∈ Finset.univ.erase 0, (ρ j)^2 := by
      unfold CradleWave.P
      simp_rw [rel]
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
        Nat.add_sub_cancel]
      ring
    rw [q]
    exact mul_le_mul_of_nonneg_left tail (mul_nonneg (by positivity) (CradleWave.pp hy y0).le)
  have pk : 0 < ∏ i, k i := Finset.prod_pos (fun i _ => b i)
  have : NeZero n := ⟨by omega⟩
  refine CradleWindow.fine_scalar hn (Finset.sum_pos (fun i _ => a i) Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ => inv_pos.mpr (b i)) Finset.univ_nonempty)
    (CradleWave.pp hx x0) (CradleWave.pp hy y0) (sq_pos_of_pos ps) ?_ v h z
  rw [Finset.prod_inv_distrib,CradleWave.P,mul_right_comm,←CradleMean.determinant V x0,
    mul_assoc,mul_inv_cancel₀ pk.ne',mul_one]
