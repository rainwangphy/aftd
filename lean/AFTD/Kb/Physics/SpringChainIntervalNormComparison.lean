import AFTD.Prelude
import AFTD.Kb.Physics.CradleIntervalProductLinearization
import AFTD.Kb.Physics.SpringChainLocalDiscrepancyStability
import AFTD.Kb.Physics.SpringChainShiftedWeightBounds
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial

/-!
# spring_chain_interval_norm_comparison

Topic: classical_mechanics   Node: 466d319ba35c

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. As in CradleEdge.discrepancy_grid use the scale given by the product identity at zero. At each unchanged point remove its index using Fin.succAbove. The remaining sequence satisfies the interval bound with 2C, because an interval with this point skipped has the same shift sum as the original longer interval. Apply cradle_interval_product_linearization at this point, then CradleEdge.variable_grid and equality of moments for p squared. Apply twice, once for each parity, before spring_chain_shifted_weight_bounds.

Let two spectral systems have frequencies u,v starting at zero, with v strictly increasing and u spaced by G per index. Suppose one parity is unchanged, each shift has magnitude ≤4, each interval of length L has signed shift sum bounded by C√L in absolute value and G≥6400C with C≥1. There is a single positive rescaling of the new spectral weights so that for each polynomial of degree at most half the final index, its new weighted square norm on v² differs from the original on u² by at most 192C/G times that original norm.
-/

open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 3200
namespace CradleOmit
open CradleScale
variable {n : ℕ} {u v : Fin (n+1) → ℝ} {G C : ℝ}

lemma skip (j : Fin (n+1)) (s : Fin (n+1) → ℝ) (z : s j=0)
    (pc : 1 ≤ C) (cost : ∀ a b : Fin (n+1), a ≤ b →
      |∑ l ∈ Icc a b, s l| ≤ C*Real.sqrt ((b.val:ℝ)+1-a.val))
    (a b : Fin n) (ab : a ≤ b) :
    |∑ l ∈ Icc a b, s (j.succAbove l)| ≤ (2*C)*Real.sqrt ((b.val:ℝ)+1-a.val) := by
  let f := j.succAbove
  have sm := Fin.strictMono_succAbove j
  have im : (Icc a b).image f = (Icc (f a) (f b)).erase j := by
    ext i
    rw [mem_erase,mem_image,mem_Icc]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨Fin.succAbove_ne _ _,sm.monotone (mem_Icc.mp hk).1,sm.monotone (mem_Icc.mp hk).2⟩
    rintro ⟨h,h₁,h₂⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    exact ⟨k,mem_Icc.mpr ⟨sm.le_iff_le.mp h₁,sm.le_iff_le.mp h₂⟩,rfl⟩
  have eq : ∑ l ∈ Icc a b, s (j.succAbove l) = ∑ l ∈ Icc (f a) (f b), s l := by
    rw [←sum_erase (Icc (f a) (f b)) z,←im,sum_image sm.injective.injOn]
  rw [eq]
  apply (cost _ _ (sm.monotone ab)).trans
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have r : (f b).val ≤ b.val+1 := by unfold f Fin.succAbove;split <;> simp
  have l : a.val ≤ (f a).val := by unfold f Fin.succAbove;split <;> simp
  have r' : ((f b).val:ℝ) ≤ b.val+1 := by exact_mod_cast r
  have l' : (a.val:ℝ) ≤ (f a).val := by exact_mod_cast l
  have a' : (a.val:ℝ) ≤ b.val := by exact_mod_cast (show a.val ≤ b.val from ab)
  rw [Real.sqrt_le_iff, mul_pow,Real.sq_sqrt (by linarith : 0 ≤ (b.val:ℝ)+1-a.val)]
  exact ⟨by positivity,by linarith⟩

lemma spacing (pg : 0 < G)
    (sep : ∀ i j : Fin (n+1), i ≤ j → G*((j.val:ℝ)-i.val) ≤ u j-u i)
    (i j : Fin (n+1)) (h : i < j) : G ≤ u j-u i := by
  apply le_trans _ (sep _ _ h.le)
  apply le_mul_of_one_le_right pg.le
  have ge : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  linarith

lemma prod_bound (pn : 1 ≤ n) (pu : ∀ j, 0 ≤ u j)
    (pc : 1 ≤ C) (pg : 6400*C ≤ G)
    (sep : ∀ i j : Fin (n+1), i ≤ j → G*((j.val:ℝ)-i.val) ≤ u j-u i)
    (short : ∀ j, |v j-u j| ≤ 4)
    (cost : ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (v l-u l)| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val))
    (j : Fin (n+1)) (fixed : u j=v j) :
    |scaleP (fun i => u i^2) j/scaleP (fun i => v i^2) j-1| ≤ 96*C/G := by
  cases n with
  | zero => omega
  | succ n =>
    have gp : 0 < G := by linarith
    have far (i : Fin (n+1)) : G ≤ |u j-u (j.succAbove i)| := by
      rcases lt_or_gt_of_ne (Fin.succAbove_ne j i) with h|h
      · exact (spacing gp sep _ _ h).trans (le_abs_self _)
      rw [abs_sub_comm]
      exact (spacing gp sep _ _ h).trans (le_abs_self _)
    have sp (a b : Fin (n+1)) (ab : a ≤ b) :
        G*((b.val:ℝ)-a.val) ≤ u (j.succAbove b)-u (j.succAbove a) := by
      apply le_trans _ (sep _ _ ((Fin.strictMono_succAbove j).monotone ab))
      apply mul_le_mul_of_nonneg_left _ gp.le
      have h : b.val+(j.succAbove a).val ≤ (j.succAbove b).val+a.val := by
        unfold Fin.succAbove
        split <;> split <;> simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at * <;> omega
      have h' : (b.val:ℝ)+(j.succAbove a).val ≤ ((j.succAbove b).val:ℝ)+a.val := by
        exact_mod_cast h
      linarith only [h']
    have b := (cradle_interval_product_linearization (G:=G) (C:=2*C)
      (y:=fun i => u (j.succAbove i)) (v:=fun i => v (j.succAbove i))
      (by linarith) (by linarith) (pu j) (fun i => pu _) sp far (fun i => short _)
      (skip j (fun i => v i-u i) (by simp [fixed]) pc cost)).1
    have im : univ.erase j=univ.image j.succAbove := by rw [Fin.image_succAbove_univ];ext;simp
    unfold scaleP
    rw [im,prod_image (Fin.strictMono_succAbove j).injective.injOn,
      prod_image (Fin.strictMono_succAbove j).injective.injOn]
    dsimp only
    rw [←fixed,←prod_div_distrib]
    apply b.trans
    rw [div_div_eq_mul_div]
    exact le_of_eq (by ring)

end CradleOmit

theorem spring_chain_interval_norm_comparison {n : ℕ} (pn : 1 ≤ n)
    {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {G C σ : ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k)
    (W : CradleCuts.Spectral (fun i => v i^2) M K)
    (u0 : u 0=0) (v0 : v 0=0) (mv : StrictMono v)
    (pc : 1 ≤ C) (pg : 6400*C ≤ G)
    (sep : ∀ i j : Fin (n+1), i ≤ j → G*((j.val:ℝ)-i.val) ≤ u j-u i)
    (ss : σ^2=1) (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val=σ → u j=v j)
    (short : ∀ j, |v j-u j| ≤ 4)
    (cost : ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (v l-u l)| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    ∃ z : ℝ, 0 < z ∧ ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      let a := ∑ j, V.p j*(p.eval (u j^2))^2
      let b := z*(∑ j, W.p j*(p.eval (v j^2))^2)
      |b-a| ≤ (192*C/G)*a := by
  let x := fun j => u j^2
  let y := fun j => v j^2
  have gp : 0 < G := by linarith
  have mu : StrictMono u := fun i j hij => sub_pos.mp (gp.trans_le (CradleOmit.spacing gp sep i j hij))
  have pu (i) : 0 ≤ u i := by simpa only [u0] using mu.monotone (Fin.zero_le i)
  have pv (i) : 0 ≤ v i := by simpa only [v0] using mv.monotone (Fin.zero_le i)
  have hx : StrictMono x := fun i j h => (sq_lt_sq₀ (pu i) (pu j)).mpr (mu h)
  have hy : StrictMono y := fun i j h => (sq_lt_sq₀ (pv i) (pv j)).mpr (mv h)
  have x0 : x 0=0 := by simp [x,u0]
  have y0 : y 0=0 := by simp [y,v0]
  let c := V.p 0*CradleWave.P x/(W.p 0*CradleWave.P y)
  have pc' : 0 < c := div_pos (mul_pos (V.pp _) (CradleWave.pp hx x0))
    (mul_pos (W.pp _) (CradleWave.pp hy y0))
  have eq : c*(W.p 0*CradleWave.P y) = V.p 0*CradleWave.P x :=
    div_mul_cancel₀ _ (mul_pos (W.pp _) (CradleWave.pp hy y0)).ne'
  let ε := 192*C/G
  have pe : 0 ≤ ε := by unfold ε; positivity
  have cmp (j : Fin (n+1)) (hj : (-1:ℝ)^j.val=σ) :
      x j = y j ∧ 2*|c*W.p j-V.p j| ≤ ε*V.p j := by
    have same := common j hj
    refine ⟨by unfold x y;rw [same],?_⟩
    have pos : 0 < CradleScale.scaleP y j :=
      prod_pos fun i hi =>
        abs_pos.mpr (sub_ne_zero.mpr (hy.injective.ne (Ne.symm (mem_erase.mp hi).1)))
    have r : c*W.p j=CradleScale.scaleP x j/CradleScale.scaleP y j*V.p j := by
      conv_rhs => rw [div_mul_eq_mul_div]
      rw [eq_div_iff pos.ne',mul_assoc,CradleScale.product_identity W pn y0 hy,
        eq,mul_comm (CradleScale.scaleP x j),CradleScale.product_identity V pn x0 hx]
    have e : |CradleScale.scaleP x j/CradleScale.scaleP y j-1| ≤ 96*C/G :=
      CradleOmit.prod_bound pn pu pc pg sep short cost j same
    rw [r,←sub_one_mul,abs_mul,abs_of_pos (V.pp j),←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (V.pp j).le
    unfold ε
    exact (mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 2 by norm_num)).trans (le_of_eq (by ring))
  obtain ⟨z,hz,hm⟩ := CradleEdge.variable_grid V W x0 hx y0 hy pn c σ (fun _ => ε)
    (fun _ => pe) eq ss cmp
  refine ⟨c,pc',?_⟩
  intro p hp a b
  have mom := hm (p^2) (by rw [Polynomial.natDegree_pow];exact hp)
  simp only [CradleScale.wf,Polynomial.eval_pow,mul_assoc,←mul_sum] at mom
  have d : b-a=∑ j, (z j-V.p j)*(p.eval (u j^2))^2 := by
    unfold a b
    rw [←mom,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => (sub_mul _ _ _).symm
  rw [d]
  unfold a
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have t : |V.p j-z j| ≤ ε*V.p j := by simpa [CradleScale.wf] using hz j
  rw [abs_mul,abs_of_nonneg (sq_nonneg (p.eval (u j^2))),abs_sub_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right t (sq_nonneg _)
