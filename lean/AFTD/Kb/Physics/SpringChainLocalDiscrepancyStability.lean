import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainHighBandStability
import AFTD.Kb.Physics.SpringChainLocalWeightBound
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.SpringChainParityStability
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_local_discrepancy_stability

Topic: classical_mechanics   Node: c229c29c4f4c

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Given symmetric spectral data on two frequency lists of spacing at least s which share one parity, have small interval discrepancy and lie within two of a reference with the indicated local spacing, a simultaneous contrast bound R and cross bound kᵢ≤R(nsB)²mⱼ transfer with loss b^6. Here b=(1+40960·8192(L+1)/(sB))(1+20480/(sB))^(2(L+1)+1), subject to the stated size and scale conditions.
-/

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {x z y m M : Vec n} {k K : Fin n → ℝ}
    {e t δ T c : ℝ} {V : Spectral x m k} {W : Spectral y M K}

theorem logbound {u v : Vec n} (s : smallSums u v) {G : ℝ} (pg : 0 < G)
    (lo : ∀ i, 0 ≤ u i) (lv : ∀ i, 0 ≤ v i)
    (a : StrictMono u) (b : StrictMono v) (j)
    (au : ∀ i, i ≠ j → G ≤ |u i-u j|) (av : ∀ i, i ≠ j → G ≤ |v i-v j|)
    (fix : u j = v j) :
    Real.log (scaleP (fun i => v i^2) j) - Real.log (scaleP (fun i => u i^2) j) ≤ 8/G := by
  have half (S : Finset (Fin (n+1))) (c : interval S)
      (side : (∀ i ∈ S, i < j) ∨ (∀ i ∈ S, j < i)) :
      ∑ i ∈ S, (Real.log |v j^2-v i^2|-Real.log |u j^2-u i^2|) ≤ 4/G := by
    let d := fun f : Vec n => fun i => |f i-f j|
    let h := fun f : Vec n => fun i => f i+f j
    have pd (i) (hi : i ∈ S) : G ≤ d u i ∧ G ≤ d v i := by
      have ij : i ≠ j := side.elim (fun h => (h i hi).ne) (fun h => (h i hi).ne')
      exact ⟨au i ij,av i ij⟩
    have ph (i) (hi : i ∈ S) : G ≤ h u i ∧ G ≤ h v i := by
      have e := pd i hi
      unfold d at e
      unfold h
      exact ⟨e.1.trans (abs_le.mpr ⟨by linarith [lo i],by linarith [lo j]⟩),
        e.2.trans (abs_le.mpr ⟨by linarith [lv i],by linarith [lv j]⟩)⟩
    have p := part_log s pg S c (h u) (h v) (fun i hi => (ph i hi).1)
      (fun i hi => pg.trans_le (ph i hi).2)
      (Or.inl (fun i _ => by unfold h;rw [fix];ring))
      (Or.inl (fun i _ k _ l => add_le_add_left (a.monotone l) _))
    have q : ∑ i ∈ S, (Real.log (d v i)-Real.log (d u i)) ≤ 2*(1/G) := by
      apply part_log s pg S c (d u) (d v) (fun i hi => (pd i hi).1)
        (fun i hi => pg.trans_le (pd i hi).2)
      · rcases side with l|l
        · right; intro i hi; unfold d
          rw [abs_of_neg (sub_neg.mpr (a (l i hi))),abs_of_neg (sub_neg.mpr (b (l i hi))),fix];ring
        left;intro i hi;unfold d
        rw [abs_of_pos (sub_pos.mpr (a (l i hi))),abs_of_pos (sub_pos.mpr (b (l i hi))),fix];ring
      · rcases side with l|l
        · right;intro i hi k hk m;unfold d
          rw [abs_of_neg (sub_neg.mpr (a (l i hi))),abs_of_neg (sub_neg.mpr (a (l k hk)))]
          linarith [a.monotone m]
        left;intro i hi k hk m;unfold d
        rw [abs_of_pos (sub_pos.mpr (a (l i hi))),abs_of_pos (sub_pos.mpr (a (l k hk)))]
        linarith [a.monotone m]
    have eq (f : Vec n) (i) (pd : G ≤ d f i) (ph : G ≤ h f i) :
        Real.log |f j^2-f i^2| = Real.log (h f i)+Real.log (d f i) := by
      rw [abs_sub_comm,sq_sub_sq,abs_mul,abs_of_pos (show 0 < f i+f j from pg.trans_le ph)]
      exact Real.log_mul (pg.trans_le ph).ne' (pg.trans_le pd).ne'
    calc
      _ = ∑ i ∈ S, ((Real.log (h v i)-Real.log (h u i)) +
         (Real.log (d v i)-Real.log (d u i))) := by
        refine sum_congr rfl fun i hi => ?_
        rw [eq v i (pd i hi).2 (ph i hi).2,eq u i (pd i hi).1 (ph i hi).1];ring
      _ ≤ _ := by rw [sum_add_distrib];linarith only [p,q,show 4/G = 4*(1/G) by ring]
  have l := half (Iio j)
    (fun _ _ _ ik _ _ r => mem_Iio.mpr (r.trans_lt (mem_Iio.mp ik)))
    (Or.inl (fun _ => mem_Iio.mp))
  have r := half (Ioi j)
    (fun _ hi _ _ _ h _ => mem_Ioi.mpr ((mem_Ioi.mp hi).trans_le h))
    (Or.inr (fun _ => mem_Ioi.mp))
  have nz (f : Vec n) (m : StrictMono f) (p : ∀ i, 0 ≤ f i) :
      ∀ i ∈ univ.erase j, |f j^2-f i^2| ≠ 0 := by
    have sm : StrictMono (fun i => f i^2) := fun i k l => (sq_lt_sq₀ (p i) (p k)).mpr (m l)
    exact fun i hi => abs_ne_zero.mpr (sub_ne_zero.mpr (sm.injective.ne (Ne.symm (mem_erase.mp hi).1)))
  have split : (univ : Finset (Fin (n+1))).erase j = Iio j ∪ Ioi j := by
    ext i
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_Iio,mem_Ioi];exact ne_iff_lt_or_gt
  rw [scaleP,scaleP,Real.log_prod (nz v b lv),Real.log_prod (nz u a lo),
      ←sum_sub_distrib,split,sum_union (by
        rw [disjoint_left]
        exact fun i hi h => (mem_Iio.mp hi).not_ge (mem_Ioi.mp h).le)]
  linarith only [l,r,show 8/G = 2*(4/G) by ring]

theorem variable_grid (V : Spectral x m k) (W : Spectral y M K)
    (h0 : x 0 = 0) (hx : StrictMono x) (g0 : y 0 = 0) (hy : StrictMono y)
    (hn : 0 < n) (c s : ℝ) (e : Vec n) (pe : ∀ i, 0 ≤ e i)
    (scale : c * (W.p 0 * CradleWave.P y) = V.p 0 * CradleWave.P x)
    (ss : s^2 = 1)
    (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val = s →
      x j = y j ∧ 2*|c * W.p j - V.p j| ≤ e j * V.p j) :
    ∃ z : Vec n, (∀ i, |wf V 1 i-z i| ≤ e i*wf V 1 i) ∧ moments n x z y (wf W c) := by
  let z := fun j => V.p j + (1+s*(-1:ℝ)^j.val)*(c*W.p j - V.p j)
  have sign (j : Fin (n+1)) : (-1:ℝ)^j.val = s ∨ (-1:ℝ)^j.val = -s := by
    have a : ((-1:ℝ)^j.val)^2 = s^2 := by
      rw [ss,←pow_mul,mul_comm,pow_mul];norm_num
    exact sq_eq_sq_iff_eq_or_eq_neg.mp a
  refine ⟨z,?_,?_⟩
  · intro i
    rcases sign i with u|u
    · have a := (common i u).2
      unfold wf z
      rw [u,←sq,ss]
      rw [show 1*V.p i - (V.p i + (1+1)*(c*W.p i-V.p i)) =
        -(2*(c*W.p i-V.p i)) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),one_mul]
      exact a
    · unfold wf z
      rw [u,mul_neg,←sq,ss];simp
      exact mul_nonneg (pe i) (V.pp _).le
  intro f d
  have a := CradleScale.top V h0 hx hn f d
  have b := CradleScale.top W g0 hy hn f d
  have h (i) : z i * f.eval (x i) = wf W c i * f.eval (y i) +
      s*(c*(W.p i*(-1:ℝ)^i.val*f.eval (y i))-V.p i*(-1:ℝ)^i.val*f.eval (x i)) := by
    unfold z wf
    rcases sign i with r|r
    · rw [(common i r).1];ring
    · rw [r]
      linear_combination (-c*W.p i*f.eval (x i)+c*W.p i*f.eval (y i))*ss
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,←mul_sum,a,b,←mul_assoc c,scale,sub_self,mul_zero,add_zero]

theorem discrepancy_grid (hn : 0 < n)
    {u v g : Vec n} {s : ℝ}
    (V : Spectral (fun i => u i^2) m k)
    (W : Spectral (fun i => v i^2) M K)
    (h0 : u 0 = 0) (g0 : v 0 = 0) (hg : ∀ i, 3200 ≤ g i)
    (a : StrictMono u) (b : StrictMono v)
    (au : ∀ j i, i ≠ j → g j ≤ |u i-u j|) (av : ∀ j i, i ≠ j → g j ≤ |v i-v j|)
    (ss : s^2 = 1) (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val = s → u j = v j)
    (discrepancy : CradleScale.smallSums u v) :
    ∃ (c : ℝ) (z : Vec n), 0<c ∧ (∀ i, |V.p i-z i| ≤ (32/g i)*V.p i) ∧
      moments n (fun i => u i^2) z (fun i => v i^2) (wf W c) := by
  let x := fun i => u i^2
  let y := fun i => v i^2
  have pu (i) : 0 ≤ u i := h0 ▸ a.monotone (Fin.zero_le i)
  have pv (i) : 0 ≤ v i := g0 ▸ b.monotone (Fin.zero_le i)
  have hx : StrictMono x := fun i j h => (sq_lt_sq₀ (pu i) (pu j)).mpr (a h)
  have hy : StrictMono y := fun i j h => (sq_lt_sq₀ (pv i) (pv j)).mpr (b h)
  have x0 : x 0 = 0 := by simp [x,h0]
  have y0 : y 0 = 0 := by simp [y,g0]
  let c := V.p 0*CradleWave.P x/(W.p 0*CradleWave.P y)
  have pc : 0 < c := div_pos (mul_pos (V.pp _) (CradleWave.pp hx x0))
    (mul_pos (W.pp _) (CradleWave.pp hy y0))
  have eq : c*(W.p 0*CradleWave.P y) = V.p 0*CradleWave.P x :=
    div_mul_cancel₀ _ (mul_pos (W.pp _) (CradleWave.pp hy y0)).ne'
  have pg (i) : 0 < g i := by linarith [hg i]
  suffices ∃ z : Vec n, (∀ i, |wf V 1 i-z i| ≤ (32/g i)*wf V 1 i) ∧ moments n x z y (wf W c) by
    obtain ⟨z,h,mom⟩ := this
    exact ⟨c,z,pc,by simpa [wf] using h,mom⟩
  apply variable_grid V W x0 hx y0 hy hn c s (fun i => 32/g i) (fun i => div_nonneg (by norm_num) (pg i).le) eq ss
  intro j hj
  have fixed := common j hj
  refine ⟨by change u j^2 = v j^2;rw [fixed],?_⟩
  have p (w : Fin (n+1) → ℝ) (hw : StrictMono w) :
      0 < CradleScale.scaleP w j :=
    Finset.prod_pos fun i hi =>
      abs_pos.mpr (sub_ne_zero.mpr (hw.injective.ne (Ne.symm (Finset.mem_erase.mp hi).1)))
  refine CradleScale.change_weight (V.pp _) (W.pp _) pc (hg j) ?_ (p x hx) (p y hy)
    (logbound (CradleScale.small_rev discrepancy) (pg j) pv pu b a j (av j) (au j) fixed.symm)
    (logbound discrepancy (pg j) pu pv a b j (au j) (av j) fixed)
  rw [mul_assoc,CradleScale.product_identity V hn x0 hx,CradleScale.product_identity W hn y0 hy]
  exact eq.symm

end
end CradleEdge

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {x z y m M : Vec n} {k K : Fin n → ℝ}
    {e t δ T c : ℝ} {V : Spectral x m k} {W : Spectral y M K}

theorem geometry {B s : ℝ} {f u v : Vec n}
    (pn : 1 ≤ n) (ps : 3200 ≤ s) (pb : 4 ≤ B) (bn : B ≤ n)
    (fu : ∀ i, |u i-f i| ≤ 2) (fv : ∀ i, |v i-f i| ≤ 2)
    (ub : ∀ i, f i ≤ 2*n*s*B)
    (gs : ∀ i j, i ≠ j → 4*((n:ℝ)*s*B)^2-f i^2 ≤ 32*(n:ℝ)^2*(f j-f i)^2)
    (au : ∀ i j, i < j → s ≤ u j-u i) (av : ∀ i j, i < j → s ≤ v j-v i)
    (maxu : ∀ i, 0 ≤ u i ∧ u i ≤ 2^L) :
    ∃ g : Vec n, (∀ i, s ≤ g i) ∧ (∀ i, g i ≤ 2^L) ∧
      (∀ j i, i ≠ j → g j ≤ |u i-u j|) ∧ (∀ j i, i ≠ j → g j ≤ |v i-v j|) ∧
      (∀ i, 4*((n:ℝ)*s*B)^2-u i^2 ≤ 256*(n:ℝ)^2*(g i)^2) := by
  let d := fun j i => min |u i-u j| |v i-v j|
  have lb (w : Vec n) (a : ∀ i j, i < j → s ≤ w j-w i) (j i) (h : i ≠ j) :
      s ≤ |w i-w j| := by
    rcases lt_or_gt_of_ne h with e|e
    · rw [abs_sub_comm];exact (a _ _ e).trans (le_abs_self _)
    exact (a _ _ e).trans (le_abs_self _)
  have mn (j : Fin (n+1)) : ∃ k, k ≠ j ∧ ∀ i, i ≠ j → d j k ≤ d j i := by
    have p : ((univ : Finset (Fin (n+1))).erase j).Nonempty := by
      rw [←card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega
    obtain ⟨k,hk,b⟩ := exists_min_image _ (d j) p
    exact ⟨k,(mem_erase.mp hk).1,fun i hi => b i (mem_erase.mpr ⟨hi,mem_univ _⟩)⟩
  choose k hk mk using mn
  let g := fun j => d j (k j)
  have h (j) : s ≤ g j := le_min (lb u au j _ (hk j)) (lb v av j _ (hk j))
  refine ⟨g,h,?_,fun j i hi => (mk j i hi).trans (min_le_left _ _),
    fun j i hi => (mk j i hi).trans (min_le_right _ _),?_⟩
  · intro i
    exact (min_le_left _ _).trans (abs_le.mpr ⟨by linarith [(maxu i).2,(maxu (k i)).1],
      by linarith [(maxu (k i)).2,(maxu i).1]⟩)
  intro i
  have pl := h i
  have h1 (w : Vec n) (fw : ∀ j, |w j-f j| ≤ 2) :
      |f (k i)-f i| ≤ |w (k i)-w i|+4 := by
    have a := abs_le.mp (fw i)
    have b := abs_le.mp (fw (k i))
    rw [abs_le];constructor <;> linarith [le_abs_self (w (k i)-w i), neg_le_abs (w (k i)-w i)]
  have h2 : |f (k i)-f i| ≤ 2*g i := by
    have a : |f (k i)-f i|-4 ≤ g i :=
      le_min (by linarith [h1 u fu]) (by linarith [h1 v fv])
    linarith
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3
  have h4 : f i^2 - u i^2 ≤ 8*n*s*B := by
    have a := (maxu i).1
    have r := abs_le.mp (fu i)
    have nt : 1 ≤ (n:ℝ) := by exact_mod_cast pn
    have ntb : 4 ≤ (n:ℝ)*B := by nlinarith
    rcases le_or_gt 0 (f i) with r0|r0
    · linarith only [ub i,mul_le_mul_of_nonneg_right r.1 r0,sq_nonneg (f i-u i)]
    nlinarith [mul_le_mul_of_nonneg_right ntb (show 0 ≤ s by linarith),
      mul_nonneg (show 0 ≤ f i+2 by linarith) (show 0 ≤ 2-f i by linarith),sq_nonneg (u i)]
  have h5 : 8*n*s*B ≤ 8*(n:ℝ)^2*(g i)^2 := by
    have t : s ≤ g i^2 := by nlinarith
    have nn := Nat.cast_nonneg (α:=ℝ) n
    linarith only [mul_le_mul_of_nonneg_left bn (show 0 ≤ (n:ℝ)*s by positivity),
      mul_le_mul_of_nonneg_left t (sq_nonneg (n:ℝ))]
  linarith only [gs i (k i) (hk i).symm,h4,h5,mul_le_mul_of_nonneg_left h3 (sq_nonneg (n:ℝ)),
    mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (g i))]
end
end CradleEdge

open CradleScale

theorem spring_chain_local_discrepancy_stability {n L : ℕ} (hn : 0 < n)
    {f u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {t B s σ R : ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k)
    (W : CradleCuts.Spectral (fun i => v i^2) M K)
    (h0 : u 0 = 0) (g0 : v 0 = 0) (ps : 3200 ≤ s) (pb : 16 ≤ B) (bn : B ≤ n)
    (fu : ∀ i, |u i-f i| ≤ 2) (fv : ∀ i, |v i-f i| ≤ 2)
    (ub : ∀ i, f i ≤ 2*n*s*B)
    (gs : ∀ i j, i ≠ j → 4*((n:ℝ)*s*B)^2-f i^2 ≤ 32*(n:ℝ)^2*(f j-f i)^2)
    (au : ∀ i j, i < j → s ≤ u j-u i) (av : ∀ i j, i < j → s ≤ v j-v i)
    (mm : ∀ i, m i.rev = m i) (mm' : ∀ i, M i.rev = M i)
    (km : ∀ i, k i.rev = k i) (km' : ∀ i, K i.rev = K i)
    (mx : ∀ i, u i^2 ≤ t*2^L) (pt : 0 < t) (ut : t ≤ 1)
    (ss : σ^2 = 1) (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val = σ → u j = v j)
    (discrepancy : CradleScale.smallSums u v)
    (pr : 0 ≤ R) (ur : R ≤ 1+64/B^2)
    (old : spring_chain_contrast m k ≤ R) (cross : ∀ i j, k i ≤ R*((n:ℝ)*s*B)^2*m j)
    (small : 2*t*(((n:ℝ)+1)*2) ≤ 1)
    (sd : 1024*(8192*((L:ℝ)+1)/(s*B)) ≤ 1/100) :
    let b := (1+40*(1024*(8192*((L:ℝ)+1)/(s*B))))*CradleScale.Cst (512/(s*B)) L
    spring_chain_contrast M K ≤ b^6*R ∧ ∀ i j, K i ≤ b^6*R*((n:ℝ)*s*B)^2*M j := by
  have sp : 0 < s := by linarith
  have bp : 0 < B := by linarith
  have a : StrictMono u := fun i j h => sub_pos.mp (sp.trans_le (au i j h))
  have b : StrictMono v := fun i j h => sub_pos.mp (sp.trans_le (av i j h))
  have maxu (i) : 0 ≤ u i ∧ u i ≤ 2^L := by
    have l := a.monotone (Fin.zero_le i)
    have v : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
    exact ⟨by linarith,by nlinarith [mx i,mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 2^L) ut]⟩
  obtain ⟨g,hg,bg,gu,gv,geo⟩ := CradleEdge.geometry hn ps (by linarith) bn fu fv ub gs au av maxu
  obtain ⟨c,z,pc,err,mom⟩ := CradleEdge.discrepancy_grid hn V W h0 g0
    (fun i => ps.trans (hg i)) a b gu gv ss common discrepancy
  have ur2 : R ≤ 2 := by
    have t : 64/B^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith
    linarith
  have hr := old.trans ur2
  have start := CradleScale.fraction V hr (show 0 < 2*t by positivity) small
  rw [spring_chain_contrast_le_iff m k V.hm V.hk] at hr
  have cr (i j) : k i ≤ (1+64/B^2)*((n:ℝ)*s*B)^2*m j :=
    (cross i j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ur
      (sq_nonneg _)) (V.hm _).le)
  obtain ⟨lo,hi,bd⟩ := spring_chain_local_weight_bound V hn ps pb hg bg geo hr.1 cr err
  have e : 512/(s*B) ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have fl (i) (ne : i≠0) : 1 ≤ u i^2 := by nlinarith [au 0 i (Fin.pos_of_ne_zero ne)]
  exact spring_chain_high_band_stability hn V W (by simp [h0]) (by simp [g0])
    fl mx pt ut start pc mom mm mm' km km' (by positivity) (by positivity) e
    (by positivity) sd lo hi bd pr (by linarith) old cross
