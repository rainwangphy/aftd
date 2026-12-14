import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SymmetricSpringChainFirstGapInstability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight

/-!
# spring_chain_secant_comparison

Topic: classical_mechanics   Node: 7bbd15678121

Provenance: helper lemma. AFTD helper for the long-chain construction in OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V.

Consider two reflection-symmetric chains with strictly increasing squared frequencies X and Y starting at zero, given by Xᵢ = S(1+dᵢ)yᵢ and Yᵢ = 4yᵢ. Suppose S > 0, 0 < h ≤ 1, b ≥ 0, yᵢ ≤ 1, −h/100 ≤ dᵢ ≤ h/10 and dᵢ ≥ 0 when yᵢ < 1/4. Assume either ∑ᵢ₊ dᵢ ≥ h + 2nb over nonzero indices or b = 0 and all dᵢ ≥ 0. For all distinct i,j require (dᵢ−2b)/(1+h/2−yⱼ) ≤ (dᵢ−dⱼ)/((Xᵢ−Xⱼ)/S). Then S/4 times the product of total mass and total compliance of the X chain is at most the same product for the Y chain.
-/

namespace CradlePole
open CradleCuts Finset
noncomputable section
variable {n : ℕ} {x y d m M : Vec n} {k K : Fin n → ℝ} {S h b : ℝ}

def total (d : Vec n) := ∑ i ∈ univ.erase 0, d i
def link (h b yi yj zi zj di dj : ℝ) : Prop :=
  (di-2*b)/(1+h/2-yj) ≤ (di-dj)/(zi-zj)

theorem term {xi xj yi yj di dj : ℝ} (ps : 0 < S)
    (pi : 0 < xi) (qi : 0 < yi) (hj : 0 ≤ yj)
    (r : xi = S*((1+di)*yi)) (s : xj = S*((1+dj)*yj))
    (px : xi ≠ xj) (py : yi ≠ yj) (p : 0 < (xi-xj)/(yi-yj))
    (c : link h b yi yj (xi/S) (xj/S) di dj) :
    Real.log (xi/|xi-xj|) - Real.log (yi/|yi-yj|) ≤ -yj*((di-2*b)/(1+h/2-yj)) := by
  have u := sub_ne_zero.mpr px
  have v := sub_ne_zero.mpr py
  have t := Real.log_le_sub_one_of_pos
    (div_pos (div_pos pi (abs_pos.mpr u)) (div_pos qi (abs_pos.mpr v)))
  rw [Real.log_div (by positivity) (by positivity)] at t
  refine t.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonpos_left c (neg_nonpos.mpr hj)))
  have a : |xi-xj| = ((xi-xj)/(yi-yj))*|yi-yj| := by
    rw [← abs_of_pos p,abs_div,div_mul_cancel₀ _ (abs_ne_zero.mpr v)]
  rw [a,← sub_div]
  field_simp
  linear_combination yi*s - yj*r

theorem offset {y d : ℝ} (hp : 0 < h) (hm : h ≤ 1)
    (py : 0 ≤ y) (yu : y ≤ 1) (small : -h/100 ≤ d) (flat : y < 1/4 → 0 ≤ d)
    {U : ℝ} (u : 0 ≤ U) (v : d < 0 → h/2 ≤ U) :
    -y * (U / (1+h/2-y)) ≤ Real.log (1+d) := by
  have pd : 0 < 1+d := by linarith
  have g : 0 < 1+h/2-y := by linarith
  have c := Real.log_le_sub_one_of_pos (inv_pos.mpr pd)
  rw [Real.log_inv] at c
  rcases le_or_gt 0 d with q|q
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg u g.le)).trans
      (Real.log_nonneg (by linarith))
  have z : 1/4 ≤ y := le_of_not_gt fun r => q.not_ge (flat r)
  have a : h/2 ≤ U := v q
  have m : -h/10 ≤ Real.log (1+d) := by
    have u : (1+d)⁻¹ ≤ 1+h/10 := by
      rw [inv_le_iff_one_le_mul₀ pd]
      nlinarith [mul_le_mul_of_nonneg_left small hp.le]
    linarith
  refine le_trans ?_ m
  rw [←mul_div_assoc,div_le_iff₀ g]
  nlinarith [mul_le_mul z a (by positivity) py]

theorem sum_bound (pb : 0 ≤ b) (j : Fin (n+1)) (hj : j ≠ 0)
    (du : ∀ i, d i ≤ h/10)
    (sd : h + 2*n*b ≤ CradlePole.total d ∨ (b=0 ∧ ∀ i, 0 ≤ d i)) (hp : 0 < h) :
    0 ≤ ∑ i ∈ other j, (d i-2*b) ∧
      (d j < 0 → h/2 ≤ ∑ i ∈ other j, (d i-2*b)) := by
  have p : j ∈ (univ : Finset (Fin (n+1))).erase 0 := by simp [hj]
  have c : ∑ i ∈ other j, (d i-2*b) + (d j-2*b) = total d - n*(2*b) := by
    rw [other,sum_erase_add _ _ p,sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
    rfl
  rcases sd with u|⟨r,w⟩
  · constructor
    · linarith [du j]
    · intro; linarith [du j]
  · subst b
    exact ⟨sum_nonneg fun i _ => by simpa using w i,fun h => False.elim ((w j).not_gt h)⟩

theorem weight {X Y : Vec n} (V : Spectral X m k) (W : Spectral Y M K)
    (x0 : X 0 = 0) (hx : StrictMono X) (y0 : Y 0 = 0) (hy : StrictMono Y)
    (hp : 0 < h) (hm : h ≤ 1) (pb : 0 ≤ b) (ps : 0 < S)
    (ry : ∀ i, Y i = 4*y i) (rx : ∀ i, X i = S*((1+d i)*y i))
    (pu : ∀ i, y i ≤ 1) (dl : ∀ i, -h/100 ≤ d i) (du : ∀ i, d i ≤ h/10)
    (flat : ∀ i, y i < 1/4 → 0 ≤ d i)
    (sd : h + 2*n*b ≤ CradlePole.total d ∨ (b=0 ∧ ∀ i, 0 ≤ d i))
    (sec : ∀ i j, i ≠ j → CradlePole.link h b (y i) (y j) (X i/S) (X j/S) (d i) (d j))
    (j : Fin (n+1)) (hj : j ≠ 0) :
    V.p j / V.p 0 ≤ W.p j / W.p 0 * (1+d j) := by
  have py (i) (hi : i ≠ 0) : 0 < y i := by
    have l := hy (Fin.pos_of_ne_zero hi)
    linarith only [y0,ry i,l]
  have my : StrictMono y := by
    intro i j h
    linarith only [hy h,ry i,ry j]
  have px (i) (hi : i ≠ 0) : 0 < X i := x0 ▸ hx (Fin.pos_of_ne_zero hi)
  have xp (i) (hi : i ∈ other j) : 0 < X i / |X i-X j| :=
    div_pos (px i (mem_erase.mp (mem_erase.mp hi).2).1)
      (abs_pos.mpr (sub_ne_zero.mpr (hx.injective.ne (mem_erase.mp hi).1)))
  have yp (i) (hi : i ∈ other j) : 0 < y i / |y i-y j| :=
    div_pos (py i (mem_erase.mp (mem_erase.mp hi).2).1)
      (abs_pos.mpr (sub_ne_zero.mpr (my.injective.ne (mem_erase.mp hi).1)))
  have yscale (i) : Y i / |Y i-Y j| = y i / |y i-y j| := by
    rw [ry,ry,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_div_mul_left _ _ (by norm_num)
  have t (i) (hi : i ∈ other j) :
      Real.log (X i/|X i-X j|) - Real.log (y i/|y i-y j|) ≤
        -y j*((d i-2*b)/(1+h/2-y j)) := by
    have ne := (mem_erase.mp hi).1
    have ni := (mem_erase.mp (mem_erase.mp hi).2).1
    refine term ps (px i ni) (py i ni) (py j hj).le (rx i) (rx j)
      (hx.injective.ne ne) (my.injective.ne ne) ?_ (sec i j ne)
    rcases lt_or_gt_of_ne ne with u|u
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hx u)) (sub_neg.mpr (my u))
    · exact div_pos (sub_pos.mpr (hx u)) (sub_pos.mpr (my u))
  have p : 0 < 1+d j := by linarith [dl j]
  rw [endpoint_product V x0 hx j hj,endpoint_product W y0 hy j hj]
  simp_rw [yscale]
  rw [←Real.log_le_log_iff (prod_pos xp) (mul_pos (prod_pos yp) p),
    Real.log_mul (prod_pos yp).ne' p.ne',Real.log_prod (fun i hi => (xp i hi).ne'),
    Real.log_prod (fun i hi => (yp i hi).ne'),←sub_le_iff_le_add',←sum_sub_distrib]
  obtain ⟨r,q⟩ := sum_bound pb j hj du sd hp
  have z := sum_le_sum t
  rw [←mul_sum,←sum_div] at z
  apply z.trans
  exact offset hp hm (py j hj).le (pu j) (dl j) (flat j) r q
end
end CradlePole

theorem spring_chain_secant_comparison{n : ℕ} {X Y y d m M : Fin (n+1) → ℝ}
    {k K : Fin n → ℝ} {S h b : ℝ}
    (V : CradleCuts.Spectral X m k) (W : CradleCuts.Spectral Y M K)
    (x0 : X 0 = 0) (hx : StrictMono X) (y0 : Y 0 = 0) (hy : StrictMono Y)
    (hp : 0 < h) (hm : h ≤ 1) (pb : 0 ≤ b) (ps : 0 < S)
    (ry : ∀ i, Y i = 4*y i) (rx : ∀ i, X i = S*((1+d i)*y i))
    (pu : ∀ i, y i ≤ 1) (dl : ∀ i, -h/100 ≤ d i) (du : ∀ i, d i ≤ h/10)
    (flat : ∀ i, y i < 1/4 → 0 ≤ d i)
    (sd : h + 2*n*b ≤ CradlePole.total d ∨ (b=0 ∧ ∀ i, 0 ≤ d i))
    (sec : ∀ i j, i ≠ j → CradlePole.link h b (y i) (y j) (X i/S) (X j/S) (d i) (d j)) :
    S/4*((∑ i, m i)*(∑ i, (k i)⁻¹)) ≤ (∑ i, M i)*(∑ i, (K i)⁻¹) := by
  rw [CradleMean.compliance V hx x0, CradleMean.compliance W hy y0, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = 0
  · subst j; simp [x0,y0]
  have px : 0 < X j := x0 ▸ hx (Fin.pos_of_ne_zero hj)
  have py : 0 < Y j := y0 ▸ hy (Fin.pos_of_ne_zero hj)
  have v := CradlePole.weight V W x0 hx y0 hy hp hm pb ps ry rx pu dl du flat sd sec j hj
  rw [CradleMean.same_sign V W x0 hx y0 hy j hj,←mul_div_assoc,div_le_div_iff₀ px py]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (sq_nonneg _)) (by positivity))
    py.le) ?_
  rw [ry,rx]
  exact le_of_eq (by ring)
