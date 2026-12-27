import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_step

Topic: information   Node: 0cf233e5d8bc

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Project the ordinary and queried letters after removing a row. The interference term is controlled twice by returning a block of queries to the ordinary set, using monotonicity of the two-query correction. With the smaller excess m the remaining deficit is bounded by (d−z)m−m². Shift the trial overlap by the grid ceiling of the positive part of (d−z)/2. This handles the full integral rounding error even when L exceeds the scaled row size by one step.

Let F be a finite set of rows on Fin n, R another row and 0<z<1. Say Safe F z E if every W with the signed deletion recurrence has W(G)>0 on each set G and z times the sum over letters x outside G of W(G minus N_F(x))/W(G)−1 is at most E. Here N_F(x) is the union of the rows containing x. Suppose Safe F z E. Set s=|R|z. Assume s<1, s+L≤1, L≤s+z and E≤(1−s+jz)L−jz(s−jz) for every natural j≤|R|. Then Safe (insert R F) z L.
-/

namespace ColoringProjection
noncomputable section
open Finset
open ColoringScan (N)
variable {n : ℕ}

def Rec (F : Finset (Finset (Fin n))) (z : ℝ) (W : Finset (Fin n) → ℝ) : Prop :=
  W ∅ = 1 ∧ ∀ A x, x ∉ A → W (insert x A) = W A - z * W (A \ N F x)

def ratio (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (G : Finset (Fin n)) (x : Fin n) := W (G \ N F x) / W G

def covar (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (G : Finset (Fin n)) (x y : Fin n) :=
  ratio F W G x * ratio F W G y -
    (if y ∈ N F x then 0 else W ((G \ N F x) \ N F y) / W G)

def charge (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (G Q : Finset (Fin n)) :=
  z * ∑ x ∈ Q, (ratio F W G x - 1)

def cross (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (G D O : Finset (Fin n)) :=
  z * ∑ y ∈ O, (z * ∑ x ∈ D, covar F W G x y)

end
end ColoringProjection

namespace ColoringProjection
noncomputable section
open Finset
variable {n : ℕ}

def Safe (F : Finset (Finset (Fin n))) (z E : ℝ) : Prop :=
  ∀ W, Rec F z W → ∀ G, 0 < W G ∧ charge F W z G (univ \ G) ≤ E

def Allows (z E L : ℝ) (r : ℕ) : Prop :=
  (r:ℝ)*z < 1 ∧ (r:ℝ)*z+L ≤ 1 ∧ L ≤ (r:ℝ)*z+z ∧
  ∀ j : ℕ, j ≤ r → E ≤ (1-(r:ℝ)*z+(j:ℝ)*z)*L - ((j:ℝ)*z)*((r:ℝ)*z-(j:ℝ)*z)

inductive Budget (z : ℝ) : Finset (Finset (Fin n)) → ℝ → Prop
  | empty : Budget z ∅ 0
  | add {F : Finset (Finset (Fin n))} {R : Finset (Fin n)} {E L : ℝ} :
      Budget z F E → Allows z E L R.card → Budget z (insert R F) L

end
end ColoringProjection
namespace ColoringProjection
noncomputable section
open Finset
open ColoringScan (N)
set_option maxHeartbeats 600000

variable {n : ℕ} {F : Finset (Finset (Fin n))} {G D O : Finset (Fin n)}
    {z : ℝ} {W : Finset (Fin n) → ℝ}

lemma covNeighbor {x y : Fin n} (h : y ∈ N F x) : x ∈ N F y := by
  unfold N at h
  obtain ⟨S,hS,hy⟩ := mem_biUnion.mp h
  obtain ⟨hs,hx⟩ := mem_filter.mp hS
  exact ColoringScan.includeN hs (show y ∈ S from hy) hx

lemma covDrop (G : Finset (Fin n)) {f x : Fin n} (h : f ∈ N F x) :
    (insert f G) \ N F x = G \ N F x := by
  ext i
  by_cases hi : i = f
  · subst i
    simp [h]
  simp [hi]

lemma covKeep (G : Finset (Fin n)) {f x : Fin n} (h : f ∉ N F x) :
    (insert f G) \ N F x = insert f (G \ N F x) := by
  ext i
  by_cases hi : i = f
  · subst i
    simp [h]
  simp [hi]

lemma covCancel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    b / a * (c / b) = c / a := by
  field_simp

lemma covFactor (pos : ∀ A, 0 < W A) (G : Finset (Fin n)) {x y : Fin n}
    (h : y ∉ N F x) :
    covar F W G x y =
      ratio F W G x * (ratio F W G y - ratio F W (G \ N F x) y) := by
  rw [covar,if_neg h,mul_sub]
  unfold ratio
  rw [covCancel (pos G) (pos (G \ N F x))]

lemma covDen (r : Rec F z W) (pos : ∀ A, 0 < W A) {f : Fin n} (hf : f ∉ G) :
    1-z*ratio F W G f = W (insert f G) / W G := by
  rw [ratio,r.2 G f hf,sub_div,div_self (pos G).ne',mul_div_assoc]

lemma covDenPos (r : Rec F z W) (pos : ∀ A, 0 < W A) {f : Fin n} (hf : f ∉ G) :
    0 < 1-z*ratio F W G f := by
  rw [covDen r pos hf]
  exact div_pos (pos _) (pos _)

lemma covIncrease (r : Rec F z W) (pos : ∀ A, 0 < W A) {f : Fin n} (hf : f ∉ G)
    (y : Fin n) :
    (1-z*ratio F W G f) * (ratio F W (insert f G) y - ratio F W G y) =
      z * covar F W G f y := by
  have step :
      (1-z*ratio F W G f) * ratio F W (insert f G) y =
        ratio F W G y - z * (if y ∈ N F f then 0 else W ((G \ N F f) \ N F y) / W G) := by
    rw [covDen r pos hf]
    unfold ratio
    rw [covCancel (pos G) (pos (insert f G))]
    by_cases h : y ∈ N F f
    · rw [covDrop G (covNeighbor h),if_pos h,mul_zero,sub_zero]
    have h' : f ∉ N F y := fun a => h (covNeighbor a)
    have fresh : f ∉ G \ N F y := fun a => hf (mem_sdiff.mp a).1
    have swap : (G \ N F y) \ N F f = (G \ N F f) \ N F y := by
      ext i
      simp only [mem_sdiff]
      tauto
    rw [covKeep G h',r.2 _ _ fresh,swap,if_neg h,sub_div,mul_div_assoc]
  rw [mul_sub,step,covar]
  ring

lemma covRatioPos (F : Finset (Finset (Fin n))) (pos : ∀ A, 0 < W A)
    (G : Finset (Fin n)) (x : Fin n) : 0 < ratio F W G x :=
  div_pos (pos _) (pos _)

lemma covFromRatio (pos : ∀ A, 0 < W A) {x y : Fin n}
    (m : ratio F W (G \ N F x) y ≤ ratio F W G y) :
    0 ≤ covar F W G x y := by
  by_cases h : y ∈ N F x
  · rw [covar,if_pos h,sub_zero]
    exact (mul_pos (covRatioPos F pos _ _) (covRatioPos F pos _ _)).le
  rw [covFactor pos G h]
  exact mul_nonneg (covRatioPos F pos _ _).le (sub_nonneg.mpr m)

-- Compare the increment on G with the increment on each of its restrictions.
lemma covExtend (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    {f : Fin n} (hf : f ∉ G)
    (m : ∀ A ⊆ G, (∀ x, ratio F W A x ≤ ratio F W G x) ∧
      (∀ x y, covar F W A x y ≤ covar F W G x y)) :
    (∀ x, ratio F W G x ≤ ratio F W (insert f G) x) ∧
      (∀ x y, covar F W G x y ≤ covar F W (insert f G) x y) := by
  have grow (y : Fin n) : ratio F W G y ≤ ratio F W (insert f G) y := by
    apply sub_nonneg.mp
    apply (mul_le_mul_iff_right₀ (covDenPos r pos hf)).mp
    rw [mul_zero,covIncrease r pos hf]
    exact mul_nonneg zp.le (covFromRatio pos ((m (G \ N F f) sdiff_subset).1 y))
  refine ⟨grow,?_⟩
  intro x y
  by_cases h : y ∈ N F x
  · simp only [covar,if_pos h,sub_zero]
    exact mul_le_mul (grow x) (grow y) (covRatioPos F pos G y).le
      (covRatioPos F pos _ x).le
  have small := m (G \ N F x) sdiff_subset
  rw [covFactor pos G h,covFactor pos (insert f G) h]
  refine mul_le_mul (grow x) ?_ (sub_nonneg.mpr (small.1 y)) (covRatioPos F pos _ x).le
  by_cases meet : f ∈ N F x
  · rw [covDrop G meet]
    exact sub_le_sub (grow y) le_rfl
  rw [covKeep G meet]
  have fresh : f ∉ G \ N F x := fun a => hf (mem_sdiff.mp a).1
  have diff :
      ratio F W (insert f (G \ N F x)) y - ratio F W (G \ N F x) y ≤
        ratio F W (insert f G) y - ratio F W G y := by
    apply (mul_le_mul_iff_right₀ (covDenPos r pos fresh)).mp
    rw [covIncrease r pos fresh]
    calc
      _ ≤ z * covar F W G f y := mul_le_mul_of_nonneg_left (small.2 f y) zp.le
      _ = (1-z*ratio F W G f) * (ratio F W (insert f G) y - ratio F W G y) :=
        (covIncrease r pos hf y).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (small.1 f) zp.le))
        (sub_nonneg.mpr (grow y))
  linarith only [diff]

lemma covMonotone (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    (G : Finset (Fin n)) :
    ∀ A ⊆ G, (∀ x, ratio F W A x ≤ ratio F W G x) ∧
      (∀ x y, covar F W A x y ≤ covar F W G x y) := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    intro A sub
    rcases sub.eq_or_ssubset with e | lt
    · subst A
      exact ⟨fun _ => le_rfl,fun _ _ => le_rfl⟩
    obtain ⟨f,hf,fa⟩ := exists_of_ssubset lt
    have base := ih (G.erase f) (erase_ssubset hf)
    have old := base A (subset_erase.mpr ⟨sub,fa⟩)
    have step := covExtend zp r pos (notMem_erase f G) base
    rw [insert_erase hf] at step
    exact ⟨fun x => (old.1 x).trans (step.1 x),fun x y => (old.2 x y).trans (step.2 x y)⟩

lemma ratio_ge (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    (G : Finset (Fin n)) (x : Fin n) : 1 ≤ ratio F W G x := by
  have m := (covMonotone zp r pos G ∅ (empty_subset G)).1 x
  have e : ratio F W ∅ x = 1 := by simp [ratio,r.1]
  exact e.ge.trans m

lemma covar_nonneg (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    (G : Finset (Fin n)) (x y : Fin n) : 0 ≤ covar F W G x y :=
  covFromRatio pos ((covMonotone zp r pos G (G \ N F x) sdiff_subset).1 y)

lemma covDemoteOne (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    (gd : Disjoint G D) (y : Fin n) :
    z * ∑ x ∈ D, covar F W G x y ≤
      (1-z) * (ratio F W (G ∪ D) y - ratio F W G y) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert f D fd ih =>
    obtain ⟨fg,gd'⟩ := disjoint_insert_right.mp gd
    have fresh : f ∉ G ∪ D := by simp [fg,fd]
    have a := (covMonotone zp r pos (G ∪ D) G subset_union_left).2 f y
    have b := (covMonotone zp r pos (insert f (G ∪ D)) (G ∪ D) (subset_insert _ _)).1 y
    have d : 1-z*ratio F W (G ∪ D) f ≤ 1-z := by
      have low := mul_le_mul_of_nonneg_left (ratio_ge zp r pos (G ∪ D) f) zp.le
      rw [mul_one] at low
      exact sub_le_sub le_rfl low
    have inc : z * covar F W G f y ≤
        (1-z) * (ratio F W (insert f (G ∪ D)) y - ratio F W (G ∪ D) y) := calc
      _ ≤ z * covar F W (G ∪ D) f y := mul_le_mul_of_nonneg_left a zp.le
      _ = (1-z*ratio F W (G ∪ D) f) *
          (ratio F W (insert f (G ∪ D)) y - ratio F W (G ∪ D) y) :=
        (covIncrease r pos fresh y).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right d (sub_nonneg.mpr b)
    rw [sum_insert fd,union_insert,mul_add]
    linarith only [ih gd',inc]

lemma demote (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    (gd : Disjoint G D) :
    cross F W z G D O ≤
      (1-z)*(ColoringProjection.charge F W z (G ∪ D) O - ColoringProjection.charge F W z G O) := by
  unfold cross
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := O) (fun y _ => covDemoteOne zp r pos gd y)) zp.le).trans ?_
  rw [← mul_sum]
  simp only [ColoringProjection.charge,sum_sub_distrib]
  exact le_of_eq (by ring)

lemma charge_mono (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    :
    ColoringProjection.charge F W z G O ≤ ColoringProjection.charge F W z (G ∪ D) O := by
  unfold ColoringProjection.charge
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    sub_le_sub ((covMonotone zp r pos (G ∪ D) G subset_union_left).1 y) le_rfl) zp.le

end
end ColoringProjection
namespace ColoringProjection
noncomputable section
open Finset
open ColoringScan (N)

variable {n : ℕ} {F : Finset (Finset (Fin n))} {R G : Finset (Fin n)}
    {z : ℝ} {W W' : Finset (Fin n) → ℝ}

private lemma pr_symm (F : Finset (Finset (Fin n))) (x y : Fin n) :
    x ∈ N F y ↔ y ∈ N F x := by
  constructor
  · intro h
    obtain ⟨J,hJ,hx⟩ := mem_biUnion.mp h
    obtain ⟨hJ,hy⟩ := mem_filter.mp hJ
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hJ,hx⟩,hy⟩
  · intro h
    obtain ⟨J,hJ,hy⟩ := mem_biUnion.mp h
    obtain ⟨hJ,hx⟩ := mem_filter.mp hJ
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hJ,hy⟩,hx⟩

private lemma pr_insert (F : Finset (Finset (Fin n))) (R : Finset (Fin n)) (x y : Fin n) :
    y ∈ N (insert R F) x ↔ (x ∈ R ∧ y ∈ R) ∨ y ∈ N F x := by
  constructor
  · intro h
    obtain ⟨J,hJ,hy⟩ := mem_biUnion.mp h
    obtain ⟨hJ,hx⟩ := mem_filter.mp hJ
    rcases mem_insert.mp hJ with rfl|hJ
    · exact Or.inl ⟨hx,hy⟩
    exact Or.inr (mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hJ,hx⟩,hy⟩)
  · rintro (⟨hx,hy⟩|h)
    · exact mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨mem_insert_self _ _,hx⟩,hy⟩
    obtain ⟨J,hJ,hy⟩ := mem_biUnion.mp h
    obtain ⟨hJ,hx⟩ := mem_filter.mp hJ
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_insert_of_mem hJ,hx⟩,hy⟩

private lemma pr_miss (F : Finset (Finset (Fin n))) {x : Fin n} (hx : x ∉ R) :
    N (insert R F) x = N F x := by
  ext y
  simp [pr_insert,hx]

private lemma pr_hit (F : Finset (Finset (Fin n))) (G : Finset (Fin n))
    {x : Fin n} (hx : x ∈ R) :
    G \ N (insert R F) x = (G \ R) \ N F x := by
  ext y
  simp only [mem_sdiff,pr_insert,hx,true_and]
  tauto

private lemma pr_agree (r : Rec F z W) (r' : Rec (insert R F) z W')
    (G : Finset (Fin n)) (away : ∀ x ∈ G, x ∉ R) : W' G = W G := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h,r'.1,r.1]
    have h₁ := erase_ssubset hx
    have h₂ : (G.erase x \ N F x) ⊂ G :=
      Finset.ssubset_of_subset_of_ssubset sdiff_subset h₁
    have old := r.2 (G.erase x) x (notMem_erase x G)
    have new := r'.2 (G.erase x) x (notMem_erase x G)
    rw [insert_erase hx] at old new
    rw [new,old,pr_miss F (away x hx),
      ih _ h₁ (fun y hy => away y (h₁.1 hy)),
      ih _ h₂ (fun y hy => away y (h₂.1 hy))]

private lemma pr_raw (r : Rec F z W) (r' : Rec (insert R F) z W')
    (G : Finset (Fin n)) :
    W' G = W (G \ R) - z * ∑ x ∈ G ∩ R, W ((G \ R) \ N F x) := by
  have er : W' G = W' (G \ R) - z * ∑ x ∈ G ∩ R, W' (G \ N (insert R F) x) :=
    coloring_profile_row_recurrence (F := insert R F) r'.2 G R (mem_insert_self _ _)
  have term (x) (hx : x ∈ G ∩ R) :
      W' (G \ N (insert R F) x) = W ((G \ R) \ N F x) := by
    rw [pr_hit F G (mem_inter.mp hx).2]
    exact pr_agree r r' _ (fun y hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).2)
  rw [er,pr_agree r r' (G \ R) (fun y hy => (mem_sdiff.mp hy).2),sum_congr rfl term]

private lemma pr_mass (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (T D : Finset (Fin n)) :
    (D.card:ℝ)*z + charge F W z T D = z * ∑ x ∈ D, ratio F W T x := by
  unfold charge
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma eval_row (r : Rec F z W) (r' : Rec (insert R F) z W') (pos : ∀ A, 0 < W A)
    (G : Finset (Fin n)) :
    W' G = (1 - (((G ∩ R).card : ℝ)*z + charge F W z (G \ R) (G ∩ R))) * W (G \ R) := by
  have cancel : (∑ x ∈ G ∩ R, ratio F W (G \ R) x) * W (G \ R) =
      ∑ x ∈ G ∩ R, W ((G \ R) \ N F x) := by
    rw [sum_mul]
    exact sum_congr rfl (fun x _ => div_mul_cancel₀ _ (pos (G \ R)).ne')
  rw [pr_mass,pr_raw r r' G,sub_mul,one_mul,mul_assoc,cancel]

private lemma pr_scale (r : Rec F z W) (r' : Rec (insert R F) z W')
    (pos : ∀ A, 0 < W A) (pp : 0 < W' G) (y : Fin n) :
    (1 - (((G ∩ R).card:ℝ)*z + charge F W z (G \ R) (G ∩ R))) *
        ratio (insert R F) W' G y = W' (G \ N (insert R F) y) / W (G \ R) := by
  have fac : 1 - (((G ∩ R).card:ℝ)*z + charge F W z (G \ R) (G ∩ R)) =
      W' G / W (G \ R) :=
    (eq_div_iff (pos _).ne').mpr (eval_row r r' pos G).symm
  rw [fac,ratio,div_mul_eq_mul_div,mul_div_cancel₀ _ pp.ne']

private lemma pr_inside (r : Rec F z W) (r' : Rec (insert R F) z W')
    (pos : ∀ A, 0 < W A) (pp : 0 < W' G) {y : Fin n} (hy : y ∈ R) :
    (1 - (((G ∩ R).card:ℝ)*z + charge F W z (G \ R) (G ∩ R))) *
        ratio (insert R F) W' G y = ratio F W (G \ R) y := by
  rw [pr_scale r r' pos pp,pr_hit F G hy,
    pr_agree r r' ((G \ R) \ N F y) (fun x hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).2),ratio]

private lemma pr_outside (r : Rec F z W) (r' : Rec (insert R F) z W')
    (pos : ∀ A, 0 < W A) (pp : 0 < W' G) {y : Fin n} (hy : y ∉ R) :
    (1 - (((G ∩ R).card:ℝ)*z + charge F W z (G \ R) (G ∩ R))) *
        ratio (insert R F) W' G y =
      (1 - (((G ∩ R).card:ℝ)*z + charge F W z (G \ R) (G ∩ R))) *
        ratio F W (G \ R) y + z * ∑ x ∈ G ∩ R, covar F W (G \ R) x y := by
  have trim : (G \ N F y) \ R = (G \ R) \ N F y := by
    ext x
    simp only [mem_sdiff]
    tauto
  have filt : (G \ N F y) ∩ R = (G ∩ R).filter (fun x => y ∉ N F x) := by
    ext x
    rw [mem_inter,mem_sdiff,mem_filter,mem_inter,pr_symm F x y]
    tauto
  have sm :
      (∑ x ∈ (G \ N F y) ∩ R, W (((G \ R) \ N F y) \ N F x)) / W (G \ R) =
        ∑ x ∈ G ∩ R, if y ∈ N F x then 0 else W (((G \ R) \ N F x) \ N F y) / W (G \ R) := by
    rw [filt,Finset.sum_div,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases a : y ∈ N F x
    · simp [a]
    have swap : ((G \ R) \ N F y) \ N F x = ((G \ R) \ N F x) \ N F y := by
      ext b
      simp only [mem_sdiff]
      tauto
    rw [if_pos a,if_neg a,swap]
  rw [pr_scale r r' pos pp,pr_miss F hy,pr_raw r r' (G \ N F y),trim,
    sub_div,mul_div_assoc,sm,pr_mass]
  unfold covar
  rw [sum_sub_distrib,← sum_mul]
  unfold ratio
  ring

lemma eval_queries (r : Rec F z W) (r' : Rec (insert R F) z W') (pos : ∀ A, 0 < W A)
    (G : Finset (Fin n)) (pp : 0 < W' G) :
    let T := G \ R
    let Q := univ \ G
    let I := Q ∩ R
    let O := Q \ R
    let D := G ∩ R
    let b := (D.card:ℝ)*z + charge F W z T D
    (1-b)*charge (insert R F) W' z G Q =
      charge F W z T I + ((I.card:ℝ)*z)*b + (1-b)*charge F W z T O + cross F W z T D O := by
  let T := G \ R
  let Q := univ \ G
  let I := Q ∩ R
  let O := Q \ R
  let D := G ∩ R
  let b := (D.card:ℝ)*z + charge F W z T D
  have hi (y) (hy : y ∈ I) :
      (1-b)*(ratio (insert R F) W' G y - 1) = (ratio F W T y - 1) + b := by
    have e : (1-b)*ratio (insert R F) W' G y = ratio F W T y :=
      pr_inside r r' pos pp (mem_inter.mp hy).2
    rw [mul_sub,e]
    ring
  have ho (y) (hy : y ∈ O) :
      (1-b)*(ratio (insert R F) W' G y - 1) =
        (1-b)*(ratio F W T y - 1) + z * ∑ x ∈ D, covar F W T x y := by
    have e : (1-b)*ratio (insert R F) W' G y =
        (1-b)*ratio F W T y + z * ∑ x ∈ D, covar F W T x y :=
      pr_outside r r' pos pp (mem_sdiff.mp hy).2
    rw [mul_sub,e]
    ring
  have si := sum_congr rfl hi
  have so := sum_congr rfl ho
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at si
  rw [← mul_sum,sum_add_distrib,← mul_sum] at so
  have splitQ : charge (insert R F) W' z G Q =
      charge (insert R F) W' z G I + charge (insert R F) W' z G O := by
    unfold charge
    unfold I O
    rw [← sum_inter_add_sum_sdiff Q R, mul_add]
  change (1-b)*charge (insert R F) W' z G Q =
    charge F W z T I + ((I.card:ℝ)*z)*b + (1-b)*charge F W z T O + cross F W z T D O
  rw [splitQ]
  unfold charge cross
  rw [mul_add (1-b),mul_left_comm (1-b) z,si,mul_left_comm (1-b) z,so]
  ring

end
end ColoringProjection

namespace ColoringProjection

lemma correction {z d m : ℝ} {k : ℕ} (zp : 0 < z) (mp : 0 ≤ m)
    (up : d ≤ 2*((k:ℝ)*z)+z) :
    ∃ n : ℕ, n ≤ k ∧ (d-z)*m-m^2 ≤ d*((n:ℝ)*z)-((n:ℝ)*z)^2 := by
  by_cases low : d ≤ z
  · refine ⟨0,Nat.zero_le _,?_⟩
    rw [Nat.cast_zero,zero_mul]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr low) mp,sq_nonneg m]
  let w := (d-z)/2
  have wp : 0 < w := by unfold w; linarith
  let n := ⌈w/z⌉₊
  have cap : n ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ zp).mpr (by unfold w; linarith))
  have lb : w ≤ (n:ℝ)*z := (div_le_iff₀ zp).mp (Nat.le_ceil _)
  have ub : (n:ℝ)*z < w+z := by
    have a : (n:ℝ) < w/z+1 := Nat.ceil_lt_add_one (div_pos wp zp).le
    have g := mul_lt_mul_of_pos_right a zp
    rwa [add_mul,div_mul_cancel₀ _ zp.ne',one_mul] at g
  let q := (n:ℝ)*z
  have sq : (q-w)^2 ≤ z*q := calc
    _ ≤ z*(q-w) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by unfold q; linarith) (sub_nonneg.mpr lb)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ wp.le) zp.le
  refine ⟨n,cap,?_⟩
  change _ ≤ d*q-q^2
  have e : d = 2*w+z := by unfold w; ring
  rw [e]
  linarith only [sq,sq_nonneg (m-w)]

end ColoringProjection

theorem coloring_profile_projection_grid {z s L E x y H C Y : ℝ} {k : ℕ}
    (zp : 0 < z) (ks : (k:ℝ)*z ≤ s) (large : s+L ≤ 1) (small : L ≤ s+z)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (paid : H+x+y ≤ E)
    (demoteD : C ≤ (1-z)*(E-H-y)) (demoteO : C ≤ (1-z)*(E-H-x))
    (pos : 0 < 1-(s-(k:ℝ)*z+x))
    (step : (1-(s-(k:ℝ)*z+x))*Y ≤
      H+((k:ℝ)*z)*(s-(k:ℝ)*z+x)+(1-(s-(k:ℝ)*z+x))*y+C)
    (bound : ∀ j : ℕ, j ≤ k →
      E ≤ (1-s+(j:ℝ)*z)*L - ((j:ℝ)*z)*(s-(j:ℝ)*z)) :
    Y ≤ L := by
  let m := min x y
  let a := (k:ℝ)*z
  have mn : 0 ≤ m := le_min xn yn
  have mx : m ≤ x := min_le_left _ _
  have my : m ≤ y := min_le_right _ _
  have ce : C ≤ (1-z)*(E-H-x-y+m) := by
    rcases le_total x y with h|h
    · unfold m
      rw [min_eq_left h,show E-H-x-y+x = E-H-y by ring]
      exact demoteD
    unfold m
    rw [min_eq_right h,sub_add_cancel]
    exact demoteO
  have ca : C ≤ E-H-x-y+(1-z)*m := by
    linarith only [ce,mul_nonneg zp.le (sub_nonneg.mpr paid)]
  let d := 2*a-s+L
  have up : d ≤ 2*((k:ℝ)*z)+z := by unfold d a; linarith
  obtain ⟨n,nk,fit⟩ := ColoringProjection.correction zp mn up
  have lower := bound (k-n) (Nat.sub_le _ _)
  rw [Nat.cast_sub nk] at lower
  have ab : 0 ≤ 1-a-L := by unfold a; linarith
  have xy : m^2 ≤ x*y := by rw [sq]; exact mul_le_mul mx my mn xn
  have p := mul_le_mul_of_nonneg_left mx ab
  have q := mul_le_mul_of_nonneg_left my (sub_nonneg.mpr ks)
  unfold d a at fit
  unfold a at p
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [step,ca,fit,lower,xy,p,q]

namespace ColoringProjection
noncomputable section
open Finset
open ColoringScan (N)
variable {n : ℕ} {F : Finset (Finset (Fin n))} {G D O I : Finset (Fin n)}
  {z E L : ℝ} {W : Finset (Fin n) → ℝ}

lemma cross_reverse (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (G D O : Finset (Fin n)) :
    cross F W z G D O = cross F W z G O D := by
  have sym (x y : Fin n) : covar F W G x y = covar F W G y x := by
    have equiv : y ∈ N F x ↔ x ∈ N F y := by
      simp only [N,mem_biUnion,mem_filter,id_eq]
      exact ⟨fun ⟨J,⟨hj,a⟩,b⟩ => ⟨J,⟨hj,b⟩,a⟩,
             fun ⟨J,⟨hj,b⟩,a⟩ => ⟨J,⟨hj,a⟩,b⟩⟩
    have diff : (G \ N F x) \ N F y = (G \ N F y) \ N F x := by
      ext; simp only [mem_sdiff]; tauto
    simp only [covar,equiv,diff,mul_comm (ratio F W G x)]
  unfold cross
  simp only [← mul_sum]
  rw [sum_comm]
  simp only [sym]

lemma split_charge (dis : Disjoint I O) :
    charge F W z G (I ∪ O) = charge F W z G I + charge F W z G O := by
  unfold charge
  rw [sum_union dis,mul_add]

lemma nonneg_charge (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    (G Q : Finset (Fin n)) : 0 ≤ charge F W z G Q := by
  exact mul_nonneg zp.le (sum_nonneg fun x _ => sub_nonneg.mpr (ratio_ge zp r pos G x))

lemma projected (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (old : ∀ A, 0 < W A ∧ charge F W z A (univ \ A) ≤ E)
    (gd : Disjoint G D)
    (doo : Disjoint D O) (di : Disjoint D I) (io : Disjoint I O)
    (full : univ \ G = I ∪ D ∪ O) :
    cross F W z G D O ≤ (1-z)*(E-charge F W z G I-charge F W z G O) := by
  have seteq : univ \ (G ∪ D) = I ∪ O := by
    rw [show univ \ (G ∪ D) = (univ \ G) \ D by ext; simp,full]
    ext x
    have a : x ∈ I → x ∉ D := fun h => disjoint_left.mp di.symm h
    have b : x ∈ O → x ∉ D := fun h => disjoint_left.mp doo.symm h
    simp only [mem_sdiff,mem_union]
    tauto
  have bound := (old (G ∪ D)).2
  rw [seteq,split_charge io] at bound
  have lift := charge_mono (G := G) (D := D) (O := I) zp r (fun A => (old A).1)
  refine le_trans (demote (O := O) zp r (fun A => (old A).1) gd) ?_
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr zl.le)
  linarith only [lift,bound]

lemma partitions (G R : Finset (Fin n)) :
    let T := G \ R
    let Q := univ \ G
    let I := Q ∩ R
    let O := Q \ R
    let D := G ∩ R
    Disjoint T D ∧ Disjoint T O ∧ Disjoint T I ∧
      Disjoint D O ∧ Disjoint D I ∧ Disjoint I O ∧
      univ \ T = I ∪ D ∪ O ∧ I.card + D.card = R.card := by
  intro T Q I O D
  have join : I ∪ D = R := by
    ext; simp only [I,D,Q,mem_union,mem_inter,mem_sdiff,mem_univ]; tauto
  have di : Disjoint D I := by
    apply disjoint_left.mpr; intro x
    simp only [D,I,Q,mem_inter,mem_sdiff,mem_univ]
    tauto
  refine ⟨?_,?_,?_,?_,di,?_,?_,?_⟩
  · apply disjoint_left.mpr; intro x; simp only [T,D,mem_inter,mem_sdiff]; tauto
  · apply disjoint_left.mpr; intro x; simp only [T,O,Q,mem_sdiff,mem_univ]; tauto
  · apply disjoint_left.mpr; intro x; simp only [T,I,Q,mem_inter,mem_sdiff,mem_univ]; tauto
  · apply disjoint_left.mpr; intro x; simp only [D,O,Q,mem_inter,mem_sdiff,mem_univ]; tauto
  · apply disjoint_left.mpr; intro x; simp only [I,O,mem_inter,mem_sdiff]; tauto
  · rw [join]; ext; simp only [T,O,Q,mem_union,mem_sdiff,mem_univ]; tauto
  · rw [← card_union_of_disjoint di.symm,join]

end
end ColoringProjection

set_option maxHeartbeats 1600000

open ColoringProjection Finset in
theorem coloring_profile_projection_step {n : ℕ} {F : Finset (Finset (Fin n))}
    {R : Finset (Fin n)} {z E L : ℝ} (zp : 0 < z) (zl : z < 1)
    (old : Safe F z E) (al : Allows z E L R.card) :
    Safe (insert R F) z L := by
  intro W' r' G
  obtain ⟨W,_,em,recW⟩ := coloring_profile_indep_recurrence F z
  have r : Rec F z W := ⟨em,recW⟩
  have ok := old W r
  have pos (S) := (ok S).1
  let T := G \ R
  let Q := univ \ G
  let I := Q ∩ R
  let O := Q \ R
  let D := G ∩ R
  obtain ⟨gd,go,gi,doo,di,io,full,card⟩ := partitions G R
  change Disjoint T D at gd
  change Disjoint T O at go
  change Disjoint T I at gi
  change Disjoint D O at doo
  change Disjoint D I at di
  change Disjoint I O at io
  change univ \ T = I ∪ D ∪ O at full
  change I.card + D.card = R.card at card
  have mm := projected zp zl r ok gd doo di io full
  have nn := projected zp zl r ok go doo.symm io.symm di.symm
    (by rw [full,union_right_comm])
  rw [cross_reverse] at nn
  have paid := (ok T).2
  have sep : Disjoint (I ∪ D) O := disjoint_union_left.mpr ⟨io,doo⟩
  rw [full,split_charge sep,split_charge di.symm] at paid
  obtain ⟨ss,sl,ls,bound⟩ := al
  have cut : (I.card:ℝ)*z + (D.card:ℝ)*z = (R.card:ℝ)*z := by
    rw [← add_mul,← Nat.cast_add,card]
  have xn := nonneg_charge zp r pos T D
  have yn := nonneg_charge zp r pos T O
  have hn := nonneg_charge zp r pos T I
  have ip : 0 ≤ (I.card:ℝ)*z := by positivity
  have dp : 0 ≤ (D.card:ℝ)*z := by positivity
  have small : E < 1 - (R.card:ℝ)*z := by
    have lo := bound 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at lo
    have n : 0 ≤ (R.card:ℝ)*z := by positivity
    by_cases h : (R.card:ℝ)*z = 0
    · rw [h] at lo ls ⊢
      linarith only [lo,ls,zl]
    have below : L < 1 := by linarith only [lt_of_le_of_ne n (Ne.symm h),sl]
    exact lo.trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left below (sub_pos.mpr ss))
  have rem : 0 < 1-((D.card:ℝ)*z+charge F W z T D) := by
    linarith only [cut,paid,ip,small,hn,yn]
  have pp : 0 < W' G := by
    rw [eval_row r r' pos]
    exact mul_pos rem (pos T)
  refine ⟨pp,?_⟩
  have ev := eval_queries r r' pos G pp
  have sub : (R.card:ℝ)*z - (I.card:ℝ)*z = (D.card:ℝ)*z := by linarith only [cut]
  apply coloring_profile_projection_grid (k := I.card) (s := (R.card:ℝ)*z) zp
    (by linarith only [cut,dp]) sl ls xn yn paid mm nn
  · rw [sub]; exact rem
  · rw [sub]; exact ev.le
  exact fun j hj => bound j (hj.trans (by omega))
