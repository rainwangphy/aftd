import AFTD.Prelude
import AFTD.Kb.Physics.CradleAdaptiveRotationRepairs
import AFTD.Kb.Physics.CradlePairedProductLinearization
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F

/-!
# cradle_interval_pole_bound

Topic: classical_mechanics   Node: 750b6fc787bf

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Clip the positive and negative parts of the scaled reciprocal independently. Each superlevel set is an interval of length at most the reciprocal of the level. Telescope the clipped sums over the finite distinct levels using the increments of twice the square root.

Let y be an increasing sequence of n reals with gap at least G>0 per index, all at distance ≥H≥G from x. If every interval of m indices has sum of w bounded in absolute value by C√m for C≥0, then |∑ wᵢ/(x−yᵢ)| ≤ 4C√(G/H)/G.
-/

open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3200
namespace CradleLevel
open Real
variable {n : ℕ}

lemma layer (f w : Fin n → ℝ) (pf : ∀ i, 0 ≤ f i) {U C : ℝ} (pu : 0 ≤ U)
    (sf : ∀ i, f i ≤ U) (pc : 0 ≤ C)
    (test : ∀ t : ℝ, 0 < t →
      |∑ i ∈ univ.filter (fun i => t ≤ f i), w i| *√t ≤ C) :
    |∑ i, w i*f i| ≤ 2*C*√U := by
  let F := fun t => ∑ i, w i*min t (f i)
  let A := fun t => univ.filter (fun i => 0 < f i ∧ f i < t)
  have bound (m : ℕ) (t : ℝ) (pt : 0 ≤ t) (h : (A t).card ≤ m) :
      |F t| ≤ 2*C*√t := by
    induction m using Nat.strong_induction_on generalizing t with
    | h m ih =>
      rcases pt.eq_or_lt with rfl|pt'
      · simp [F,fun i => min_eq_left (pf i)]
      obtain ⟨s,ps,st,hs,step⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < t ∧
          (∀ i, f i < t → f i ≤ s) ∧ |F s| ≤ 2*C*√s := by
        by_cases hn : (A t).Nonempty
        · obtain ⟨j,hj,jm⟩ := Finset.exists_max_image (A t) f hn
          have ht := (mem_filter.mp hj).2
          have sub : A (f j) ⊂ A t := by
            have ss : A (f j) ⊆ A t := by
              intro i hi
              have h' := (mem_filter.mp hi).2
              exact mem_filter.mpr ⟨mem_univ _,h'.1,h'.2.trans ht.2⟩
            exact ⟨ss,fun rev => lt_irrefl _ (mem_filter.mp (rev hj)).2.2⟩
          refine ⟨f j,ht.1.le,ht.2,?_,ih _ ((card_lt_card sub).trans_le h) (f j) ht.1.le le_rfl⟩
          intro i hi
          rcases (pf i).eq_or_lt with z|p
          · exact z.ge.trans ht.1.le
          exact jm _ (mem_filter.mpr ⟨mem_univ _,p,hi⟩)
        refine ⟨0,le_rfl,pt',?_,?_⟩
        · intro i hi
          exact le_of_not_gt fun e => hn ⟨i,mem_filter.mpr ⟨mem_univ _,e,hi⟩⟩
        simp [F,fun i => min_eq_left (pf i)]
      let W := ∑ i ∈ univ.filter (fun i => t ≤ f i), w i
      have gap : F t-F s=W*(t-s) := by
        unfold F W
        rw [←sum_sub_distrib,sum_mul,sum_filter]
        apply sum_congr rfl
        intro i _
        rcases le_or_gt t (f i) with b|b
        · rw [if_pos b,min_eq_left b,min_eq_left (st.le.trans b),mul_sub]
        rw [if_neg b.not_ge,min_eq_right b.le,min_eq_right (hs _ b),sub_self]
      have str : √s ≤ √t := Real.sqrt_le_sqrt st.le
      have d : |W| *(t-s) ≤ 2*C*(√t-√s) := by
        have eq : t-s=(√t+√s)*(√t-√s) := by
          rw [←sq_sub_sq,Real.sq_sqrt pt,Real.sq_sqrt ps]
        rw [eq,←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr str)
        have h' : |W| *√t ≤ C := test t pt'
        linarith only [h',mul_le_mul_of_nonneg_left str (abs_nonneg W)]
      have b := abs_sub_abs_le_abs_sub (F t) (F s)
      rw [gap,abs_mul,abs_of_pos (sub_pos.mpr st)] at b
      linarith only [step,b,d]
  have h := bound _ U pu le_rfl
  simpa only [F,fun i => min_eq_right (sf i)] using h

lemma half {x G H C : ℝ} (pg : 0 < G) (ph : G ≤ H) (pc : 0 ≤ C)
    (y w : Fin n → ℝ)
    (sep : ∀ i j : Fin n, i ≤ j → G*((j.val:ℝ)-i.val) ≤ y j-y i)
    (far : ∀ i, H ≤ |x-y i|)
    (cost : ∀ i j : Fin n, i ≤ j →
      |∑ k ∈ Finset.Icc i j, w k| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val))
    (s : ℝ) (sg : |s|=1) :
    |∑ i, w i*max (G/(s*(x-y i))) 0| ≤ 2*C*√(G/H) := by
  have hp := pg.trans_le ph
  let z := fun i => s*(x-y i)
  let f := fun i => max (G/z i) 0
  have hz (i) : H ≤ |z i| := by unfold z;rw [abs_mul,sg,one_mul];exact far _
  have fp (i) : 0 ≤ f i := le_max_right _ _
  have fs (i) : f i ≤ G/H := by
    refine max_le ((le_abs_self _).trans ?_) (by positivity)
    rw [abs_div,abs_of_pos pg]
    exact div_le_div_of_nonneg_left pg.le hp (hz _)
  refine layer f w fp (by positivity) fs pc ?_
  intro t pt
  let S := univ.filter (fun i => t ≤ f i)
  have mem (i) : i ∈ S ↔ 0 < z i ∧ z i ≤ G/t := by
    simp only [S,mem_filter,mem_univ,true_and,f,le_max_iff,not_le.mpr pt,or_false]
    constructor
    · intro h
      have h' : 0 < z i := by
        by_contra! nz
        exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos pg.le nz)) (pt.trans_le h)
      rw [le_div_iff₀ h'] at h
      exact ⟨h',(le_div_iff₀ pt).mpr (by linarith)⟩
    rintro ⟨h,h'⟩
    rw [le_div_iff₀ pt] at h'
    exact (le_div_iff₀ h).mpr (by linarith)
  by_cases hs : S.Nonempty
  swap
  · change |∑ i ∈ S, w i| *√t ≤ _
    simpa [not_nonempty_iff_eq_empty.mp hs] using pc
  let i := S.min' hs
  let j := S.max' hs
  have hi : i ∈ S := min'_mem _ _
  have hj : j ∈ S := max'_mem _ _
  have ij : i ≤ j := le_max' _ _ hi
  have zi := (mem i).mp hi
  have zj := (mem j).mp hj
  have mono (l k) (h : l ≤ k) : y l ≤ y k := by
    have b : (l.val:ℝ) ≤ k.val := by exact_mod_cast (show l.val ≤ k.val from h)
    linarith only [sep _ _ h,mul_nonneg pg.le (sub_nonneg.mpr b)]
  have ss : s=1 ∨ s= -1 := by
    rcases le_total 0 s with h|h
    · left; rwa [abs_of_nonneg h] at sg
    right;rw [abs_of_nonpos h] at sg;linarith
  have eq : S=Icc i j := by
    ext k
    rw [mem_Icc]
    refine ⟨fun hk => ⟨min'_le _ _ hk,le_max' _ _ hk⟩,?_⟩
    rintro ⟨u,v⟩
    rw [mem]
    have e := mono _ _ u
    have d := mono _ _ v
    unfold z at zi zj ⊢
    rcases ss with h|h <;> rw [h] at zi zj ⊢ <;> constructor <;> linarith
  have lb (k) (hk : 0 < z k) : G ≤ z k := ph.trans ((hz k).trans (abs_of_pos hk).le)
  have b : G*((j.val:ℝ)+1-i.val) ≤ G/t := by
    have t1 := lb _ zi.1
    have t2 := lb _ zj.1
    unfold z at zi zj t1 t2
    rcases ss with h|h <;> rw [h] at zi zj t1 t2 <;> linarith [sep i j ij]
  have b' : ((j.val:ℝ)+1-i.val)*t ≤ 1 := by
    rw [le_div_iff₀ pt] at b
    apply le_of_mul_le_mul_left _ pg
    linarith
  change |∑ k ∈ S, w k| *√t ≤ _
  rw [eq]
  apply (mul_le_mul_of_nonneg_right (cost _ _ ij) (Real.sqrt_nonneg t)).trans
  rw [mul_assoc,←Real.sqrt_mul (by
    have : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from ij)
    linarith)]
  exact mul_le_of_le_one_right pc (Real.sqrt_le_one.mpr b')

end CradleLevel

theorem cradle_interval_pole_bound {n : ℕ} {x G H C : ℝ}
    (pg : 0 < G) (ph : G ≤ H) (pc : 0 ≤ C) (y w : Fin n → ℝ)
    (sep : ∀ i j : Fin n, i ≤ j → G*((j.val:ℝ)-i.val) ≤ y j-y i)
    (far : ∀ i, H ≤ |x-y i|)
    (cost : ∀ i j : Fin n, i ≤ j →
      |∑ k ∈ Finset.Icc i j, w k| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    |∑ i, w i*(1/(x-y i))| ≤ 4*C*Real.sqrt (G/H)/G := by
  have pos := CradleLevel.half pg ph pc y w sep far cost 1 (by norm_num)
  have neg := CradleLevel.half pg ph pc y w sep far cost (-1) (by norm_num)
  have eq : (∑ i, w i*max (G/(1*(x-y i))) 0) - (∑ i, w i*max (G/(-1*(x-y i))) 0) =
      G*(∑ i, w i*(1/(x-y i))) := by
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [one_mul,neg_one_mul,div_neg,←mul_sub,max_zero_sub_max_neg_zero_eq_self]
    ring
  have z := (abs_sub _ _).trans (add_le_add pos neg)
  rw [eq,abs_mul,abs_of_pos pg] at z
  rw [le_div_iff₀ pg]
  linarith only [z]
