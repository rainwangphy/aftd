import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankOneLayerCeiling

/-!
# condorcet_rank_one_layer_strict

Topic: social_choice   Node: 762471ccf4cd

Provenance: original. Related work: OP-4157, harvest IN-2926. IN-2651, state/campaigns/condorcet_four_tools/one_layer.md and experiments 76081–87. Completes the percentile argument for strict scores in a one-layer version of the designated coordinate idea of https://arxiv.org/abs/2608.06872. The joint opposition question is from https://hexagonmath.org/pdf/2611.00898v1.

Let α be a finite type, p a real weight on α with p(i) ≥ 0 for every i and sum one, and X any natural-valued score of an own seed s in α and an ordered tuple t of four seeds in α. Give each vertex an independent seed with law p. Use this same score rule at the root and at its four children, each using its own seed and its four immediate child seeds. The probability that the root strictly outscores all four children is less than 2497/5000. Specifically, write E p for averaging one seed and marg p for averaging a function of an own seed and a tuple over the tuple alone, with four independent draws from p. For threshold x and seed i let below p X x i be the probability over a fresh tuple u that X(i,u) < x. At s,t set x = X(s,t). Take the product of below p X x i evaluated at the four respective seeds i in t, counting repetitions. In RankLayer notation this product is four (below p X x) t. Average the product first over t by marg p and then over s by E p. It is this double average that is strictly less than 2497/5000.
-/

open RankLayer
namespace RankLayer

noncomputable section
variable {α : Type} [Fintype α]

def band (r : ℝ) (x : ℕ) : ℝ := min 1 (max 0 (r-x))

lemma band_mono {a b : ℝ} (h : a ≤ b) (x : ℕ) : band a x ≤ band b x :=
  min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

lemma band_lt {r : ℝ} {x y : ℕ} (h : 0 < band r x) (hy : y < x) :
    band r y = 1 := by
  have hr : (x:ℝ) < r := by
    have g := lt_of_lt_of_le h (min_le_right 1 (max 0 (r-(x:ℝ))))
    rcases lt_max_iff.mp g with g|g
    · exact (lt_irrefl _ g).elim
    · linarith
  have hs : (y:ℝ)+1 ≤ x := by exact_mod_cast hy
  exact min_eq_left (le_max_of_le_right (by linarith))

lemma choose_bands (p : α → ℝ) (pt : (∑ i, p i)=1) (X : α → Four α → ℕ) :
    ∃ a b : ℝ, a ≤ b ∧
    E p (marg p (fun i t => band a (X i t))) = 613/1000 ∧
    E p (marg p (fun i t => band b (X i t))) = 836/1000 := by
  let F := fun r => E p (marg p (fun i t => band r (X i t)))
  have cont : Continuous F := by
    simp only [F, E, marg, band]
    fun_prop
  let M := Finset.univ.sup (fun i => Finset.univ.sup (X i))
  have top (i t) : X i t ≤ M :=
    (Finset.le_sup (f:=X i) (Finset.mem_univ t)).trans
      (Finset.le_sup (f:=fun j => Finset.univ.sup (X j)) (Finset.mem_univ i))
  have fixed (c : ℝ) : E p (marg p (fun _ _ => c)) = c := by
    change E p (fun _ => E (four p) (fun _ => c)) = c
    rw [const (fourTotal pt), const pt]
  have fz : F 0 = 0 := by
    have h (x : ℕ) : band 0 x = 0 := by
      rw [band,max_eq_left (by simp),min_eq_right (by norm_num)]
    simp only [F,h]
    exact fixed _
  have fm : F (M+1) = 1 := by
    have h (i t) : band (M+1) (X i t) = 1 := by
      have u : (X i t:ℝ) ≤ M := by exact_mod_cast top i t
      exact min_eq_left (le_max_of_le_right (by linarith))
    simp only [F,h]
    exact fixed _
  obtain ⟨a,ha,fa⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ M+1)
    cont.continuousOn (show (613/1000:ℝ) ∈ Set.Icc (F 0) (F (M+1)) by
      rw [fz,fm]; constructor <;> norm_num)
  obtain ⟨b,hb,fb⟩ := intermediate_value_Icc ha.2 cont.continuousOn
    (show (836/1000:ℝ) ∈ Set.Icc (F a) (F (M+1)) by
      rw [fa,fm]; constructor <;> norm_num)
  exact ⟨a,b,hb.1,fa,fb⟩

omit [Fintype α] in
lemma four_mono {f g : α → ℝ} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i)
    (t : Four α) : four f t ≤ four g t := by
  have hg (i) := (hf i).trans (h i)
  exact mul_le_mul (mul_le_mul (mul_le_mul (h _) (h _) (hf _) (hg _))
    (h _) (hf _) (mul_nonneg (hg _) (hg _))) (h _) (hf _)
    (mul_nonneg (mul_nonneg (hg _) (hg _)) (hg _))

def below (p : α → ℝ) (X : α → Four α → ℕ) (x : ℕ) :=
  marg p (fun i t => if X i t < x then 1 else 0)

lemma below_band {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (X : α → Four α → ℕ)
    {x : ℕ} {r : ℝ} (hr : 0 < band r x) (i : α) :
    below p X x i ≤ marg p (fun j t => band r (X j t)) i := by
  apply mono (pos hp)
  intro u
  by_cases e : X i u < x
  · simp only [if_pos e, band_lt hr e, le_refl]
  · simp only [if_neg e]
    exact le_min zero_le_one (le_max_left _ _)

end
end RankLayer

set_option maxHeartbeats 900000

theorem condorcet_rank_one_layer_strict {α : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (pt : (∑ i, p i)=1) (X : α → RankLayer.Four α → ℕ) :
    RankLayer.E p (RankLayer.marg p (fun s t =>
      RankLayer.four (RankLayer.below p X (X s t)) t)) < 2497/5000 := by
  obtain ⟨a,b,ab,fa,fb⟩ := choose_bands p pt X
  let A := fun i t => band a (X i t)
  let C := fun i t => band b (X i t)
  let B := fun i t => C i t - A i t
  have law (i t) : 0 ≤ A i t ∧ 0 ≤ B i t ∧ A i t+B i t ≤ 1 := by
    refine ⟨le_min zero_le_one (le_max_left _ _),sub_nonneg.mpr (band_mono ab _),?_⟩
    rw [show A i t + B i t = C i t by unfold B; ring]
    exact min_le_left _ _
  have bc (i) : marg p B i = marg p C i - marg p A i :=
    RankLayer.sub _ _ _
  have mb : E p (marg p B) = 223/1000 := by
    rw [show marg p B = fun i => marg p C i - marg p A i from funext bc, RankLayer.sub]
    change E p (marg p A) = _ at fa
    change E p (marg p C) = _ at fb
    linarith only [fa,fb]
  refine lt_of_le_of_lt ?_ (condorcet_rank_one_layer_ceiling p A B hp pt law fa mb)
  apply RankLayer.mono hp
  intro s
  apply RankLayer.mono (pos hp)
  intro t
  let f := below p X (X s t)
  have f0 (i) : 0 ≤ f i := by
    apply Finset.sum_nonneg
    exact fun u _ => mul_nonneg (pos hp _) (by dsimp only; split <;> norm_num)
  have f1 (i) : f i ≤ 1 := by
    refine le_trans ?_ (RankLayer.const (fourTotal pt) 1).le
    apply RankLayer.mono (pos hp)
    intro u
    dsimp only
    split <;> norm_num
  have full : four f t ≤ 1 := by
    simpa [four] using four_mono f0 f1 t
  have low : A s t * four f t ≤ A s t * four (marg p A) t := by
    rcases (law s t).1.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (four_mono f0 (below_band hp X h) t) h.le
  have mid : B s t * four f t ≤ B s t * four (fun i => marg p A i + marg p B i) t := by
    rcases (law s t).2.1.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    have hc : 0 < C s t := lt_of_le_of_lt (law s t).1 (sub_pos.mp h)
    refine mul_le_mul_of_nonneg_left (four_mono f0 ?_ t) h.le
    intro i
    rw [bc,add_comm,sub_add_cancel]
    exact below_band hp X hc i
  have hi := mul_le_mul_of_nonneg_left full (sub_nonneg.mpr (law s t).2.2)
  change four f t ≤ credit p A B s t
  unfold credit
  linarith only [hi,low,mid]
