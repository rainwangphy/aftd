import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs
import AFTD.Kb.Tcs.C

/-!
# cv_sp_normalized_odds_strong_local_increase

Topic: quantum_mechanics   Node: 8c43883581f2

Provenance: helper lemma. Strict one-sided critical multipliers for OP-3076

For every non-leaf binary series-parallel tree and every interior input r there is a neighborhood of r and a positive constant c such that the normalized output odds increase by at least c times the increase in input, for every ordered pair of points in that neighborhood.
-/

namespace CVOddsWork

noncomputable def seriesQ (a b x : ℝ) : ℝ := a*b*x/(1+(a+b)*x)

theorem series_increment_lower (a b A B x y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hA : a ≤ A) (hB : b ≤ B)
    (hx : 0 < x) (hxy : x ≤ y) :
    a*b*(y-x)/((1+(a+b)*x)*(1+(a+b)*y)) ≤ seriesQ A B y-seriesQ a b x := by
  have hA0 : 0 < A := lt_of_lt_of_le ha hA
  have hB0 : 0 < B := lt_of_lt_of_le hb hB
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hdx : 0 < 1+(a+b)*x := by positivity
  have hdy : 0 < 1+(a+b)*y := by positivity
  have hdY : 0 < 1+(A+B)*y := by positivity
  have hterm1 : 0 ≤ a*A*(B-b) := mul_nonneg (mul_nonneg ha.le hA0.le) (sub_nonneg.mpr hB)
  have hterm2 : 0 ≤ b*B*(A-a) := mul_nonneg (mul_nonneg hb.le hB0.le) (sub_nonneg.mpr hA)
  have hterms : 0 ≤ y*(a*A*(B-b)+b*B*(A-a)) := mul_nonneg hy.le (add_nonneg hterm1 hterm2)
  have hprod : a*b ≤ A*B := mul_le_mul hA hB hb.le hA0.le
  have hcross : a*b*(1+(A+B)*y) ≤ A*B*(1+(a+b)*y) := by nlinarith [hterms]
  have comp : seriesQ a b y ≤ seriesQ A B y := by
    unfold seriesQ
    rw [div_le_div_iff₀ hdy hdY]
    have hc := mul_nonneg (sub_nonneg.mpr hcross) hy.le
    nlinarith [hc]
  have identity : seriesQ a b y-seriesQ a b x =
      a*b*(y-x)/((1+(a+b)*x)*(1+(a+b)*y)) := by
    unfold seriesQ
    field_simp
    <;> ring
  linarith

theorem parallel_increment_lower (a b A B x y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hA : a ≤ A) (hB : b ≤ B)
    (hx : 0 < x) (hxy : x ≤ y) :
    a*b*(y-x) ≤ (max A B+A*B*y)-(max a b+a*b*x) := by
  have hA0 : 0 < A := lt_of_lt_of_le ha hA
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hprod : a*b ≤ A*B := mul_le_mul hA hB hb.le hA0.le
  have hmax : max a b ≤ max A B := max_le_max hA hB
  have hterm : 0 ≤ (A*B-a*b)*y := mul_nonneg (sub_nonneg.mpr hprod) hy.le
  nlinarith

theorem series_uniform_increment (a b A B x y M N a0 b0 : ℝ)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (ha : a0 ≤ a) (hb : b0 ≤ b)
    (hA : a ≤ A) (hB : b ≤ B) (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ N)
    (hM : 0 ≤ M) (hsum : A+B ≤ M) :
    a0*b0*(y-x)/(1+M*N)^2 ≤ seriesQ A B y-seriesQ a b x := by
  have ha' : 0 < a := lt_of_lt_of_le ha0 ha
  have hb' : 0 < b := lt_of_lt_of_le hb0 hb
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hN : 0 < N := lt_of_lt_of_le hy hyN
  have hdx : 0 < 1+(a+b)*x := by positivity
  have hdy : 0 < 1+(a+b)*y := by positivity
  have hD : 0 < 1+M*N := by positivity
  have hD0 : 0 ≤ (1+M*N)^2 := sq_nonneg _
  have hs : a+b ≤ M := by linarith
  have hxN : x ≤ N := le_trans hxy hyN
  have sumpos : 0 ≤ a+b := by positivity
  have hdenx : 1+(a+b)*x ≤ 1+M*N := by
    have z := mul_le_mul hs hxN hx.le hM
    linarith
  have hdeny : 1+(a+b)*y ≤ 1+M*N := by
    have z := mul_le_mul hs hyN (le_trans hx.le hxy) hM
    linarith
  have hden : (1+(a+b)*x)*(1+(a+b)*y) ≤ (1+M*N)^2 := by
    nlinarith [mul_le_mul hdenx hdeny hdy.le hD.le]
  have hab : a0*b0 ≤ a*b := mul_le_mul ha hb hb0.le ha'.le
  have hdel : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hnum : a0*b0*(y-x) ≤ a*b*(y-x) := mul_le_mul_of_nonneg_right hab hdel
  have hcross : a0*b0*(y-x)*((1+(a+b)*x)*(1+(a+b)*y)) ≤ a*b*(y-x)*(1+M*N)^2 := by
    calc
      _ ≤ a0*b0*(y-x)*(1+M*N)^2 := mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hnum hD0
  have left : a0*b0*(y-x)/(1+M*N)^2 ≤ a*b*(y-x)/((1+(a+b)*x)*(1+(a+b)*y)) := by
    exact (div_le_div_iff₀ (pow_pos hD _) (mul_pos hdx hdy)).mpr hcross
  exact left.trans (series_increment_lower a b A B x y ha' hb' hA hB hx hxy)

open SeriesParallelTree cv_negativity_hierarchical_unique_transition_sp_motifs

theorem series_reciprocal (a b X : ℝ) (ha : 0<a) (hb : 0<b) (hx : 0<X) :
    1/(1/(a*b*X)+1/a+1/b)=a*b*X/(1+(a+b)*X) := by
  have hd1 : 0 < 1/(a*b*X)+1/a+1/b := by positivity
  have hd2 : 0 < 1+(a+b)*X := by positivity
  field_simp [ne_of_gt ha,ne_of_gt hb,ne_of_gt hx,ne_of_gt hd1,ne_of_gt hd2]
  <;> ring

theorem series_identity (A B : SeriesParallelTree) (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    cvQ (SeriesParallelTree.series A B) t = seriesQ (cvQ A t) (cvQ B t) (t/(1-t)) := by
  rw [Q_series A B t ht0 ht1]
  have ha := Q_pos A t ht0 ht1
  have hb := Q_pos B t ht0 ht1
  have hx : 0<t/(1-t) := by positivity
  exact series_reciprocal _ _ _ ha hb hx

theorem odds_interval (A B : SeriesParallelTree) (lo hi : ℝ)
    (hlo : 0<lo) (hhi : hi<1) (hlh : lo<hi) :
    ∃ c : ℝ, 0<c ∧ ∀ x y : ℝ, lo≤x → x≤y → y≤hi →
      c*(y-x) ≤ cvQ (.series A B) y-cvQ (.series A B) x ∧
      c*(y-x) ≤ cvQ (.parallel A B) y-cvQ (.parallel A B) x := by
  let a0 := cvQ A lo
  let b0 := cvQ B lo
  let M := cvQ A hi+cvQ B hi
  let N := hi/(1-hi)
  let D := 1+M*N
  have hlo1 : lo<1 := lt_trans hlh hhi
  have hhi0 : 0<hi := lt_trans hlo hlh
  have ha0 : 0<a0 := Q_pos A lo hlo hlo1
  have hb0 : 0<b0 := Q_pos B lo hlo hlo1
  have hM : 0≤M := by
    dsimp [M]
    exact add_nonneg (Q_pos A hi hhi0 hhi).le (Q_pos B hi hhi0 hhi).le
  have hN : 0<N := by dsimp [N]; positivity
  have hD1 : 1≤D := by dsimp [D]; nlinarith [mul_nonneg hM hN.le]
  have hD : 0<D := by linarith
  have hD2 : 1≤D^2 := by nlinarith
  have hab : 0<a0*b0 := mul_pos ha0 hb0
  let c := a0*b0/D^2
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro x y hlx hxy hyh
  have hx0 : 0<x := lt_of_lt_of_le hlo hlx
  have hy0 : 0<y := lt_of_lt_of_le hx0 hxy
  have hy1 : y<1 := lt_of_le_of_lt hyh hhi
  have hx1 : x<1 := lt_of_le_of_lt hxy hy1
  have hxh : x≤hi := le_trans hxy hyh
  have hly : lo≤y := le_trans hlx hxy
  have monoA : MonotoneOn (cvQ A) (Set.Icc lo hi) := by
    intro t ht u hu htu
    rcases htu.eq_or_lt with e|e
    · subst u; exact le_rfl
    · exact Q_weak_mono A t u (lt_of_lt_of_le hlo ht.1) e (lt_of_le_of_lt hu.2 hhi)
  have monoB : MonotoneOn (cvQ B) (Set.Icc lo hi) := by
    intro t ht u hu htu
    rcases htu.eq_or_lt with e|e
    · subst u; exact le_rfl
    · exact Q_weak_mono B t u (lt_of_lt_of_le hlo ht.1) e (lt_of_le_of_lt hu.2 hhi)
  have hal : a0≤cvQ A x := monoA ⟨le_rfl,hlh.le⟩ ⟨hlx,hxh⟩ hlx
  have hbl : b0≤cvQ B x := monoB ⟨le_rfl,hlh.le⟩ ⟨hlx,hxh⟩ hlx
  have ha : cvQ A x≤cvQ A y := monoA ⟨hlx,hxh⟩ ⟨hly,hyh⟩ hxy
  have hb : cvQ B x≤cvQ B y := monoB ⟨hlx,hxh⟩ ⟨hly,hyh⟩ hxy
  have hau : cvQ A y≤cvQ A hi := monoA ⟨hly,hyh⟩ ⟨hlh.le,le_rfl⟩ hyh
  have hbu : cvQ B y≤cvQ B hi := monoB ⟨hly,hyh⟩ ⟨hlh.le,le_rfl⟩ hyh
  have hsum : cvQ A y+cvQ B y≤M := by dsimp [M]; linarith
  let X := x/(1-x)
  let Y := y/(1-y)
  have hX : 0<X := by dsimp [X]; positivity
  have hY : 0<Y := by dsimp [Y]; positivity
  have hXY : X≤Y := by
    dsimp [X,Y]
    rw [div_le_div_iff₀ (by linarith : 0<1-x) (by linarith : 0<1-y)]
    nlinarith
  have hYN : Y≤N := by
    dsimp [Y,N]
    rw [div_le_div_iff₀ (by linarith : 0<1-y) (by linarith : 0<1-hi)]
    nlinarith
  have hdelta : y-x≤Y-X := by
    have hd : 0<(1-x)*(1-y) := mul_pos (by linarith) (by linarith)
    have hdle : (1-x)*(1-y)≤1 := by nlinarith [mul_nonneg hx0.le (by linarith : 0≤1-y)]
    have hh : 0≤(y-x)*(1-(1-x)*(1-y)) := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hdle)
    have hid : Y-X=(y-x)/((1-x)*(1-y)) := by
      dsimp [X,Y]
      have hxne : 1-x≠0 := by linarith
      have hyne : 1-y≠0 := by linarith
      field_simp [hxne,hyne]
      <;> ring
    rw [hid,le_div_iff₀ hd]
    nlinarith
  have hseries := series_uniform_increment (cvQ A x) (cvQ B x) (cvQ A y) (cvQ B y) X Y M N a0 b0 ha0 hb0 hal hbl ha hb hX hXY hYN hM hsum
  have hparallel := parallel_increment_lower (cvQ A x) (cvQ B x) (cvQ A y) (cvQ B y) X Y
    (Q_pos A x hx0 hx1) (Q_pos B x hx0 hx1) ha hb hX hXY
  have hbase : c*(y-x)≤a0*b0*(Y-X)/D^2 := by
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg D)
    exact mul_le_mul_of_nonneg_left hdelta hab.le
  have hcle : c≤a0*b0 := by
    dsimp [c]
    rw [div_le_iff₀ (pow_pos hD _)]
    nlinarith [mul_nonneg hab.le (sub_nonneg.mpr hD2)]
  have hbase2 : c*(y-x)≤a0*b0*(Y-X) := by
    have d0 : 0≤y-x := sub_nonneg.mpr hxy
    have d1 : 0≤Y-X := sub_nonneg.mpr hXY
    exact (mul_le_mul_of_nonneg_right hcle d0).trans (mul_le_mul_of_nonneg_left hdelta hab.le)
  constructor
  · rw [series_identity A B x hx0 hx1,series_identity A B y hy0 hy1]
    exact hbase.trans hseries
  · rw [Q_parallel A B x hx0 hx1,Q_parallel A B y hy0 hy1]
    have hablow : a0*b0≤cvQ A x*cvQ B x := mul_le_mul hal hbl hb0.le (Q_pos A x hx0 hx1).le
    have hstep : a0*b0*(Y-X)≤cvQ A x*cvQ B x*(Y-X) := mul_le_mul_of_nonneg_right hablow (sub_nonneg.mpr hXY)
    exact (hbase2.trans hstep).trans hparallel

theorem strong_both (A B : SeriesParallelTree) (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    ∃ ε c : ℝ, 0<ε ∧ 0<c ∧ ∀ x y : ℝ, r-ε≤x → x≤y → y≤r+ε →
      c*(y-x) ≤ cvQ (.series A B) y-cvQ (.series A B) x ∧
      c*(y-x) ≤ cvQ (.parallel A B) y-cvQ (.parallel A B) x := by
  have hlo : 0<r/2 := by linarith [hr.1]
  have hhi : (r+1)/2<1 := by linarith [hr.2]
  have hlh : r/2<(r+1)/2 := by linarith
  obtain ⟨c,hc,h⟩ := odds_interval A B (r/2) ((r+1)/2) hlo hhi hlh
  let ε := min (r/2) ((1-r)/2)
  have he : 0<ε := by
    dsimp [ε]
    exact lt_min (by linarith [hr.1]) (by linarith [hr.2])
  refine ⟨ε,c,he,hc,?_⟩
  intro x y hx hxy hy
  have e1 : ε≤r/2 := min_le_left _ _
  have e2 : ε≤(1-r)/2 := min_le_right _ _
  apply h x y _ hxy _ <;> linarith

end CVOddsWork
open CVOddsWork

open cv_negativity_hierarchical_unique_transition_sp_motifs in
theorem cv_sp_normalized_odds_strong_local_increase (H : SeriesParallelTree) (hne : H ≠ SeriesParallelTree.leaf)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ x y : ℝ,
      r-ε ≤ x → x ≤ y → y ≤ r+ε →
      c*(y-x) ≤ cvQ H y-cvQ H x := by
  cases H with
  | leaf => exact (hne rfl).elim
  | series A B =>
    obtain ⟨ε,c,he,hc,h⟩ := strong_both A B r hr
    exact ⟨ε,c,he,hc,fun x y hx hxy hy => (h x y hx hxy hy).1⟩
  | parallel A B =>
    obtain ⟨ε,c,he,hc,h⟩ := strong_both A B r hr
    exact ⟨ε,c,he,hc,fun x y hx hxy hy => (h x y hx hxy hy).2⟩
