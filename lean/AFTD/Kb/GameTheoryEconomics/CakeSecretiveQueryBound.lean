import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeSecretiveQueryCertificate
import AFTD.Kb.GameTheoryEconomics.CakeSecretiveFieldPartition
import AFTD.Kb.GameTheoryEconomics.CakeFiniteQueryGameCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_secretive_query_bound

Topic: fair_division   Node: 2e259ca7cf6d

Provenance: original. Related work: OP-4191, IN-2663, session 6. Experiments 76259, 76264. Compare Theorem 5 in https://arxiv.org/abs/1811.10859 on approximation with fragmented shares and https://arxiv.org/abs/2311.02075 for four-agent connected approximation. Uses the exact real secretive partition step in cake_secretive_field_partition. No polynomial running time is claimed.

For any natural numbers n and m with m positive and any a in Fin n, there is a protocol p of type RwCakeProtocol n with rw_cake_queries_le (n+2*((n-1)*(m-1))) p and cake_secretive_query_certificate a m p (fun _ => True).
-/

set_option maxHeartbeats 1400000

namespace CakeGuestTree
open Finset MeasureTheory TwoIntervals CakeGrid
open scoped Classical
noncomputable section
variable {n m d : ℕ} {a : Fin n} {P Q : Profile n → Prop}

def Win (a : Fin n) (m d : ℕ) (P : Profile n → Prop) :=
  ∃ p, rw_cake_queries_le d p ∧ cake_secretive_query_certificate a m p P

lemma weaken (p : RwCakeProtocol n) (ok : cake_secretive_query_certificate a m p P)
    (inc : ∀ μ, is_cake_profile μ → Q μ → P μ) :
    cake_secretive_query_certificate a m p Q := by
  induction p generalizing P Q with
  | leaf k t owner =>
    rw [cake_secretive_query_certificate] at ok ⊢
    intro s
    obtain ⟨f,e⟩ := ok s
    exact ⟨f,fun μ h q => e μ h (inc μ h q)⟩
  | eval i x y next ih =>
    rw [cake_secretive_query_certificate] at ok ⊢
    exact fun r => ih _ (ok r) (fun μ h q => ⟨inc μ h q.1,q.2⟩)
  | cut i x v next ih =>
    rw [cake_secretive_query_certificate] at ok ⊢
    exact ⟨fun y => ih _ (ok.1 y) (fun μ h q => ⟨inc μ h q.1,q.2⟩),
      ih _ ok.2 (fun μ h q => ⟨inc μ h q.1,q.2⟩)⟩

lemma Win.sub (w : Win a m d P) (inc : ∀ μ, is_cake_profile μ → Q μ → P μ) :
    Win a m d Q := by
  obtain ⟨p,b,h⟩ := w
  exact ⟨p,b,weaken p h inc⟩

lemma empty (bad : ∀ μ, is_cake_profile μ → P μ → False) : Win a m d P := by
  refine ⟨.leaf 0 (fun _ => 0) (fun _ => a),by simp [rw_cake_queries_le],?_⟩
  rw [cake_secretive_query_certificate]
  exact fun _ => ⟨fun _ => 0,fun μ h q => (bad _ h q).elim⟩

lemma prefixMark (i : Fin n) (v : ℝ) (b : 0 ≤ v ∧ v ≤ 1)
    (step : ∀ y, Win a m d (fun μ => P μ ∧ 0 ≤ y ∧ y ≤ 1 ∧ data μ i y = v)) :
    Win a m (d+1) P := by
  have none : Win a m d (fun μ => P μ ∧ ∀ y, 0 ≤ y → y ≤ 1 → val μ i (0,y) ≠ v) := by
    apply empty
    intro μ h t
    obtain ⟨p,q,_,one,_,_⟩ := bounded h i
    obtain ⟨y,hy,ho,e⟩ := point (μ i) zero_le_one b.1 (b.2.trans_eq one.symm)
    exact t.2 y hy ho e
  unfold Win at step
  choose next be g using step
  obtain ⟨p,bp,gp⟩ := none
  refine ⟨.cut i 0 v (fun r => Option.elim r p next),?_,?_⟩
  · rw [rw_cake_queries_le]
    intro r
    cases r with
    | none => exact bp
    | some y => exact be y
  rw [cake_secretive_query_certificate]
  exact ⟨g,gp⟩

lemma prefixValue (i : Fin n) (x : ℝ)
    (step : ∀ y, Win a m d (fun μ => P μ ∧ data μ i x = y)) :
    Win a m (d+1) P := by
  unfold Win at step
  choose next b g using step
  exact ⟨.eval i 0 x next,b,g⟩

variable {ι : Type}
lemma collect (S : Finset ι) (i : ι → Fin n) (v : ι → ℝ)
    (hb : ∀ j ∈ S, 0 ≤ v j ∧ v j ≤ 1)
    (step : ∀ (p r : ι → ℝ), Win a m d (fun μ => P μ ∧ ∀ j ∈ S,
      0 ≤ p j ∧ p j ≤ 1 ∧ data μ (i j) (p j) = v j ∧ data μ a (p j) = r j)) :
    Win a m (d+2*S.card) P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    simp only [card_empty,mul_zero,add_zero]
    exact (step (fun _ => 0) (fun _ => 0)).sub (by simp)
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj,Nat.mul_add,Nat.mul_one,←Nat.add_assoc]
    apply prefixMark (i j) (v j) (hb _ (mem_insert_self _ _))
    intro x
    apply prefixValue a x
    intro y
    apply ih (fun t ht => hb _ (mem_insert_of_mem ht))
    intro p r
    apply (step (Function.update p j x) (Function.update r j y)).sub
    rintro μ _ ⟨⟨⟨q,z,o,h⟩,g⟩,all⟩
    refine ⟨q,fun t ht => ?_⟩
    rcases mem_insert.mp ht with rfl|ht0
    · simp only [Function.update_self]
      exact ⟨z,o,h,g⟩
    have ne : t ≠ j := by rintro rfl; exact hj ht0
    rw [Function.update_of_ne ne,Function.update_of_ne ne]
    exact all _ ht0

lemma askTargets (S : Finset ℕ) (v : ℕ → ℝ)
    (hb : ∀ j ∈ S, 0 ≤ v j ∧ v j ≤ 1)
    (step : ∀ y : ℕ → ℝ, Win a m d (fun μ => P μ ∧ ∀ j ∈ S, data μ a (y j) = v j)) :
    Win a m (d+S.card) P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    simp only [card_empty,add_zero]
    exact (step (fun _ => 0)).sub (by simp)
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj,←Nat.add_assoc]
    apply prefixMark a (v j) (hb _ (mem_insert_self _ _))
    intro x
    apply ih (fun t ht => hb _ (mem_insert_of_mem ht))
    intro y
    apply (step (Function.update y j x)).sub
    rintro μ _ ⟨⟨q,_,_,h⟩,all⟩
    refine ⟨q,fun t ht => ?_⟩
    rcases mem_insert.mp ht with rfl|ht0
    · rw [Function.update_self]
      exact h
    rw [Function.update_of_ne (show t ≠ j by rintro rfl; exact hj ht0)]
    exact all _ ht0


def Bracket (S : Finset ℝ) (t x : ℝ) :=
  ∀ p ∈ S, (p ≤ t → p ≤ x) ∧ (t ≤ p → x ≤ p)

variable {S : Finset ℝ} {t : ℕ → ℝ} {ν : Profile n}

lemma fitMark (z : 0 ∈ S) (o : 1 ∈ S) {t : ℝ}
    (b : 0 ≤ t ∧ t ≤ 1) (a : Fin n) (ν : Profile n) (hν : is_cake_profile ν) (y : ℝ) :
    ∃ x, Bracket S t x ∧ ∀ μ, is_cake_profile μ →
      (∀ p ∈ S, data μ a p = data ν a p) → data μ a y = data ν a t →
        data μ a x = data ν a t := by
  obtain ⟨l,hl,lo⟩ := (S.filter (· ≤ t)).exists_max_image id
    ⟨0,mem_filter.mpr ⟨z,b.1⟩⟩
  obtain ⟨r,hr,hi⟩ := (S.filter (t ≤ ·)).exists_min_image id
    ⟨1,mem_filter.mpr ⟨o,b.2⟩⟩
  obtain ⟨ls,lt⟩ := mem_filter.mp hl
  obtain ⟨rs,tr⟩ := mem_filter.mp hr
  refine ⟨max l (min y r),fun p hp =>
    ⟨fun h => (show p ≤ l from lo _ (mem_filter.mpr ⟨hp,h⟩)).trans (le_max_left _ _),
     fun h => le_trans (max_le (lt.trans tr) (min_le_right _ _))
       (show r ≤ p from hi _ (mem_filter.mpr ⟨hp,h⟩))⟩,?_⟩
  intro μ hμ e q
  have m := (bounded hμ a).2.2.2.2.1
  have n := (bounded hν a).2.2.2.2.1
  rcases le_total y r with h|h
  · rw [min_eq_left h]
    rcases le_total l y with k|k
    · rw [max_eq_right k,q]
    rw [max_eq_left k]
    exact le_antisymm ((e _ ls).trans_le (n lt)) (q.symm.trans_le (m k))
  rw [min_eq_right h,max_eq_right (lt.trans tr)]
  exact le_antisymm ((m h).trans_eq q) ((n tr).trans_eq (e _ rs).symm)

lemma seqmono {k : ℕ} (w : ∀ j < k, t j ≤ t (j+1)) {i j : ℕ} (le : i ≤ j) (hj : j ≤ k) :
    t i ≤ t j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (w j hj)

lemma align (hν : is_cake_profile ν) (a : Fin n)
    (z : 0 ∈ S) (o : 1 ∈ S) (tz : t 0 = 0) (to' : t (n+1) = 1)
    (mon : ∀ j < n+1, t j ≤ t (j+1)) (y : ℕ → ℝ) :
    ∃ u : ℕ → ℝ, u 0 = 0 ∧ u (n+1) = 1 ∧ (∀ j < n+1, u j ≤ u (j+1)) ∧
      (∀ j ≤ n+1, Bracket S (t j) (u j)) ∧
      ∀ μ, is_cake_profile μ → (∀ p ∈ S, data μ a p = data ν a p) →
        (∀ j ∈ Finset.Ioo 0 (n+1), data μ a (y j) = data ν a (t j)) →
        ∀ j ≤ n+1, data μ a (u j) = data ν a (t j) := by
  classical
  have b (j) (h : j ≤ n+1) : 0 ≤ t j ∧ t j ≤ 1 :=
    ⟨tz.symm.trans_le (seqmono mon (Nat.zero_le _) h),(seqmono mon h le_rfl).trans_eq to'⟩
  have get (j) : ∃ x, j ≤ n+1 → Bracket S (t j) x ∧
      ∀ μ, is_cake_profile μ → (∀ p ∈ S, data μ a p = data ν a p) →
        (∀ i ∈ Finset.Ioo 0 (n+1), data μ a (y i) = data ν a (t i)) → data μ a x = data ν a (t j) := by
    by_cases e : j ≤ n+1
    case neg => exact ⟨0,fun h => (e h).elim⟩
    obtain ⟨x,hx,g⟩ := fitMark z o (b j e) a ν hν (y j)
    refine ⟨x,fun _ => ⟨hx,fun μ hm eq ey => ?_⟩⟩
    by_cases u : j=0
    · rw [u,tz] at hx ⊢
      have h := hx 0 z
      rw [le_antisymm (h.2 le_rfl) (h.1 le_rfl),eq _ z]
    by_cases v : j=n+1
    · rw [v,to'] at hx ⊢
      have h := hx 1 o
      rw [le_antisymm (h.2 le_rfl) (h.1 le_rfl),eq _ o]
    exact g μ hm eq (ey j (Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero u,e.lt_of_ne v⟩))
  choose x gx using get
  let u (j : ℕ) := (range (j+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) x
  have above (j) : x j ≤ u j := le_sup' x (mem_range.mpr (Nat.lt_succ_self j))
  have bound (j) (hj : j ≤ n+1) : Bracket S (t j) (u j) := by
    intro p hp
    refine ⟨fun h => ((gx j hj).1 p hp).1 h |>.trans (above j),fun h => ?_⟩
    apply Finset.sup'_le
    intro i hi
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    exact ((gx i (le.trans hj)).1 p hp).2 ((seqmono mon le hj).trans h)
  have f := bound 0 (Nat.zero_le _) 0 z
  have w := bound (n+1) le_rfl 1 o
  refine ⟨u,le_antisymm (f.2 tz.le) (f.1 tz.ge),le_antisymm (w.2 to'.le) (w.1 to'.ge),?_,bound,?_⟩
  · intro j _
    exact Finset.sup'_le _ _ fun i hi => le_sup' x (range_mono (Nat.le_succ _) hi)
  intro μ hm e ey j hj
  have r (i) (hi : i ≤ n+1) := (gx i hi).2 μ hm e ey
  have ma := (bounded hm a).2.2.2.2.1
  have na := (bounded hν a).2.2.2.2.1
  apply le_antisymm _ ((r j hj).symm.trans_le (ma (above j)))
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero j)) x
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold u
  rw [he,r i (le.trans hj)]
  exact na (seqmono mon le hj)

def Mesh (a : Fin n) (m : ℕ) := (univ.erase a) ×ˢ Finset.Ioo 0 m

lemma bracket_error (hm : 0 < m) {x y : ℝ} (link : Bracket S x y)
    {F G : ℝ → ℝ} (mono : Monotone F) (inc : Monotone G)
    (xn : 0 ≤ x) (gx : G x ≤ 1) (fy : F y ≤ 1) (p : ℕ → ℝ) (p0 : p 0 = 0)
    (grid : ∀ k : ℕ, k ≤ m → p k ∈ S ∧ F (p k) = (k:ℝ)/m ∧ G (p k) = (k:ℝ)/m) :
    CakeGuest.Bin m (F y) (G x) := by
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  let U := (range (m+1)).filter fun k => p k ≤ x
  have ne : U.Nonempty := ⟨0,by simp [U,p0,xn]⟩
  let k := U.max' ne
  obtain ⟨hk,e⟩ := mem_filter.mp (show k ∈ U from U.max'_mem ne)
  have km := Nat.le_of_lt_succ (mem_range.mp hk)
  obtain ⟨hs,t,r⟩ := grid k km
  have lf := t.symm.trans_le (mono ((link _ hs).1 e))
  have lg := r.symm.trans_le (inc e)
  have upper : F y ≤ ((k+1:ℕ):ℝ)/m ∧ G x ≤ ((k+1:ℕ):ℝ)/m := by
    rcases km.eq_or_lt with a|a
    · rw [a]
      have r : 1 ≤ ((m+1:ℕ):ℝ)/m := (one_le_div mr).mpr (by simp)
      exact ⟨fy.trans r,gx.trans r⟩
    have xp : x < p (k+1) := by
      by_contra! w
      have := U.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),w⟩)
      exact (Nat.lt_succ_self k).not_ge this
    obtain ⟨hp,pf,pg⟩ := grid (k+1) a
    exact ⟨(mono ((link _ hp).2 xp.le)).trans_eq pf,(inc xp.le).trans_eq pg⟩
  refine ⟨k,?_,?_,?_,?_⟩ <;> rw [mul_comm]
  · exact (div_le_iff₀ mr).mp lf
  · simpa using (le_div_iff₀ mr).mp upper.1
  · exact (div_le_iff₀ mr).mp lg
  · simpa using (le_div_iff₀ mr).mp upper.2

lemma cont (h : is_cake_profile ν) (i : Fin n) : Continuous (data ν i) := by
  obtain ⟨prob,atom,_⟩ := h i
  have h0 : Continuous fun x => (ν i).real (Set.Iic x) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : ∀ y, (ν i).real (Set.Iic y) = ProbabilityTheory.cdf (ν i) y :=
      fun y => (ProbabilityTheory.cdf_eq_real (ν i) y).symm
    simp_rw [h1]
    rw [(ProbabilityTheory.cdf (ν i)).mono.continuousAt_iff_leftLim_eq_rightLim,
      (ProbabilityTheory.cdf (ν i)).rightLim_eq]
    have h2 := (ProbabilityTheory.cdf (ν i)).measure_singleton x
    rw [ProbabilityTheory.measure_cdf,measure_singleton] at h2
    have h3 := (ProbabilityTheory.cdf (ν i)).mono.leftLim_le (le_refl x)
    have := ENNReal.ofReal_eq_zero.1 h2.symm
    linarith
  have zero : (ν i).real (Set.Iio 0) = 0 := by
    have t := (bounded h i).2.2.2.1
    have e : Set.Iic (1:ℝ) = Set.Iio 0 ∪ Set.Icc 0 1 := by
      ext x
      simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_Icc]
      constructor
      · intro h
        exact (lt_or_ge x 0).imp id fun q => ⟨q,h⟩
      exact fun r => r.elim (fun y => y.le.trans zero_le_one) And.right
    have u : (ν i).real (Set.Iic 1) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
    rw [e,measureReal_union (by rw [Set.disjoint_left]; intro z hz hz'; exact not_lt.mpr hz'.1 hz)
      measurableSet_Icc] at u
    change (ν i).real (Set.Icc 0 1) = 1 at t
    exact le_antisymm (by linarith) measureReal_nonneg
  convert h0 using 1
  funext x
  unfold data
  by_cases hx : 0 ≤ x
  · have e : Set.Iic x = Set.Iio 0 ∪ Set.Icc 0 x := by
      ext z
      simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_Icc]
      exact ⟨fun u => (lt_or_ge z 0).imp id (fun v => ⟨v,u⟩),
        fun u => u.elim (fun v => v.le.trans hx) And.right⟩
    rw [e,measureReal_union (by rw [Set.disjoint_left]; intro z hz hz'; exact not_lt.mpr hz'.1 hz)
      measurableSet_Icc,zero,zero_add]
  have le : (ν i).real (Set.Iic x) ≤ (ν i).real (Set.Iio 0) :=
    measureReal_mono (Set.Iic_subset_Iio.mpr (lt_of_not_ge hx))
  rw [le_antisymm (le.trans_eq zero) measureReal_nonneg]
  simp [Set.Icc_eq_empty_of_lt (lt_of_not_ge hx)]


def WithMesh (m : ℕ) (a : Fin n) (p r : Fin n × ℕ → ℝ) (μ : Profile n) :=
  ∀ j ∈ Mesh a m, 0 ≤ p j ∧ p j ≤ 1 ∧ data μ j.1 (p j) = (j.2:ℝ)/m ∧ data μ a (p j) = r j

lemma value (h : is_cake_profile ν) (v : ℕ → ℝ) (mon : ∀ j < n+1, v j ≤ v (j+1))
    (i : Fin n) (j : Fin (n+1)) :
    (ν i).real (Set.Icc (v j) (v (j.val+1))) = data ν i (v (j.val+1)) - data ν i (v j) := by
  change val ν i (v j,v (j.val+1)) = _
  rw [real_val h,see,max_eq_right (sub_nonneg.mpr ((bounded h i).2.2.2.2.1 (mon _ j.isLt)))]

lemma usingGrid (a : Fin n) (hm : 0 < m) (p r : Fin n × ℕ → ℝ) :
    Win a m n (WithMesh m a p r) := by
  classical
  by_cases live : ∃ ν, is_cake_profile ν ∧ WithMesh m a p r ν
  case neg => exact empty fun μ h q => live ⟨μ,h,q⟩
  obtain ⟨ω,hω,gω⟩ := live
  let compatible (i : Fin n) := ∀ k : ℕ, (i,k) ∈ Mesh a m → data ω a (p (i,k)) = (k:ℝ)/m
  let ν : Profile n := fun i => if compatible i then ω a else ω i
  have hν : is_cake_profile ν := by
    intro i
    unfold ν
    split
    · exact hω a
    exact hω i
  have same : ν a = ω a := by simp [ν]
  have gν : WithMesh m a p r ν := by
    rintro ⟨i,k⟩ hk
    obtain ⟨z,o,b,e⟩ := gω _ hk
    refine ⟨z,o,?_,?_⟩
    · change data ν i (p (i,k)) = (k:ℝ)/m
      by_cases h : compatible i
      · have w : ν i = ω a := if_pos h
        simpa only [data,w] using h _ hk
      have w : ν i = ω i := if_neg h
      simpa only [data,w] using b
    simpa only [data,same] using e
  have identical (μ : Profile n) (g : WithMesh m a p r μ) (i) (e : μ i = μ a) :
      ν i = ν a := by
    have h : compatible i := by
      intro k hk
      have j : data μ a (p (i,k)) = (k:ℝ)/m := by
        have c : data μ i (p (i,k)) = (k:ℝ)/m := (g _ hk).2.2.1
        simpa only [data,e] using c
      exact ((gω _ hk).2.2.2.trans (g _ hk).2.2.2.symm).trans j
    exact (show ν i = ω a from if_pos h).trans same.symm
  let S := insert (0:ℝ) (insert 1 ((Mesh a m).image p))
  have z : (0:ℝ) ∈ S := by simp [S]
  have o : (1:ℝ) ∈ S := by simp [S]
  have inc (μ : Profile n) (h : is_cake_profile μ) (g : WithMesh m a p r μ)
      (x : ℝ) (hx : x ∈ S) : data μ a x = data ν a x := by
    simp only [S,mem_insert,mem_image] at hx
    rcases hx with rfl|rfl|⟨j,hj,rfl⟩
    · rw [(bounded h a).2.2.1,(bounded hν a).2.2.1]
    · rw [(bounded h a).2.2.2.1,(bounded hν a).2.2.2.1]
    exact (g _ hj).2.2.2.trans (gν _ hj).2.2.2.symm
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  obtain ⟨t,tz,te,mon,v⟩ := CakeGuest.real_guest (data ν) hn (cont hν)
    (fun i => ⟨(bounded hν i).2.2.1,(bounded hν i).2.2.2.1⟩)
  have e : n = 0+(Finset.Ioo 0 (n+1)).card := by simp [Nat.card_Ioo]
  suffices Win a m (0+(Finset.Ioo 0 (n+1)).card) (WithMesh m a p r) by rwa [← e] at this
  apply askTargets _ (fun j => data ν a (t j)) (fun j _ => (bounded hν a).2.2.2.2.2 (t j))
  intro y
  obtain ⟨u,uz,ue,mu,link,paid⟩ := align hν a z o tz te mon y
  refine ⟨.leaf (n+1) u (fun _ => a),by simp [rw_cake_queries_le],?_⟩
  rw [cake_secretive_query_certificate]
  intro s
  obtain ⟨f,hf,hg,fair⟩ := v s
  refine ⟨f,?_⟩
  rintro μ hμ ⟨gμ,ans⟩
  refine ⟨rfl,uz,ue,mu,hf,hg,fun i j => ?_⟩
  have aj := fair i j
  dsimp only
  rw [value hμ u mu,value hμ u mu]
  have aa := paid μ hμ (inc _ hμ gμ) ans
  have exactA (eq : μ i = μ a) :
      data μ i (u (j.val+1))-data μ i (u j) ≤
        data μ i (u ((f i).val+1))-data μ i (u (f i)) := by
    have eq' (x) : data μ i x = data μ a x := by simp [data,eq]
    have b (k) (hk : k ≤ n+1) := (eq' _).trans (aa k hk)
    rw [b _ j.isLt,b _ j.isLt.le,b _ (f i).isLt,b _ (f i).isLt.le]
    simpa only [data,identical μ gμ i eq] using aj
  refine ⟨?_,exactA⟩
  by_cases eq : i=a
  · exact (exactA (by rw [eq])).trans (le_add_of_nonneg_right (by positivity))
  let marks (k : ℕ) : ℝ := if k=0 then 0 else if k=m then 1 else p (i,k)
  have grid (k) (hk : k ≤ m) :
      marks k ∈ S ∧ data μ i (marks k) = (k:ℝ)/m ∧ data ν i (marks k) = (k:ℝ)/m := by
    by_cases q : k=0
    · simp [marks,q,z,(bounded hμ i).2.2.1,(bounded hν i).2.2.1]
    by_cases w : k=m
    · subst k
      simp [marks,q,o,(bounded hμ i).2.2.2.1,(bounded hν i).2.2.2.1]
    have b : (i,k) ∈ Mesh a m :=
      mem_product.mpr ⟨mem_erase.mpr ⟨eq,mem_univ _⟩,mem_Ioo.mpr ⟨Nat.pos_of_ne_zero q,hk.lt_of_ne w⟩⟩
    simp only [marks,if_neg q,if_neg w]
    exact ⟨mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ b)),
      (gμ _ b).2.2.1,(gν _ b).2.2.1⟩
  have bn (k) (hk : k ≤ n+1) : CakeGuest.Bin m (data μ i (u k)) (data ν i (t k)) :=
    bracket_error hm (link k hk) (bounded hμ i).2.2.2.2.1 (bounded hν i).2.2.2.2.1
      (tz.symm.trans_le (seqmono mon (Nat.zero_le _) hk)) ((bounded hν i).2.2.2.2.2 _).2
      ((bounded hμ i).2.2.2.2.2 _).2 marks (by simp [marks]) grid
  exact CakeGuest.error hm (bn _ j.isLt) (bn _ j.isLt.le) (bn _ (f i).isLt) (bn _ (f i).isLt.le) aj

end
end CakeGuestTree

theorem cake_secretive_query_bound {n m : ℕ} (a : Fin n) (hm : 0 < m) :
    ∃ p : RwCakeProtocol n, rw_cake_queries_le (n+2*((n-1)*(m-1))) p ∧
      cake_secretive_query_certificate a m p (fun _ => True) := by
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  have sz : (CakeGuestTree.Mesh a m).card = (n-1)*(m-1) := by
    simp [CakeGuestTree.Mesh,Finset.card_erase_of_mem,Nat.card_Ioo]
  change CakeGuestTree.Win a m (n+2*((n-1)*(m-1))) (fun _ => True)
  rw [←sz]
  apply CakeGuestTree.collect (CakeGuestTree.Mesh a m) Prod.fst (fun j : Fin n × ℕ => (j.2:ℝ)/(m:ℝ))
  · intro j hj
    have b := (Finset.mem_Ioo.mp (Finset.mem_product.mp hj).2).2
    exact ⟨by positivity,(div_le_one mr).mpr (by exact_mod_cast b.le)⟩
  intro p r
  exact (CakeGuestTree.usingGrid a hm p r).sub fun _ _ h => h.2
