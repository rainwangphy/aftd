import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.CakeSecretiveQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeFiniteQueryGameCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_outer_thirds_query_obstruction

Topic: fair_division   Node: 3f91d77a2fc9

Provenance: original. Related work: OP-4191 session 8, IN-2708. An obstruction to choosing the scale in the bonus test of cake_four_one_discount_query_bound. Experiment 77406 tested the four prices at prescribed rational scales. Reuses the ordered-field simulation of cake_two_intervals_ordered_field_criterion, the series field in cake_countable_order_automorphism_criterion and continuity in cake_secretive_query_bound. For the query model compare https://arxiv.org/abs/2611.30002 and for lower bounds https://arxiv.org/abs/1705.02946.

Both an existence assertion and a bounded-query obstruction hold. A one-agent cake profile μ consists of an atomless probability measure on the unit interval indexed by Fin 1. Put F(x) equal to its real value on the closed interval [0,x]. First, for every such μ and every real w>0 with 3w≤1, some real x in [w/3,w] satisfies 3F(x)≤F(3x) or 2F(3x)≤3F(2x). Thus one of the two outside thirds of [0,3x] costs at most one third of its value.
Second, for every two natural numbers K,T and every one-agent query tree p with at most T queries along every path, there is a one-agent cake profile μ with a failing run as follows. At an Eval for i,x,y continue at the real value under μ i of [x,y]. At a Cut for i,x,r either some y with x≤y≤1 and real value r for [x,y] under μ i leads to failure at the child for some y, or no such y exists and the child for none fails. At a leaf with fields k,t,owner ignore k and owner. Failure means that for every natural j<K with 0<t(j) and 3t(j)≤1, on writing x=t(j) we have F(3x)<3F(x), 3F(2x)<2F(3x), F(x)+F(2x)<F(3x), and if 4x≤1 then also F(4x)+F(x)<F(3x)+F(2x).
-/

namespace CakeOuter
open MeasureTheory Set CakeStrict CakeBack
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
abbrev Body := CakeStrict.L ℚ
def First (x : Body) (i : ℤ) (q : ℚ) :=
  (∀ j < i, coord j x = 0) ∧ coord i x = q ∧ 0 < q

variable {x y : Body} {i k : ℤ} {q r : ℚ}

lemma first_iff : (∃ i q, First x i q) ↔ 0 < x := by
  constructor
  · rintro ⟨i,q,a,b,c⟩
    exact CakeStrict.lt.mpr ⟨i,fun j h => by rw [map_zero,a j h],by rw [map_zero,b]; exact c⟩
  intro h
  obtain ⟨i,a,b⟩ := CakeStrict.lt.mp h
  simp only [map_zero] at a b
  exact ⟨i,_,fun j l => (a j l).symm,rfl,b⟩

lemma First.compare (a : First x i q) (b : First y k r)
    (h : k < i ∨ (i = k ∧ q < r)) : x < y := by
  rcases h with h|⟨rfl,h⟩
  · exact CakeStrict.lt.mpr ⟨k,fun j hj => by rw [a.1 j (hj.trans h),b.1 j hj],
      by rw [a.1 k h,b.2.1]; exact b.2.2⟩
  exact CakeStrict.lt.mpr ⟨i,fun j hj => by rw [a.1 j hj,b.1 j hj],
    by rw [a.2.1,b.2.1]; exact h⟩

lemma First.uniq (a : First x i q) (b : First x k r) : i = k ∧ q = r := by
  rcases lt_trichotomy i k with h|h|h
  · exact (lt_irrefl x (b.compare a (.inl h))).elim
  · subst k
    exact ⟨rfl,a.2.1.symm.trans b.2.1⟩
  exact (lt_irrefl x (a.compare b (.inl h))).elim

lemma First.times (a : First x i q) (n : ℕ) (p : 0 < n) :
    First (↑n*x) i (↑n*q) := by
  have co (j : ℤ) : coord j ((n:Body)*x) = (n:ℚ)*coord j x := by
    rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  exact ⟨fun j hj => by rw [co,a.1 j hj,mul_zero],by rw [co,a.2.1],
    mul_pos (by exact_mod_cast p) a.2.2⟩

def weight (q : ℚ) := q * (-(3:ℚ)*(padicValRat 2 q : ℚ) - (padicValRat 3 q : ℚ))
def bump (i : ℤ) (q : ℚ) : Body := weight q • (tiny ℚ)^(i.toNat+1)

def shift (x : Body) : Body :=
  if h : ∃ i q, First x i q then bump h.choose h.choose_spec.choose else 0

lemma shift_eq (a : First x i q) : shift x = bump i q := by
  have h : ∃ i q, First x i q := ⟨i,q,a⟩
  rw [shift,dif_pos h]
  obtain ⟨e,f⟩ := a.uniq h.choose_spec.choose_spec
  exact congrArg₂ bump e.symm f.symm

lemma shift_zero (h : x ≤ 0) : shift x = 0 := by
  rw [shift,dif_neg (mt first_iff.mp h.not_gt)]

lemma small (a : First x i q) (j : ℤ) (h : j ≤ i) : coord j (shift x) = 0 := by
  rw [shift_eq a,bump,map_rat_smul]
  have e : coord j ((tiny ℚ)^(i.toNat+1)) = 0 := by
    change ((HahnSeries.single (1:ℤ) (1:ℚ))^(i.toNat+1)).coeff j = _
    rw [HahnSeries.single_pow,HahnSeries.coeff_single]
    simp only [one_pow, nsmul_eq_mul, mul_one]
    split_ifs <;> first | rfl | omega
  rw [e,smul_zero]

lemma First.right (a : First x i q) : First (x+shift x) i q :=
  ⟨fun j h => by rw [map_add,small a j h.le,add_zero,a.1 j h],
    by rw [map_add,small a i le_rfl,add_zero,a.2.1],a.2.2⟩

lemma First.left (a : First x i q) : First (x-shift x) i q :=
  ⟨fun j h => by rw [map_sub,small a j h.le,sub_zero,a.1 j h],
    by rw [map_sub,small a i le_rfl,sub_zero,a.2.1],a.2.2⟩

def rise (x : Body) := x+shift x

lemma pos (h : 0 < x) : 0 < rise x := by
  obtain ⟨i,q,a⟩ := first_iff.mpr h
  exact first_iff.mp ⟨i,q,a.right⟩

lemma increasing : StrictMono rise := by
  intro x y h
  rcases le_or_gt x 0 with e|e
  · have w : rise x = x := by rw [rise,shift_zero e,add_zero]
    rw [w]
    rcases le_or_gt y 0 with g|g
    · rwa [rise,shift_zero g,add_zero]
    exact e.trans_lt (pos g)
  obtain ⟨i,q,a⟩ := first_iff.mpr e
  obtain ⟨k,r,b⟩ := first_iff.mpr (e.trans h)
  rcases lt_trichotomy i k with u|u|u
  · exact (h.not_ge (b.compare a (.inl u)).le).elim
  · subst k
    rcases lt_trichotomy q r with v|v|v
    · exact a.right.compare b.right (.inr ⟨rfl,v⟩)
    · subst r
      rw [rise,rise,shift_eq a,shift_eq b]
      exact add_lt_add_left h _
    exact (h.not_ge (b.compare a (.inr ⟨rfl,v⟩)).le).elim
  exact a.right.compare b.right (.inl u)

lemma onto : Function.Surjective rise := by
  intro x
  rcases le_or_gt x 0 with h|h
  · exact ⟨x,by rw [rise,shift_zero h,add_zero]⟩
  obtain ⟨i,q,a⟩ := first_iff.mpr h
  exact ⟨x-shift x,by rw [rise,shift_eq a.left,← shift_eq a,sub_add_cancel]⟩

lemma base0 : rise 0 = 0 := by rw [rise,shift_zero le_rfl,add_zero]
lemma base1 : rise 1 = 1 := by
  have a : First 1 0 1 :=
    ⟨fun j h => by rw [CakeStrict.one,if_neg h.ne],CakeStrict.s1,zero_lt_one⟩
  rw [rise,shift_eq a]
  simp [bump,weight]

lemma w2 (h : 0 < q) : weight (2*q) = 2*weight q - 6*q := by
  have a : padicValRat 2 2 = 1 := by decide +kernel
  have b : padicValRat 3 2 = 0 := by decide +kernel
  unfold weight
  rw [padicValRat.mul (p:=2) (by norm_num : (2:ℚ) ≠ 0) h.ne',
      padicValRat.mul (p:=3) (by norm_num : (2:ℚ) ≠ 0) h.ne',a,b]
  push_cast
  ring

lemma w3 (h : 0 < q) : weight (3*q) = 3*weight q - 3*q := by
  have a : padicValRat 2 3 = 0 := by decide +kernel
  have b : padicValRat 3 3 = 1 := by decide +kernel
  unfold weight
  rw [padicValRat.mul (p:=2) (by norm_num : (3:ℚ) ≠ 0) h.ne',
      padicValRat.mul (p:=3) (by norm_num : (3:ℚ) ≠ 0) h.ne',a,b]
  push_cast
  ring

lemma w4 (h : 0 < q) : weight (4*q) = 4*weight q - 24*q := by
  rw [show 4*q=2*(2*q) by ring,w2 (by positivity : 0 < 2*q),w2 h]
  ring

lemma prices (h : 0 < x) :
    rise (3*x) < 3*rise x ∧ 3*rise (2*x) < 2*rise (3*x) ∧
    rise x + rise (2*x) < rise (3*x) ∧ rise (4*x) + rise x < rise (3*x) + rise (2*x) := by
  obtain ⟨i,q,a⟩ := first_iff.mpr h
  have a2 : First (2*x) i (2*q) := by simpa using a.times 2 (by decide)
  have a3 : First (3*x) i (3*q) := by simpa using a.times 3 (by decide)
  have a4 : First (4*x) i (4*q) := by simpa using a.times 4 (by decide)
  have g := mul_pos (show (0:Body) < q by exact_mod_cast a.2.2)
    (pow_pos (CakeStrict.eps_pos (K:=ℚ)) (i.toNat+1))
  simp only [rise,shift_eq a,shift_eq a2,shift_eq a3,shift_eq a4,bump,w4 a.2.2,w2 a.2.2,w3 a.2.2,Rat.smul_def]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [g]

lemma existsScale (μ : Fin 1 → Measure ℝ) (hm : is_cake_profile μ)
    (w : ℝ) (hw : 0 < w) :
    ∃ x : ℝ, w/3 ≤ x ∧ x ≤ w ∧
      (3*(μ 0).real (Icc 0 x) ≤ (μ 0).real (Icc 0 (3*x)) ∨
       2*(μ 0).real (Icc 0 (3*x)) ≤ 3*(μ 0).real (Icc 0 (2*x))) := by
  let F := CakeGrid.data μ 0
  have con : Continuous F := CakeGuestTree.cont hm 0
  have den (y : ℝ) (h : y ∈ Icc (2*w/3) (2*w)) : 0 < y := by linarith [h.1]
  have hc : ContinuousOn (fun y => F y / y) (Icc (2*w/3) (2*w)) :=
    con.continuousOn.div continuous_id.continuousOn fun y h => (den y h).ne'
  obtain ⟨y,m,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hc
  let t := y/2
  have yy : y = 2*t := by dsimp [t]; ring
  have low : w/3 ≤ t := by linarith [m.1]
  have hi : t ≤ w := by linarith [m.2]
  have pt : 0 < t := by linarith
  refine ⟨t,low,hi,?_⟩
  change 3*F t ≤ F (3*t) ∨ 2*F (3*t) ≤ 3*F (2*t)
  have mx (z : ℝ) (l : 2*w/3 ≤ z) (r : z ≤ 2*w) : F z * (2*t) ≤ F (2*t) * z := by
    have k : F z / z ≤ F y / y := hy ⟨l,r⟩
    rw [yy] at k
    exact (div_le_div_iff₀ (by linarith) (by linarith)).mp k
  rcases le_total (3*t) (2*w) with e|e
  · right
    apply (mul_le_mul_iff_left₀ pt).mp
    linarith only [mx (3*t) (by linarith) e]
  have sm : 2*F t ≤ F (2*t) := by
    apply (mul_le_mul_iff_left₀ pt).mp
    linarith only [mx t (by linarith) (by linarith)]
  by_cases good : 3*F t ≤ F (3*t)
  · exact .inl good
  right
  linarith only [sm,good]

def pricesF (_ : Fin 1) (z : Body) := rise (max 0 (min 1 z))

lemma same (z : Body) (l : 0 ≤ z) (u : z ≤ 1) : pricesF 0 z = rise z := by
  rw [pricesF,min_eq_right u,max_eq_right l]

lemma valid : Valid pricesF := by
  intro i
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  refine ⟨fun _ _ h => increasing.monotone (max_le_max le_rfl (min_le_min le_rfl h)),
    (same 0 le_rfl zero_le_one).trans base0,
    (same 1 zero_le_one le_rfl).trans base1,?_,?_⟩
  · intro z
    exact ⟨base0.symm.trans_le (increasing.monotone (le_max_left _ _)),
      (increasing.monotone (max_le zero_le_one (min_le_left _ _))).trans_eq base1⟩
  intro v h g
  obtain ⟨z,rfl⟩ := onto v
  have l := increasing.le_iff_le.mp (base0.trans_le h)
  have u := increasing.le_iff_le.mp (g.trans_eq base1.symm)
  exact ⟨z,l,u,same z l u⟩

variable {l : List (Body × ℝ)} {s : Table Body 1}

lemma twice {z : Body} {u : ℝ} (m : (z,u) ∈ l) :
    (2*z,2*u) ∈ forms (coeff 4) l := by
  rw [two_mul,two_mul]
  exact plus (form_mem 2 m) (form_mem 2 m)

lemma thrice {z : Body} {u : ℝ} (m : (z,u) ∈ l) :
    (3*z,3*u) ∈ forms (coeff 4) l := by
  rw [show 3*z=z+z+z by ring,show 3*u=u+u+u by ring]
  exact plus (plus (form_mem 0 m) (form_mem 0 m)) (form_mem 2 m)

lemma fourfold {z : Body} {u : ℝ} (m : (z,u) ∈ l) :
    (4*z,4*u) ∈ forms (coeff 4) l := by
  rw [show 4*z=(z+z)+(z+z) by ring,show 4*u=(u+u)+(u+u) by ring]
  exact plus (plus (form_mem 0 m) (form_mem 0 m)) (plus (form_mem 0 m) (form_mem 0 m))

lemma twoSum {z w : Body} {u v : ℝ} (m : (z,u) ∈ l) (n : (w,v) ∈ l) :
    (z+w,u+v) ∈ forms (coeff 4) l := plus (form_mem 2 m) (form_mem 2 n)

lemma unique {v w : Body} {u : ℝ} (h : Fits 4 l)
    (a : (v,u) ∈ l) (b : (w,u) ∈ forms (coeff 4) l) : v=w :=
  le_antisymm ((h _ (form_mem 4 a) _ b).mpr le_rfl) ((h _ b _ (form_mem 4 a)).mpr le_rfl)

lemma prefixMatch {μ : Fin 1 → Measure ℝ} {z : Body} {t : ℝ} {u : Fin 1 → ℝ}
    (a : Log pricesF s l) (h : Fits 4 l) (hm : Matches s μ) (m : (z,t,u) ∈ s) :
    (pricesF 0 z,(μ 0).real (Icc 0 t)) ∈ l := by
  have b := (a.2.2 _ m).2 0
  have p : 0 ≤ u 0 := (aligned h (a.2.2 _ a.1).1 b).mp ((valid 0).2.2.2.1 z).1
  have r : (μ 0).real (Icc 0 t) = max 0 (u 0-0) := hm 0 _ a.1 _ m
  rwa [r,sub_zero,max_eq_right p]

lemma failure {μ : Fin 1 → Measure ℝ} {x y z d : Body} {t : ℝ} {u v w b : Fin 1 → ℝ}
    (a : Log pricesF s l) (h : Fits 4 l) (hm : Matches s μ)
    (m : (x,t,u) ∈ s) (n : (y,2*t,v) ∈ s) (o : (z,3*t,w) ∈ s)
    (k : (d,4*t,b) ∈ s) (lo : 0 < t) (hi : 3*t ≤ 1) :
    (μ 0).real (Icc 0 (3*t)) < 3*(μ 0).real (Icc 0 t) ∧
      3*(μ 0).real (Icc 0 (2*t)) < 2*(μ 0).real (Icc 0 (3*t)) ∧
      (μ 0).real (Icc 0 t) + (μ 0).real (Icc 0 (2*t)) < (μ 0).real (Icc 0 (3*t)) ∧
      (4*t ≤ 1 → (μ 0).real (Icc 0 (4*t)) + (μ 0).real (Icc 0 t) <
        (μ 0).real (Icc 0 (3*t)) + (μ 0).real (Icc 0 (2*t))) := by
  have m' := (a.2.2 _ m).1
  have n' : (y,2*t) ∈ l := (a.2.2 _ n).1
  have o' : (z,3*t) ∈ l := (a.2.2 _ o).1
  have k' : (d,4*t) ∈ l := (a.2.2 _ k).1
  have de := unique h k' (fourfold m')
  subst d
  have e := unique h n' (twice m')
  have f := unique h o' (thrice m')
  subst y
  subst z
  have l0 : 0 < x := lt_of_not_ge fun b => lo.not_ge ((aligned h m' (a.2.2 _ a.1).1).mp b)
  have r0 : 3*x ≤ 1 := (aligned h o' (a.2.2 _ a.2.1).1).mpr hi
  have p := prefixMatch a h hm m
  have q := prefixMatch a h hm n
  have r := prefixMatch a h hm o
  rw [same x l0.le (by linarith)] at p
  rw [same (2*x) (by linarith) (by linarith)] at q
  rw [same (3*x) (by linarith) r0] at r
  obtain ⟨g,gg,ggg,gggg⟩ := prices l0
  refine ⟨lt_of_not_ge fun z => g.not_ge ((h _ (thrice p) _ (form_mem 4 r)).mpr z),
    lt_of_not_ge fun z => gg.not_ge ((h _ (twice r) _ (thrice q)).mpr z),
    lt_of_not_ge fun z => ggg.not_ge ((h _ (form_mem 4 r) _ (twoSum p q)).mpr z),?_⟩
  intro e4
  have u4 : 4*x ≤ 1 := (aligned h k' (a.2.2 _ a.2.1).1).mpr e4
  have d4 := prefixMatch a h hm k
  rw [same (4*x) (by linarith) u4] at d4
  exact lt_of_not_ge fun z => gggg.not_ge ((h _ (twoSum r q) _ (twoSum d4 p)).mpr z)

def Miss (μ : Fin 1 → Measure ℝ) (K : ℕ) : RwCakeProtocol 1 → Prop :=
  RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 1 => Prop)
    (fun _ t _ => ∀ j < K, 0 < t j → 3*t j ≤ 1 →
      (μ 0).real (Icc 0 (3*t j)) < 3*(μ 0).real (Icc 0 (t j)) ∧
      3*(μ 0).real (Icc 0 (2*t j)) < 2*(μ 0).real (Icc 0 (3*t j)) ∧
      (μ 0).real (Icc 0 (t j)) + (μ 0).real (Icc 0 (2*t j)) < (μ 0).real (Icc 0 (3*t j)) ∧
      (4*t j ≤ 1 → (μ 0).real (Icc 0 (4*t j)) + (μ 0).real (Icc 0 (t j)) <
        (μ 0).real (Icc 0 (3*t j)) + (μ 0).real (Icc 0 (2*t j))))
    (fun i x y _ next => next ((μ i).real (Icc x y)))
    (fun i x r _ next =>
      (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Icc x y) = r ∧ next (some y)) ∨
      ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Icc x y) ≠ r) ∧ next none))

lemma finish (K : ℕ) (k : ℕ) (t : ℕ → ℝ) (o : Fin k → Fin 1)
    (a : Log pricesF s l) (h : Fits (4+K*2+K*2+K*2+K*2) l) :
    ∃ μ, is_cake_profile μ ∧ Matches s μ ∧ Miss μ K (.leaf k t o) := by
  obtain ⟨l',s',x,u,g,b,r,m⟩ := positions K t a h
  obtain ⟨l'',s'',y,v,g',c,r',n⟩ := positions K (fun j => 2*t j) b g
  obtain ⟨_,_,z,w,g'',d,r'',e⟩ := positions K (fun j => 3*t j) c g'
  obtain ⟨_,_,_,_,g3,d3,r3,e3⟩ := positions K (fun j => 4*t j) d g''
  obtain ⟨μ,hm,q⟩ := realize valid g3 d3
  exact ⟨μ,hm,mono_table (((r.trans r').trans r'').trans r3) q,
    fun j hj => failure d3 g3 q (r3 (r'' (r' (m j hj)))) (r3 (r'' (n j hj)))
      (r3 (e j hj)) (e3 j hj)⟩

def need (K : ℕ) : ℕ → ℕ
  | 0 => 4+K*2+K*2+K*2+K*2
  | q+1 => need K q + (1+1) + 1 + (1+1)

lemma play (K : ℕ) (q : ℕ) (p : RwCakeProtocol 1)
    (a : Log pricesF s l) (h : Fits (need K q) l)
    (b : rw_cake_queries_le q p) :
    ∃ μ, is_cake_profile μ ∧ Matches s μ ∧ Miss μ K p := by
  induction q generalizing s l p with
  | zero =>
    cases p with
    | leaf k t o => exact finish K k t o a h
    | eval | cut => simp [rw_cake_queries_le] at b
  | succ q ih =>
    rw [need] at h
    cases p with
    | leaf k t o =>
      have m (j) : 4+K*2+K*2+K*2+K*2 ≤ need K j := by
        induction j with
        | zero => exact le_rfl
        | succ j r => rw [need]; omega
      exact finish K k t o a (weaken h (by have := m q; omega))
    | eval i x y next =>
      rw [rw_cake_queries_le] at b
      obtain ⟨X,l',S,u,g,z,sub,e,_⟩ := observeR a h x
      obtain ⟨Y,m,T,v,g',z',sub',e',_⟩ := observeR z (weaken g (Nat.le_succ _)) y
      obtain ⟨μ,hm,ht,c⟩ := ih _ z' g' (b (max 0 (v i-u i)))
      refine ⟨μ,hm,mono_table (sub.trans sub') ht,?_⟩
      have r : (μ i).real (Icc x y) = max 0 (v i-u i) := ht i _ (sub' e) _ e'
      change Miss μ K (next ((μ i).real (Icc x y)))
      rwa [r]
    | cut i x r next =>
      rw [rw_cake_queries_le] at b
      obtain ⟨X,l',S,u,g,z,sub,e,_⟩ := observeR a h x
      by_cases ok : x ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1-u i
      · obtain ⟨y,m,T,g',z',sub',xy,yo,me⟩ := cmark valid z i e g r ok.1 ok.2.1 ok.2.2
        obtain ⟨μ,hm,ht,c⟩ := ih _ z' g' (b (some y))
        exact ⟨μ,hm,mono_table (sub.trans sub') ht,Or.inl ⟨y,xy,yo,me μ ht,c⟩⟩
      obtain ⟨μ,hm,ht,c⟩ := ih _ z (weaken g (by omega)) (b none)
      refine ⟨μ,hm,mono_table sub ht,Or.inr ⟨?_,c⟩⟩
      intro y xy yo vr
      apply ok
      have := (hm i).1
      have hi : u i ≤ 1 := (aligned g ((z.2.2 _ e).2 i) (z.2.2 _ z.2.1).1).mp
        ((valid i).2.2.2.1 X).2
      have f : (μ i).real (Icc x 1) = max 0 (1-u i) := ht i _ e _ z.2.1
      rw [max_eq_right (sub_nonneg.mpr hi)] at f
      rw [← vr,← f]
      exact ⟨xy.trans yo,measureReal_nonneg,
        measureReal_mono (Icc_subset_Icc le_rfl yo)⟩

lemma force (K T : ℕ) (p : RwCakeProtocol 1) (b : rw_cake_queries_le T p) :
    ∃ μ, is_cake_profile μ ∧ Miss μ K p := by
  let s : Table Body 1 := {(0,0,fun _ => 0),(1,1,fun _ => 1)}
  have a : Log pricesF s [(0,0),(1,1)] := by
    refine ⟨by simp [s],by simp [s],?_⟩
    intro z hz
    simp [s] at hz
    rcases hz with rfl|rfl
    · simp [(valid _).2.1]
    simp [(valid _).2.2.1]
  obtain ⟨μ,hm,_,c⟩ := play K T p a (start _) b
  exact ⟨μ,hm,c⟩
end
end CakeOuter

theorem cake_outer_thirds_query_obstruction :
    (∀ μ : Fin 1 → MeasureTheory.Measure ℝ, is_cake_profile μ →
      ∀ w : ℝ, 0 < w → 3*w ≤ 1 →
        ∃ x : ℝ, w/3 ≤ x ∧ x ≤ w ∧
          (3*(μ 0).real (Set.Icc 0 x) ≤ (μ 0).real (Set.Icc 0 (3*x)) ∨
            2*(μ 0).real (Set.Icc 0 (3*x)) ≤ 3*(μ 0).real (Set.Icc 0 (2*x)))) ∧
    ∀ (K T : ℕ) (p : RwCakeProtocol 1), rw_cake_queries_le T p →
      ∃ μ : Fin 1 → MeasureTheory.Measure ℝ, is_cake_profile μ ∧
        RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 1 => Prop)
          (fun _ t _ => ∀ j < K, 0 < t j → 3*t j ≤ 1 →
            (μ 0).real (Set.Icc 0 (3*t j)) < 3*(μ 0).real (Set.Icc 0 (t j)) ∧
            3*(μ 0).real (Set.Icc 0 (2*t j)) < 2*(μ 0).real (Set.Icc 0 (3*t j)) ∧
            (μ 0).real (Set.Icc 0 (t j)) + (μ 0).real (Set.Icc 0 (2*t j)) < (μ 0).real (Set.Icc 0 (3*t j)) ∧
            (4*t j ≤ 1 → (μ 0).real (Set.Icc 0 (4*t j)) + (μ 0).real (Set.Icc 0 (t j)) <
              (μ 0).real (Set.Icc 0 (3*t j)) + (μ 0).real (Set.Icc 0 (2*t j))))
          (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
          (fun i x r _ next =>
            (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
            ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none)) p := by
  exact ⟨fun μ hm w hw _ => CakeOuter.existsScale μ hm w hw,CakeOuter.force⟩
