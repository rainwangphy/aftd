import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakeFourComparableRivalsFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeFourBoundedDensityQueryBound
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_four_comparable_rivals_query_bound

Topic: fair_division   Node: 13eb3b0a41d9

Provenance: original. Related work: OP-4191, IN-2741, session 10. See https://www.cs.toronto.edu/~nisarg/publication.html and state/campaigns/bounded_envy_free_two_intervals/session10e.md.

For every natural number M there are a natural number T and one deterministic cake protocol p for four agents, using at most T queries on every path, with the following property. For every cake profile of four atomless probability measures on [0,1] with agents numbered from 0, if agents 2 and 3 have the same measure and on each closed subinterval of [0,1] the value of agent 0 is at most M times the value of agent 1 and conversely, then on every legal run of p the allocation is complete and envy-free with at most two intervals per agent. The common measure of agents 2 and 3 may be arbitrary. The bound T depends only on M.
-/

namespace CakeMutualQuery
open TwoIntervals Filter CakeField
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

def Class (M : ℕ) (μ : TwoIntervals.Profile 4) : Prop := μ 2 = μ 3 ∧
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
    (μ 0).real (Set.Icc x y) ≤ M * (μ 1).real (Set.Icc x y) ∧
    (μ 1).real (Set.Icc x y) ≤ M * (μ 0).real (Set.Icc x y)

def Compare {K : Type} [Field K] [LinearOrder K] (M : ℕ) (B C : K → K) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
    B y - B x ≤ M * (C y - C x) ∧ C y - C x ≤ M * (B y - B x)

section
variable {D : ℕ → TwoIntervals.Profile 4 → Prop} {K : Subfield Hyperreal}
  {F : Fin 4 → K → K} {M : ℕ}

lemma twins (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F)
    (cl : ∀ k μ, D k μ → Class M μ) : F 3 = F 2 := by
  funext x
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep (F 3 x)
  obtain ⟨c,hc⟩ := rep (F 2 x)
  apply Subtype.ext
  rw [←hb,←hc,eqv]
  apply CakeField.pure bad
  have X := cap 3 x a b ha hb
  have Y := cap 2 x a c ha hc
  unfold Knows at *
  filter_upwards [X,Y] with k X Y
  intro μ hm hp
  rw [←X μ hm hp,←Y μ hm hp]
  unfold val
  rw [(cl k μ hp).1]

lemma rough (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F)
    (cl : ∀ k μ, D k μ → Class M μ) : Compare M (F 0) (F 1) := by
  intro x y x0 xy y1
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep y
  obtain ⟨p,hp⟩ := rep (F 1 x)
  obtain ⟨q,hq⟩ := rep (F 1 y)
  obtain ⟨r,hr⟩ := rep (F 0 x)
  obtain ⟨s,hs⟩ := rep (F 0 y)
  have main : ∀ᶠ k in U, s k - r k ≤ M*(q k - p k) ∧ q k - p k ≤ M*(s k - r k) := by
    apply CakeField.pure bad
    have X := CakeDensityQuery.row cap 1 ha hb hp hq x0 xy y1
    have Y := CakeDensityQuery.row cap 0 ha hb hr hs x0 xy y1
    unfold Knows at *
    filter_upwards [X,Y] with k X Y
    intro μ hm hp'
    have h := (cl k μ hp').2 (a k) (b k) (X μ hm hp').1.1 (X μ hm hp').1.2.1 (X μ hm hp').1.2.2
    rwa [(X μ hm hp').2,(Y μ hm hp').2] at h
  have l₁ : H (s-r) ≤ H (((M:ℕ):Seq)*(q-p)) := lev.mpr (main.mono fun k h => h.1)
  have l₂ : H (q-p) ≤ H (((M:ℕ):Seq)*(s-r)) := lev.mpr (main.mono fun k h => h.2)
  simp only [←CakeDensityQuery.g_eq,map_mul,map_sub,CakeDensityQuery.num] at l₁ l₂
  simp only [CakeDensityQuery.g_eq,hp,hq,hr,hs] at l₁ l₂
  exact ⟨l₁,l₂⟩
end

open CakeStrict
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : ℕ}

/-- The two cumulative maps have exactly the same constant intervals. -/
lemma factor {B C : K → K} (b : Regular B) (c : Regular C) (h : Compare M B C) :
    ∃ T : K ≃o K, T 0 = 0 ∧ T 1 = 1 ∧ Compare M id T ∧
      ∀ x, 0 ≤ x → x ≤ 1 → T (B x) = C x := by
  classical
  have bounds (x : K) (l : 0 ≤ x) (r : x ≤ 1) : 0 ≤ B x ∧ B x ≤ 1 :=
    ⟨b.2.1.symm.trans_le (b.1 l),(b.1 r).trans_eq b.2.2.1⟩
  have eq (x y : K) (l : 0 ≤ x) (w : x ≤ y) (r : y ≤ 1) (e : B x = B y) :
      C x = C y := by
    have z := (h x y l w r).2
    rw [e,sub_self,mul_zero] at z
    exact le_antisymm (c.1 w) (sub_nonpos.mp z)
  let t (x : K) := if h : 0 ≤ x ∧ x ≤ 1 then C (b.2.2.2 x h.1 h.2).choose else x
  have apply_t (x : K) (l : 0 ≤ x) (r : x ≤ 1) : t (B x) = C x := by
    have a := bounds x l r
    have e := b.2.2.2 (B x) a.1 a.2
    dsimp only [t]
    rw [dif_pos a]
    rcases le_total e.choose x with k|k
    · exact eq _ x e.choose_spec.1 k r e.choose_spec.2.2
    exact (eq x _ l k e.choose_spec.2.1 e.choose_spec.2.2.symm).symm
  have tab : Compare M id t := by
    intro x y l w r
    rcases w.eq_or_lt with k|k
    · subst y
      simp
    obtain ⟨u,u0,u1,eu⟩ := b.2.2.2 x l (w.trans r)
    obtain ⟨v,v0,v1,ev⟩ := b.2.2.2 y (l.trans w) r
    have uv : u ≤ v := le_of_not_gt fun d =>
      k.not_ge (ev.symm.trans_le ((b.1 d.le).trans_eq eu))
    rw [←eu,←ev,apply_t _ u0 u1,apply_t _ v0 v1]
    exact h _ _ u0 uv v1
  have tr (x : K) (l : 0 ≤ x) (r : x ≤ 1) : 0 ≤ t x ∧ t x ≤ 1 := by
    obtain ⟨u,u0,u1,eu⟩ := b.2.2.2 x l r
    rw [←eu,apply_t _ u0 u1]
    exact ⟨c.2.1.symm.trans_le (c.1 u0),(c.1 u1).trans_eq c.2.2.1⟩
  have strict : StrictMono t := by
    intro x y xy
    by_cases a : 0 ≤ x ∧ x ≤ 1
    · by_cases d : 0 ≤ y ∧ y ≤ 1
      · have z : y-x ≤ M*(t y-t x) := (tab x y a.1 xy.le d.2).1
        by_contra e
        exact (sub_pos.mpr xy).not_ge (z.trans
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (sub_nonpos.mpr (not_lt.mp e))))
      have y1 : 1 < y := lt_of_not_ge fun e => d ⟨a.1.trans xy.le,e⟩
      exact (tr x a.1 a.2).2.trans_lt (y1.trans_eq (show t y = y from dif_neg d).symm)
    rw [show t x = x from dif_neg a]
    by_cases d : 0 ≤ y ∧ y ≤ 1
    · exact lt_of_lt_of_le (lt_of_not_ge fun e => a ⟨e,xy.le.trans d.2⟩) (tr y d.1 d.2).1
    exact xy.trans_eq (show t y = y from dif_neg d).symm
  have surj : Function.Surjective t := by
    intro x
    by_cases a : 0 ≤ x ∧ x ≤ 1
    · obtain ⟨y,l,r,e⟩ := c.2.2.2 x a.1 a.2
      exact ⟨B y,(apply_t y l r).trans e⟩
    exact ⟨x,dif_neg a⟩
  refine ⟨StrictMono.orderIsoOfSurjective t strict surj,?_,?_,tab,apply_t⟩
  · change t 0 = 0
    simpa only [b.2.1,c.2.1] using apply_t 0 le_rfl zero_le_one
  change t 1 = 1
  simpa only [b.2.2.1,c.2.2.1] using apply_t 1 zero_le_one le_rfl

/-- Replace only the coefficient of degree zero. -/
def constant (x : K) : L K := ⟨eval (.c x),⟨.c x,rfl⟩⟩

lemma coord_constant (x : K) (i : ℤ) : coord i (constant x) = if i=0 then x else 0 := by
  change (HahnSeries.single (0:ℤ) x).coeff i = _
  rw [HahnSeries.coeff_single]
  split_ifs <;> rfl

def changeZero (T : K ≃o K) (x : L K) : L K := x + constant (T (st x) - st x)

lemma read_zero (T : K ≃o K) (x : L K) : st (changeZero T x) = T (st x) := by
  have h (z : K) : st (constant z) = z := (coord_constant z 0).trans (if_pos rfl)
  rw [changeZero,map_add,h]
  abel

lemma read_other (T : K ≃o K) (x : L K) (i : ℤ) (h : i ≠ 0) :
    coord i (changeZero T x) = coord i x := by
  rw [changeZero,map_add,coord_constant,if_neg h,add_zero]

lemma ext_coeff {x y : L K} (h : ∀ i, coord i x = coord i y) : x = y := by
  rcases lt_trichotomy x y with l|e|r
  · obtain ⟨i,_,t⟩ := CakeStrict.lt.mp l
    exact (t.ne (h i)).elim
  · exact e
  obtain ⟨i,_,t⟩ := CakeStrict.lt.mp r
  exact (t.ne (h i).symm).elim

lemma change_strict (T : K ≃o K) : StrictMono (changeZero T) := by
  intro x y xy
  obtain ⟨i,e,h⟩ := CakeStrict.lt.mp xy
  apply CakeStrict.lt.mpr
  refine ⟨i,?_,?_⟩
  · intro j hj
    by_cases n : j = 0
    · subst j
      exact (read_zero T x).trans ((congrArg T (e 0 hj)).trans (read_zero T y).symm)
    rw [read_other _ _ _ n,read_other _ _ _ n,e j hj]
  by_cases n : i = 0
  · subst i
    exact (read_zero T x).trans_lt ((T.strictMono h).trans_eq (read_zero T y).symm)
  rw [read_other _ _ _ n,read_other _ _ _ n]
  exact h

lemma undo (T : K ≃o K) (x : L K) : changeZero T (changeZero T.symm x) = x := by
  apply ext_coeff
  intro i
  by_cases n : i = 0
  · subst i
    change st (changeZero T (changeZero T.symm x)) = st x
    rw [read_zero,read_zero,T.apply_symm_apply]
  rw [read_other _ _ _ n,read_other _ _ _ n]

def relabel (T : K ≃o K) : L K ≃o L K :=
  StrictMono.orderIsoOfSurjective _ (change_strict T)
    (fun x => ⟨changeZero T.symm x,undo T x⟩)

lemma keep (T : K ≃o K) (x : L K) (e : T (st x) = st x) : relabel T x = x := by
  apply ext_coeff
  intro i
  by_cases n : i = 0
  · subst i
    exact (read_zero T x).trans e
  exact read_other T x i n

lemma scale {x y a b : L K} (hx : bare x) (hy : bare y) (ha : bare a) (hb : bare b)
    (pos : st a < st b) (h : st y - st x ≤ M * (st b - st a)) :
    y-x ≤ ↑(M+1) * (b-a) := by
  apply le_of_lt
  apply CakeStrict.lt.mpr
  refine ⟨0,?_,?_⟩
  · intro j hj
    rw [←nsmul_eq_mul,map_sub,map_nsmul,map_sub,hx j hj,hy j hj,ha j hj,hb j hj,
      sub_zero,smul_zero]
  change st (y-x) < st (((M+1:ℕ) : L K) * (b-a))
  rw [←nsmul_eq_mul,map_sub,map_nsmul,map_sub,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith only [pos,h]

lemma lifted (T : K ≃o K) (z : T 0 = 0) (o : T 1 = 1) (close : Compare M id T) :
    let R := relabel T
    R 0 = 0 ∧ R 1 = 1 ∧ Compare (M+1) id R := by
  let R := relabel T
  have z' : R 0 = 0 := keep T _ (by rw [map_zero,z])
  have o' : R 1 = 1 := keep T _ (by rw [s1,o])
  refine ⟨z',o',?_⟩
  intro x y l e r
  change y-x ≤ ↑(M+1) * (R y - R x) ∧ R y - R x ≤ ↑(M+1) * (y-x)
  rcases (smono l e r).eq_or_lt with t|t
  · have same : R y - R x = y - x := by
      change changeZero T y - changeZero T x = y - x
      rw [changeZero,changeZero,t,add_sub_add_right_eq_sub]
    rw [same]
    have p := mul_nonneg (Nat.cast_nonneg (α:=L K) M) (sub_nonneg.mpr e)
    rw [Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [p]
  have p (v : L K) : st (R v) = T (st v) := read_zero T v
  have a := sbound x l (e.trans r)
  have b := sbound y (l.trans e) r
  have fx := CakeStrict.finite x l (e.trans r)
  have fy := CakeStrict.finite y (l.trans e) r
  have gx := CakeStrict.finite (R x) (z'.symm.trans_le (R.monotone l))
    ((R.monotone (e.trans r)).trans_eq o')
  have gy := CakeStrict.finite (R y) (z'.symm.trans_le (R.monotone (l.trans e)))
    ((R.monotone r).trans_eq o')
  have h := close _ _ a.1 t.le b.2
  constructor
  · refine scale fx fy gx gy ?_ ?_
    · rw [p,p]; exact T.strictMono t
    rw [p,p]; exact h.1
  refine scale gx gy fx fy t ?_
  rw [p,p]; exact h.2

/-- Make the common valuation the identity by changing only the input coordinate. -/
lemma normal (A B C : K ≃o K) (a0 : A 0 = 0) (a1 : A 1 = 1)
    (b0 : B 0 = 0) (b1 : B 1 = 1) (c0 : C 0 = 0) (c1 : C 1 = 1)
    (close : Compare M B C) :
    CakeBack.Solved (![⇑B,⇑C,⇑A,⇑A] : Fin 4 → K → K) := by
  let X := A.symm.trans B
  let Y := A.symm.trans C
  have l : A.symm 0 = 0 := A.symm_apply_eq.mpr a0.symm
  have r : A.symm 1 = 1 := A.symm_apply_eq.mpr a1.symm
  have fix (E : K ≃o K) (e : E=X ∨ E=Y) : E 0=0 ∧ E 1=1 := by
    rcases e with rfl|rfl
    · change B (A.symm 0)=0 ∧ B (A.symm 1)=1
      rw [l,r,b0,b1]
      exact ⟨rfl,rfl⟩
    change C (A.symm 0)=0 ∧ C (A.symm 1)=1
    rw [l,r,c0,c1]
    exact ⟨rfl,rfl⟩
  have h : Compare M X Y := by
    intro x y x0 xy y1
    exact close (A.symm x) (A.symm y) (l.symm.trans_le (A.symm.monotone x0))
      (A.symm.monotone xy) ((A.symm.monotone y1).trans_eq r)
  obtain ⟨m,t,z,f,g,inc,cnt,ef⟩ := cake_four_comparable_rivals_field_allocation K X Y M fix h
  refine ⟨m,A.symm ∘ t,z,by simp only [Function.comp_apply,f,l],
    by simp only [Function.comp_apply,g,r],fun j hj => A.symm.monotone (inc j hj),cnt,?_⟩
  intro i j
  have e (w : K) : (![⇑B,⇑C,⇑A,⇑A] : Fin 4 → K → K) i (A.symm w) =
      (![⇑X,⇑Y,id,id] : Fin 4 → K → K) i w := by
    fin_cases i
    · rfl
    · rfl
    · exact A.apply_symm_apply w
    exact A.apply_symm_apply w
  simp only [Function.comp_apply,e]
  exact ef i j

/-- Project the allocation on a prescribed family of lifts. -/
lemma projectAwards (F : Fin 4 → K → K) (E : Fin 4 → L K ≃o L K)
    (a : ∀ i, E i 0 = 0) (b : ∀ i, E i 1 = 1)
    (p : ∀ i x, 0 ≤ x → x ≤ 1 → st (E i x) = F i (st x))
    (sol : CakeBack.Solved (fun i => ⇑(E i))) : CakeBack.Solved F := by
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := sol
  have lo (j) (hj : j ≤ m) : 0 ≤ t j := by
    induction j with
    | zero => exact z.ge
    | succ j ih => exact (ih (by omega)).trans (inc j hj)
  have hi (j) (hj : j ≤ m) : t j ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self => exact u.le
    | of_succ j h ih => exact (inc j h).trans ih
  refine ⟨m,fun j => st (t j),o,by simp [z],by simp [u,s1],?_,cnt,?_⟩
  · exact fun l h => smono (lo _ h.le) (inc l h) (hi _ h)
  intro i j
  let pay (q : Fin 4) := ∑ l : Fin m,
    if o l = q then E i (t (l.val+1)) - E i (t l.val) else 0
  have clean (j) (h : j ≤ m) : bare (E i (t j)) :=
    CakeStrict.finite _ ((a i).symm.trans_le ((E i).monotone (lo j h)))
      (((E i).monotone (hi j h)).trans_eq (b i))
  have valid (q) : bare (pay q) := by
    intro k hk
    unfold pay
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    split
    · rw [map_sub,clean _ l.isLt k hk,clean _ l.isLt.le k hk,sub_zero]
    rw [map_zero]
  have pay_eq (q) : st (pay q) = ∑ l : Fin m,
      if o l=q then F i (st (t (l.val+1))) - F i (st (t l.val)) else 0 := by
    unfold pay
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    split
    · rw [map_sub,p i _ (lo _ l.isLt) (hi _ l.isLt),
        p i _ (lo _ l.isLt.le) (hi _ l.isLt.le)]
    rw [map_zero]
  rw [← pay_eq j,← pay_eq i]
  exact project (valid j) (valid i) (ef i j)

lemma straighten [Countable K] (F : Fin 4 → K → K)
    (basic : ∀ i, Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1)
    (onto : ∀ i (x : K), 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x)
    (same : F 3 = F 2) (close : Compare M (F 0) (F 1)) : CakeBack.Solved F := by
  have reg (i) : Regular (F i) :=
    ⟨(basic i).1,(basic i).2.1,(basic i).2.2,onto i⟩
  obtain ⟨T,z,o,d,p⟩ := factor (reg 0) (reg 1) close
  obtain ⟨A,a0,a1,pa⟩ := lift_map _ (reg 2)
  obtain ⟨B,b0,b1,pb⟩ := lift_map _ (reg 0)
  let R := relabel T
  obtain ⟨r0,r1,q⟩ := lifted T z o d
  let C := B.trans R
  have c0 : C 0 = 0 := (congrArg R b0).trans r0
  have c1 : C 1 = 1 := (congrArg R b1).trans r1
  have pc (x : L K) (l : 0 ≤ x) (r : x ≤ 1) : st (C x) = F 1 (st x) := by
    have s := sbound x l r
    exact (read_zero T (B x)).trans ((congrArg T (pb _ l r)).trans (p _ s.1 s.2))
  have h : Compare (M+1) B C := by
    intro x y x0 xy y1
    exact q (B x) (B y) (b0.symm.trans_le (B.monotone x0))
      (B.monotone xy) ((B.monotone y1).trans_eq b1)
  let E : Fin 4 → L K ≃o L K := ![B,C,A,A]
  have a (i : Fin 4) : E i 0 = 0 := by
    fin_cases i
    exacts [b0,c0,a0,a0]
  have b (i : Fin 4) : E i 1 = 1 := by
    fin_cases i
    exacts [b1,c1,a1,a1]
  have pr (i : Fin 4) (x : L K) (l : 0 ≤ x) (r : x ≤ 1) : st (E i x) = F i (st x) := by
    fin_cases i
    · exact pb _ l r
    · exact pc _ l r
    · exact pa _ l r
    change st (A x) = F 3 (st x)
    rw [same]
    exact pa _ l r
  apply projectAwards F E a b pr
  have e : (fun i => ⇑(E i)) = (![⇑B,⇑C,⇑A,⇑A] : Fin 4 → L K → L K) := by
    funext i y
    fin_cases i <;> rfl
  rw [e]
  exact normal A B C a0 a1 b0 b1 c0 c1 h

lemma bound (M : ℕ) : ∃ T, Win (Class M) T := by
  by_contra fail
  rw [not_exists] at fail
  obtain ⟨D,v,bad,cl,ops⟩ := CakeDensityQuery.historyIn (n:=4) (by decide) (Class M) fail
  obtain ⟨K,eq⟩ := make_field v bad ops
  haveI : Countable K := by
    have a : (K : Set Hyperreal).Countable := by rw [eq]; exact Set.countable_range _
    exact a.to_subtype
  obtain ⟨F,cap⟩ := make_cdf eq ops
  obtain ⟨m,t,o,h0,h1,inc,cnt,ef⟩ := straighten F (good bad cap)
    (CakeField.onto bad cap eq ops) (twins bad cap cl) (rough bad cap cl)
  exact transfer bad cap m t o h0 h1 inc cnt ef
end
end CakeMutualQuery

theorem cake_four_comparable_rivals_query_bound (M : ℕ) :
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ → μ 2 = μ 3 →
        (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
          (μ 0).real (Set.Icc x y) ≤ M * (μ 1).real (Set.Icc x y) ∧
          (μ 1).real (Set.Icc x y) ≤ M * (μ 0).real (Set.Icc x y)) →
        rw_cake_envy_free_intervals 2 μ p := by
  obtain ⟨T,p,hp,h⟩ := CakeMutualQuery.bound M
  exact ⟨T,p,hp,fun μ hm e r => h μ hm ⟨e,r⟩⟩
