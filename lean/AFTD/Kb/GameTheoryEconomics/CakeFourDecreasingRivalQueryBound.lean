import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourStockGuestFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeFourAffineLineQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_four_decreasing_rival_query_bound

Topic: fair_division   Node: fd04a46c3096

Provenance: original. Related work: OP-4191, IN-2731 and IN-2741, sessions 9 and 10. Reuses the four-offer comparison in cake_four_stock_guest_field_allocation and the adaptive history with interval-value comparisons from cake_four_affine_line_query_bound. Related work on approximation under likelihood-ratio ordering at https://arxiv.org/abs/2006.00481. Goals at https://www.cs.toronto.edu/~nisarg/publication.html. Experiment 77672.

There exist a natural number T and a deterministic four-agent cake protocol p with at most T queries on every path. For every profile μ of atomless probability measures on the unit interval indexed by Fin 4, write V(i,x) for the real measure under μ i of the closed interval [0,x]. Suppose μ 3 equals μ 2, and for each i equal to 0 or 2 the function V(i,·) is strictly increasing on [0,1]. Suppose also for all reals 0 ≤ x ≤ y ≤ z ≤ u ≤ 1, the product of V(2,u) minus V(2,z) with V(0,y) minus V(0,x) is at least the product of V(2,y) minus V(2,x) with V(0,u) minus V(0,z). Then every legal run of p on μ gives a complete envy-free division into at most two intervals per agent. No additional hypothesis is made on agent 1.
-/

namespace CakeSlope
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma take (B : K ≃o K)
    (fall : ∀ x y z u : K, 0 ≤ x → x ≤ y → y ≤ z → z ≤ u → u ≤ 1 →
      (u-z)*(B y-B x) ≥ (y-x)*(B u-B z)) :
    ∃ q w t : K, 0 ≤ q ∧ 0 < w ∧ 0 ≤ t ∧ t ≤ w ∧ q+t ≤ w ∧
      q+3*w+4*t=1 ∧ B (q+w)-B q = B q-B 0 := by
  let a : K := 1/4
  have av : 4*a=1 := by unfold a; ring
  let u := B.symm ((B 0+B (2*a))/2)
  have um : 2*B u=B 0+B (2*a) := by unfold u; rw [B.apply_symm_apply]; ring
  have step := B.strictMono (show 0 < 2*a by linarith)
  have pu : 0 < u := B.lt_iff_lt.mp (by linarith)
  have su : u < 2*a := B.lt_iff_lt.mp (by linarith)
  have small : u ≤ a := by
    have h := fall 0 u u (2*a) le_rfl pu.le le_rfl su.le (by linarith)
    have d : B (2*a)-B u = B u-B 0 := by linarith
    rw [d] at h
    have c := le_of_mul_le_mul_right h (sub_pos.mpr (B.strictMono pu))
    linarith
  let x := a+u
  have xe : x=a+u := rfl
  have xh : x ≤ 2*a := by linarith
  let q := B.symm ((B 0+B x)/2)
  have qm : 2*B q=B 0+B x := by unfold q; rw [B.apply_symm_apply]; ring
  have qu : q ≤ u := B.le_iff_le.mp (by linarith [B.monotone xh])
  have qp : 0 < q := B.lt_iff_lt.mp (by linarith [B.strictMono (show 0 < x by linarith)])
  have shift : 2*(u-q) ≤ 2*a-x := by
    rcases xh.eq_or_lt with e|e
    · have v : u = q := B.injective (by rw [e] at qm; linarith)
      rw [e,v]; simp
    have h := fall q u x (2*a) qp.le qu (by linarith) e.le (by linarith)
    have d : B (2*a)-B x = 2*(B u-B q) := by linarith
    have pos : 0 < B u-B q := by linarith [B.strictMono e]
    rw [d] at h
    apply le_of_mul_le_mul_right _ pos
    linarith
  refine ⟨q,x-q,(1-q-3*(x-q))/4,qp.le,?_,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · ring
  rw [show q+(x-q)=x by ring]
  linarith

lemma pay (B : K ≃o K)
    (fall : ∀ x y z u : K, 0 ≤ x → x ≤ y → y ≤ z → z ≤ u → u ≤ 1 →
      (u-z)*(B y-B x) ≥ (y-x)*(B u-B z))
    {q w t a b c d y z : K}
    (qp : 0 ≤ q) (wp : 0 < w) (tw : t ≤ w)
    (l : q+w ≤ a) (ab : a ≤ b) (by' : b ≤ y)
    (l' : q+w ≤ c) (cd : c ≤ d) (dy : d ≤ y)
    (zy : z-y=w) (top : z ≤ 1) (ba : b-a=t) (dc : d-c=t) :
    B z-B y + (B b-B a) ≤ B (q+w)-B q + (B d-B c) := by
  have h := fall q (q+w) a b qp (by linarith) l ab (by linarith)
  have k := fall c d y z (by linarith) cd dy (by linarith) top
  have g := fall q (q+w) y z qp (by linarith) (by linarith) (by linarith) top
  rw [ba,show q+w-q=w by ring] at h
  rw [zy,dc] at k
  rw [zy,show q+w-q=w by ring] at g
  have cmp := le_of_mul_le_mul_left g wp
  apply le_of_mul_le_mul_left _ wp
  linarith only [h,k,mul_nonneg (sub_nonneg.mpr tw) (sub_nonneg.mpr cmp)]

end
end CakeSlope

theorem CakeSlope.fieldCase
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B : K ≃o K) (C : K → K) (cm : Monotone C)
    (fall : ∀ x y z u : K, 0 ≤ x → x ≤ y → y ≤ z → z ≤ u → u ≤ 1 →
      (u-z)*(B y-B x) ≥ (y-x)*(B u-B z)) :
    let F : Fin 4 → K → K := ![⇑B,C,id,id]
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ l < k, x l ≤ x (l+1)) ∧
      (∀ i, (Finset.univ.filter fun l => o l=i).card ≤ 2) ∧
      ∀ i j, (∑ l : Fin k, if o l=j then F i (x (l.val+1)) - F i (x l.val) else 0) ≤
        ∑ l : Fin k, if o l=i then F i (x (l.val+1)) - F i (x l.val) else 0 := by
  obtain ⟨q,w,t,qp,wp,tp,tw,short,line,tie⟩ := CakeSlope.take B fall
  let s : Fin 5 → K := ![0,q,q+w+4*t,q+2*w+4*t,1]
  let L : Fin 4 → K := ![q,q+w,q+2*w+4*t,1]
  have hb : ∀ i, s (Fin.castSucc i) ≤ L i := by
    intro i; fin_cases i <;> norm_num [s,L] <;> linarith
  have he : ∀ j : Fin 4, j ≠ 1 → L j = s j.succ := by
    intro j; fin_cases j <;> simp [s,L]
  have width : s (Fin.succ (1:Fin 4)) - L 1 = 4*t := by
    change q+w+4*t-(q+w)=4*t
    ring
  have goal := cake_four_stock_guest_field_allocation K B C cm s L 1 (Equiv.refl _) rfl rfl
    hb he t w tp width
  dsimp only at goal
  apply goal
  · change q-0+t ≤ w
    simpa using short
  · change q+w-q=w
    ring
  · change q+2*w+4*t-(q+w+4*t)=w
    ring
  · change 1-(q+2*w+4*t)=w
    linarith
  · exact tie
  intro i hi j
  let y := s i.castSucc
  let z := L i
  have bound : q+w+4*t ≤ y ∧ z-y=w ∧ z ≤ 1 := by
    rcases hi with rfl|rfl
    · change q+w+4*t ≤ q+w+4*t ∧ q+2*w+4*t-(q+w+4*t)=w ∧ q+2*w+4*t ≤ 1
      refine ⟨le_rfl,by ring,by linarith⟩
    change q+w+4*t ≤ q+2*w+4*t ∧ 1-(q+2*w+4*t)=w ∧ (1:K) ≤ 1
    exact ⟨by linarith,by linarith,le_rfl⟩
  let a (l : Fin 4) := q+w+(l.val:K)*t
  let b (l : Fin 4) := q+w+((l.val+1:ℕ):K)*t
  have inside (l : Fin 4) : q+w ≤ a l ∧ a l ≤ b l ∧ b l ≤ y ∧ b l-a l=t := by
    have k := bound.1
    fin_cases l <;> refine ⟨?_,?_,?_,?_⟩ <;> norm_num [a,b] <;> linarith
  let Y (l : Fin 4) := B (b l)-B (a l)
  change B z-B y+Y j ≤ B q-B 0+max (min (Y 0) (Y 1)) (min (Y 2) (Y 3))
  have cmp (l : Fin 4) : B z-B y+Y j ≤ B (q+w)-B q+Y l :=
    CakeSlope.pay B fall qp wp tw (inside j).1 (inside j).2.1 (inside j).2.2.1
      (inside l).1 (inside l).2.1 (inside l).2.2.1 bound.2.1 bound.2.2 (inside j).2.2.2
      (inside l).2.2.2
  have rel := le_max_left (min (Y 0) (Y 1)) (min (Y 2) (Y 3))
  rcases min_choice (Y 0) (Y 1) with e|e
  · linarith only [tie,e,rel,cmp 0]
  linarith only [tie,e,rel,cmp 1]

namespace CakeSlope
open CakeField Filter TwoIntervals
noncomputable section
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 3600
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Dropping (A B : K → K) : Prop :=
  ∀ x y z u : K, 0 ≤ x → x ≤ y → y ≤ z → z ≤ u → u ≤ 1 →
    (A u-A z)*(B y-B x) ≥ (A y-A x)*(B u-B z)

def Family (μ : Profile 4) : Prop :=
  let f := fun i x => TwoIntervals.val μ i (0,x)
  μ 3 = μ 2 ∧ (∀ i, (i=0 ∨ i=2) → StrictMonoOn (f i) (Set.Icc 0 1)) ∧
    Dropping (f 2) (f 0)

lemma extend (F : K → K) (h : StrictMonoOn F (Set.Icc 0 1)) (l : F 0 = 0) (r : F 1 = 1)
    (onto : ∀ x, 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F y=x) :
    ∃ E : K ≃o K, ∀ x, 0 ≤ x → x ≤ 1 → E x=F x := by
  let g := fun x => if x ∈ Set.Icc (0:K) 1 then F x else x
  have lo (x : K) (hx : x ∈ Set.Icc (0:K) 1) : 0 ≤ F x :=
    l.symm.trans_le (h.monotoneOn ⟨le_rfl,zero_le_one⟩ hx hx.1)
  have hi (x : K) (hx : x ∈ Set.Icc (0:K) 1) : F x ≤ 1 :=
    (h.monotoneOn hx ⟨zero_le_one,le_rfl⟩ hx.2).trans_eq r
  have inc : StrictMono g := by
    intro x y e
    unfold g
    split_ifs with a b b
    · exact h a b e
    · exact lt_of_le_of_lt (hi _ a) (lt_of_not_ge (fun k => b ⟨a.1.trans e.le,k⟩))
    · exact lt_of_lt_of_le (lt_of_not_ge (fun k => a ⟨k,e.le.trans b.2⟩)) (lo y b)
    exact e
  have sur : Function.Surjective g := by
    intro x
    by_cases a : x ∈ Set.Icc (0:K) 1
    · obtain ⟨y,b,c,d⟩ := onto x a.1 a.2
      exact ⟨y,(if_pos (show y ∈ Set.Icc (0:K) 1 from ⟨b,c⟩)).trans d⟩
    exact ⟨x,if_neg a⟩
  exact ⟨⟨Equiv.ofBijective g ⟨inc.injective,sur⟩,inc.le_iff_le⟩,fun x a b =>
    if_pos (show x ∈ Set.Icc (0:K) 1 from ⟨a,b⟩)⟩

lemma coord (F : Fin 4 → K → K) (same : F 3 = F 2) (guest : Monotone (F 1))
    (A B : K ≃o K) (z : A 0=0) (e : A 1=1)
    (fa : ∀ x, 0 ≤ x → x ≤ 1 → A x = F 2 x)
    (fb : ∀ x, 0 ≤ x → x ≤ 1 → B x = F 0 x)
    (fall : Dropping (F 2) (F 0)) : CakeBack.Solved F := by
  let E := A.symm.trans B
  let C := F 1 ∘ A.symm
  have lift (x) (l : 0 ≤ x) (r : x ≤ 1) : 0 ≤ A.symm x ∧ A.symm x ≤ 1 := by
    constructor
    · exact A.le_iff_le.mp (by rw [z,A.apply_symm_apply]; exact l)
    exact A.le_iff_le.mp (by rw [e,A.apply_symm_apply]; exact r)
  have rel (x) (l : 0 ≤ x) (r : x ≤ 1) : F 2 (A.symm x) = x ∧ F 0 (A.symm x) = E x := by
    obtain ⟨u,v⟩ := lift x l r
    rw [← fa _ u v,← fb _ u v,A.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  have hyp : Dropping id E := by
    intro x y w u a b c d f
    have X := rel x a (b.trans (c.trans (d.trans f)))
    have Y := rel y (a.trans b) (c.trans (d.trans f))
    have W := rel w ((a.trans b).trans c) (d.trans f)
    have U := rel u (((a.trans b).trans c).trans d) f
    have h := fall _ _ _ _ (lift x a (b.trans (c.trans (d.trans f)))).1
      (A.symm.monotone b) (A.symm.monotone c) (A.symm.monotone d)
      (lift u (((a.trans b).trans c).trans d) f).2
    rw [X.1,X.2,Y.1,Y.2,W.1,W.2,U.1,U.2] at h
    exact h
  obtain ⟨k,t,o,p,q,inc,cnt,ef⟩ := CakeSlope.fieldCase K E C
    (guest.comp A.symm.monotone) hyp
  have first : A.symm 0 = 0 := A.symm_apply_eq.mpr z.symm
  have last : A.symm 1 = 1 := A.symm_apply_eq.mpr e.symm
  have lo (j) (hj : j ≤ k) : 0 ≤ t j := by
    induction j with
    | zero => exact p.ge
    | succ j ih => exact (ih (by omega)).trans (inc j hj)
  have hi (j) (hj : j ≤ k) : t j ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self => exact q.le
    | of_succ j h ih => exact (inc j h).trans ih
  let G : Fin 4 → K → K := ![⇑E,C,id,id]
  have agree (i : Fin 4) (j) (hj : j ≤ k) : F i (A.symm (t j)) = G i (t j) := by
    have d := rel (t j) (lo _ hj) (hi _ hj)
    fin_cases i
    · exact d.2
    · rfl
    · exact d.1
    change F 3 _ = _
    rw [same]; exact d.1
  refine ⟨k,fun j => A.symm (t j),o,(congrArg A.symm p).trans first,(congrArg A.symm q).trans last,
    fun j a => A.symm.monotone (inc j a),cnt,?_⟩
  intro i j
  have fee (u : Fin 4) :
      (∑ l : Fin k, if o l=u then F i (A.symm (t (l.val+1))) - F i (A.symm (t l.val)) else 0) =
        ∑ l : Fin k, if o l=u then G i (t (l.val+1)) - G i (t l.val) else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    rw [agree i _ l.isLt,agree i _ l.isLt.le]
  rw [fee j,fee i]
  exact ef i j

variable {S : Subfield Hyperreal} {D : ℕ → Profile 4 → Prop} {F : Fin 4 → S → S}

lemma leRep {a b : S} {x y : CakeField.Seq} (hx : H x=a.val) (hy : H y=b.val) (h : a≤b) :
    ∀ᶠ k in CakeField.U, x k ≤ y k :=
  lev.mp (show H x ≤ H y by rw [hx,hy]; exact h)

lemma tight (bad : ∀ k, ¬ Win (D k) 0) (sub : ∀ k μ, D k μ → Family μ)
    (cap : Captures D S F) (i : Fin 4) (hi : i=0 ∨ i=2) :
    StrictMonoOn (F i) (Set.Icc 0 1) := by
  intro x hx y hy e
  by_contra! no
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep y
  obtain ⟨c,hc⟩ := rep (F i x)
  obtain ⟨d,hd⟩ := rep (F i y)
  apply e.not_ge
  change y.val ≤ x.val
  rw [←hb,←ha,lev]
  apply CakeField.pure bad
  have X := cap i x a c ha hc
  have Y := cap i y b d hb hd
  unfold Knows at *
  filter_upwards [leRep (x:=0) rfl ha hx.1,leRep ha (y:=1) rfl hx.2,
    leRep (x:=0) rfl hb hy.1,leRep hb (y:=1) rfl hy.2,leRep hd hc no,X,Y] with k a0 a1 b0 b1 cmp p q
  intro μ hm hp
  have z := (sub k μ hp).2.1 i hi
  apply (z.le_iff_le (show b k ∈ Set.Icc (0:ℝ) 1 from ⟨b0,b1⟩)
    (show a k ∈ Set.Icc (0:ℝ) 1 from ⟨a0,a1⟩)).mp
  change TwoIntervals.val μ i (0,b k) ≤ TwoIntervals.val μ i (0,a k)
  rw [p μ hm hp,q μ hm hp]
  exact cmp

lemma prices (bad : ∀ k, ¬ Win (D k) 0) (sub : ∀ k μ, D k μ → Family μ)
    (cap : Captures D S F) : Dropping (F 2) (F 0) := by
  intro x y z u a b c d e
  choose v hv using fun m : S => rep m
  let P (i : Fin 4) (j : S) := cap i j (v j) (v (F i j)) (hv j) (hv _)
  have pr (j : S) : ∀ᶠ k in CakeField.U, ∀ μ, is_cake_profile μ → D k μ →
      TwoIntervals.val μ 0 (0,v j k) = v (F 0 j) k ∧
      TwoIntervals.val μ 2 (0,v j k) = v (F 2 j) k := by
    have a0 := P 0 j
    have a2 := P 2 j
    unfold Knows at a0 a2
    filter_upwards [a0,a2] with k h g μ hm hp
    exact ⟨h μ hm hp,g μ hm hp⟩
  change ((F 2 y).val-(F 2 x).val)*((F 0 u).val-(F 0 z).val) ≤
      ((F 2 u).val-(F 2 z).val)*((F 0 y).val-(F 0 x).val)
  rw [← hv (F 2 y),← hv (F 2 x),← hv (F 0 u),← hv (F 0 z),
      ← hv (F 2 u),← hv (F 2 z),← hv (F 0 y),← hv (F 0 x)]
  change H (fun k => (v (F 2 y) k-v (F 2 x) k)*(v (F 0 u) k-v (F 0 z) k)) ≤
      H (fun k => (v (F 2 u) k-v (F 2 z) k)*(v (F 0 y) k-v (F 0 x) k))
  rw [lev]
  apply CakeField.pure bad
  filter_upwards [leRep (x:=0) rfl (hv x) a,leRep (hv x) (hv y) b,leRep (hv y) (hv z) c,
    leRep (hv z) (hv u) d,leRep (hv u) (y:=1) rfl e,pr x,pr y,pr z,pr u] with
      k a' b' c' d' e' xx yy zz uu
  intro μ hm hp
  obtain ⟨x0,x2⟩ := xx μ hm hp
  obtain ⟨y0,y2⟩ := yy μ hm hp
  obtain ⟨z0,z2⟩ := zz μ hm hp
  obtain ⟨u0,u2⟩ := uu μ hm hp
  rw [←x0,←x2,←y0,←y2,←z0,←z2,←u0,←u2]
  exact (sub k μ hp).2.2 _ _ _ _ a' b' c' d' e'

lemma protocol : ∃ d, Win Family d := by
  by_contra! fail
  obtain ⟨D,v,bad,sub,cl⟩ := CakeLine.historyFor (n:=4) (by decide) _ fail
  obtain ⟨S,eq⟩ := make_field v bad cl
  obtain ⟨F,cap⟩ := make_cdf eq cl
  have g := CakeField.good bad cap
  have sur := onto bad cap eq cl
  obtain ⟨A,fa⟩ := extend (F 2) (tight bad sub cap _ (.inr rfl)) (g 2).2.1 (g 2).2.2 (sur 2)
  obtain ⟨B,fb⟩ := extend (F 0) (tight bad sub cap _ (.inl rfl)) (g 0).2.1 (g 0).2.2 (sur 0)
  have same : F 3 = F 2 := by
    funext x
    obtain ⟨a,ha⟩ := rep x
    obtain ⟨b,hb⟩ := rep (F 3 x)
    obtain ⟨c,hc⟩ := rep (F 2 x)
    apply Subtype.ext
    rw [←hb,←hc,eqv]
    have i := cap 3 _ _ _ ha hb
    have l := cap 2 _ _ _ ha hc
    unfold Knows at i l
    filter_upwards [i,l] with d y z
    obtain ⟨μ,hm,hp⟩ := possible bad d
    rw [←y μ hm hp,←z μ hm hp]
    unfold TwoIntervals.val
    rw [(sub d μ hp).1]
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := coord F same (g 1).1 A B
    ((fa 0 le_rfl zero_le_one).trans (g 2).2.1) ((fa 1 zero_le_one le_rfl).trans (g 2).2.2)
    fa fb (prices bad sub cap)
  exact transfer bad cap m t o z u inc cnt ef

end
end CakeSlope

theorem cake_four_decreasing_rival_query_bound :
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
    ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ →
      (let V := fun (i : Fin 4) (x : ℝ) => (μ i).real (Set.Icc 0 x)
       μ 3 = μ 2 ∧
       (∀ i : Fin 4, (i=0 ∨ i=2) → StrictMonoOn (V i) (Set.Icc 0 1)) ∧
       ∀ x y z u : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ u → u ≤ 1 →
         (V 2 u-V 2 z)*(V 0 y-V 0 x) ≥ (V 2 y-V 2 x)*(V 0 u-V 0 z)) →
      rw_cake_envy_free_intervals 2 μ p := by
  exact CakeSlope.protocol
