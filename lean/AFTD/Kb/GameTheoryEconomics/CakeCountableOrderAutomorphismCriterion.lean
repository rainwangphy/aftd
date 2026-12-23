import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Order

/-!
# cake_countable_order_automorphism_criterion

Topic: fair_division   Node: ea68109c65c3

Provenance: original. Related work: OP-4191. Strengthening of cake_two_intervals_ordered_field_criterion for reduction to continuous-query models with unique marks. No regularity assumption on the original measures.

For every positive natural n, the existence of a single bounded deterministic query protocol producing a complete envy-free division with at most two intervals per agent on all real nonatomic probability cakes and all valid answers is equivalent to the following property. Over every countable linearly ordered field K and for every n order automorphisms E_i of its underlying linear order with E_0 the identity and each E_i fixing zero and one, there exist a natural number m, a sequence t from the naturals to K, and owners o from Fin m to Fin n. We require t(0)=0, t(m)=1, t(l) ≤ t(l+1) for all l<m, at most two indices per owner, and for every i,j the sum of E_i(t(l+1)) minus E_i(t(l)) over l owned by j is at most the corresponding sum over l owned by i.
-/

namespace CakeStrict
noncomputable section

inductive Term (K : Type) where
  | c (k : K)
  | eps
  | plus (x y : Term K)
  | times (x y : Term K)
  | neg (x : Term K)
  | inv (x : Term K)
  deriving Countable

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
abbrev Series (K : Type) [Zero K] := Lex (HahnSeries ℤ K)

def eval : Term K → Series K
  | .c x => toLex (HahnSeries.single 0 x)
  | .eps => toLex (HahnSeries.single 1 1)
  | .plus x y => eval x + eval y
  | .times x y => eval x * eval y
  | .neg x => -eval x
  | .inv x => (eval x)⁻¹

def base (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Subfield (Series K) where
  carrier := Set.range (eval (K:=K))
  zero_mem' := ⟨.c 0,by simp [eval]⟩
  one_mem' := ⟨.c 1,rfl⟩
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨.plus x y,rfl⟩
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨.times x y,rfl⟩
  neg_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨.neg x,rfl⟩
  inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨.inv x,rfl⟩

abbrev L (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] := ↥(base K)

instance countL [Countable K] : Countable (L K) :=
  (Set.countable_range (eval (K:=K))).to_subtype

def coord (i : ℤ) : L K →+ K where
  toFun x := (ofLex x.val).coeff i
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev st : L K →+ K := coord 0
def bare (x : L K) := ∀ j < (0:ℤ), coord j x = 0

lemma lt {x y : L K} : x < y ↔
    ∃ i, (∀ j < i, coord j x = coord j y) ∧ coord i x < coord i y := by
  exact HahnSeries.lt_iff x.val y.val

lemma one (j : ℤ) : coord j (1 : L K) = if j=0 then 1 else 0 :=
  by
    change (1 : HahnSeries ℤ K).coeff j = _
    rw [HahnSeries.coeff_one]
    split_ifs <;> rfl

lemma finite (x : L K) (h : 0 ≤ x) (e : x ≤ 1) : bare x := by
  rcases h.eq_or_lt with h|h
  · rw [← h]
    intro i _
    exact map_zero _
  obtain ⟨i,a,b⟩ := lt.mp h
  have i0 : 0 ≤ i := by
    by_contra! hi
    apply e.not_gt
    refine lt.mpr ⟨i,?_,?_⟩
    · intro j hj
      rw [one,if_neg (hj.trans hi).ne,← a _ hj,map_zero]
    rw [one,if_neg hi.ne]
    rwa [map_zero] at b
  intro j hj
  rw [← a _ (hj.trans_le i0),map_zero]

lemma project {x y : L K} (a : bare x) (b : bare y) (h : x ≤ y) : st x ≤ st y := by
  by_contra! bad
  exact h.not_gt (lt.mpr ⟨0,fun j hj => (b j hj).trans (a j hj).symm,bad⟩)

lemma s1 : st (1 : L K) = 1 := (one 0).trans (if_pos rfl)
lemma smono {x y : L K} (h : 0 ≤ x) (e : x ≤ y) (u : y ≤ 1) : st x ≤ st y :=
  project (finite x h (e.trans u)) (finite y (h.trans e) u) e

lemma sbound (x : L K) (h : 0 ≤ x) (e : x ≤ 1) : 0 ≤ st x ∧ st x ≤ 1 :=
  ⟨(map_zero st).symm.trans_le (smono le_rfl h e),(smono h e le_rfl).trans_eq s1⟩

def tiny (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : L K :=
  ⟨eval .eps,⟨.eps,rfl⟩⟩
lemma co_tiny (i : ℤ) : coord i (tiny K) = if i=1 then 1 else 0 := by
  change (HahnSeries.single (1:ℤ) (1:K)).coeff i = _
  rw [HahnSeries.coeff_single]
  split_ifs <;> rfl
lemma eps_pos : 0 < tiny K := by
  refine lt.mpr ⟨1,fun j hj => ?_,?_⟩
  · rw [map_zero,co_tiny,if_neg hj.ne]
  rw [map_zero,co_tiny,if_pos rfl]
  exact zero_lt_one
lemma eps_st : st (tiny K) = 0 := (co_tiny 0).trans (if_neg (by decide))
lemma eps_lt : tiny K < 1 := by
  refine lt.mpr ⟨0,fun j hj => ?_,?_⟩
  · rw [one,co_tiny,if_neg hj.ne,if_neg (by omega)]
  rw [one,co_tiny,if_pos rfl,if_neg (by decide)]
  exact zero_lt_one

lemma covers (x : K) (h : 0 ≤ x) (e : x ≤ 1) :
    ∃ a : L K, 0 < a ∧ a < 1 ∧ st a = x := by
  rcases h.eq_or_lt with h|h
  · exact ⟨tiny K,eps_pos,eps_lt,eps_st.trans h⟩
  rcases e.eq_or_lt with e|e
  · exact ⟨1-tiny K,sub_pos.mpr eps_lt,sub_lt_self _ eps_pos,
      by rw [map_sub,s1,eps_st,sub_zero,e]⟩
  let a : L K := ⟨eval (.c x),⟨.c x,rfl⟩⟩
  have c (i : ℤ) : coord i a = if i=0 then x else 0 := by
    change (HahnSeries.single (0:ℤ) x).coeff i = _
    rw [HahnSeries.coeff_single]
    split_ifs <;> rfl
  refine ⟨a,lt.mpr ⟨0,?_,?_⟩,lt.mpr ⟨0,?_,?_⟩,(c 0).trans (if_pos rfl)⟩
  · intro i hi
    rw [map_zero,c,if_neg hi.ne]
  · rw [map_zero,c,if_pos rfl]
    exact h
  · intro i hi
    rw [one,c,if_neg hi.ne,if_neg hi.ne]
  rw [one,c,if_pos rfl]
  exact e

lemma flexible (x : L K) (h : 0 < x) (e : x < 1) :
    ∃ d, 0 < d ∧ 0 < x-d ∧ x+d < 1 ∧ st d = 0 := by
  let d := min (tiny K) (min (x/2) ((1-x)/2))
  have a : 0 < d := lt_min eps_pos (lt_min (by linarith) (by linarith))
  have b : d ≤ tiny K := min_le_left _ _
  have c : d ≤ x/2 ∧ d ≤ (1-x)/2 := le_min_iff.mp (min_le_right (tiny K) _)
  exact ⟨d,a,by linarith [c.1],by linarith [c.2],le_antisymm
    ((smono a.le b eps_lt.le).trans_eq eps_st) (sbound _ a.le (b.trans eps_lt.le)).1⟩

def Regular (f : K → K) : Prop :=
  Monotone f ∧ f 0 = 0 ∧ f 1 = 1 ∧ ∀ x, 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ f y = x

abbrev fibre (f : K → K) (y : K) := {x : L K // 0 < x ∧ x < 1 ∧ f (st x) = y}

lemma fibre_equiv [Countable K] (f g : K → K) (a : Regular f) (b : Regular g)
    (y : K) (h : 0 ≤ y) (e : y ≤ 1) : Nonempty (fibre f y ≃o fibre g y) := by
  let P (v : K → K) := Nonempty (fibre v y) ∧ DenselyOrdered (fibre v y) ∧
    NoMinOrder (fibre v y) ∧ NoMaxOrder (fibre v y)
  have setup (v) (c : Regular v) : P v := by
    obtain ⟨w,hw,ew,vw⟩ := c.2.2.2 y h e
    obtain ⟨z,hz,ez,zw⟩ := covers w hw ew
    refine ⟨⟨⟨z,hz,ez,by rw [zw,vw]⟩⟩,⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
    · intro x t xt
      obtain ⟨r,xr,rt⟩ := exists_between (show x.val < t.val from xt)
      have hx := x.property
      have ht := t.property
      have lo := hx.1.trans xr
      have hi := rt.trans ht.2.1
      refine ⟨⟨r,lo,hi,le_antisymm ?_ ?_⟩,xr,rt⟩
      · exact (c.1 (smono lo.le rt.le ht.2.1.le)).trans_eq ht.2.2
      exact hx.2.2.symm.trans_le (c.1 (smono hx.1.le xr.le hi.le))
    · intro x
      obtain ⟨d,pos,p,_,s⟩ := flexible x.val x.property.1 x.property.2.1
      have l := sub_lt_self x.val pos
      exact ⟨⟨_,p,l.trans x.property.2.1,by rw [map_sub,s,sub_zero]; exact x.property.2.2⟩,l⟩
    intro x
    obtain ⟨d,pos,_,p,s⟩ := flexible x.val x.property.1 x.property.2.1
    have l := lt_add_of_pos_right x.val pos
    exact ⟨⟨_,x.property.1.trans l,p,by rw [map_add,s,add_zero]; exact x.property.2.2⟩,l⟩
  obtain ⟨a₁,a₂,a₃,a₄⟩ := setup f a
  obtain ⟨b₁,b₂,b₃,b₄⟩ := setup g b
  exact Order.iso_of_countable_dense _ _

lemma lift_map [Countable K] (f : K → K) (a : Regular f) :
    ∃ E : L K ≃o L K, E 0 = 0 ∧ E 1 = 1 ∧
      ∀ x, 0 ≤ x → x ≤ 1 → st (E x) = f (st x) := by
  classical
  have reg : Regular (id : K → K) := ⟨monotone_id,rfl,rfl,fun x l r => ⟨x,l,r,rfl⟩⟩
  have ex : ∀ y : K, 0 ≤ y → y ≤ 1 → Nonempty (fibre f y ≃o fibre id y) :=
    fibre_equiv f id a reg
  let T (y : K) (l : 0 ≤ y) (r : y ≤ 1) := Classical.choice (ex y l r)
  let P (x : L K) := 0 < x ∧ x < 1
  have bounds (x : L K) (p : P x) : 0 ≤ f (st x) ∧ f (st x) ≤ 1 := by
    obtain ⟨l,r⟩ := sbound x p.1.le p.2.le
    exact ⟨a.2.1.symm.trans_le (a.1 l),(a.1 r).trans_eq a.2.2.1⟩
  let F (x : L K) := if p : P x then
      (T (f (st x)) (bounds _ p).1 (bounds _ p).2 ⟨x,p.1,p.2,rfl⟩).val else x
  have info (x : L K) (p : P x) : 0 < F x ∧ F x < 1 ∧ st (F x) = f (st x) := by
    unfold F
    rw [dif_pos p]
    exact (T (f (st x)) (bounds _ p).1 (bounds _ p).2 ⟨x,p.1,p.2,rfl⟩).property
  have fixed (x : L K) (p : ¬ P x) : F x = x := dif_neg p
  have in_fibre (x : L K) (y : K) (l : 0 ≤ y) (r : y ≤ 1) (p : P x)
      (e : f (st x) = y) : F x = (T y l r ⟨x,p.1,p.2,e⟩).val := by
    subst y
    exact dif_pos p
  have strict : StrictMono F := by
    intro x t h
    by_cases p : P x
    · by_cases q : P t
      · have lo := info x p
        have hi := info t q
        rcases (a.1 (smono p.1.le h.le q.2.le)).eq_or_lt with e|e
        · obtain ⟨l,r⟩ := bounds t q
          rw [in_fibre x _ l r p e,in_fibre t _ l r q rfl]
          exact (T _ l r).strictMono (show (⟨x,p.1,p.2,e⟩ : fibre f (f (st t))) <
            ⟨t,q.1,q.2,rfl⟩ from h)
        exact lt_of_not_ge fun g => e.not_ge (by
          rw [← lo.2.2,← hi.2.2]
          exact smono hi.1.le g lo.2.1.le)
      rw [fixed _ q]
      exact (info x p).2.1.trans_le (le_of_not_gt (fun e => q ⟨p.1.trans h,e⟩))
    rw [fixed _ p]
    by_cases q : P t
    · exact lt_of_le_of_lt (le_of_not_gt (fun e => p ⟨e,h.trans q.2⟩)) (info t q).1
    rw [fixed _ q]
    exact h
  have surj : Function.Surjective F := by
    intro u
    by_cases p : P u
    · obtain ⟨l,r⟩ := sbound _ p.1.le p.2.le
      let w : fibre id (st u) := ⟨u,p.1,p.2,rfl⟩
      obtain ⟨z,hz⟩ := (T _ l r).surjective w
      exact ⟨z.val,(in_fibre _ _ l r ⟨z.property.1,z.property.2.1⟩ z.property.2.2).trans
        (congrArg Subtype.val hz)⟩
    exact ⟨u,fixed u p⟩
  have f0 := fixed 0 (by simp [P])
  have f1 := fixed 1 (by simp [P])
  refine ⟨{toEquiv := Equiv.ofBijective F ⟨strict.injective,surj⟩, map_rel_iff' := strict.le_iff_le},f0,f1,?_⟩
  intro x l r
  change st (F x) = _
  rcases l.eq_or_lt with l|l
  · rw [← l,f0,map_zero,a.2.1]
  rcases r.eq_or_lt with r|r
  · rw [r,f1,s1,a.2.2.1]
  exact (info _ ⟨l,r⟩).2.2

variable {n : ℕ}

lemma descend [Countable K] (F : Fin n → K → K) (g : ∀ i, Regular (F i))
    (solve : ∀ E : Fin n → L K ≃o L K, (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      CakeBack.Solved (fun i => ⇑(E i))) :
    CakeBack.Solved F := by
  choose E a b p using fun i => lift_map _ (g i)
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := solve E (fun i => ⟨a i,b i⟩)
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
  let pay (q : Fin n) := ∑ l : Fin m,
    if o l = q then E i (t (l.val+1)) - E i (t l.val) else 0
  have clean (j) (h : j ≤ m) : bare (E i (t j)) :=
    finite _ ((a i).symm.trans_le ((E i).monotone (lo j h)))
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

lemma normalize (c : Fin n) (E : Fin n → K ≃o K) (fix : ∀ i, E i 0 = 0 ∧ E i 1 = 1)
    (h : ∀ D : Fin n → K ≃o K, D c = OrderIso.refl K →
      (∀ i, D i 0 = 0 ∧ D i 1 = 1) → CakeBack.Solved (fun i => ⇑(D i))) :
    CakeBack.Solved (fun i => ⇑(E i)) := by
  let D (i) := (E c).symm.trans (E i)
  have r : D c = OrderIso.refl K := by ext; simp [D]
  have z : (E c).symm 0 = 0 := (E c).symm_apply_eq.mpr (fix c).1.symm
  have u : (E c).symm 1 = 1 := (E c).symm_apply_eq.mpr (fix c).2.symm
  have f (i) : D i 0 = 0 ∧ D i 1 = 1 := by
    change E i ((E c).symm 0) = 0 ∧ E i ((E c).symm 1) = 1
    rw [z,u]
    exact fix i
  obtain ⟨m,t,o,a,b,inc,cnt,ef⟩ := h D r f
  exact ⟨m,fun j => (E c).symm (t j),o,by simp only [a,z],by simp only [b,u],
    fun j hj => (E c).symm.monotone (inc j hj),cnt,ef⟩

end
end CakeStrict

theorem cake_countable_order_automorphism_criterion {n : ℕ} (hn : 0 < n) :
    has_bounded_envy_free_interval_protocol n 2 ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
      (E : Fin n → K ≃o K), E ⟨0,hn⟩ = OrderIso.refl K →
      (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin m, if o l = j then E i (t (l.val+1)) - E i (t l.val) else 0) ≤
          ∑ l : Fin m, if o l = i then E i (t (l.val+1)) - E i (t l.val) else 0 := by
  constructor
  · intro h K _ _ _ _ E _ fix
    refine (cake_two_intervals_ordered_field_criterion hn).mp h K (fun i => ⇑(E i))
      (fun i => ⟨(E i).monotone,fix i⟩) ?_
    intro i x l r
    obtain ⟨y,e⟩ := (E i).surjective x
    exact ⟨y,(E i).le_iff_le.mp (by rw [(fix i).1,e]; exact l),
      (E i).le_iff_le.mp (by rw [(fix i).2,e]; exact r),e⟩
  intro h
  apply cake_countable_field_reduction hn
  intro K _ _ _ _ F g m
  refine CakeStrict.descend F (fun i => ⟨(g i).1,(g i).2.1,(g i).2.2,m i⟩) ?_
  intro E f
  exact CakeStrict.normalize ⟨0,hn⟩ E f (h (CakeStrict.L K))
