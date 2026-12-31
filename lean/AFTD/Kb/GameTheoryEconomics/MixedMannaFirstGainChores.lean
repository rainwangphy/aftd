import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstThresholdObstruction
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstPeakBound
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_first_gain_chores

Topic: fair_division   Node: 0d34512fdfe3

Provenance: helper lemma. OP-13, IN-3693. First step of the common threshold order approach for strictly costly chores. Derived from the low and high witnesses of mixed_manna_first_threshold_obstruction. Compare arXiv:2507.09544 for existence of EF1 and efficiency with chores.

For any finite number of chores and three agents with strictly negative additive real values for every item, each nonempty family of Pareto efficient assignments failing EF1 has a first test. A move from a family member reaches an efficient assignment strictly improving the source of an EF1 failure and weakly preserving the agent outside that comparison. There is an agent and a utility threshold newly reached on some move from the family, such that from every member some move avoids losing that threshold.
-/

namespace PeakChores
open Finset MixedManna MannaSplit MannaGain MannaFirst
variable {m : ℕ}
abbrev Job (m : ℕ) := Finset (Fin m)
abbrev Row (m : ℕ) := Fin 3 → Fin m → ℝ
noncomputable def cost (v : Row m) (i : Fin 3) (T : Job m) := ∑ g ∈ T, -v i g
abbrev bag (A : Assignment m) (r : Fin 3) := allocation_bundle A r
def neg (v : Row m) : Prop := ∀ i g, v i g < 0
structure Block (v : Row m) (b : Fin 3 → ℝ) (i j k : Fin 3) (X : Assignment m) : Prop where
  ij : i ≠ j
  jk : j ≠ k
  ki : k ≠ i
  fail : fails v X i j
  le : ∀ r, cost v r (bag X r) ≤ b r
  below : cost v j (bag X j) < b j
  stop : ∀ D : Assignment m, cost v i (bag D i) < cost v i (bag X i) →
    cost v k (bag D k) ≤ cost v k (bag X k) → b j ≤ cost v j (bag D j)

variable {v : Row m} {b : Fin 3 → ℝ} {i j k : Fin 3} {X Y W : Assignment m}
  {A B C J N : Job m}
set_option maxHeartbeats 2500000

lemma cm (p : neg v) (i : Fin 3) (ab : A ⊆ B) : cost v i A ≤ cost v i B :=
  sum_le_sum_of_subset_of_nonneg ab (fun g _ _ => neg_nonneg.mpr (p i g).le)
lemma cu (v : Row m) (i : Fin 3) (ab : Disjoint A B) :
    cost v i (A ∪ B) = cost v i A + cost v i B := sum_union ab
lemma cd (v : Row m) (i : Fin 3) (ab : A ⊆ B) :
    cost v i (B \ A) + cost v i A = cost v i B := sum_sdiff ab
lemma cp (v : Row m) (i : Fin 3) (A : Job m) :
    cost v i A = -(∑ t ∈ A, v i t) := by simp [cost]
lemma ds (X : Assignment m) (ij : i ≠ j) : Disjoint (bag X i) (bag X j) :=
  disjoint_left.mpr fun _ hi hj => ij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
lemma Block.gap (H : Block v b i j k X) : cost v i (bag X j) < cost v i (bag X i) := by
  rw [cp,cp]
  exact neg_lt_neg H.fail.1
lemma Block.small (H : Block v b i j k X) {t : Fin m} (h : t ∈ bag X i) :
    -v i t + cost v i (bag X j) < cost v i (bag X i) := by
  have d := H.fail.2 t (mem_union_left _ h)
  have n : t ∉ bag X j := disjoint_left.mp (ds X H.ij) h
  change (∑ g ∈ (bag X i).erase t, v i g) < ∑ g ∈ (bag X j).erase t, v i g at d
  rw [erase_eq_of_notMem n] at d
  rw [cp,cp]
  linarith only [d,sum_erase_add _ (v i) h]
lemma Block.total (H : Block v b i j k X) (r : Fin 3) :
    cost v r univ = cost v r (bag X i) + cost v r (bag X j) + cost v r (bag X k) := by
  simp only [cost,bag,allocation_bundle,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have ij := H.ij
  have jk := H.jk
  have ki := H.ki
  rcases show X t = i ∨ X t = j ∨ X t = k by omega with e|e|e <;>
    simp [e,ij,jk,ki,ij.symm,jk.symm,ki.symm]

lemma partition (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (ab : Disjoint A B)
    (ac : Disjoint A C) (bc : Disjoint B C) (all : A ∪ B ∪ C = univ) :
    ∃ D : Assignment m, bag D i = A ∧ bag D j = B ∧ bag D k = C := by
  refine ⟨fun t => if t ∈ A then i else if t ∈ B then j else k,?_⟩
  rw [disjoint_left] at ab ac bc
  have cover (x : Fin m) : x ∈ A ∨ x ∈ B ∨ x ∈ C := by
    have e : x ∈ A ∪ B ∪ C := by rw [all]; exact mem_univ _
    simpa only [mem_union,or_assoc] using e
  refine ⟨?_,?_,?_⟩ <;> ext t <;> have := cover t <;>
    simp only [bag, allocation_bundle, mem_filter, mem_univ, true_and] <;> split_ifs <;> grind

lemma Block.blocked (H : Block v b i j k X) (ab : Disjoint A B)
    (ac : Disjoint A C) (bc : Disjoint B C) (all : A ∪ B ∪ C = univ)
    (ha : cost v i A < cost v i (bag X i)) (hb : cost v j B < b j) :
    cost v k (bag X k) < cost v k C := by
  obtain ⟨D,r,s,t⟩ := partition H.ij H.jk H.ki ab ac bc all
  rw [← r] at ha
  rw [← s] at hb
  rw [← t]
  exact lt_of_not_ge fun n => hb.not_ge (H.stop _ ha n)

lemma Block.proj (H : Block v b i j k X) (ak : Disjoint A (bag X k))
    (cheap : cost v j A < b j) : cost v i A ≤ cost v i (bag X j) := by
  let R := univ \ (A ∪ bag X k)
  have rc : Disjoint R (A ∪ bag X k) := sdiff_disjoint
  have rr := disjoint_union_right.mp rc
  have eq : R ∪ A ∪ bag X k = univ := by
    rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  by_contra! n
  have gain : cost v i R < cost v i (bag X i) := by
    have e := cd v i (subset_univ (A ∪ bag X k))
    rw [cu v i ak] at e
    change cost v i R + _ = _ at e
    linarith only [e,H.total i,n]
  exact lt_irrefl _ (H.blocked rr.1 rr.2 ak eq gain cheap)

lemma Block.exchange (H : Block v b i j k X) {x : Fin m} (hx : x ∈ bag X i) :
    b j ≤ cost v j ((bag X i).erase x) := by
  by_contra! cheap
  have c := H.proj ((ds X H.ki.symm).mono_left (erase_subset x _)) cheap
  have d := H.small hx
  have e : cost v i ((bag X i).erase x) + -v i x = cost v i (bag X i) :=
    sum_erase_add _ (fun t => -v i t) hx
  linarith only [c,d,e]

lemma Block.pay (H : Block v b i j k X) (p : neg v) : b j < cost v j (bag X i) := by
  obtain ⟨x,hx⟩ : (bag X i).Nonempty := by
    by_contra! no
    have g := H.gap
    rw [no] at g
    exact g.not_ge (cm p _ (empty_subset _))
  have e : cost v j ((bag X i).erase x) + -v j x = cost v j (bag X i) :=
    sum_erase_add _ (fun t => -v j t) hx
  linarith only [H.exchange hx,p j x,e]



lemma restore_nonneg (p : neg v) (r : Fin 3) (T : Job m) : 0 ≤ cost v r T :=
  sum_nonneg fun g _ => neg_nonneg.mpr (p r g).le

lemma restore_drop (p : neg v) (r : Fin 3) {g : Fin m} (hg : g ∈ A) :
    cost v r (A.erase g) < cost v r A := by
  have e : cost v r (A.erase g) + -v r g = cost v r A :=
    sum_erase_add A (fun t => -v r t) hg
  linarith only [e,p r g]

lemma restore_utility (v : Row m) (D : Assignment m) (r : Fin 3) :
    Utility v D r = -cost v r (bag D r) := by
  simp only [cp,neg_neg,Utility,value,bag]

lemma Block.restore_stop (H : Block v b i j k X) :
    ∀ D, Utility v X i < Utility v D i → Utility v X k ≤ Utility v D k →
      Utility v D j ≤ -b j := by
  intro D h g
  rw [restore_utility,restore_utility,neg_lt_neg_iff] at h
  rw [restore_utility,restore_utility,neg_le_neg_iff] at g
  rw [restore_utility,neg_le_neg_iff]
  exact H.stop D h g

lemma Block.rank (H : Block v b i j k X) (F : Block v b k i j W) (p : neg v)
    (sub : A ⊆ bag X k) (aff : cost v i (bag X i) + cost v i A ≤ b i) :
    cost v j (bag W j) < cost v j (bag X k \ A) := by
  classical
  let D : Assignment m := fun x => if x ∈ A then i else X x
  have atK (x) (h : x ∈ A) : X x = k := (mem_filter.mp (sub h)).2
  have di : bag D i = bag X i ∪ A := by
    ext x
    by_cases hx : x ∈ A <;> simp [bag,allocation_bundle,D,hx]
  have dj : bag D j = bag X j := by
    ext x
    by_cases hx : x ∈ A
    · simp [bag,allocation_bundle,D,hx,atK x hx,H.ij,H.jk.symm]
    · simp [bag,allocation_bundle,D,hx]
  have dk : bag D k = bag X k \ A := by
    ext x
    by_cases hx : x ∈ A <;> simp [bag,allocation_bundle,D,hx,H.ki.symm]
  have grow : bag X i ⊆ bag D i := by rw [di]; exact subset_union_left
  have raised : -(b i) ≤ Utility v D i := by
    rw [restore_utility,neg_le_neg_iff,di,cu v i ((ds X H.ki.symm).mono_right sub)]
    exact aff
  have failD : fails v D i j := by
    constructor
    · change (∑ g ∈ bag D i, v i g) < ∑ g ∈ bag D j, v i g
      rw [← neg_lt_neg_iff,← cp v i,← cp v i,dj]
      exact H.gap.trans_le (cm p i grow)
    intro x _
    change (∑ g ∈ (bag D i).erase x, v i g) < ∑ g ∈ (bag D j).erase x, v i g
    rw [← neg_lt_neg_iff,← cp v i,← cp v i,dj]
    by_cases hx : x ∈ bag X i
    · have old := H.fail.2 x (mem_union_left _ hx)
      change (∑ g ∈ (bag X i).erase x, v i g) < ∑ g ∈ (bag X j).erase x, v i g at old
      rw [← neg_lt_neg_iff,← cp v i,← cp v i] at old
      exact old.trans_le (cm p i (erase_subset_erase x grow))
    · exact (cm p i (erase_subset x (bag X j))).trans_lt
        (H.gap.trans_le (cm p i (subset_erase.mpr ⟨grow,hx⟩)))
  have signs : MannaCycle.same v := ⟨fun _ => false,fun r x => by simpa using (p r x).le⟩
  have order := MannaFirst.rank (L := fun r => -b r) signs H.ij H.jk H.ki
    failD raised F.fail F.restore_stop
  have e : cost v j (bag D k) = -value v D j k := cp v j _
  rw [restore_utility] at order
  rw [← dk,e]
  linarith only [order]

lemma Block.restore_total (H : Block v b i j k X) (F : Block v b k i j W) (p : neg v) :
    2 * b i ≤ cost v i univ := by
  have bp : 0 < b i :=
    (lt_of_le_of_lt (restore_nonneg p i _) H.gap).trans_le (H.le i)
  have bound := MannaFirst.two_low (L := fun r => -b r) F.ij F.jk F.ki
    F.fail (neg_neg_of_pos bp) F.restore_stop
  change value v W i k + Utility v W i ≤ 2 * -b i at bound
  rw [restore_utility] at bound
  have e : cost v i (bag W k) = -value v W i k := cp v i _
  linarith only [bound,e,F.total i,restore_nonneg p i (bag W j)]

lemma restore (p : neg v) (H : Block v b i j k X) (F : Block v b k i j W)
    (jn : Disjoint J N) (all : J ∪ N = univ) (j0 : cost v i J ≤ b i)
    (n0 : cost v j N ≤ b j) :
    cost v j (N \ bag X k) + cost v j (bag W j) < b j := by
  have heavy : b i ≤ cost v i N := by
    have t := H.restore_total F p
    rw [← all,cu v i jn] at t
    linarith only [j0,t]
  have touch : ¬ Disjoint N (bag X k) := by
    intro sep
    have cover : N ⊆ bag X j := by
      intro x hx
      have nk : x ∉ bag X k := fun h => disjoint_left.mp sep hx h
      have ni : x ∉ bag X i := by
        intro xi
        have budget := (restore_drop p j hx).trans_le n0
        have le := H.proj (sep.mono_left (erase_subset x N)) budget
        have e : cost v i (N.erase x) + -v i x = cost v i N :=
          sum_erase_add N (fun g => -v i g) hx
        linarith only [H.small xi,H.le i,heavy,e,le]
      simp only [bag,allocation_bundle,mem_filter,mem_univ,true_and] at nk ni ⊢
      have ij := H.ij
      have jk := H.jk
      have ki := H.ki
      omega
    linarith only [cm p i cover,heavy,H.gap,H.le i]
  obtain ⟨x,hx,xk⟩ := not_disjoint_iff.mp touch
  have cheap : cost v j (N \ bag X k) < b j := by
    have sub : N \ bag X k ⊆ N.erase x :=
      subset_erase.mpr ⟨sdiff_subset,fun h => (mem_sdiff.mp h).2 xk⟩
    exact (cm p j sub).trans_lt ((restore_drop p j hx).trans_le n0)
  have bound := H.proj (A := N \ bag X k) sdiff_disjoint cheap
  have cover : bag X i ∪ bag X j ⊆ (J \ bag X k) ∪ (N \ bag X k) := by
    intro g hg
    have ng : g ∉ bag X k := by
      rcases mem_union.mp hg with h|h
      · exact fun u => disjoint_left.mp (ds X H.ki.symm) h u
      · exact fun u => disjoint_left.mp (ds X H.jk) h u
    have h : g ∈ J ∪ N := by rw [all];exact mem_univ _
    exact (mem_union.mp h).elim (fun u => mem_union_left _ (mem_sdiff.mpr ⟨u,ng⟩))
      (fun u => mem_union_right _ (mem_sdiff.mpr ⟨u,ng⟩))
  have lower := cm p i cover
  have sep : Disjoint (J \ bag X k) (N \ bag X k) :=
    jn.mono sdiff_subset sdiff_subset
  rw [cu v i (ds X H.ij),cu v i sep] at lower
  have aff : cost v i (bag X i) + cost v i (bag X k ∩ J) ≤ b i := by
    have e := cd v i (show bag X k ∩ J ⊆ J from inter_subset_right)
    have same : J \ (bag X k ∩ J) = J \ bag X k := by
      ext t
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [same] at e
    linarith only [lower,e,bound,j0]
  have rr := H.rank F p inter_subset_left aff
  have sub : bag X k \ (bag X k ∩ J) ⊆ bag X k ∩ N := by
    intro g hg
    obtain ⟨a,d⟩ := mem_sdiff.mp hg
    have h : g ∈ J ∪ N := by rw [all];exact mem_univ _
    exact mem_inter.mpr ⟨a,(mem_union.mp h).resolve_left
      (fun u => d (mem_inter.mpr ⟨a,u⟩))⟩
  have small := rr.trans_le (cm p j sub)
  have e := cd v j (show bag X k ∩ N ⊆ N from inter_subset_right)
  have same : N \ (bag X k ∩ N) = N \ bag X k := by
    ext t
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [same] at e
  linarith only [small,e,n0]

lemma cutoff (p : neg v) (H : Block v b i j k X) (F : Block v b k i j W)
    (jn : Disjoint J N) (all : J ∪ N = univ) (j0 : cost v i J ≤ b i)
    (n0 : cost v j N ≤ b j) {x : Fin m} (xj : x ∈ J)
    {V : Job m} (vj : V ⊆ J) (vk : Disjoint V (bag W j)) (xv : x ∉ V)
    (cheap : cost v i (insert x V) < cost v i (bag X i)) :
    cost v k V + cost v k (bag X k) < cost v k (bag W k) := by
  classical
  let T := J.erase x
  let R := T \ bag W j
  let O := bag W j ∩ T
  have tj : T ⊆ J := erase_subset _ _
  have rj : R ⊆ J := (show R ⊆ T from sdiff_subset).trans tj
  have oj : O ⊆ J := (show O ⊆ T from inter_subset_right).trans tj
  have vr : V ⊆ R := by
    intro t h
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => xv (e ▸ h),vj h⟩,
      disjoint_left.mp vk h⟩
  have ti : cost v i T < b i := by
    have eq : cost v i T + -v i x = cost v i J :=
      sum_erase_add J (fun t => -v i t) xj
    linarith only [eq,p i x,j0]
  -- Keep the reduced J at i and replace the overlap O by U at j.
  have first : ∀ U : Job m, U ⊆ N ∩ bag W k → cost v j U ≤ cost v j O →
      cost v k (R ∪ U) ≤ cost v k (bag W i) := by
    intro U us small
    have un : U ⊆ N := us.trans inter_subset_left
    have ku : Disjoint (bag W j) U :=
      (ds W F.ki).mono_right (us.trans inter_subset_right)
    let P := (bag W j \ T) ∪ U
    let D : Job m := univ \ (T ∪ P)
    have tp : Disjoint T P := disjoint_union_right.mpr ⟨disjoint_sdiff,jn.mono tj un⟩
    have dtp : Disjoint D (T ∪ P) := sdiff_disjoint
    have part : D ∪ T ∪ P = univ := by
      rw [union_assoc]
      exact sdiff_union_of_subset (subset_univ _)
    have jp : cost v j P ≤ cost v j (bag W j) := by
      have eq : cost v j (bag W j \ T) + cost v j O = cost v j (bag W j) := by
        rw [← cu v j (show Disjoint (bag W j \ T) O from disjoint_sdiff_inter _ _)]
        exact congrArg (cost v j) (sdiff_union_inter (bag W j) T)
      have eq' : cost v j P = cost v j (bag W j \ T) + cost v j U :=
        cu v j (ku.mono_left sdiff_subset)
      linarith only [eq,eq',small]
    have regroup : T ∪ P = bag W j ∪ (R ∪ U) := by
      ext t
      simp only [P,R,mem_union,mem_sdiff]
      tauto
    have kr : Disjoint (bag W j) (R ∪ U) := disjoint_union_right.mpr ⟨disjoint_sdiff,ku⟩
    have eq : cost v k D + cost v k (T ∪ P) = cost v k univ :=
      cd v k (subset_univ (T ∪ P))
    rw [regroup, cu v k kr] at eq
    by_contra! high
    have dk : cost v k D < cost v k (bag W k) := by
      linarith only [eq,F.total k,high]
    exact jp.not_gt (F.blocked (dtp.mono_right subset_union_left)
      (dtp.mono_right subset_union_right) tp part dk ti)
  -- If U costs more than O, the second allocation strictly improves both contested bounds.
  have second : ∀ U : Job m, U ⊆ N ∩ bag W k → cost v j O < cost v j U →
      cost v k V + cost v k (bag X k) < cost v k (R ∪ U) := by
    intro U us large
    have un : U ⊆ N := us.trans inter_subset_left
    let P := (N \ U) ∪ O
    let D := (R ∪ U) \ V
    have pj : cost v j P < b j := by
      have no : Disjoint (N \ U) O := jn.symm.mono sdiff_subset oj
      have eq : cost v j P = cost v j (N \ U) + cost v j O := cu v j no
      linarith only [cd v j un,eq,n0,large]
    have aj : insert x V ⊆ J := insert_subset xj vj
    have ap : Disjoint (insert x V) P := by
      refine disjoint_union_right.mpr ⟨jn.mono aj sdiff_subset,disjoint_left.mpr ?_⟩
      intro t a o
      rcases mem_insert.mp a with tx|tv
      · exact (mem_erase.mp (mem_inter.mp o).2).1 tx
      exact disjoint_left.mp vk tv (mem_inter.mp o).1
    have ad : Disjoint (insert x V) D := by
      refine disjoint_left.mpr ?_
      intro t a d
      obtain ⟨tc,tv⟩ := mem_sdiff.mp d
      rcases mem_insert.mp a with tx|h
      · rcases mem_union.mp tc with tr|tu
        · exact (mem_erase.mp (mem_sdiff.mp tr).1).1 tx
        exact disjoint_left.mp jn (by simpa only [tx] using xj) (un tu)
      exact tv h
    have pu : Disjoint P (R ∪ U) := by
      refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨jn.symm.mono sdiff_subset rj,sdiff_disjoint⟩,disjoint_union_right.mpr ⟨?_,jn.mono oj un⟩⟩
      have kr : Disjoint (bag W j) R := disjoint_sdiff
      exact kr.mono_left inter_subset_left
    have part : insert x V ∪ P ∪ D = univ := by
      apply Finset.eq_univ_of_forall
      intro t
      by_cases tv : t ∈ insert x V
      · exact mem_union_left _ (mem_union_left _ tv)
      have ne : t ≠ x := fun e => tv (mem_insert.mpr (Or.inl e))
      have nv : t ∉ V := fun h => tv (mem_insert.mpr (Or.inr h))
      have full : t ∈ J ∪ N := by rw [all]; exact mem_univ _
      rcases mem_union.mp full with tJ|tN
      · have tt : t ∈ T := mem_erase.mpr ⟨ne,tJ⟩
        by_cases tw : t ∈ bag W j
        · have to' : t ∈ O := mem_inter.mpr ⟨tw,tt⟩
          exact mem_union_left _ (mem_union_right _ (mem_union_right _ to'))
        have tr : t ∈ R := mem_sdiff.mpr ⟨tt,tw⟩
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ tr,nv⟩)
      by_cases tu : t ∈ U
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ tu,nv⟩)
      have tnu : t ∈ N \ U := mem_sdiff.mpr ⟨tN,tu⟩
      exact mem_union_left _ (mem_union_right _ (mem_union_left _ tnu))
    have pd : Disjoint P D := pu.mono_right sdiff_subset
    have high := H.blocked ap ad pd part cheap pj
    have eq : cost v k D + cost v k V = cost v k (R ∪ U) :=
      cd v k (vr.trans subset_union_left)
    linarith only [high,eq]
  by_contra! bad
  -- Adding a single source chore cannot jump from the first side to the second.
  have bound : ∀ U : Job m, U ⊆ N ∩ bag W k →
      cost v k (R ∪ U) ≤ cost v k (bag W i) := by
    intro U
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro us
      by_cases small : cost v j U ≤ cost v j O
      · exact first U us small
      have large := lt_of_not_ge small
      have ne : U ≠ ∅ := by
        intro e
        rw [e] at large
        exact large.not_ge (cm p j (empty_subset _))
      obtain ⟨y,yu⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      obtain ⟨yn,yw⟩ := mem_inter.mp (us yu)
      have yr : y ∉ R := fun h => disjoint_left.mp jn (rj h) yn
      have step := ih (U.erase y) (erase_ssubset yu) ((erase_subset y U).trans us)
      have eq : R ∪ U = insert y (R ∪ U.erase y) := by
        ext t
        by_cases e : t = y <;> simp [e,yu]
      have costStep : cost v k (R ∪ U) = -v k y + cost v k (R ∪ U.erase y) := by
        rw [eq]
        unfold cost
        rw [sum_insert (by simp [yr])]
      have h := second U us large
      exfalso
      linarith only [bad,h,costStep,step,F.small yw]
  have cover : (bag W k).erase x ⊆ R ∪ (N ∩ bag W k) := by
    intro t h
    obtain ⟨ne,tw⟩ := mem_erase.mp h
    have full : t ∈ J ∪ N := by rw [all]; exact mem_univ _
    rcases mem_union.mp full with tj'|tn
    · have nk := disjoint_left.mp (ds W F.ki.symm) tw
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,tj'⟩,nk⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨tn,tw⟩)
  have finalBound := (cm p k cover).trans (bound _ (Subset.refl _))
  by_cases xw : x ∈ bag W k
  · have eq : cost v k ((bag W k).erase x) + -v k x = cost v k (bag W k) :=
      sum_erase_add (bag W k) (fun t => -v k t) xw
    linarith only [finalBound,eq,F.small xw]
  rw [erase_eq_of_notMem xw] at finalBound
  exact F.gap.not_ge finalBound

variable {Z U V : Job m}
def Zone (A B C Z : Job m) : Prop :=
  ∀ t, t ∈ Z ↔ t ∉ A ∧ t ∉ B ∧ t ∉ C

lemma Zone.rot (z : Zone A B C Z) : Zone B C A Z := by
  intro t
  rw [z t]
  tauto

lemma Zone.sep (z : Zone A B C Z) : Disjoint Z A :=
  disjoint_left.mpr fun t a => ((z t).mp a).1

lemma Zone.decomp (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (G : Block v b j k i Y) :
    cost v j Z + cost v j (bag W j \ (bag Y i ∪ bag X k)) +
      cost v j (bag X k \ bag Y i) = cost v j (bag Y j) + cost v j (bag Y k) := by
  have more : Z = univ \ (bag W j ∪ (bag Y i ∪ bag X k)) := by
    ext t
    simp only [z t,mem_sdiff,mem_univ,mem_union]
    tauto
  have e := cd v j (subset_univ (bag W j ∪ (bag Y i ∪ bag X k)))
  have f : ∀ D E : Job m, cost v j (D ∪ E) = cost v j (D \ E) + cost v j E := by
    intro D E
    rw [← cu v j (show Disjoint (D \ E) E from sdiff_disjoint)]
    congr 1
    ext t
    simp only [mem_union,mem_sdiff]
    tauto
  rw [← more, f,union_comm (bag Y i), f (bag X k),union_comm (bag X k) (bag Y i), G.total j] at e
  linarith only [e]

lemma Block.near (H : Block v b i j k X) (sub : ¬ U ⊆ bag X j)
    (uk : Disjoint U (bag X k)) : ∃ x ∈ U, x ∈ bag X i := by
  obtain ⟨x,xu,xj⟩ := not_subset.mp sub
  have xk := disjoint_left.mp uk xu
  refine ⟨x,xu,?_⟩
  simp only [bag,allocation_bundle,mem_filter,mem_univ,true_and] at xj xk ⊢
  have ij := H.ij
  have jk := H.jk
  have ki := H.ki
  omega

lemma Block.shrink (H : Block v b i j k X) {x : Fin m} (h : x ∈ U)
    (s : x ∈ bag X i) (le : cost v i (U.erase x) ≤ cost v i (bag X j)) :
    cost v i U < b i := by
  have e : cost v i (U.erase x) + -v i x = cost v i U := sum_erase_add U (fun t => -v i t) h
  linarith only [e,le,H.small s,H.le i]

lemma Zone.bound (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : neg v) (H : Block v b i j k X) (G : Block v b j k i Y) (F : Block v b k i j W)
    (us : U ⊆ Z) : cost v i U ≤ cost v i (bag X j) ∧
      cost v j U ≤ cost v j (bag Y k) ∧ cost v k U ≤ cost v k (bag W i) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have ui := z.sep.mono_left us
    have uj := z.rot.sep.mono_left us
    have uk := z.rot.rot.sep.mono_left us
    have step (x) (h : x ∈ U) := ih _ (erase_ssubset h) ((erase_subset x U).trans us)
    by_cases a : U ⊆ bag X j
    · by_cases b' : U ⊆ bag Y k
      · by_cases c : U ⊆ bag W i
        · exact ⟨cm p _ a,cm p _ b',cm p _ c⟩
        obtain ⟨t,hu,h⟩ := F.near c uj
        have q := G.proj ui (F.shrink hu h (step t hu).2.2)
        have r := H.proj uk (q.trans_lt (G.gap.trans_le (G.le j)))
        exact ⟨r,q,F.proj uj (r.trans_lt (H.gap.trans_le (H.le i)))⟩
      obtain ⟨t,hu,h⟩ := G.near b' ui
      have r := H.proj uk (G.shrink hu h (step t hu).2.1)
      have w := F.proj uj (r.trans_lt (H.gap.trans_le (H.le i)))
      exact ⟨r,G.proj ui (w.trans_lt (F.gap.trans_le (F.le k))),w⟩
    obtain ⟨t,hu,h⟩ := H.near a uk
    have w := F.proj uj (H.shrink hu h (step t hu).1)
    have q := G.proj ui (w.trans_lt (F.gap.trans_le (F.le k)))
    exact ⟨H.proj uk (q.trans_lt (G.gap.trans_le (G.le j))),q,w⟩

lemma Zone.pass (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : neg v) (G : Block v b j k i Y) (us : U ⊆ Z)
    (cheap : cost v k U + cost v k (bag X k) < b k) :
    cost v j U + cost v j (bag X k \ bag Y i) ≤ cost v j (bag Y k) := by
  have uj : Disjoint U (bag X k \ bag Y i) := z.rot.rot.sep.mono us sdiff_subset
  have ui : Disjoint (U ∪ (bag X k \ bag Y i)) (bag Y i) :=
    disjoint_union_left.mpr ⟨z.sep.mono_left us,sdiff_disjoint⟩
  rw [← cu v j uj]
  apply G.proj ui
  rw [cu v k uj]
  exact lt_of_le_of_lt (add_le_add_right (cm p k sdiff_subset) _) cheap

def Peak (v : Row m) (b : Fin 3 → ℝ) (i j : Fin 3) : Prop :=
  ∃ J N : Job m, Disjoint J N ∧ J ∪ N = univ ∧ cost v i J ≤ b i ∧ cost v j N ≤ b j

lemma Zone.split (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : neg v) (H : Block v b i j k X) (G : Block v b j k i Y) (F : Block v b k i j W)
    (peak : Peak v b i j) :
    ∃ U V : Job m, Disjoint U V ∧ U ∪ V = Z ∧
      cost v j U + cost v j (bag W j) < b j ∧ cost v k V + cost v k (bag X k) < b k := by
  obtain ⟨J,N,jn,all,j0,n0⟩ := peak
  let U := Z ∩ N
  let V := Z ∩ J
  have un : U ⊆ N \ bag X k := fun _ h => mem_sdiff.mpr
    ⟨(mem_inter.mp h).2,disjoint_left.mp z.rot.rot.sep (mem_inter.mp h).1⟩
  have vz : V ⊆ Z := inter_subset_left
  have vj : V ⊆ J := inter_subset_right
  have vw := z.rot.sep.mono_left vz
  have uv : U ∪ V = Z := by
    unfold U V
    rw [← inter_union_distrib_left,union_comm N,all,inter_univ]
  have paid := restore p H F jn all j0 n0
  refine ⟨U,V,jn.symm.mono inter_subset_right vj,uv,?_,?_⟩
  · linarith only [cm p j un,paid]
  obtain ⟨hi,hj,_⟩ := z.bound p H G F (Subset.refl _)
  have high := (cm p i vz).trans hi
  apply lt_of_lt_of_le _ (F.le k)
  by_cases ex : ∃ x ∈ J, x ∈ bag X i ∧ x ∉ V
  · obtain ⟨x,xj,xa,xv⟩ := ex
    apply cutoff p H F jn all j0 n0 xj vj vw xv
    have eq : cost v i (insert x V) = -v i x + cost v i V := sum_insert xv
    linarith only [eq,high,H.small xa]
  have meet : ¬ Disjoint (bag X i) J := by
    intro e
    have ss : bag X i ⊆ N := by
      intro t a
      have q : t ∈ J ∪ N := by rw [all];exact mem_univ _
      exact (mem_union.mp q).resolve_left (disjoint_left.mp e a)
    exact (H.pay p).not_ge ((cm p j ss).trans n0)
  obtain ⟨x,xa,xj⟩ := not_disjoint_iff.mp meet
  have xv : x ∈ V := Classical.byContradiction fun h => ex ⟨x,xj,xa,h⟩
  have cheap : cost v i (insert x (V.erase x)) < cost v i (bag X i) := by
    rw [insert_erase xv]
    exact high.trans_lt H.gap
  have vk := cutoff p H F jn all j0 n0 xj ((erase_subset _ _).trans vj)
    (vw.mono_left (erase_subset x V)) (notMem_erase x V) cheap
  have share := z.pass p G ((erase_subset _ _).trans vz) (vk.trans_le (F.le k))
  have cover : (bag X i).erase x ⊆ V.erase x ∪ (N \ bag X k) := by
    intro t a
    obtain ⟨tx,ti⟩ := mem_erase.mp a
    have q : t ∈ J ∪ N := by rw [all];exact mem_univ _
    rcases mem_union.mp q with tj|tn
    · have tv : t ∈ V := Classical.byContradiction fun h => ex ⟨t,tj,ti,h⟩
      exact mem_union_left _ (mem_erase.mpr ⟨tx,tv⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨tn,disjoint_left.mp (ds X H.ki.symm) ti⟩)
  have sep : Disjoint (V.erase x) (N \ bag X k) :=
    jn.mono ((erase_subset _ _).trans vj) sdiff_subset
  have need := (H.exchange xa).trans (cm p j cover)
  rw [cu v j sep] at need
  have small := cm p j (show bag W j \ (bag Y i ∪ bag X k) ⊆ bag W j from sdiff_subset)
  exfalso
  linarith only [share,need,paid,hj,z.decomp G,small,G.gap]

lemma Zone.room (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : neg v) (H : Block v b i j k X) (G : Block v b j k i Y) (F : Block v b k i j W)
    (peak : Peak v b i j) :
    cost v j (bag Y j) + cost v j (bag Y i ∩ bag W j) ≤ b j := by
  obtain ⟨U,V,uv,e,r,t⟩ := z.split p H G F peak
  have sz : V ⊆ Z := e ▸ subset_union_right
  have w := z.pass p G sz t
  have sep : Disjoint (bag Y i ∩ bag W j) (bag W j \ (bag Y i ∪ bag X k)) :=
    disjoint_sdiff.mono_left (inter_subset_left.trans subset_union_left)
  have bs : (bag Y i ∩ bag W j) ∪ (bag W j \ (bag Y i ∪ bag X k)) ⊆ bag W j :=
    union_subset inter_subset_right sdiff_subset
  have d := cm p j bs
  rw [cu v j sep] at d
  have h := z.decomp G
  rw [← e,cu v j uv] at h
  linarith only [r,w,d,h]

lemma Zone.ranked (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : neg v) (H : Block v b i j k X) (G : Block v b j k i Y) (F : Block v b k i j W)
    (peak : Peak v b k i) :
    cost v j (bag W j) < cost v j (bag X k \ bag Y i) := by
  have h := z.rot.rot.room p F H G peak
  have r := H.rank F p inter_subset_left h
  have e : bag X k \ (bag X k ∩ bag Y i) = bag X k \ bag Y i := by
    ext t
    simp only [mem_sdiff,mem_inter]
    tauto
  rwa [e] at r

lemma Zone.prev (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : neg v) (H : Block v b i j k X) (G : Block v b j k i Y) (F : Block v b k i j W)
    (peak : Peak v b k i) (us : U ⊆ Z)
    (cheap : cost v k U + cost v k (bag X k) < b k) :
    cost v j U + cost v j (bag W j) < b j := by
  linarith only [z.pass p G us cheap,z.ranked p H G F peak,G.gap,G.le j]

lemma Zone.absurd (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : neg v) (H : Block v b i j k X) (G : Block v b j k i Y) (F : Block v b k i j W)
    (pk : Peak v b i j) (pi' : Peak v b j k) (pj : Peak v b k i) : False := by
  obtain ⟨U,V,uv,e,r,t⟩ := z.split p H G F pk
  have uz : U ⊆ Z := e ▸ subset_union_left
  have vz : V ⊆ Z := e ▸ subset_union_right
  have h1 := z.rot.rot.prev p F H G pi' uz r
  have h2 := z.rot.prev p G F H pk uz h1
  have part := z.decomp G
  rw [← e, cu v j uv] at part
  have small := cm p j (show bag W j \ (bag Y i ∪ bag X k) ⊆ bag W j from sdiff_subset)
  linarith only [part,z.ranked p H G F pj,small,G.gap,z.pass p G uz h2,z.pass p G vz t]
variable {S : Finset (Assignment m)} {L : Fin 3 → ℝ}
lemma of_low (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (w : low v S L i j k) :
    ∃ X, Block v (fun t => -L t) i j k X := by
  obtain ⟨X,_,_,f,g,h,r⟩ := w
  simp only [restore_utility] at g h r
  refine ⟨X,ij,jk,ki,f,fun t => ?_,?_,?_⟩
  · linarith only [h t]
  · linarith only [g]
  intro D d u
  have rr := r D (neg_lt_neg d) (neg_le_neg u)
  linarith only [rr]

lemma peak_split (p : neg v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (w : high v L k) :
    Peak v (fun t => -L t) i j := by
  obtain ⟨D,_,lowD,top⟩ := w
  have a := top (fun _ => i)
  simp only [restore_utility] at a lowD
  have e : bag (m:=m) (fun _ => i) k = ∅ := by ext t; simp [bag,allocation_bundle,ki.symm]
  rw [e,neg_le_neg_iff] at a
  refine ⟨bag D i,bag D j,ds D ij,?_,?_,?_⟩
  · apply eq_univ_of_forall
    intro t
    have h : t ∉ bag D k := by
      intro u
      have q := (cm p k (empty_subset _)).trans_lt (restore_drop p k u)
      exact q.not_ge a
    simp only [mem_union,bag,allocation_bundle,mem_filter,mem_univ,true_and] at h ⊢
    omega
  · linarith only [lowD i]
  · linarith only [lowD j]

lemma nonneg_impossible (p : neg v) (ne : S.Nonempty) (s : ∀ A ∈ S, bad v A) :
    ¬ ∃ D, ∀ i, 0 ≤ Utility v D i := by
  rintro ⟨D,h⟩
  obtain ⟨A,a⟩ := ne
  obtain ⟨i,j,f⟩ := fail_some (s A a)
  obtain ⟨x,hx⟩ : (bag A i).Nonempty := by
    by_contra! no
    have g : cost v i (bag A j) < cost v i (bag A i) := by
      rw [cp,cp]; exact neg_lt_neg f.1
    rw [no] at g
    exact g.not_ge (cm p i (empty_subset _))
  have e : x ∈ bag D (D x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have q := (restore_nonneg p _ _).trans_lt (restore_drop p (D x) e)
  have t := h (D x)
  rw [restore_utility] at t
  linarith only [q,t]

end PeakChores
open PeakChores Finset MannaFirst

theorem mixed_manna_first_gain_chores :
    ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ), (∀ i g, v i g < 0) →
      ∀ S : Finset (MannaSplit.Assignment m), S.Nonempty →
        (∀ A ∈ S, MannaGain.bad v A) → MannaFirst.opening v S := by
  intro m v p S ne s
  by_contra closed
  have same : MannaCycle.same v := ⟨fun _ => false,fun r x => by simpa using (p r x).le⟩
  obtain ⟨L,i,j,k,ij,jk,ki,_,x,y,w,_,peaks⟩ := mixed_manna_first_threshold_obstruction
    v same (nonneg_impossible p ne s) S ne s closed
  obtain ⟨X,H⟩ := of_low ij jk ki x
  obtain ⟨Y,G⟩ := of_low jk ki ij y
  obtain ⟨W,F⟩ := of_low ki ij jk w
  let Z := univ \ (bag Y i ∪ bag W j ∪ bag X k)
  have z : Zone (bag Y i) (bag W j) (bag X k) Z := by
    intro t
    simp [Z]
  exact z.absurd p H G F (peak_split p ij jk ki (peaks k))
    (peak_split p jk ki ij (peaks i)) (peak_split p ki ij jk (peaks j))
