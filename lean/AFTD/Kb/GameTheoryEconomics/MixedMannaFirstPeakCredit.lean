import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstParkedRank
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstGainChores
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstThresholdObstruction
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstPeakBound
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_first_peak_credit

Topic: fair_division   Node: a70eeb69f198

Provenance: helper lemma. OP-13, IN-3693. First step on the common order criterion, using mixed_manna_first_threshold_obstruction and the split argument from mixed_manna_first_gain_chores. Compare arXiv:1807.10684 Theorem 2 and arXiv:2607.17811 Theorem 4.3.

For three additive real agents with weakly common signs and no simultaneous nonnegative assignment, suppose a nonempty family S of Pareto efficient assignments failing EF1 has no first gain test. Then there are strictly negative utility floors L, given for each agent by the minimum in S when a failed comparison targets another agent, and an agent k with these properties. Some efficient assignment attains the individual maximum for k and meets all floors. In every assignment attaining this maximum and meeting the floors, some item is worth zero to k and strictly positive to its recipient.
-/

namespace PeakMix
open Finset MixedManna MannaSplit MannaGain MannaFirst
open PeakChores (Job Row bag cost ds cu cd cp partition restore_utility)
variable {m : ℕ} {v : Row m} {b : Fin 3 → ℝ} {i j k : Fin 3} {X Y W : Assignment m}
  {P A B C J N : Job m} {a₁ a₂ a₃ h₁ h₂ h₃ : ℝ}
set_option maxHeartbeats 2500000

lemma Edge.proj (H : Edge v b i j k X W a₁ h₁) (ak : Disjoint A (bag X k))
    (cheap : cost v j A < b j) : cost v i A ≤ h₁ := by
  let R := univ \ (A ∪ bag X k)
  have rc : Disjoint R (A ∪ bag X k) := sdiff_disjoint
  have rr := disjoint_union_right.mp rc
  have eq : R ∪ A ∪ bag X k = univ := by
    rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  by_contra! n
  have gain : cost v i R < a₁ := by
    have e := cd v i (subset_univ (A ∪ bag X k))
    rw [cu v i ak] at e
    change cost v i R + _ = _ at e
    linarith only [e,H.total,n]
  exact lt_irrefl _ (H.blocked rr.1 rr.2 ak eq gain cheap)

lemma Edge.exchange (H : Edge v b i j k X W a₁ h₁) {x : Fin m} (hx : x ∈ bag X i) :
    b j ≤ cost v j ((bag X i).erase x) := by
  by_contra! cheap
  have c := H.proj ((ds X H.ki.symm).mono_left (erase_subset x _)) cheap
  have d := H.small hx
  have e : cost v i ((bag X i).erase x) + -v i x = cost v i (bag X i) :=
    sum_erase_add _ (fun t => -v i t) hx
  linarith only [c,d,e]

lemma Edge.pay (H : Edge v b i j k X W a₁ h₁) : b j < cost v j (bag X i) := by
  obtain ⟨x,hx⟩ : (bag X i).Nonempty := by
    by_contra! no
    have g := H.gap
    rw [no] at g
    simp [cost] at g
    exact g.not_ge H.floor
  have e : cost v j ((bag X i).erase x) + -v j x = cost v j (bag X i) :=
    sum_erase_add _ (fun t => -v j t) hx
  linarith only [H.exchange hx,H.strict hx j,e]


lemma restore (p : nonPos v) (H : Edge v b i j k X W a₁ h₁)
    (jn : Disjoint J N) (all : J ∪ N = univ) (j0 : cost v i J ≤ b i)
    (n0 : cost v j N ≤ b j) :
    cost v j (N \ bag X k) + cost v j (bag W j) < b j := by
  have cheap := H.hit jn all j0 n0
  have bound := H.proj (A := N \ bag X k) sdiff_disjoint cheap
  have aff : a₁ + cost v i (bag X k ∩ J) ≤ b i := by
    have left := cd v i (subset_univ (bag X k))
    have whole' : univ \ bag X k = (J \ bag X k) ∪ (N \ bag X k) := by
      rw [← union_sdiff_distrib,all]
    rw [whole',cu v i (jn.mono sdiff_subset sdiff_subset)] at left
    have e := cd v i (show bag X k ∩ J ⊆ J from inter_subset_right)
    have same : J \ (bag X k ∩ J) = J \ bag X k := by
      ext t
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [same] at e
    linarith only [left,H.total,e,bound,j0]
  have rr := H.rank inter_subset_left aff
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

lemma cutoff (p : nonPos v) (H : Edge v b i j k X W a₁ h₁) (F : Edge v b k i j W Y a₃ h₃)
    (jn : Disjoint J N) (all : J ∪ N = univ) (j0 : cost v i J ≤ b i)
    (n0 : cost v j N ≤ b j) {x : Fin m} (xj : x ∈ J) (xa : x ∈ bag X i)
    {V : Job m} (vj : V ⊆ J) (vk : Disjoint V (bag W j)) (xv : x ∉ V)
    (cheap : cost v i (insert x V) < a₁) :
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
    linarith only [eq,H.strict xa i,j0]
  -- Keep the reduced J at i and replace the overlap O by U at j.
  have first : ∀ U : Job m, U ⊆ N ∩ bag W k → cost v j U ≤ cost v j O →
      cost v k (R ∪ U) ≤ h₃ := by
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
    have dk : cost v k D < a₃ := by
      linarith only [eq,F.total,high]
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
      cost v k (R ∪ U) ≤ h₃ := by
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
    (G : Edge v b j k i Y X a₂ h₂) :
    cost v j Z + cost v j (bag W j \ (bag Y i ∪ bag X k)) +
      cost v j (bag X k \ bag Y i) = a₂ + h₂ := by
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
  rw [← more, f,union_comm (bag Y i), f (bag X k),union_comm (bag X k) (bag Y i), G.total] at e
  linarith only [e]

lemma Edge.near (H : Edge v b i j k X W a₁ h₁) (sub : ¬ U ⊆ bag X j)
    (uk : Disjoint U (bag X k)) : ∃ x ∈ U, x ∈ bag X i := by
  obtain ⟨x,xu,xj⟩ := not_subset.mp sub
  have xk := disjoint_left.mp uk xu
  refine ⟨x,xu,?_⟩
  simp only [bag,allocation_bundle,mem_filter,mem_univ,true_and] at xj xk ⊢
  have ij := H.ij
  have jk := H.jk
  have ki := H.ki
  omega

lemma Edge.shrink (H : Edge v b i j k X W a₁ h₁) {x : Fin m} (h : x ∈ U)
    (s : x ∈ bag X i) (le : cost v i (U.erase x) ≤ h₁) :
    cost v i U < b i := by
  have e : cost v i (U.erase x) + -v i x = cost v i U := sum_erase_add U (fun t => -v i t) h
  linarith only [e,le,H.small s,H.bound,H.le]

lemma Zone.bound (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : nonPos v) (H : Edge v b i j k X W a₁ h₁) (G : Edge v b j k i Y X a₂ h₂) (F : Edge v b k i j W Y a₃ h₃)
    (us : U ⊆ Z) : cost v i U ≤ h₁ ∧
      cost v j U ≤ h₂ ∧ cost v k U ≤ h₃ := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have ui := z.sep.mono_left us
    have uj := z.rot.sep.mono_left us
    have uk := z.rot.rot.sep.mono_left us
    have step (x) (h : x ∈ U) := ih _ (erase_ssubset h) ((erase_subset x U).trans us)
    by_cases a : U ⊆ bag X j
    · have low : cost v i U < b i := by
        linarith only [H.source,cm p i a,H.gap,H.le]
      have w := F.proj uj low
      have q := G.proj ui (w.trans_lt ((F.gap.trans_le F.bound).trans_le F.le))
      exact ⟨H.proj uk (q.trans_lt ((G.gap.trans_le G.bound).trans_le G.le)),q,w⟩
    obtain ⟨t,hu,h⟩ := H.near a uk
    have w := F.proj uj (H.shrink hu h (step t hu).1)
    have q := G.proj ui (w.trans_lt ((F.gap.trans_le F.bound).trans_le F.le))
    exact ⟨H.proj uk (q.trans_lt ((G.gap.trans_le G.bound).trans_le G.le)),q,w⟩

lemma Zone.pass (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : nonPos v) (G : Edge v b j k i Y X a₂ h₂) (us : U ⊆ Z)
    (cheap : cost v k U + cost v k (bag X k) < b k) :
    cost v j U + cost v j (bag X k \ bag Y i) ≤ h₂ := by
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
    (p : nonPos v) (H : Edge v b i j k X W a₁ h₁) (G : Edge v b j k i Y X a₂ h₂) (F : Edge v b k i j W Y a₃ h₃)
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
  have paid := restore p H jn all j0 n0
  refine ⟨U,V,jn.symm.mono inter_subset_right vj,uv,?_,?_⟩
  · linarith only [cm p j un,paid]
  obtain ⟨hi,hj,_⟩ := z.bound p H G F (Subset.refl _)
  have high := (cm p i vz).trans hi
  apply lt_of_lt_of_le _ (F.bound.trans F.le)
  by_cases ex : ∃ x ∈ J, x ∈ bag X i ∧ x ∉ V
  · obtain ⟨x,xj,xa,xv⟩ := ex
    apply cutoff p H F jn all j0 n0 xj xa vj vw xv
    have eq : cost v i (insert x V) = -v i x + cost v i V := sum_insert xv
    linarith only [eq,high,H.small xa,H.bound]
  have meet : ¬ Disjoint (bag X i) J := by
    intro e
    have ss : bag X i ⊆ N := by
      intro t a
      have q : t ∈ J ∪ N := by rw [all];exact mem_univ _
      exact (mem_union.mp q).resolve_left (disjoint_left.mp e a)
    exact (H.pay).not_ge ((cm p j ss).trans n0)
  obtain ⟨x,xa,xj⟩ := not_disjoint_iff.mp meet
  have xv : x ∈ V := Classical.byContradiction fun h => ex ⟨x,xj,xa,h⟩
  have cheap : cost v i (insert x (V.erase x)) < a₁ := by
    rw [insert_erase xv]
    exact (high.trans_lt H.gap).trans_le H.bound
  have vk := cutoff p H F jn all j0 n0 xj xa ((erase_subset _ _).trans vj)
    (vw.mono_left (erase_subset x V)) (notMem_erase x V) cheap
  have share := z.pass p G ((erase_subset _ _).trans vz) (vk.trans_le (F.bound.trans F.le))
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
  linarith only [share,need,paid,hj,z.decomp G,small,G.gap,G.bound]

lemma Zone.room (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : nonPos v) (H : Edge v b i j k X W a₁ h₁) (G : Edge v b j k i Y X a₂ h₂) (F : Edge v b k i j W Y a₃ h₃)
    (peak : Peak v b i j) :
    a₂ + cost v j (bag Y i ∩ bag W j) ≤ b j := by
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
    (p : nonPos v) (H : Edge v b i j k X W a₁ h₁) (G : Edge v b j k i Y X a₂ h₂) (F : Edge v b k i j W Y a₃ h₃)
    (peak : Peak v b k i) :
    cost v j (bag W j) < cost v j (bag X k \ bag Y i) := by
  have h := z.rot.rot.room p F H G peak
  have r := H.rank inter_subset_left h
  have e : bag X k \ (bag X k ∩ bag Y i) = bag X k \ bag Y i := by
    ext t
    simp only [mem_sdiff,mem_inter]
    tauto
  rwa [e] at r

lemma Zone.prev (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : nonPos v) (H : Edge v b i j k X W a₁ h₁) (G : Edge v b j k i Y X a₂ h₂) (F : Edge v b k i j W Y a₃ h₃)
    (peak : Peak v b k i) (us : U ⊆ Z)
    (cheap : cost v k U + cost v k (bag X k) < b k) :
    cost v j U + cost v j (bag W j) < b j := by
  linarith only [z.pass p G us cheap,z.ranked p H G F peak,G.gap,G.bound,G.le]

lemma Zone.absurd (z : Zone (bag Y i) (bag W j) (bag X k) Z)
    (p : nonPos v) (H : Edge v b i j k X W a₁ h₁) (G : Edge v b j k i Y X a₂ h₂) (F : Edge v b k i j W Y a₃ h₃)
    (pk : Peak v b i j) (pi' : Peak v b j k) (pj : Peak v b k i) : False := by
  obtain ⟨U,V,uv,e,r,t⟩ := z.split p H G F pk
  have uz : U ⊆ Z := e ▸ subset_union_left
  have vz : V ⊆ Z := e ▸ subset_union_right
  have h1 := z.rot.rot.prev p F H G pi' uz r
  have h2 := z.rot.prev p G F H pk uz h1
  have part := z.decomp G
  rw [← e, cu v j uv] at part
  have small := cm p j (show bag W j \ (bag Y i ∪ bag X k) ⊆ bag W j from sdiff_subset)
  linarith only [part,z.ranked p H G F pj,small,G.gap,G.bound,z.pass p G uz h2,z.pass p G vz t]

lemma Witness.make (H : Witness v b i j k X) (F : Witness v b k i j W) (p : Signs v P)
    (bp : ∀ r, 0 < b r) (pk : Peak (raw v P) b i j) :
    Edge (raw v P) b i j k (frame P j X) (frame P i W)
      (-Utility v X i + bonus v P i k X) (-value v X i j) := by
  have head : 0 ≤ -value v X i j := by
    by_contra! n
    have g := MannaFirst.merge (L:= fun r => -b r) H.ij H.jk H.ki
      (neg_neg_iff_pos.mp n) H.stop
    exact (neg_neg_of_pos (bp j)).not_ge g
  have frameq := reassign_cost v P (frame P j X) X i i (by intro t h; simp [frame,h])
  have weak : -Utility v X i ≤ cost (raw v P) i (bag (frame P j X) i) := by
    rw [frameq,restore_utility,neg_neg]
    exact touch_cost p i _
  have range : cost (raw v P) i (bag (frame P j X) i) ≤ -Utility v X i + bonus v P i k X := by
    rw [frameq]
    have incl : P ∩ bag X i ⊆ P \ bag X k := by
      intro t a
      obtain ⟨g,r⟩ := mem_inter.mp a
      exact mem_sdiff.mpr ⟨g,disjoint_left.mp (ds X H.ki.symm) r⟩
    have more : (∑ t ∈ P ∩ bag X i, v i t) ≤ bonus v P i k X :=
      sum_le_sum_of_subset_of_nonneg incl (fun t u _ => p.good _ _ (mem_sdiff.mp u).1)
    change cost (raw v P) i (bag X i) ≤ -value v X i i + _
    linarith only [reassign_value v P X i i,more]
  have source {t : Fin m} (ht : t ∈ bag (frame P j X) i) : t ∈ bag X i ∧ t ∉ P := by
    by_cases h : t ∈ P
    · simp [frame_mem,h,H.ij.symm] at ht
    rw [frame_mem,if_neg h] at ht
    exact ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,h⟩
  have total : cost (raw v P) i univ = -Utility v X i + bonus v P i k X +
      -value v X i j + cost (raw v P) i (bag (frame P j X) k) := by
    linarith only [H.balance p]
  refine ⟨H.ij,H.jk,H.ki,head,(neg_lt_neg H.fail.1).trans_le weak,?_,?_,range,?_,total,
    H.block p,fun {_} sub aff => mixed_manna_first_parked_rank H F p sub aff,fun {_ _} => H.locate F p (bp i)⟩
  · intro t a
    obtain ⟨hi,hp⟩ := source a
    have tj : t ∉ bag X j := disjoint_left.mp (ds X H.ij) hi
    have f := H.fail.2 t (mem_union_left _ hi)
    change (∑ g ∈ (bag X i).erase t, v i g) < ∑ g ∈ (bag X j).erase t, v i g at f
    rw [erase_eq_of_notMem tj] at f
    have shift : Utility v X i < value v X i j + v i t := by
      change (∑ g ∈ bag X i, v i g) < (∑ g ∈ bag X j, v i g) + v i t
      linarith only [f,sum_erase_add _ (v i) hi]
    rw [show raw v P i t = v i t from if_neg hp]
    linarith only [weak,shift]
  · intro t a r
    have h := (source a).2
    simpa [raw,h] using p.chore r t h
  obtain ⟨J,N,jn,all,j0,n0⟩ := pk
  have cheap := H.locate F p (bp i) jn all j0 n0
  let T := bag (frame P j X) k
  let U := N \ T
  let R := univ \ (U ∪ T)
  have rc : Disjoint R (U ∪ T) := sdiff_disjoint
  have rr := disjoint_union_right.mp rc
  have eq : R ∪ U ∪ T = univ := by
    rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  have sub : R ⊆ J := by
    intro t h
    have q : t ∈ J ∪ N := by rw [all];exact mem_univ _
    refine (mem_union.mp q).resolve_right ?_
    intro n
    have u := (mem_sdiff.mp h).2
    exact u (mem_union_left _ (mem_sdiff.mpr ⟨n,fun h => u (mem_union_right _ h)⟩))
  obtain ⟨D,r,s,t⟩ := partition H.ij H.jk H.ki rr.1 rr.2 sdiff_disjoint eq
  by_contra! no
  have win : cost (raw v P) i (bag D i) < -Utility v X i + bonus v P i k X := by
    rw [r]
    exact ((p.cm i sub).trans j0).trans_lt no
  have impossible := H.block p D win (by rw [s];exact cheap)
  rw [t] at impossible
  exact lt_irrefl _ impossible

lemma cycle (p : Signs v P) (bp : ∀ r, 0 < b r) (H : Witness v b i j k X)
    (G : Witness v b j k i Y) (F : Witness v b k i j W)
    (pk : Peak (raw v P) b i j) (pi' : Peak (raw v P) b j k) (pj : Peak (raw v P) b k i) :
    False := by
  let A := bag (frame P k Y) i
  let B := bag (frame P i W) j
  let C := bag (frame P j X) k
  have z : Zone A B C (univ \ (A ∪ B ∪ C)) := by intro t; simp
  exact z.absurd p.np (H.make F p bp pk) (G.make H p bp pi') (F.make G p bp pj) pk pi' pj

noncomputable def optional (v : Row m) := univ.filter fun t => ∃ i, 0 ≤ v i t
noncomputable def clean (v : Row m) : Row m :=
  fun i t => if t ∈ optional v then max (v i t) 0 else v i t

lemma opt_iff (v : Row m) (t : Fin m) : t ∈ optional v ↔ ∃ i, 0 ≤ v i t := by
  simp [optional]

lemma clean_signs (v : Row m) : Signs (clean v) (optional v) := by
  constructor
  · intro i t h
    simp [clean,h]
  intro i t h
  rw [clean,if_neg h]
  exact lt_of_not_ge fun a => h ((opt_iff v t).mpr ⟨i,a⟩)

lemma clean_up (v : Row m) (i : Fin 3) (t : Fin m) : v i t ≤ clean v i t := by
  unfold clean
  split
  · exact le_max_left _ _
  exact le_rfl

lemma realize (v : Row m) (D : Assignment m) :
    ∃ E, ∀ r, Utility (clean v) D r ≤ Utility v E r := by
  have ex : ∀ t : Fin m, ∃ l : Fin 3, t ∈ optional v → 0 ≤ v l t := by
    intro t
    by_cases h : t ∈ optional v
    · obtain ⟨i,u⟩ := (opt_iff v t).mp h
      exact ⟨i,fun _ => u⟩
    exact ⟨0,fun z => (h z).elim⟩
  choose f hf using ex
  let E : Assignment m := fun t => if t ∈ optional v ∧ v (D t) t < 0 then f t else D t
  refine ⟨E,fun r => ?_⟩
  rw [mskUtility,mskUtility]
  apply sum_le_sum
  intro t _
  by_cases h : t ∈ optional v
  · by_cases q : v (D t) t < 0
    · have z : (if D t = r then clean v r t else 0) = 0 := by
        by_cases d : D t = r
        · subst r; simp [clean,h,max_eq_right q.le]
        simp [d]
      rw [z]
      by_cases d : f t = r
      · subst r; simpa [E,h,q] using hf t h
      simp [E,h,q,d]
    by_cases d : D t = r
    · subst r; simp [E,h,q,clean,max_eq_left (le_of_not_gt q)]
    simp [E,h,q,d]
  simp [E,h,clean]

lemma stable (v : Row m) (X : Assignment m) (e : efficient v X) (i : Fin 3) {A : Job m}
    (sub : A ⊆ bag X i) : (∑ t ∈ A, clean v i t) = ∑ t ∈ A, v i t := by
  have le (B : Job m) : (∑ t ∈ B, v i t) ≤ ∑ t ∈ B, clean v i t :=
    sum_le_sum fun t _ => clean_up v i t
  refine le_antisymm ?_ (le A)
  by_contra! n
  obtain ⟨E,h⟩ := realize v X
  apply e
  have stronger : Utility v X i < Utility (clean v) X i := by
    change (∑ t ∈ bag X i, v i t) < ∑ t ∈ bag X i, clean v i t
    have more := add_lt_add_of_le_of_lt (le (bag X i \ A)) n
    rwa [sum_sdiff sub,sum_sdiff sub] at more
  exact ⟨E,fun r => le_trans (sum_le_sum fun t _ => clean_up v r t) (h r),i,stronger.trans_le (h i)⟩

variable {L : Fin 3 → ℝ} {S : Finset (Assignment m)}
lemma clean_witness (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (x : low v S L i j k) :
    ∃ X, Witness (clean v) (fun r => -L r) i j k X := by
  obtain ⟨X,_,e,f,g,h,r⟩ := x
  have fix (a : Fin 3) : Utility (clean v) X a = Utility v X a :=
    stable v X e a (Subset.refl _)
  refine ⟨X,ij,jk,ki,?_,?_,?_,?_⟩
  · constructor
    · change Utility (clean v) X i < value (clean v) X i j
      rw [fix]
      exact f.1.trans_le (sum_le_sum fun t _ => clean_up v i t)
    intro t ht
    rw [stable v X e i (erase_subset t (bag X i))]
    exact (f.2 t ht).trans_le (sum_le_sum fun u _ => clean_up v i u)
  · intro a
    rw [fix,neg_neg]
    exact h a
  · rw [fix,neg_neg]
    exact g
  intro D gain keep
  obtain ⟨E,le⟩ := realize v D
  rw [fix] at gain keep
  rw [neg_neg]
  exact (le j).trans (r E (gain.trans_le (le i)) (keep.trans (le k)))

lemma credit_free (same : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {D : Assignment m} (above : ∀ r, L r ≤ Utility v D r)
    (top : ∀ E, Utility v E k ≤ Utility v D k)
    (none : ¬ ∃ t, v k t = 0 ∧ 0 < v (D t) t) :
    Peak (raw (clean v) (optional v)) (fun r => -L r) i j := by
  have maxed (t : Fin m) (s : Fin 3) :
      (if s = k then v k t else 0) ≤ if D t = k then v k t else 0 := by
    have w := top (Function.update D t s)
    unfold Utility at w
    rw [change_owner,mute_value] at w
    linarith only [w]
  have limit (r : Fin 3) (rk : r ≠ k) :
      cost (raw (clean v) (optional v)) r (bag D r) ≤ -L r := by
    have q := above r
    rw [restore_utility] at q
    have le : cost v r (bag D r) ≤ -L r := by linarith only [q]
    refine le_trans ?_ le
    apply sum_le_sum
    intro t ht
    have eq : D t = r := (mem_filter.mp ht).2
    by_cases h : t ∈ optional v
    · have nv : v r t ≤ 0 := by
        by_contra! pos
        have u := maxed t k
        simp only [eq,if_neg rk] at u
        have y : 0 ≤ v k t := by
          obtain ⟨f,sign⟩ := same
          have a := sign r t
          have b := sign k t
          split at a
          · rwa [if_pos (by assumption)] at b
          exact (pos.not_ge a).elim
        exact none ⟨t,le_antisymm u y,eq.symm ▸ pos⟩
      simp [raw,h,nv]
    simp [raw,clean,h]
  have zero : cost (raw (clean v) (optional v)) j (bag D k) = 0 := by
    apply sum_eq_zero
    intro t ht
    have eq : D t = k := (mem_filter.mp ht).2
    have le := maxed t j
    simp only [if_neg jk,eq] at le
    have ok : t ∈ optional v := (opt_iff _ _).mpr ⟨k,le⟩
    simp [raw,ok]
  refine ⟨bag D i,bag D j ∪ bag D k,disjoint_union_right.mpr ⟨ds D ij,ds D ki.symm⟩,
    ?_,limit i ki.symm,?_⟩
  · apply eq_univ_of_forall
    intro t
    simp only [mem_union,bag,allocation_bundle,mem_filter,mem_univ,true_and]
    omega
  rw [cu _ _ (ds D jk),zero,add_zero]
  exact limit j jk
end PeakMix
open PeakMix MannaFirst MannaGain

theorem mixed_manna_first_peak_credit {m : ℕ} (v : Fin 3 → Fin m → ℝ)
    (same : MannaCycle.same v) (nn : ¬ ∃ D, ∀ i, 0 ≤ Utility v D i)
    (S : Finset (MannaSplit.Assignment m)) (ne : S.Nonempty)
    (s : ∀ A ∈ S, bad v A) (closed : ¬ opening v S) :
    ∃ (L : Fin 3 → ℝ) (k : Fin 3), bounds v S L ∧ (∀ r, L r < 0) ∧ high v L k ∧
      ∀ D, (∀ r, L r ≤ Utility v D r) → (∀ E, Utility v E k ≤ Utility v D k) →
        ∃ t, v k t = 0 ∧ 0 < v (D t) t := by
  obtain ⟨L,i,j,k,ij,jk,ki,l,x,y,w,neg,peaks⟩ := mixed_manna_first_threshold_obstruction
    v same nn S ne s closed
  obtain ⟨X,H⟩ := clean_witness ij jk ki x
  obtain ⟨Y,G⟩ := clean_witness jk ki ij y
  obtain ⟨W,F⟩ := clean_witness ki ij jk w
  by_contra no
  have split (r t u : Fin 3) (rt : r ≠ t) (tu : t ≠ u) (ur : u ≠ r) :
      Peak (raw (clean v) (optional v)) (fun a => -L a) r t := by
    by_contra miss
    apply no
    refine ⟨L,u,l,neg,peaks u,?_⟩
    intro D a top
    by_contra none
    exact miss (credit_free same rt tu ur a top none)
  exact cycle (clean_signs v) (fun r => neg_pos.mpr (neg r)) H G F
    (split i j k ij jk ki) (split j k i jk ki ij) (split k i j ki ij jk)
