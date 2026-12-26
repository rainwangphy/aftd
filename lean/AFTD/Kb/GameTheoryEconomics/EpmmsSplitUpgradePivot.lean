import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnEssential
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsCoverComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoVoterCrossComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsCommonThresholdTrace
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing

/-!
# epmms_split_upgrade_pivot

Topic: fair_division   Node: 2752ae3ca2aa

Provenance: helper lemma. OP-3130, IN-2742. Step in the paired turn route in state/campaigns/exact_epmms_all_additive_goods.md. AFTD experiments 79306–79456. Compare arXiv:2612.06515 Section 6 on pairwise acceptance and arXiv:2612.28336 on the four-agent case.

In a simultaneous failure maximizing the combined price of X among tied feasible profiles, interchange the prices of a dearer Y item and a cheaper X item for the second voter. Some formerly rejected bundle D outside Y containing that X item is now approved. Before the change D could be left over after serving both voters. It belongs to a partition with a first-voter approval and a nonremovable part approved by at least one voter.
-/

set_option maxHeartbeats 2600000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {X Y : Goods m}

def bestX (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X Y : Goods m) : Prop :=
  ∀ v : Fin 4 → Fin m → ℝ, (∀ k j, ∃ i, u k i = v k j) →
    Test v a b X Y → missing (v a) X → missing (v b) X →
    piece v a b X + piece v a b Y = piece u a b X + piece u a b Y →
    piece v a b X ≤ piece u a b X

lemma bestX.swap (mx : bestX u a b X Y) : bestX u b a X Y := by
  intro v old r mb ma eq
  have comm (w : Fin 4 → Fin m → ℝ) (D : Goods m) : piece w b a D = piece w a b D := by
    unfold piece
    rw [add_comm (worth (w b) D) (worth (w a) D)]
  simp only [comm] at eq ⊢
  exact mx v old r.swap ma mb eq

lemma selectPeak (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (s : Test u a b X Y) (ma : missing (u a) X) (mb : missing (u b) X) :
    ∃ (v : Fin 4 → Fin m → ℝ) (D E : Goods m), (∀ k j, 0 ≤ v k j) ∧
      Test v a b D E ∧ missing (v a) D ∧ missing (v b) D ∧ sortedIn v D E ∧
      togetherOrder v a b D E ∧ bestPair v a b D E ∧ bestX v a b D E := by
  classical
  let alphabet := fun k => (univ : Goods m).image (u k)
  let pool := Fintype.piFinset fun k => Fintype.piFinset fun _ : Fin m => alphabet k
  let plays := (pool ×ˢ (univ ×ˢ univ : Finset (Goods m × Goods m))).filter
    (fun z => Test z.1 a b z.2.1 z.2.2 ∧ missing (z.1 a) z.2.1 ∧ missing (z.1 b) z.2.1)
  have bel (w : Fin 4 → Fin m → ℝ) (D E : Goods m) :
      (w,D,E) ∈ plays ↔ (∀ k l, w k l ∈ alphabet k) ∧ Test w a b D E ∧
        missing (w a) D ∧ missing (w b) D := by
    simp only [plays,pool,mem_filter,mem_product,mem_univ,and_true,true_and,Fintype.mem_piFinset]
  have base : (u,X,Y) ∈ plays := (bel u X Y).mpr ⟨fun _ l =>
    mem_image_of_mem _ (mem_univ l),s,ma,mb⟩
  let score := fun z : (Fin 4 → Fin m → ℝ) × Goods m × Goods m =>
    piece z.1 a b z.2.1 + piece z.1 a b z.2.2
  obtain ⟨z,hz,mx⟩ := exists_max_image plays score ⟨_,base⟩
  let peaks := plays.filter (fun y => score y = score z)
  have top : z ∈ peaks := mem_filter.mpr ⟨hz,rfl⟩
  obtain ⟨⟨w,D,E⟩,hp,high⟩ := exists_max_image peaks (fun y => piece y.1 a b y.2.1) ⟨_,top⟩
  obtain ⟨vp,sumEq⟩ := mem_filter.mp hp
  obtain ⟨inV,live,qa,qb⟩ := (bel w D E).mp vp
  have good : ∀ k j, 0 ≤ w k j := by
    intro k j
    obtain ⟨l,_,eq⟩ := mem_image.mp (inV k j)
    rw [← eq]
    exact hu _ _
  obtain ⟨v,nn,r,l,k,sort,cmp,old,pr⟩ := arrangeBoth good e live qa qb
  have inside : ∀ t j, v t j ∈ alphabet t := by
    intro t j
    obtain ⟨p,eq⟩ := old t j
    rw [← eq]
    exact inV _ _
  have rise : piece w a b D ≤ piece v a b D := by
    unfold piece
    exact add_le_add (add_le_add (pr a).1 (pr b).1) le_rfl
  have riseE : piece w a b E ≤ piece v a b E := by
    unfold piece
    exact add_le_add (add_le_add (pr a).2 (pr b).2) le_rfl
  have tied : score (v,D,E) = score z := by
    apply le_antisymm (mx _ ((bel v D E).mpr ⟨inside,r,l,k⟩))
    exact sumEq.symm.trans_le (add_le_add rise riseE)
  refine ⟨v,D,E,nn,r,l,k,sort,cmp,?_,?_⟩
  · intro M N q f h
    exact (mx _ ((bel v M N).mpr ⟨inside,q,f,h⟩)).trans_eq tied.symm
  intro x prev q f h eq
  have inX : ∀ t j, x t j ∈ alphabet t := by
    intro t j
    obtain ⟨p,ep⟩ := prev t j
    rw [← ep]
    exact inside _ _
  have px : (x,D,E) ∈ peaks :=
    mem_filter.mpr ⟨(bel x D E).mpr ⟨inX,q,f,h⟩,eq.trans tied⟩
  exact (high _ px).trans rise

end E3130.Joint

open E3130 E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint

lemma bothFixed {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b : Fin 4} {Y R : Goods m}
    (no : noCover u a b Y) (ar : takes u a R) (br : takes u b R) :
    ¬ leavePair u a b Y R := by
  intro lr
  obtain ⟨P,Q,p,ap,bq⟩ := lr
  exact no P Q R p ⟨R,Q,p.ab.bc.ab,ar,bq⟩ ⟨P,R,p.bc,ap,br⟩ ⟨P,Q,p,ap,bq⟩

lemma pivotPick {m : ℕ} {u v : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {X Y : Goods m}
    (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i) (r : Test u a b X Y)
    (fresh : ¬ noCover v a b Y) :
    ∃ R, leavePair v a b Y R ∧ ¬ leavePair u a b Y R ∧
      (takes u a R ∨ takes u b R) := by
  by_contra none
  apply fresh
  intro P Q R p lp lq lr
  have old {A B C : Goods m} (q : four A B C Y)
      (la : leavePair v a b Y A) (lb : leavePair v a b Y B) (lc : leavePair v a b Y C) :
      leavePair u a b Y C := by
    by_contra nc
    have ac : ¬ takes u a C := fun t => none ⟨C,lc,nc,.inl t⟩
    have bc : ¬ takes u b C := fun t => none ⟨C,lc,nc,.inr t⟩
    rcases choose4 hu e a q ac r.ay with aa|ab <;>
      rcases choose4 hu e b q bc r.byy with ba|bb
    · exact none ⟨A,la,bothFixed r.my.2.2 aa ba,.inl aa⟩
    · exact nc ⟨A,B,q,aa,bb⟩
    · exact nc ⟨B,A,q.ab,ab,ba⟩
    exact none ⟨B,lb,bothFixed r.my.2.2 ab bb,.inl ab⟩
  exact r.my.2.2 P Q R p (old p.ab.bc lq lr lp) (old p.bc lp lr lq) (old p lp lq lr)

end E3130.Joint

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u v : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B D E X Y : Goods m} {g h : Fin m}

noncomputable def liftOne (u : Fin 4 → Fin m → ℝ) (b : Fin 4) (g h : Fin m) :=
  fun k => if k = b then comparePair u g h k else u k

lemma lift_nn (hu : ∀ k j, 0 ≤ u k j) : ∀ k j, 0 ≤ liftOne u b g h k j := by
  intro k j
  unfold liftOne comparePair
  split_ifs <;> apply hu

lemma lift_other (e : indexed a b c i) :
    takes (liftOne u b g h) a A ↔ takes u a A := by
  simp [takes,liftOne,e.1]

lemma lift_self : takes (liftOne u b g h) b A ↔ takes (comparePair u g h) b A := by
  simp [takes,liftOne]

lemma lift_back (hu : ∀ k j, 0 ≤ u k j) (ha : h ∉ A)
    (s : takes (liftOne u b g h) b A) : takes u b A :=
  restore hu (lift_self.mp s) (fun l => (ha l).elim)

lemma lift_test (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i) (r : Test u a b X Y)
    (hx : h ∈ X) (gy : g ∈ Y) (lt : u b h < u b g)
    (ny : noCover (liftOne u b g h) a b Y) : Test (liftOne u b g h) a b X Y := by
  let v := liftOne u b g h
  have nn : ∀ k j, 0 ≤ v k j := lift_nn hu
  obtain ⟨A,B,p,aa,ab⟩ := r.da
  have hy := disjoint_left.mp p.bc.ab.cd.bc.dj hx
  have va : takes v a A := (lift_other e).mpr aa
  have vb : takes v a B := (lift_other e).mpr ab
  have byy : ¬takes v b Y := fun z => r.byy (lift_back hu hy z)
  have bx : ¬takes v b X := by
    intro w
    have hard := demand ny byy A B X p va vb w
    have same {D E} (q : four D E X Y) (d : takes u b D) : takes v b D := by
      have eq := sameSet (g:=g) (h:=h) (A:=D)
        (by simp [disjoint_right.mp q.bc.dj hx,disjoint_right.mp q.cd.bc.dj gy])
      rw [← eq]
      apply move _ nn d <;> simp [v,liftOne,comparePair,lt.not_ge]
    rcases choose4 hu e b p r.bx r.byy with ba|bb
    · exact hard.2.1 (same p ba)
    exact hard.2.2.1 (same p.ab bb)
  have nx : noCover v a b X := by
    have pull {R} (l : leavePair v a b X R) : leavePair u a b X R := by
      obtain ⟨P,Q,t,ap,bq⟩ := l
      exact ⟨_,_,t,(lift_other e).mp ap,lift_back hu (disjoint_right.mp t.ab.cd.bc.dj hx) bq⟩
    exact fun P Q R t l k w => r.mx.2.2 _ _ _ t (pull l) (pull k) (pull w)
  apply makeTest nn e (fun t => r.ax ((lift_other e).mp t)) (fun t => r.ay ((lift_other e).mp t))
    bx byy nx ny ⟨A,B,p,va,vb⟩
  intro D E t ad be
  have cut := r.ca D E t ((lift_other e).mp ad) (lift_back hu (disjoint_right.mp t.ab.bc.dj hx) be)
  have pull {Z} (s : double v a Z) : double u a Z := by
    obtain ⟨L,M,d,k,l,w⟩ := s
    exact ⟨L,M,d,k,(lift_other e).mp l,(lift_other e).mp w⟩
  exact ⟨fun z => cut.1 (pull z),fun z => cut.2 (pull z)⟩

end E3130.Joint

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {X Y : Goods m} {g h : Fin m}

lemma lift_fresh (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i) (r : Test u a b X Y)
    (ma : missing (u a) X) (mb : missing (u b) X) (mx : bestX u a b X Y)
    (hx : h ∈ X) (gy : g ∈ Y) (lt : u b h < u b g) :
    ¬ noCover (liftOne u b g h) a b Y := by
  intro ny
  obtain ⟨_,_,p,_⟩ := r.da
  have gx := disjoint_right.mp p.bc.ab.cd.bc.dj gy
  have hy := disjoint_left.mp p.bc.ab.cd.bc.dj hx
  let v := liftOne u b g h
  have same : v a = u a := by simp [v,liftOne,e.1]
  have prev (k j) : ∃ z, u k z = v k j := by
    by_cases l : k = b
    · exact ⟨Equiv.swap g h j,by simp [v,liftOne,l,comparePair,lt.not_ge]⟩
    exact ⟨j,by simp [v,liftOne,l]⟩
  have l : missing (v a) X := by rwa [same]
  have k : missing (v b) X := by
    simpa only [v,liftOne,if_true] using mb.step (g:=g) (h:=h) (fun z => (gx z).elim)
  have sw (D) : worth (v b) D = worth (u b) (Relabel (Equiv.swap g h) D) := by
    simp [worth,additive_valuation,v,Relabel,sum_map,liftOne,comparePair,lt.not_ge]
  have x : piece v a b X = piece u a b X + (u b g - u b h) := by
    unfold piece
    rw [same,sw,swapCost _ gx hx]
    ring
  have y : piece v a b Y = piece u a b Y + (u b h - u b g) := by
    unfold piece
    rw [same,sw,Equiv.swap_comm g h,swapCost _ hy gy]
    ring
  have bound := mx v prev (lift_test hu e r hx gy lt ny) l k (by rw [x,y]; ring)
  exact (lt_add_of_pos_right _ (sub_pos.mpr lt)).not_ge (x.symm.trans_le bound)

def pivots (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X Y : Goods m) :=
  ∀ h ∈ X, ∀ g ∈ Y, u b h < u b g →
    ∃ C D R, four C D R Y ∧ h ∈ D ∧ takes u a C ∧ ¬takes u b D ∧
      takes u b (Relabel (Equiv.swap g h) D) ∧ leavePair u a b Y D ∧
      ¬leavePair u a b Y R ∧ (takes u a R ∨ takes u b R)

lemma pivot_of_peak (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i) (r : Test u a b X Y)
    (ma : missing (u a) X) (mb : missing (u b) X) (mx : bestX u a b X Y) :
    pivots u a b X Y := by
  intro h hx g gy lt
  obtain ⟨R,⟨C,D,p,ac,bd⟩,nr,k⟩ := pivotPick hu e r (lift_fresh hu e r ma mb mx hx gy lt)
  have tc := (lift_other e).mp ac
  have nd : ¬ takes u b D := fun z => nr ⟨C,D,p,tc,z⟩
  have hd : h ∈ D := by by_contra no; exact nd (lift_back hu no bd)
  have sd := restoreSwap hu (lift_self.mp bd) (fun _ => .inr lt.le)
  refine ⟨C,D,R,p,hd,tc,nd,sd,?_,nr,k⟩
  rcases k with ta|tb
  · rcases choose4 hu e b p.bc nd r.byy with bc|br
    · exact ⟨_,_,p.bc.ab,ta,bc⟩
    exact ⟨_,_,p.bc,tc,br⟩
  exact ⟨_,_,p.bc,tc,tb⟩

end E3130.Joint
open E3130.Joint

theorem epmms_split_upgrade_pivot {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (r : E3130.Joint.Test u a b X Y) (ma : missing (u a) X)
    (mb : missing (u b) X) (mx : bestX u a b X Y) :
    pivots u a b X Y := by
  exact pivot_of_peak hu e r ma mb mx
