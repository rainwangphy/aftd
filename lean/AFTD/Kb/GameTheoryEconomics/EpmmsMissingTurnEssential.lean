import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsReverseLowItem
import AFTD.Kb.GameTheoryEconomics.EpmmsTakesOfSubset
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoVoterCrossComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsCoverComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitNoOpposite

/-!
# epmms_missing_turn_essential

Topic: fair_division   Node: 2379cab5225a

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

Suppose both voters miss a division outside X into three parts reaching X in a four-slot two-voter obstruction. There is another such obstruction with a common weak order within each of the three regions and between any original good and either split piece. For each voter, removing any original good or replacing it by a good from either split piece strictly cheaper to at least one voter destroys all divisions of the original goods into two approved parts for that voter. Also every original good exceeds the gap from Y to X for both voters, as does every such positive difference against a good of Y.
-/

set_option maxHeartbeats 2200000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B X Y Z : Goods m} {g j : Fin m}

lemma redrawLow (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (ma : missing (u a) X) (mb : missing (u b) X) (p : four A B X Y)
    (aa : takes u a A) (ab : takes u a B) (sub : Z ⊆ B ∪ Y)
    (low : worth (u a) Z ≤ worth (u a) X) : ∃ D E, drawn u a X Z D E := by
  have lim := r.drawLimits hu e (ma.less r hu e).le (mb.less r.swap hu (swapIndex e)).le
    (A:=A) (B:=B) ⟨p,aa,ab⟩
  have lt := E3130.Reverse.noSmallRest hu (swapIndex e) p lim.1.le lim.2.1 sub low
  have f : four A ((B ∪ Y) \ Z) X Z := by
    intro l
    have s : l ∈ Z → l ∈ B ∪ Y := @sub l
    have h := p l
    simp only [mem_sdiff,mem_union] at s ⊢
    grind
  obtain ⟨D,E,d,w,t,k⟩ := upperPair hu e a f lim.1.le lt.le (low.trans lim.1.le)
    (low.trans lt.le)
  exact ⟨_,_,f.replace d w,t,k⟩

lemma swapCost (v : Fin m → ℝ) (gy : g ∉ Y) (jy : j ∈ Y) :
    worth v (Relabel (Equiv.swap g j) Y) = worth v Y + (v g - v j) := by
  have eq : ∀ k ∈ Y.erase j, v (Equiv.swap g j k) = v k := by
    intro k hk
    have kg : k ≠ g := by rintro rfl; exact gy (mem_erase.mp hk).2
    rw [Equiv.swap_apply_of_ne_of_ne kg (mem_erase.mp hk).1]
  simp only [worth,additive_valuation,Relabel,sum_map,Equiv.coe_toEmbedding]
  rw [← add_sum_erase _ _ jy,← add_sum_erase Y v jy,sum_congr rfl eq,Equiv.swap_apply_right]
  ring

lemma redrawSwap (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (ma : missing (u a) X) (mb : missing (u b) X) (gy : g ∉ Y) (jy : j ∈ Y)
    (gx : g ∉ X) (l : worth (u a) Y + (u a g - u a j) ≤ worth (u a) X) :
    ∃ D E, drawn u a X (Relabel (Equiv.swap g j) Y) D E := by
  have low : worth (u a) (Relabel (Equiv.swap g j) Y) ≤ worth (u a) X := by
    rw [swapCost _ gy jy]
    exact l
  have sub {D : Goods m} (gd : g ∈ D) : Relabel (Equiv.swap g j) Y ⊆ D ∪ Y := by
    intro l hl
    obtain ⟨k,ky,rfl⟩ := mem_map.mp hl
    change Equiv.swap g j k ∈ D ∪ Y
    by_cases kj : k = j
    · simp [kj,gd]
    have kg : k ≠ g := by rintro rfl; contradiction
    rw [Equiv.swap_apply_of_ne_of_ne kg kj]
    exact mem_union_right _ ky
  obtain ⟨A,B,p,aa,ab⟩ := r.da
  have z : g ∈ A ∨ g ∈ B := by have := p g; grind
  rcases z with t|t
  · exact redrawLow r hu e ma mb p.ab ab aa (sub t) low
  exact redrawLow r hu e ma mb p aa ab (sub t) low
end E3130.Joint

set_option maxHeartbeats 3000000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B D E P Q R X Y : Goods m} {g j : Fin m}

lemma upMem (z : Fin m) (D : Goods m) :
    z ∈ Relabel (Equiv.swap g j) D ↔ Equiv.swap g j z ∈ D := by
  simp only [Relabel,mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨k,w,rfl⟩
    simpa using w
  intro w
  exact ⟨_,w,Equiv.swap_apply_self _ _ _⟩

lemma upFour (p : four P Q R (Relabel (Equiv.swap g j) Y)) :
    four (Relabel (Equiv.swap g j) P) (Relabel (Equiv.swap g j) Q)
      (Relabel (Equiv.swap g j) R) Y := by
  intro z
  have h := p (Equiv.swap g j z)
  simp only [upMem,Equiv.swap_apply_self] at h ⊢
  exact h

lemma upTake (hu : ∀ k t, 0 ≤ u k t) (ag : u a j ≤ u a g)
    (ng : g ∉ D) (ad : takes u a D) : takes u a (Relabel (Equiv.swap g j) D) := by
  rw [Equiv.swap_comm g j]
  exact restoreSwap hu ((unchanged ag).mpr ad) (fun h => (ng h).elim)

lemma upCover (hu : ∀ k t, 0 ≤ u k t) (no : noCover u a b Y)
    (jy : j ∈ Y) (ag : u a j ≤ u a g) (bg : u b j ≤ u b g) :
    noCover u a b (Relabel (Equiv.swap g j) Y) := by
  have gy : g ∈ Relabel (Equiv.swap g j) Y := (upMem _ _).mpr (by simpa using jy)
  have pull {D} (l : leavePair u a b (Relabel (Equiv.swap g j) Y) D) :
      leavePair u a b Y (Relabel (Equiv.swap g j) D) := by
    obtain ⟨L,M,p,al,bm⟩ := l
    exact ⟨_,_,upFour p,upTake hu ag (disjoint_right.mp p.cd.bc.dj gy) al,
      upTake hu bg (disjoint_right.mp p.ab.cd.bc.dj gy) bm⟩
  intro P Q R p lp lq lr
  exact no _ _ _ (upFour p) (pull lp) (pull lq) (pull lr)

lemma upCut (r : Test u a b X Y) (hu : ∀ k t, 0 ≤ u k t)
    (jy : j ∈ Y) (gx : g ∉ X) (ag : u a j ≤ u a g) (bg : u b j ≤ u b g)
    (p : four A B X (Relabel (Equiv.swap g j) Y)) (aa : takes u a A) (bb : takes u b B) :
    ¬double u a (A ∪ X) := by
  obtain ⟨_,_,t,_⟩ := r.da
  have jx := disjoint_right.mp t.bc.ab.cd.bc.dj jy
  have gy : g ∈ Relabel (Equiv.swap g j) Y := (upMem _ _).mpr (by simpa using jy)
  have ga := disjoint_right.mp p.cd.bc.dj gy
  have gb := disjoint_right.mp p.ab.cd.bc.dj gy
  have eq := sameSet (g:=g) (h:=j) (A:=X) (by simp [gx,jx])
  have q := upFour p
  rw [eq] at q
  rintro ⟨L,M,d,w,al,am⟩
  have z : g ∉ L ∪ M := by rw [w]; simp [ga,gx]
  apply (r.ca _ _ q (upTake hu ag ga aa) (upTake hu bg gb bb)).1
  refine ⟨_,_,(disjoint_map _).mpr d,?_,upTake hu ag (fun h => z (mem_union_left _ h)) al,
    upTake hu ag (fun h => z (mem_union_right _ h)) am⟩
  have k := congrArg (Relabel (Equiv.swap g j)) w
  simp only [Relabel,map_union] at k
  rw [k]
  exact congrArg (fun Z => Relabel (Equiv.swap g j) A ∪ Z) eq

lemma upReject (r : Test u a b X Y) (hu : ∀ k t, 0 ≤ u k t)
    (e : indexed a b c i) (jy : j ∈ Y) (gx : g ∉ X)
    (d : drawn u a X (Relabel (Equiv.swap g j) Y) A B) :
    ¬takes u b (Relabel (Equiv.swap g j) Y) := by
  intro by'
  obtain ⟨_,_,t,_⟩ := r.da
  have jx := disjoint_right.mp t.bc.ab.cd.bc.dj jy
  have gy : g ∈ Relabel (Equiv.swap g j) Y := (upMem _ _).mpr (by simpa using jy)
  have f := upFour d.1
  rw [sameSet (g:=g) (h:=j) (A:=X) (by simp [gx,jx])] at f
  have h := r.mx.1 _ _ _ d.1.cd d.2.1 d.2.2 by'
  by_cases ja : j ∈ A
  · have jb := disjoint_left.mp d.1.dj ja
    have gb := disjoint_right.mp d.1.ab.cd.bc.dj gy
    rw [sameSet (g:=g) (h:=j) (A:=B) (by simp [gb,jb])] at f
    exact (h.flip.low hu e).not_ge (r.high hu e f.ab d.2.2).le
  have ga := disjoint_right.mp d.1.cd.bc.dj gy
  rw [sameSet (g:=g) (h:=j) (A:=A) (by simp [ga,ja])] at f
  exact (h.low hu e).not_ge (r.high hu e f d.2.1).le

lemma testUp (r : Test u a b X Y) (hu : ∀ k t, 0 ≤ u k t)
    (e : indexed a b c i) (_gy : g ∉ Y) (jy : j ∈ Y) (gx : g ∉ X)
    (ag : u a j ≤ u a g) (bg : u b j ≤ u b g)
    (hi : ∃ A B, drawn u a X (Relabel (Equiv.swap g j) Y) A B) :
    Test u a b X (Relabel (Equiv.swap g j) Y) := by
  obtain ⟨A,B,d⟩ := hi
  have by' := upReject r hu e jy gx d
  have ay' : ¬takes u a (Relabel (Equiv.swap g j) Y) := by
    intro t
    rcases choose4 hu e b d.1 r.bx by' with ba|bb
    · have v := r.mx.1 _ _ _ d.1.cd.ab.bc d.2.2 t ba
      exact upCut r.swap hu jy gx bg ag d.1 ba d.2.2 (v.recover hu e)
    have v := r.mx.1 _ _ _ d.1.cd.bc d.2.1 t bb
    exact upCut r.swap hu jy gx bg ag d.1.ab bb d.2.1 (v.recover hu e)
  apply makeTest hu e r.ax ay' r.bx by' r.mx.2.2 (upCover hu r.my.2.2 jy ag bg) ⟨A,B,d⟩
  intro D E p ad be
  exact ⟨upCut r hu jy gx ag bg p ad be,
    fun q => upCut r.swap hu jy gx bg ag p.ab be ad (otherDouble hu e r.mx.1 p.cd be q)⟩
end E3130.Joint

set_option maxHeartbeats 2800000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B X Y : Goods m} {g : Fin m}

lemma returnItem (gy : g ∉ Y) (p : four A B X (insert g Y)) :
    four (insert g A) B X Y := by
  intro j
  have k := p j
  by_cases z : j = g
  · subst j
    simp only [mem_insert_self,if_true] at k
    simp only [mem_insert_self,if_true,if_neg gy]
    omega
  simpa [mem_insert,z] using k

lemma retainCover (hu : ∀ k j, 0 ≤ u k j) (gy : g ∉ Y)
    (no : noCover u a b Y) : noCover u a b (insert g Y) := by
  intro P Q R p lp lq lr
  have keep {D} (l : leavePair u a b (insert g Y) D) : leavePair u a b Y D := by
    obtain ⟨L,M,t,al,bm⟩ := l
    exact ⟨_,_,returnItem gy t,epmms_takes_of_subset u hu a L _ (subset_insert _ _) al,bm⟩
  refine no _ _ _ (returnItem gy p) ?_ (keep lq) (keep lr)
  obtain ⟨L,M,t,al,bm⟩ := lp
  exact ⟨_,_,(returnItem gy t.bc.ab).ab.bc,al,bm⟩

lemma Test.deleteRedrawn (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (gy : g ∉ Y)
    (da : ∃ D E, drawn u a X (insert g Y) D E) : Test u a b X (insert g Y) := by
  have noB {D E} (p : four D E X (insert g Y)) (ad : takes u a D) (be : takes u b E) :
      ¬ double u b (E ∪ X) := by
    have aD := epmms_takes_of_subset u hu a D (insert g D) (subset_insert _ _) ad
    exact (r.cb _ _ (returnItem gy p).ab be aD).1
  have by' : ¬takes u b (insert g Y) := by
    intro take
    obtain ⟨D,E,p,ad,ae⟩ := da
    have hard := r.mx.1 D E (insert g Y) p.cd ad ae take
    exact (hard.low hu e).not_ge (r.high hu e (returnItem gy p.ab).ab ad).le
  have ay' : ¬takes u a (insert g Y) := by
    intro ay
    obtain ⟨D,E,p,ad,ae⟩ := da
    rcases choose4 hu e b p.cd by' r.bx with bd|be
    · have hard := r.mx.1 _ _ _ p.cd.ab.bc ae ay bd
      exact noB p.ab ae bd (hard.recover hu e)
    have hard := r.mx.1 _ _ _ p.cd.bc ad ay be
    exact noB p ad be (hard.recover hu e)
  apply makeTest hu e r.ax ay' r.bx by' r.mx.2.2 (retainCover hu gy r.my.2.2) da
  intro D E p ad be
  have bE := epmms_takes_of_subset u hu b E (insert g E) (subset_insert _ _) be
  exact ⟨(r.ca _ _ (returnItem gy p.ab).ab ad bE).1,
    fun cut => noB p ad be (otherDouble hu e r.mx.1 p.cd be cut)⟩

lemma Test.delete (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (ma : missing (u a) X) (mb : missing (u b) X)
    (gx : g ∉ X) (gy : g ∉ Y) (sm : u a g + worth (u a) Y ≤ worth (u a) X) :
    Test u a b X (insert g Y) := by
  have ya : worth (u a) (insert g Y) ≤ worth (u a) X := by
    rw [show worth (u a) (insert g Y) = u a g + worth (u a) Y from sum_insert gy]
    exact sm
  apply r.deleteRedrawn hu e gy
  obtain ⟨A,B,p,aa,ab⟩ := r.da
  have h : g ∈ A ∨ g ∈ B := by have := p g; grind
  rcases h with ga|gb
  · exact redrawLow r hu e ma mb p.ab ab aa
      (insert_subset (mem_union_left _ ga) subset_union_right) ya
  exact redrawLow r hu e ma mb p aa ab
    (insert_subset (mem_union_left _ gb) subset_union_right) ya

end E3130.Joint

set_option maxHeartbeats 2600000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u v : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B D E X Y : Goods m} {g j : Fin m}

noncomputable def piece (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X : Goods m) : ℝ :=
  worth (u a) X + worth (u b) X + (X.card : ℝ)

def bestPair (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X Y : Goods m) : Prop :=
  ∀ D E, Test u a b D E → missing (u a) D → missing (u b) D →
    piece u a b D + piece u a b E ≤ piece u a b X + piece u a b Y

lemma bestPair.swap (mx : bestPair u a b X Y) : bestPair u b a X Y := by
  intro D E r ma mb
  simpa only [piece,add_comm (worth (u a) _) (worth (u b) _)] using mx D E r.swap mb ma

lemma selectPair (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (s : Test u a b X Y) (ma : missing (u a) X) (mb : missing (u b) X) :
    ∃ (v : Fin 4 → Fin m → ℝ) (D E : Goods m), (∀ k j, 0 ≤ v k j) ∧
      Test v a b D E ∧ missing (v a) D ∧ missing (v b) D ∧ sortedIn v D E ∧
      togetherOrder v a b D E ∧ bestPair v a b D E := by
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
  obtain ⟨⟨w,D,E⟩,vp,mx⟩ := exists_max_image plays
    (fun z => piece z.1 a b z.2.1 + piece z.1 a b z.2.2) ⟨_,base⟩
  obtain ⟨inV,live,qa,qb⟩ := (bel w D E).mp vp
  have good : ∀ k j, 0 ≤ w k j := by
    intro k j
    obtain ⟨l,_,eq⟩ := mem_image.mp (inV k j)
    rw [← eq]
    exact hu _ _
  obtain ⟨v,nn,r,l,k,sort,cmp,old,pr⟩ := arrangeBoth good e live qa qb
  refine ⟨v,D,E,nn,r,l,k,sort,cmp,?_⟩
  intro M N q f h
  have inside : ∀ t j, v t j ∈ alphabet t := by
    intro t j
    obtain ⟨p,eq⟩ := old t j
    rw [← eq]
    exact inV _ _
  have bound := mx _ ((bel v M N).mpr ⟨inside,q,f,h⟩)
  apply le_trans bound
  change piece w a b D + piece w a b E ≤ piece v a b D + piece v a b E
  unfold piece
  exact add_le_add (add_le_add (add_le_add (pr a).1 (pr b).1) le_rfl)
    (add_le_add (add_le_add (pr a).2 (pr b).2) le_rfl)

lemma missing.increase (ma : missing (u a) X) (gx : g ∉ X) (jx : j ∈ X)
    (ag : u a j ≤ u a g) : missing (u a) (Relabel (Equiv.swap g j) X) := by
  rintro ⟨P,Q,R,p,l,k,t⟩
  have gm := (upMem (g:=g) (j:=j) g X).mpr (by simpa using jx)
  have rise : worth (u a) X ≤ worth (u a) (Relabel (Equiv.swap g j) X) := by
    rw [swapCost _ gx jx]
    linarith only [ag]
  have high {D} (gd : g ∉ D) (d : worth (u a) (Relabel (Equiv.swap g j) X) ≤ worth (u a) D) :
      worth (u a) X ≤ worth (u a) (Relabel (Equiv.swap g j) D) := by
    apply (rise.trans d).trans
    by_cases jd : j ∈ D
    · rw [swapCost _ gd jd]
      linarith only [ag]
    rw [sameSet (by simp [gd,jd])]
  exact ma ⟨_,_,_,upFour p,high (disjoint_right.mp p.cd.bc.dj gm) l,
    high (disjoint_right.mp p.ab.cd.bc.dj gm) k,high (disjoint_right.mp p.bc.ab.cd.bc.dj gm) t⟩

end E3130.Joint

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B D E X Y : Goods m} {g j : Fin m}

def essential (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X Y : Goods m) :=
  ∀ g ∉ X ∪ Y,
    (worth (u a) X < worth (u a) Y + u a g) ∧
    (¬ ∃ D E, drawn u a X (insert g Y) D E) ∧
    (∀ j ∈ Y, u a j < u a g ∨ u b j < u b g →
      worth (u a) X < worth (u a) Y + (u a g - u a j) ∧
      ¬ ∃ D E, drawn u a X (Relabel (Equiv.swap g j) Y) D E) ∧
    (∀ j ∈ X, u a j < u a g ∨ u b j < u b g →
      ¬ ∃ D E, drawn u a Y (Relabel (Equiv.swap g j) X) D E)

lemma piece_better (gy : g ∉ Y) (jy : j ∈ Y)
    (ag : u a j ≤ u a g) (bg : u b j ≤ u b g) (lt : u a j < u a g ∨ u b j < u b g) :
    piece u a b Y < piece u a b (Relabel (Equiv.swap g j) Y) := by
  have hc : (Relabel (Equiv.swap g j) Y).card = Y.card := card_map _
  unfold piece
  rw [hc,swapCost _ gy jy,swapCost _ gy jy]
  rcases lt with t|t <;> linarith only [ag,bg,t]

lemma essential_of_max (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (r : Test u a b X Y) (ma : missing (u a) X) (mb : missing (u b) X)
    (ord : togetherOrder u a b X Y) (mx : bestPair u a b X Y) :
    essential u a b X Y := by
  intro g ng
  have gx : g ∉ X := fun k => ng (mem_union_left _ k)
  have gy : g ∉ Y := fun k => ng (mem_union_right _ k)
  have out : ¬Test u a b X (insert g Y) := by
    intro f
    have h := le_of_add_le_add_left (mx _ _ f ma mb)
    unfold piece at h
    have upd (k) : worth (u k) (insert g Y) = u k g + worth (u k) Y := sum_insert gy
    rw [upd,upd,card_insert_of_notMem gy,Nat.cast_add,Nat.cast_one] at h
    linarith only [h,hu a g,hu b g]
  have le {j} (mem : j ∈ X ∪ Y) (lt : u a j < u a g ∨ u b j < u b g) :
      u a j ≤ u a g ∧ u b j ≤ u b g := by
    rcases ord g ng j mem with ⟨ka,kb⟩|k
    · exact False.elim (lt.elim (not_lt_of_ge ka) (not_lt_of_ge kb))
    exact k
  refine ⟨?_,fun d => out (r.deleteRedrawn hu e gy d),?_,?_⟩
  · exact lt_of_not_ge (fun h => out (r.delete hu e ma mb gx gy (by linarith only [h])))
  · intro j jy lt
    obtain ⟨ag,bg⟩ := le (mem_union_right _ jy) lt
    have no : ¬ ∃ D E, drawn u a X (Relabel (Equiv.swap g j) Y) D E := by
      intro draw
      have q := testUp r hu e gy jy gx ag bg draw
      exact (piece_better gy jy ag bg lt).not_ge (le_of_add_le_add_left (mx _ _ q ma mb))
    exact ⟨lt_of_not_ge (fun h => no (redrawSwap r hu e ma mb gy jy gx h)),no⟩
  intro j jx lt draw
  obtain ⟨ag,bg⟩ := le (mem_union_left _ jx) lt
  have q := testUp r.turn hu e gx jx gy ag bg draw
  exact (piece_better gx jx ag bg lt).not_ge (le_of_add_le_add_right
    (mx _ _ q.turn (ma.increase gx jx ag) (mb.increase gx jx bg)))

end E3130.Joint
open E3130.Joint

theorem epmms_missing_turn_essential {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : E3130.Obstacle.prices u a b X Y) (ba : E3130.Obstacle.prices u b a X Y)
    (mx : mutualAt u a b X) (my : mutualAt u a b Y)
    (ma : missing (u a) X) (mb : missing (u b) X) :
    ∃ (v : Fin 4 → Fin m → ℝ) (U V : Goods m), (∀ k j, 0 ≤ v k j) ∧ sortedIn v U V ∧
      togetherOrder v a b U V ∧ trapped v a U V ∧ trapped v b U V ∧
      E3130.Obstacle.prices v a b U V ∧ E3130.Obstacle.prices v b a U V ∧
      mutualAt v a b U ∧ mutualAt v a b V ∧ missing (v a) U ∧ missing (v b) U ∧
      essential v a b U V ∧ essential v b a U V := by
  obtain ⟨v,U,V,nn,r,l,k,s,t,peak⟩ :=
    selectPair hu e (beginTest hu e ta tb ab ba mx my) ma mb
  have y := (l.less r nn e).le
  have z := (k.less r.swap nn (swapIndex e)).le
  have sw : togetherOrder v b a U V := fun g ng j hj => (t g ng j hj).imp And.symm And.symm
  exact ⟨v,U,V,nn,s,t,r.trap nn e y z,r.swap.trap nn (swapIndex e) z y,
    r.price nn e y z,r.swap.price nn (swapIndex e) z y,r.mx,r.my,l,k,
    essential_of_max nn e r l k t peak,essential_of_max nn (swapIndex e) r.swap k l sw peak.swap⟩
