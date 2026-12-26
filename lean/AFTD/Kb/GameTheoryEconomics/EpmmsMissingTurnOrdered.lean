import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoVoterCrossComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsCoverComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# epmms_missing_turn_ordered

Topic: fair_division   Node: adbe9dc4fc38

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

In a four-slot two-voter obstruction with traps, reciprocal prices and mutual conditions, suppose neither voter can divide the complement of X into three parts all reaching X in her own prices. There exists a profile with all the same conditions on the same two pieces and indices, sorted inside each region, in which each comparison between a good outside both pieces and a good inside either piece has a common weak order for the two voters.
-/

set_option maxHeartbeats 2800000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u v : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B D E X Y : Goods m} {g h : Fin m}

lemma pullCut (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (t : grouped X Y g h) (p : four A B X Y)
    (aa : takes (comparePair u g h) a A) (bb : takes (comparePair u g h) b B) :
    ¬double (comparePair u g h) a (A ∪ X) := by
  rintro ⟨P,Q,d,w,ap,aq⟩
  have q := p.bc.replace d w
  have stay (l : h ∈ A ∪ X → u a g ≤ u a h) (k : h ∈ B → u b g ≤ u b h) :
      False := by
    apply (r.ca A B p (restore hu aa (fun z => .inr (l (mem_union_left _ z))))
      (restore hu bb (fun z => .inr (k z)))).1
    rw [← w] at l
    exact ⟨_,_,d,w,restore hu ap (fun z => .inr (l (mem_union_left _ z))),
      restore hu aq (fun z => .inr (l (mem_union_right _ z)))⟩
  have flipAll (l : h ∈ A ∪ X → u a h ≤ u a g) (k : h ∈ B → u b h ≤ u b g) :
      False := by
    have ps := fourSwap t.2 p
    rw [sameSet t.1] at ps
    apply (r.ca _ _ ps (restoreSwap hu aa (fun z => .inr (l (mem_union_left _ z))))
      (restoreSwap hu bb (fun z => .inr (k z)))).1
    rw [← w] at l
    refine ⟨_,_,(disjoint_map _).mpr d,?_,
      restoreSwap hu ap (fun z => .inr (l (mem_union_left _ z))),
      restoreSwap hu aq (fun z => .inr (l (mem_union_right _ z)))⟩
    have eq := congrArg (Relabel (Equiv.swap g h)) w
    simp only [Relabel,map_union] at eq
    rw [eq]
    exact congrArg (fun T => Relabel (Equiv.swap g h) A ∪ T) (sameSet t.1)
  have dj := disjoint_union_left.mpr ⟨p.dj,p.ab.bc.dj.symm⟩
  by_cases z : h ∈ B
  · have nh := disjoint_right.mp dj z
    rcases le_total (u b g) (u b h) with l|l
    · exact stay (fun t => (nh t).elim) (fun _ => l)
    exact flipAll (fun t => (nh t).elim) (fun _ => l)
  rcases le_total (u a g) (u a h) with l|l
  · exact stay (fun _ => l) (fun t => (z t).elim)
  exact flipAll (fun _ => l) (fun t => (z t).elim)

lemma innerStep (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (t : grouped X Y g h) : Test (comparePair u g h) a b X Y := by
  have nn (k j) : 0 ≤ comparePair u g h k j := by unfold comparePair; split <;> apply hu
  obtain ⟨A,B,d⟩ := r.da
  exact makeTest nn e (fun z => r.ax (restore hu z (fun k => .inl (t.1.mpr k))))
    (fun z => r.ay (restore hu z (fun k => .inl (t.2.mpr k))))
    (fun z => r.bx (restore hu z (fun k => .inl (t.1.mpr k))))
    (fun z => r.byy (restore hu z (fun k => .inl (t.2.mpr k))))
    (safeCover hu r.mx.2.2 t.1.mp) (safeCover hu r.my.2.2 t.2.mp)
    (pivot hu t d) (fun D E p ad be => ⟨pullCut r hu t p ad be,
      pullCut r.turn hu ⟨t.2,t.1⟩ p.cd ad be⟩)

def missing (v : Fin m → ℝ) (X : Goods m) :=
  ¬ ∃ P Q R, four P Q R X ∧ worth v X ≤ worth v P ∧
    worth v X ≤ worth v Q ∧ worth v X ≤ worth v R

lemma missing.less (mm : missing (u a) X) (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) : worth (u a) Y < worth (u a) X := by
  obtain ⟨A,B,f,k,l⟩ := r.db
  exact lt_of_not_ge (fun z => mm ⟨A,B,Y,f.cd,(r.swap.high hu (swapIndex e) f k).le,
    (r.swap.high hu (swapIndex e) f.ab l).le,z⟩)

lemma compareWorth (a : Fin 4) (s : g ∈ X → h ∈ X) :
    worth (u a) X ≤ worth (comparePair u g h a) X := by
  by_cases l : u a g ≤ u a h
  · have eq : comparePair u g h a = u a := by funext j; simp [comparePair,l]
    rw [eq]
  have sw (P : Goods m) : worth (comparePair u g h a) P =
      worth (u a) (Relabel (Equiv.swap g h) P) := by
    simp [worth,additive_valuation,Relabel,sum_map,comparePair,l]
  by_cases z : h ∈ X → g ∈ X
  · have eq : g ∈ X ↔ h ∈ X := ⟨s,z⟩
    rw [sw,sameSet eq]
  push Not at z
  unfold worth additive_valuation
  apply sum_le_sum
  intro j hj
  by_cases jh : j = h
  · simp [comparePair,l,jh,le_of_not_ge l]
  have jg : j ≠ g := by rintro rfl; exact z.2 hj
  simp [comparePair,l,Equiv.swap_apply_of_ne_of_ne jg jh]

lemma missing.step (mm : missing (u a) X) (s : g ∈ X → h ∈ X) :
    missing (comparePair u g h a) X := by
  by_cases l : u a g ≤ u a h
  · have eq : comparePair u g h a = u a := by funext j; simp [comparePair,l]
    rwa [eq]
  have sw (P : Goods m) : worth (comparePair u g h a) P =
      worth (u a) (Relabel (Equiv.swap g h) P) := by
    simp [worth,additive_valuation,Relabel,sum_map,comparePair,l]
  rintro ⟨P,Q,R,p,k,n,t⟩
  by_cases z : h ∈ X → g ∈ X
  · have eq : g ∈ X ↔ h ∈ X := ⟨s,z⟩
    rw [sw,sameSet eq,sw] at k n t
    exact mm ⟨_,_,_,fourSwap eq p,k,n,t⟩
  push Not at z
  have gx := compareWorth (u:=u) a s
  have keep {D} (nj : h ∉ D) : worth (comparePair u g h a) D ≤ worth (u a) D := by
    unfold worth additive_valuation
    apply sum_le_sum
    intro j hj
    by_cases jg : j = g
    · simp [comparePair,l,jg,le_of_not_ge l]
    have jh : j ≠ h := by rintro rfl; exact nj hj
    simp [comparePair,l,Equiv.swap_apply_of_ne_of_ne jg jh]
  exact mm ⟨P,Q,R,p,gx.trans (k.trans (keep (disjoint_right.mp p.cd.bc.dj z.1))),
    gx.trans (n.trans (keep (disjoint_right.mp p.ab.cd.bc.dj z.1))),
    gx.trans (t.trans (keep (disjoint_right.mp p.bc.ab.cd.bc.dj z.1)))⟩
end E3130.Joint

set_option maxHeartbeats 3200000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u v : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B D E X Y : Goods m} {g h : Fin m}

noncomputable def jointRank (X Y : Goods m) (j : Fin m) : ℕ :=
  if j ∈ X ∪ Y then m + j.val else j.val

noncomputable def potential (X Y : Goods m) (v : Fin m → ℝ) :=
  ∑ j, (jointRank X Y j : ℝ) * v j

lemma strictMove (gh : jointRank X Y g < jointRank X Y h) (rev : u a h < u a g) :
    potential X Y (u a) < potential X Y (comparePair u g h a) := by
  have ne : g ≠ h := fun q => by rw [q] at gh; exact lt_irrefl _ gh
  have m1 := mem_univ g
  have m2 := mem_erase.mpr ⟨ne.symm,mem_univ h⟩
  have id (j) (hj : j ∈ (univ.erase g).erase h) :
      (jointRank X Y j : ℝ) * u a j = (jointRank X Y j : ℝ) * comparePair u g h a j := by
    simp only [mem_erase] at hj
    simp [comparePair,rev.not_ge,Equiv.swap_apply_of_ne_of_ne hj.2.1 hj.1]
  unfold potential
  rw [← add_sum_erase _ _ m1,← add_sum_erase _ _ m1,← add_sum_erase _ _ m2,
    ← add_sum_erase _ _ m2,sum_congr rfl id]
  have lt : (jointRank X Y g : ℝ) < jointRank X Y h := by exact_mod_cast gh
  have := mul_pos (sub_pos.mpr lt) (sub_pos.mpr rev)
  simp only [comparePair,if_neg rev.not_ge,Equiv.swap_apply_left,Equiv.swap_apply_right]
  linarith

lemma riseAll (gh : jointRank X Y g < jointRank X Y h) (rev : u a h < u a g) :
    (∑ j, potential X Y (u j)) < ∑ j, potential X Y (comparePair u g h j) := by
  apply sum_lt_sum
  · intro j _
    rcases le_or_gt (u j g) (u j h) with k|k
    · simp [potential,comparePair,k]
    exact (strictMove gh k).le
  exact ⟨a,mem_univ _,strictMove gh rev⟩

def togetherOrder (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X Y : Goods m) :=
  ∀ g ∉ X ∪ Y, ∀ h ∈ X ∪ Y,
    (u a g ≤ u a h ∧ u b g ≤ u b h) ∨ (u a h ≤ u a g ∧ u b h ≤ u b g)

lemma arrangeBoth (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (s : Test u a b X Y) (ma : missing (u a) X) (mb : missing (u b) X) :
    ∃ v : Fin 4 → Fin m → ℝ, (∀ k j, 0 ≤ v k j) ∧
      Test v a b X Y ∧ missing (v a) X ∧ missing (v b) X ∧
      sortedIn v X Y ∧ togetherOrder v a b X Y ∧
      (∀ k j, ∃ l, u k l = v k j) ∧
      (∀ k, worth (u k) X ≤ worth (v k) X ∧ worth (u k) Y ≤ worth (v k) Y) := by
  classical
  let alphabet := fun k => (univ : Goods m).image (u k)
  let pool := Fintype.piFinset fun k => Fintype.piFinset fun _ : Fin m => alphabet k
  let okPrice := fun v : Fin 4 → Fin m → ℝ =>
    ∀ k, worth (u k) X ≤ worth (v k) X ∧ worth (u k) Y ≤ worth (v k) Y
  let plays := pool.filter (fun v => Test v a b X Y ∧ missing (v a) X ∧ missing (v b) X ∧ okPrice v)
  have bel (w : Fin 4 → Fin m → ℝ) :
      w ∈ plays ↔ (∀ k l, w k l ∈ alphabet k) ∧ Test w a b X Y ∧
        missing (w a) X ∧ missing (w b) X ∧ okPrice w := by
    simp only [plays,pool,mem_filter,Fintype.mem_piFinset]
  have orig : u ∈ plays := (bel u).mpr ⟨fun _ l => mem_image_of_mem _ (mem_univ l),s,ma,mb,fun k => ⟨le_rfl,le_rfl⟩⟩
  obtain ⟨v,vp,mx⟩ := exists_max_image plays (fun v => ∑ k, potential X Y (v k)) ⟨u,orig⟩
  obtain ⟨inV,live,qa,qb,pr⟩ := (bel v).mp vp
  have good : ∀ k j, 0 ≤ v k j := by
    intro k j
    obtain ⟨l,_,eq⟩ := mem_image.mp (inV k j)
    rw [← eq]
    exact hu _ _
  have best {g h : Fin m} (gh : jointRank X Y g < jointRank X Y h)
      (imp : g ∈ X → h ∈ X) (impY : g ∈ Y → h ∈ Y) (ok : Test (comparePair v g h) a b X Y) :
      ∀ j, v j g ≤ v j h := by
    intro j
    by_contra! rev
    have better : comparePair v g h ∈ plays := by
      apply (bel _).mpr
      refine ⟨?_,ok,qa.step imp,qb.step imp,
        fun k => ⟨(pr k).1.trans (compareWorth k imp),(pr k).2.trans (compareWorth k impY)⟩⟩
      intro k l
      unfold comparePair
      split <;> exact inV _ _
    exact (riseAll gh rev).not_ge (mx _ better)
  have old (k j) : ∃ l, u k l = v k j := by
    obtain ⟨l,_,eq⟩ := mem_image.mp (inV k j)
    exact ⟨l,eq⟩
  refine ⟨v,good,live,qa,qb,?_,?_,old,pr⟩
  · intro g h gh t
    have rt : jointRank X Y g < jointRank X Y h := by
      have z : g ∈ X ∪ Y ↔ h ∈ X ∪ Y := by simp only [mem_union,t.1,t.2]
      have l : g.val < h.val := gh
      simp only [jointRank,z]
      split <;> omega
    exact best rt t.1.mp t.2.mp (innerStep live good e t)
  intro g ng h mh
  have rt : jointRank X Y g < jointRank X Y h := by simp only [jointRank,if_neg ng,if_pos mh]; omega
  have gx : g ∉ X := fun k => ng (mem_union_left _ k)
  have gy : g ∉ Y := fun k => ng (mem_union_right _ k)
  have take {j k} (r : Test v j k X Y) (f : indexed j k c i) (l : v j g ≤ v j h) :
      Test (comparePair v g h) j k X Y := by
    rcases mem_union.mp mh with z|z
    · exact edgeStep r good f l gx gy z
    exact (edgeStep r.turn good f l gy gx z).turn
  by_cases ka : v a g ≤ v a h
  · exact .inl ⟨ka,best rt (fun z => (gx z).elim) (fun z => (gy z).elim) (take live e ka) b⟩
  by_cases kb : v b g ≤ v b h
  · exact .inl ⟨best rt (fun z => (gx z).elim) (fun z => (gy z).elim) (take live.swap (swapIndex e) kb).swap a,kb⟩
  exact .inr ⟨le_of_not_ge ka,le_of_not_ge kb⟩

end E3130.Joint
open E3130.Joint

theorem epmms_missing_turn_ordered {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : E3130.Obstacle.prices u a b X Y) (ba : E3130.Obstacle.prices u b a X Y)
    (mx : mutualAt u a b X) (my : mutualAt u a b Y)
    (ma : missing (u a) X) (mb : missing (u b) X) :
    ∃ v : Fin 4 → Fin m → ℝ, (∀ k j, 0 ≤ v k j) ∧ sortedIn v X Y ∧
      togetherOrder v a b X Y ∧ trapped v a X Y ∧ trapped v b X Y ∧
      E3130.Obstacle.prices v a b X Y ∧ E3130.Obstacle.prices v b a X Y ∧
      mutualAt v a b X ∧ mutualAt v a b Y ∧ missing (v a) X ∧ missing (v b) X := by
  obtain ⟨v,nn,r,l,k,s,t,_⟩ := arrangeBoth hu e (beginTest hu e ta tb ab ba mx my) ma mb
  have y := (l.less r nn e).le
  have z := (k.less r.swap nn (swapIndex e)).le
  exact ⟨v,nn,s,t,r.trap nn e y z,r.swap.trap nn (swapIndex e) z y,
    r.price nn e y z,r.swap.price nn (swapIndex e) z y,r.mx,r.my,l,k⟩
