import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsCoverComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitNoOpposite
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsCommonThresholdTrace
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# epmms_two_voter_cross_comparison

Topic: fair_division   Node: 05adf31f20df

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

Consider two four-slot voters who reject X and Y, each draw approved halves outside them, satisfy both mutual demands and cover prohibitions, and cannot cut their own half with either X or Y into two approvals when the two halves are assigned to the two voters. Sort a good outside both pieces against a good of X by putting the cheaper price outside, when the first voter already has this order. The same conditions all persist. No common preference between X and Y is assumed.
-/

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B X Y : Goods m}

structure Test (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X Y : Goods m) : Prop where
  ax : ¬ takes u a X
  ay : ¬ takes u a Y
  bx : ¬ takes u b X
  byy : ¬ takes u b Y
  mx : mutualAt u a b X
  my : mutualAt u a b Y
  da : ∃ A B, drawn u a X Y A B
  db : ∃ A B, drawn u b X Y A B
  ca : ∀ A B, four A B X Y → takes u a A → takes u b B →
    ¬ double u a (A ∪ X) ∧ ¬ double u a (A ∪ Y)
  cb : ∀ A B, four A B X Y → takes u b A → takes u a B →
    ¬ double u b (A ∪ X) ∧ ¬ double u b (A ∪ Y)

lemma Test.swap (r : Test u a b X Y) : Test u b a X Y :=
  ⟨r.bx,r.byy,r.ax,r.ay,mutualExchange r.mx,mutualExchange r.my,r.db,r.da,r.cb,r.ca⟩

lemma Test.turn (r : Test u a b X Y) : Test u a b Y X := by
  obtain ⟨A,B,p,aa,ab⟩ := r.da
  obtain ⟨C,D,q,bc,bd⟩ := r.db
  exact ⟨r.ay,r.ax,r.byy,r.bx,r.my,r.mx,⟨A,B,p.cd,aa,ab⟩,⟨C,D,q.cd,bc,bd⟩,
    fun U V h t s => ⟨(r.ca U V h.cd t s).2,(r.ca U V h.cd t s).1⟩,
    fun U V h t s => ⟨(r.cb U V h.cd t s).2,(r.cb U V h.cd t s).1⟩⟩

lemma Test.high (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (p : four A B X Y) (aa : takes u a A) : worth (u b) X < worth (u b) A := by
  by_contra! ax
  rcases le_total (worth (u b) Y) (worth (u b) X) with yx|xy
  · obtain ⟨xb,bb⟩ := higher hu e b p r.bx yx ax
    exact (r.cb B A p.ab bb aa).1
      (upperPair hu e b p.ab.bc (ax.trans xb.le) ax (yx.trans xb.le) yx)
  have ay := ax.trans xy
  obtain ⟨yb,bb⟩ := higher hu e b p.cd r.byy xy ay
  exact (r.cb B A p.ab bb aa).2
    (upperPair hu e b p.cd.ab.bc (ay.trans yb.le) ay (xy.trans yb.le) xy)

lemma otherDouble (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (ins : insists u a b Y) (p : four A B X Y) (bb : takes u b B)
    (cut : double u a (A ∪ X)) : double u b (B ∪ Y) := by
  obtain ⟨P,Q,d,w,ap,aq⟩ := cut
  exact (ins P Q B (p.bc.replace d w) ap aq bb).recover hu e

lemma initialCut (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (yx : worth (u b) Y ≤ worth (u b) X)
    (ab : E3130.Obstacle.prices u a b X Y) (ins : insists u a b Y)
    (p : four A B X Y) (aa : takes u a A) (bb : takes u b B) :
    ¬ double u a (A ∪ X) := by
  rintro ⟨P,Q,d,w,ap,aq⟩
  have hard := ins P Q B (p.bc.replace d w) ap aq bb
  have eq := congrArg (worth (u b)) w
  rw [worth_add _ d,worth_add _ p.bc.dj] at eq
  linarith only [eq,yx,ab.1 A B p aa,hard.low hu e,hard.flip.low hu e]

lemma beginTest (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : E3130.Obstacle.prices u a b X Y) (ba : E3130.Obstacle.prices u b a X Y)
    (mx : mutualAt u a b X) (my : mutualAt u a b Y) : Test u a b X Y := by
  obtain ⟨_,_,_,ax,ay,ya,_⟩ := ta.1
  obtain ⟨_,_,_,bx,byy,yb,_⟩ := tb.1
  refine ⟨ax,ay,bx,byy,mx,my,ta.2.1,tb.2.1,?_,?_⟩
  · intro A B p aa bb
    exact ⟨initialCut hu e yb ab my.1 p aa bb,
      fun cut => initialCut hu (swapIndex e) ya ba my.2.1 p.ab bb aa
        (otherDouble hu e mx.1 p.cd bb cut)⟩
  intro A B p bb aa
  exact ⟨initialCut hu (swapIndex e) ya ba my.2.1 p bb aa,
    fun cut => initialCut hu e yb ab my.1 p.ab aa bb
      (otherDouble hu (swapIndex e) mx.2.1 p.cd aa cut)⟩

end E3130.Joint

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B P Q R X Y : Goods m}

lemma Test.noDrawX (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (yx' : worth (u b) Y ≤ worth (u b) X)
    (d : drawn u a X Y A B) : ¬double u a (A ∪ X) := by
  rintro ⟨P,Q,dj,eq,ap,aq⟩
  have f := d.1.bc.replace dj eq
  have xa := r.high hu e d.1 d.2.1
  have yb := yx'.trans (r.high hu e d.1.ab d.2.2).le
  rcases commonForce hu e r.my.1 r.byy f ap aq d.2.2 with h|h|h
  · linarith only [fourSum f (u b),fourSum d.1 (u b),xa,yx',h.low hu e,h.flip.low hu e]
  · exact yb.not_gt (h.low hu e)
  exact yb.not_gt (h.flip.low hu e)

lemma Test.drawLimits (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (yx : worth (u a) Y ≤ worth (u a) X)
    (yx' : worth (u b) Y ≤ worth (u b) X) (d : drawn u a X Y A B) :
    worth (u a) X < worth (u a) A ∧ ¬double u a (A ∪ X) ∧ ¬double u a (A ∪ Y) := by
  refine ⟨?_,r.noDrawX hu e yx' d,?_⟩
  · by_contra! ax
    have xb := (higher hu e a d.1 r.ax yx ax).1.le
    exact r.noDrawX hu e yx' (A:=B) (B:=A) ⟨d.1.ab,d.2.2,d.2.1⟩
      (upperPair hu e a d.1.ab.bc (ax.trans xb) ax (yx.trans xb) yx)
  rintro ⟨P,Q,dj,eq,ap,aq⟩
  have f := d.1.cd.bc.replace dj eq
  have xb := (r.high hu e d.1.ab d.2.2).le
  rcases commonForce hu e r.mx.1 r.bx f ap aq d.2.2 with h|h|h
  · have bb := (choose4 hu e b f.bc.ab h.2.2.1 r.bx).resolve_right h.2.1
    exact (r.swap.ca B A d.1.ab bb d.2.1).1 (h.recover hu e)
  · exact xb.not_gt (h.low hu e)
  exact xb.not_gt (h.flip.low hu e)

lemma Test.trap (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (yx : worth (u a) Y ≤ worth (u a) X)
    (yx' : worth (u b) Y ≤ worth (u b) X) : trapped u a X Y := by
  have hit {P Q R} (h : hardAt u b P Q R Y) : E3130.Obstacle.hits u a X Y P := by
    intro A B d
    exact crosses h hu e d.1 (yx'.trans (r.high hu e d.1 d.2.1).le)
      (yx'.trans (r.high hu e d.1.ab d.2.2).le) yx'
  have both (P Q R : Goods m) (f : four P Q R Y) (ap : takes u a P)
      (aq : takes u a Q) (ar : takes u a R) :
      E3130.Obstacle.hits u a X Y P ∨ E3130.Obstacle.hits u a X Y Q := by
    rcases commonForce hu e r.my.1 r.byy f ap aq ar with h|h|h
    · exact .inl (hit h)
    · exact .inr (hit h.flip)
    exact .inl (hit h)
  refine ⟨?_,r.da,fun _ _ d => r.drawLimits hu e yx yx' d,both⟩
  obtain ⟨A,B,d⟩ := r.da
  have lhs := r.drawLimits hu e yx yx' d
  have rhs := r.drawLimits hu e yx yx' (A:=B) (B:=A) ⟨d.1.ab,d.2.2,d.2.1⟩
  refine ⟨A,B,d.1,r.ax,r.ay,yx,lhs.1.le,rhs.1.le,?_,lhs.2.1,rhs.2.1,?_⟩
  · obtain ⟨P,Q,R,f,bp,bq,br⟩ := upperThree hu e b d.1
      (yx'.trans (r.high hu e d.1 d.2.1).le) (yx'.trans (r.high hu e d.1.ab d.2.2).le) yx'
    rcases commonForce hu (swapIndex e) r.my.2.1 r.ay f bp bq br with h|h|h
    · exact ⟨P,Q,R,h⟩
    · exact ⟨R,Q,P,h⟩
    exact ⟨P,R,Q,h⟩
  intro P Q R f ap aq ar
  exact (both P Q R f ap aq ar).imp (fun h => h A B d) (fun h => h A B d)

lemma Test.price (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (_yx : worth (u a) Y ≤ worth (u a) X)
    (_yx' : worth (u b) Y ≤ worth (u b) X) : E3130.Obstacle.prices u a b X Y := by
  refine ⟨fun _ _ f ad => r.high hu e f ad,?_⟩
  intro D E F p ad rest de df ye yf
  obtain ⟨P,Q,dj,eq,bp,bq⟩ := upperPair hu e b p.ab.bc de df ye yf
  have f := p.ab.bc.replace dj eq
  have h := r.my.2.1 P Q D f bp bq ad
  linarith only [fourSum p (u a),fourSum f (u a),rest,h.low hu (swapIndex e),
    h.flip.low hu (swapIndex e)]
end E3130.Joint

set_option maxHeartbeats 2600000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u v : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B D E X Y : Goods m} {g h : Fin m}

lemma mutualOfCover (no : noCover u a b X) (ax : ¬takes u a X) (bx : ¬takes u b X) :
    mutualAt u a b X :=
  ⟨demand no bx, demand (fun P Q R p l k t =>
    no P Q R p (leaveExchange l) (leaveExchange k) (leaveExchange t)) ax, no⟩

lemma safeCover (hu : ∀ k j, 0 ≤ u k j) (no : noCover u a b Y)
    (s : g ∈ Y → h ∈ Y) : noCover (comparePair u g h) a b Y := by
  by_cases gy : g ∈ Y
  · have hy := s gy
    have pull {D} (l : leavePair (comparePair u g h) a b Y D) : leavePair u a b Y D := by
      obtain ⟨L,M,t,al,bm⟩ := l
      exact ⟨_,_,t,restore hu al (fun z => (disjoint_left.mp t.cd.bc.dj z hy).elim),
        restore hu bm (fun z => (disjoint_left.mp t.ab.cd.bc.dj z hy).elim)⟩
    exact fun P Q R p l k t => no P Q R p (pull l) (pull k) (pull t)
  exact coverStep hu no gy

lemma unchanged (w : u a g ≤ u a h) :
    takes (comparePair u g h) a A ↔ takes u a A := by
  have eq : comparePair u g h a = u a := by funext j; simp [comparePair,w]
  simp [takes,eq]

lemma edgeReject (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (w : u a g ≤ u a h)
    (gx : g ∉ X) (gy : g ∉ Y) (hx : h ∈ X) :
    ¬ takes (comparePair u g h) b X := by
  intro bx
  by_cases l : u b g ≤ u b h
  · exact r.bx ((unchanged l).mp bx)
  have take := restoreSwap hu bx (fun _ => .inr (le_of_not_ge l))
  obtain ⟨A,B,p,aa,ab⟩ := r.da
  have hy := disjoint_left.mp p.bc.ab.cd.bc.dj hx
  have k {D E} (t : four D E X Y) (ad : takes u a D) (ae : takes u a E)
      (gd : g ∈ D) : False := by
    have nh := disjoint_right.mp t.bc.dj hx
    have q := fourSwap (g:=g) (h:=h) (by simp [gy,hy]) t
    rw [sameSet (g:=g) (h:=h) (A:=E) (by
      simp [disjoint_left.mp t.dj gd,disjoint_right.mp t.ab.bc.dj hx])] at q
    have up := restoreSwap (g:=g) (h:=h) hu ((unchanged w).mpr ad) (fun z => (nh z).elim)
    have lo := (r.my.1 _ _ _ q up ae take).flip.low hu e
    exact lo.not_ge (r.turn.high hu e t.ab.cd ae).le
  have z : g ∈ A ∨ g ∈ B := by have := p g; grind
  exact z.elim (k p aa ab) (k p.ab ab aa)

lemma makeTest (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (ax : ¬takes u a X) (ay : ¬takes u a Y) (bx : ¬takes u b X) (byy : ¬takes u b Y)
    (nx : noCover u a b X) (ny : noCover u a b Y)
    (da : ∃ A B, drawn u a X Y A B)
    (ca : ∀ A B, four A B X Y → takes u a A → takes u b B →
      ¬double u a (A ∪ X) ∧ ¬double u a (A ∪ Y)) : Test u a b X Y := by
  have mx := mutualOfCover nx ax bx
  have my := mutualOfCover ny ay byy
  have cb : ∀ A B, four A B X Y → takes u b A → takes u a B →
      ¬double u b (A ∪ X) ∧ ¬double u b (A ∪ Y) := by
    intro A B p ba ab
    exact ⟨fun z => (ca B A p.ab ab ba).2 (otherDouble hu (swapIndex e) my.2.1 p ab z),
      fun z => (ca B A p.ab ab ba).1 (otherDouble hu (swapIndex e) mx.2.1 p.cd ab z)⟩
  refine ⟨ax,ay,bx,byy,mx,my,da,?_,ca,cb⟩
  obtain ⟨A,B,p,aa,ab⟩ := da
  have high {D E} (f : four D E X Y) (ad : takes u a D) :
      worth (u b) X ≤ worth (u b) D ∧ worth (u b) Y ≤ worth (u b) D := by
    by_contra! z
    rcases le_total (worth (u b) Y) (worth (u b) X) with yx|xy
    · have dx : worth (u b) D ≤ worth (u b) X := by grind
      obtain ⟨xe,be⟩ := higher hu e b f bx yx dx
      exact (cb E D f.ab be ad).1
        (upperPair hu e b f.ab.bc (dx.trans xe.le) dx (yx.trans xe.le) yx)
    have dy : worth (u b) D ≤ worth (u b) Y := by grind
    obtain ⟨ye,be⟩ := higher hu e b f.cd byy xy dy
    exact (cb E D f.ab be ad).2
      (upperPair hu e b f.cd.ab.bc (dy.trans ye.le) dy (xy.trans ye.le) xy)
  obtain ⟨D,E,d,eq,t,s⟩ :=
    upperPair hu e b p (high p aa).1 (high p.ab ab).1 (high p aa).2 (high p.ab ab).2
  exact ⟨_,_,p.replace d eq,t,s⟩

lemma edgeStep (r : Test u a b X Y) (hu : ∀ k j, 0 ≤ u k j)
    (e : indexed a b c i) (w : u a g ≤ u a h)
    (gx : g ∉ X) (gy : g ∉ Y) (hx : h ∈ X) :
    Test (comparePair u g h) a b X Y := by
  have nn (k j) : 0 ≤ comparePair u g h k j := by unfold comparePair; split <;> apply hu
  obtain ⟨A,B,p,aa,ab⟩ := r.da
  have hy := disjoint_left.mp p.bc.ab.cd.bc.dj hx
  apply makeTest nn e (fun z => r.ax ((unchanged w).mp z)) (fun z => r.ay ((unchanged w).mp z))
    (edgeReject r hu e w gx gy hx) (fun z => r.byy (restore hu z (fun t => (hy t).elim)))
    (coverStep hu r.mx.2.2 gx) (coverStep hu r.my.2.2 gy)
    ⟨_,_,p,(unchanged w).mpr aa,(unchanged w).mpr ab⟩
  intro D E t ad be
  have q := r.ca D E t ((unchanged w).mp ad)
    (restore hu be (fun z => (disjoint_right.mp t.ab.bc.dj hx z).elim))
  have pull {Z} (s : double (comparePair u g h) a Z) : double u a Z := by
    obtain ⟨L,M,d,k,l,m0⟩ := s
    exact ⟨L,M,d,k,(unchanged w).mp l,(unchanged w).mp m0⟩
  exact ⟨fun z => q.1 (pull z),fun z => q.2 (pull z)⟩
end E3130.Joint

open E3130.Joint

theorem epmms_two_voter_cross_comparison {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (r : E3130.Joint.Test u a b X Y)
    (g h : Fin m) (gx : g ∉ X) (gy : g ∉ Y) (hx : h ∈ X) (w : u a g ≤ u a h) :
    E3130.Joint.Test (comparePair u g h) a b X Y := by
  exact edgeStep r hu e w gx gy hx
