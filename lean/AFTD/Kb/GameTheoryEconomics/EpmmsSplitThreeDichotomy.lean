import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsOfSplitChoice
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# epmms_split_three_dichotomy

Topic: fair_division   Node: 8c907856a496

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Split choice for three served agents follows if two obstructions involving only a single agent's additive valuation are impossible at four agents. A hard partition has three rejected slots P, Q, Y with neither P nor Q giving two acceptable bundles when combined with the fourth. Both obstructions start with a partition A, B, X, Y with X and Y rejected. In lowFailure the voter has hard partitions fixing Y with A and B as respective fourth slots, and cannot divide any original with either split piece into two acceptable bundles. In highFailure A and B are worth at least X, itself worth at least Y. A hard partition fixes Y, neither original can be divided with X into two acceptable bundles, and every accepted triple covering the complement of Y has at least two bundles meeting all three of A, B and X. Acceptance is always witnessed in the full instance.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Spare Finset
namespace E3130.Obstacle
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
  {P Q R A B C X Y Z : Goods m} {a b c i : Fin n}

lemma fourTop (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (k : Fin n) (h : four A B C Y)
    (ba : worth (u k) B ≤ worth (u k) A) (ca : worth (u k) C ≤ worth (u k) A)
    (ya : worth (u k) Y ≤ worth (u k) A) :
    takes u k A := by
  have partx := e.tabPart h
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  let x := tab a b c i A B C Y
  have xa : x a = A := by simp [x,tab]
  rw [← xa]
  apply best u hu x partx k a
  intro j
  unfold vslot
  rw [xa]
  by_cases ja : j = a
  · rw [ja,xa]
  by_cases jb : j = b
  · simpa [x,tab,jb,ab.symm] using ba
  by_cases jc : j = c
  · simpa [x,tab,jc,ac.symm,bc.symm] using ca
  by_cases ji : j = i
  · simpa [x,tab,ji,ai.symm,bi.symm,ci.symm] using ya
  have z : x j = ∅ := by simp [x,tab,ja,jb,jc,ji]
  rw [z]
  exact worth_mon _ (hu k) (empty_subset _)

lemma higher (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (k : Fin n) (h : four A B X Y) (nx : ¬takes u k X)
    (yx : worth (u k) Y ≤ worth (u k) X) (ax : worth (u k) A ≤ worth (u k) X) :
    worth (u k) X < worth (u k) B ∧ takes u k B := by
  have xb : worth (u k) X < worth (u k) B :=
    lt_of_not_ge fun bx => nx (fourTop hu e k h.bc.ab ax bx yx)
  exact ⟨xb,fourTop hu e k h.ab (ax.trans xb.le) xb.le (yx.trans xb.le)⟩

lemma upperThree (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (k : Fin n) (h : four A B C Y)
    (ya : worth (u k) Y ≤ worth (u k) A) (yb : worth (u k) Y ≤ worth (u k) B)
    (yc : worth (u k) Y ≤ worth (u k) C) :
    ∃ P Q R, four P Q R Y ∧ takes u k P ∧ takes u k Q ∧ takes u k R := by
  classical
  have partx := e.tabPart h
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  let x := tab a b c i A B C Y
  let F := univ \ ({a,b,c} : Finset (Fin n))
  have xa : x a = A := by simp [x,tab]
  have xb : x b = B := by simp [x,tab,ab.symm]
  have xc : x c = C := by simp [x,tab,ac.symm,bc.symm]
  have xy : x i = Y := by simp [x,tab,ai.symm,bi.symm,ci.symm]
  have low (j) (jf : j ∈ F) : worth (u k) (x j) ≤ worth (u k) Y := by
    by_cases ji : j = i
    · rw [ji,xy]
    simp [F] at jf
    have z : x j = ∅ := by simp [x,tab,jf.1,jf.2.1,jf.2.2,ji]
    rw [z]
    exact worth_mon _ (hu k) (empty_subset _)
  obtain ⟨y,hp,fy,acc⟩ := upper u hu x partx k F (by
    intro j jf l lf
    simp only [F,mem_sdiff,mem_univ,true_and,not_not,mem_insert,mem_singleton] at lf
    unfold vslot
    apply (low j jf).trans
    rcases lf with rfl | rfl | rfl
    · rwa [xa]
    · rwa [xb]
    rwa [xc])
  refine ⟨y a,y b,y c,?_,acc _ (by simp [F]),acc _ (by simp [F]),acc _ (by simp [F])⟩
  have hy := fourOfTab hp (show indexed a b c i from ⟨ab,ac,ai,bc,bi,ci⟩) (by
    intro j ja jb jc ji
    rw [fy _ (by simp [F,ja,jb,jc])]
    simp [x,tab,ja,jb,jc,ji])
  rwa [fy i (by simp [F,ai.symm,bi.symm,ci.symm]),xy] at hy

def canHold (u : Fin n → Fin m → ℝ) (a b c : Fin n) (A : Goods m) :=
  takes u a A ∨ takes u b A ∨ takes u c A

lemma swapIndex (e : indexed a b c i) : indexed b a c i :=
  ⟨e.1.symm,e.2.2.2.1,e.2.2.2.2.1,e.2.1,e.2.2.1,e.2.2.2.2.2⟩

lemma lastIndex (e : indexed a b c i) : indexed a c b i :=
  ⟨e.2.1,e.1,e.2.2.1,e.2.2.2.1.symm,e.2.2.2.2.2,e.2.2.2.2.1⟩

lemma lastNo (d : ¬win u a b c Y) : ¬win u a c b Y := by
  rintro ⟨A,B,C,h,aa,cb,bc⟩
  exact d ⟨A,C,B,h.bc,aa,bc,cb⟩

lemma forbid (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (no : ¬win u a b c Y) (h : four A B C Y) (aa : takes u a A)
    (ca : ¬takes u c A) (cy : ¬takes u c Y) : ¬double u b (B ∪ C) := by
  rintro ⟨P,Q,d,w,bp,bq⟩
  have r := h.ab.bc.replace d w
  rcases choose4 hu e c r ca cy with cp|cq
  · exact no ⟨A,Q,P,r.ab.bc.ab,aa,bq,cp⟩
  exact no ⟨A,P,Q,r.bc.ab,aa,bp,cq⟩

lemma firstOnly (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (nx : ¬win u a b c X) (ny : ¬win u a b c Y)
    (h : four A B X Y) (aa : takes u a A) (bb : takes u b B) : ¬takes u a X := by
  intro ax
  have cx : ¬takes u c X := fun t => ny ⟨A,B,X,h,aa,bb,t⟩
  have cy : ¬takes u c Y := fun t => nx ⟨A,B,Y,h.cd,aa,bb,t⟩
  have ca : ¬takes u c A := fun t => ny ⟨X,B,A,h.ab.bc.ab,ax,bb,t⟩
  have cb := (choose4 hu e c h cx cy).resolve_left ca
  have bx : ¬takes u b X := fun t => ny ⟨A,X,B,h.bc,aa,t,cb⟩
  have byy : ¬takes u b Y := fun t => nx ⟨A,Y,B,h.cd.bc,aa,t,cb⟩
  have ba : ¬takes u b A := fun t => ny ⟨X,A,B,h.bc.ab,ax,t,cb⟩
  have t (D E F : Goods m) (s : four D B E F)
      (bd : ¬takes u b D) (be : ¬takes u b E) (bf : ¬takes u b F)
      (ad : takes u a D) (cd : ¬takes u c D) (cf : ¬takes u c F)
      (led : worth (u b) D ≤ worth (u b) E)
      (lef : worth (u b) F ≤ worth (u b) E)
      (ne : ¬win u a b c F) : False := by
    have eb := valueTop hu e b s.ab bd be bf
    exact forbid hu e ne s ad cd cf (upperPair hu e b s.ab.bc
      (led.trans eb) led (lef.trans eb) lef)
  rcases le_total (worth (u b) A) (worth (u b) X) with z|z
  · rcases le_total (worth (u b) Y) (worth (u b) X) with v|v
    · exact t A X Y h ba bx byy aa ca cy z v ny
    exact forbid hu e nx h.cd aa ca cx (upperPair hu e b h.cd.ab.bc
      (z.trans (v.trans (valueTop hu e b h.cd.ab ba byy bx))) (z.trans v)
      (v.trans (valueTop hu e b h.cd.ab ba byy bx)) v)
  rcases le_total (worth (u b) Y) (worth (u b) A) with v|v
  · exact t X A Y h.ab.bc.ab bx ba byy ax cx cy z v ny
  exact forbid hu e nx h.cd aa ca cx (upperPair hu e b h.cd.ab.bc
    (v.trans (valueTop hu e b h.cd.ab ba byy bx)) v
    ((z.trans v).trans (valueTop hu e b h.cd.ab ba byy bx)) (z.trans v))

structure blocked (u : Fin n → Fin m → ℝ) (a b c i : Fin n) (A B X Y : Goods m) : Prop where
  idx : indexed a b c i
  part : four A B X Y
  ha : canHold u a b c A
  hb : canHold u a b c B
  nx : ¬win u a b c X
  ny : ¬win u a b c Y
  ax : ¬takes u a X
  ay : ¬takes u a Y
  bx : ¬takes u b X
  byy : ¬takes u b Y
  cx : ¬takes u c X
  cy : ¬takes u c Y

lemma blocked.swap (d : blocked u a b c i A B X Y) : blocked u b a c i A B X Y :=
  ⟨swapIndex d.idx,d.part,by unfold canHold; have := d.ha; unfold canHold at this; tauto,
    by unfold canHold; have := d.hb; unfold canHold at this; tauto,
    Spare.flip d.nx,Spare.flip d.ny,d.bx,d.byy,d.ax,d.ay,d.cx,d.cy⟩

lemma blocked.last (d : blocked u a b c i A B X Y) : blocked u a c b i A B X Y :=
  ⟨lastIndex d.idx,d.part,by unfold canHold; have := d.ha; unfold canHold at this; tauto,
    by unfold canHold; have := d.hb; unfold canHold at this; tauto,
    lastNo d.nx,lastNo d.ny,d.ax,d.ay,d.cx,d.cy,d.bx,d.byy⟩

lemma blocked.exchange (d : blocked u a b c i A B X Y) : blocked u a b c i B A X Y :=
  ⟨d.idx,d.part.ab,d.hb,d.ha,d.nx,d.ny,d.ax,d.ay,d.bx,d.byy,d.cx,d.cy⟩

lemma blocked.turn (d : blocked u a b c i A B X Y) : blocked u a b c i A B Y X :=
  ⟨d.idx,d.part.cd,d.ha,d.hb,d.ny,d.nx,d.ay,d.ax,d.byy,d.bx,d.cy,d.cx⟩

lemma blocked.collide (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (yx : worth (u b) Y ≤ worth (u b) X)
    (r : four P Q A Y) (ap : takes u a P) (aq : takes u a Q) :
    hardAt u b P Q A Y ∧ hardAt u c P Q A Y := by
  have e := d.idx
  have ba : takes u b A := by
    by_contra bna
    have cna : ¬takes u c A := by
      intro ca
      rcases choose4 hu e b r bna d.byy with bp|bq
      · exact d.ny ⟨Q,P,A,r.ab,aq,bp,ca⟩
      exact d.ny ⟨P,Q,A,r,ap,bq,ca⟩
    have aa := d.ha.resolve_right (fun h => h.elim bna cna)
    have ay : worth (u b) A < worth (u b) Y := by
      rcases force hu e d.ny r ap aq aa d.byy d.cy with f|f|f
      · exact False.elim ((choose4 hu e b r bna d.byy).elim f.2.1 f.2.2.1)
      · exact f.low hu e
      exact f.flip.low hu e
    have ax := ay.le.trans yx
    have xb := (higher hu e b d.part d.bx yx ax).1.le
    exact forbid hu e d.ny d.part aa cna d.cy
      (upperPair hu e b d.part.ab.bc (ax.trans xb) ax (yx.trans xb) yx)
  have ca : takes u c A := by
    by_contra cna
    rcases choose4 hu e c r cna d.cy with cp|cq
    · exact d.ny ⟨Q,A,P,r.ab.bc,aq,ba,cp⟩
    exact d.ny ⟨P,A,Q,r.bc,ap,ba,cq⟩
  exact ⟨block hu e d.ny r ap aq d.byy d.cy ba ca,
    block hu (lastIndex e) (lastNo d.ny) r ap aq d.cy d.byy ca ba⟩

lemma blocked.small (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (yx : worth (u b) Y ≤ worth (u b) X) (db : double u a (B ∪ X)) :
    worth (u b) B < worth (u b) Y ∧ (∃ P Q, hardAt u c P Q A Y) := by
  obtain ⟨P,Q,dj,eq,ap,aq⟩ := db
  obtain ⟨fb,fc⟩ := d.collide hu yx (d.part.ab.bc.replace dj eq) ap aq
  have wp := fb.low hu d.idx
  have wq := fb.flip.low hu d.idx
  have w := congrArg (worth (u b)) eq
  rw [worth_add _ dj,worth_add _ d.part.ab.bc.dj] at w
  exact ⟨by linarith, P,Q,fc⟩

lemma blocked.low (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X)
    (ax : worth (u a) A ≤ worth (u a) X) :
    takes u a B ∧ worth (u b) B < worth (u b) Y ∧ (∃ P Q, hardAt u c P Q A Y) := by
  obtain ⟨xb,ab⟩ := higher hu d.idx a d.part d.ax ayx ax
  exact ⟨ab,d.small hu byx (upperPair hu d.idx a d.part.ab.bc
    (ax.trans xb.le) ax (ayx.trans xb.le) ayx)⟩

lemma blocked.deny (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ab : takes u a B) (byv : worth (u b) B < worth (u b) Y) :
    ¬double u c (A ∪ X) := by
  rintro ⟨P,Q,dj,eq,cp,cq⟩
  have r := d.part.bc.replace dj eq
  by_cases bp : takes u b P
  · exact d.ny ⟨B,P,Q,r.bc.ab,ab,bp,cq⟩
  by_cases bq : takes u b Q
  · exact d.ny ⟨B,Q,P,r.ab.bc.ab,ab,bq,cp⟩
  exact byv.not_ge (valueTop hu d.idx b r.bc.ab.cd bp d.byy bq)

def lowFailure (u : Fin n → Fin m → ℝ) (k : Fin n) (A B X Y : Goods m) :=
  four A B X Y ∧ ¬takes u k X ∧ ¬takes u k Y ∧
  (∃ P Q, hardAt u k P Q A Y) ∧ (∃ P Q, hardAt u k P Q B Y) ∧
  ¬double u k (A ∪ X) ∧ ¬double u k (A ∪ Y) ∧
  ¬double u k (B ∪ X) ∧ ¬double u k (B ∪ Y)

def highFailure (u : Fin n → Fin m → ℝ) (k : Fin n) (A B X Y : Goods m) :=
  four A B X Y ∧ ¬takes u k X ∧ ¬takes u k Y ∧
  worth (u k) Y ≤ worth (u k) X ∧ worth (u k) X ≤ worth (u k) A ∧
  worth (u k) X ≤ worth (u k) B ∧ (∃ P Q R, hardAt u k P Q R Y) ∧
  ¬double u k (A ∪ X) ∧ ¬double u k (B ∪ X) ∧
  ∀ P Q R, four P Q R Y → takes u k P → takes u k Q → takes u k R →
    across P A B X ∨ across Q A B X

lemma blocked.opposite (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X)
    (ax : worth (u a) A ≤ worth (u a) X) : lowFailure u c A B X Y := by
  obtain ⟨ab,byv,f⟩ := d.low hu ayx byx ax
  obtain ⟨ba,ayv,g⟩ := d.swap.exchange.low hu byx ayx (byv.le.trans byx)
  exact ⟨d.part,d.cx,d.cy,f,g,d.deny hu ab byv,d.turn.deny hu ab (byv.trans_le byx),
    d.swap.exchange.deny hu ba ayv,d.swap.exchange.turn.deny hu ba (ayv.trans_le ayx)⟩

lemma blocked.aligned (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X)
    (axa : worth (u a) X ≤ worth (u a) A) (axb : worth (u a) X ≤ worth (u a) B)
    (bxa : worth (u b) X ≤ worth (u b) A) (bxb : worth (u b) X ≤ worth (u b) B) :
    highFailure u a A B X Y := by
  have ya := byx.trans bxa
  have yb := byx.trans bxb
  obtain ⟨P,Q,R,g,bp,bq,br⟩ := upperThree hu d.idx b d.part ya yb byx
  refine ⟨d.part,d.ax,d.ay,ayx,axa,axb,?_,?_,?_,?_⟩
  · rcases force hu d.swap.idx d.swap.ny g bp bq br d.ay d.cy with f|f|f
    · exact ⟨P,Q,R,f⟩
    · exact ⟨R,Q,P,f⟩
    exact ⟨P,R,Q,f⟩
  · intro t
    exact (d.exchange.small hu byx t).1.not_ge ya
  · intro t
    exact (d.small hu byx t).1.not_ge yb
  intro U V W w au av aw
  by_contra! fail
  exact d.ny (epmms_split_three_crossing u hu a b c i d.idx A B X Y U V W d.part
    ya yb byx d.byy d.cy w au av aw fail.1 fail.2)

def failure (u : Fin n → Fin m → ℝ) :=
  ∃ k A B X Y, lowFailure u k A B X Y ∨ highFailure u k A B X Y

lemma blocked.two (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X) : failure u := by
  rcases le_total (worth (u a) A) (worth (u a) X) with s|s
  · exact ⟨c,A,B,X,Y,.inl (d.opposite hu ayx byx s)⟩
  rcases le_total (worth (u a) B) (worth (u a) X) with t|t
  · exact ⟨c,B,A,X,Y,.inl (d.exchange.opposite hu ayx byx t)⟩
  rcases le_total (worth (u b) A) (worth (u b) X) with p|p
  · exact ⟨c,A,B,X,Y,.inl (d.swap.opposite hu byx ayx p)⟩
  rcases le_total (worth (u b) B) (worth (u b) X) with q|q
  · exact ⟨c,B,A,X,Y,.inl (d.swap.exchange.opposite hu byx ayx q)⟩
  exact ⟨a,A,B,X,Y,.inr (d.aligned hu ayx byx s t p q)⟩

lemma blocked.majority (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g) :
    failure u := by
  rcases le_total (worth (u a) Y) (worth (u a) X) with p|p <;>
    rcases le_total (worth (u b) Y) (worth (u b) X) with q|q
  · exact d.two hu p q
  · rcases le_total (worth (u c) Y) (worth (u c) X) with r|r
    · exact d.last.two hu p r
    exact d.turn.swap.last.two hu q r
  · rcases le_total (worth (u c) Y) (worth (u c) X) with r|r
    · exact d.swap.last.two hu q r
    exact d.turn.last.two hu p r
  exact d.turn.two hu p q

lemma blocked.start (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (h : four A B X Y) (aa : takes u a A) (bb : takes u b B)
    (nx : ¬win u a b c X) (ny : ¬win u a b c Y) : failure u := by
  have t : blocked u a b c i A B X Y :=
    ⟨e,h,.inl aa,.inr (.inl bb),nx,ny,firstOnly hu e nx ny h aa bb,
      firstOnly hu e ny nx h.cd aa bb,
      firstOnly hu (swapIndex e) (Spare.flip nx) (Spare.flip ny) h.ab bb aa,
      firstOnly hu (swapIndex e) (Spare.flip ny) (Spare.flip nx) h.cd.ab bb aa,
      fun cx => ny ⟨A,B,X,h,aa,bb,cx⟩,fun cy => nx ⟨A,B,Y,h.cd,aa,bb,cy⟩⟩
  exact t.majority hu

end E3130.Obstacle
open E3130.Obstacle E3130.Remain

theorem epmms_split_three_dichotomy {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (safe : n = 4 → ¬ failure u) (S : Finset (Fin n)) (sz : S.card = 3)
    (i : Fin n) (ni : i ∉ S) (x : Fin n → Goods m) (hx : pack u S i x)
    (j : Fin n) (js : j ∈ S) (D : Goods m) (ds : D ⊆ x i ∪ x j) :
    free u S i D ∨ free u S i ((x i ∪ x j) \ D) := by
  classical
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show (S.erase j).card = 2 by
    rw [card_erase_of_mem js,sz])
  have se : S = {j,a,b} := by rw [← eq,insert_erase js]
  have aj : a ≠ j := (mem_erase.mp (show a ∈ S.erase j by simp [eq])).1
  have bj : b ≠ j := (mem_erase.mp (show b ∈ S.erase j by simp [eq])).1
  have as' : a ∈ S := by simp [se]
  have bs : b ∈ S := by simp [se]
  have ai : a ≠ i := fun h => ni (h ▸ as')
  have bi : b ≠ i := fun h => ni (h ▸ bs)
  have ji : j ≠ i := fun h => ni (h ▸ js)
  have e : indexed a b j i := ⟨ab,aj,ai,bj,bi,ji⟩
  have n4 : 4 ≤ n := by
    have t := card_le_univ (insert i S)
    rw [card_insert_of_notMem ni,sz,Fintype.card_fin] at t
    exact t
  by_cases hn : 5 ≤ n
  · exact epmms_split_three_with_spare u hu hn S sz i ni x hx j js D ds
  have h := fourOfTab hx.1 e (by
    intro k ka kb kj ki
    exact hx.2.2 k ki (by simp [se,ka,kb,kj]))
  have h' : four (x i) (x j) (x a) (x b) := h.cd.bc.ab.cd.bc
  have h'' := h'.replace (X:=D) (Y:=(x i ∪ x j) \ D) disjoint_sdiff
    (union_sdiff_of_subset ds)
  have box : four (x a) (x b) D ((x i ∪ x j) \ D) := h''.bc.ab.cd.bc
  by_contra! bad
  apply safe (by omega)
  exact blocked.start hu e box (hx.2.1 _ as') (hx.2.1 _ bs)
    (fun t => bad.1 (toFree e se t)) (fun t => bad.2 (toFree e se t))
