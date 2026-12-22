import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperWithSpare
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsOfSplitChoice
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# epmms_split_three_with_spare

Topic: fair_division   Node: 5addfb1ebb2b

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

With at least five voters, suppose three designated voters have acceptable bundles and a fourth voter receives all leftover goods. Split the union of any one designated bundle and the leftovers into two arbitrary pieces. One of those pieces can be the full leftover bundle after reassigning acceptable bundles to the three designated voters. Acceptance uses the original number of voters, and all remaining slots are empty.
-/

set_option maxHeartbeats 5000000
open E3130 Finset
namespace E3130.Spare
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
  {A B C D X Y : Goods m} {a b c i : Fin n}

def four (A B C D : Goods m) :=
  ∀ g : Fin m, (if g ∈ A then 1 else 0 : ℕ) + (if g ∈ B then 1 else 0) +
    (if g ∈ C then 1 else 0) + (if g ∈ D then 1 else 0) = 1

lemma four.ab (h : four A B C D) : four B A C D := by
  intro g
  have := h g
  omega
lemma four.bc (h : four A B C D) : four A C B D := by
  intro g
  have := h g
  omega
lemma four.cd (h : four A B C D) : four A B D C := by
  intro g
  have := h g
  omega
lemma four.dj (h : four A B C D) : Disjoint A B := by
  apply disjoint_left.mpr
  intro g ga gb
  have q := h g
  simp only [if_pos ga,if_pos gb] at q
  omega
lemma four.replace (h : four A B C D) (d : Disjoint X Y) (e : X ∪ Y = A ∪ B) :
    four X Y C D := by
  intro g
  have h1 := h g
  have h2 : g ∈ A → g ∉ B := fun ha => disjoint_left.mp h.dj ha
  have h3 : g ∈ X → g ∉ Y := fun ha => disjoint_left.mp d ha
  have h4 := Finset.ext_iff.mp e g
  simp only [mem_union] at h4
  grind

def win (u : Fin n → Fin m → ℝ) (a b c : Fin n) (D : Goods m) :=
  ∃ A B C, four A B C D ∧ takes u a A ∧ takes u b B ∧ takes u c C
def double (u : Fin n → Fin m → ℝ) (i : Fin n) (Z : Goods m) :=
  ∃ V W, Disjoint V W ∧ V ∪ W = Z ∧ takes u i V ∧ takes u i W

lemma flip (h : ¬ win u a b c Y) : ¬ win u b a c Y := by
  rintro ⟨P,Q,R,hp,bp,aq,cr⟩
  exact h ⟨Q,P,R,hp.ab,aq,bp,cr⟩

def indexed (a b c i : Fin n) := a ≠ b ∧ a ≠ c ∧ a ≠ i ∧ b ≠ c ∧ b ≠ i ∧ c ≠ i
def tab (a b c i : Fin n) (A B C Y : Goods m) (j : Fin n) :=
  if j = a then A else if j = b then B else if j = c then C else if j = i then Y else ∅

lemma indexed.tabPart (e : indexed a b c i) (h : four A B C Y) :
    part (tab a b c i A B C Y) := by
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  have t (g : Fin m) := h g
  constructor
  · intro p q pq
    apply disjoint_left.mpr
    intro g gp gq
    have hg := t g
    unfold tab at gp gq
    grind
  apply eq_univ_of_forall
  intro g
  have hg := t g
  by_cases ha : g ∈ A
  · exact mem_biUnion.mpr ⟨a,mem_univ _,by simp [tab,ha]⟩
  by_cases hb : g ∈ B
  · exact mem_biUnion.mpr ⟨b,mem_univ _,by simp [tab,ab.symm,hb]⟩
  by_cases hc : g ∈ C
  · exact mem_biUnion.mpr ⟨c,mem_univ _,by simp [tab,ac.symm,bc.symm,hc]⟩
  have hy : g ∈ Y := by simpa [ha,hb,hc] using hg
  exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [tab,ai.symm,bi.symm,ci.symm,hy]⟩

lemma fourOfTab {x : Fin n → Goods m} (hx : part x) (e : indexed a b c i)
    (zero : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ i → x j = ∅) :
    four (x a) (x b) (x c) (x i) := by
  intro g
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  have ex : g ∈ x a ∨ g ∈ x b ∨ g ∈ x c ∨ g ∈ x i := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (show g ∈ univ.biUnion x by rw [hx.2]; simp)
    by_contra! no
    have he := zero j (by rintro rfl; tauto) (by rintro rfl; tauto)
      (by rintro rfl; tauto) (by rintro rfl; tauto)
    rw [he] at hj
    contradiction
  have dis (p q) (ne : p ≠ q) (hp : g ∈ x p) := disjoint_left.mp (hx.1 _ _ ne) hp
  have h1 := dis _ _ ab
  have h2 := dis _ _ ac
  have h3 := dis _ _ ai
  have h4 := dis _ _ bc
  have h5 := dis _ _ bi
  have h6 := dis _ _ ci
  grind




structure rules (u : Fin n → Fin m → ℝ) : Prop where
  choose : ∀ (i : Fin n) (A B C D : Goods m), four A B C D →
    ¬ takes u i C → ¬ takes u i D → takes u i A ∨ takes u i B
  pair : ∀ (i : Fin n) (A B C D : Goods m), four A B C D →
    ¬ takes u i B → ¬ takes u i C → ¬ takes u i D →
    worth (u i) C ≤ worth (u i) B → double u i (A ∪ B)
  triple : ∀ (i : Fin n) (A B C Y : Goods m), four A B C Y → ¬ takes u i Y →
    ∃ P Q R, four P Q R Y ∧ takes u i P ∧ takes u i Q ∧ takes u i R

lemma excludePair (g : rules u) (no : ¬ win u a b c Y) (box : four B C A Y)
    (aa : takes u a A) (ca : ¬ takes u c A) (cy : ¬ takes u c Y) :
    ¬ double u b (B ∪ C) := by
  rintro ⟨P,Q,d,e,bp,bq⟩
  have h := box.replace d e
  rcases g.choose c _ _ _ _ h ca cy with cp|cq
  · exact no ⟨A,Q,P,h.ab.bc.ab,aa,bq,cp⟩
  exact no ⟨A,P,Q,h.bc.ab,aa,bp,cq⟩

lemma neither (g : rules u) (nx : ¬ win u a b c X) (ny : ¬ win u a b c Y)
    (box : four A B X Y) (aa : takes u a A) (bb : takes u b B) :
    ¬ takes u a X := by
  intro ax
  have cx : ¬ takes u c X := fun h => ny ⟨A,B,X,box,aa,bb,h⟩
  have cy : ¬ takes u c Y := fun h => nx ⟨A,B,Y,box.cd,aa,bb,h⟩
  have ca : ¬ takes u c A := fun h => ny ⟨X,B,A,box.ab.bc.ab,ax,bb,h⟩
  have cb := (g.choose c _ _ _ _ box cx cy).resolve_left ca
  have bx : ¬ takes u b X := fun h => ny ⟨A,X,B,box.bc,aa,h,cb⟩
  have by' : ¬ takes u b Y := fun h => nx ⟨A,Y,B,box.cd.bc,aa,h,cb⟩
  have ba : ¬ takes u b A := fun h => ny ⟨X,A,B,box.bc.ab,ax,h,cb⟩
  rcases le_total (worth (u b) A) (worth (u b) X) with ax'|xa
  · exact excludePair g ny box.ab.bc aa ca cy (g.pair b _ _ _ _ box.ab.bc bx ba by' ax')
  exact excludePair g ny box.ab ax cx cy (g.pair b _ _ _ _ box.ab ba bx by' xa)

lemma hard (g : rules u)
    (no : ¬ win u a b c Y) (box : four A B C Y)
    (by' : ¬ takes u b Y) (cy : ¬ takes u c Y)
    (aa : takes u a A) (ab : takes u a B) (bc : takes u b C) (cc : takes u c C) :
    False := by
  have ba : ¬ takes u b A := fun h => no ⟨B,A,C,box.ab,ab,h,cc⟩
  have bb : ¬ takes u b B := fun h => no ⟨A,B,C,box,aa,h,cc⟩
  have ca : ¬ takes u c A := fun h => no ⟨B,C,A,box.ab.bc,ab,bc,h⟩
  have cb : ¬ takes u c B := fun h => no ⟨A,C,B,box.bc,aa,bc,h⟩
  rcases le_total (worth (u b) A) (worth (u b) B) with le|le
  · exact excludePair g no box.ab.bc.ab aa ca cy
      (g.pair b _ _ _ _ box.ab.bc.ab bb ba by' le)
  exact excludePair g no box.bc.ab ab cb cy (g.pair b _ _ _ _ box.bc.ab ba bb by' le)

lemma encounter (g : rules u)
    (no : ¬ win u a b c Y)
    (by' : ¬ takes u b Y) (cy : ¬ takes u c Y)
    (box : four A B C Y) (aa : takes u a A) (ab : takes u a B)
    (cov : takes u a C ∨ takes u b C ∨ takes u c C) : False := by
  by_cases bc : takes u b C
  · have ca : ¬ takes u c A := fun h => no ⟨B,C,A,box.ab.bc,ab,bc,h⟩
    have cb : ¬ takes u c B := fun h => no ⟨A,C,B,box.bc,aa,bc,h⟩
    have cc := (g.choose c _ _ _ _ box.bc cb cy).resolve_left ca
    exact hard g no box by' cy aa ab bc cc
  have cc : ¬ takes u c C := by
    intro cc
    have ba : ¬ takes u b A := fun h => no ⟨B,A,C,box.ab,ab,h,cc⟩
    have bb : ¬ takes u b B := fun h => no ⟨A,B,C,box,aa,h,cc⟩
    exact bc ((g.choose b _ _ _ _ box.bc bb by').resolve_left ba)
  have ac := cov.resolve_right (fun h => h.elim bc cc)
  rcases g.choose b _ _ _ _ box bc by' with ba|bb
  · have cb : ¬ takes u c B := fun h => no ⟨C,A,B,box.bc.ab,ac,ba,h⟩
    have ca := (g.choose c _ _ _ _ box cc cy).resolve_right cb
    exact hard g no box.ab.bc by' cy ab ac ba ca
  have ca : ¬ takes u c A := fun h => no ⟨C,B,A,box.ab.bc.ab,ac,bb,h⟩
  have cb := (g.choose c _ _ _ _ box cc cy).resolve_left ca
  exact hard g no box.bc by' cy aa ac bb cb



lemma choose4 (hu : ∀ p g, 0 ≤ u p g) (e : indexed a b c i)
    (k : Fin n) (h : four A B C Y) (nc : ¬ takes u k C) (ny : ¬ takes u k Y) :
    takes u k A ∨ takes u k B := by
  have partx := e.tabPart h
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  let x := tab a b c i A B C Y
  have xa : x a = A := by simp [x,tab]
  have xb : x b = B := by simp [x,tab,ab.symm]
  obtain ⟨z,hz,top⟩ := fav u hu x partx k
  change takes u k (x z) at hz
  by_cases za : z = a
  · exact Or.inl (by simpa [za,xa] using hz)
  by_cases zb : z = b
  · exact Or.inr (by simpa [zb,xb] using hz)
  by_cases zc : z = c
  · exact (nc (by simpa [x,tab,zc,ac.symm,bc.symm] using hz)).elim
  by_cases zi : z = i
  · exact (ny (by simpa [x,tab,zi,ai.symm,bi.symm,ci.symm] using hz)).elim
  have za' : vslot u x k z ≤ vslot u x k a := by
    unfold vslot
    rw [show x z = ∅ by simp [x,tab,za,zb,zc,zi]]
    exact worth_mon _ (hu k) (empty_subset _)
  have h' := best u hu x partx k a (fun w => (top w).trans za')
  exact Or.inl (by simpa [likes,xa] using h')


lemma valueTop (hu : ∀ p g, 0 ≤ u p g) (e : indexed a b c i)
    (k : Fin n) (h : four A B C Y)
    (nb : ¬ takes u k B) (nc : ¬ takes u k C) (ny : ¬ takes u k Y) :
    worth (u k) C ≤ worth (u k) A := by
  have partx := e.tabPart h
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  let x := tab a b c i A B C Y
  obtain ⟨z,hz,top⟩ := fav u hu x partx k
  change takes u k (x z) at hz
  have q : worth (u k) C ≤ worth (u k) (x z) := by
    rw [← show x c = C by simp [x,tab,ac.symm,bc.symm]]
    exact top _
  apply q.trans
  by_cases za : z = a
  · simp [x,tab,za]
  by_cases zb : z = b
  · exact (nb (by simpa [x,tab,zb,ab.symm] using hz)).elim
  by_cases zc : z = c
  · exact (nc (by simpa [x,tab,zc,ac.symm,bc.symm] using hz)).elim
  by_cases zi : z = i
  · exact (ny (by simpa [x,tab,zi,ai.symm,bi.symm,ci.symm] using hz)).elim
  rw [show x z = ∅ by simp [x,tab,za,zb,zc,zi]]
  exact worth_mon _ (hu k) (empty_subset _)

lemma make (hu : ∀ p g, 0 ≤ u p g) (e : indexed a b c i) (sp : Fin n)
    (sa : sp ≠ a) (sb : sp ≠ b) (sc : sp ≠ c) (si : sp ≠ i) : rules u := by
  have e0 := e
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  constructor
  · exact fun k _ _ _ _ => choose4 hu e0 k
  · intro k A B C Y h nb nc ny cb
    have ca := valueTop hu e0 k h nb nc ny
    let x := tab a b c i A B C Y
    have partx : part x := e0.tabPart h
    let F := univ \ ({a,b} : Finset (Fin n))
    have hy : x i = Y := by simp [x,tab,ai.symm,bi.symm,ci.symm]
    obtain ⟨y,hp,fy,acc⟩ := epmms_upper_with_spare u hu x partx k F i sp
      (by simp [F,ai.symm,bi.symm]) (by simp [F,sa,sb]) si.symm
      (by simp [x,tab,sa,sb,sc,si]) (by rwa [hy]) (worth (u k) C) (by
        intro j jf ji
        simp [F] at jf
        by_cases jc : j = c
        · simp [x,tab,jc,ac.symm,bc.symm]
        rw [show x j = ∅ by simp [x,tab,jf.1,jf.2,jc,ji]]
        exact worth_mon _ (hu k) (empty_subset _)) (by
        intro j jf
        have lor : j = a ∨ j = b := by
          simp [F] at jf
          exact or_iff_not_imp_left.mpr jf
        rcases lor with ja|jb
        · simpa [ja,x,tab] using ca
        simpa [jb,x,tab,ab.symm] using cb)
    refine ⟨y a,y b,hp.1 _ _ ab,?_,acc _ (by simp [F]),acc _ (by simp [F])⟩
    have kept (j) (ja : j ≠ a) (jb : j ≠ b) : y j = x j := fy _ (by simp [F,ja,jb])
    have hy4 := fourOfTab hp e0 (by
      intro j ja jb jc ji
      rw [kept _ ja jb]
      simp [x,tab,ja,jb,jc,ji])
    rw [kept c ac.symm bc.symm,kept i ai.symm bi.symm,hy,
      show x c = C by simp [x,tab,ac.symm,bc.symm]] at hy4
    ext g
    have p := hy4 g
    have q := h g
    simp only [mem_union]
    grind
  intro k A B C Y h ny
  let x := tab a b c i A B C Y
  let F := univ \ ({a,b,c} : Finset (Fin n))
  have hy : x i = Y := by simp [x,tab,ai.symm,bi.symm,ci.symm]
  obtain ⟨y,hp,fy,acc⟩ := epmms_upper_with_spare u hu x (e0.tabPart h) k F i sp
    (by simp [F,ai.symm,bi.symm,ci.symm]) (by simp [F,sa,sb,sc]) si.symm
    (by simp [x,tab,sa,sb,sc,si]) (by rwa [hy]) 0 (by
      intro j jf ji
      simp [F] at jf
      rw [show x j = ∅ by simp [x,tab,jf.1,jf.2.1,jf.2.2,ji]]
      simp [worth,additive_valuation]) (fun _ _ => sum_nonneg fun _ _ => hu k _)
  have box := fourOfTab hp e0 (by
    intro j ja jb jc ji
    rw [fy _ (by simp [F,ja,jb,jc])]
    simp [x,tab,ja,jb,jc,ji])
  rw [fy i (by simp [F,ai.symm,bi.symm,ci.symm]),hy] at box
  exact ⟨y a,y b,y c,box,acc _ (by simp [F]),acc _ (by simp [F]),acc _ (by simp [F])⟩



lemma winOr (g : rules u) (box : four A B X Y) (aa : takes u a A) (bb : takes u b B) :
    win u a b c X ∨ win u a b c Y := by
  by_contra! fail
  obtain ⟨nx,ny⟩ := fail
  have ay := neither g ny nx box.cd aa bb
  have by' := neither g (flip ny) (flip nx) box.cd.ab bb aa
  have cy : ¬ takes u c Y := fun h => nx ⟨A,B,Y,box.cd,aa,bb,h⟩
  obtain ⟨P,Q,R,hp,ap,aq,ar⟩ := g.triple a _ _ _ _ box ay
  exact encounter g ny by' cy hp ap aq (.inl ar)

lemma toFree {S : Finset (Fin n)} (e : indexed a b c i)
    (eq : S = {c,a,b}) (w : win u a b c Y) : Remain.free u S i Y := by
  obtain ⟨P,Q,R,hp,ap,bq,cr⟩ := w
  refine ⟨tab a b c i P Q R Y,⟨e.tabPart hp,?_,?_⟩,?_⟩
  · obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
    intro v vs
    simp [eq] at vs
    rcases vs with vc|va|vb
    · simpa [vc,tab,ac.symm,bc.symm] using cr
    · simpa [va,tab] using ap
    simpa [vb,tab,ab.symm] using bq
  · intro v vi vs
    simp [eq] at vs
    simp [tab,vi,vs.1,vs.2.1,vs.2.2]
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  simp [tab,ai.symm,bi.symm,ci.symm]

end E3130.Spare
open E3130.Spare E3130.Remain

theorem epmms_split_three_with_spare {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (hn : 5 ≤ n) (S : Finset (Fin n)) (sz : S.card = 3)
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
  obtain ⟨sp,_,out⟩ := exists_mem_notMem_of_card_lt_card (show
      (insert i S).card < (univ : Finset (Fin n)).card by
    rw [card_insert_of_notMem ni,sz,card_univ,Fintype.card_fin]
    omega)
  simp [se] at out
  have g := make hu e sp out.2.2.1 out.2.2.2 out.2.1 out.1
  have h := fourOfTab hx.1 e (by
    intro k ka kb kj ki
    exact hx.2.2 k ki (by simp [se,ka,kb,kj]))
  have h' : four (x i) (x j) (x a) (x b) := h.cd.bc.ab.cd.bc
  have h'' := h'.replace (X:=D) (Y:=(x i ∪ x j) \ D) disjoint_sdiff
    (union_sdiff_of_subset ds)
  have box : four (x a) (x b) D ((x i ∪ x j) \ D) := h''.bc.ab.cd.bc
  exact (winOr (c:=j) g box (hx.2.1 _ as') (hx.2.1 _ bs)).imp
    (toFree e se) (toFree e se)
