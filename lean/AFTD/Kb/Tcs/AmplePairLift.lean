import AFTD.Prelude
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.ConceptClassShatters

/-!
# ample_pair_lift

Topic: learning   Node: 81de047ae847

Provenance: helper lemma. OP-4774, IN-3779. Split extension for the second alternative of arXiv:2612.41877, Question 5.2, after the representation obstruction in OP-4584. Reuses the projection bound from not_ample_class_representation_four_and_up. See experiments 98258 and 98284 on fixing projections.

For a finite ground set X and an ample Boolean class C, a table on a coordinate subset B assigns to each message S in a finite family M of subsets of B a Boolean word g(S) on X. It covers every realized query in B using a message contained in the query, separates every two messages on their union, and every two-coordinate restriction in B of every word obtained by freely varying the output on its message is realized by C. Given such a table and a coordinate x outside B taking both values, one can choose a bit c(S) so that at each old coordinate any value allowed by its free variation occurs jointly with x=c(S). There is a new table on B plus x preserving all old words on B. It uses M and exactly the additional messages S plus x for S in M such that every i in S forms a shattered pair with x and some row agreeing with g(S) on S has bit different from c(S) at x.
-/

namespace AmplePair
open Finset AmpleBlock
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] {C : Finset (X → Bool)}
variable {B : Finset X} {M : Finset (Finset X)} {g : Finset X → X → Bool}
variable {x : X}

def Cross (C : Finset (X → Bool)) (x i : X) : Prop :=
  ∀ b p : Bool, ∃ v ∈ C, v x = b ∧ v i = p

def Can (S : Finset X) (v : X → Bool) (i : X) (b : Bool) : Prop :=
  i ∈ S ∨ v i = b

def Free (C : Finset (X → Bool)) (B S : Finset X) (v : X → Bool) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, ∀ p q : Bool, (i = j → p = q) →
    Can S v i p → Can S v j q → ∃ w ∈ C, w i = p ∧ w j = q

structure Table (C : Finset (X → Bool)) (B : Finset X) (M : Finset (Finset X))
    (g : Finset X → X → Bool) : Prop where
  sub : ∀ S ∈ M, S ⊆ B
  free : ∀ S ∈ M, Free C B S (g S)
  sep : ∀ S ∈ M, ∀ T ∈ M, S ≠ T → ∃ i ∈ S ∪ T, g S i ≠ g T i
  cov : ∀ v ∈ C, ∀ Y ⊆ B, ∃ S ∈ M, S ⊆ Y ∧ matchAt Y (g S) v

def Edge (C : Finset (X → Bool)) (x : X) (a : X → Bool) : Prop :=
  ∀ b : Bool, ∃ v ∈ C, v x = b ∧ ∀ i, i ≠ x → v i = a i

lemma edge [Fintype X] (ha : is_ample_class C)
    (hx : ∀ b : Bool, ∃ v ∈ C, v x = b) :
    ∃ a, Edge C x a := by
  let Y := univ.erase x
  let p : (X → Bool) → (Y → Bool) := fun v i => v i.val
  have hs : ({x} : Finset X) ∈ lab C := by
    apply mem_lab.mpr
    intro f
    obtain ⟨v,hv,e⟩ := hx (f ⟨x,by simp⟩)
    refine ⟨v,hv,?_⟩
    rintro ⟨i,hi⟩
    obtain rfl := mem_singleton.mp hi
    exact e
  have hl : (C.image p).card < C.card := by
    apply (pajor_proj C Y).trans_lt
    rw [← lab_card ha]
    exact card_lt_card ⟨filter_subset _ _,fun h => by
      have e := (mem_filter.mp (h hs)).2 (mem_singleton_self x)
      exact notMem_erase x univ e⟩
  have hn : ¬ Set.InjOn p (↑C : Set (X → Bool)) := fun h =>
    (ne_of_lt hl) (card_image_of_injOn h)
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨v,hv,w,hw,he,ne⟩ := hn
  have ev : ∀ i, i ≠ x → w i = v i := by
    intro i hi
    exact (congrFun he ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩).symm
  have diff : v x ≠ w x := by
    intro eq
    apply ne
    funext i
    by_cases hi : i = x
    · exact hi.symm ▸ eq
    · exact (ev i hi).symm
  refine ⟨v,fun b => ?_⟩
  by_cases hb : v x = b
  · exact ⟨v,hv,hb,fun _ _ => rfl⟩
  exact ⟨w,hw,by cases a : v x <;> cases e : w x <;> cases b <;> simp_all,ev⟩

def Choice (C : Finset (X → Bool)) (B : Finset X) (x : X)
    (S : Finset X) (v : X → Bool) (b : Bool) : Prop :=
  ∀ i ∈ B, ∀ p, Can S v i p → ∃ w ∈ C, w x = b ∧ w i = p

omit [DecidableEq X] in
lemma choose_bit {S : Finset X} {v a : X → Bool} (h : Free C B S v)
    (hx : x ∉ B) (ha : Edge C x a) :
    ∃ b, Choice C B x S v b := by
  by_contra! ne
  have hf := ne false
  have ht := ne true
  unfold Choice at hf ht
  push Not at hf ht
  obtain ⟨i,hi,p,hp,ef⟩ := hf
  obtain ⟨j,hj,q,hq,et⟩ := ht
  have eq : i = j → p = q := by
    rintro rfl
    have ix : i ≠ x := ne_of_mem_of_not_mem hi hx
    obtain ⟨u,hu,ux,ui⟩ := ha false
    obtain ⟨w,hw,wx,wi⟩ := ha true
    have h1 : a i ≠ p := fun e => ef u hu ux ((ui i ix).trans e)
    have h2 : a i ≠ q := fun e => et w hw wx ((wi i ix).trans e)
    revert h1 h2
    cases a i <;> cases p <;> cases q <;> simp
  obtain ⟨w,hw,wi,wj⟩ := h i hi j hj p q eq hp hq
  cases ex : w x
  · exact ef w hw ex wi
  · exact et w hw ex wj

omit [DecidableEq X] in
lemma noncross {i : X} {a : X → Bool} (ha : Edge C x a)
    (ix : i ≠ x) (hn : ¬Cross C x i)
    {u v : X → Bool} (hu : u ∈ C) (hv : v ∈ C)
    (ui : u i ≠ a i) (vi : v i ≠ a i) : u x = v x := by
  by_contra e
  apply hn
  intro b p
  by_cases z : a i = p
  · obtain ⟨w,hw,wx,wi⟩ := ha b
    exact ⟨w,hw,wx,(wi i ix).trans z⟩
  have eq : ∀ r : Bool, r ≠ a i → r = p := by
    revert z
    cases a i <;> cases p <;> decide
  by_cases y : u x = b
  · exact ⟨u,hu,y,eq _ ui⟩
  exact ⟨v,hv,by revert y e; cases u x <;> cases v x <;> cases b <;> decide,eq _ vi⟩


def up (x : X) (v : X → Bool) (b : Bool) : X → Bool :=
  fun i => if i = x then b else v i

def flip (C : Finset (X → Bool)) (x : X) (a v : X → Bool) (b : Bool) : X → Bool :=
  fun i => if i = x then !b else if Cross C x i then v i else a i

lemma up_free {S : Finset X} {v a : X → Bool} {b : Bool} (h : Free C B S v)
    (s : S ⊆ B) (hx : x ∉ B) (ha : Edge C x a) (hc : Choice C B x S v b) :
    Free C (insert x B) S (up x v b) := by
  have ca : ∀ i ∈ B, ∀ p, Can S (up x v b) i p → Can S v i p := by
    intro i hi p h
    simpa [Can,up,ne_of_mem_of_not_mem hi hx] using h
  have cb : ∀ p, Can S (up x v b) x p → b = p := by
    have xn : x ∉ S := fun h => hx (s h)
    simp [Can,up,xn]
  intro i hi j hj p q eq hp hq
  rcases mem_insert.mp hi with rfl | ih <;> rcases mem_insert.mp hj with rfl | jh
  · obtain ⟨w,hw,hwx,_⟩ := ha b
    exact ⟨w,hw,hwx.trans (cb _ hp),hwx.trans (cb _ hq)⟩
  · obtain ⟨w,hw,hwx,hwj⟩ := hc _ jh _ (ca _ jh _ hq)
    exact ⟨w,hw,hwx.trans (cb _ hp),hwj⟩
  · obtain ⟨w,hw,hwx,hwi⟩ := hc _ ih _ (ca _ ih _ hp)
    exact ⟨w,hw,hwi,hwx.trans (cb _ hq)⟩
  · exact h _ ih _ jh _ _ eq (ca _ ih _ hp) (ca _ jh _ hq)

lemma flip_free {S : Finset X} {v a : X → Bool} {b : Bool} (h : Free C B S v)
    (linked : ∀ i ∈ S, Cross C x i) (hx : x ∉ B) (ha : Edge C x a) :
    Free C (insert x B) (insert x S) (flip C x a v b) := by
  let K (i : X) (p : Bool) := Can (insert x S) (flip C x a v b) i p
  have atC : ∀ i ∈ B, ∀ p, K i p → Cross C x i → Can S v i p := by
    intro i hi p kp co
    simpa [K,Can,flip,ne_of_mem_of_not_mem hi hx,co] using kp
  have atN : ∀ i ∈ B, ∀ p, K i p → ¬Cross C x i → a i = p := by
    intro i hi p kp nc
    have ns : i ∉ S := fun h => nc (linked i h)
    simpa [K,Can,flip,ne_of_mem_of_not_mem hi hx,nc,ns] using kp
  have atX : ∀ i ∈ B, ∀ p, K i p → ∀ t, ∃ w ∈ C, w x = t ∧ w i = p := by
    intro i hi p kp t
    by_cases ci : Cross C x i
    · exact ci t p
    obtain ⟨w,hw,hwx,hwi⟩ := ha t
    exact ⟨w,hw,hwx,(hwi i (ne_of_mem_of_not_mem hi hx)).trans (atN _ hi _ kp ci)⟩
  have mixed : ∀ i ∈ B, ∀ j ∈ B, ∀ p q, K i p → K j q → ¬Cross C x i →
      ∃ w ∈ C, w i = p ∧ w j = q := by
    intro i hi j hj p q hp hq ni
    obtain ⟨u,hu,ux,uj⟩ := atX j hj q hq false
    obtain ⟨w,hw,wx,wj⟩ := atX j hj q hq true
    by_cases ui : u i = p
    · exact ⟨u,hu,ui,uj⟩
    refine ⟨w,hw,?_,wj⟩
    by_contra wi
    have ai := atN i hi p hp ni
    rw [← ai] at ui wi
    exact Bool.false_ne_true (ux.symm.trans ((noncross ha (ne_of_mem_of_not_mem hi hx)
      ni hu hw ui wi).trans wx))
  intro i hi j hj p q eq hp hq
  rcases mem_insert.mp hi with rfl | ih <;> rcases mem_insert.mp hj with rfl | jh
  · obtain ⟨w,hw,wx,_⟩ := ha p
    exact ⟨w,hw,wx,wx.trans (eq rfl)⟩
  · exact atX _ jh _ hq p
  · obtain ⟨w,hw,wx,wi⟩ := atX _ ih _ hp q
    exact ⟨w,hw,wi,wx⟩
  · by_cases ci : Cross C x i
    · by_cases cj : Cross C x j
      · exact h i ih j jh p q eq (atC _ ih _ hp ci) (atC _ jh _ hq cj)
      obtain ⟨w,hw,wj,wi⟩ := mixed j jh i ih q p hq hp cj
      exact ⟨w,hw,wi,wj⟩
    exact mixed i ih j jh p q hp hq ci


variable {a : X → Bool} {c : Finset X → Bool}

def LiftBits (C : Finset (X → Bool)) (B : Finset X) (x : X) (M : Finset (Finset X))
    (g : Finset X → X → Bool) (c : Finset X → Bool) : Prop :=
  ∀ S ∈ M, Choice C B x S (g S) (c S)

lemma equal_sign (ht : Table C B M g) (hx : x ∉ B) (ha : Edge C x a)
    (hc : LiftBits C B x M g c) {S T : Finset X} (hs : S ∈ M) (ht' : T ∈ M)
    (hr : ∀ i ∈ T, Cross C x i)
    (agree : ∀ i ∈ S ∪ T, g S i = if Cross C x i then g T i else a i) : c S = c T := by
  by_cases st : S = T
  · rw [st]
  obtain ⟨i,hi,ne⟩ := ht.sep S hs T ht' st
  have nc : ¬ Cross C x i := fun e => ne ((agree i hi).trans (if_pos e))
  have si : i ∈ S := (mem_union.mp hi).resolve_right (fun z => nc (hr i z))
  have bi := ht.sub S hs si
  have diff : g T i ≠ a i := fun z => ne (((agree i hi).trans (if_neg nc)).trans z.symm)
  obtain ⟨u,hu,ux,ui⟩ := hc S hs i bi (g T i) (Or.inl si)
  obtain ⟨v,hv,vx,vi⟩ := hc T ht' i bi (g T i) (Or.inr rfl)
  exact ux.symm.trans ((noncross ha (ne_of_mem_of_not_mem bi hx) nc hu hv
    (ne_of_eq_of_ne ui diff) (ne_of_eq_of_ne vi diff)).trans vx)

def Need (C : Finset (X → Bool)) (x : X) (T : Finset X)
    (v : X → Bool) (b : Bool) : Prop :=
  (∀ i ∈ T, Cross C x i) ∧ ∃ u ∈ C, matchAt T v u ∧ b ≠ u x

def New (C : Finset (X → Bool)) (x : X) (M : Finset (Finset X))
    (g : Finset X → X → Bool) (c : Finset X → Bool) : Finset (Finset X) :=
  M ∪ (M.filter (fun T => Need C x T (g T) (c T))).image (insert x)

def Dec (C : Finset (X → Bool)) (x : X) (a : X → Bool)
    (g : Finset X → X → Bool) (c : Finset X → Bool) (S : Finset X) : X → Bool :=
  if x ∈ S then flip C x a (g (S.erase x)) (c (S.erase x)) else up x (g S) (c S)

lemma cases_new {D : Finset X} (hd : D ∈ New C x M g c) :
    D ∈ M ∨ ∃ T ∈ M, Need C x T (g T) (c T) ∧ insert x T = D := by
  simpa only [New,mem_union,mem_image,mem_filter,and_assoc] using hd

lemma leave (ht : Table C B M g) (hx : x ∉ B) {S : Finset X} (hs : S ∈ M) :
    Dec C x a g c S = up x (g S) (c S) := by
  exact if_neg (fun h => hx (ht.sub S hs h))

lemma enter (ht : Table C B M g) (hx : x ∉ B) {T : Finset X} (ht' : T ∈ M) :
    Dec C x a g c (insert x T) = flip C x a (g T) (c T) := by
  have z : x ∉ T := fun h => hx (ht.sub T ht' h)
  simp [Dec,erase_insert z]

lemma mixed_sep (ht : Table C B M g) (hx : x ∉ B) (ha : Edge C x a)
    (hc : LiftBits C B x M g c) {S T : Finset X} (hs : S ∈ M) (ht' : T ∈ M)
    (hr : ∀ i ∈ T, Cross C x i) :
    ∃ i ∈ S ∪ insert x T, Dec C x a g c S i ≠ Dec C x a g c (insert x T) i := by
  rw [leave ht hx hs,enter ht hx ht']
  by_contra! hn
  have eq := equal_sign ht hx ha hc hs ht' hr (by
    intro i hi
    have bi := (union_subset (ht.sub S hs) (ht.sub T ht')) hi
    have hm : i ∈ S ∪ insert x T := union_subset_union (Subset.refl _) (subset_insert _ _) hi
    simpa [up,flip,ne_of_mem_of_not_mem bi hx] using hn i hm)
  have bad := hn x (by simp)
  simp [up,flip,eq] at bad


lemma split_cov (ht : Table C B M g) (hx : x ∉ B) (ha : Edge C x a)
    (hc : LiftBits C B x M g c) (v : X → Bool) (hv : v ∈ C) (Y : Finset X)
    (hy : Y ⊆ insert x B) :
    ∃ S ∈ New C x M g c, S ⊆ Y ∧ matchAt Y (Dec C x a g c S) v := by
  let Z := Y.erase x
  have zb : Z ⊆ B := by
    intro i hi
    obtain ⟨ix,iy⟩ := mem_erase.mp hi
    exact (mem_insert.mp (hy iy)).resolve_left ix
  have zy : Z ⊆ Y := erase_subset _ _
  obtain ⟨S,hs,sz,sv⟩ := ht.cov v hv Z zb
  by_cases already : x ∈ Y → c S = v x
  · refine ⟨S,mem_union_left _ hs,sz.trans zy,?_⟩
    rw [leave ht hx hs]
    intro i hi
    by_cases e : i = x
    · subst i
      simpa [up] using already hi
    · simpa [up,e] using sv i (mem_erase.mpr ⟨e,hi⟩)
  push Not at already
  obtain ⟨xy,bad⟩ := already
  have frozen : ∀ i ∈ Z, ¬Cross C x i → v i = a i := by
    intro i hi nc
    by_contra va
    obtain ⟨w,hw,wx,wi⟩ := hc S hs i (zb hi) (v i) (Or.inr (sv i hi))
    exact bad (wx.symm.trans (noncross ha (ne_of_mem_of_not_mem (zb hi) hx) nc
      hw hv (ne_of_eq_of_ne wi va) va))
  let R := Z.filter (Cross C x)
  have rz : R ⊆ Z := filter_subset _ _
  obtain ⟨T,hT,tr,tv⟩ := ht.cov v hv R (rz.trans zb)
  have linked : ∀ i ∈ T, Cross C x i := fun _ hi => (mem_filter.mp (tr hi)).2
  have mt : ∀ i ∈ Z, (if Cross C x i then g T i else a i) = v i := by
    intro i hi
    by_cases cr : Cross C x i
    · exact (if_pos cr).trans (tv i (mem_filter.mpr ⟨hi,cr⟩))
    · exact (if_neg cr).trans (frozen i hi cr).symm
  have eq := equal_sign ht hx ha hc hs hT linked (by
    intro i hi
    have iz := union_subset sz (tr.trans rz) hi
    exact (sv i iz).trans (mt i iz).symm)
  have err : c T ≠ v x := ne_of_eq_of_ne eq.symm bad
  have need : Need C x T (g T) (c T) :=
    ⟨linked,v,hv,fun i hi => tv i (tr hi),err⟩
  refine ⟨insert x T,mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hT,need⟩)),
    insert_subset xy (tr.trans (rz.trans zy)),?_⟩
  rw [enter ht hx hT]
  intro i hi
  by_cases e : i = x
  · subst i
    simp only [flip,if_true]
    revert err
    cases c T <;> cases v x <;> decide
  · simpa [flip,e] using mt i (mem_erase.mpr ⟨e,hi⟩)

lemma one_step (ht : Table C B M g) (hx : x ∉ B) (ha : Edge C x a)
    (hc : LiftBits C B x M g c) :
    Table C (insert x B) (New C x M g c) (Dec C x a g c) := by
  constructor
  · intro S hs
    rcases cases_new hs with h | ⟨T,hT,_,rfl⟩
    · exact (ht.sub S h).trans (subset_insert _ _)
    · exact insert_subset_insert x (ht.sub T hT)
  · intro S hs
    rcases cases_new hs with h | ⟨T,hT,n,rfl⟩
    · rw [leave ht hx h]
      exact up_free (ht.free _ h) (ht.sub _ h) hx ha (hc _ h)
    · rw [enter ht hx hT]
      exact flip_free (ht.free _ hT) n.1 hx ha
  · intro S hs T hT st
    rcases cases_new hs with h | ⟨U,hu,nu,rfl⟩ <;>
      rcases cases_new hT with t | ⟨V,hv,nv,rfl⟩
    · obtain ⟨i,hi,diff⟩ := ht.sep _ h _ t st
      have bi := union_subset (ht.sub _ h) (ht.sub _ t) hi
      refine ⟨i,hi,?_⟩
      rw [leave ht hx h,leave ht hx t]
      simpa [up,ne_of_mem_of_not_mem bi hx] using diff
    · exact mixed_sep ht hx ha hc h hv nv.1
    · obtain ⟨i,hi,ne⟩ := mixed_sep ht hx ha hc t hu nu.1
      exact ⟨i,by rwa [union_comm],Ne.symm ne⟩
    · obtain ⟨i,hi,diff⟩ := ht.sep _ hu _ hv (fun e => st (congrArg (insert x) e))
      have bi := union_subset (ht.sub _ hu) (ht.sub _ hv) hi
      have cr : Cross C x i := (mem_union.mp hi).elim (nu.1 _) (nv.1 _)
      refine ⟨i,union_subset_union (subset_insert _ _) (subset_insert _ _) hi,?_⟩
      rw [enter ht hx hu,enter ht hx hv]
      simpa [flip,ne_of_mem_of_not_mem bi hx,cr] using diff
  · exact split_cov ht hx ha hc
end
end AmplePair

theorem ample_pair_lift {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (ha : is_ample_class C)
    (B : Finset X) (M : Finset (Finset X)) (g : Finset X → X → Bool)
    (ht : AmplePair.Table C B M g) (x : X) (hx : x ∉ B)
    (hv : ∀ b : Bool, ∃ v ∈ C, v x = b) :
    ∃ (c : Finset X → Bool) (f : Finset X → X → Bool),
      AmplePair.LiftBits C B x M g c ∧
      AmplePair.Table C (insert x B) (AmplePair.New C x M g c) f ∧
      ∀ S ∈ M, ∀ i ∈ B, f S i = g S i := by
  classical
  obtain ⟨a,he⟩ := AmplePair.edge ha hv
  have ex : ∀ S, ∃ b, S ∈ M → AmplePair.Choice C B x S (g S) b := by
    intro S
    by_cases hs : S ∈ M
    · obtain ⟨b,hb⟩ := AmplePair.choose_bit (ht.free S hs) hx he
      exact ⟨b,fun _ => hb⟩
    exact ⟨false,fun h => (hs h).elim⟩
  choose c hc using ex
  refine ⟨c,AmplePair.Dec C x a g c,hc,AmplePair.one_step ht hx he hc,?_⟩
  intro S hs i hi
  rw [AmplePair.leave ht hx hs]
  simp [AmplePair.up,ne_of_mem_of_not_mem hi hx]
