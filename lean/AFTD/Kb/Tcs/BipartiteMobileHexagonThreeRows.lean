import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteHexagonHalfWidth
import AFTD.Kb.Tcs.BipartiteFreeHexagonSlide
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions
import AFTD.Kb.Tcs.CslibOmegaSequenceStepMk

/-!
# bipartite_mobile_hexagon_three_rows

Topic: graphs   Node: 13ba98edf076

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. Original argument in state/campaigns/brualdi_shen_eulerian_bipartite_four_cycles_trident.md, session 6.

Fix a support tiled by alternating rectangles except for one directed hexagon. For any three rows S and distinguished e in S, pivot the hexagon on occupied chords. One can reach either a hexagon meeting S at most once, or a free chord, even allowing an exception for chords in S whose column has no support on the two rows of S other than e.
-/

namespace LinkSquare.Paving.Trident
open DistantSwitch Finset LinkSquare.Paving.Slide LinkSquare.Paving.Stride
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {a b x h : Fin m} {p q y v : Fin n}
  {L G : Layout m n} {T : Pane m n} {g : Bool} {S : Finset (Fin m)}
  {U : Fin m → Fin n → Prop}

def Ring (a b x : Fin m) (p q y : Fin n) (i : Fin m) (u : Fin n) : Prop :=
  (u = p ∧ (i = a ∨ i = b)) ∨ (u = q ∧ (i = b ∨ i = x)) ∨
  (u = y ∧ (i = x ∨ i = a))

structure Frame (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop)
    (L : Layout m n) (g : Bool) (a b x : Fin m) (p q y : Fin n) : Prop where
  law : Lawful A L
  six : Six A L g a b x p q y
  cover : ∀ i u, U i u ↔ Ring a b x p q y i u ∨ ∃ T ∈ L, Appears T i u

def Step (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop)
    (L G : Layout m n) : Prop :=
  ∃ g a b x p q y, Frame A U L g a b x p q y ∧ A x p = g ∧
  ∃ T ∈ L, Appears T x p ∧ G = insert (x,b,p,q) (L.erase T)

abbrev Travel (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop) :=
  Relation.ReflTransGen (Step A U)

lemma Frame.rot (f : Frame A U L g a b x p q y) :
    Frame A U L g b x a q y p := by
  have e := f.six
  refine ⟨f.law,⟨e.bq,e.xq,e.xy,e.ay,e.ap,e.bp,e.fbq,e.fxq,e.fxy,e.fay,e.fap,e.fbp⟩,?_⟩
  intro i u
  rw [f.cover]
  unfold LinkSquare.Paving.Trident.Ring
  grind only

lemma Frame.flip (f : Frame A U L g a b x p q y) :
    Frame A U L (!g) b a x p y q := by
  have e := f.six
  refine ⟨f.law,⟨e.bp,by simpa using e.ap,e.ay,by simpa using e.xy,e.xq,by simpa using e.bq,
    e.fbp,e.fap,e.fay,e.fxy,e.fxq,e.fbq⟩,?_⟩
  intro i u
  rw [f.cover]
  unfold LinkSquare.Paving.Trident.Ring
  grind only

lemma Frame.ne (f : Frame A U L g a b x p q y) :
    a ≠ b ∧ b ≠ x ∧ a ≠ x ∧ p ≠ q ∧ q ≠ y ∧ p ≠ y := by
  have e := f.six
  exact ⟨by have := e.ap; have := e.bp; grind,
    by have := e.bq; have := e.xq; grind,
    by have := e.ay; have := e.xy; grind,
    by have := e.bp; have := e.bq; grind,
    by have := e.xq; have := e.xy; grind,
    by have := e.ap; have := e.ay; grind⟩

set_option maxHeartbeats 950000 in
lemma Frame.pivot (f : Frame A U L g a b x p q y) (s : A x p = g)
    (l : T ∈ L) (e : Appears T x p) (alt : Alt A x h p v)
    (hp : Appears T h p) (xv : Appears T x v) (hv : Appears T h v) :
    Frame A U (insert (x,b,p,q) (L.erase T)) g a h x p v y := by
  obtain ⟨ab,bx,ax,pq,qy,py⟩ := f.ne
  have w := f.six
  have al : Alt A x b p q := by
    rw [DistantSwitch.Alt,s,w.bp,w.xq,w.bq]
    simp
  have mv := turn_one f.law al l e w.fap w.fxq w.fbp w.fbq
  have hx := alt.ne.1.symm
  have hb : h ≠ b := by rintro rfl; exact w.fbp _ l hp
  have vp := alt.ne.2.1.symm
  have vq : v ≠ q := by rintro rfl; exact w.fxq _ l xv
  have na : A x v = (!g) := by rw [← s]; exact Bool.eq_not_iff.mpr alt.2.2.symm
  have nh : A h p = (!g) := by rw [← s]; exact Bool.eq_not_iff.mpr alt.1.symm
  have nh' : A h v = g := by
    rw [← Bool.not_not g,← nh]
    exact Bool.eq_not_iff.mpr alt.ne.2.2.symm
  refine ⟨mv.1,⟨w.ap,nh,nh',na,w.xy,w.ay,
    after_free (keep_free w.fap (erase_subset _ _)) (by simp [Appears,ax,ab]),
    after_free (freed f.law l hp) (by simp [Appears,hx,hb]),
    after_free (freed f.law l hv) (by simp [Appears,hx,hb]),
    after_free (freed f.law l xv) (by simp [Appears,vp,vq]),
    after_free (keep_free w.fxy (erase_subset _ _)) (by simp [Appears,py.symm,qy.symm]),
    after_free (keep_free w.fay (erase_subset _ _)) (by simp [Appears,ax,ab])⟩,?_⟩
  intro i u
  have erase : (∃ B ∈ L, Appears B i u) ↔ Appears T i u ∨ ∃ B ∈ L.erase T, Appears B i u := by
    simpa only [insert_erase l] using
      (show (∃ B ∈ insert T (L.erase T), Appears B i u) ↔
        Appears T i u ∨ ∃ B ∈ L.erase T, Appears B i u from by simp)
  have old : Appears T i u ↔ (i = x ∨ i = h) ∧ (u = p ∨ u = v) := by
    have er := e.1
    have ec := e.2
    have hr := hp.1
    have vc := xv.2
    unfold LinkSquare.Paving.Appears
    grind
  rw [f.cover,erase,old]
  simp only [Finset.exists_mem_insert,LinkSquare.Paving.Trident.Ring,Appears]
  grind only

open scoped Classical in
lemma row_two_dvd (f : Frame A U L g a b x p q y) (j : Fin m) :
    2 ∣ ∑ t, if U j t then (1 : ℕ) else 0 := by
  classical
  obtain ⟨ab,bx,ax,pq,qy,py⟩ := f.ne
  let R : Finset (Fin n) :=
    if j = a then {p,y} else if j = b then {p,q} else if j = x then {q,y} else ∅
  have ring_mem (t : Fin n) : t ∈ R ↔ LinkSquare.Paving.Trident.Ring a b x p q y j t := by
    by_cases ja : j = a
    · simp [R,LinkSquare.Paving.Trident.Ring,ja,ab,ax]
    by_cases jb : j = b
    · simp [R,LinkSquare.Paving.Trident.Ring,jb,ab.symm,bx]
    by_cases jx : j = x
    · simp [R,LinkSquare.Paving.Trident.Ring,jx,ax.symm,bx.symm]
    · simp [R,LinkSquare.Paving.Trident.Ring,ja,jb,jx]
  have ring_even : 2 ∣ R.card := by
    unfold R
    split_ifs <;> simp [Finset.card_insert_of_notMem,pq,qy,py]
  let cells (B : Pane m n) : Finset (Fin n) :=
    if j = B.1 ∨ j = B.2.1 then {B.2.2.1,B.2.2.2} else ∅
  have cells_mem (B : Pane m n) (t : Fin n) : t ∈ cells B ↔ Appears B j t := by
    by_cases e : j = B.1 ∨ j = B.2.1 <;> simp [cells,Appears,e]
  have tiles_even : 2 ∣ (L.biUnion cells).card := by
    rw [Finset.card_biUnion]
    · apply Finset.dvd_sum
      intro B l
      have ne := (f.law.1 B l).ne.2.1
      by_cases e : j = B.1 ∨ j = B.2.1 <;>
        simp [cells,e,Finset.card_insert_of_notMem,ne]
    · intro B hB C hC ne
      apply Finset.disjoint_left.mpr
      intro t e k
      exact ne (f.law.2 B hB C hC j t ((cells_mem B t).mp e) ((cells_mem C t).mp k))
  have splitD : (univ.filter (fun t => U j t)) = R ∪ L.biUnion cells := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
      Finset.mem_biUnion,ring_mem,cells_mem,f.cover]
  have disj : Disjoint R (L.biUnion cells) := by
    apply Finset.disjoint_left.mpr
    intro t e k
    obtain ⟨B,hB,h⟩ := Finset.mem_biUnion.mp k
    have free : FreeSite L j t := by
      rcases (ring_mem t).mp e with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
      · exact f.six.fap
      · exact f.six.fbp
      · exact f.six.fbq
      · exact f.six.fxq
      · exact f.six.fxy
      · exact f.six.fay
    exact free B hB ((cells_mem B t).mp h)
  rw [← Finset.card_filter,splitD,Finset.card_union_of_disjoint disj]
  exact dvd_add ring_even tiles_even

open scoped Classical in
lemma count_contradiction (f : Frame A U L g a b x p q y) (d e : Fin m)
    (deg : ∀ t, (Finset.univ.filter (fun i => U i t)).card =
      2 * ((if U d t then 1 else 0) + (if U e t then 1 else 0))) : False := by
  classical
  obtain ⟨ab,bx,ax,pq,qy,py⟩ := f.ne
  let D : Finset (Fin n × Fin m) := univ.filter (fun z => U z.2 z.1)
  have size : D.card = ∑ t, (univ.filter (fun i => U i t)).card := by
    simp only [D,Finset.card_filter,Fintype.sum_prod_type]
  have div : 4 ∣ D.card := by
    rw [size]
    simp_rw [deg]
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    change 2 * 2 ∣ _
    exact mul_dvd_mul (dvd_refl 2) (dvd_add (row_two_dvd f d) (row_two_dvd f e))
  let R : Finset (Fin n × Fin m) := {(p,a),(p,b),(q,b),(q,x),(y,x),(y,a)}
  have ring_mem (t : Fin n) (i : Fin m) :
      (t,i) ∈ R ↔ LinkSquare.Paving.Trident.Ring a b x p q y i t := by
    simp only [R,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      LinkSquare.Paving.Trident.Ring]
    tauto
  have ring_size : R.card = 6 := by
    simp [R,Finset.card_insert_of_notMem,ab,bx,ax.symm,pq,qy,py]
  let cells (B : Pane m n) : Finset (Fin n × Fin m) :=
    ({B.2.2.1,B.2.2.2} : Finset (Fin n)) ×ˢ ({B.1,B.2.1} : Finset (Fin m))
  have cells_mem (B : Pane m n) (t : Fin n) (i : Fin m) :
      (t,i) ∈ cells B ↔ Appears B i t := by
    simp only [cells,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,Appears]
    exact and_comm
  have tiles_size : (L.biUnion cells).card = L.card * 4 := by
    rw [Finset.card_biUnion]
    · calc
        _ = ∑ _B ∈ L, (4 : ℕ) := by
          apply Finset.sum_congr rfl
          intro B hB
          have e := (f.law.1 B hB).ne
          simp [cells,Finset.card_product,Finset.card_insert_of_notMem,e.1,e.2.1]
        _ = L.card * 4 := by simp
    · intro B hB C hC ne
      apply Finset.disjoint_left.mpr
      rintro ⟨t,i⟩ e k
      exact ne (f.law.2 B hB C hC i t ((cells_mem B t i).mp e) ((cells_mem C t i).mp k))
  have splitD : D = R ∪ L.biUnion cells := by
    ext ⟨t,i⟩
    simp only [D,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
      Finset.mem_biUnion,ring_mem,cells_mem,f.cover]
  have disj : Disjoint R (L.biUnion cells) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,i⟩ e k
    obtain ⟨B,hB,h⟩ := Finset.mem_biUnion.mp k
    have free : FreeSite L i t := by
      rcases (ring_mem t i).mp e with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
      · exact f.six.fap
      · exact f.six.fbp
      · exact f.six.fbq
      · exact f.six.fxq
      · exact f.six.fxy
      · exact f.six.fay
    exact free B hB ((cells_mem B t i).mp h)
  rw [splitD,Finset.card_union_of_disjoint disj,ring_size,tiles_size] at div
  omega


variable {F : Layout m n} {i j : Fin m} {t : Fin n}

def Crowd (S : Finset (Fin m)) (a b x : Fin m) : Prop :=
  (a ∈ S ∨ b ∈ S) ∧ (b ∈ S ∨ x ∈ S) ∧ (x ∈ S ∨ a ∈ S)

variable {d e0 : Fin m}

def Thin (S : Finset (Fin m)) (U : Fin m → Fin n → Prop) (e0 : Fin m) (p : Fin n) :=
  ∀ i ∈ S, U i p → i = e0

def Closed (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop)
    (F : Layout m n) (S : Finset (Fin m)) (e0 : Fin m) : Prop :=
  ∀ ⦃L⦄, Travel A U F L → ∀ ⦃g a b x p q y⦄, Frame A U L g a b x p q y →
    Crowd S a b x ∧ (FreeSite L x p → x ∈ S ∧ Thin S U e0 p)

def Fixed (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop)
    (F : Layout m n) (T : Pane m n) : Prop :=
  ∀ L, Travel A U F L → T ∈ L

def Live (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop)
    (F : Layout m n) (i : Fin m) (t : Fin n) : Prop :=
  U i t ∧ ∀ T, Fixed A U F T → ¬ Appears T i t

lemma triple (s : S.card = 3) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (sa : a ∈ S) (sb : b ∈ S) (sx : x ∈ S) :
    ∀ i ∈ S, i = a ∨ i = b ∨ i = x := by
  have eq : ({a,b,x} : Finset (Fin m)) = S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      grind only
    · simp [s,ab,ax,bx]
  rw [← eq]
  simp

lemma fourth (f : Frame A U L g a b x p q y)
    (l : T ∈ L) (hp : Appears T h p) :
    a ≠ h ∧ b ≠ h := by
  exact ⟨fun e => f.six.fap T l (e.symm ▸ hp),fun e => f.six.fbp T l (e.symm ▸ hp)⟩

lemma go (r : Travel A U F L) (f : Frame A U L g a b x p q y)
    (u : A x p = g) (l : T ∈ L) (e : Appears T x p) :
    Travel A U F (insert (x,b,p,q) (L.erase T)) ∧ ¬ Fixed A U F T := by
  have w : Travel A U F (insert (x,b,p,q) (L.erase T)) :=
    r.tail ⟨g,a,b,x,p,q,y,f,u,T,l,e,rfl⟩
  refine ⟨w,fun z => ?_⟩
  rcases mem_insert.mp (z _ w) with eq|mem
  · subst T
    exact f.six.fbp _ l ⟨.inr rfl,.inl rfl⟩
  · exact (notMem_erase _ _) mem

lemma door (c : Closed A U F S e0) (r : Travel A U F L)
    (f : Frame A U L g a b x p q y) :
    x ∉ S → ∃ T ∈ L, Appears T x p := by
  intro nx
  have op : ¬ FreeSite L x p := fun z => nx ((c r f).2 z).1
  unfold FreeSite at op
  push Not at op
  exact op

lemma outer (c : Closed A U F S e0) (r : Travel A U F L)
    (f : Frame A U L g a b x p q y) (nx : x ∉ S) :
    ∃ h ∈ S, a ≠ h ∧ b ≠ h ∧ ∃ T ∈ L, Appears T x p ∧ Appears T h p := by
  obtain ⟨T,l,e⟩ := door c r f nx
  obtain ⟨h,v,alt,hp,xv,hv⟩ := open_tile f.law l e
  have d := fourth f l hp
  refine ⟨h,?_,d.1,d.2,T,l,e,hp⟩
  by_cases u : A x p = g
  · exact (c (go r f u l e).1 (f.pivot u l e alt hp xv hv)).1.2.1.resolve_right nx
  · have z := Bool.eq_not_iff.mpr u
    exact (c (go r f.flip z l e).1 (f.flip.pivot z l e alt hp xv hv)).1.2.1.resolve_right nx

lemma lane (s : S.card = 3) (c : Closed A U F S e0) (r : Travel A U F L)
    (f : Frame A U L g a b x p q y) (u : A x p = g) (l : T ∈ L) (e : Appears T x p)
    (alt : Alt A x h p v) (hp : Appears T h p) (xv : Appears T x v) (hv : Appears T h v) :
    ∀ i ∈ S, i = a ∨ i = b ∨ i = x ∨ i = h := by
  have ⟨ab,bx,ax,_⟩ := f.ne
  have ⟨ah,bh⟩ := fourth f l hp
  have xh := alt.ne.1
  have cc := (c r f).1
  have w := (go r f u l e).1
  have f' := f.pivot u l e alt hp xv hv
  have dd := (c w f').1
  have block (nb : b ∉ S) (nh : h ∉ S) : False := by
    obtain ⟨i,si,xi,ai,B,lb,eb,ei⟩ := outer c r f.rot.rot nb
    obtain ⟨j,sj,xj,aj,D,ld,dh,dj⟩ := outer c w f'.rot.rot nh
    have eq : j = i := by
      have hu := triple s ax ai xi (cc.1.resolve_right nb) (cc.2.1.resolve_left nb) si j sj
      exact (hu.resolve_left aj.symm).resolve_left xj.symm
    subst j
    have bt : B ≠ T := by
      intro eq
      subst B
      exact f.six.fbp T l ⟨eb.1,e.2⟩
    have bd := f'.law.2 B (mem_insert_of_mem (mem_erase.mpr ⟨bt,lb⟩)) D ld i y ei dj
    subst D
    have bi : b ≠ i := fun z => nb (z.symm ▸ si)
    have hi : h ≠ i := fun z => nh (z.symm ▸ si)
    have u1 := eb.1
    have u2 := dh.1
    have u3 := ei.1
    grind only
  intro k sk
  by_contra! bad
  have na (sa : a ∈ S) (sb : b ∈ S) (sx : x ∈ S) :=
    triple s ab ax bx sa sb sx k sk
  have nb (sa : a ∈ S) (sb : b ∈ S) (sh : h ∈ S) :=
    triple s ab ah bh sa sb sh k sk
  have nd (sa : a ∈ S) (sx : x ∈ S) (sh : h ∈ S) :=
    triple s ax ah xh sa sx sh k sk
  have ne (sb : b ∈ S) (sx : x ∈ S) (sh : h ∈ S) :=
    triple s bx bh xh sb sx sh k sk
  unfold Crowd at cc dd
  grind only

lemma off_fixed {B : Pane m n} (c : Closed A U F S e0)
    (i0 : B.1 ∉ S) (i1 : B.2.1 ∉ S) (r : Travel A U F L) :
    B ∈ L ↔ B ∈ F := by
  induction r with
  | refl => rfl
  | @tail L G r st ih =>
    obtain ⟨g,a,b,x,p,q,y,f,u,T,l,e,rfl⟩ := st
    obtain ⟨h,v,alt,hp,xv,hv⟩ := open_tile f.law l e
    have fg := f.pivot u l e alt hp xv hv
    have fresh := (c (go r f u l e).1 fg).1.2.1
    have old := (c r f).1.2.1
    have bt : B ≠ T := by
      intro eq
      subst B
      have e1 := e.1
      have e2 := hp.1
      grind only
    have bn : B ≠ (x,b,p,q) := by
      intro eq
      subst B
      exact old.elim i1 i0
    simp only [mem_insert,mem_erase,bt,bn,false_or,ne_eq,not_false_eq_true,true_and,ih]

lemma touches (c : Closed A U F S e0) (r : Travel A U F L)
    (l : T ∈ L) (nf : ¬ Fixed A U F T) :
    T.1 ∈ S ∨ T.2.1 ∈ S := by
  by_contra! d
  exact nf fun _ w => (off_fixed c d.1 d.2 w).mpr ((off_fixed c d.1 d.2 r).mp l)

lemma trim (f : Frame A U F g a b x p q y) :
    ∃ J, Frame A (Live A U F) J g a b x p q y := by
  classical
  let J := F.filter fun T => ¬ Fixed A U F T
  have sub : J ⊆ F := filter_subset _ _
  have z := f.six
  refine ⟨J,lawful_sub f.law sub,⟨z.ap,z.bp,z.bq,z.xq,z.xy,z.ay,
    keep_free z.fap sub,keep_free z.fbp sub,keep_free z.fbq sub,keep_free z.fxq sub,
    keep_free z.fxy sub,keep_free z.fay sub⟩,?_⟩
  intro i u
  constructor
  · rintro ⟨ui,h⟩
    rcases (f.cover i u).mp ui with w|⟨T,l,e⟩
    · exact .inl w
    · exact .inr ⟨T,mem_filter.mpr ⟨l,fun fix => h T fix e⟩,e⟩
  · rintro (w|⟨T,l,e⟩)
    · refine ⟨(f.cover i u).mpr (.inl w),fun B fix => ?_⟩
      have t := fix F .refl
      rcases w with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
      · exact z.fap B t
      · exact z.fbp B t
      · exact z.fbq B t
      · exact z.fxq B t
      · exact z.fxy B t
      · exact z.fay B t
    · refine ⟨(f.cover i u).mpr (.inr ⟨T,sub l,e⟩),fun B fix eb => ?_⟩
      have eq := f.law.2 T (sub l) B (fix F .refl) i u e eb
      exact (mem_filter.mp l).2 (eq.symm ▸ fix)

lemma lost (f : Frame A U F g a b x p q y) (li : Live A U F i t) :
    ∃ L, Travel A U F L ∧ ∃ g a b x q y, Frame A U L g a b x t q y := by
  rcases (f.cover i t).mp li.1 with ring|⟨B,l,e⟩
  · rcases ring with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨_,.refl,_,_,_,_,_,_,f⟩
    · exact ⟨_,.refl,_,_,_,_,_,_,f.rot⟩
    · exact ⟨_,.refl,_,_,_,_,_,_,f.rot.rot⟩
  have lose : ¬ Fixed A U F B := fun z => li.2 B z e
  unfold Fixed at lose
  push Not at lose
  obtain ⟨L,r,nb⟩ := lose
  induction r with
  | refl => exact (nb l).elim
  | @tail L G r st ih =>
    by_cases lb : B ∈ L
    · obtain ⟨g',a',b',x',p',q',y',f',u,T,k,d,rfl⟩ := st
      have eq : B = T := by
        by_contra ne
        exact nb (mem_insert_of_mem (mem_erase.mpr ⟨ne,lb⟩))
      subst T
      obtain ⟨h,v,alt,hp,xv,hv⟩ := open_tile f'.law k d
      have tv : t = p' ∨ t = v := by
        have t0 := e.2
        have p0 := d.2
        have v0 := xv.2
        have ne := alt.ne.2.1
        grind only
      rcases tv with eq|eq
      · subst t
        exact ⟨_,r,_,_,_,_,_,_,f'⟩
      · subst t
        exact ⟨_,(go r f' u k d).1,_,_,_,_,_,_,(f'.pivot u k d alt hp xv hv).rot⟩
    · exact ih lb

open scoped Classical in
lemma live_four (s : S.card = 3) (c : Closed A U F S e0) (r : Travel A U F L)
    (f : Frame A U L g a b x p q y)
    (busy : ¬ FreeSite L x p) :
    (univ.filter fun i => Live A U F i p).card = 4 ∧ ∀ i ∈ S, Live A U F i p := by
  classical
  unfold FreeSite at busy
  push Not at busy
  obtain ⟨T,l,e⟩ := busy
  obtain ⟨h,v,alt,hp,xv,hv⟩ := open_tile f.law l e
  have ⟨ab,bx,ax,pq,_,py⟩ := f.ne
  have ⟨ah,bh⟩ := fourth f l hp
  have xh := alt.ne.1
  have cov : ∀ i ∈ S, i = a ∨ i = b ∨ i = x ∨ i = h := by
    by_cases u : A x p = g
    · exact lane s c r f u l e alt hp xv hv
    · intro i si
      exact or_left_comm.mp (lane s c r f.flip (Bool.eq_not_iff.mpr u) l e alt hp xv hv i si)
  have nf : ¬ Fixed A U F T := by
    by_cases u : A x p = g
    · exact (go r f u l e).2
    · exact (go r f.flip (Bool.eq_not_iff.mpr u) l e).2
  have donor (j) (app : Appears T j p) : Live A U F j p := by
    refine ⟨(f.cover j p).mpr (.inr ⟨T,l,app⟩),fun D fix other => ?_⟩
    have z := f.law.2 T l D (fix L r) j p app other
    exact nf (z.symm ▸ fix)
  have uniq (B) (lb : B ∈ L) (i) (app : Appears B i p) (nb : ¬ Fixed A U F B) : B = T := by
    have hit : ∃ j ∈ S, Appears B j p := by
      rcases touches c r lb nb with w|w
      · exact ⟨_,w,.inl rfl,app.2⟩
      · exact ⟨_,w,.inr rfl,app.2⟩
    obtain ⟨j,sj,ap⟩ := hit
    rcases cov j sj with rfl|rfl|rfl|rfl
    · exact (f.six.fap B lb ap).elim
    · exact (f.six.fbp B lb ap).elim
    · exact f.law.2 _ lb _ l _ _ ap e
    · exact f.law.2 _ lb _ l _ _ ap hp
  have eq : (univ.filter fun i => Live A U F i p) = {a,b,x,h} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro live
      rcases (f.cover i p).mp live.1 with ring|⟨B,lb,ap⟩
      · unfold LinkSquare.Paving.Trident.Ring at ring
        grind only
      · have z := uniq _ lb _ ap (fun fx => live.2 _ fx ap)
        subst B
        have t1 := ap.1
        have t2 := e.1
        have t3 := hp.1
        grind only
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨(f.cover _ _).mpr (.inl (.inl ⟨rfl,.inl rfl⟩)),fun B fix => f.six.fap B (fix L r)⟩
      · exact ⟨(f.cover _ _).mpr (.inl (.inl ⟨rfl,.inr rfl⟩)),fun B fix => f.six.fbp B (fix L r)⟩
      · exact donor _ e
      · exact donor _ hp
  constructor
  · simp [eq,ab,bx,ax,ah,bh,xh]
  · intro i si
    have mem : i ∈ univ.filter (fun i => Live A U F i p) := by
      rw [eq]
      simpa only [mem_insert,mem_singleton] using cov i si
    exact (mem_filter.mp mem).2

open scoped Classical in
lemma live_two (c : Closed A U F S e0) (r : Travel A U F L)
    (f : Frame A U L g a b x p q y) (sd : d ∈ S) (de : d ≠ e0)
    (gap : FreeSite L x p) :
    (univ.filter fun i => Live A U F i p).card = 2 ∧
      Live A U F e0 p ∧ ¬ Live A U F d p := by
  classical
  have th := ((c r f).2 gap).2
  have la : Live A U F a p :=
    ⟨(f.cover a p).mpr (.inl (.inl ⟨rfl,.inl rfl⟩)),fun B fix => f.six.fap B (fix L r)⟩
  have lb : Live A U F b p :=
    ⟨(f.cover b p).mpr (.inl (.inl ⟨rfl,.inr rfl⟩)),fun B fix => f.six.fbp B (fix L r)⟩
  have z : e0 = a ∨ e0 = b := by
    rcases (c r f).1.1 with sa|sb
    · exact .inl (th a sa la.1).symm
    · exact .inr (th b sb lb.1).symm
  have le : Live A U F e0 p := z.elim (fun eq => eq.symm ▸ la) (fun eq => eq.symm ▸ lb)
  refine ⟨?_,le,fun w => de (th d sd w.1)⟩
  have eq : (univ.filter fun i => Live A U F i p) = {a,b} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro li
      rcases (f.cover i p).mp li.1 with ring|⟨B,l,app⟩
      · have ⟨_,_,_,pq,_,py⟩ := f.ne
        unfold LinkSquare.Paving.Trident.Ring at ring
        grind only
      · have hit : ∃ j ∈ S, Appears B j p := by
          rcases touches c r l (fun fx => li.2 _ fx app) with w|w
          · exact ⟨_,w,.inl rfl,app.2⟩
          · exact ⟨_,w,.inr rfl,app.2⟩
        obtain ⟨j,sj,ap⟩ := hit
        have je := th j sj ((f.cover j p).mpr (.inr ⟨B,l,ap⟩))
        rcases z with za|zb
        · exact (f.six.fap B l ((je.trans za) ▸ ap)).elim
        · exact (f.six.fbp B l ((je.trans zb) ▸ ap)).elim
    · rintro (rfl|rfl)
      · exact la
      · exact lb
  simp [eq,f.ne.1]

lemma escape (s : S.card = 3) (se : e0 ∈ S)
    (f : Frame A U F g a b x p q y) : ¬ Closed A U F S e0 := by
  classical
  intro c
  have more : ∃ d ∈ S, d ≠ e0 := by
    by_contra! b
    have sm : S ⊆ {e0} := fun i si => mem_singleton.mpr (b i si)
    have lo := card_le_card sm
    simp [s] at lo
  obtain ⟨d,sd,de⟩ := more
  obtain ⟨J,z⟩ := trim f
  apply count_contradiction z d e0
  intro t
  by_cases h : ∃ i, Live A U F i t
  · obtain ⟨i,u⟩ := h
    obtain ⟨L,r,g',a',b',x',q',y',v⟩ := lost f u
    by_cases gap : FreeSite L x' t
    · obtain ⟨sz,l,n⟩ := live_two c r v sd de gap
      simp [sz,l,n]
    · obtain ⟨sz,l⟩ := live_four s c r v gap
      simp [sz,l _ sd,l _ se]
  · push Not at h
    simp [h]

end LinkSquare.Paving.Trident

open LinkSquare.Paving LinkSquare.Paving.Trident in
/-- Fix a support tiled by alternating rectangles except for one directed hexagon. For any three rows S and distinguished e in S, pivot the hexagon on occupied chords. One can reach either a hexagon meeting S at most once, or a free chord, even allowing an exception for chords in S whose column has no support on the two rows of S other than e. -/
theorem bipartite_mobile_hexagon_three_rows {m n : ℕ} {A : Fin m → Fin n → Bool}
    {U : Fin m → Fin n → Prop} {L : Layout m n} {g : Bool} {a b x : Fin m}
    {p q y : Fin n} {S : Finset (Fin m)} {e : Fin m} (s : S.card = 3) (se : e ∈ S)
    (f : Frame A U L g a b x p q y) :
    ∃ G, Travel A U L G ∧ ∃ g' i j k u v w, Frame A U G g' i j k u v w ∧
      (¬ Crowd S i j k ∨ (FreeSite G k u ∧ ¬ (k ∈ S ∧ Thin S U e u))) := by
  classical
  by_contra bad
  apply escape s se f
  intro G r g' i j k u v w z
  constructor
  · by_contra notcrowd
    exact bad ⟨G,r,_,_,_,_,_,_,_,z,.inl notcrowd⟩
  · intro free
    by_contra nh
    exact bad ⟨G,r,_,_,_,_,_,_,_,z,.inr ⟨free,nh⟩⟩
