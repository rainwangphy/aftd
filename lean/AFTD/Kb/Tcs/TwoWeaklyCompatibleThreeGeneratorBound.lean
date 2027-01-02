import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_three_generator_bound

Topic: combinatorics   Node: 82615a079166

Provenance: helper lemma. OP-3554. The private trace obstruction from arXiv:2612.01710, section 2. The three-tag generator argument comes from IN-3552 experiments 101611, 101616 and 101618, which test when a simple inclusion order can fail.

Let S be a 2-weakly compatible family on n labels and let X and P be disjoint subsets of the labels, with P of size three. For a tag p in P, consider the family of intersections with X of all represented sides having exactly p among the tags. Either shore of a split in S is represented. A pair generates a member of the trace family if it lies in that member and every member containing the pair contains that member. Let E be any nonempty collection of pairs of X such that, at each of the three tags, every pair in E is the unique generating pair of some member of that trace family. Then |E|+1 ≤ 3|X|.
-/

set_option maxHeartbeats 2400000
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

def Word (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) (p : Fin n) (B : Finset (Fin n)) :=
  B ⊆ X ∧ ∃ W, Side S W ∧ W ∩ X = B ∧ W ∩ P = {p}

structure Model (S E : Finset (Finset (Fin n))) (X P : Finset (Fin n))
    (H : Fin n → Finset (Fin n) → Finset (Fin n)) : Prop where
  ok : split_sides_two_weakly_compatible S
  size : P.card = 3
  dis : Disjoint X P
  pair : ∀ e ∈ E, e.card = 2
  sub : ∀ e ∈ E, e ⊆ X
  word : ∀ e ∈ E, ∀ p ∈ P, Word S X P p (H p e)
  core : ∀ e ∈ E, ∀ p ∈ P, e ⊆ H p e
  least : ∀ e ∈ E, ∀ p ∈ P, ∀ B, Word S X P p B → e ⊆ B → H p e ⊆ B
  inj : ∀ p ∈ P, Set.InjOn (H p) (E : Set (Finset (Fin n)))
  missing : ∀ e ∈ E, ∀ p ∈ P, ∀ x ∈ e, ∀ z ∈ H p e, z ∉ e →
    ∃ B, Word S X P p B ∧ z ∈ B ∧ x ∉ B ∧ e.erase x ⊆ B

def Next (P : Finset (Fin n)) (H : Fin n → Finset (Fin n) → Finset (Fin n))
    (e f : Finset (Fin n)) :=
  (∀ p ∈ P, H p e ⊂ H p f) ∧ ∃ x ∈ f, ∀ p ∈ P, x ∈ H p e

def Free (E : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (H : Fin n → Finset (Fin n) → Finset (Fin n)) (e : Finset (Fin n)) (x : Fin n) :=
  ¬ ∃ f ∈ E, Next P H f e ∧ ∀ p ∈ P, x ∈ H p f

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

lemma Word.view (a : Word S X P p B) :
    ∃ W, Side S W ∧ (∀ x ∈ X, x ∈ W ↔ x ∈ B) ∧ (∀ x ∈ P, x ∈ W ↔ x = p) := by
  obtain ⟨_,W,w,e,l⟩ := a
  refine ⟨_,w,?_,?_⟩
  · intro x hx
    rw [← e,mem_inter,and_iff_left hx]
  intro x hx
  rw [← mem_singleton,← l,mem_inter,and_iff_left hx]

lemma Model.two (m : Model S E X P H) (hp : p ∈ P) :
    ∃ q ∈ P, ∃ r ∈ P, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  obtain ⟨q,r,d,l⟩ := card_eq_two.mp
    (show (P.erase p).card = 2 by rw [card_erase_of_mem hp,m.size])
  obtain ⟨qp,hq⟩ := mem_erase.mp (show q ∈ P.erase p by rw [l]; simp)
  obtain ⟨rp,hr⟩ := mem_erase.mp (show r ∈ P.erase p by rw [l]; simp)
  exact ⟨q,hq,r,hr,qp.symm,rp.symm,d⟩

lemma Model.other (m : Model S E X P H) (he : e ∈ E) (hx : x ∈ e) :
    ∃ y ∈ e, y ≠ x ∧ e = {x,y} := by
  obtain ⟨y,z,d,l⟩ := card_eq_two.mp (m.pair e he)
  rw [l] at hx ⊢
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with a|a
  · subst x; exact ⟨z,by simp,d.symm,rfl⟩
  subst x
  exact ⟨y,by simp,d,by ext t; simp [or_comm]⟩

lemma Model.collision {D L : Finset (Fin n)} (m : Model S E X P H)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (b : Word S X P p B) (c : Word S X P p C) (d : Word S X P q D) (l : Word S X P r L)
    (xb : x ∈ B) (xc : x ∈ C) (xd : x ∉ D) (xl : x ∉ L)
    (ub : u ∈ B) (uc : u ∉ C) (ud : u ∈ D) (ul : u ∈ L)
    (vb : v ∉ B) (vc : v ∈ C) (vd : v ∈ D) (vl : v ∈ L) : False := by
  have xx := b.1 xb
  have uu := d.1 ud
  have vv := l.1 vl
  obtain ⟨W,a,ax,ap⟩ := b.view
  obtain ⟨Y,g,gx,gp⟩ := c.view
  obtain ⟨Z,j,jx,jp⟩ := d.view
  obtain ⟨U,k,kx,kp⟩ := l.view
  have out {z : Fin n} {R : Finset (Fin n)} (h : z ∈ R) : z ∉ Rᶜ := fun t => mem_compl.mp t h
  exact four m.ok (ne_of_mem_of_not_mem xx (disjoint_left.mp m.dis.symm hp)) a g j.flip k.flip
    ((ax x xx).mpr xb) ((gx x xx).mpr xc)
    (mem_compl.mpr fun h => xd ((jx x xx).mp h)) (mem_compl.mpr fun h => xl ((kx x xx).mp h))
    ((ap p hp).mpr rfl) ((gp p hp).mpr rfl)
    (mem_compl.mpr fun h => pq ((jp p hp).mp h)) (mem_compl.mpr fun h => pr ((kp p hp).mp h))
    ((ax u uu).mpr ub) (fun h => uc ((gx u uu).mp h)) (out ((jx u uu).mpr ud)) (out ((kx u uu).mpr ul))
    (fun h => vb ((ax v vv).mp h)) ((gx v vv).mpr vc) (out ((jx v vv).mpr vd)) (out ((kx v vv).mpr vl))
    (fun h => pr ((ap r hr).mp h).symm) (fun h => pr ((gp r hr).mp h).symm)
    (mem_compl.mpr fun h => qr ((jp r hr).mp h).symm) (out ((kp r hr).mpr rfl))
    (fun h => pq ((ap q hq).mp h).symm) (fun h => pq ((gp q hq).mp h).symm)
    (out ((jp q hq).mpr rfl)) (mem_compl.mpr fun h => qr ((kp q hq).mp h))

lemma Model.fork {D L : Finset (Fin n)} (m : Model S E X P H)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (b : Word S X P p B) (c : Word S X P p C) (d : Word S X P q D) (l : Word S X P r L)
    (xy : x ≠ y) (xb : x ∈ B) (xc : x ∈ C) (xd : x ∈ D) (xl : x ∈ L)
    (yb : y ∈ B) (yc : y ∈ C) (yd : y ∈ D) (yl : y ∈ L)
    (ub : u ∈ B) (uc : u ∉ C) (ud : u ∉ D) (ul : u ∉ L)
    (vb : v ∉ B) (vc : v ∈ C) (vd : v ∉ D) (vl : v ∉ L) : False := by
  have xx := b.1 xb
  have yy := c.1 yc
  have uu := b.1 ub
  have vv := c.1 vc
  obtain ⟨W,a,ax,ap⟩ := b.view
  obtain ⟨Y,g,gx,gp⟩ := c.view
  obtain ⟨Z,j,jx,jp⟩ := d.view
  obtain ⟨U,k,kx,kp⟩ := l.view
  exact four m.ok xy a g j k
    ((ax x xx).mpr xb) ((gx x xx).mpr xc) ((jx x xx).mpr xd) ((kx x xx).mpr xl)
    ((ax y yy).mpr yb) ((gx y yy).mpr yc) ((jx y yy).mpr yd) ((kx y yy).mpr yl)
    ((ax u uu).mpr ub) (fun h => uc ((gx u uu).mp h)) (fun h => ud ((jx u uu).mp h))
      (fun h => ul ((kx u uu).mp h))
    (fun h => vb ((ax v vv).mp h)) ((gx v vv).mpr vc) (fun h => vd ((jx v vv).mp h))
      (fun h => vl ((kx v vv).mp h))
    (fun h => pq ((ap q hq).mp h).symm) (fun h => pq ((gp q hq).mp h).symm) ((jp q hq).mpr rfl)
      (fun h => qr ((kp q hq).mp h))
    (fun h => pr ((ap r hr).mp h).symm) (fun h => pr ((gp r hr).mp h).symm)
      (fun h => qr ((jp r hr).mp h).symm) ((kp r hr).mpr rfl)

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

lemma Model.also (m : Model S E X P H) (he : e ∈ E) (hp : p ∈ P) (hq : q ∈ P)
    (ht : t ∈ P) (pq : p ≠ q) (zp : z ∉ H p e) (zt : z ∈ H t e) : z ∈ H q e := by
  by_contra zq
  have tp : t ≠ p := fun a => zp (a ▸ zt)
  have tq : t ≠ q := fun a => zq (a ▸ zt)
  have ze : z ∉ e := fun g => zp (m.core _ he _ hp g)
  obtain ⟨x,y,xy,w⟩ := card_eq_two.mp (m.pair _ he)
  have xe : x ∈ e := by rw [w]; simp
  have ye : y ∈ e := by rw [w]; simp
  obtain ⟨B,b,zb,yb,sb⟩ := m.missing _ he _ ht y ye z zt ze
  obtain ⟨C,c,zc,xc,sc⟩ := m.missing _ he _ ht x xe z zt ze
  exact m.collision ht hp hq tp tq pq b c (m.word _ he _ hp) (m.word _ he _ hq)
    zb zc zp zq (sb (mem_erase.mpr ⟨xy,xe⟩)) xc (m.core _ he _ hp xe) (m.core _ he _ hq xe)
    yb (sc (mem_erase.mpr ⟨xy.symm,ye⟩)) (m.core _ he _ hp ye) (m.core _ he _ hq ye)

lemma Model.tie (m : Model S E X P H) (he : e ∈ E) (hp : p ∈ P) (ht : t ∈ P)
    (zp : z ∉ H p e) (zt : z ∈ H t e) (c : Word S X P p C) (zc : z ∈ C)
    (xe : x ∈ e) (xc : x ∈ C) : e ⊆ C := by
  intro y ye
  by_contra yc
  have xy := ne_of_mem_of_not_mem xc yc
  obtain ⟨q,hq,r,hr,pq,pr,qr⟩ := m.two hp
  have ze : z ∉ e := fun g => zp (m.core _ he _ hp g)
  obtain ⟨D,d,zd,xd,sd⟩ := m.missing _ he _ hq x xe z (m.also he hp hq ht pq zp zt) ze
  obtain ⟨L,l,zl,xl,sl⟩ := m.missing _ he _ hr x xe z (m.also he hp hr ht pr zp zt) ze
  exact m.collision hp hq hr pq pr qr (m.word _ he _ hp) c d l
    (m.core _ he _ hp xe) xc xd xl (m.core _ he _ hp ye) yc
    (sd (mem_erase.mpr ⟨xy.symm,ye⟩)) (sl (mem_erase.mpr ⟨xy.symm,ye⟩)) zp zc zd zl

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

lemma Model.escape (m : Model S E X P H) (he : e ∈ E) (hf : f ∈ E) (hp : p ∈ P)
    (uf : u ∈ f) (all : ∀ t ∈ P, u ∈ H t e) (sub : H p e ⊂ H p f)
    (vf : v ∈ f) (vu : v ≠ u) : ∀ t ∈ P, v ∉ H t e := by
  have pair : f = {u,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨uf,singleton_subset_iff.mpr vf⟩)
    simp [m.pair _ hf,Ne.symm vu]
  have no : v ∉ H p e := by
    intro haveV
    apply sub.2
    apply m.least f hf p hp _ (m.word _ he _ hp)
    rw [pair]
    exact insert_subset_iff.mpr ⟨all p hp,singleton_subset_iff.mpr haveV⟩
  obtain ⟨x,xe,off⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u} : Finset (Fin n)).card < e.card by rw [card_singleton,m.pair _ he]; decide)
  have xmem := m.core e he p hp xe
  have bad : x ∉ f := by
    have xv := ne_of_mem_of_not_mem xmem no
    rw [pair]
    simp only [mem_insert,mem_singleton]
    exact fun h => h.elim (fun a => off (mem_singleton.mpr a)) xv
  obtain ⟨C,c,xc,uc,k⟩ := m.missing _ hf _ hp _ uf _ (sub.1 xmem) bad
  have vc := k (mem_erase.mpr ⟨vu,vf⟩)
  intro t ht ve
  have le := m.tie he hp ht no ve c vc xe xc
  exact uc (m.least e he p hp _ c le (all p hp))

lemma Model.adj (m : Model S E X P H) (e) (he : e ∈ E) (f) (hf : f ∈ E) (x)
    (xe : x ∈ e) (xf : x ∈ f) (hp : p ∈ P) (sub : H p e ⊂ H p f) : Next P H e f := by
  have all (t) (ht : t ∈ P) := m.core e he _ ht xe
  obtain ⟨v,vf,vx,_⟩ := m.other hf xf
  have outside := m.escape he hf hp xf all sub vf vx
  refine ⟨?_,x,xf,all⟩
  intro t ht
  have le : e ⊆ H t f := by
    intro y ye
    by_contra bad
    have sub' := m.tie hf ht hp bad (sub.1 (m.core e he p hp ye))
      (m.word e he t ht) (m.core _ he _ ht ye) xf (all t ht)
    exact outside t ht (sub' vf)
  exact ⟨m.least e he t ht _ (m.word _ hf _ ht) le,fun u =>
    outside t ht (u (m.core _ hf _ ht vf))⟩

lemma Model.linear (m : Model S E X P H) (he : e ∈ E) (hf : f ∈ E) (hg : g ∈ E)
    (a : Next P H e f) (b : Next P H e g) (ne : f ≠ g) (hp : p ∈ P) :
    H p f ⊂ H p g ∨ H p g ⊂ H p f := by
  have diff : H p f ≠ H p g := fun w => ne (m.inj p hp hf hg w)
  by_cases s : f ⊆ H p g
  · have le := m.least f hf p hp _ (m.word _ hg _ hp) s
    exact .inl ⟨le,fun h => diff (Subset.antisymm le h)⟩
  by_cases l : g ⊆ H p f
  · have le := m.least g hg p hp _ (m.word _ hf _ hp) l
    exact .inr ⟨le,fun h => diff (Subset.antisymm h le)⟩
  obtain ⟨u,uf,ug⟩ := not_subset.mp s
  obtain ⟨v,vg,vf⟩ := not_subset.mp l
  obtain ⟨af,w,wf,wa⟩ := a
  obtain ⟨ag,z,zg,za⟩ := b
  have missU := m.escape he hf hp wf wa (af p hp) uf
    (Ne.symm (ne_of_mem_of_not_mem ((ag p hp).1 (wa p hp)) ug))
  have missV := m.escape he hg hp zg za (ag p hp) vg
    (Ne.symm (ne_of_mem_of_not_mem ((af p hp).1 (za p hp)) vf))
  obtain ⟨q,hq,r,hr,pq,pr,qr⟩ := m.two hp
  obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp (m.pair e he)
  have xe : x ∈ e := by rw [eq]; simp
  have ye : y ∈ e := by rw [eq]; simp
  have xp := m.core e he p hp xe
  have yp := m.core e he p hp ye
  exact (m.fork hp hq hr pq pr qr (m.word _ hf _ hp) (m.word _ hg _ hp)
    (m.word _ he _ hq) (m.word _ he _ hr) xy
    ((af _ hp).1 xp) ((ag _ hp).1 xp) (m.core _ he _ hq xe) (m.core _ he _ hr xe)
    ((af _ hp).1 yp) ((ag _ hp).1 yp) (m.core _ he _ hq ye) (m.core _ he _ hr ye)
    (m.core _ hf _ hp uf) ug (missU _ hq) (missU _ hr)
    vf (m.core _ hg _ hp vg) (missV _ hq) (missV _ hr)).elim

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

lemma Model.up (m : Model S E X P H) (he : e ∈ E) (hf : f ∈ E) (hg : g ∈ E)
    (a : Next P H e f) (b : Next P H e g) (ne : f ≠ g) (hp : p ∈ P)
    (l : H p f ⊂ H p g) : Next P H f g := by
  obtain ⟨u,ug,ue⟩ := b.2
  have uf (t) (ht : t ∈ P) := (a.1 t ht).1 (ue t ht)
  obtain ⟨v,vg,vu,_⟩ := m.other hg ug
  have miss := m.escape hf hg hp ug uf l vg vu
  refine ⟨?_,u,ug,uf⟩
  intro t ht
  rcases m.linear he hf hg a b ne ht with x|x
  · exact x
  exact (miss t ht (x.1 (m.core g hg t ht vg))).elim

lemma Model.branch (m : Model S E X P H) (hp : p ∈ P)
    (e) (he : e ∈ E) (f) (hf : f ∈ E) (g) (hg : g ∈ E)
    (a : Next P H e f) (b : Next P H e g) (ne : f ≠ g) : Next P H f g ∨ Next P H g f := by
  rcases m.linear he hf hg a b ne hp with l|l
  · exact .inl (m.up he hf hg a b ne hp l)
  exact .inr (m.up he hg hf b a ne.symm hp l)

def Generates (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) (p : Fin n)
    (B e : Finset (Fin n)) : Prop :=
  e.card = 2 ∧ e ⊆ B ∧ ∀ C, Word S X P p C → e ⊆ C → B ⊆ C

def Forced (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) (p : Fin n)
    (e : Finset (Fin n)) : Prop :=
  ∃ B, Word S X P p B ∧ Generates S X P p B e ∧
    ∀ f, Generates S X P p B f → f = e

lemma build (ok : split_sides_two_weakly_compatible S) (size : P.card = 3) (dis : Disjoint X P)
    (good : ∀ p ∈ P, ∀ e ∈ E, Forced S X P p e) : ∃ H, Model S E X P H := by
  classical
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
  unfold Forced at good
  choose! H word gen only using good
  refine ⟨H,ok,size,dis,fun e he => (gen p hp e he).1,
    fun e he => (gen p hp e he).2.1.trans (word p hp e he).1,
    fun e he t ht => word t ht e he, fun e he t ht => (gen t ht e he).2.1,
    fun e he t ht => (gen t ht e he).2.2,?_,?_⟩
  · intro t ht e he f hf eq
    exact only t ht f hf e (by rw [← eq]; exact gen t ht e he)
  intro e he t ht x xe z ze out
  by_contra! miss
  let D := insert z (e.erase x)
  have sub : D ⊆ H t e := insert_subset_iff.mpr
    ⟨ze,(erase_subset x e).trans (gen t ht e he).2.1⟩
  have genD : Generates S X P t (H t e) D := by
    refine ⟨?_,sub,?_⟩
    · rw [show D = insert z (e.erase x) by rfl,
        card_insert_of_notMem (fun h => out (erase_subset x e h)),card_erase_of_mem xe,
        (gen t ht e he).1]
    intro C c v
    have keep : e.erase x ⊆ C := fun a ha => v (mem_insert_of_mem ha)
    have xc : x ∈ C := by
      by_contra no
      exact miss C c (v (mem_insert_self _ _)) no keep
    apply (gen t ht e he).2.2 C c
    rw [← insert_erase xe]
    exact insert_subset_iff.mpr ⟨xc,keep⟩
  have zd : z ∈ D := mem_insert_self _ _
  exact out ((only t ht e he D genD) ▸ zd)

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
open scoped Classical
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

/-- At a free incidence the second label of the edge is private among
all the free incidences at the same label. -/
lemma Model.width (m : Model S E X P H) (hp : p ∈ P)
    (adj : ∀ e ∈ E, ∀ f ∈ E, ∀ x ∈ e, x ∈ f → H p e ⊂ H p f → Next P H e f)
    (x) (hx : x ∈ X) : (E.filter fun e => x ∈ e ∧ Free E P H e x).card ≤ 3 := by
  let D := E.filter fun e => x ∈ e ∧ Free E P H e x
  have other {e : Finset (Fin n)} (he : e ∈ D) : ∃ y ∈ e, y ≠ x := by
    obtain ⟨y,ye,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset (Fin n)).card < e.card by
        rw [card_singleton,m.pair e (mem_filter.mp he).1]; decide)
    exact ⟨y,ye,fun eq => out (mem_singleton.mpr eq)⟩
  have expose {e : Finset (Fin n)} (he : e ∈ D) :
      ∃ W, Side S W ∧ x ∈ W ∧ p ∈ W ∧
        ∀ f ∈ D, ∀ y ∈ f, y ≠ x → (y ∈ W ↔ f = e) := by
    obtain ⟨ee,xe,free⟩ := mem_filter.mp he
    have w := m.word e ee p hp
    obtain ⟨W,s,wx,wp⟩ := w.2
    have view {y : Fin n} (hy : y ∈ X) : y ∈ W ↔ y ∈ H p e := by
      rw [← wx,mem_inter,and_iff_left hy]
    have pw : p ∈ W ∩ P := by rw [wp]; simp
    refine ⟨W,s,(view hx).mpr (m.core e ee p hp xe),(mem_inter.mp pw).1,?_⟩
    intro f hf y yf yx
    obtain ⟨ef,xf,_⟩ := mem_filter.mp hf
    rw [view (m.sub f ef yf)]
    constructor
    · intro mem
      have pair : ({x,y} : Finset (Fin n)) = f :=
        eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨xf,singleton_subset_iff.mpr yf⟩)
          (by rw [m.pair f ef]; simp [yx.symm])
      have sub : f ⊆ H p e := pair.symm.subset.trans
        (insert_subset_iff.mpr ⟨m.core e ee p hp xe,singleton_subset_iff.mpr mem⟩)
      have le := m.least f ef p hp _ w sub
      by_contra diff
      have lt : H p f ⊂ H p e :=
        ⟨le,fun rev => diff (m.inj p hp ef ee (Subset.antisymm le rev))⟩
      exact free ⟨f,ef,adj f ef e ee x xf xe lt,fun t ht => m.core f ef t ht xf⟩
    intro eq
    subst f
    exact m.core e ee p hp yf
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 4 ≤ D.card from big)
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := card_eq_four.mp sz
  have ha : a ∈ D := sub (by rw [eq]; simp)
  have hb : b ∈ D := sub (by rw [eq]; simp)
  have hc : c ∈ D := sub (by rw [eq]; simp)
  have hd : d ∈ D := sub (by rw [eq]; simp)
  obtain ⟨i,ia,ix⟩ := other ha
  obtain ⟨j,jb,jx⟩ := other hb
  obtain ⟨k,kc,kx⟩ := other hc
  obtain ⟨l,ld,lx⟩ := other hd
  obtain ⟨U,su,xu,pu,eu⟩ := expose ha
  obtain ⟨V,sv,xv,pv,ev⟩ := expose hb
  obtain ⟨W,sw,xw,pw,ew⟩ := expose hc
  obtain ⟨Z,sz,xz,pz,ez⟩ := expose hd
  exact four (p := x) (q := p) (a := i) (b := j) (c := k) (d := l)
    m.ok (ne_of_mem_of_not_mem hx (disjoint_left.mp m.dis.symm hp)) su sv sw sz
    xu xv xw xz pu pv pw pz
    ((eu a ha i ia ix).mpr rfl) (fun h => ab ((ev a ha i ia ix).mp h))
    (fun h => ac ((ew a ha i ia ix).mp h)) (fun h => ad ((ez a ha i ia ix).mp h))
    (fun h => ab ((eu b hb j jb jx).mp h).symm) ((ev b hb j jb jx).mpr rfl)
    (fun h => bc ((ew b hb j jb jx).mp h)) (fun h => bd ((ez b hb j jb jx).mp h))
    (fun h => ac ((eu c hc k kc kx).mp h).symm) (fun h => bc ((ev c hc k kc kx).mp h).symm)
    ((ew c hc k kc kx).mpr rfl) (fun h => cd ((ez c hc k kc kx).mp h))
    (fun h => ad ((eu d hd l ld lx).mp h).symm) (fun h => bd ((ev d hd l ld lx).mp h).symm)
    (fun h => cd ((ew d hd l ld lx).mp h).symm) ((ez d hd l ld lx).mpr rfl)

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
open scoped Classical
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

/-- A nonfree incidence chooses a largest predecessor carrying its label.
No two incidences can choose the same predecessor. -/
lemma Model.count (m : Model S E X P H) (hp : p ∈ P)
    (branch : ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, Next P H e f → Next P H e g → f ≠ g →
      Next P H f g ∨ Next P H g f)
    (width : ∀ x ∈ X, (E.filter fun e => x ∈ e ∧ Free E P H e x).card ≤ 3)
    (ne : E.Nonempty) : E.card + 1 ≤ 3 * X.card := by
  let A := (E ×ˢ X).filter (fun z => z.2 ∈ z.1)
  let free (z : Finset (Fin n) × Fin n) := Free E P H z.1 z.2
  let D := A.filter fun z => ¬free z
  have total : A.card = E.card * 2 := by
    calc
      A.card = ∑ _ ∈ E, (2 : ℕ) := by
        unfold A
        rw [Finset.card_filter,sum_product]
        refine sum_congr rfl ?_
        intro e he
        change (∑ x ∈ X, if x ∈ e then (1 : ℕ) else 0) = 2
        rw [← Finset.card_filter,filter_mem_eq_inter,inter_eq_right.mpr (m.sub e he),m.pair e he]
      _ = E.card * 2 := by simp
  have small : (A.filter free).card ≤ 3 * X.card := by
    calc
      (A.filter free).card ≤ ∑ _ ∈ X, (3 : ℕ) := by
        unfold A
        rw [filter_filter,Finset.card_filter,sum_product_right]
        refine sum_le_sum ?_
        intro x hx
        change (∑ e ∈ E, if x ∈ e ∧ Free E P H e x then (1 : ℕ) else 0) ≤ 3
        rw [← Finset.card_filter]
        exact width x hx
      _ = 3 * X.card := by simp [Nat.mul_comm]
  have inc (z) (hz : z ∈ D) : z.1 ∈ E ∧ z.2 ∈ z.1 := by
    obtain ⟨u,v⟩ := mem_filter.mp (mem_filter.mp hz).1
    exact ⟨(mem_product.mp u).1,v⟩
  have choose_pred : ∀ z ∈ D, ∃ f ∈ E, Next P H f z.1 ∧ (∀ t ∈ P, z.2 ∈ H t f) ∧
      ∀ g ∈ E, Next P H g z.1 → (∀ t ∈ P, z.2 ∈ H t g) → (H p g).card ≤ (H p f).card := by
    intro z hz
    have lost : ¬Free E P H z.1 z.2 := (mem_filter.mp hz).2
    unfold Free at lost
    obtain ⟨e,he,nxt,all⟩ := not_not.mp lost
    let R := E.filter fun g => Next P H g z.1 ∧ ∀ t ∈ P, z.2 ∈ H t g
    obtain ⟨f,hf,best⟩ := exists_max_image R (fun g => (H p g).card)
      ⟨e,mem_filter.mpr ⟨he,nxt,all⟩⟩
    obtain ⟨ef,u,v⟩ := mem_filter.mp hf
    exact ⟨f,ef,u,v,fun g hg a b => best g (mem_filter.mpr ⟨hg,a,b⟩)⟩
  choose! pick inside arrow carries best using choose_pred
  -- A common chosen predecessor precludes an arrow between the two
  -- target edges. Its smaller target would be a better predecessor.
  have clash {z w} (hz : z ∈ D) (hw : w ∈ D) (eq : pick z = pick w)
      (zw : Next P H z.1 w.1) : False := by
    have carry : ∀ t ∈ P, w.2 ∈ H t z.1 := by
      intro t ht
      apply ((arrow z hz).1 t ht).1
      rw [eq]
      exact carries w hw t ht
    have lt := card_lt_card ((arrow z hz).1 p hp)
    rw [eq] at lt
    exact (not_le_of_gt lt) (best w hw z.1 (inc z hz).1 zw carry)
  have inj : Set.InjOn pick (↑D : Set (Finset (Fin n) × Fin n)) := by
    intro z hz w hw eq
    change z ∈ D at hz
    change w ∈ D at hw
    obtain ⟨ez,xz⟩ := inc z hz
    obtain ⟨ew,yw⟩ := inc w hw
    have same : z.1 = w.1 := by
      by_contra dif
      have alt := arrow w hw
      rw [← eq] at alt
      rcases branch _ (inside z hz) _ ez _ ew (arrow z hz) alt dif with a|a
      · exact clash hz hw eq a
      exact clash hw hz eq.symm a
    refine Prod.ext same ?_
    by_contra dif
    have yz : w.2 ∈ z.1 := by rwa [same]
    have sub : ({z.2,w.2} : Finset (Fin n)) ⊆ z.1 :=
      insert_subset_iff.mpr ⟨xz,singleton_subset_iff.mpr yz⟩
    have pair := eq_of_subset_of_card_le sub (by rw [m.pair _ ez]; simp [dif])
    have other : w.2 ∈ H p (pick z) := by rw [eq]; exact carries w hw p hp
    have both : z.1 ⊆ H p (pick z) :=
      pair.symm.subset.trans (insert_subset_iff.mpr
        ⟨carries z hz p hp,singleton_subset_iff.mpr other⟩)
    exact ((arrow z hz).1 p hp).2 (m.least _ ez p hp _ (m.word _ (inside z hz) p hp) both)
  obtain ⟨r,hr,top⟩ := exists_max_image E (fun e => (H p e).card) ne
  have less : D.card ≤ (E.erase r).card := by
    refine card_le_card_of_injOn pick ?_ inj
    intro z hz
    change z ∈ D at hz
    refine mem_erase.mpr ⟨?_,inside z hz⟩
    intro eq
    have lt := card_lt_card ((arrow z hz).1 p hp)
    rw [eq] at lt
    exact (not_le_of_gt lt) (top _ (inc z hz).1)
  rw [card_erase_of_mem hr] at less
  have split : (A.filter free).card + D.card = A.card :=
    card_filter_add_card_filter_not (s := A) free
  have pos := card_pos.mpr ne
  omega

end SplitForest

theorem two_weakly_compatible_three_generator_bound {n : ℕ}
    {S E : Finset (Finset (Fin n))} {X P : Finset (Fin n)}
    (ok : split_sides_two_weakly_compatible S) (size : P.card = 3) (dis : Disjoint X P)
    (good : ∀ p ∈ P, ∀ e ∈ E, SplitForest.Forced S X P p e)
    (ne : E.Nonempty) : E.card + 1 ≤ 3 * X.card := by
  obtain ⟨H,m⟩ := SplitForest.build ok size dis good
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  exact m.count hp (m.branch hp) (m.width hp
    (fun e he f hf x xe xf => m.adj e he f hf x xe xf hp)) ne
