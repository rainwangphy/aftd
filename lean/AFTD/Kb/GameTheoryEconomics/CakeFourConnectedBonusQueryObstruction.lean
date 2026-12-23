import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourRationalBonusObstruction
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# cake_four_connected_bonus_query_obstruction

Topic: fair_division   Node: 46566439feaf

Provenance: original. Related work: OP-4191 and IN-2625. The connected bonus step after a single trim. Extends the five anchors in cake_four_rational_bonus_obstruction to adaptive real queries. Compare Envy-free cake divisions cannot be found by finite protocols, which treats full envy-freeness. Here there are two valuation types and the comparison against one member of the second pair can be dropped. Experiment 75593.

For every decision tree p of type RwCakeProtocol 2 there exists a profile μ of two measures on ℝ satisfying is_cake_profile such that both conditions below hold.
For every 0 ≤ x ≤ y ≤ 1, the real measure of the closed interval [x,y] for μ 0 is y−x, and for μ 1 lies between (100/101)(y−x) and (101/100)(y−x) inclusive.
There is a failing run of p on μ, defined recursively as follows. At an Eval node for type r and points x,y, the child at the real measure of [x,y] for μ r has a failing run. At a Cut node for type r and reals x,a, either some y with x ≤ y ≤ 1 and real measure a for [x,y] under μ r leads via the answer some y to a failing run, or no such y exists and the child at none has a failing run.
A leaf with parameters k,t,owner fails if for every triple of natural indices i,j,l each at most k with 0 ≤ t(i) ≤ t(j) ≤ t(l) ≤ 1, and every permutation e of 0 through 3, the following is impossible. Let V(r,x) be four times the real measure of [0,x] for μ r. Write A(r) for the four successive differences of 0,V(r,t(i)),V(r,t(j)),V(r,t(l)),4 indexed from 0. The A(0) values at e(0),e(1) are equal, the A(1) values at e(2),e(3) are equal and each at least as large as both remaining A(1) values, and the smaller of the two A(0) values at e(2),e(3) is at most the A(0) value at e(0). The owner field of this leaf is ignored. The output is tested as a finite menu of possible cuts.
-/

open MeasureTheory Finset Filter Topology CakeHoles
namespace CakeMoving
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400

def Clean (P : Graph) :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
  clash p.1 q.1 r.1 → clash p.2 q.2 r.2 → False

def Fits (P : Graph) (d : ℝ) :=
  0 < d ∧ d < 1/10000 ∧ ∀ u ∈ P, ∀ t ∈ pins d, Near u t

structure Ready (P : Graph) : Prop where
  start : ((0,0) : Pt) ∈ P
  stop : ((4,4) : Pt) ∈ P
  tight : Tight P
  clean : Clean P
  flex : ∃ h : ℝ, ∀ᶠ d in 𝓝 h, Fits P d

lemma slide (P : Graph) (g : Ready P) (x : ℝ) :
    ∃ d : ℝ, Irrational d ∧ (∀ᶠ e in 𝓝 d, Fits P e) ∧
    ∀ t ∈ pins d, t = (0,0) ∨ t = (4,4) ∨ (t.1 ≠ x ∧ t.2 ≠ x) := by
  classical
  obtain ⟨h,f⟩ := g.flex
  have u := eventually_eventually_nhds.mpr f
  obtain ⟨a,b,⟨ah,hb⟩,v⟩ := mem_nhds_iff_exists_Ioo_subset.mp u
  let S : Finset ℝ := {1-x,(1-x)/3,(x-1)/3,x-1,(2-x)/2,(x-2)/2,x-3,3-x}
  have pick (T : Finset ℝ) (c : ℝ) (cb : c < b) :
      ∃ d : ℝ, Irrational d ∧ c < d ∧ d < b ∧ d ∉ T := by
    induction T using Finset.induction_on generalizing c with
    | empty =>
      obtain ⟨d,i,p,q⟩ := exists_irrational_btwn cb
      exact ⟨d,i,p,q,by simp⟩
    | @insert y T _ ih =>
      by_cases l : y < b
      · obtain ⟨d,i,p,q,n⟩ := ih _ (max_lt cb l)
        obtain ⟨k,m⟩ := max_lt_iff.mp p
        exact ⟨d,i,k,q,by simp [n,m.ne']⟩
      obtain ⟨d,i,p,q,n⟩ := ih c cb
      exact ⟨d,i,p,q,by simp [n,(q.trans_le (le_of_not_gt l)).ne]⟩
  obtain ⟨d,irr,p,q,n⟩ := pick S a (ah.trans hb)
  refine ⟨d,irr,v (show d ∈ Set.Ioo a b from ⟨p,q⟩),?_⟩
  intro t ht
  simp only [pins,mem_insert,mem_singleton] at ht
  simp only [S,mem_insert,mem_singleton,not_or] at n
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  all_goals try exact .inr (.inl rfl)
  all_goals
    right; right; dsimp
    constructor <;> intro e
    all_goals
      rcases n with ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩
      first | apply a₁; linarith only [e] | apply a₂; linarith only [e] |
        apply a₃; linarith only [e] | apply a₄; linarith only [e] |
        apply a₅; linarith only [e] | apply a₆; linarith only [e] |
        apply a₇; linarith only [e] | apply a₈; linarith only [e]

lemma revT {P : Graph} (g : Tight P) : Tight (P.image Prod.swap) := by
  intro p hp q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  rcases g x hx y hy with e|e|e
  · exact .inl (congrArg Prod.swap e)
  · exact .inr (.inl e.symm)
  exact .inr (.inr e.symm)

lemma revC {P : Graph} (g : Clean P) : Clean (P.image Prod.swap) := by
  intro p hp q hq r hr u v w s t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  exact g x hx y hy z hz
    (fun a => u (congrArg Prod.swap a)) (fun a => v (congrArg Prod.swap a))
    (fun a => w (congrArg Prod.swap a)) t s

lemma extendC {P : Graph} (g : Clean P) (a : Pt)
    (cy : ∀ p ∈ P, ∀ q ∈ P, ¬clash p.2 q.2 a.2) : Clean (insert a P) := by
  have aux (p q : Pt) (hp : p ∈ P) (hq : q ∈ P) :
      ¬clash a.2 p.2 q.2 ∧ ¬clash p.2 a.2 q.2 ∧ ¬clash p.2 q.2 a.2 := by
    have w : ¬clash p.2 q.2 a.2 := cy p hp q hq
    simp only [clash,add_comm] at w ⊢
    tauto
  intro p hp q hq r hr u v w s t
  rcases mem_insert.mp hp with hp|hp <;>
    rcases mem_insert.mp hq with hq|hq <;>
      rcases mem_insert.mp hr with hr|hr
  · exact u (hp.trans hq.symm)
  · exact u (hp.trans hq.symm)
  · exact v (hp.trans hr.symm)
  · rw [hp] at t; exact (aux q r hq hr).1 t
  · exact w (hq.trans hr.symm)
  · rw [hq] at t; exact (aux p r hp hr).2.1 t
  · rw [hr] at t; exact (aux p q hp hq).2.2 t
  exact g p hp q hq r hr u v w s t

lemma below {d : ℝ} {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    (c : f d < g d) : ∀ᶠ e in 𝓝 d, f e < g e := (isOpen_lt a b).mem_nhds c

lemma stays {a : Pt} {f : ℝ → Pt} {d : ℝ}
    (c : Continuous f) (k : Near a (f d)) (n : a ≠ f d) :
    ∀ᶠ e in 𝓝 d, Near a (f e) := by
  have p : Continuous (fun e => (f e).1) := c.fst
  have q : Continuous (fun e => (f e).2) := c.snd
  rcases k with k|k|k
  · exact (n k).elim
  · have u : ∀ᶠ e in 𝓝 d, Edge a (f e) :=
      (below
       (show Continuous (fun e => 100*((f e).1-a.1)) by fun_prop)
       (show Continuous (fun e => 101*((f e).2-a.2)) by fun_prop) k.1).and
       (below
        (show Continuous (fun e => 100*((f e).2-a.2)) by fun_prop)
        (show Continuous (fun e => 101*((f e).1-a.1)) by fun_prop) k.2)
    exact u.mono fun _ h => .inr (.inl h)
  have u : ∀ᶠ e in 𝓝 d, Edge (f e) a :=
    (below
     (show Continuous (fun e => 100*(a.1-(f e).1)) by fun_prop)
     (show Continuous (fun e => 101*(a.2-(f e).2)) by fun_prop) k.1).and
     (below
      (show Continuous (fun e => 100*(a.2-(f e).2)) by fun_prop)
      (show Continuous (fun e => 101*(a.1-(f e).1)) by fun_prop) k.2)
  exact u.mono fun _ h => .inr (.inr h)


lemma attach {P : Graph} (g : Ready P) {d : ℝ} (f : ∀ᶠ e in 𝓝 d, Fits P e)
    (a : Pt) (cl : Clean (insert a P)) (nn : ∀ t ∈ P ∪ pins d, Near t a)
    (ne : ∀ t ∈ pins d, t ≠ a) : Ready (insert a P) := by
  refine ⟨mem_insert_of_mem g.start,mem_insert_of_mem g.stop,?_,cl,d,?_⟩
  · intro u hu v hv
    rcases mem_insert.mp hu with e|hpu <;> rcases mem_insert.mp hv with t|hpv
    · exact .inl (e.trans t.symm)
    · rw [e]; exact CakeHoles.sym (nn v (mem_union_left _ hpv))
    · rw [t]; exact nn u (mem_union_left _ hpu)
    exact g.tight _ hpu _ hpv
  have e (r : ℝ → Pt) (c : Continuous r) (m : r d ∈ pins d) : ∀ᶠ b in 𝓝 d, Near a (r b) :=
    stays c (CakeHoles.sym (nn _ (mem_union_right _ m))) (ne _ m).symm
  filter_upwards [f,e (fun _ => (0,0)) (by fun_prop) (by simp [pins]),
    e (fun h => (1-h,1-3*h)) (by fun_prop) (by simp [pins]),
    e (fun h => (1+3*h,1+h)) (by fun_prop) (by simp [pins]),
    e (fun h => (2-2*h,2-2*h)) (by fun_prop) (by simp [pins]),
    e (fun h => (2+2*h,2+2*h)) (by fun_prop) (by simp [pins]),
    e (fun h => (3+h,3-h)) (by fun_prop) (by simp [pins]),
    e (fun _ => (4,4)) (by fun_prop) (by simp [pins])]
      with b ok u₀ u₁ u₂ u₃ u₄ u₅ u₆
  refine ⟨ok.1,ok.2.1,?_⟩
  intro p hp t ht
  rcases mem_insert.mp hp with rfl|hp
  · simp only [pins,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact ok.2.2 p hp t ht

def coord (i : Fin 2) (p : Pt) := if i = 0 then p.1 else p.2

lemma observe {P : Graph} (g : Ready P) (i : Fin 2) (x : ℝ) :
    ∃ Q : Graph, Ready Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, coord i a = x := by
  classical
  by_cases old : ∃ u ∈ P, coord i u = x
  · exact ⟨_,g,Subset.rfl,old⟩
  push Not at old
  obtain ⟨d,irr,f,r⟩ := slide P g x
  have ff := f.self_of_nhds
  have good := (pinned ff.1 ff.2.1 irr).1
  let S := P ∪ pins d
  have ne : S.Nonempty := ⟨_,mem_union_left _ g.start⟩
  have tg : Tight S := by
    intro p hp q hq
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · exact g.tight p hp q hq
    · exact ff.2.2 p hp q hq
    · exact CakeHoles.sym (ff.2.2 q hq p hp)
    exact good p hp q hq
  have free (p : Pt) (hp : p ∈ S) : coord i p ≠ x := by
    rcases mem_union.mp hp with hp|hp
    · exact old p hp
    rcases r p hp with rfl|rfl|j
    · exact old _ g.start
    · exact old _ g.stop
    unfold coord
    split
    · exact j.1
    exact j.2
  have different (a : Pt) (e : coord i a = x) (t : Pt) (ht : t ∈ pins d) : t ≠ a :=
    fun m => free t (mem_union_right _ ht) (m.symm ▸ e)
  by_cases z : i = 0
  · obtain ⟨y,ny,cy⟩ := freshY (x:=x) ne tg (by simpa [coord,z] using free)
    let a : Pt := (x,y)
    have ax : coord i a = x := by simp [a,coord,z]
    exact ⟨_,attach g f a (extendC g.clean a (fun p hp q hq =>
      cy p (mem_union_left _ hp) q (mem_union_left _ hq))) ny (different a ax),
      subset_insert _ _,a,mem_insert_self _ _,ax⟩
  have rest (p : Pt) (hp : p ∈ S.image Prod.swap) : p.1 ≠ x := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simpa [coord,z] using free q hq
  obtain ⟨y,ny,cy⟩ := freshY (ne.image _) (revT tg) rest
  let a : Pt := (y,x)
  have ax : coord i a = x := by simp [a,coord,z]
  have nt (t : Pt) (ht : t ∈ S) : Near t a := by
    rcases ny _ (mem_image_of_mem _ ht) with k|k|k
    · exact .inl (congrArg Prod.swap k)
    · exact .inr (.inl k.symm)
    exact .inr (.inr k.symm)
  have revadd : Clean (insert a.swap (P.image Prod.swap)) := by
    apply extendC (revC g.clean)
    intro p hp q hq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    exact cy _ (mem_image_of_mem _ (mem_union_left _ hs)) _ (mem_image_of_mem _ (mem_union_left _ ht))
  have cl : Clean (insert a P) := by
    simpa [image_insert,image_image,Function.comp_def] using revC revadd
  exact ⟨_,attach g f a cl nt (different a ax),subset_insert _ _,a,mem_insert_self _ _,ax⟩

lemma initial : Ready {(0,0),(4,4)} := by
  classical
  refine ⟨by simp,by simp,?_,?_,1/20000,?_⟩
  · intro p hp q hq
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> norm_num [Near,Edge]
  · intro p hp q hq r hr u v w
    simp only [mem_insert,mem_singleton] at hp hq hr
    grind
  filter_upwards [Ioo_mem_nhds (show (0:ℝ) < 1/20000 by norm_num)
    (show (1:ℝ)/20000 < 1/10000 by norm_num)] with d hd
  obtain ⟨p,s⟩ := hd
  refine ⟨p,s,?_⟩
  intro u hu v hv
  simp only [pins,mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact .inl rfl |
    right; first | (left; unfold Edge; dsimp; constructor <;> linarith only [p,s]) |
      (right; unfold Edge; dsimp; constructor <;> linarith only [p,s])


lemma anchor {P : Graph} {h : ℝ}
    (near : ∀ x ∈ P, ∀ t ∈ pins h, Near x t) (x : Pt) (hx : x ∈ P)
    (u v r : ℝ) (m : (u,v) ∈ pins h) (d : |x.1-u| ≤ r) :
    -r/100 ≤ (x.2-x.1)-(v-u) ∧ (x.2-x.1)-(v-u) ≤ r/100 := by
  have w := tilt (near x hx (u,v) m)
  change |(x.2-x.1)-(v-u)| ≤ |x.1-u|/100 at w
  have t := abs_le.mp w
  constructor <;> linarith

lemma fixed01 {P : Graph} {h : ℝ} (p : 0 < h)
    (near : ∀ x ∈ P, ∀ t ∈ pins h, Near x t)
    (x y z : Pt) (mx : x ∈ P) (my : y ∈ P) (mz : z ∈ P) (n : z.1 ≠ 3+h)
    (ok : pair (pieces x.1 y.1 z.1) (pieces x.2 y.2 z.2) 0 1 2 3) : False := by
  let r := rad (x.1-(1-h)) (y.1-(2-2*h)) (z.1-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad (x.1-(1-h)) (y.1-(2-2*h)) (z.1-(3+h)) from rfl)
  have hx := anchor near x mx (1-h) (1-3*h) r (by simp [pins]) r₁
  have hy := anchor near y my (2-2*h) (2-2*h) r (by simp [pins]) r₂
  have hz := anchor near z mz (3+h) (3-h) r (by simp [pins]) r₃
  change x.1 = (y.1-x.1) ∧ (z.2-y.2) = (4-z.2) ∧
    x.2 ≤ (z.2-y.2) ∧ (y.2-x.2) ≤ (z.2-y.2) ∧
    min (z.1-y.1) (4-z.1) ≤ x.1 at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |x.1-(1-h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |y.1-(2-2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |z.1-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply n
  linarith

lemma fixed03 {P : Graph} {h : ℝ} (p : 0 < h)
    (near : ∀ x ∈ P, ∀ t ∈ pins h, Near x t)
    (x y z : Pt) (mx : x ∈ P) (my : y ∈ P) (mz : z ∈ P) (n : z.1 ≠ 3+h)
    (ok : pair (pieces x.1 y.1 z.1) (pieces x.2 y.2 z.2) 0 3 1 2) : False := by
  let r := rad (x.1-(1-h)) (y.1-(2-2*h)) (z.1-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad (x.1-(1-h)) (y.1-(2-2*h)) (z.1-(3+h)) from rfl)
  have hx := anchor near x mx (1-h) (1-3*h) r (by simp [pins]) r₁
  have hy := anchor near y my (2-2*h) (2-2*h) r (by simp [pins]) r₂
  have hz := anchor near z mz (3+h) (3-h) r (by simp [pins]) r₃
  change x.1 = (4-z.1) ∧ (y.2-x.2) = (z.2-y.2) ∧
    x.2 ≤ (y.2-x.2) ∧ (4-z.2) ≤ (y.2-x.2) ∧
    min (y.1-x.1) (z.1-y.1) ≤ x.1 at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |x.1-(1-h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |y.1-(2-2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |z.1-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply n
  linarith

lemma fixed12 {P : Graph} {h : ℝ} (p : 0 < h)
    (near : ∀ x ∈ P, ∀ t ∈ pins h, Near x t)
    (x y z : Pt) (mx : x ∈ P) (my : y ∈ P) (mz : z ∈ P) (n : z.1 ≠ 3+h)
    (ok : pair (pieces x.1 y.1 z.1) (pieces x.2 y.2 z.2) 1 2 0 3) : False := by
  let r := rad (x.1-(1+3*h)) (y.1-(2+2*h)) (z.1-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad (x.1-(1+3*h)) (y.1-(2+2*h)) (z.1-(3+h)) from rfl)
  have hx := anchor near x mx (1+3*h) (1+h) r (by simp [pins]) r₁
  have hy := anchor near y my (2+2*h) (2+2*h) r (by simp [pins]) r₂
  have hz := anchor near z mz (3+h) (3-h) r (by simp [pins]) r₃
  change (y.1-x.1) = (z.1-y.1) ∧ x.2 = (4-z.2) ∧
    (y.2-x.2) ≤ x.2 ∧ (z.2-y.2) ≤ x.2 ∧
    min x.1 (4-z.1) ≤ (y.1-x.1) at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |x.1-(1+3*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |y.1-(2+2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |z.1-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply n
  linarith

lemma fixed13 {P : Graph} {h : ℝ} (p : 0 < h)
    (near : ∀ x ∈ P, ∀ t ∈ pins h, Near x t)
    (x y z : Pt) (mx : x ∈ P) (my : y ∈ P) (mz : z ∈ P) (n : z.1 ≠ 3+h)
    (ok : pair (pieces x.1 y.1 z.1) (pieces x.2 y.2 z.2) 1 3 0 2) : False := by
  let r := rad (x.1-(1+3*h)) (y.1-(2+2*h)) (z.1-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad (x.1-(1+3*h)) (y.1-(2+2*h)) (z.1-(3+h)) from rfl)
  have hx := anchor near x mx (1+3*h) (1+h) r (by simp [pins]) r₁
  have hy := anchor near y my (2+2*h) (2+2*h) r (by simp [pins]) r₂
  have hz := anchor near z mz (3+h) (3-h) r (by simp [pins]) r₃
  change (y.1-x.1) = (4-z.1) ∧ x.2 = (z.2-y.2) ∧
    (y.2-x.2) ≤ x.2 ∧ (4-z.2) ≤ x.2 ∧
    min x.1 (z.1-y.1) ≤ (y.1-x.1) at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |x.1-(1+3*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |y.1-(2+2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |z.1-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply n
  linarith

lemma fixed23 {P : Graph} {h : ℝ} (p : 0 < h)
    (near : ∀ x ∈ P, ∀ t ∈ pins h, Near x t)
    (x y z : Pt) (mx : x ∈ P) (my : y ∈ P) (mz : z ∈ P) (n : z.1 ≠ 3+h)
    (ok : pair (pieces x.1 y.1 z.1) (pieces x.2 y.2 z.2) 2 3 0 1) : False := by
  let r := rad (x.1-(1+3*h)) (y.1-(2+2*h)) (z.1-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad (x.1-(1+3*h)) (y.1-(2+2*h)) (z.1-(3+h)) from rfl)
  have hx := anchor near x mx (1+3*h) (1+h) r (by simp [pins]) r₁
  have hy := anchor near y my (2+2*h) (2+2*h) r (by simp [pins]) r₂
  have hz := anchor near z mz (3+h) (3-h) r (by simp [pins]) r₃
  change (z.1-y.1) = (4-z.1) ∧ x.2 = (y.2-x.2) ∧
    (z.2-y.2) ≤ x.2 ∧ (4-z.2) ≤ x.2 ∧
    min x.1 (y.1-x.1) ≤ (z.1-y.1) at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |x.1-(1+3*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |y.1-(2+2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |z.1-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply n
  linarith


lemma increasing {a b : Pt} (n : Near a b) (h : a.1 ≤ b.1) : a.2 ≤ b.2 := by
  rcases n with e|e|e
  · exact (congrArg Prod.snd e).le
  all_goals unfold Edge at e; linarith

lemma alt {P : Graph} (g : Ready P) (x y z : Pt)
    (mx : x ∈ P) (my : y ∈ P) (mz : z ∈ P)
    (xy : x.1 ≤ y.1) (yz : y.1 ≤ z.1)
    (ok : pair (pieces x.1 y.1 z.1) (pieces x.2 y.2 z.2) 0 2 1 3) : False := by
  change x.1 = z.1-y.1 ∧ y.2-x.2 = 4-z.2 ∧ x.2 ≤ y.2-x.2 ∧
    z.2-y.2 ≤ y.2-x.2 ∧ min (y.1-x.1) (4-z.1) ≤ x.1 at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have neq : x ≠ y := by rintro rfl; linarith
  have ny : y ≠ z := by
    rintro rfl
    have v := pin (g.tight x mx _ g.start) (show x.1 = (0:ℝ) by linarith)
    have u : x.2 = 0 := congrArg Prod.snd v
    rcases min_le_iff.mp m with t|t
    · exact neq (pin (g.tight _ mx _ my) (le_antisymm xy (by linarith)))
    have p : (4:ℝ) ≤ y.2 := increasing (g.tight _ g.stop _ my) (show (4:ℝ) ≤ y.1 by linarith)
    linarith
  have nx : x ≠ z := by
    rintro rfl
    exact neq (pin (g.tight _ mx _ my) (le_antisymm xy yz))
  exact g.clean x mx y my z mz neq nx ny (.inl (by linarith))
    (.inr (.inr (.inr (.inr (.inr (by linarith))))))

lemma blocked {P : Graph} (g : Ready P) (x y z : Pt)
    (mx : x ∈ P) (my : y ∈ P) (mz : z ∈ P)
    (xy : x.1 ≤ y.1) (yz : y.1 ≤ z.1) (e : I ≃ I)
    (ok : pair (pieces x.1 y.1 z.1) (pieces x.2 y.2 z.2) (e 0) (e 1) (e 2) (e 3)) :
    False := by
  obtain ⟨d,_,f,r⟩ := slide P g z.1
  have h := f.self_of_nhds
  have n : z.1 ≠ 3+d := by
    rcases r (3+d,3-d) (by simp [pins]) with a|b|c
    · have m : 3+d = 0 := congrArg Prod.fst a
      linarith [h.1]
    · have m : 3+d = 4 := congrArg Prod.fst b
      linarith [h.2.1]
    exact c.1.symm
  rcases classify e _ _ ok with t|t|t|t|t|t
  · exact fixed01 h.1 h.2.2 x y z mx my mz n t
  · exact alt g x y z mx my mz xy yz t
  · exact fixed03 h.1 h.2.2 x y z mx my mz n t
  · exact fixed12 h.1 h.2.2 x y z mx my mz n t
  · exact fixed13 h.1 h.2.2 x y z mx my mz n t
  exact fixed23 h.1 h.2.2 x y z mx my mz n t

def lim (u : ℝ) := max 0 (min 1 (u/4))
def pos (a : Pt) := a.1/4
def amt (i : Fin 2) (a : Pt) := lim (coord i a)
def Matches (P : Graph) (μ : Fin 2 → Measure ℝ) : Prop :=
  ∀ i, ∀ a ∈ P, ∀ b ∈ P,
    (μ i).real (Set.Icc (pos a) (pos b)) = max 0 (amt i b - amt i a)

lemma sub {P Q : Graph} (s : P ⊆ Q) {μ} (m : Matches Q μ) : Matches P μ :=
  fun i a h b k => m i a (s h) b (s k)



def Regular (μ : Fin 2 → Measure ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
    (μ 0).real (Set.Icc x y) = y-x ∧
    100*(y-x) ≤ 101*(μ 1).real (Set.Icc x y) ∧ 100*(μ 1).real (Set.Icc x y) ≤ 101*(y-x)

def lo (i : Fin 2) : ℝ := if i = 0 then 1 else 100/101
def hi (i : Fin 2) : ℝ := if i = 0 then 1 else 101/100
def ramp (i : Fin 2) (p : Pt) (x : ℝ) :=
  coord i p / 4 + min (lo i*(x-pos p)) (hi i*(x-pos p))

lemma bump (i : Fin 2) (p : Pt) (x y : ℝ) (xy : x ≤ y) :
    lo i*(y-x) ≤ ramp i p y - ramp i p x ∧
    ramp i p y - ramp i p x ≤ hi i*(y-x) := by
  have l : lo i ≤ hi i := by fin_cases i <;> norm_num [lo,hi]
  have u := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr xy)
  unfold ramp
  rcases le_total (lo i*(y-pos p)) (hi i*(y-pos p)) with a|a <;>
    rcases le_total (lo i*(x-pos p)) (hi i*(x-pos p)) with b|b
  all_goals first | rw [min_eq_left a] | rw [min_eq_right a]
  all_goals first | rw [min_eq_left b] | rw [min_eq_right b]
  all_goals constructor <;> linarith

lemma contact (i : Fin 2) {p q : Pt} (n : Near p q) : ramp i p (pos q) ≤ coord i q /4 := by
  unfold ramp
  by_cases z : i = 0
  · simp [lo,hi,coord,z,pos]
  simp only [lo,hi,coord,z,if_false,pos]
  rcases n with rfl|e|e
  · simp
  · apply (add_le_add_right (min_le_left _ _) _).trans
    unfold Edge at e
    linarith
  apply (add_le_add_right (min_le_right _ _) _).trans
  unfold Edge at e
  linarith

lemma model {P : Graph} (g : Ready P) (i : Fin 2) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Set.Icc 0 1) = 1 ∧
      (∀ p ∈ P, ∀ q ∈ P, ν.real (Set.Icc (pos p) (pos q)) = max 0 (amt i q - amt i p)) ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
        lo i*(y-x) ≤ ν.real (Set.Icc x y) ∧ ν.real (Set.Icc x y) ≤ hi i*(y-x) := by
  classical
  have ne : P.Nonempty := ⟨_,g.start⟩
  let f (x : ℝ) := P.sup' ne (fun p => ramp i p x)
  have cont : Continuous f := by
    exact Continuous.finset_sup'_apply (f:=ramp i) ne fun p _ => by unfold ramp; fun_prop
  have touch (p : Pt) (hp : p ∈ P) : f (pos p) = coord i p/4 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun q hq => contact i (g.tight q hq p hp))
    exact le_trans (show coord i p/4 ≤ ramp i p (pos p) by simp [ramp])
      (Finset.le_sup' (fun q => ramp i q (pos p)) hp)
  have bound (x y : ℝ) (xy : x ≤ y) :
      lo i*(y-x) ≤ f y - f x ∧ f y - f x ≤ hi i*(y-x) := by
    constructor
    · obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' ne (fun p => ramp i p x)
      have a : f x = ramp i p x := e
      have b : ramp i p y ≤ f y := Finset.le_sup' (fun p => ramp i p y) hp
      linarith [(bump i p x y xy).1]
    obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' ne (fun p => ramp i p y)
    have a : f y = ramp i p y := e
    have b : ramp i p x ≤ f x := Finset.le_sup' (fun p => ramp i p x) hp
    linarith [(bump i p x y xy).2]
  have mono : Monotone f := by
    intro x y xy
    have nonneg : 0 ≤ lo i := by unfold lo; split <;> norm_num
    exact sub_nonneg.mp ((mul_nonneg nonneg (sub_nonneg.mpr xy)).trans (bound x y xy).1)
  have f0 : f 0 = 0 := by simpa [pos,coord] using touch _ g.start
  have f1 : f 1 = 1 := by have h := touch _ g.stop; norm_num [pos,coord] at h; exact h
  let v (x : ℝ) := max 0 (min 1 (f x))
  have inc : Monotone v := fun _ _ xy => max_le_max le_rfl (min_le_min le_rfl (mono xy))
  have c : Continuous v := by unfold v; fun_prop
  have unit (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) : v x = f x := by
    unfold v
    rw [min_eq_right ((mono b).trans_eq f1),max_eq_right (f0.symm.trans_le (mono a))]
  have v0 : v 0 = 0 := (unit 0 le_rfl zero_le_one).trans f0
  have v1 : v 1 = 1 := (unit 1 zero_le_one le_rfl).trans f1
  let G : StieltjesFunction ℝ := ⟨v,inc,fun _ => c.continuousAt.continuousWithinAt⟩
  have bot : Tendsto G atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    exact le_antisymm (le_max_left _ _) ((inc hx).trans_eq v0)
  have top : Tendsto G atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact le_antisymm (v1.symm.trans_le (inc hx)) (max_le zero_le_one (min_le_left _ _))
  have meas (x y : ℝ) : G.measure (Set.Icc x y) = ENNReal.ofReal (v y - v x) := by
    have a : Function.leftLim G x = G x :=
      (show ContinuousWithinAt G (Set.Iic x) x from c.continuousAt.continuousWithinAt).leftLim_eq
    rw [G.measure_Icc,a]
  refine ⟨G.measure,⟨by rw [G.measure_univ bot top]; simp⟩,⟨?_⟩,?_,?_,?_⟩
  · intro x
    rw [← Set.Icc_self,meas]
    simp
  · rw [meas,v0,v1]
    simp
  · intro p hp q hq
    rw [Measure.real,meas,ENNReal.toReal_ofReal',max_comm]
    unfold v
    rw [touch _ hp,touch _ hq]
    rfl
  intro x y a b d
  rw [Measure.real,meas,ENNReal.toReal_ofReal (sub_nonneg.mpr (inc b)),
    unit x a (b.trans d), unit y (a.trans b) d]
  exact bound x y b

lemma measure {P : Graph} (g : Ready P) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ := by
  choose μ h using model g
  refine ⟨μ,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩,?_,fun i => (h i).2.2.2.1⟩
  intro x y a b c
  have t := (h 0).2.2.2.2 x y a b c
  have u := (h 1).2.2.2.2 x y a b c
  norm_num [lo,hi] at t u
  exact ⟨by linarith,by linarith,by linarith⟩


lemma atPoint {P : Graph} (g : Ready P) (x : ℝ) :
    ∃ Q : Graph, Ready Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, pos a = x := by
  obtain ⟨Q,r,s,a,m,h⟩ := observe g 0 (4*x)
  change a.1 = 4*x at h
  exact ⟨Q,r,s,a,m,by unfold pos; linarith⟩

lemma atMany {P : Graph} (g : Ready P) (k : ℕ) (t : ℕ → ℝ) :
    ∃ Q : Graph, Ready Q ∧ P ⊆ Q ∧ ∀ j ≤ k, ∃ a ∈ Q, pos a = t j := by
  induction k with
  | zero =>
    obtain ⟨Q,r,s,m⟩ := atPoint g (t 0)
    exact ⟨Q,r,s,fun j h => by simpa [Nat.eq_zero_of_le_zero h] using m⟩
  | succ k ih =>
    obtain ⟨Q,r,s,m⟩ := ih
    obtain ⟨S,u,v,n⟩ := atPoint r (t (k+1))
    refine ⟨S,u,s.trans v,?_⟩
    intro j h
    rcases (Nat.lt_or_eq_of_le h) with l|l
    · obtain ⟨a,ha,e⟩ := m j (by omega)
      exact ⟨a,v ha,e⟩
    subst j
    exact n

lemma coord_le {p q : Pt} (n : Near p q) (i : Fin 2) (l : pos p ≤ pos q) :
    coord i p ≤ coord i q := by
  have t : p.1 ≤ q.1 := by unfold pos at l; linarith
  unfold coord
  split
  · exact t
  exact increasing n t

lemma coord_lt {p q : Pt} (n : Near p q) (i : Fin 2) (l : coord i p < coord i q) :
    pos p < pos q := lt_of_not_ge fun h => l.not_ge (coord_le (CakeHoles.sym n) i h)

lemma inside {P : Graph} (g : Ready P) {p : Pt} (m : p ∈ P)
    (l : 0 ≤ pos p) (u : pos p ≤ 1) (i : Fin 2) :
    amt i p = coord i p / 4 := by
  have a := coord_le (g.tight _ g.start _ m) i (by simpa [pos] using l)
  have b := coord_le (g.tight _ m _ g.stop) i (by simpa [pos] using u)
  simp only [coord,ite_self] at a b
  have t : 0 ≤ coord i p ∧ coord i p ≤ 4 := ⟨a,b⟩
  unfold amt lim
  rw [min_eq_right (by linarith : coord i p / 4 ≤ 1),max_eq_right (by linarith : 0 ≤ coord i p / 4)]

lemma upto {P : Graph} (g : Ready P) {p : Pt} (m : p ∈ P)
    {μ} (M : Matches P μ) (l : 0 ≤ pos p) (u : pos p ≤ 1) (i : Fin 2) :
    4 * (μ i).real (Set.Icc 0 (pos p)) = coord i p := by
  have a := M i _ g.start _ m
  have b : 0 ≤ amt i p := le_max_left _ _
  rw [show pos (0,0) = 0 by norm_num [pos],show amt i (0,0) = 0 by simp [amt,lim,coord],
    sub_zero,max_eq_right b,inside g m l u i] at a
  rw [a]
  ring

lemma advance {P : Graph} (g : Ready P) {p : Pt} (mp : p ∈ P) (i : Fin 2) (r : ℝ)
    (x1 : pos p ≤ 1) (lr : 0 ≤ r) (hr : r ≤ 1 - amt i p) :
    ∃ Q : Graph, Ready Q ∧ P ⊆ Q ∧ ∃ b ∈ Q, pos p ≤ pos b ∧ pos b ≤ 1 ∧
      ∀ μ, Matches Q μ → (μ i).real (Set.Icc (pos p) (pos b)) = r := by
  rcases lr.eq_or_lt with eq|posr
  · subst r
    exact ⟨P,g,Subset.rfl,p,mp,le_rfl,x1,fun μ m => by rw [m i _ mp _ mp]; simp⟩
  have l : 0 ≤ amt i p := le_max_left _ _
  have xx : coord i p / 4 ≤ 1 := by
    have a := coord_le (g.tight _ mp _ g.stop) i (by simpa [pos] using x1)
    rw [show coord i (4,4) = 4 by simp [coord]] at a
    linarith
  have low : coord i p / 4 ≤ amt i p := by
    unfold amt lim
    rw [min_eq_right xx]
    exact le_max_right _ _
  obtain ⟨Q,u,v,b,mb,e⟩ := observe g i (4*(amt i p+r))
  have pb := coord_lt (u.tight _ (v mp) _ mb) i (by linarith)
  have b1 : pos b ≤ 1 := by
    by_contra! h
    have first : (4:ℝ) < b.1 := by unfold pos at h; linarith
    have second : (4:ℝ) < b.2 := by
      have w := u.tight _ u.stop _ mb
      rcases w with c|c|c
      · exact (first.ne (congrArg Prod.fst c)).elim
      all_goals unfold Edge at c; dsimp at c; linarith
    have k : 4 < coord i b := by unfold coord; split <;> assumption
    linarith
  refine ⟨Q,u,v,b,mb,pb.le,b1,?_⟩
  intro μ m
  rw [m i _ (v mp) _ mb]
  have t : amt i b = amt i p + r := by
    change max 0 (min 1 (coord i b /4)) = _
    rw [show coord i b/4 = amt i p+r by linarith,
        min_eq_right (by linarith : amt i p+r ≤ 1),max_eq_right (by linarith : 0 ≤ amt i p+r)]
  rw [t,add_sub_cancel_left,max_eq_right lr]


def Bad (μ : Fin 2 → Measure ℝ) : RwCakeProtocol 2 → Prop :=
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun k t _ =>
        ∀ i ≤ k, ∀ j ≤ k, ∀ l ≤ k,
          0 ≤ t i → t i ≤ t j → t j ≤ t l → t l ≤ 1 →
          ∀ e : Fin 4 ≃ Fin 4,
          let V (r : Fin 2) (x : ℝ) := 4 * (μ r).real (Set.Icc 0 x)
          let A (r : Fin 2) : Fin 4 → ℝ :=
            ![V r (t i),V r (t j)-V r (t i),V r (t l)-V r (t j),4-V r (t l)]
          ¬ (A 0 (e 0) = A 0 (e 1) ∧ A 1 (e 2) = A 1 (e 3) ∧
            A 1 (e 0) ≤ A 1 (e 2) ∧ A 1 (e 1) ≤ A 1 (e 2) ∧
            min (A 0 (e 2)) (A 0 (e 3)) ≤ A 0 (e 0)))
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none))

lemma failAtLeaf {P : Graph} (g : Ready P) (k : ℕ) (t : ℕ → ℝ) (o : Fin k → Fin 2) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ ∧ Bad μ (.leaf k t o) := by
  obtain ⟨Q,r,s,m⟩ := atMany g k t
  obtain ⟨μ,h,R,M⟩ := measure r
  refine ⟨μ,h,R,sub s M,?_⟩
  intro i hi j hj l hl a b c d e V A ok
  obtain ⟨x,mx,ex⟩ := m i hi
  obtain ⟨y,my,ey⟩ := m j hj
  obtain ⟨z,mz,ez⟩ := m l hl
  have u (r' : Fin 2) : V r' (t i) = coord r' x := by
    rw [← ex]
    exact upto r mx M (a.trans_eq ex.symm) (ex.trans_le (b.trans (c.trans d))) r'
  have v (r' : Fin 2) : V r' (t j) = coord r' y := by
    rw [← ey]
    exact upto r my M ((a.trans b).trans_eq ey.symm) (ey.trans_le (c.trans d)) r'
  have w (r' : Fin 2) : V r' (t l) = coord r' z := by
    rw [← ez]
    exact upto r mz M (((a.trans b).trans c).trans_eq ez.symm) (ez.trans_le d) r'
  apply blocked r x y z mx my mz (by unfold pos at ex ey; linarith) (by unfold pos at ey ez; linarith) e
  have B (r' : Fin 2) : A r' = pieces (coord r' x) (coord r' y) (coord r' z) := by
    unfold A pieces
    rw [u,v,w]
  rw [B,B] at ok
  exact ok

lemma force (p : RwCakeProtocol 2) {P : Graph} (g : Ready P) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ ∧ Bad μ p := by
  induction p generalizing P with
  | leaf k t o => exact failAtLeaf g k t o
  | eval i x y next ih =>
    obtain ⟨Q,r,s,a,ma,rfl⟩ := atPoint g x
    obtain ⟨S,u,v,b,mb,rfl⟩ := atPoint r y
    obtain ⟨μ,h,R,M,B⟩ := ih (max 0 (amt i b-amt i a)) u
    refine ⟨μ,h,R,sub (s.trans v) M,?_⟩
    change Bad μ (next ((μ i).real (Set.Icc (pos a) (pos b))))
    rwa [M i _ (v ma) _ mb]
  | cut i x r next ih =>
    obtain ⟨Q,u,v,a,ma,rfl⟩ := atPoint g x
    by_cases ok : pos a ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 - amt i a
    · obtain ⟨S,w,t,b,_,l,hb,m⟩ := advance u ma i r ok.1 ok.2.1 ok.2.2
      obtain ⟨μ,h,R,M,B⟩ := ih (some (pos b)) w
      exact ⟨μ,h,R,sub (v.trans t) M,.inl ⟨_,l,hb,m μ M,B⟩⟩
    obtain ⟨μ,h,R,M,B⟩ := ih none u
    refine ⟨μ,h,R,sub v M,.inr ⟨?_,B⟩⟩
    intro y l m e
    apply ok
    have := (h i).1
    have k := M i a ma _ u.stop
    have up : amt i a ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [show pos (4,4) = 1 by norm_num [pos],show amt i (4,4) = 1 by norm_num [amt,lim,coord],
        max_eq_right (sub_nonneg.mpr up)] at k
    rw [← e,← k]
    exact ⟨l.trans m,measureReal_nonneg,measureReal_mono (Set.Icc_subset_Icc le_rfl m)⟩

end
end CakeMoving
open CakeMoving
set_option maxHeartbeats 800000

theorem cake_four_connected_bonus_query_obstruction (p : RwCakeProtocol 2) :
    ∃ μ : Fin 2 → MeasureTheory.Measure ℝ, is_cake_profile μ ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      (μ 0).real (Set.Icc x y) = y-x ∧
      100*(y-x) ≤ 101*(μ 1).real (Set.Icc x y) ∧
      100*(μ 1).real (Set.Icc x y) ≤ 101*(y-x)) ∧
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun k t _ =>
        ∀ i ≤ k, ∀ j ≤ k, ∀ l ≤ k,
          0 ≤ t i → t i ≤ t j → t j ≤ t l → t l ≤ 1 →
          ∀ e : Fin 4 ≃ Fin 4,
          let V (r : Fin 2) (x : ℝ) := 4 * (μ r).real (Set.Icc 0 x)
          let A (r : Fin 2) : Fin 4 → ℝ :=
            ![V r (t i),V r (t j)-V r (t i),V r (t l)-V r (t j),4-V r (t l)]
          ¬ (A 0 (e 0) = A 0 (e 1) ∧ A 1 (e 2) = A 1 (e 3) ∧
            A 1 (e 0) ≤ A 1 (e 2) ∧ A 1 (e 1) ≤ A 1 (e 2) ∧
            min (A 0 (e 2)) (A 0 (e 3)) ≤ A 0 (e 0)))
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none)) p := by
  obtain ⟨μ,h,R,_,bad⟩ := CakeMoving.force p CakeMoving.initial
  exact ⟨μ,h,R,bad⟩
