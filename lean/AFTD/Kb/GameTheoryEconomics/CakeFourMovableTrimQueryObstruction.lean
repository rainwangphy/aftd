import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourAttachedBonusQueryObstruction
import AFTD.Kb.GameTheoryEconomics.CakeEvenFragmentQueryLowerBound
import AFTD.Kb.GameTheoryEconomics.CakeFourConnectedBonusQueryObstruction
import AFTD.Kb.GameTheoryEconomics.CakeFourRationalBonusObstruction
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.Physics.SpaceDistEq
import AFTD.Kb.Physics.Space

/-!
# cake_four_movable_trim_query_obstruction

Topic: fair_division   Node: 840195fd06d1

Provenance: original. Related work: Partial result on OP-4191, IN-2644. Tests the single-slot trimming step suggested by the four-agent core (https://www.cs.cmu.edu/~cpsomas/envy_free.pdf). Once three quarters cut by one type are kept as main awards, the fourth could be repartitioned freely. Even this repair can fail in the bounded-query model. Adapted the shifted graph from cake_four_attached_bonus_query_obstruction and rational independence from cake_even_fragment_query_lower_bound. Experiments 75879, 75882–84.

For all natural numbers K and T there is a real D strictly between 0 and 1/1000 such that for every decision tree p of type RwCakeProtocol 2 with rw_cake_queries_le T p there exists a pair μ of measures satisfying is_cake_profile, with the real value of [x,y] for μ 0 equal to y−x whenever 0 ≤ x ≤ y ≤ 1. There exists a legal run of p on μ whose final menu fails the following test.
At Eval(i,x,y) use the child at the real value of [x,y] under μ i. At Cut(i,x,r) choose any y with x ≤ y ≤ 1 and real value r for [x,y] under μ i and follow the child at some y. If and only if there is no such y, use the child at none.
At a leaf with fields k,t,owner ignore k and owner. Form S from 0,1 and all t(j) for natural j ≤ K. For every a,b,c,d,e,f in S with 0 ≤ a ≤ b ≤ c ≤ d ≤ e ≤ f ≤ 1 and at least two of the four equalities a=0, b=c, d=e, f=1, let V(x) be the pair consisting of 5 times the real value of [0,x] to μ 0 and (5+2D) times its real value to μ 1. Put U=V(b)−V(a), W=V(d)−V(c), Z=V(f)−V(e). None of the ordered triples (u,v,w)=(U,W,Z),(U,Z,W),(W,Z,U) satisfies the test. With subscripts 1 and 2 denoting the two coordinates, passing means that u₁=v₁, w₁≤u₁, u₂≤w₂, v₂≤w₂ and u₂+v₂+2w₂=4.
-/

open MeasureTheory Finset Filter Topology CakeHoles CakeMoving CakeBands
namespace CakePocket
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
variable {D d s r z u v w : ℝ} {g : ℝ → ℝ}

def Y (D : ℝ) := 5+2*D
def lastPt (D : ℝ) : CakeHoles.Pt := (5,Y D)
def mirror (D : ℝ) (p : CakeHoles.Pt) : CakeHoles.Pt := (5-p.1,Y D-p.2)

def tent (s z : ℝ) := max 0 (s-|z|/500)
def base (D d z : ℝ) := z+(D-d)-tent (D-d) z+tent (D-d) (z-5*d)
def W (D d : ℝ) (g : ℝ → ℝ) (z : ℝ) := base D d z + g z
def pocket (d r z : ℝ) := |z+d| ≤ r ∨ |z-6*d| ≤ r
structure Shape (D d r : ℝ) (g : ℝ → ℝ) : Prop where
  pos : 0 < d
  small : d/2400 < D-d
  big : D-d < d/2000
  rad : d/10 < r
  lim : r < d/5
  start : g 0 = 0
  stop : g (5*d) = 0
  flip : ∀ z, pocket d r z → g (5*d-z) = -g z
  lips : ∃ L B : ℝ, 0 ≤ L ∧ L < 1/100000 ∧ B < d/100000 ∧
    (∀ z, |g z| ≤ B) ∧ ∀ z u, |g z-g u| ≤ L*|z-u|

lemma tentLip (s z u : ℝ) : |tent s z-tent s u| ≤ |z-u|/500 := by
  have t := abs_le.mp (abs_abs_sub_abs_le_abs_sub z u)
  have p := abs_nonneg (z-u)
  unfold tent
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma Shape.ε (h : Shape D d r g) (z : ℝ) : |g z| < d/100000 := by
  obtain ⟨_,_,_,_,b,l,_⟩ := h.lips
  exact (l z).trans_lt b
lemma Shape.lip (h : Shape D d r g) (z u : ℝ) : |g z-g u| ≤ |z-u|/100000 := by
  obtain ⟨_,_,_,p,_,_,k⟩ := h.lips
  linarith [k z u,mul_le_mul_of_nonneg_right p.le (abs_nonneg (z-u))]
lemma Shape.close (h : Shape D d r g) (z : ℝ) : |W D d g z-z| < d/500 := by
  have e (a) : 0 ≤ tent (D-d) a ∧ tent (D-d) a ≤ D-d :=
    ⟨le_max_left _ _,max_le (by linarith [h.small,h.pos]) (by linarith [abs_nonneg a])⟩
  unfold W base
  rw [abs_lt]
  constructor <;> linarith [e z,e (z-5*d),h.big,h.pos,abs_lt.mp (h.ε z)]
lemma Shape.sec (h : Shape D d r g) {z u : ℝ} (l : z < u) :
    CakeHoles.Edge (z,W D d g z) (u,W D d g u) := by
  have a := tentLip (D-d) u z
  have b := tentLip (D-d) (u-5*d) (z-5*d)
  have c := h.lip u z
  rw [show u-5*d-(z-5*d)=u-z by ring] at b
  rw [abs_of_pos (sub_pos.mpr l)] at a b c
  simp only [CakeHoles.Edge,W,base]
  constructor <;> linarith [abs_le.mp a,abs_le.mp b,abs_le.mp c]
lemma Shape.home (h : Shape D d r g) (w : ℝ) : ∃ z, W D d g z = w := by
  have c : Continuous g := by
    apply LipschitzWith.continuous (K := 1)
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul]
    linarith [h.lip x y,abs_nonneg (x-y)]
  have k : Continuous (W D d g) := by unfold W base tent; fun_prop
  exact intermediate_value_univ (w-d) (w+d) k
    ⟨by linarith [h.pos,abs_lt.mp (h.close (w-d))],by linarith [h.pos,abs_lt.mp (h.close (w+d))]⟩

lemma Shape.left (h : Shape D d r g) : W D d g 0 = 0 := by
  have t : 0 < D-d := by linarith [h.pos,h.small]
  unfold W base tent
  rw [h.start,abs_zero,zero_sub,abs_neg,abs_of_pos (show 0 < 5*d by linarith [h.pos]),
    max_eq_right (by linarith : 0 ≤ D-d-0/500),max_eq_left (by linarith [h.big,h.pos] : D-d-5*d/500 ≤ 0)]
  ring
lemma Shape.rev (h : Shape D d r g) (a : pocket d r z) :
    W D d g (5*d-z) = 2*D+3*d-W D d g z := by
  unfold W base tent
  rw [h.flip z a,abs_sub_comm (5*d) z,show 5*d-z-5*d= -z by ring,abs_neg]
  ring
lemma Shape.right (h : Shape D d r g) : W D d g (5*d) = 2*D+3*d := by
  have a := h.left
  unfold W base at a ⊢
  rw [h.start,zero_sub,show tent (D-d) (-(5*d))=tent (D-d) (5*d) by simp [tent]] at a
  rw [h.stop,sub_self]
  linarith

lemma Shape.maximal (h : Shape D d r g) {x l t : ℝ} (low : d*9/10 < l)
    (cmp : l ≤ t) (hi : t < d*11/10) (n0 : x ≠ 0) (n5 : x-t ≠ 5*d) :
    W D d g 0-W D d g (-l) < W D d g x-W D d g (x-t) := by
  have p := h.pos
  have a : 0 < D-d := by linarith [h.small]
  have b := h.big
  have flat (x : ℝ) (l : d/3 < |x|) : tent (D-d) x = 0 :=
    max_eq_left (by linarith)
  have zero : tent (D-d) 0 = D-d := by
    unfold tent
    rw [abs_zero,max_eq_right (by linarith)]
    ring
  have endp (l : ℝ) (v : d*9/10 < l) :
      W D d g 0-W D d g (-l) = l-(D-d)+g 0-g (-l) := by
    unfold W base
    rw [zero,flat (0-5*d) (by linarith [neg_le_abs (0-5*d)]),
      flat (-l) (by linarith [neg_le_abs (-l)]),flat (-l-5*d) (by linarith [neg_le_abs (-l-5*d)])]
    ring
  have loss (x : ℝ) (q : x ≠ 0) :
      tent (D-d) x + |x|/50000 < D-d ∨ tent (D-d) x = 0 := by
    by_cases m : D-d-|x|/500 ≤ 0
    · exact .inr (max_eq_left m)
    left
    unfold tent
    rw [max_eq_right (by linarith)]
    linarith [abs_pos.mpr q]
  have plus (x : ℝ) : 0 ≤ tent (D-d) x := le_max_left _ _
  have comp : W D d g 0-W D d g (-l) ≤ W D d g 0-W D d g (-t) := by
    rcases cmp.eq_or_lt with e|e
    · rw [e]
    linarith [(CakeBands.monoEdge (h.sec (neg_lt_neg e))).2]
  apply lt_of_le_of_lt comp
  rw [endp t (by linarith)]
  unfold W base
  by_cases t0 : tent (D-d) x = 0
  · rw [t0]
    by_cases t5 : tent (D-d) (x-t-5*d) = 0
    · rw [t5]
      linarith [h.small,plus (x-5*d),plus (x-t),abs_lt.mp (h.ε 0),
        abs_lt.mp (h.ε (-t)),abs_lt.mp (h.ε x),abs_lt.mp (h.ε (x-t))]
    have l5 := (loss (x-t-5*d) (sub_ne_zero.mpr n5)).resolve_right t5

    have e := h.flip (-t) (.inl (abs_le.mpr (by constructor <;> linarith [h.rad])))
    have c := h.lip x (5*d- -t)
    have f := h.lip (x-t) (5*d)
    rw [show x-(5*d- -t) = x-t-5*d by ring] at c
    linarith [abs_le.mp c,abs_le.mp f,h.start,h.stop,plus (x-5*d),plus (x-t)]
  have l0 := (loss x n0).resolve_right t0
  have m : |x| ≤ d/3 := le_of_not_gt (fun l => t0 (flat _ l))
  have f := h.lip (x-t) (-t)
  have c := h.lip x 0
  rw [sub_zero] at c
  rw [show x-t- -t=x by ring] at f
  rw [flat (x-t-5*d) (by linarith [neg_le_abs (x-t-5*d),le_abs_self x])]
  linarith [abs_le.mp c,abs_le.mp f,plus (x-5*d),plus (x-t)]


def spike (a z x : ℝ) := max 0 (a-|z-x|)
def tweak (m : Bool) (a d z x : ℝ) :=
  spike a z x - if m then spike a z (5*d-x) else 0

lemma spike_bd {a : ℝ} (p : 0 < a) (z x : ℝ) : |spike a z x| ≤ a := by
  unfold spike
  rw [abs_le]
  constructor
  · exact le_trans (by linarith) (le_max_left _ _)
  exact max_le p.le (by linarith [abs_nonneg (z-x)])
lemma spike_lip (a z x y : ℝ) : |spike a z x-spike a z y| ≤ |x-y| := by
  have h := abs_abs_sub_abs_le_abs_sub (z-x) (z-y)
  rw [show z-x-(z-y)=y-x by ring,abs_sub_comm y x] at h
  unfold spike
  simp only [max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [abs_le.mp h,abs_nonneg (x-y)]

lemma tweak_bd {a : ℝ} (p : 0 < a) (m : Bool) (d z x : ℝ) :
    |tweak m a d z x| ≤ 2*a := by
  cases m <;> simp only [tweak,Bool.false_eq_true,if_true,if_false] <;>
    apply abs_le.mpr <;> constructor <;> linarith [abs_le.mp (spike_bd p z x),abs_le.mp (spike_bd p z (5*d-x))]
lemma tweak_lip (m : Bool) (a d z x y : ℝ) :
    |tweak m a d z x-tweak m a d z y| ≤ 2*|x-y| := by
  have l := spike_lip a z x y
  have k := spike_lip a z (5*d-x) (5*d-y)
  rw [show 5*d-x-(5*d-y)=y-x by ring,abs_sub_comm y x] at k
  cases m <;> simp only [tweak,Bool.false_eq_true,if_true,if_false] <;>
    apply abs_le.mpr <;> constructor <;> linarith [abs_le.mp l,abs_le.mp k,abs_nonneg (x-y)]

def Off (m : Bool) (a d z x : ℝ) :=
  a < |z-x| ∧ (m = true → a < |z-(5*d-x)|)

lemma tweak_off {a : ℝ} {m : Bool} (q : Off m a d z u) : tweak m a d z u = 0 := by
  unfold tweak spike
  rw [max_eq_left (by linarith [q.1] : a-|z-u| ≤ 0)]
  split
  · rename_i h
    rw [max_eq_left (by linarith [q.2 h])]
    ring
  ring

def Room (m : Bool) (a d r z : ℝ) :=
  (m = true → a < |z-(5*d-z)|) ∧
  (m = false → r+a < |z+d| ∧ r+a < |z-6*d|)

lemma tweak_rev {m : Bool} {a x : ℝ} (o : Room m a d r z) (p : pocket d r x) :
    tweak m a d z (5*d-x) = -tweak m a d z x := by
  cases m
  · have ne : ∀ u, pocket d r u → Off false a d z u := by
      intro u pu
      refine ⟨?_,by simp⟩
      obtain ⟨h1,h2⟩ := o.2 rfl
      rcases pu with h|h
      · have l := abs_add_le (z-u) (u+d)
        rw [show z-u+(u+d)=z+d by ring] at l
        linarith
      have l := abs_add_le (z-u) (u-6*d)
      rw [show z-u+(u-6*d)=z-6*d by ring] at l
      linarith
    have w : pocket d r (5*d-x) := by
      unfold pocket
      rw [show 5*d-x+d= -(x-6*d) by ring,show 5*d-x-6*d= -(x+d) by ring,abs_neg,abs_neg]
      exact Or.symm p
    rw [tweak_off (ne _ w),tweak_off (ne _ p),neg_zero]
  simp only [tweak,if_true,show 5*d-(5*d-x)=x by ring]
  ring

def Bound (L B : ℝ) (g : ℝ → ℝ) :=
  (∀ z, |g z| ≤ B) ∧ ∀ z u, |g z-g u| ≤ L*|z-u|
lemma bound_add {a c L B k : ℝ} {m : Bool} (p : 0 < a) (q : a < 1)
    (b : Bound L B g) (u : |k| < c) (d z : ℝ) :
    Bound (L+2*c) (B+2*c) (fun x => g x+k*tweak m a d z x) := by
  constructor
  · intro x
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have l : |tweak m a d z x| ≤ 2 := by linarith [tweak_bd p m d z x]
    linarith [b.1 x,mul_le_mul_of_nonneg_left l (abs_nonneg k)]
  intro x y
  rw [show g x+k*tweak m a d z x-(g y+k*tweak m a d z y)=
    (g x-g y)+k*(tweak m a d z x-tweak m a d z y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith [b.2 x y,mul_le_mul_of_nonneg_left (tweak_lip m a d z x y) (abs_nonneg k),
    mul_le_mul_of_nonneg_right u.le (abs_nonneg (x-y))]

lemma Shape.patch {a c L B k r' : ℝ} {m : Bool}
    (h : Shape D d r g) (b : Bound L B g) (l : 0 ≤ L+2*c)
    (ll : L+2*c < 1/100000) (bb : B+2*c < d/100000)
    (p : 0 < a) (q : a < 1) (coef : |k| < c) (o : Room m a d r' z)
    (l0 : Off m a d z 0) (l5 : Off m a d z (5*d)) (ra : d/10 < r') (rb : r' < r) :
    Shape D d r' (fun x => g x+k*tweak m a d z x) := by
  have h' := bound_add (m:=m) p q b coef d z
  refine ⟨h.pos,h.small,h.big,ra,rb.trans h.lim,?_,?_,?_,L+2*c,B+2*c,l,ll,bb,h'⟩
  · rw [h.start,tweak_off l0]; ring
  · rw [h.stop,tweak_off l5]; ring
  intro x m'
  have m0 : pocket d r x := m'.imp (fun l => l.trans rb.le) (fun l => l.trans rb.le)
  rw [h.flip x m0,tweak_rev o m']
  ring

def X (j : ℤ) (p : CakeHoles.Pt) (d : ℝ) := (CakeBands.liftPt j p d).1
def Z (j : ℤ) (p : CakeHoles.Pt) (d : ℝ) := (CakeBands.liftPt j p d).2
def On (D d : ℝ) (g : ℝ → ℝ) (j : ℤ) (p : CakeHoles.Pt) := W D d g (X j p d) = Z j p d
variable {P : CakeHoles.Graph} {J : CakeHoles.Pt → ℤ} {F : ℝ → ℝ → ℝ} {L B : ℝ} {j : ℤ}

structure Family (D d r L B : ℝ) (P : CakeHoles.Graph) (J : CakeHoles.Pt → ℤ) (F : ℝ → ℝ → ℝ) : Prop where
  joint : Continuous (Function.uncurry F)
  l : 0 ≤ L
  small : L < 1/100000
  bound : B < d/100000
  ok : ∀ᶠ e in 𝓝 d, Shape D e r (F e) ∧ Bound L B (F e) ∧ ∀ p ∈ P, On D e (F e) (J p) p

def FamilyP (D : ℝ) (P : CakeHoles.Graph) (J : CakeHoles.Pt → ℤ) :=
  ∃ d r L B F, Family D d r L B P J F

lemma Family.around (h : Family D d r L B P J F) :
    ∀ᶠ e in 𝓝 d, Family D e r L B P J F := by
  have m : ∀ᶠ e in 𝓝 d, B < e/100000 :=
    below (f:=fun _ => B) (g:=fun e => e/100000) continuous_const (by fun_prop) h.bound
  filter_upwards [m,eventually_eventually_nhds.mpr h.ok] with e he le
  exact ⟨h.joint,h.l,h.small,he,le⟩

lemma initF (D : ℝ) (p : 0 < D) :
    FamilyP D {(0,0),lastPt D} (fun q => if q.1 = 0 then 0 else 5) := by
  let d := D*2200/2201
  let r := d*3/20
  refine ⟨d,r,0,0,fun _ _ => 0,continuous_const,le_rfl,by norm_num,by unfold d; linarith,?_⟩
  have a : ∀ᶠ e in 𝓝 d, 0 < e := lt_mem_nhds (by unfold d; linarith)
  have b : ∀ᶠ e in 𝓝 d, e/2400 < D-e :=
    below (f:=fun e => e/2400) (g:=fun e => D-e) (by fun_prop) (by fun_prop) (by unfold d; linarith)
  have c : ∀ᶠ e in 𝓝 d, D-e < e/2000 :=
    below (f:=fun e => D-e) (g:=fun e => e/2000) (by fun_prop) (by fun_prop) (by unfold d; linarith)
  have s : ∀ᶠ e in 𝓝 d, e/10 < r :=
    below (f:=fun e => e/10) (g:=fun _ => r) (by fun_prop) (by fun_prop) (by unfold r d; linarith)
  have t : ∀ᶠ e in 𝓝 d, r < e/5 :=
    below (f:=fun _ => r) (g:=fun e => e/5) (by fun_prop) (by fun_prop) (by unfold r d; linarith)
  filter_upwards [a,b,c,s,t] with e he l u v w
  have m : Bound 0 0 (fun _ => 0) := by simp [Bound]
  have h : Shape D e r (fun _ => 0) := ⟨he,l,u,v,w,rfl,rfl,by simp,0,0,le_rfl,by norm_num,by linarith,m⟩
  refine ⟨h,m,?_⟩
  intro q hq
  rcases mem_insert.mp hq with rfl|hq
  · simpa [On,X,Z,CakeBands.liftPt,CakeBands.step,CakeBands.bit] using h.left
  rw [mem_singleton.mp hq]
  norm_num [On,X,Z,CakeBands.liftPt,CakeBands.step,CakeBands.bit,lastPt,Y]
  convert h.right using 1


def Places (P : CakeHoles.Graph) (J : CakeHoles.Pt → ℤ) (m : Bool) (d a r z : ℝ) :=
  Room m a d r z ∧ Off m a d z 0 ∧ Off m a d z (5*d) ∧ ∀ p ∈ P, Off m a d z (X (J p) p d)

lemma below {α : Type} [TopologicalSpace α] {d : α} {f g : α → ℝ} (a : Continuous f) (b : Continuous g)
    (c : f d < g d) : ∀ᶠ e in 𝓝 d, f e < g e := (isOpen_lt a b).mem_nhds c

lemma offOpen {α : Type} [TopologicalSpace α] {x : α} {m : Bool} {a f z t : α → ℝ}
    (ca : Continuous a) (cf : Continuous f) (cz : Continuous z) (ct : Continuous t)
    (h : Off m (a x) (f x) (z x) (t x)) :
    ∀ᶠ y in 𝓝 x, Off m (a y) (f y) (z y) (t y) := by
  apply Filter.Eventually.and (below ca (g:=fun y => |z y-t y|) (by fun_prop) h.1)
  by_cases u : m = true
  · exact (below ca (g:=fun y => |z y-(5*f y-t y)|) (by fun_prop) (h.2 u)).mono
      (fun _ k _ => k)
  exact .of_forall (fun _ k => (u k).elim)

lemma placesOpen {α : Type} [TopologicalSpace α] {x : α} {m : Bool} {a f z : α → ℝ}
    (ca : Continuous a) (cf : Continuous f) (cz : Continuous z)
    (h : Places P J m (f x) (a x) r (z x)) :
    ∀ᶠ y in 𝓝 x, Places P J m (f y) (a y) r (z y) := by
  apply Filter.Eventually.and
  · cases m
    · have hh := h.1.2 rfl
      have l := below (f:=fun y => r+a y) (g:=fun y => |z y+f y|) (by fun_prop) (by fun_prop) hh.1
      have k := below (f:=fun y => r+a y) (g:=fun y => |z y-6*f y|) (by fun_prop) (by fun_prop) hh.2
      filter_upwards [l,k] with y hl hk
      exact ⟨by simp,fun _ => ⟨hl,hk⟩⟩
    have l := below ca (g:=fun y => |z y-(5*f y-z y)|) (by fun_prop) (h.1.1 rfl)
    filter_upwards [l] with y hy
    exact ⟨fun _ => hy,by simp⟩
  apply Filter.Eventually.and (offOpen ca cf cz (t:=fun _ => 0) continuous_const h.2.1)
  apply Filter.Eventually.and (offOpen ca cf cz (t:=fun y => 5*f y) (by fun_prop) h.2.2.1)
  apply P.eventually_all.mpr
  intro p hp
  exact offOpen ca cf cz (t:=fun y => X (J p) p (f y)) (by unfold X CakeBands.liftPt; fun_prop) (h.2.2.2 p hp)

def cf (F : ℝ → ℝ → ℝ) (D : ℝ) (j : ℤ) (a : ℝ) (p : CakeHoles.Pt) (e : ℝ) :=
  (Z j p e-W D e (F e) (X j p e))/a

lemma cf_cont {α : Type} [TopologicalSpace α] {f : α → ℝ} {u : α → CakeHoles.Pt}
    (c : Continuous (Function.uncurry F)) (ce : Continuous f) (cu : Continuous u) (a : ℝ) :
    Continuous (fun y => cf F D j a (u y) (f y)) := by
  have q : Continuous (fun y => F (f y) (X j (u y) (f y))) :=
    c.comp (show Continuous (fun y => (f y,X j (u y) (f y))) by unfold X CakeBands.liftPt; fun_prop)
  have z : Continuous (fun y => X j (u y) (f y)) := by unfold X CakeBands.liftPt; fun_prop
  have v : Continuous (fun y => Z j (u y) (f y)) := by unfold Z CakeBands.liftPt; fun_prop
  unfold cf W base tent
  fun_prop

lemma grow {m : Bool} {p : CakeHoles.Pt} {r' : ℝ} (h : Family D d r L B P J F)
    (a : d/10 < r') (b : r' < r)
    (onp : On D d (F d) j p) (place : Places P J m d 0 r' (X j p d)) :
    ∀ᶠ q in 𝓝 p, q ∉ P → FamilyP D (insert q P) (Function.update J q j) := by
  have h0 := h.ok.self_of_nhds.1
  obtain ⟨c,cp,cl,cb⟩ : ∃ c : ℝ, 0 < c ∧ L+2*c < 1/100000 ∧ B+2*c < d/100000 := by
    refine ⟨min ((1/100000-L)/4) ((d/100000-B)/4),lt_min (by linarith [h.small]) (by linarith [h.bound]),?_,?_⟩
    · linarith [h.small,min_le_left ((1/100000-L)/4) ((d/100000-B)/4)]
    linarith [h.bound,min_le_right ((1/100000-L)/4) ((d/100000-B)/4)]
  have k : ∀ᶠ t in 𝓝 (0:ℝ), Places P J m d t r' (X j p d) :=
    placesOpen continuous_id (f:=fun _ => d) continuous_const (z:=fun _ => X j p d) continuous_const place
  obtain ⟨t,⟨pl,lt⟩,pos⟩ := (((k.and (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and self_mem_nhdsWithin).exists
  change 0 < t at pos
  have co : |cf F D j t p d| < c := by
    unfold On at onp
    unfold cf
    simpa [onp] using cp
  have l : ∀ᶠ q in 𝓝 p, |cf F D j t q d| < c :=
    below (f:=fun q => |cf F D j t q d|) (g:=fun _ => c)
      (cf_cont h.joint continuous_const continuous_id t).abs continuous_const co
  have e : ∀ᶠ q in 𝓝 p, Places P J m d t r' (X j q d) :=
    placesOpen (a:=fun _ => t) continuous_const (f:=fun _ => d) continuous_const
      (z:=fun q => X j q d) (by unfold X CakeBands.liftPt; fun_prop) pl
  filter_upwards [l,e] with q lq eq nq
  let f (e x : ℝ) := F e x+cf F D j t q e*tweak m t e (X j q e) x
  have cfe : Continuous (fun e => cf F D j t q e) := cf_cont h.joint continuous_id continuous_const t
  have joint : Continuous (Function.uncurry f) := by
    have c0 : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := h.joint
    have c1 : Continuous (fun p : ℝ × ℝ => cf F D j t q p.1) := cfe.comp continuous_fst
    unfold f Function.uncurry tweak spike X CakeBands.liftPt
    cases m <;> simp only [if_true,if_false,Bool.false_eq_true] <;> fun_prop
  have ll : 0 ≤ L+2*c := by linarith [h.l]
  refine ⟨d,r',L+2*c,B+2*c,f,joint,ll,cl,cb,?_⟩
  have ce : ∀ᶠ e in 𝓝 d, |cf F D j t q e| < c := below cfe.abs (g:=fun _ => c) continuous_const lq
  have bb : ∀ᶠ e in 𝓝 d, B+2*c < e/100000 :=
    below (f:=fun _ => B+2*c) (g:=fun e => e/100000) continuous_const (by fun_prop) cb
  have ee : ∀ᶠ e in 𝓝 d, Places P J m e t r' (X j q e) :=
    placesOpen (a:=fun _ => t) continuous_const continuous_id (z:=fun e => X j q e)
      (by unfold X CakeBands.liftPt; fun_prop) eq
  have aa : ∀ᶠ e in 𝓝 d, e/10 < r' :=
    below (f:=fun e => e/10) (g:=fun _ => r') (by fun_prop) continuous_const a
  filter_upwards [h.ok,ce,bb,ee,aa] with e old coef lim room ra
  refine ⟨old.1.patch old.2.1 ll cl lim pos lt coef room.1 room.2.1 room.2.2.1 ra b,
    bound_add (m:=m) pos lt old.2.1 coef e (X j q e),?_⟩
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · rw [Function.update_self]
    have tt : tweak m t e (X j u e) (X j u e) = t := by
      unfold tweak spike
      rw [sub_self,abs_zero,sub_zero,max_eq_right pos.le]
      split
      · rename_i tm
        rw [max_eq_left (by linarith [room.1.1 tm]),sub_zero]
      ring
    unfold On W f cf
    rw [tt,div_mul_cancel₀ _ pos.ne']
    unfold W
    ring
  rw [Function.update_of_ne (show u ≠ q from fun e => nq (e ▸ hu))]
  unfold On W f
  rw [tweak_off (room.2.2.2 u hu),mul_zero,add_zero]
  exact old.2.2 u hu
end
end CakePocket

open MeasureTheory Finset Filter Topology CakeHoles CakeMoving CakeBands
namespace CakePocket
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400

variable {D d r L B : ℝ} {j : ℤ} {P : CakeHoles.Graph} {J : CakeHoles.Pt → ℤ} {F : ℝ → ℝ → ℝ}

def Port (D : ℝ) (j : ℤ) (p : CakeHoles.Pt) := 0 ≤ j → j ≤ 5 → pocket D (D/4) (X j p D)
def Pair (D : ℝ) (J : CakeHoles.Pt → ℤ) (p q : CakeHoles.Pt) := q = mirror D p ∧ J q = 5-J p ∧ Port D (J p) p
def Space (D : ℝ) (P : CakeHoles.Graph) (i : Fin 2) :=
  Submodule.span ℚ (insert 1 (insert (Y D) (CakeMoving.coord i '' (↑P : Set CakeHoles.Pt))))
def Indep (D : ℝ) (P : CakeHoles.Graph) (J : CakeHoles.Pt → ℤ) :=
  ∀ S ⊆ P, S.Nonempty → (∀ p ∈ S, p.1 ∈ Set.Ioo (0:ℝ) 5) →
    (∀ p ∈ S, ∀ q ∈ S, ¬ Pair D J p q) →
    ∃ p ∈ S, ∃ i, CakeMoving.coord i p ∉ Space D (S.erase p) i

lemma Space.sub {S : CakeHoles.Graph} (i : Fin 2) (h : P ⊆ S) : Space D P i ≤ Space D S i :=
  Submodule.span_mono (Set.insert_subset_insert (Set.insert_subset_insert (Set.image_mono h)))
lemma Space.num (i : Fin 2) (a : ℚ) : (a:ℝ) ∈ Space D P i := by
  have h : (1:ℝ) ∈ Space D P i := Submodule.subset_span (Set.mem_insert _ _)
  simpa using (Space D P i).smul_mem a h
lemma Space.top (i : Fin 2) : Y D ∈ Space D P i :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
lemma Space.mem (i : Fin 2) {p : CakeHoles.Pt} (m : p ∈ P) : CakeMoving.coord i p ∈ Space D P i :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ m)))
lemma Space.mir (i : Fin 2) (p : CakeHoles.Pt) (h : CakeMoving.coord i p ∈ Space D P i) :
    CakeMoving.coord i (mirror D p) ∈ Space D P i := by
  by_cases e : i = 0
  · have m : (5:ℝ) ∈ Space D P i := by simpa using (Space.num (P:=P) (D:=D) i 5)
    simpa [CakeMoving.coord,e,mirror] using (Space D P i).sub_mem m h
  simpa [CakeMoving.coord,e,mirror] using (Space D P i).sub_mem (Space.top i) h
lemma Space.cnt (D : ℝ) (P : CakeHoles.Graph) (i : Fin 2) : (Space D P i : Set ℝ).Countable := by
  let S := insert 1 (insert (Y D) (CakeMoving.coord i '' (↑P : Set CakeHoles.Pt)))
  have h : S.Finite := (((P.finite_toSet).image _).insert _).insert _
  have : Countable S := h.countable.to_subtype
  apply Set.countable_coe_iff.mp
  change Countable ↥(Submodule.span ℚ S)
  rw [← Subtype.range_coe (s:=S)]
  infer_instance

lemma twice (D : ℝ) (p : CakeHoles.Pt) : mirror D (mirror D p) = p := by
  ext <;> simp [mirror]
lemma flipI {p : CakeHoles.Pt} (h : p.1 ∈ Set.Ioo (0:ℝ) 5) : (mirror D p).1 ∈ Set.Ioo (0:ℝ) 5 :=
  ⟨by simp only [mirror]; linarith [h.2],by simp only [mirror]; linarith [h.1]⟩

lemma Indep.add (h : Indep D P J) (p : CakeHoles.Pt) (j : ℤ) (new : p ∉ P)
    (fresh : (∃ i, CakeMoving.coord i p ∉ Space D P i) ∨
      (mirror D p ∈ P ∧ J (mirror D p) = 5-j ∧ Port D j p)) :
    Indep D (insert p P) (Function.update J p j) := by
  intro S subS ne inner clean
  have prev (x) (m : x ∈ S) (e : x ≠ p) : x ∈ P := (mem_insert.mp (subS m)).resolve_left e
  have old (x) (m : x ∈ P) : Function.update J p j x = J x :=
    Function.update_of_ne (show x ≠ p from fun e => new (e ▸ m)) _ _
  have prior (x) (m : x ∈ S) (l : x ∈ P) (y) (v : y ∈ S) (w : y ∈ P) : ¬Pair D J x y := by
    have z := clean x m y v
    rwa [Pair,old x l,old y w] at z
  by_cases mp : p ∈ S
  case neg =>
    have a : S ⊆ P := fun x m => prev x m (fun e => mp (e ▸ m))
    exact h S a ne inner (fun x m y v => prior x m (a m) y v (a v))
  have eS : S.erase p ⊆ P := fun x m => prev x (mem_erase.mp m).2 (mem_erase.mp m).1
  rcases fresh with ⟨i,k⟩|⟨m,jm,port⟩
  · exact ⟨p,mp,i,fun e => k (Space.sub i eS e)⟩
  let q := mirror D p
  have np : q ≠ p := fun e => new (e ▸ (show q ∈ P from m))
  have out : q ∉ S := by
    intro z
    apply clean p mp q z
    simp only [Pair,old q m,Function.update_self]
    exact ⟨rfl,jm,port⟩
  let T := insert q (S.erase p)
  have subT : T ⊆ P := insert_subset m eS
  have no (x) (mx : x ∈ T) : x ≠ p := fun e => new (e ▸ subT mx)
  have ct (x) (a : x ∈ T) (y) (b : y ∈ T) : ¬Pair D J x y := by
    intro w
    by_cases u : x = q
    · have t : y = p := w.1.trans ((congrArg (mirror D) u).trans (twice D p))
      exact no y b t
    by_cases v : y = q
    · have t : x = p := (twice D x).symm.trans (congrArg (mirror D) (w.1.symm.trans v) |>.trans (twice D p))
      exact no x a t
    exact prior x (mem_erase.mp ((mem_insert.mp a).resolve_left u)).2 (subT a)
      y (mem_erase.mp ((mem_insert.mp b).resolve_left v)).2 (subT b) w
  have it (x) (a : x ∈ T) : x.1 ∈ Set.Ioo (0:ℝ) 5 := by
    rcases mem_insert.mp a with rfl|a
    · exact flipI (inner _ mp)
    exact inner x (mem_erase.mp a).2
  obtain ⟨x,mx,i,fre⟩ := h T subT ⟨q,mem_insert_self _ _⟩ it ct
  by_cases xq : x=q
  · subst x
    refine ⟨p,mp,i,fun h' => fre (Space.mir _ _ (Space.sub _ ?_ h'))⟩
    intro u l
    exact mem_erase.mpr ⟨fun e => out (e ▸ (mem_erase.mp l).2),mem_insert_of_mem l⟩
  have xm := (mem_erase.mp ((mem_insert.mp mx).resolve_left xq)).2
  refine ⟨x,xm,i,fun h' => fre ((show Space D (S.erase x) i ≤ Space D (T.erase x) i from ?_) h')⟩
  apply Submodule.span_le.mpr
  intro v mv
  rcases mv with e|e|⟨u,l,rfl⟩
  · rw [e]; exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [e]; exact Space.top _
  obtain ⟨a,b⟩ := mem_erase.mp l
  by_cases up : u=p
  · rw [up,← twice D p]
    exact Space.mir i q (Space.mem i (mem_erase.mpr ⟨Ne.symm xq,mem_insert_self _ _⟩))
  exact Space.mem _ (mem_erase.mpr ⟨a,mem_insert_of_mem (mem_erase.mpr ⟨up,b⟩)⟩)


lemma xrev (j : ℤ) (p : CakeHoles.Pt) :
    X (5-j) (mirror D p) d = 5*d-X j p d := by
  simp only [X,CakeBands.liftPt,mirror,Int.cast_sub,Int.cast_ofNat]; ring
lemma zrev (j : ℤ) (p : CakeHoles.Pt) :
    Z (5-j) (mirror D p) d = 2*D+3*d-Z j p d := by
  have u : CakeBands.bit (5-j) = 1-CakeBands.bit j := by
    unfold CakeBands.bit
    exact_mod_cast (show (5-j)%2=1-j%2 by omega)
  simp only [Z,CakeBands.liftPt,mirror,Y,CakeBands.step,u,Int.cast_sub,Int.cast_ofNat]
  ring

lemma noeq (i : Fin 2) (j k : ℤ) (x : ℝ) (p : CakeHoles.Pt) (d : ℝ) :
    ∀ᶠ e in 𝓝[>] d, CakeMoving.coord i (CakeBands.liftPt k p e) = CakeMoving.coord i (CakeBands.liftPt j (x,x) e) →
      k = j ∧ CakeMoving.coord i p = x := by
  by_cases eq : CakeMoving.coord i (CakeBands.liftPt k p d) = CakeMoving.coord i (CakeBands.liftPt j (x,x) d)
  · filter_upwards [self_mem_nhdsWithin] with e de
    change d < e at de
    intro h
    simp only [CakeMoving.coord,CakeBands.liftPt] at h eq ⊢
    split at h <;> rename_i hi <;> simp only [hi,if_true,if_false] at eq ⊢
    · have hh : ((k:ℝ)-j)*(e-d) = 0 := by linarith
      have he : k = j := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr de.ne'))
      rw [he] at h
      exact ⟨he,by linarith⟩
    have hh : (CakeBands.step k-CakeBands.step j)*(e-d) = 0 := by linarith
    have he := CakeBands.stepInj (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr de.ne')))
    rw [he] at h
    exact ⟨he,by linarith⟩
  have cont (u : CakeHoles.Pt) (k : ℤ) : Continuous (fun h => CakeMoving.coord i (CakeBands.liftPt k u h)) := by
    unfold CakeMoving.coord CakeBands.liftPt; split <;> fun_prop
  exact ((show ∀ᶠ e in 𝓝 d, CakeMoving.coord i (CakeBands.liftPt k p e) ≠ CakeMoving.coord i (CakeBands.liftPt j (x,x) e) from
    (isOpen_ne_fun (cont p k) (cont (x,x) j)).mem_nhds eq).filter_mono nhdsWithin_le_nhds).mono
      (fun _ l u => (l u).elim)

lemma get (h : Shape D d r (F d)) (i : Fin 2) (x : ℝ) (j : ℤ) :
    ∃ p : CakeHoles.Pt, CakeMoving.coord i p = x ∧ On D d (F d) j p := by
  by_cases t : i = 0
  · refine ⟨(x,W D d (F d) (X j (x,x) d)+j+CakeBands.step j*d),by simp [CakeMoving.coord,t],?_⟩
    simp only [On,X,Z,CakeBands.liftPt]
    ring
  obtain ⟨z,k⟩ := h.home (Z j (x,x) d)
  refine ⟨(z+j-j*d,x),by simp [CakeMoving.coord,t],?_⟩
  unfold On
  rwa [show X j (z+j-j*d,x) d = z by simp only [X,CakeBands.liftPt]; ring]

lemma fresh {p : CakeHoles.Pt} (i : Fin 2) {S : CakeHoles.Pt → Prop}
    (f : ∀ᶠ q in 𝓝 p, S q) :
    ∃ q : CakeHoles.Pt, CakeMoving.coord i q = CakeMoving.coord i p ∧ S q ∧ ∃ k, CakeMoving.coord k q ∉ Space D P k := by
  have l (x : ℝ) (k : Fin 2) (r : ℝ → CakeHoles.Pt) (c : Continuous r) (e : r x = p) :
      ∃ u, S (r u) ∧ u ∉ Space D P k := by
    have ev : ∀ᶠ u in 𝓝 x, S (r u) := (c.tendsto x).eventually (e.symm ▸ f)
    obtain ⟨a,b,⟨ha,hb⟩,v⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
    obtain ⟨u,m,n,w⟩ := CakeSignal.pick (Space.cnt D P k) a b (ha.trans hb)
    exact ⟨u,v ⟨m,n⟩,w⟩
  by_cases z : i = 0
  · obtain ⟨u,m,n⟩ := l p.2 1 (fun y => (p.1,y)) (by fun_prop) rfl
    exact ⟨(p.1,u),by simp [CakeMoving.coord,z],m,1,n⟩
  obtain ⟨u,m,n⟩ := l p.1 0 (fun x => (x,p.2)) (by fun_prop) rfl
  exact ⟨(u,p.2),by simp [CakeMoving.coord,z],m,0,n⟩

lemma ports {p : CakeHoles.Pt} (h : Shape D d r (F d)) (o : pocket d r (X j p d)) :
    Port D j p := by
  intro hj jk
  have l : (0:ℝ) ≤ j := by exact_mod_cast hj
  have u : (j:ℝ) ≤ 5 := by exact_mod_cast jk
  have pd := h.pos
  have pos : 0 ≤ D-d := by linarith [h.small]
  have a := mul_nonneg l pos
  have b := mul_le_mul_of_nonneg_right u pos
  rcases o with o|o
  · left
    simp only [X,CakeBands.liftPt,abs_le] at o ⊢
    constructor <;> linarith [h.big,h.lim]
  right
  simp only [X,CakeBands.liftPt,abs_le] at o ⊢
  constructor <;> linarith [h.big,h.lim]

lemma twin {p : CakeHoles.Pt} (h : Family D d r L B P J F)
    (mp : mirror D p ∈ P) (jm : J (mirror D p) = 5-j)
    (new : p ∉ P) (a : |X j p d+d| < r ∨ |X j p d-6*d| < r) :
    FamilyP D (insert p P) (Function.update J p j) := by
  have ev : ∀ᶠ e in 𝓝 d, pocket e r (X j p e) := by
    rcases a with v|v
    · filter_upwards [CakePocket.below (f:=fun e => |X j p e+e|) (g:=fun _ => r)
        (by unfold X CakeBands.liftPt; fun_prop) continuous_const v] with e h
      exact .inl h.le
    filter_upwards [CakePocket.below (f:=fun e => |X j p e-6*e|) (g:=fun _ => r)
      (by unfold X CakeBands.liftPt; fun_prop) continuous_const v] with e h
    exact .inr h.le
  refine ⟨d,r,L,B,F,h.joint,h.l,h.small,h.bound,?_⟩
  filter_upwards [h.ok,ev] with e t m
  refine ⟨t.1,t.2.1,?_⟩
  intro q u
  rcases mem_insert.mp u with rfl|u
  · have z := t.2.2 _ mp
    rw [jm,On,xrev,zrev,t.1.rev m] at z
    rw [Function.update_self,On]
    linarith
  rw [Function.update_of_ne (show q ≠ p from fun e => new (e ▸ u))]
  exact t.2.2 q u


lemma extend (h : Family D d r L B P J F) (ind : Indep D P J)
    (m0 : (0,0) ∈ P) (m5 : lastPt D ∈ P) (j0 : J (0,0) = 0) (j5 : J (lastPt D) = 5)
    (i : Fin 2) (x : ℝ) (old : ∀ q ∈ P, CakeMoving.coord i q ≠ x) (j : ℤ) :
    ∃ p : CakeHoles.Pt, CakeMoving.coord i p = x ∧ FamilyP D (insert p P) (Function.update J p j) ∧
      Indep D (insert p P) (Function.update J p j) := by
  have both := P.eventually_all.mpr (fun q _ => (noeq i j (J q) x q d).and
    (noeq i j (5-J q) x (mirror D q) d))
  obtain ⟨e,f,k⟩ := ((h.around.filter_mono nhdsWithin_le_nhds).and both).exists
  have shape := f.ok.self_of_nhds.1
  obtain ⟨p,px,onp⟩ := get shape i x j
  have new : p ∉ P := fun a => old p a px
  have ee : CakeMoving.coord i (CakeBands.liftPt j (x,x) e) = CakeMoving.coord i (CakeBands.liftPt j p e) := by
    rw [← px]
    unfold CakeMoving.coord CakeBands.liftPt
    split <;> simp
  have ne (q : CakeHoles.Pt) (m : q ∈ P) : X j p e ≠ X (J q) q e := by
    intro l
    have g := f.ok.self_of_nhds.2.2 q m
    have u : Z j p e = Z (J q) q e := onp.symm.trans ((congrArg (W D e (F e)) l).trans g)
    exact old q m ((k q m).1 ((congrArg (CakeMoving.coord i) (Prod.ext l.symm u.symm)).trans ee.symm)).2
  let z := X j p e
  let s := (e/10+r)/2
  have a : e/10 < s := by unfold s; linarith [shape.rad]
  have b : s < r := by unfold s; linarith [shape.rad]
  have alt : (∃ m : Bool, Places P J m e 0 s z) ∨
      (mirror D p ∈ P ∧ J (mirror D p) = 5-j ∧ pocket e s z) := by
    have st0 : X (J (0,0)) (0,0) e = 0 := by simp [X,CakeBands.liftPt,j0]
    have st5 : X (J (lastPt D)) (lastPt D) e = 5*e := by
      rw [j5]; norm_num [lastPt,X,CakeBands.liftPt]
    have ready (m : Bool) (o : Room m 0 e s z)
        (off : ∀ q ∈ P, m = true → z ≠ 5*e-X (J q) q e) :
        Places P J m e 0 s z := by
      have u (q) (v : q ∈ P) : Off m 0 e z (X (J q) q e) :=
        ⟨abs_pos.mpr (sub_ne_zero.mpr (ne q v)),fun y => abs_pos.mpr (sub_ne_zero.mpr (off q v y))⟩
      exact ⟨o,by simpa only [st0] using u _ m0,by simpa only [st5] using u _ m5,u⟩
    by_cases area : pocket e s z
    case neg =>
      left
      refine ⟨false,ready _ ⟨by simp,?_⟩ (by simp)⟩
      simp only [pocket,not_or,not_le] at area
      simpa using area
    have ar : pocket e r z := area.imp (fun l => l.trans b.le) (fun l => l.trans b.le)
    by_cases contact : ∃ q ∈ P, z=5*e-X (J q) q e
    · right
      obtain ⟨q,m,l⟩ := contact
      have l' : X (5-J q) (mirror D q) e = z := (xrev _ _).trans l.symm
      have t := f.ok.self_of_nhds.2.2 q m
      have u : Z (5-J q) (mirror D q) e = Z j p e := by
        rw [zrev,← t,← onp]
        change _ = W D e (F e) z
        rw [show X (J q) q e = 5*e-z by linarith,shape.rev ar]
        ring
      have kk := (k _ m).2 ((congrArg (CakeMoving.coord i) (Prod.ext l' u)).trans ee.symm)
      have eq : mirror D q = p := by
        unfold z X at l'
        unfold Z at u
        rw [kk.1] at l' u
        simp only [CakeBands.liftPt] at l' u
        exact Prod.ext (by linarith) (by linarith)
      rw [show mirror D p = q by rw [← eq,twice]]
      exact ⟨m,by omega,area⟩
    push Not at contact
    left
    refine ⟨true,ready _ ⟨fun _ => abs_pos.mpr (sub_ne_zero.mpr ?_),by simp⟩ (fun q v _ => contact q v)⟩
    intro bad
    rcases area with l|l <;> linarith [abs_le.mp l,shape.pos,shape.lim]
  rcases alt with ⟨m,l⟩|⟨v,w,area⟩
  · have ev := grow f a b onp l
    obtain ⟨q,lq,t,free⟩ := fresh (D:=D) (P:=P) i ev
    have nq : q ∉ P := fun m => old _ m (lq.trans px)
    exact ⟨q,lq.trans px,t nq,ind.add q j nq (.inl free)⟩
  have ar := area.imp (fun l => l.trans_lt b) (fun l => l.trans_lt b)
  exact ⟨p,px,twin f v w new ar,ind.add p j new
    (.inr ⟨v,w,ports shape (area.imp (fun l => l.trans b.le) (fun l => l.trans b.le))⟩)⟩


lemma realizeF (h : FamilyP D P J) : ∃ d r g, Shape D d r g ∧
    (∀ p ∈ P, On D d g (J p) p) ∧ CakeBands.Cones D P J d := by
  obtain ⟨d,r,L,B,F,H⟩ := h
  have t := P.eventually_all.mpr (fun q _ => P.eventually_all.mpr
    (fun p _ => noeq 0 (J p) (J q) p.1 q d))
  obtain ⟨e,⟨s,_,onp⟩,k⟩ := ((H.ok.filter_mono nhdsWithin_le_nhds).and t).exists
  have a := s.pos
  have b := s.big
  have c := s.small
  refine ⟨e,r,F e,s,onp,by linarith,by linarith,?_,?_⟩
  · intro p m
    have l := s.close (X (J p) p e)
    rw [onp p m] at l
    exact lt_trans l (by linarith)
  intro p m q n ne
  have pp : CakeBands.liftPt (J p) p e = (X (J p) p e,W D e (F e) (X (J p) p e)) :=
    Prod.ext rfl (onp p m).symm
  have qq : CakeBands.liftPt (J q) q e = (X (J q) q e,W D e (F e) (X (J q) q e)) :=
    Prod.ext rfl (onp q n).symm
  rw [pp,qq]
  rcases lt_trichotomy (X (J p) p e) (X (J q) q e) with l|l|l
  · exact .inl (s.sec l)
  · have rj := (k q n p m l.symm).1
    have e' := pp.trans ((congrArg (fun x => (x,W D e (F e) x)) l).trans qq.symm)
    rw [rj] at e'
    simp only [CakeBands.liftPt,Prod.mk.injEq] at e'
    exact (ne (Prod.ext (by linarith) (by linarith))).elim
  exact .inr (s.sec l)

structure Board (D M : ℝ) (P : CakeHoles.Graph) : Prop where
  positive : 0 < D
  lower : 1000 * D ≤ M
  upper : M ≤ 1/16
  start : ((0,0) : CakeHoles.Pt) ∈ P
  stop : lastPt D ∈ P
  frame : ∃ (b : ℝ) (z : CakeHoles.Pt → ℤ), z (0,0) = 0 ∧ z (lastPt D) = 5 ∧
    (∀ p ∈ P, CakeBands.window b M p.1 (z p)) ∧ Indep D P z ∧ FamilyP D P z

lemma initBoard {M : ℝ} (p : 0 < D) (l : 1000 * D ≤ M) (u : M ≤ 1/16) :
    Board D M {(0,0),lastPt D} := by
  refine ⟨p,l,u,by simp,by simp,-1/2,fun q => if q.1=0 then 0 else 5,by simp,
    by norm_num [lastPt],?_,?_,initF D p⟩
  · intro q m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> norm_num [CakeBands.window,lastPt] <;> (try constructor) <;> linarith
  intro S l ne inner
  obtain ⟨q,m⟩ := ne
  have h := inner q m
  rcases mem_insert.mp (l m) with rfl|r
  · exact (lt_irrefl _ h.1).elim
  rw [mem_singleton.mp r] at h
  exact (lt_irrefl _ h.2).elim

lemma Board.tight {D M : ℝ} {P : CakeHoles.Graph} (g : Board D M P) : CakeHoles.Tight P := by
  obtain ⟨b,z,_,_,w,_,fam⟩ := g.frame
  obtain ⟨d,_,_,_,_,f⟩ := realizeF fam
  have one (p : CakeHoles.Pt) (m : p ∈ P) (q : CakeHoles.Pt) (n : q ∈ P) (h : z p < z q) : CakeHoles.Edge p q := by
    have v : (z p:ℝ)+1 ≤ z q := by exact_mod_cast h
    have a := abs_lt.mp (CakeBands.far f m).2
    have c := abs_lt.mp (CakeBands.far f n).2
    unfold CakeHoles.Edge
    constructor <;> linarith [(w p m).2,(w q n).1,g.lower,g.positive]
  intro p m q n
  rcases eq_or_ne p q with e|ne
  · exact .inl e
  rcases lt_trichotomy (z p) (z q) with l|e|l
  · exact .inr (.inl (one p m q n l))
  · have a := f.2.2.2 p m q n ne
    rw [e] at a
    simp only [CakeHoles.Edge,CakeBands.liftPt] at a
    right
    rcases a with k|k
    · left; unfold CakeHoles.Edge; constructor <;> linarith
    right; unfold CakeHoles.Edge; constructor <;> linarith
  exact .inr (.inr (one q n p m l))

lemma Board.reduce {D M N : ℝ} {P : CakeHoles.Graph} (g : Board D M P) (l : 1000 * D ≤ N)
    (u : N ≤ M) : Board D N P := by
  obtain ⟨b,z,a,h,w,i,f⟩ := g.frame
  refine ⟨g.positive,l,u.trans g.upper,g.start,g.stop,b,z,a,h,?_,i,f⟩
  intro p m
  unfold CakeBands.window
  constructor <;> linarith [(w p m).1,(w p m).2]

lemma observePt {D M : ℝ} {P : CakeHoles.Graph} (g : Board D (4*M) P) (lo : 1000*D ≤ M)
    (i : Fin 2) (x : ℝ) :
    ∃ Q : CakeHoles.Graph, Board D M Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, CakeMoving.coord i a = x := by
  have pp := g.positive
  have u := g.upper
  have pm : 0 < M := by linarith
  by_cases old : ∃ a ∈ P, CakeMoving.coord i a = x
  · exact ⟨P,g.reduce lo (by linarith),Subset.rfl,old⟩
  push Not at old
  obtain ⟨b,z,h0,h4,w,ind,d,r,L,B,F,f⟩ := g.frame
  obtain ⟨c,j,shift,wx⟩ := CakeBands.shiftWindow b M x pm (by linarith)
  obtain ⟨a,ax,nf,ni⟩ := extend f ind g.start g.stop h0 h4 i x old j
  have fresh (p : CakeHoles.Pt) (m : p ∈ P) : p ≠ a := fun h => old p m (h.symm ▸ ax)
  let y := Function.update z a j
  have ya : y a = j := Function.update_self _ _ _
  have yz (p : CakeHoles.Pt) (m : p ∈ P) : y p = z p := Function.update_of_ne (fresh _ m) _ _
  obtain ⟨_,_,_,_,_,FF⟩ := realizeF nf
  refine ⟨insert a P,⟨pp,lo,by linarith,mem_insert_of_mem g.start,mem_insert_of_mem g.stop,
    c,y,(yz _ g.start).trans h0,(yz _ g.stop).trans h4,?_,ni,nf⟩,
      subset_insert _ _,a,mem_insert_self _ _,ax⟩
  intro p m
  rcases mem_insert.mp m with h|h
  · rw [h,ya]
    have bnd := abs_lt.mp (CakeBands.far FF (mem_insert_self a P)).2
    unfold CakeMoving.coord at ax
    split at ax <;> unfold CakeBands.window <;> constructor <;> linarith [wx.1,wx.2]
  rw [yz p h]
  unfold CakeBands.window
  constructor <;> linarith [(w p h).1,(w p h).2,abs_le.mp shift]


end
end CakePocket

open MeasureTheory Finset Filter Topology CakeHoles CakeMoving CakeBands
namespace CakePocket
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
variable {D d r M : ℝ} {P : CakeHoles.Graph} {J : CakeHoles.Pt → ℤ}
    {a b c e : CakeHoles.Pt} {g : ℝ → ℝ}

lemma add3 {V : Submodule ℚ ℝ} {x : ℝ} (h : x ∈ V) : 3*x ∈ V := by
  convert V.smul_mem (3:ℚ) h using 1
  norm_num [Rat.smul_def]
lemma div3 {V : Submodule ℚ ℝ} {x : ℝ} (h : x ∈ V) : x/3 ∈ V := by
  convert V.smul_mem ((3:ℚ)⁻¹) h using 1
  norm_num [Rat.smul_def,div_eq_mul_inv,mul_comm]

lemma avoid2 (ind : Indep D P J)
    (ma : a ∈ P) (ia : a.1 ∈ Set.Ioo (0:ℝ) 5)
    (mb : b ∈ P) (ib : b.1 ∈ Set.Ioo (0:ℝ) 5)
    (nab : a ≠ b)
    (clean : ∀ p ∈ ({a,b} : CakeHoles.Graph), ∀ q ∈ ({a,b} : CakeHoles.Graph), ¬ Pair D J p q)
    (hx : a.1 + b.1 = 5)
    (hy : a.2 + (-1)*b.2 = 4-Y D) : False := by
  let S : CakeHoles.Graph := {a,b}
  have subS : S ⊆ P := by intro x h; simp only [S,mem_insert,mem_singleton] at h; grind
  have mid : ∀ p ∈ S, p.1 ∈ Set.Ioo (0:ℝ) 5 := by
    simp only [S,forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨ia,ib⟩
  obtain ⟨p,m,i,free⟩ := ind S subS (by simp [S]) mid clean
  let V := Space D (S.erase p) i
  have four : (4:ℝ) ∈ V := by simpa using Space.num (D:=D) (P:=S.erase p) i 4
  have five : (5:ℝ) ∈ V := by simpa using Space.num (D:=D) (P:=S.erase p) i 5
  have top : Y D ∈ V := Space.top _
  have ha (ne : a ≠ p) : CakeMoving.coord i a ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  have hb (ne : b ≠ p) : CakeMoving.coord i b ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  simp only [S,mem_insert,mem_singleton] at m
  rcases m with hm|hm <;> subst p
  · apply free
    have hb := hb (Ne.symm nab)
    fin_cases i
    · change a.1 ∈ V
      change b.1 ∈ V at hb
      exact (show a.1 = 5-b.1 by linarith only [hx]).symm ▸ (show (5-b.1) ∈ V from (V.sub_mem five hb))
    · change a.2 ∈ V
      change b.2 ∈ V at hb
      exact (show a.2 = 4-Y D+b.2 by linarith only [hy]).symm ▸ (show (4-Y D+b.2) ∈ V from (V.add_mem (V.sub_mem four top) hb))
  · apply free
    have ha := ha nab
    fin_cases i
    · change b.1 ∈ V
      change a.1 ∈ V at ha
      exact (show b.1 = 5-a.1 by linarith only [hx]).symm ▸ (show (5-a.1) ∈ V from (V.sub_mem five ha))
    · change b.2 ∈ V
      change a.2 ∈ V at ha
      exact (show b.2 = -(4-Y D-a.2) by linarith only [hy]).symm ▸ (show (-(4-Y D-a.2)) ∈ V from (V.neg_mem (V.sub_mem (V.sub_mem four top) ha)))

lemma avoid3 (ind : Indep D P J)
    (ma : a ∈ P) (ia : a.1 ∈ Set.Ioo (0:ℝ) 5)
    (mb : b ∈ P) (ib : b.1 ∈ Set.Ioo (0:ℝ) 5)
    (mc : c ∈ P) (ic : c.1 ∈ Set.Ioo (0:ℝ) 5)
    (nab : a ≠ b)
    (nac : a ≠ c)
    (nbc : b ≠ c)
    (clean : ∀ p ∈ ({a,b,c} : CakeHoles.Graph), ∀ q ∈ ({a,b,c} : CakeHoles.Graph), ¬ Pair D J p q)
    (hx : a.1 + b.1 + (-1)*c.1 = 0)
    (hy : (3)*a.2 + (-1)*b.2 + c.2 = 4) : False := by
  let S : CakeHoles.Graph := {a,b,c}
  have subS : S ⊆ P := by intro x h; simp only [S,mem_insert,mem_singleton] at h; grind
  have mid : ∀ p ∈ S, p.1 ∈ Set.Ioo (0:ℝ) 5 := by
    simp only [S,forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨ia,ib,ic⟩
  obtain ⟨p,m,i,free⟩ := ind S subS (by simp [S]) mid clean
  let V := Space D (S.erase p) i
  have four : (4:ℝ) ∈ V := by simpa using Space.num (D:=D) (P:=S.erase p) i 4
  have ha (ne : a ≠ p) : CakeMoving.coord i a ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  have hb (ne : b ≠ p) : CakeMoving.coord i b ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  have hc (ne : c ≠ p) : CakeMoving.coord i c ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  simp only [S,mem_insert,mem_singleton] at m
  rcases m with hm|hm|hm <;> subst p
  · apply free
    have hb := hb (Ne.symm nab)
    have hc := hc (Ne.symm nac)
    fin_cases i
    · change a.1 ∈ V
      change b.1 ∈ V at hb
      change c.1 ∈ V at hc
      exact (show a.1 = 0-b.1+c.1 by linarith only [hx]).symm ▸ (show (0-b.1+c.1) ∈ V from (V.add_mem (V.sub_mem V.zero_mem hb) hc))
    · change a.2 ∈ V
      change b.2 ∈ V at hb
      change c.2 ∈ V at hc
      exact (show a.2 = (4+b.2-c.2)/3 by linarith only [hy]).symm ▸ (show ((4+b.2-c.2)/3) ∈ V from (div3 (V.sub_mem (V.add_mem four hb) hc)))
  · apply free
    have ha := ha nab
    have hc := hc (Ne.symm nbc)
    fin_cases i
    · change b.1 ∈ V
      change a.1 ∈ V at ha
      change c.1 ∈ V at hc
      exact (show b.1 = 0-a.1+c.1 by linarith only [hx]).symm ▸ (show (0-a.1+c.1) ∈ V from (V.add_mem (V.sub_mem V.zero_mem ha) hc))
    · change b.2 ∈ V
      change a.2 ∈ V at ha
      change c.2 ∈ V at hc
      exact (show b.2 = -(4-3*a.2-c.2) by linarith only [hy]).symm ▸ (show (-(4-3*a.2-c.2)) ∈ V from (V.neg_mem (V.sub_mem (V.sub_mem four (add3 ha)) hc)))
  · apply free
    have ha := ha nac
    have hb := hb nbc
    fin_cases i
    · change c.1 ∈ V
      change a.1 ∈ V at ha
      change b.1 ∈ V at hb
      exact (show c.1 = -(0-a.1-b.1) by linarith only [hx]).symm ▸ (show (-(0-a.1-b.1)) ∈ V from (V.neg_mem (V.sub_mem (V.sub_mem V.zero_mem ha) hb)))
    · change c.2 ∈ V
      change a.2 ∈ V at ha
      change b.2 ∈ V at hb
      exact (show c.2 = 4-3*a.2+b.2 by linarith only [hy]).symm ▸ (show (4-3*a.2+b.2) ∈ V from (V.add_mem (V.sub_mem four (add3 ha)) hb))

lemma avoid4 (ind : Indep D P J)
    (ma : a ∈ P) (ia : a.1 ∈ Set.Ioo (0:ℝ) 5)
    (mb : b ∈ P) (ib : b.1 ∈ Set.Ioo (0:ℝ) 5)
    (mc : c ∈ P) (ic : c.1 ∈ Set.Ioo (0:ℝ) 5)
    (me : e ∈ P) (ie : e.1 ∈ Set.Ioo (0:ℝ) 5)
    (nab : a ≠ b)
    (nac : a ≠ c)
    (nbc : b ≠ c)
    (nae : a ≠ e)
    (nbe : b ≠ e)
    (nce : c ≠ e)
    (clean : ∀ p ∈ ({a,b,c,e} : CakeHoles.Graph), ∀ q ∈ ({a,b,c,e} : CakeHoles.Graph), ¬ Pair D J p q)
    (hx : (-1)*a.1 + b.1 + c.1 + (-1)*e.1 = 0)
    (hy : a.2 + b.2 + (-1)*c.2 + e.2 = 4 ∨
      (-1)*a.2 + (-1)*b.2 + c.2 + e.2 = 4 ∨
      (-1)*a.2 + b.2 + (-1)*c.2 + (-1)*e.2 = 4-2*Y D) : False := by
  let S : CakeHoles.Graph := {a,b,c,e}
  have subS : S ⊆ P := by intro x h; simp only [S,mem_insert,mem_singleton] at h; grind
  have mid : ∀ p ∈ S, p.1 ∈ Set.Ioo (0:ℝ) 5 := by
    simp only [S,forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨ia,ib,ic,ie⟩
  obtain ⟨p,m,i,free⟩ := ind S subS (by simp [S]) mid clean
  let V := Space D (S.erase p) i
  have four : (4:ℝ) ∈ V := by simpa using Space.num (D:=D) (P:=S.erase p) i 4
  have top : Y D ∈ V := Space.top _
  have ha (ne : a ≠ p) : CakeMoving.coord i a ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  have hb (ne : b ≠ p) : CakeMoving.coord i b ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  have hc (ne : c ≠ p) : CakeMoving.coord i c ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  have he (ne : e ≠ p) : CakeMoving.coord i e ∈ V := Space.mem _ (mem_erase.mpr ⟨ne,by simp [S]⟩)
  simp only [S,mem_insert,mem_singleton] at m
  rcases m with hm|hm|hm|hm <;> subst p
  · apply free
    have hb := hb (Ne.symm nab)
    have hc := hc (Ne.symm nac)
    have he := he (Ne.symm nae)
    fin_cases i
    · change a.1 ∈ V
      change b.1 ∈ V at hb
      change c.1 ∈ V at hc
      change e.1 ∈ V at he
      exact (show a.1 = -(0-b.1-c.1+e.1) by linarith only [hx]).symm ▸ (show (-(0-b.1-c.1+e.1)) ∈ V from (V.neg_mem (V.add_mem (V.sub_mem (V.sub_mem V.zero_mem hb) hc) he)))
    · change a.2 ∈ V
      change b.2 ∈ V at hb
      change c.2 ∈ V at hc
      change e.2 ∈ V at he
      rcases hy with hy|hy|hy
      · exact (show a.2 = 4-b.2+c.2-e.2 by linarith only [hy]).symm ▸ (show (4-b.2+c.2-e.2) ∈ V from (V.sub_mem (V.add_mem (V.sub_mem four hb) hc) he))
      · exact (show a.2 = -(4+b.2-c.2-e.2) by linarith only [hy]).symm ▸ (show (-(4+b.2-c.2-e.2)) ∈ V from (V.neg_mem (V.sub_mem (V.sub_mem (V.add_mem four hb) hc) he)))
      · exact (show a.2 = -(4-(Y D+Y D)-b.2+c.2+e.2) by linarith only [hy]).symm ▸ (show (-(4-(Y D+Y D)-b.2+c.2+e.2)) ∈ V from (V.neg_mem (V.add_mem (V.add_mem (V.sub_mem (V.sub_mem four (V.add_mem top top)) hb) hc) he)))
  · apply free
    have ha := ha nab
    have hc := hc (Ne.symm nbc)
    have he := he (Ne.symm nbe)
    fin_cases i
    · change b.1 ∈ V
      change a.1 ∈ V at ha
      change c.1 ∈ V at hc
      change e.1 ∈ V at he
      exact (show b.1 = 0+a.1-c.1+e.1 by linarith only [hx]).symm ▸ (show (0+a.1-c.1+e.1) ∈ V from (V.add_mem (V.sub_mem (V.add_mem V.zero_mem ha) hc) he))
    · change b.2 ∈ V
      change a.2 ∈ V at ha
      change c.2 ∈ V at hc
      change e.2 ∈ V at he
      rcases hy with hy|hy|hy
      · exact (show b.2 = 4-a.2+c.2-e.2 by linarith only [hy]).symm ▸ (show (4-a.2+c.2-e.2) ∈ V from (V.sub_mem (V.add_mem (V.sub_mem four ha) hc) he))
      · exact (show b.2 = -(4+a.2-c.2-e.2) by linarith only [hy]).symm ▸ (show (-(4+a.2-c.2-e.2)) ∈ V from (V.neg_mem (V.sub_mem (V.sub_mem (V.add_mem four ha) hc) he)))
      · exact (show b.2 = 4-(Y D+Y D)+a.2+c.2+e.2 by linarith only [hy]).symm ▸ (show (4-(Y D+Y D)+a.2+c.2+e.2) ∈ V from (V.add_mem (V.add_mem (V.add_mem (V.sub_mem four (V.add_mem top top)) ha) hc) he))
  · apply free
    have ha := ha nac
    have hb := hb nbc
    have he := he (Ne.symm nce)
    fin_cases i
    · change c.1 ∈ V
      change a.1 ∈ V at ha
      change b.1 ∈ V at hb
      change e.1 ∈ V at he
      exact (show c.1 = 0+a.1-b.1+e.1 by linarith only [hx]).symm ▸ (show (0+a.1-b.1+e.1) ∈ V from (V.add_mem (V.sub_mem (V.add_mem V.zero_mem ha) hb) he))
    · change c.2 ∈ V
      change a.2 ∈ V at ha
      change b.2 ∈ V at hb
      change e.2 ∈ V at he
      rcases hy with hy|hy|hy
      · exact (show c.2 = -(4-a.2-b.2-e.2) by linarith only [hy]).symm ▸ (show (-(4-a.2-b.2-e.2)) ∈ V from (V.neg_mem (V.sub_mem (V.sub_mem (V.sub_mem four ha) hb) he)))
      · exact (show c.2 = 4+a.2+b.2-e.2 by linarith only [hy]).symm ▸ (show (4+a.2+b.2-e.2) ∈ V from (V.sub_mem (V.add_mem (V.add_mem four ha) hb) he))
      · exact (show c.2 = -(4-(Y D+Y D)+a.2-b.2+e.2) by linarith only [hy]).symm ▸ (show (-(4-(Y D+Y D)+a.2-b.2+e.2)) ∈ V from (V.neg_mem (V.add_mem (V.sub_mem (V.add_mem (V.sub_mem four (V.add_mem top top)) ha) hb) he)))
  · apply free
    have ha := ha nae
    have hb := hb nbe
    have hc := hc nce
    fin_cases i
    · change e.1 ∈ V
      change a.1 ∈ V at ha
      change b.1 ∈ V at hb
      change c.1 ∈ V at hc
      exact (show e.1 = -(0+a.1-b.1-c.1) by linarith only [hx]).symm ▸ (show (-(0+a.1-b.1-c.1)) ∈ V from (V.neg_mem (V.sub_mem (V.sub_mem (V.add_mem V.zero_mem ha) hb) hc)))
    · change e.2 ∈ V
      change a.2 ∈ V at ha
      change b.2 ∈ V at hb
      change c.2 ∈ V at hc
      rcases hy with hy|hy|hy
      · exact (show e.2 = 4-a.2-b.2+c.2 by linarith only [hy]).symm ▸ (show (4-a.2-b.2+c.2) ∈ V from (V.add_mem (V.sub_mem (V.sub_mem four ha) hb) hc))
      · exact (show e.2 = 4+a.2+b.2-c.2 by linarith only [hy]).symm ▸ (show (4+a.2+b.2-c.2) ∈ V from (V.sub_mem (V.add_mem (V.add_mem four ha) hb) hc))
      · exact (show e.2 = -(4-(Y D+Y D)+a.2-b.2+c.2) by linarith only [hy]).symm ▸ (show (-(4-(Y D+Y D)+a.2-b.2+c.2)) ∈ V from (V.neg_mem (V.add_mem (V.sub_mem (V.add_mem (V.sub_mem four (V.add_mem top top)) ha) hb) hc)))


lemma Pair.symm (p : Pair D J a b) : Pair D J b a := by
  rcases p with ⟨rfl,h,u⟩
  refine ⟨(twice D a).symm,by omega,?_⟩
  intro l k
  have t := u (by omega) (by omega)
  rw [h,xrev]
  unfold pocket
  rw [show 5*D-X (J a) a D+D= -(X (J a) a D-6*D) by ring,
    show 5*D-X (J a) a D-6*D= -(X (J a) a D+D) by ring,abs_neg,abs_neg]
  exact Or.symm t

lemma Pair.sumx (h : Pair D J a b) : a.1+b.1=5 := by rw [h.1]; simp only [mirror]; ring
lemma Pair.sumy (h : Pair D J a b) : a.2+b.2=Y D := by rw [h.1]; simp only [mirror]; ring
lemma Pair.port2 (h : Pair D J a b) (j : J a = 2) :
    a.1-2 ≤ -2*D ∨ 3*D ≤ a.1-2 := by
  have q := h.2.2 (by omega) (by omega)
  rw [j] at q
  norm_num [pocket,X,CakeBands.liftPt,abs_le] at q
  rcases q with k|k <;> [left;right] <;> linarith
lemma Pair.port1 (h : Pair D J a b) (j : J a = 1) :
    a.1-1 ≤ -3*D/2 ∨ 4*D ≤ a.1-1 := by
  have q := h.2.2 (by omega) (by omega)
  rw [j] at q
  norm_num [pocket,X,CakeBands.liftPt,abs_le] at q
  rcases q with k|k <;> [left;right] <;> linarith

lemma accurate (h : Shape D d r g)
    (w : ∀ p ∈ P, On D d g (J p) p) {p : CakeHoles.Pt} (m : p ∈ P) :
    |p.2-p.1-2*CakeBands.bit (J p)*d| < d/500 := by
  have a := h.close (X (J p) p d)
  rw [w p m] at a
  simp only [X,Z,CakeBands.liftPt,CakeBands.step,abs_lt] at a
  exact abs_lt.mpr (by constructor <;> linarith)

lemma alt (h : Shape D d r g) (w : ∀ p ∈ P, On D d g (J p) p)
    (ind : Indep D P J)
    (ma : a ∈ P) (mb : b ∈ P) (mc : c ∈ P) (me : e ∈ P)
    (ja : J a = 1) (jb : J b = 2) (jc : J c = 3) (je : J e = 4)
    (ia : a.1 ∈ Set.Ioo (0:ℝ) 5) (ib : b.1 ∈ Set.Ioo (0:ℝ) 5)
    (ic : c.1 ∈ Set.Ioo (0:ℝ) 5) (ie : e.1 ∈ Set.Ioo (0:ℝ) 5)
    (ok : CakeBands.Fair 0 (CakeBands.diff a b) (CakeBands.diff c e) a ∨ CakeBands.Fair 0 (CakeBands.diff a b) (CakeBands.diff c e) (CakeBands.diff b c) ∨
      CakeBands.Fair 0 (CakeBands.diff a b) (CakeBands.diff c e) (CakeBands.diff e (lastPt D))) : False := by
  have a' := accurate h w ma
  have b' := accurate h w mb
  have c' := accurate h w mc
  have e' := accurate h w me
  norm_num [ja,jb,jc,je,CakeBands.bit,abs_lt] at a' b' c' e'
  simp only [CakeBands.Fair,if_true,lastPt] at ok
  have tie : b.1-a.1=e.1-c.1 := by rcases ok with k|k|k <;> exact k.1
  have se (l : a.1+e.1=5) : b.1+c.1=5 := by linarith
  have pd := h.pos
  have sm := h.small
  have bg := h.big
  have inner : ¬ Pair D J b c := by
    intro eq
    have t := eq.sumx
    rcases eq.port2 jb with u|u <;> rcases ok with k|k|k <;>
      unfold Y at * <;> linarith
  have nbc : b ≠ c := fun q => by rw [q] at jb; omega
  by_cases p : Pair D J a e
  · have x := p.sumx
    have v := p.sumy
    have k : b.2+(-1)*c.2=4-Y D := by
      rcases ok with k|k|k
      · linarith
      · rcases p.port1 ja with u|u <;> unfold Y at * <;> linarith
      linarith
    refine avoid2 ind mb ib mc ic nbc ?_ (se x) k
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨⟨fun z => by have := z.2.1; omega,inner⟩,fun z => inner z.symm,fun z => by have := z.2.1; omega⟩
  have ne (x y : CakeHoles.Pt) (k : J x ≠ J y) : x ≠ y := fun q => k (congrArg J q)
  refine avoid4 ind ma ia mb ib mc ic me ie (ne _ _ (by omega)) (ne _ _ (by omega))
    (ne _ _ (by omega)) (ne _ _ (by omega)) (ne _ _ (by omega)) (ne _ _ (by omega)) ?_
    (by linarith only [tie]) ?_
  · intro u mu v mv k
    have := k.2.1
    simp only [mem_insert,mem_singleton] at mu mv
    rcases mu with rfl|rfl|rfl|rfl <;> rcases mv with rfl|rfl|rfl|rfl <;>
      first | exact inner k | exact inner k.symm | exact p k | exact p k.symm | omega
  rcases ok with k|k|k
  · left; linarith
  · right; left; linarith
  right; right; linarith


lemma high (h : Shape D d r g) (w : ∀ p ∈ P, On D d g (J p) p)
    (ind : Indep D P J)
    (ma : a ∈ P) (mb : b ∈ P) (mc : c ∈ P) (me : e ∈ P)
    (ja : J a = 1) (jb : J b = 2) (jc : J c = 3) (je : J e = 4)
    (ia : a.1 ∈ Set.Ioo (0:ℝ) 5) (ib : b.1 ∈ Set.Ioo (0:ℝ) 5)
    (ic : c.1 ∈ Set.Ioo (0:ℝ) 5)
    (nb : X 2 b d ≠ 0) (nc : X 3 c d ≠ 5*d)
    (ok : CakeBands.Play 0 a (CakeBands.diff b c) (CakeBands.diff e (lastPt D))) : False := by
  have a' := accurate h w ma
  have b' := accurate h w mb
  have c' := accurate h w mc
  have e' := accurate h w me
  norm_num [ja,jb,jc,je,CakeBands.bit,abs_lt] at a' b' c' e'
  have pd := h.pos
  have sm := h.small
  have bg := h.big
  simp only [CakeBands.Play,CakeBands.Fair,if_true,lastPt] at ok
  let l := 1-d-a.1
  let t := 1-d-(c.1-b.1)
  let u := 1-d-(5-e.1)
  have li : d*9/10 < l ∧ l < d*11/10 := by
    unfold l; rcases ok with k|k|k <;> unfold Y at * <;> constructor <;> linarith
  have ti : d*9/10 < t ∧ t < d*11/10 := by
    unfold t; rcases ok with k|k|k <;> unfold Y at * <;> constructor <;> linarith
  have ui : d*9/10 < u ∧ u < d*11/10 := by
    unfold u; rcases ok with k|k|k <;> unfold Y at * <;> constructor <;> linarith
  have left : W D d g (-l) = a.2-1-d := by
    have k := w _ ma
    rw [ja,On] at k
    rw [show -l = X 1 a d by simp only [X,CakeBands.liftPt,l]; push_cast; ring,k]
    norm_num [Z,CakeBands.liftPt,CakeBands.step,CakeBands.bit]
  have right : W D d g (-u) = Y D-e.2-1-d := by
    have k := w _ me
    rw [je,On] at k
    have eq := h.rev (z:=-u) (.inl (abs_le.mpr (by constructor <;> linarith [h.rad])))
    rw [show 5*d- -u=X 4 e d by simp only [X,CakeBands.liftPt,u]; push_cast; ring,k] at eq
    norm_num [Z,CakeBands.liftPt,CakeBands.step,CakeBands.bit] at eq
    unfold Y
    linarith
  have pos : X 2 b d-t=X 3 c d := by simp only [X,CakeBands.liftPt,t]; push_cast; ring
  have mid : W D d g (X 2 b d)-W D d g (X 2 b d-t) = 1+d-(c.2-b.2) := by
    have k := w _ mb
    have k' := w _ mc
    rw [jb,On] at k
    rw [jc,On] at k'
    rw [pos,k,k']
    norm_num [Z,CakeBands.liftPt,CakeBands.step,CakeBands.bit]; ring
  have aa : l=u ∧ l=t ∧ 3*a.2+(c.2-b.2)=4 := by
    have sn (x y : ℝ) (q : x < y) : W D d g (-y) < W D d g (-x) :=
      (CakeBands.monoEdge (h.sec (neg_lt_neg q))).2
    rcases ok with k|k|k
    · have eq : l=t := by unfold l t; linarith
      have le : l ≤ u := by unfold l u; linarith
      have v := le_antisymm le (le_of_not_gt (fun f => by linarith [sn l u f]))
      rw [← v] at right
      exact ⟨v,eq,by linarith⟩
    · have le : l ≤ t := by unfold l t; linarith
      have f := h.maximal li.1 le ti.2 nb (fun q => nc (pos.symm.trans q))
      linarith [h.left]
    have eq : u=t := by unfold u t; linarith
    have le : u ≤ l := by unfold l u; linarith
    have v := le_antisymm (le_of_not_gt (fun f => by linarith [sn u l f])) le
    rw [← v] at right
    exact ⟨v,v.trans eq,by linarith⟩
  have no : ¬ Pair D J b c := by
    intro eq
    have x := eq.sumx
    rcases eq.port2 jb with f|f <;> unfold t at ti <;> linarith
  have ne (x y : CakeHoles.Pt) (k : J x ≠ J y) : x ≠ y := fun q => k (congrArg J q)
  refine avoid3 ind ma ia mb ib mc ic (ne _ _ (by omega)) (ne _ _ (by omega))
    (ne _ _ (by omega)) ?_ (by unfold l t at aa; linarith) (by linarith [aa.2.2])
  intro x mx y my k
  have := k.2.1
  simp only [mem_insert,mem_singleton] at mx my
  rcases mx with rfl|rfl|rfl <;> rcases my with rfl|rfl|rfl <;>
    first | exact no k | exact no k.symm | omega

lemma advance {D d b M : ℝ} {P : CakeHoles.Graph} {z : CakeHoles.Pt → ℤ}
    (g : Board D M P) (t : ∀ p ∈ P, CakeBands.window b M p.1 (z p)) (f : CakeBands.Cones D P z d)
    {a c : CakeHoles.Pt} (ma : a ∈ P) (mc : c ∈ P) (l : CakeBands.Almost D (CakeBands.diff a c)) :
    a.1 < c.1 ∧ z c = z a+1 ∧ CakeBands.Shift d (CakeBands.bit (z a)) (CakeBands.diff a c) := by
  have l' : 1-30*D < c.1-a.1 ∧ c.1-a.1 < 1+30*D := l
  have m := g.lower
  have inc : a.1 < c.1 := by linarith [g.upper,g.positive]
  have aa := t a ma
  have cc := t c mc
  have tick : z c = z a+1 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with v|v
    · have w : (z c:ℝ) ≤ z a := by exact_mod_cast (show z c ≤ z a by omega)
      linarith [aa.1,cc.2,g.positive]
    have w : (z a:ℝ)+2 ≤ z c := by exact_mod_cast (show z a+2 ≤ z c by omega)
    linarith [aa.2,cc.1,g.positive]
  refine ⟨inc,tick,?_,?_⟩
  · have i := abs_lt.mp (CakeBands.far f ma).1
    have j := abs_lt.mp (CakeBands.far f mc).1
    rw [tick,CakeBands.nxt] at j
    simp only [abs_lt]
    constructor <;> linarith [f.1]
  have k := f.2.2.2 a ma c mc (fun e => inc.ne (congrArg Prod.fst e))
  rw [tick] at k
  rcases k with k|k
  · right
    have h := CakeBands.monoEdge k
    simp only [CakeBands.liftPt,CakeBands.step,Int.cast_add,Int.cast_one,CakeBands.nxt] at h
    simp only
    constructor <;> linarith
  left
  have h := CakeBands.monoEdge k
  simp only [CakeBands.liftPt,CakeBands.step,Int.cast_add,Int.cast_one,CakeBands.nxt] at h
  simp only
  constructor <;> linarith


lemma block {D M : ℝ} {P : CakeHoles.Graph} (g : Board D M P)
    {a b c d e f : CakeHoles.Pt} (ma : a ∈ P) (mb : b ∈ P) (mc : c ∈ P) (md : d ∈ P)
    (me : e ∈ P) (mf : f ∈ P) (sa : 0 ≤ a.1) (bc : b.1 ≤ c.1) (de : d.1 ≤ e.1) (sf : f.1 ≤ 5)
    (gap : (b=c ∧ d=e) ∨ (a=(0,0) ∧ f=lastPt D) ∨
      ((a=(0,0) ∨ f=lastPt D) ∧ (b=c ∨ d=e))) :
    ¬CakeBands.Play 0 (CakeBands.diff a b) (CakeBands.diff c d) (CakeBands.diff e f) := by
  intro ok
  obtain ⟨s,z,z0,z5,t,ind,fam⟩ := g.frame
  obtain ⟨h,r,G,H,onp,F⟩ := realizeF fam
  have hp := H.pos

  have tilt' {p q : CakeHoles.Pt} (mp : p ∈ P) (mq : q ∈ P) :
      |(CakeBands.diff p q).2-(CakeBands.diff p q).1| < 6*D := by
    simp only [abs_lt]
    constructor <;> linarith [abs_lt.mp (CakeBands.far F mp).2,abs_lt.mp (CakeBands.far F mq).2]
  have near : CakeBands.Almost D (CakeBands.diff a b) ∧ CakeBands.Almost D (CakeBands.diff c d) ∧ CakeBands.Almost D (CakeBands.diff e f) := by
    rcases ok with k|k|k
    · exact CakeBands.approx k (tilt' ma mb) (tilt' mc md) (tilt' me mf)
    · obtain ⟨l,w,v⟩ := CakeBands.approx k (tilt' ma mb) (tilt' me mf) (tilt' mc md)
      exact ⟨l,v,w⟩
    obtain ⟨v,w,l⟩ := CakeBands.approx k (tilt' mc md) (tilt' me mf) (tilt' ma mb)
    exact ⟨l,v,w⟩
  obtain ⟨ab,x,U⟩ := advance g t F ma mb near.1
  obtain ⟨cd,y,V⟩ := advance g t F mc md near.2.1
  obtain ⟨ef,u,W⟩ := advance g t F me mf near.2.2
  have posM : 0 < M := by linarith [g.positive,g.lower]
  have mono {i j : CakeHoles.Pt} (mi : i ∈ P) (mj : j ∈ P) (ij : i.1 ≤ j.1) :=
    CakeBands.rankMono posM (t i mi) (t j mj) ij
  have J := mono g.start ma sa
  have K := mono mb mc bc
  have L := mono md me de
  have N := mono mf g.stop sf
  have mid {p : CakeHoles.Pt} (m : p ∈ P) (l : 0 < z p) (w : z p < 5) : p.1 ∈ Set.Ioo (0:ℝ) 5 := by
    constructor
    · exact lt_of_not_ge (fun v => by have := mono m g.start v; omega)
    exact lt_of_not_ge (fun v => by have := mono g.stop m v; omega)
  have right {p q : CakeHoles.Pt} (m : p ∈ P) (n : q ∈ P) (k : z p ≠ z q) :
      X (z p) p h ≠ X (z q) q h := by
    have a : p ≠ q := fun v => k (congrArg z v)
    rcases F.2.2.2 p m q n a with v|v
    · exact (CakeBands.monoEdge v).1.ne
    exact (CakeBands.monoEdge v).1.ne'
  have zero (p : CakeHoles.Pt) : CakeBands.diff (0,0) p = p := by simp [CakeBands.diff]
  by_cases same : z a=0 ∧ z c=2 ∧ z e=4
  · have sol : a=(0,0) ∧ f=lastPt D := by
      have pq : b ≠ c := fun q => by have := congrArg z q; omega
      have rs : d ≠ e := fun q => by have := congrArg z q; omega
      tauto
    obtain ⟨rfl,rfl⟩ := sol
    rw [zero] at ok
    have nc := right mc g.start (by omega)
    have nd := right md g.stop (by omega)
    rw [z0,same.2.1,show X 0 (0,0) h = 0 by simp [X,CakeBands.liftPt]] at nc
    rw [z5,show z d=3 by omega,show X 5 (lastPt D) h = 5*h by norm_num [X,CakeBands.liftPt,lastPt]] at nd
    exact high H onp ind mb mc md me (by omega) (by omega) (by omega) (by omega)
      (mid mb (by omega) (by omega)) (mid mc (by omega) (by omega)) (mid md (by omega) (by omega)) nc nd ok
  have lo : 1 ≤ CakeBands.bit (z a)+CakeBands.bit (z c)+CakeBands.bit (z e) := by unfold CakeBands.bit; norm_cast; omega
  have hi : CakeBands.bit (z a)+CakeBands.bit (z c)+CakeBands.bit (z e) ≤ 2 := by unfold CakeBands.bit; norm_cast; omega
  have par (j : ℤ) : CakeBands.bit j = 0 ∨ CakeBands.bit j = 1 := CakeBands.parity j
  rcases ok with k|k|k
  · have m := CakeBands.classify0 hp k (par _) (par _) (par _) lo hi U V W
    unfold CakeBands.bit at m
    norm_cast at m
    have h1 : a ≠ (0,0) := fun q => by have := congrArg z q; omega
    have h2 : b ≠ c := fun q => by have := congrArg z q; omega
    have sol : f=lastPt D ∧ d=e := by tauto
    obtain ⟨rfl,rfl⟩ := sol
    refine alt H onp ind ma mb mc md (by omega) (by omega) (by omega) (by omega)
      (mid ma (by omega) (by omega)) (mid mb (by omega) (by omega)) (mid mc (by omega) (by omega))
      (mid md (by omega) (by omega)) (.inr (.inr k))
  · have m := CakeBands.classify0 hp k (par _) (par _) (par _) (by linarith only [lo]) (by linarith only [hi]) U W V
    unfold CakeBands.bit at m
    norm_cast at m
    have h1 : a ≠ (0,0) := fun q => by have := congrArg z q; omega
    have h2 : f ≠ lastPt D := fun q => by have := congrArg z q; omega
    have sol : b=c ∧ d=e := by tauto
    obtain ⟨rfl,rfl⟩ := sol
    exact alt H onp ind ma mb md mf (by omega) (by omega) (by omega) (by omega)
      (mid ma (by omega) (by omega)) (mid mb (by omega) (by omega)) (mid md (by omega) (by omega))
      (mid mf (by omega) (by omega)) (.inr (.inl k))
  have m := CakeBands.classify0 hp k (par _) (par _) (par _) (by linarith only [lo]) (by linarith only [hi]) V W U
  unfold CakeBands.bit at m
  norm_cast at m
  have h1 : d ≠ e := fun q => by have := congrArg z q; omega
  have h2 : f ≠ lastPt D := fun q => by have := congrArg z q; omega
  have sol : a=(0,0) ∧ b=c := by tauto
  obtain ⟨rfl,rfl⟩ := sol
  rw [zero] at k
  exact alt H onp ind mb md me mf (by omega) (by omega) (by omega) (by omega)
    (mid mb (by omega) (by omega)) (mid md (by omega) (by omega)) (mid me (by omega) (by omega))
    (mid mf (by omega) (by omega)) (.inl k)
end
end CakePocket

open MeasureTheory Finset Filter Topology CakeHoles CakeMoving CakeBands
namespace CakePocket
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
variable {D : ℝ}
def atX (p : CakeHoles.Pt) := p.1/5
def den (D : ℝ) (i : Fin 2) := CakeMoving.coord i (lastPt D)
lemma denPos (p : 0 < D) (i : Fin 2) : 0 < den D i := by
  unfold den CakeMoving.coord lastPt Y
  split <;> dsimp <;> linarith
def amount (D : ℝ) (i : Fin 2) (p : CakeHoles.Pt) := max 0 (min 1 (CakeMoving.coord i p/den D i))
lemma lastAmt (p : 0 < D) (i : Fin 2) : amount D i (lastPt D) = 1 := by
  unfold amount
  change max 0 (min 1 (den D i/den D i)) = 1
  simp [div_self (denPos p i).ne']
def Realizes (D : ℝ) (P : CakeHoles.Graph) (μ : Fin 2 → Measure ℝ) :=
  ∀ i, ∀ p ∈ P, ∀ q ∈ P, (μ i).real (Set.Icc (atX p) (atX q)) =
    max 0 (amount D i q - amount D i p)
lemma rest {P Q : CakeHoles.Graph} {μ} (le : P ⊆ Q) (m : Realizes D Q μ) : Realizes D P μ :=
  fun i p hp q hq => m i p (le hp) q (le hq)
def RegularA (μ : Fin 2 → Measure ℝ) :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → (μ 0).real (Set.Icc x y) = y-x

lemma profile {P : CakeHoles.Graph} {M : ℝ} (g : Board D M P) (i : Fin 2) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Set.Icc 0 1) = 1 ∧
      (∀ p ∈ P, ∀ q ∈ P, ν.real (Set.Icc (atX p) (atX q)) = max 0 (amount D i q - amount D i p)) ∧
      (i = 0 → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → ν.real (Set.Icc x y) = y-x) := by
  classical
  have ne : P.Nonempty := ⟨_,g.start⟩
  let ff (x : ℝ) := P.sup' ne (fun p => CakeMoving.ramp i p x)
  have cont : Continuous ff := by
    exact Continuous.finset_sup'_apply (f:=CakeMoving.ramp i) ne fun p _ => by unfold CakeMoving.ramp; fun_prop
  have touch (p : CakeHoles.Pt) (hp : p ∈ P) : ff (pos p) = CakeMoving.coord i p/4 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun q hq => CakeMoving.contact i (g.tight q hq p hp))
    exact le_trans (show CakeMoving.coord i p/4 ≤ CakeMoving.ramp i p (pos p) by simp [CakeMoving.ramp])
      (Finset.le_sup' (fun q => CakeMoving.ramp i q (pos p)) hp)
  have bound (x y : ℝ) (xy : x ≤ y) :
      CakeMoving.lo i*(y-x) ≤ ff y - ff x ∧ ff y - ff x ≤ CakeMoving.hi i*(y-x) := by
    constructor
    · obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' ne (fun p => CakeMoving.ramp i p x)
      have a : ff x = CakeMoving.ramp i p x := e
      have b : CakeMoving.ramp i p y ≤ ff y := Finset.le_sup' (fun p => CakeMoving.ramp i p y) hp
      linarith [(CakeMoving.bump i p x y xy).1]
    obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' ne (fun p => CakeMoving.ramp i p y)
    have a : ff y = CakeMoving.ramp i p y := e
    have b : CakeMoving.ramp i p x ≤ ff x := Finset.le_sup' (fun p => CakeMoving.ramp i p x) hp
    linarith [(CakeMoving.bump i p x y xy).2]
  have mono : Monotone ff := by
    intro x y xy
    have nonneg : 0 ≤ CakeMoving.lo i := by unfold CakeMoving.lo; split <;> norm_num
    exact sub_nonneg.mp ((mul_nonneg nonneg (sub_nonneg.mpr xy)).trans (bound x y xy).1)

  have pd := denPos g.positive i
  let f (x : ℝ) := (4*ff (5*x/4))/den D i
  have cf : Continuous f := by unfold f; fun_prop
  have tf (p : CakeHoles.Pt) (m : p ∈ P) : f (atX p) = CakeMoving.coord i p /den D i := by
    unfold f
    rw [show 5*atX p/4=pos p by unfold atX pos; ring,touch _ m]
    ring
  have incf : Monotone f := fun x y xy => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mono (by linarith : 5*x/4 ≤ 5*y/4)) (by norm_num)) pd.le
  have f0 : f 0 = 0 := by simpa [atX,CakeMoving.coord] using tf _ g.start
  have f1 : f 1 = 1 := by
    have h := tf _ g.stop
    rw [show atX (lastPt D) = 1 by norm_num [atX,lastPt]] at h
    exact h.trans (div_self pd.ne')
  let v (x : ℝ) := max 0 (min 1 (f x))
  have inc : Monotone v := fun _ _ xy => max_le_max le_rfl (min_le_min le_rfl (incf xy))
  have c : Continuous v := by unfold v; fun_prop
  have unit (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) : v x = f x := by
    unfold v
    rw [min_eq_right ((incf b).trans_eq f1),max_eq_right (f0.symm.trans_le (incf a))]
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
    rw [tf _ hp,tf _ hq]
    rfl
  intro h x y a b d
  rw [Measure.real,meas,ENNReal.toReal_ofReal (sub_nonneg.mpr (inc b)),
    unit x a (b.trans d), unit y (a.trans b) d]

  subst i
  have t := bound (5*x/4) (5*y/4) (by linarith)
  norm_num [CakeMoving.lo,CakeMoving.hi] at t
  simp only [f,den,lastPt,CakeMoving.coord,if_true]
  linarith

lemma model {P : CakeHoles.Graph} {M : ℝ} (g : Board D M P) :
    ∃ μ, is_cake_profile μ ∧ RegularA μ ∧ Realizes D P μ := by
  choose μ h using profile g
  exact ⟨μ,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩,(h 0).2.2.2.2 rfl,fun i => (h i).2.2.2.1⟩

lemma portion {P : CakeHoles.Graph} {M : ℝ} (g : Board D M P) {p : CakeHoles.Pt} (m : p ∈ P)
    (l : 0 ≤ atX p) (u : atX p ≤ 1) (i : Fin 2) :
    amount D i p = CakeMoving.coord i p / den D i := by
  have a := CakeMoving.coord_le (g.tight _ g.start _ m) i (by unfold atX at l; unfold pos; dsimp; linarith)
  have b : CakeMoving.coord i p ≤ den D i := CakeMoving.coord_le (g.tight _ m _ g.stop) i
    (by unfold atX at u; simp only [pos,lastPt]; linarith)
  rw [show CakeMoving.coord i (0,0)=0 by simp [CakeMoving.coord]] at a
  have pd := denPos g.positive i
  unfold amount
  rw [min_eq_right ((div_le_one pd).mpr b),max_eq_right (div_nonneg a pd.le)]

lemma value {P : CakeHoles.Graph} {M : ℝ} (g : Board D M P) {p : CakeHoles.Pt} (m : p ∈ P)
    {μ} (t : Realizes D P μ) (l : 0 ≤ atX p) (u : atX p ≤ 1) (i : Fin 2) :
    den D i * (μ i).real (Set.Icc 0 (atX p)) = CakeMoving.coord i p := by
  have a := t i _ g.start _ m
  have b : 0 ≤ amount D i p := le_max_left _ _
  rw [show atX (0,0) = 0 by norm_num [atX],show amount D i (0,0) = 0 by simp [amount,CakeMoving.coord],
    sub_zero,max_eq_right b,portion g m l u i] at a
  rw [a,mul_div_cancel₀ _ (denPos g.positive i).ne']

abbrev Active (D : ℝ) (k : ℕ) (P : CakeHoles.Graph) := Board D (CakeBands.width D k) P

lemma lowerBoard {D : ℝ} {k : ℕ} {P : CakeHoles.Graph} (g : Active D (k+1) P) : Active D k P :=
  g.reduce (CakeBands.widen g.positive k) (by rw [CakeBands.width]; linarith [CakeBands.widen g.positive k,g.positive])

lemma tick {D : ℝ} {k : ℕ} {P : CakeHoles.Graph} (g : Active D (k+1) P) (i : Fin 2) (x : ℝ) :
    ∃ Q : CakeHoles.Graph, Active D k Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, CakeMoving.coord i a = x :=
  observePt g (CakeBands.widen g.positive k) i x

lemma pointAt {D : ℝ} {k : ℕ} {P : CakeHoles.Graph} (g : Active D (k+1) P) (x : ℝ) :
    ∃ Q : CakeHoles.Graph, Active D k Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, atX a = x := by
  obtain ⟨Q,r,s,a,m,h⟩ := tick g 0 (5*x)
  change a.1 = 5*x at h
  exact ⟨Q,r,s,a,m,by unfold atX; linarith⟩

lemma listAt {D : ℝ} {P : CakeHoles.Graph} (k : ℕ) (t : ℕ → ℝ) (g : Active D (k+1) P) :
    ∃ Q : CakeHoles.Graph, Active D 0 Q ∧ P ⊆ Q ∧ ∀ j ≤ k, ∃ a ∈ Q, atX a = t j := by
  induction k generalizing P with
  | zero =>
    obtain ⟨Q,r,s,m⟩ := pointAt g (t 0)
    exact ⟨Q,r,s,fun j h => by simpa [Nat.eq_zero_of_le_zero h] using m⟩
  | succ k ih =>
    obtain ⟨Q,r,s,m⟩ := pointAt g (t (k+1))
    obtain ⟨S,u,v,n⟩ := ih r
    refine ⟨S,u,s.trans v,?_⟩
    intro j h
    rcases (Nat.lt_or_eq_of_le h) with l|l
    · exact n j (by omega)
    subst j
    obtain ⟨a,ha,e⟩ := m
    exact ⟨a,v ha,e⟩
lemma cutAt {D : ℝ} {k : ℕ} {P : CakeHoles.Graph} (g : Active D (k+1) P) {p : CakeHoles.Pt} (mp : p ∈ P) (i : Fin 2) (r : ℝ)
    (x1 : atX p ≤ 1) (lr : 0 ≤ r) (hr : r ≤ 1 - amount D i p) :
    ∃ Q : CakeHoles.Graph, Active D k Q ∧ P ⊆ Q ∧ ∃ b ∈ Q, atX p ≤ atX b ∧ atX b ≤ 1 ∧
      ∀ μ, Realizes D Q μ → (μ i).real (Set.Icc (atX p) (atX b)) = r := by
  rcases lr.eq_or_lt with eq|posr
  · subst r
    exact ⟨P,lowerBoard g,Subset.rfl,p,mp,le_rfl,x1,fun μ m => by rw [m i _ mp _ mp]; simp⟩
  have l : 0 ≤ amount D i p := le_max_left _ _

  have pd := denPos g.positive i
  have xx : CakeMoving.coord i p /den D i ≤ 1 := by
    apply (div_le_one pd).mpr
    exact CakeMoving.coord_le (g.tight _ mp _ g.stop) i (by unfold atX at x1; simp only [pos,lastPt]; linarith)
  have low : CakeMoving.coord i p /den D i ≤ amount D i p := by
    unfold amount
    rw [min_eq_right xx]
    exact le_max_right _ _
  obtain ⟨Q,u,v,b,mb,e⟩ := tick g i (den D i*(amount D i p+r))
  have pb : atX p < atX b := by
    have k := CakeMoving.coord_lt (u.tight _ (v mp) _ mb) i
      (by rw [e]; exact (div_lt_iff₀' pd).mp (low.trans_lt (by linarith)))
    unfold pos at k
    unfold atX
    linarith
  have b1 : atX b ≤ 1 := by
    by_contra! h
    have first : (5:ℝ) < b.1 := by unfold atX at h; linarith
    have second : Y D < b.2 := by
      have w := u.tight _ u.stop _ mb
      rcases w with c|c|c
      · exact (first.ne (congrArg Prod.fst c)).elim
      all_goals simp only [CakeHoles.Edge,lastPt] at c; linarith
    have k : den D i < CakeMoving.coord i b := by unfold den CakeMoving.coord lastPt; split <;> assumption
    linarith [mul_le_mul_of_nonneg_left (show amount D i p+r ≤ 1 by linarith) pd.le]
  refine ⟨Q,u,v,b,mb,pb.le,b1,?_⟩
  intro μ m
  rw [m i _ (v mp) _ mb]
  have t : amount D i b = amount D i p + r := by
    unfold amount at *
    rw [e,mul_div_cancel_left₀ _ pd.ne',min_eq_right (by linarith),max_eq_right (by linarith)]
  rw [t,add_sub_cancel_left,max_eq_right lr]

def NoBonus (D : ℝ) (μ : Fin 2 → Measure ℝ) (K : ℕ) : RwCakeProtocol 2 → Prop :=
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun _ t _ =>
        let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S,
          0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f → f ≤ 1 →
          ((b=c ∧ d=e) ∨ (a=0 ∧ f=1) ∨ ((a=0 ∨ f=1) ∧ (b=c ∨ d=e))) →
          let V (x : ℝ) := (5 * (μ 0).real (Set.Icc 0 x),(5+2*D) * (μ 1).real (Set.Icc 0 x))
          let U := V b - V a
          let W := V d - V c
          let Z := V f - V e
          let ok (u v w : ℝ × ℝ) : Prop :=
            u.1=v.1 ∧ w.1 ≤ u.1 ∧ u.2 ≤ w.2 ∧ v.2 ≤ w.2 ∧ u.2+v.2+2*w.2=4
          ¬ (ok U W Z ∨ ok U Z W ∨ ok W Z U))
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none))

lemma terminal {D : ℝ} {P : CakeHoles.Graph} {K : ℕ} (g : Active D (K+1) P)
    (k : ℕ) (t : ℕ → ℝ) (o : Fin k → Fin 2) :
    ∃ μ, is_cake_profile μ ∧ RegularA μ ∧ Realizes D P μ ∧ NoBonus D μ K (.leaf k t o) := by
  obtain ⟨Q,G,subq,lst⟩ := listAt K t g
  obtain ⟨μ,prof,R,mat⟩ := model G
  refine ⟨μ,prof,R,rest subq mat,?_⟩
  let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
  intro a ha b hb c hc d hd e he f hf za ab bc cd de ef f1 gap V U W Z test h
  have get (v : ℝ) (m : v ∈ S) (l : 0 ≤ v) (u : v ≤ 1) :
      V v ∈ Q ∧ (V v).1 = 5*v := by
    obtain ⟨p,n,posv⟩ : ∃ p ∈ Q, atX p = v := by
      rcases mem_insert.mp m with rfl|m
      · exact ⟨_,G.start,by norm_num [atX]⟩
      rcases mem_insert.mp m with rfl|m
      · exact ⟨_,G.stop,by norm_num [atX,lastPt]⟩
      obtain ⟨i,mi,rfl⟩ := mem_image.mp m
      exact lst i (by simpa using mem_range.mp mi)
    rw [← posv] at l u ⊢
    have E : V (atX p) = p := by
      unfold V
      exact Prod.ext (value G n mat l u 0) (value G n mat l u 1)
    rw [E]
    exact ⟨n,by unfold atX; ring⟩
  obtain ⟨ma,xa⟩ := get a ha za (by linarith)
  obtain ⟨mb,xb⟩ := get b hb (by linarith) (by linarith)
  obtain ⟨mc,xc⟩ := get c hc (by linarith) (by linarith)
  obtain ⟨md,xd⟩ := get d hd (by linarith) (by linarith)
  obtain ⟨me,xe⟩ := get e he (by linarith) (by linarith)
  obtain ⟨mf,xf⟩ := get f hf (by linarith) f1
  have A : a=0 → V a = (0,0) :=
    fun h0 => CakeHoles.pin (G.tight _ ma _ G.start) (by rw [xa,h0]; norm_num)

  have F : f=1 → V f = lastPt D :=
    fun h0 => CakeHoles.pin (G.tight _ mf _ G.stop) (by rw [xf,h0]; norm_num [lastPt])
  refine CakePocket.block G ma mb mc md me mf (by linarith) (by linarith)
    (by linarith) (by linarith) ?_ h
  rcases gap with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨congrArg V p,congrArg V q⟩
  · exact .inr (.inl ⟨A p,F q⟩)
  exact .inr (.inr ⟨p.imp A F,q.imp (congrArg V) (congrArg V)⟩)

lemma forceRun (p : RwCakeProtocol 2) {T K : ℕ} {D : ℝ} {P : CakeHoles.Graph}
    (budget : rw_cake_queries_le T p) (g : Active D (K+1+2*T) P) :
    ∃ μ, is_cake_profile μ ∧ RegularA μ ∧ Realizes D P μ ∧ NoBonus D μ K p := by
  induction p generalizing P T with
  | leaf k t o =>
    have weak {n m : ℕ} (le : m ≤ n) (g' : Active D n P) : Active D m P := by
      induction le with
      | refl => exact g'
      | step _ ih => exact ih (lowerBoard g')
    exact terminal (weak (by omega) g) k t o
  | eval i x y next ih =>
    cases T with
    | zero => exact False.elim budget
    | succ T =>
      rw [show K+1+2*(T+1)=K+1+2*T+1+1 by omega] at g
      obtain ⟨Q,r,s,a,ma,rfl⟩ := pointAt g x
      obtain ⟨S,u,v,b,mb,rfl⟩ := pointAt r y
      obtain ⟨μ,h,R,M,B⟩ := ih (max 0 (amount D i b-amount D i a)) (budget _) u
      refine ⟨μ,h,R,rest (s.trans v) M,?_⟩
      change NoBonus D μ K (next ((μ i).real (Set.Icc (atX a) (atX b))))
      rwa [M i _ (v ma) _ mb]
  | cut i x r next ih =>
    cases T with
    | zero => exact False.elim budget
    | succ T =>
      rw [show K+1+2*(T+1)=K+1+2*T+1+1 by omega] at g
      obtain ⟨Q,u,v,a,ma,rfl⟩ := pointAt g x
      by_cases ok : atX a ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 - amount D i a
      · obtain ⟨S,w,t,b,_,l,hb,m⟩ := cutAt u ma i r ok.1 ok.2.1 ok.2.2
        obtain ⟨μ,h,R,M,B⟩ := ih (some (atX b)) (budget _) w
        exact ⟨μ,h,R,rest (v.trans t) M,.inl ⟨_,l,hb,m μ M,B⟩⟩
      obtain ⟨μ,h,R,M,B⟩ := ih none (budget _) (lowerBoard u)
      refine ⟨μ,h,R,rest v M,.inr ⟨?_,B⟩⟩
      intro y l m e
      apply ok
      have := (h i).1
      have k := M i a ma _ u.stop
      have up : amount D i a ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [show atX (lastPt D) = 1 by norm_num [atX,lastPt],lastAmt u.positive i,
          max_eq_right (sub_nonneg.mpr up)] at k
      rw [← e,← k]
      exact ⟨l.trans m,measureReal_nonneg,measureReal_mono (Set.Icc_subset_Icc le_rfl m)⟩

lemma beginRun (n : ℕ) : ∃ D, Active D n {(0,0),lastPt D} := by
  have small (k : ℕ) (r : ℝ) (p : 0 < r) : ∃ D : ℝ, 0 < D ∧ CakeBands.width D k ≤ r := by
    induction k generalizing r with
    | zero => exact ⟨r/1000,by positivity,by rw [CakeBands.width]; linarith⟩
    | succ k ih =>
      obtain ⟨D,l,u⟩ := ih (r/4) (by positivity)
      exact ⟨D,l,by rw [CakeBands.width]; linarith⟩
  obtain ⟨D,h,m⟩ := small n (1/16) (by norm_num)
  exact ⟨D,initBoard h (CakeBands.widen h n) m⟩
end
end CakePocket

theorem cake_four_movable_trim_query_obstruction (K T : ℕ) :
    ∃ D : ℝ, 0 < D ∧ D < 1/1000 ∧
    ∀ p : RwCakeProtocol 2, rw_cake_queries_le T p →
    ∃ μ : Fin 2 → MeasureTheory.Measure ℝ, is_cake_profile μ ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → (μ 0).real (Set.Icc x y) = y-x) ∧
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun _ t _ =>
        let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S,
          0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f → f ≤ 1 →
          ((b=c ∧ d=e) ∨ (a=0 ∧ f=1) ∨ ((a=0 ∨ f=1) ∧ (b=c ∨ d=e))) →
          let V (x : ℝ) := (5 * (μ 0).real (Set.Icc 0 x),(5+2*D) * (μ 1).real (Set.Icc 0 x))
          let U := V b - V a
          let W := V d - V c
          let Z := V f - V e
          let ok (u v w : ℝ × ℝ) : Prop :=
            u.1=v.1 ∧ w.1 ≤ u.1 ∧ u.2 ≤ w.2 ∧ v.2 ≤ w.2 ∧ u.2+v.2+2*w.2=4
          ¬ (ok U W Z ∨ ok U Z W ∨ ok W Z U))
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none)) p := by
  obtain ⟨D,g⟩ := CakePocket.beginRun (K+1+2*T)
  refine ⟨D,g.positive,by linarith [g.lower,g.upper],?_⟩
  intro p budget
  obtain ⟨μ,h,r,_,m⟩ := CakePocket.forceRun p (K:=K) budget g
  exact ⟨μ,h,r,m⟩
