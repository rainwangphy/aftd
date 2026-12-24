import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoPairFieldAllocation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_reverse_quarter_field_allocation

Topic: fair_division   Node: 44ef38745b04

Provenance: original. Related work: OP-4191 session 8, IN-2708. Extends the final transfer of cake_two_pair_field_allocation to two independently valued rival rows under simultaneous conditions on the marks. Uses the ordered-field formulation in cake_countable_order_automorphism_criterion and the tiling proof of cake_two_pair_field_allocation. Compare https://rainwangphy.github.io/aftd-platform/blog/2026-12-23-op-4191-10/ and the four-agent core https://www.cs.cmu.edu/~cpsomas/envy_free.pdf. See cake_reverse_quarters, experiments 77427, 77429 and 77434.

For every linearly ordered field K, two order automorphisms B,C of its underlying order, and elements q,g of K with 4q=1 and 0<g≤q, assume B(q−g)=q and B(3q)−B(2q)≤B(q). For every order automorphism V equal to B or C assume V(0)=0, V(1)=1, V(2q)−V(q)<q, V(3q−g)≥3q, and V(3q)−3q≤3(q−(V(2q)−V(q))). Then the four agents with cumulative values W₀=B, W₁=C and W₂,W₃ both the identity admit a complete envy-free division with at most two intervals per agent. Precisely, there exist a natural m, a function t from the naturals to K and an owner function o from Fin m to Fin 4 with t(0)=0, t(m)=1 and t(l)≤t(l+1) for all l<m. At most two indices have each owner. For each i,j in Fin 4 the sum over indices l in Fin m owned by j of Wᵢ(t(l.val+1))−Wᵢ(t(l.val)) is at most the corresponding sum over indices owned by i, using natural-number addition for the following endpoint.
-/

namespace CakeBridge
open CakeDuet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Strip (g : K) where
  y : K
  a : K
  b : K
  c : K
  d : K
  u : K
  v : K
  z : K
  az : 0 ≤ a
  ab : a ≤ b
  cz : 0 ≤ c
  cd : c ≤ d
  zz : 0 ≤ z
  uv : u ≤ v
  yg : y ≤ g
  atMost : d-c ≤ b-a
  enough : g ≤ y+(b-a)
  even : z+(v-u) = b-a
  order : (z=a ∧ b=u ∧ v=c ∧ d=y) ∨ (z=a ∧ b=c ∧ d=u ∧ v=y) ∨
      (z=c ∧ d=u ∧ v=a ∧ b=y)

variable {g e f : K} {F G : K → K}

def FitStrip (g : K) (F G : K → K) (e f : K) :=
  ∃ p : Strip g, 2*(F p.b-F p.a) ≤ 3*e ∧ 2*(G p.b-G p.a) ≤ 3*f ∧
    F p.d-F p.c ≤ e

lemma plain (a t : K) (l : 0 ≤ a) (h : a ≤ t) (lo : g ≤ 3*t) (hi : 2*t ≤ g)
    (pe : 0 < e) (b : 2*(F (a+t)-F a) ≤ 3*e) (c : 2*(G (a+t)-G a) ≤ 3*f) :
    FitStrip g F G e f := by
  let p : Strip g :=
    ⟨2*t,a,a+t,2*t,2*t,a+t,2*t,a,l,by linarith,by linarith,le_rfl,l,by linarith,
      hi,by linarith,by linarith,by ring,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨p,b,c,by change F (2*t)-F (2*t) ≤ e; linarith⟩

lemma front {t : K} (lo : g ≤ 4*t) (hi : 3*t ≤ g)
    (pe : 0 < e) (b : 2*(F t-F 0) ≤ 3*e) (c : 2*(G t-G 0) ≤ 3*f)
    (last : F g ≤ 3*e) (inc : Monotone F)
    (mark : 2*F t = 3*e) : FitStrip g F G e f := by
  let s := g-3*t
  have ps : 0 ≤ s := by unfold s; linarith
  have st : s ≤ t := by unfold s; linarith
  have cov : g ≤ (2*t+s)+(t-0) := by unfold s; linarith
  by_cases h : F (t+s)-F t ≤ e
  · let p : Strip g :=
      ⟨2*t+s,0,t,t,t+s,t+s,2*t+s,0,le_rfl,by linarith,by linarith,by linarith,
        le_rfl,by linarith,by linarith,by linarith,cov,by ring,
        .inr (.inl ⟨rfl,rfl,rfl,rfl⟩)⟩
    exact ⟨p,b,c,h⟩
  have k : F (2*t+s)-F (2*t) ≤ e := by
    linarith only [h,inc (show t+s ≤ 2*t by linarith),inc (show 2*t+s ≤ g by linarith),last,mark,pe]
  let p : Strip g :=
    ⟨2*t+s,0,t,2*t,2*t+s,t,2*t,0,le_rfl,by linarith,by linarith,by linarith,
      le_rfl,by linarith,by linarith,by linarith,cov,by ring,
      .inl ⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨p,b,c,k⟩

lemma back {v : K} (lo : g ≤ 2*v) (hi : 3*v ≤ 2*g)
    (b : 2*(F g-F v) ≤ 3*e) (c : 2*(G g-G v) ≤ 3*f)
    (z : F 0 = 0) (last : F g ≤ 3*e) (inc : Monotone F)
    (few : 2*F v ≤ 3*e ∨ 5*v ≤ 3*g) : FitStrip g F G e f := by
  let s := 2*v-g
  have ps : 0 ≤ s := by unfold s; linarith
  have st : 2*s ≤ v := by unfold s; linarith
  have es : s = 2*v-g := rfl
  have cheap : ∃ m, 0 ≤ m ∧ m+s ≤ v ∧ F (m+s)-F m ≤ e := by
    by_cases h : F s-F 0 ≤ e
    · exact ⟨0,le_rfl,by linarith,by rw [zero_add]; exact h⟩
    by_cases j : F (s+s)-F s ≤ e
    · exact ⟨s,ps,by linarith,j⟩
    rcases few with w|w
    · exfalso
      linarith only [h,j,z,w,inc (show s+s ≤ v by linarith),inc (show 0 ≤ v by linarith)]
    exact ⟨s+s,by linarith,by linarith,
      by linarith only [h,j,last,z,inc (show s+s+s ≤ g by linarith)]⟩
  obtain ⟨m,mp,mv,u⟩ := cheap
  let p : Strip g :=
    ⟨g,v,g,m,m+s,m+s,v,m,by linarith,by linarith,mp,by linarith,mp,mv,
      le_rfl,by linarith,by linarith,by linarith,.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩
  exact ⟨p,b,c,u⟩

structure Mark (g : K) (F : K → K) (e a : K) : Prop where
  lo : 0 ≤ a
  hi : a ≤ g
  pre : 2*F a ≤ 3*e
  post : 2*(F g-F a) ≤ 3*e
  mid : a < g → 2*F a = 3*e

lemma getMark (g : K) (hg : 0 < g) (pe : 0 < e) (M : Monotone F)
    (sur : Function.Surjective F) (z : F 0 = 0) (r : F g ≤ 3*e) :
    ∃ a, Mark g F e a := by
  by_cases h : 2*F g ≤ 3*e
  · exact ⟨g,hg.le,le_rfl,h,by linarith,by intro k; exact (lt_irrefl g k).elim⟩
  obtain ⟨a,ha⟩ := sur (3*e/2)
  exact ⟨a,le_of_not_gt (fun l => by linarith [M l.le]),
    le_of_not_gt (fun l => by linarith [M l.le]),
    by linarith,by linarith,fun _ => by linarith⟩

lemma donation (hg : 0 < g) (pe : 0 < e) (M : Monotone F) (N : Monotone G)
    (z : F 0 = 0) (w : G 0 = 0) (r : F g ≤ 3*e) {a v : K}
    (A : Mark g F e a) (B : Mark g G f v) : FitStrip g F G e f := by
  rcases le_or_gt (g/3) (min a v) with h|h
  · obtain ⟨l,k⟩ := le_min_iff.mp h
    apply plain 0 (g/3) le_rfl (by linarith) (by linarith) (by linarith) pe
    · rw [zero_add]; linarith [M l,A.pre]
    rw [zero_add]; linarith [N k,B.pre]
  rcases le_or_gt (max a v) (g/2) with u|u
  · obtain ⟨l,k⟩ := max_le_iff.mp u
    apply plain (g/2) (g/2) (by linarith) le_rfl (by linarith) (by linarith) pe
    · rw [show g/2+g/2=g by ring]; linarith [M l,A.post]
    rw [show g/2+g/2=g by ring]; linarith [N k,B.post]
  rcases le_total a v with av|va
  · rw [min_eq_left av] at h
    rw [max_eq_right av] at u
    by_cases m : a+g/3 ≤ v
    · apply plain a (g/3) A.lo h.le (by linarith) (by linarith) pe
      · linarith [M (show a+g/3 ≤ g by linarith [B.hi]),A.post]
      linarith [N m,N A.lo,B.pre]
    by_cases b : g ≤ 4*a
    · apply front (t:=a) b (by linarith) pe (by linarith [A.pre])
        (by linarith [N av,B.pre]) r M (A.mid (by linarith))
    exact back (v:=v) (by linarith) (by linarith)
      (by linarith [M av,A.post]) B.post z r M (.inr (by linarith))
  rw [min_eq_right va] at h
  rw [max_eq_left va] at u
  by_cases m : v+g/3 ≤ a
  · apply plain v (g/3) B.lo h.le (by linarith) (by linarith) pe
    · linarith [M m,M B.lo,A.pre]
    linarith [N (show v+g/3 ≤ g by linarith [A.hi]),B.post]
  exact back (v:=a) (by linarith) (by linarith)
    A.post (by linarith [N va,B.post]) z r M (.inl A.pre)

def span (q l r : K) := (3*q-r,3*q-l)
def preSet (q h : K) (p : Strip g) (i : A) :=
  ({(i,(0,h))} : Multiset (A × K × K)) + {(i,span q p.c p.d)}
def rest (q h : K) (p : Strip g) (j : A) :=
  ({(j,(h,q))} : Multiset (A × K × K)) + {(j,(2*q,3*q-p.y))}
def output (q h : K) (p : Strip g) (i j : A) :=
  preSet q h p i + rest q h p j +
  ({(2,(q,2*q))} : Multiset (A × K × K)) + {(2,span q p.a p.b)} +
  {(3,span q p.u p.v)} + {(3,(3*q-p.z,1))}

lemma tile (q h : K) (hq : 4*q=1) (l : 0 ≤ h) (r : h ≤ q) (gq : g ≤ q)
    (p : Strip g) (i j : A) : Tiles 0 1 (output q h p i j) := by
  have pre := (((tileOne (0,h) i l).join (tileOne (h,q) j r)).join
    (tileOne (q,2*q) 2 (by change q ≤ 2*q; linarith))).join
    (tileOne (2*q,3*q-p.y) j (by change 2*q ≤ 3*q-p.y; linarith [p.yg]))
  have gap : Tiles (3*q-p.y) (3*q-p.z)
      (({(i,span q p.c p.d)} : Multiset (A × K × K)) +
       {(2,span q p.a p.b)} + {(3,span q p.u p.v)}) := by
    have cp := tileOne (span q p.c p.d) i (by simp only [span]; linarith [p.cd])
    have ab := tileOne (span q p.a p.b) 2 (by simp only [span]; linarith [p.ab])
    have uv := tileOne (span q p.u p.v) 3 (by simp only [span]; linarith [p.uv])
    change Tiles (3*q-p.d) (3*q-p.c) _ at cp
    change Tiles (3*q-p.b) (3*q-p.a) _ at ab
    change Tiles (3*q-p.v) (3*q-p.u) _ at uv
    obtain ⟨y,a,b,c,d,u,v,z,_,_,_,_,_,_,_,_,_,_,ord⟩ := p
    dsimp only at cp ab uv ⊢
    rcases ord with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · convert (cp.join uv).join ab using 1
      ac_rfl
    · convert (uv.join cp).join ab using 1
      ac_rfl
    convert (ab.join uv).join cp using 1
    ac_rfl
  have tail := tileOne (3*q-p.z,1) 3 (by change 3*q-p.z ≤ 1; linarith [p.zz])
  unfold output preSet rest
  convert (pre.join gap).join tail using 1
  ac_rfl

def score (F : K → K) (i : A) (x : A × K × K) : K :=
  if x.1=i then F x.2.2-F x.2.1 else 0
def prefVal (F : K → K) (q h : K) (p : Strip g) :=
  F h-F 0+(F (3*q-p.c)-F (3*q-p.d))
def restVal (F : K → K) (q h : K) (p : Strip g) :=
  F q-F h+(F (3*q-p.y)-F (2*q))
def secondVal (F : K → K) (q : K) (p : Strip g) :=
  F (2*q)-F q+(F (3*q-p.a)-F (3*q-p.b))
def fourthVal (F : K → K) (q : K) (p : Strip g) :=
  F (3*q-p.u)-F (3*q-p.v)+(F 1-F (3*q-p.z))

omit [IsStrictOrderedRing K] in
lemma scores (q h : K) (p : Strip g) (i j : A) (ij : i=0 ∧ j=1 ∨ i=1 ∧ j=0)
    (V : K → K) (k : A) :
    ((output q h p i j).map (score V k)).sum =
      if k=i then prefVal V q h p else if k=j then restVal V q h p
      else if k=2 then secondVal V q p else fourthVal V q p := by
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases k <;>
    simp +decide [output,preSet,rest,score,span,prefVal,restVal,secondVal,fourthVal]

def Arranged (B C : K ≃o K) : Prop :=
    let V : Fin 4 → K → K := fun i z => if i=0 then B z else if i=1 then C z else z
    ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin 4), t 0 = 0 ∧ t m = 1 ∧
      (∀ l < m, t l ≤ t (l+1)) ∧
      (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
      ∀ i j, (∑ l : Fin m, if o l = j then V i (t (l.val+1)) - V i (t l.val) else 0) ≤
        ∑ l : Fin m, if o l = i then V i (t (l.val+1)) - V i (t l.val) else 0

variable {B C : K ≃o K} {q h : K}

def Covers (V : K → K) (q h : K) (p : Strip g) :=
  2*secondVal V q p ≤ prefVal V q h p + restVal V q h p ∧
  2*fourthVal V q p ≤ prefVal V q h p + restVal V q h p

lemma assign (p : Strip g) (hq : 4*q=1) (l : 0 ≤ h) (r : h ≤ q) (gq : g ≤ q)
    (eB : prefVal B q h p = restVal B q h p)
    (mB : Covers B q h p) (mC : Covers C q h p)
    (a : prefVal id q h p ≤ secondVal id q p) (b : restVal id q h p ≤ secondVal id q p)
    (c : fourthVal id q p = secondVal id q p) : Arranged B C := by
  obtain ⟨i,j,ij,win⟩ : ∃ i j : A, (i=0 ∧ j=1 ∨ i=1 ∧ j=0) ∧
      (if i=0 then prefVal C q h p ≤ restVal C q h p
        else restVal C q h p ≤ prefVal C q h p) := by
    rcases le_total (prefVal C q h p) (restVal C q h p) with w|w
    · exact ⟨0,1,Or.inl ⟨rfl,rfl⟩,by simpa⟩
    exact ⟨1,0,Or.inr ⟨rfl,rfl⟩,by simpa⟩
  obtain ⟨k,t,o,h0,h1,ht,hf⟩ := tile q h hq l r gq p i j
  refine ⟨k,t,o,h0,h1,ht,?_,?_⟩
  · intro x
    have w := hf ℕ (fun v => if v.1=x then 1 else 0)
    have n : ((output q h p i j).map (fun v => if v.1=x then 1 else 0 : A × K × K → ℕ)).sum
        = 2 := by
      rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;>
        simp +decide [output,preSet,rest]
    rw [n] at w
    exact le_of_eq (by simpa using w)
  have eq (V : K → K) (x : A) : (∑ l : Fin k, if o l = x then
      V (t (l.val+1)) - V (t l.val) else 0) =
      if x=i then prefVal V q h p else if x=j then restVal V q h p
      else if x=2 then secondVal V q p else fourthVal V q p :=
    (hf K (score V x)).trans (scores q h p i j ij V x)
  intro x y
  let V : A → K → K := fun u z => if u=0 then B z else if u=1 then C z else z
  change (∑ l : Fin k, if o l = y then V x (t (l.val+1))-V x (t l.val) else 0) ≤
    ∑ l : Fin k, if o l = x then V x (t (l.val+1))-V x (t l.val) else 0
  rw [eq,eq]
  obtain ⟨b2,b4⟩ := mB
  obtain ⟨c2,c4⟩ := mC
  have ev2 : V 2 = id := by funext; simp [V]
  have ev3 : V 3 = id := by funext; simp [V]
  have ev0 : V 0 = B := by funext; simp [V]
  have ev1 : V 1 = C := by funext; simp [V]
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at win <;>
    fin_cases x <;> fin_cases y <;>
    simp +decide [ev0,ev1,ev2,ev3] <;>
    first | linarith only [eB,b2,b4] | linarith only [win,c2,c4] | linarith only [a,b,c]

def bill (V : K ≃o K) (q t : K) := V (3*q)-V (3*q-t)
def room (V : K ≃o K) (q : K) := q-(V (2*q)-V q)

structure Ready (V : K ≃o K) (q g : K) : Prop where
  zero : V 0 = 0
  full : V 1 = 1
  gain : 0 < room V q
  low : 3*q ≤ V (3*q-g)
  cap : V (3*q)-3*q ≤ 3*room V q

lemma billInc (V : K ≃o K) (q : K) : Monotone (bill V q) :=
  fun _ _ h => sub_le_sub_left (V.monotone (sub_le_sub_left h _)) _

omit [IsStrictOrderedRing K] in
lemma billSur (V : K ≃o K) (q : K) : Function.Surjective (bill V q) := by
  intro v
  exact ⟨3*q-V.symm (V (3*q)-v),by simp [bill]⟩

omit [IsStrictOrderedRing K] in
lemma billZero (V : K ≃o K) (q : K) : bill V q 0 = 0 := by simp [bill]

lemma Ready.limit (r : Ready B q g) : bill B q g ≤ 3*room B q := by
  unfold bill
  linarith only [r.low,r.cap]

lemma covers (p : Strip g) (h : K) (hq : 4*q=1) (r : Ready B q g)
    (b : 2*(bill B q p.b - bill B q p.a) ≤ 3*room B q) : Covers B q h p := by
  have h1 := (r.low.trans (B.monotone (sub_le_sub_left p.yg _)))
  have h2 : B (3*q-p.u)-B (3*q-p.v) + (1-B (3*q-p.z)) ≤ q := by
    have hh := B.monotone (sub_le_sub_left p.ab (3*q))
    have kk := B.monotone (sub_le_sub_left p.cd (3*q))
    rcases p.order with ⟨i,j,k,l⟩|⟨i,j,k,l⟩|⟨i,j,k,l⟩ <;>
      rw [i] <;> rw [← l] at h1 <;>
      simp only [j,k] at hh kk h1 ⊢ <;> linarith only [hh,kk,h1,hq]
  unfold Covers secondVal fourthVal prefVal restVal
  unfold bill room at b
  have pos := r.gain
  unfold room at pos
  rw [r.zero,r.full]
  constructor <;> linarith only [h1,h2,b,pos,B.monotone (sub_le_sub_left p.cd (3*q))]

lemma settle (hq : 4*q=1) (hg : 0 < g) (gq : g ≤ q)
    (u : B (q-g) = q) (top : B (3*q)-B (2*q) ≤ B q)
    (rb : Ready B q g) (rc : Ready C q g) : Arranged B C := by
  have M := billInc B q
  have N := billInc C q
  obtain ⟨a,ma⟩ := getMark g hg rb.gain M (billSur B q) (billZero B q) rb.limit
  obtain ⟨v,mv⟩ := getMark g hg rc.gain N (billSur C q) (billZero C q) rc.limit
  obtain ⟨p,e,f,w⟩ := donation hg rb.gain M N (billZero B q) (billZero C q) rb.limit ma mv
  have py : 0 ≤ p.y := by
    rcases p.order with ⟨i,j,k,l⟩|⟨i,j,k,l⟩|⟨i,j,k,l⟩ <;> linarith [p.az,p.ab,p.uv,p.cd]
  let h := B.symm ((B q + (B (3*q-p.y)-B (2*q)) - (B (3*q-p.c)-B (3*q-p.d)))/2)
  have bh : B h = (B q+(B (3*q-p.y)-B (2*q))-(B (3*q-p.c)-B (3*q-p.d)))/2 :=
    B.apply_symm_apply _
  have lh : q-g ≤ h := by
    apply B.le_iff_le.mp
    rw [u,bh]
    unfold bill room at w
    linarith only [w,rb.low,B.monotone (sub_le_sub_left p.yg (3*q))]
  have rh : h ≤ q := by
    apply B.le_iff_le.mp
    rw [bh]
    linarith only [top,B.monotone (sub_le_sub_left p.cd (3*q)),
      B.monotone (sub_le_self (3*q) py)]
  refine assign p hq (by linarith) rh gq ?_ (covers p h hq rb e) (covers p h hq rc f)
    ?_ ?_ ?_
  · unfold prefVal restVal
    rw [rb.zero]
    linarith only [bh]
  · simp only [prefVal,secondVal,id_eq]
    linarith only [rh,p.atMost]
  · simp only [restVal,secondVal,id_eq]
    linarith only [lh,p.enough]
  simp only [fourthVal,secondVal,id_eq]
  linarith only [hq,p.even]
end
end CakeBridge

theorem cake_reverse_quarter_field_allocation (K : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (B C : K ≃o K) (q g : K) (hq : 4*q=1)
    (hg : 0 < g) (gq : g ≤ q) (first : B (q-g) = q)
    (top : B (3*q)-B (2*q) ≤ B q)
    (conditions : ∀ V : K ≃o K, V=B ∨ V=C →
      V 0 = 0 ∧ V 1 = 1 ∧ V (2*q)-V q < q ∧ 3*q ≤ V (3*q-g) ∧
        V (3*q)-3*q ≤ 3*(q-(V (2*q)-V q))) :
    let W : Fin 4 → K → K := fun i z => if i=0 then B z else if i=1 then C z else z
    ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin 4), t 0 = 0 ∧ t m = 1 ∧
      (∀ l < m, t l ≤ t (l+1)) ∧
      (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
      ∀ i j, (∑ l : Fin m, if o l = j then W i (t (l.val+1)) - W i (t l.val) else 0) ≤
        ∑ l : Fin m, if o l = i then W i (t (l.val+1)) - W i (t l.val) else 0 := by
  have ready (V : K ≃o K) (hv : V=B ∨ V=C) : CakeBridge.Ready V q g := by
    obtain ⟨l,r,e,a,b⟩ := conditions V hv
    exact ⟨l,r,sub_pos.mpr e,a,b⟩
  exact CakeBridge.settle hq hg gq first top (ready B (.inl rfl)) (ready C (.inr rfl))
