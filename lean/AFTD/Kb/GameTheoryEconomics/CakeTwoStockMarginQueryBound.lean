import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.Tcs.M

/-!
# cake_two_stock_margin_query_bound

Topic: fair_division   Node: 56ecb9771882

Provenance: original. Related work: OP-4191, session 7, IN-2682. New two-stock iteration suggested by the transfer experiments 76493 and 76499 and checked in 76509. Reuses the clipped queries and allocation bookkeeping from cake_two_rivals_query_bound. Compare the goal at https://www.cs.toronto.edu/~nisarg/publication.html, the bounded four-agent core at https://www.cs.cmu.edu/~cpsomas/envy_free.pdf and connected approximation for few valuation types at https://arxiv.org/abs/2208.08670.

For positive natural numbers n and m (implicit, with hypotheses 0 < n and 0 < m), fix a recipient a in Fin (n+2). There exists a deterministic cake protocol p on n+2 recipients such that its query count on every path is at most n+10 + 4*(4*m+1) + 6*((4*m)*(2*n)) + (n+2) + (n+2) + (n+2), and for every cake profile μ of n+2 atomless probability measures on the unit interval, the conjunction of the following two conditions implies a complete envy-free division with at most two intervals per recipient on every legal run of p.
The first condition is that for every j in Fin n, the measure μ of recipient j.succ.succ equals μ of recipient a.
The second condition is that for every real sequence t indexed by natural numbers satisfying the conjunction of t(0)=0, t(n+2)=1 and t(k) ≤ t(k+1) for all k<n+2, the following implication holds. Define V(i,j), for i and j in Fin (n+2), as the real value assigned by μ i to the closed interval from t(j.val) to t(j.val + 1). The addition in the upper endpoint is in the natural numbers after taking j.val, never modular. In particular the final slot ends at t(n+2). If V(a,i)=V(a,j) for every pair of slot indices i,j, then there exists a permutation r of Fin (n+2) such that for each i equal to 0 or 1 and every j satisfying both j≠0 and j≠1, we have 2*V(i,r(j)) + 3*(1/m) ≤ V(i,r(0)) + V(i,r(1)), with division in the reals.
-/

namespace CakeOrbit
open TwoIntervals CakeRivals
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
open scoped Classical
abbrev A (n : ℕ) := Fin (n+2)
abbrev M (n : ℕ) := TwoIntervals.Profile (n+2)
variable {n m d : ℕ} {a : A n} {P : M n → Prop} {μ : M n}

def head2 {α : Type} (x y : α) (f : Fin n → α) : A n → α :=
  Fin.cases x (Fin.cases y f)

@[simp] lemma head0 {α : Type} (x y : α) (f : Fin n → α) :
    head2 x y f 0 = x := rfl
@[simp] lemma head1 {α : Type} (x y : α) (f : Fin n → α) :
    head2 x y f 1 = y := rfl
@[simp] lemma headOrd {α : Type} (x y : α) (f : Fin n → α) (j : Fin n) :
    head2 x y f j.succ.succ = f j := rfl

lemma orig {i : A n} (hi : ordinary 0 1 i) : ∃ j : Fin n, i=j.succ.succ := by
  cases i using Fin.cases with
  | zero => exact False.elim (hi.1 rfl)
  | succ j =>
    cases j using Fin.cases with
    | zero => exact False.elim (hi.2 rfl)
    | succ j => exact ⟨j,rfl⟩

lemma std (j : Fin n) : ordinary 0 1 j.succ.succ := by
  constructor <;> intro h <;> have e := congrArg Fin.val h <;>
    simp at e

variable {p : Row (n+2)}
def firsts (p : Row (n+2)) (u v : ℝ) : Row (n+2) :=
  head2 ((p 0).1,u) (v,(p 0).2) (fun j => p j.succ.succ)
def seconds (p : Row (n+2)) (q : Row n) (w : ℝ) : Row (n+2) :=
  head2 (w,(p 1).2) ((p 1).1,w) q

lemma tiles (base : Legal (0,1) p) {u v w : ℝ} (lu : (p 0).1 ≤ u) (vr : v ≤ (p 0).2)
    (lw : (p 1).1 ≤ w) (wr : w ≤ (p 1).2) {q : Row n} (hq : Legal (u,v) q)
    (o : A n → A n) :
    Tiles 0 1 (box (firsts p u v) o + box (seconds p q w) o) := by
  let f : A n → Bag (n+2) :=
    head2 (({(o 0,((p 0).1,u))} : Bag (n+2)) +
      (∑ j : Fin n, ({(o j.succ.succ,q j)} : Bag (n+2))) +
      {(o 1,(v,(p 0).2))})
      (({(o 1,((p 1).1,w))} : Bag (n+2)) + {(o 0,(w,(p 1).2))})
      (fun j => {(o j.succ.succ,p j.succ.succ)})
  have tf (i : A n) : Tiles (p i).1 (p i).2 (f i) := by
    cases i using Fin.cases with
    | zero =>
      have mid : Tiles u v (∑ j : Fin n, ({(o j.succ.succ,q j)} : Bag (n+2))) :=
        hq.1 _ (fun j => tileOne _ _ (hq.2 j).2.1)
      exact ((tileOne ((p 0).1,u) (o 0) lu).join mid).join (tileOne (v,(p 0).2) (o 1) vr)
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (tileOne ((p 1).1,w) (o 1) lw).join (tileOne (w,(p 1).2) (o 0) wr)
      | succ j => exact tileOne _ _ (base.2 j.succ.succ).2.1
  have t := base.1 f tf
  change Tiles 0 1 (∑ i, f i) at t
  have e : box (firsts p u v) o + box (seconds p q w) o = ∑ i, f i := by
    unfold box
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [firsts,seconds,f,head0,headOrd,show (0 : Fin (n+1)).succ = (1:A n) from rfl,head1]
    have reorder (A B C D E F : Bag (n+2)) :
        (A+(B+C))+(D+(E+F)) = (A+F+B)+((E+D)+C) := by ac_rfl
    exact reorder _ _ _ _ _ _
  rw [e]
  exact t

def pre (μ : M n) (i : A n) (q : Part) (u : ℝ) := val μ i (q.1,u)

lemma plus (h : is_cake_profile μ) (i : A n) (q : Part)
    {x y : ℝ} (lx : q.1 ≤ x) (xy : x ≤ y) :
    pre μ i q x + val μ i (x,y) = pre μ i q y :=
  splitval h i lx xy

lemma tot (h : is_cake_profile μ) (i : A n) (q : Part)
    {x : ℝ} (lx : q.1 ≤ x) (xr : x ≤ q.2) :
    pre μ i q x + val μ i (x,q.2) = val μ i q := by
  simpa only [Prod.mk.eta,pre] using splitval h i lx xr

lemma zero (h : is_cake_profile μ) (i : A n) (q : Part) : pre μ i q q.1 = 0 := by
  have e := splitval h i (le_refl q.1) (le_refl q.1)
  unfold pre
  linarith

def balanced (μ : M n) (p : Row (n+2)) (x y : ℝ) :=
  2 * pre μ 0 (p 0) x - val μ 0 (p 0) = 2 * pre μ 0 (p 1) y - val μ 0 (p 1)

structure Base (μ : M n) (a : A n) (p : Row (n+2)) : Prop where
  same : ∀ j : Fin n, μ j.succ.succ = μ a
  equal : ∀ i j, val μ a (p i) = val μ a (p j)

structure Ready (μ : M n) (a : A n) (p : Row (n+2)) (u v w z : ℝ)
    : Prop extends Base μ a p where
  left : balanced μ p u w
  right : balanced μ p v z
  lower : (n:ℝ) * (pre μ a (p 0) u - pre μ a (p 1) w) ≤ val μ a (u,v)
  upper : (n:ℝ) * (pre μ a (p 1) z - pre μ a (p 0) v) ≤ val μ a (u,v)
  discount : ∀ i, i=0 ∨ i=1 → ∀ j, ordinary 0 1 j →
    2 * val μ i (p j) + 3 * val μ i (u,v) ≤ val μ i (p 0) + val μ i (p 1)

lemma pack (hn : 0<n) (h : is_cake_profile μ) {u v w z t : ℝ}
    (lu : (p 0).1 ≤ u) (uv : u ≤ v) (vr : v ≤ (p 0).2)
    (lw : (p 1).1 ≤ w) (wt : w ≤ t) (tz : t ≤ z) (zr : z ≤ (p 1).2)
    (e : Ready μ a p u v w z) (bmid : val μ 0 (w,t) = val μ 0 (t,z))
    {q : Row n} (hq : Legal (u,v) q)
    (share : ∀ i, (n:ℝ) * val μ a (q i) = val μ a (u,v)) :
    Good μ (firsts p u v) (seconds p q t) 0 1 := by
  let R := firsts p u v
  let D := seconds p q t
  have l (i : A n) : score μ R D i 0 =
      pre μ i (p 0) u + (val μ i (p 1) - pre μ i (p 1) t) := by
    have h' := tot h i (p 1) (lw.trans wt) (tz.trans zr)
    change pre μ i (p 0) u + val μ i (t,(p 1).2) = _
    rw [←h']
    ring
  have r (i : A n) : score μ R D i 1 =
      (val μ i (p 0) - pre μ i (p 0) v) + pre μ i (p 1) t := by
    change val μ i (v,(p 0).2) + pre μ i (p 1) t = _
    rw [←tot h i (p 0) (lu.trans uv) vr]
    ring
  have tie : score μ R D 0 0 = score μ R D 0 1 := by
    have L := e.left
    have E := e.right
    unfold balanced at L E
    rw [l,r]
    linarith only [L,E,bmid,plus h 0 (p 1) lw wt,plus h 0 (p 1) (lw.trans wt) tz]
  have save (i : A n) (hi : i=0 ∨ i=1) (j) (hj : ordinary 0 1 j) :
      2*score μ R D i j ≤ score μ R D i 0 + score μ R D i 1 := by
    obtain ⟨k,rfl⟩ := orig hj
    rw [l,r]
    change 2 * (val μ i (p k.succ.succ) + val μ i (q k)) ≤ _
    linarith only [e.discount i hi _ hj, inside (u:=(u,v)) (p:=q k) h i (hq.2 k).1 (hq.2 k).2.2, plus h i (p 0) lu uv]
  refine ⟨?_,Or.inl ⟨tie,?_,save 1 (.inr rfl)⟩⟩
  · intro i hi j
    have copy := e.same (orig hi).choose
    rw [←(orig hi).choose_spec] at copy
    change score μ R D i j ≤ score μ R D i i
    have id (k) : score μ R D i k = score μ R D a k := by
      simp only [score,val,copy]
    rw [id,id i]
    obtain ⟨k,rfl⟩ := orig hi
    change score μ R D a j ≤ val μ a (p k.succ.succ) + val μ a (q k)
    have np : (0:ℝ) < n := by exact_mod_cast hn
    by_cases jb : j=0
    · subst j
      rw [l, e.equal 1 k.succ.succ]
      have t1 : pre μ a (p 1) w ≤ pre μ a (p 1) t := by
        linarith only [plus h a (p 1) lw wt,nn μ a (w,t)]
      have bound : pre μ a (p 0) u - pre μ a (p 1) w ≤ val μ a (q k) :=
        le_of_mul_le_mul_left (e.lower.trans_eq (share k).symm) np
      linarith
    by_cases jc : j=1
    · subst j
      rw [r, e.equal 0 k.succ.succ]
      have t2 : pre μ a (p 1) t ≤ pre μ a (p 1) z := by
        linarith only [plus h a (p 1) (lw.trans wt) tz,nn μ a (t,z)]
      have bound : pre μ a (p 1) z - pre μ a (p 0) v ≤ val μ a (q k) :=
        le_of_mul_le_mul_left (e.upper.trans_eq (share k).symm) np
      linarith
    obtain ⟨j,rfl⟩ := orig (show ordinary 0 1 j from ⟨jb,jc⟩)
    change val μ a (p j.succ.succ) + val μ a (q j) ≤ _
    rw [e.equal j.succ.succ k.succ.succ,mul_left_cancel₀ np.ne' ((share j).trans (share k).symm)]
  intro j hj
  change score μ R D 0 j ≤ score μ R D 0 0
  linarith only [tie,save 0 (.inl rfl) j hj]

lemma perform (hn : 0<n) (base : Legal (0,1) p) {u v w z : ℝ}
    (lu : (p 0).1 ≤ u) (uv : u ≤ v) (vr : v ≤ (p 0).2)
    (lw : (p 1).1 ≤ w) (wz : w ≤ z) (zr : z ≤ (p 1).2)
    (ready : ∀ μ, is_cake_profile μ → P μ → Ready μ a p u v w z) :
    Win P (n+10) := by
  apply longer (show 8+(n-1)+1+2 ≤ n+10 by omega)
  apply half 0 wz (zr.trans (base.2 1).2.2)
  intro t wt tz
  apply ask a (u,v)
  intro L
  by_cases hL : 0 ≤ L
  · apply gridAux n hn a (u,v) uv (vr.trans (base.2 0).2.2) (L/n) (by positivity)
    · intro μ _ g
      rw [g.2,mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0)]
    intro s es
    apply CakeRivals.select (firsts p u v) (seconds p (cell s : Row n) t)
      (show (0:A n)≠1 by exact Fin.zero_ne_one)
      (tiles base lu vr (lw.trans wt) (tz.trans zr) es.legal)
    rintro μ h ⟨⟨⟨g,bmid⟩,e⟩,equal⟩
    apply pack hn h lu uv vr lw wt tz zr (ready _ h g) bmid es.legal
    intro j
    rw [equal,e,mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0)]
  exact empty (fun μ _ p => hL (p.2 ▸ nn μ a (u,v))) a

structure Path (p : Row (n+2)) (x y : ℕ → ℝ) (L : ℕ) : Prop where
  x0 : x 0 = (p 0).1
  y0 : y 0 = (p 1).1
  xend : x L ≤ (p 0).2
  yend : y L ≤ (p 1).2
  xs : ∀ j<L, x j ≤ x (j+1)
  ys : ∀ j<L, y j ≤ y (j+1)

variable {L : ℕ} {x y f : ℕ → ℝ}

lemma runLE {i j : ℕ} (s : ∀ k<L, f k ≤ f (k+1)) (ij : i≤j) (jl : j≤L) : f i ≤ f j := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (s j jl)

lemma Path.xlo (e : Path p x y L) (i) (hi : i≤L) : (p 0).1 ≤ x i :=
  e.x0.symm.trans_le (runLE e.xs (Nat.zero_le i) hi)
lemma Path.ylo (e : Path p x y L) (i) (hi : i≤L) : (p 1).1 ≤ y i :=
  e.y0.symm.trans_le (runLE e.ys (Nat.zero_le i) hi)

structure MatchAt (μ : M n) (a : A n) (p : Row (n+2)) (x y f : ℕ → ℝ) (L : ℕ) : Prop where
  ax : ∀ j ≤ L, pre μ a (p 0) (x j) = f j
  ay : ∀ j ≤ L, pre μ a (p 1) (y j) = f j
  bx : ∀ j < L, balanced μ p (x (j+1)) (y j)

lemma preLE (h : is_cake_profile μ) (i : A n) (q : Part) {u v : ℝ}
    (lu : q.1 ≤ u) (uv : u ≤ v) : pre μ i q u ≤ pre μ i q v := by
  linarith only [plus h i q lu uv,nn μ i (u,v)]

lemma preMax (h : is_cake_profile μ) (i : A n) (q : Part) {v : ℝ}
    (vr : v ≤ q.2) : pre μ i q v ≤ val μ i q :=
  inside h i le_rfl vr

lemma follow {q : Part} {l T : ℝ} (i : A n) (ll : q.1 ≤ l) (lr : l ≤ q.2) (r : q.2 ≤ 1)
    (ok : ∀ μ, is_cake_profile μ → P μ → pre μ i q l ≤ T ∧ T ≤ val μ i q)
    (step : ∀ t, l ≤ t → t ≤ q.2 → Win (fun μ => P μ ∧ pre μ i q t = T) d) :
    Win P (d+2) := by
  apply ask i (q.1,l)
  intro v
  apply mark i lr r (T-v)
  · rintro μ h ⟨g,eq⟩
    change pre μ i q l = v at eq
    obtain ⟨lo,hi⟩ := ok μ h g
    constructor <;> linarith only [lo,hi,eq,tot h i q ll lr]
  intro t lt tr
  apply relax (step t lt tr)
  rintro μ h ⟨⟨g,eq⟩,e⟩
  change pre μ i q l = v at eq
  exact ⟨g,by linarith only [eq,e,plus h i q ll lt]⟩

lemma walk (a : A n) (base : Legal (0,1) p) (L : ℕ) (Δ : ℝ)
    (data : ∀ μ, is_cake_profile μ → P μ →
      val μ a (p 0) = val μ a (p 1) ∧ 0 ≤ Δ ∧ 2*Δ = val μ 0 (p 0) - val μ 0 (p 1))
    (step : ∀ x y f, Path p x y L →
      Win (fun μ => P μ ∧ MatchAt μ a p x y f L) d) :
    Win P (d+6*L) := by
  induction L generalizing d with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    apply relax (step (fun _ => (p 0).1) (fun _ => (p 1).1) (fun _ => 0)
      ⟨rfl,rfl,(base.2 0).2.1,(base.2 1).2.1,by simp,by simp⟩)
    intro μ h g
    exact ⟨g,fun _ _ => zero h a _,fun _ _ => zero h a _,by simp⟩
  | succ L ih =>
    rw [show d+6*(L+1)=d+2+1+2+1+6*L by omega]
    apply ih
    intro x y f e
    apply ask 0 ((p 1).1,y L)
    intro v
    apply follow (q:=p 0) (T:=v+Δ) 0 (e.xlo _ le_rfl) e.xend (base.2 0).2.2
    · rintro μ h ⟨⟨g,H⟩,eq⟩
      change pre μ 0 (p 1) (y L) = v at eq
      obtain ⟨_,lo,delta⟩ := data μ h g
      refine ⟨?_,by linarith only [preMax h 0 (p 1) e.yend,eq,lo,delta]⟩
      by_cases l : L=0
      · rw [l,e.x0,zero h]
        have pos : 0 ≤ pre μ 0 (p 1) (y L) := nn _ _ _
        linarith only [pos,eq,lo]
      have q := H.bx (L-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at q
      unfold balanced at q
      have r := preLE h 0 (p 1) (e.ylo (L-1) (by omega))
        (runLE e.ys (show L-1 ≤ L by omega) le_rfl)
      linarith only [delta,eq,q,r]
    intro u xu ur
    apply ask a ((p 0).1,u)
    intro w
    apply follow (q:=p 1) (T:=w) a (e.ylo _ le_rfl) e.yend (base.2 1).2.2
    · rintro μ h ⟨⟨⟨⟨g,H⟩,_⟩,_⟩,eq⟩
      change pre μ a (p 0) u = w at eq
      rw [←eq,H.ay L le_rfl,←H.ax L le_rfl,←(data _ h g).1]
      exact ⟨preLE h _ _ (e.xlo _ le_rfl) xu,preMax h _ _ ur⟩
    intro z yz zr
    let ext (t : ℕ → ℝ) (v : ℝ) := Function.update t (L+1) v
    have last (t v) : ext t v (L+1)=v := by simp [ext]
    have old (t v i) (hi : i≤L) : ext t v i=t i := Function.update_of_ne (by omega) _ _
    have grow (t v) (r : ∀ i<L, t i ≤ t (i+1)) (s : t L ≤ v) :
        ∀ i<L+1, ext t v i ≤ ext t v (i+1) := by
      intro i hi
      rw [old _ _ _ (by omega)]
      by_cases u : i=L
      · subst i; rw [last]; exact s
      rw [old _ _ _ (by omega)]
      exact r i (by omega)
    have path : Path p (ext x u) (ext y z) (L+1) :=
      ⟨(old _ _ _ (by omega)).trans e.x0,(old _ _ _ (by omega)).trans e.y0,
        (last _ _).trans_le ur,(last _ _).trans_le zr,grow _ _ e.xs xu,grow _ _ e.ys yz⟩
    apply relax (step _ _ (ext f w) path)
    rintro μ h ⟨⟨⟨⟨⟨g,H⟩,V⟩,U⟩,W⟩,Z⟩
    change pre μ 0 (p 1) (y L) = v at V
    refine ⟨g,?_,?_,?_⟩
    · intro i hi
      by_cases t : i=L+1
      · subst i; rw [last,last]; exact W
      rw [old _ _ _ (by omega),old _ _ _ (by omega)]
      exact H.ax i (by omega)
    · intro i hi
      by_cases t : i=L+1
      · subst i; rw [last,last]; exact Z
      rw [old _ _ _ (by omega),old _ _ _ (by omega)]
      exact H.ay i (by omega)
    intro j hj
    rw [old y z j (by omega)]
    by_cases t : j=L
    · subst j
      rw [last]
      unfold balanced
      linarith only [U,V,(data μ h g).2.2]
    rw [old _ _ _ (by omega)]
    exact H.bx _ (by omega)

lemma stretch (f : ℕ → ℝ) {s t : ℕ} (lo : s≤t) {z : ℝ}
    (min : ∀ j, s≤j → j<t → z ≤ f (j+1)-f j) :
    ((t-s : ℕ):ℝ)*z ≤ f t - f s := by
  induction t,lo using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [show j+1-s=(j-s)+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [ih (fun i e g => min _ e (by omega)),min j h (by omega)]

lemma window (f : ℕ → ℝ) (s : ℕ) (hn : 0<n) :
    ∃ i, s ≤ i ∧ i+n+1 ≤ s+2*n ∧
      ((n:ℝ)*(f (i+1)-f i) ≤ f (i+n+1)-f (i+1) ∨
       (n:ℝ)*(f (i+n+1)-f (i+n)) ≤ f (i+n)-f i) := by
  obtain ⟨j,hj,mj⟩ := Finset.exists_min_image (Finset.Ico s (s+2*n))
    (fun j => f (j+1)-f j) ⟨s,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨l,r⟩ := Finset.mem_Ico.mp hj
  by_cases g : j<s+n
  · refine ⟨j,l,by omega,.inl ?_⟩
    have e := stretch f (show j+1≤j+n+1 by omega)
      (z:=f (j+1)-f j) (fun k a b => mj k (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
    rwa [show j+n+1-(j+1)=n by omega] at e
  refine ⟨j-n,by omega,by omega,.inr ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  have e := stretch f (show j-n≤j by omega)
    (z:=f (j+1)-f j) (fun k a b => mj k (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
  rwa [show j-(j-n)=n by omega] at e

def spent (μ : M n) (p : Row (n+2)) (x y : ℕ → ℝ) (j : ℕ) :=
  pre μ 0 (p 0) (x j) + pre μ 1 (p 0) (x j) +
  pre μ 0 (p 1) (y j) + pre μ 1 (p 1) (y j)

lemma cheap (F : ℕ → ℝ) (hm : 0 < m) (lo : 0 ≤ F 0) (hi : F (4*m) ≤ 4) :
    ∃ i < 4*m, F (i+1)-F i ≤ 1/(m:ℝ) := by
  by_contra! bad
  have h (i : ℕ) (p : i<4*m) : (i+1:ℕ) * (1/(m:ℝ)) < F (i+1) := by
    induction i with
    | zero => simp only [zero_add,Nat.cast_one,one_mul]; linarith [bad 0 p]
    | succ i ih =>
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith only [bad (i+1) p,ih (by omega)]
  have k := h (4*m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega),Nat.cast_mul,Nat.cast_ofNat,mul_assoc,
    mul_one_div_cancel (by positivity : (m:ℝ) ≠ 0)] at k
  linarith

def Margin (μ : M n) (p : Row (n+2)) (m : ℕ) :=
  ∀ i, i=0 ∨ i=1 → ∀ j, ordinary 0 1 j →
    2 * val μ i (p j) + 3 * (1/(m:ℝ)) ≤ val μ i (p 0) + val μ i (p 1)

lemma afford {s t : ℕ} (h : is_cake_profile μ)
    (e : Path p x y L) (st : s≤t) (tl : t ≤ L)
    (low : spent μ p x y t - spent μ p x y s ≤ 1/(m:ℝ)) :
    ∀ i, i=0 ∨ i=1 → val μ i (x s,x t) ≤ 1/(m:ℝ) ∧ val μ i (y s,y t) ≤ 1/(m:ℝ) := by
  have X (i : A n) := plus h i (p 0) (e.xlo _ (st.trans tl)) (runLE e.xs st tl)
  have Y (i : A n) := plus h i (p 1) (e.ylo _ (st.trans tl)) (runLE e.ys st tl)
  unfold spent at low
  rintro i (rfl|rfl) <;> constructor <;>
    linarith only [low,X 0,X 1,Y 0,Y 1,nn μ 0 (x s,x t),nn μ 0 (y s,y t),
      nn μ 1 (x s,x t),nn μ 1 (y s,y t)]

def flip (p : Row (n+2)) := p ∘ Equiv.swap 0 1
@[simp] lemma flip0 (p : Row (n+2)) : flip p 0 = p 1 := by simp [flip]
@[simp] lemma flip1 (p : Row (n+2)) : flip p 1 = p 0 := by simp [flip]

lemma complete (hn : 0<n) (base : Legal (0,1) p) (e : Path p x y L) (f : ℕ → ℝ)
    {s : ℕ} (last : s+2*n ≤ L)
    (all : ∀ μ, is_cake_profile μ → P μ → Base μ a p ∧ Margin μ p m ∧ MatchAt μ a p x y f L ∧
        spent μ p x y (s+2*n) - spent μ p x y s ≤ 1/(m:ℝ)) :
    Win P (n+10) := by
  obtain ⟨i,si,b,win⟩ := window f s hn
  have last' := b.trans last
  have X := runLE e.xs (show i+1 ≤ i+n+1 by omega) last'
  have Y := runLE e.ys (show i ≤ i+n by omega) (by omega)
  rcases win with w|w
  · apply perform (a:=a) hn base (e.xlo _ (by omega)) X
      ((runLE e.xs last' le_rfl).trans e.xend) (e.ylo _ (by omega)) Y
      ((runLE e.ys (by omega : i+n ≤ L) le_rfl).trans e.yend)
    intro μ h g
    obtain ⟨B,D,T,C⟩ := all μ h g
    have G := plus h a (p 0) (e.xlo _ (by omega)) X
    have ax := T.ax (i+1) (by omega)
    have bx := T.ax _ last'
    have ay := T.ay i (by omega)
    have by' := T.ay (i+n) (by omega)
    refine ⟨B,T.bx i (by omega),T.bx (i+n) (by omega),?_,?_,?_⟩
    · rw [ax,ay]
      linarith only [G,ax,bx,w]
    · rw [by',bx]
      have mono := preLE h a (p 1) (e.ylo (i+n) (by omega)) (e.ys _ (by omega))
      rw [by',T.ay _ last'] at mono
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr mono)).trans (nn _ _ _)
    intro j hj k hk
    have cheap := (afford h e (by omega : s ≤ s+2*n) last C j hj).1
    have inc : val μ j (x (i+1),x (i+n+1)) ≤ val μ j (x s,x (s+2*n)) :=
      inside h _ (runLE e.xs (by omega) (by omega)) (runLE e.xs b last)
    linarith only [D j hj k hk,inc,cheap]
  have perm : Legal (0,1) (flip p) := base.perm _
  apply perform (a:=a) hn perm (by rw [flip0]; exact e.ylo _ (by omega)) Y
    (by rw [flip0]; exact (runLE e.ys (by omega) le_rfl).trans e.yend)
    (by rw [flip1]; exact e.xlo _ (by omega)) X
    (by rw [flip1]; exact (runLE e.xs last' le_rfl).trans e.xend)
  intro μ h g
  obtain ⟨B,D,T,C⟩ := all μ h g
  have G := plus h a (p 1) (e.ylo _ (by omega)) Y
  have ax := T.ax (i+1) (by omega)
  have bx := T.ax _ last'
  have ay := T.ay i (by omega)
  have by' := T.ay (i+n) (by omega)
  refine ⟨⟨B.same,fun _ _ => B.equal _ _⟩,?_,?_,?_,?_,?_⟩
  · simpa only [balanced,flip0,flip1] using (T.bx i (by omega)).symm
  · simpa only [balanced,flip0,flip1] using (T.bx (i+n) (by omega)).symm
  · rw [flip0,flip1,ay,ax]
    have mono := preLE h a (p 0) (e.xlo i (by omega)) (e.xs _ (by omega))
    rw [T.ax i (by omega),ax] at mono
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr mono)).trans (nn _ _ _)
  · rw [flip0,flip1,by',bx]
    linarith only [G,ay,by',w]
  intro j hj k hk
  have cheap := (afford h e (by omega : s ≤ s+2*n) last C j hj).2
  have inc : val μ j (y i,y (i+n)) ≤ val μ j (y s,y (s+2*n)) :=
    inside h _ (runLE e.ys si (by omega)) (runLE e.ys (by omega) last)
  have eq : flip p k = p k := by simp [flip,Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
  rw [eq,flip0,flip1]
  linarith only [D j hj k hk,inc,cheap]

lemma read (i : A n) (q : Part) (t : ℕ → ℝ) (k : ℕ)
    (step : ∀ v : ℕ → ℝ, Win (fun μ => P μ ∧ ∀ j ≤ k, pre μ i q (t j) = v j) d) :
    Win P (d+(k+1)) := by
  rw [←Finset.card_range (k+1)]
  apply collect _ (fun _ => i) (fun j => (q.1,t j))
  intro v
  apply relax (step v)
  exact fun _ _ g => ⟨g.1,fun j hj => g.2 j (Finset.mem_range.mpr (by omega))⟩

lemma potential (p : Row (n+2)) (x y : ℕ → ℝ) (nBlocks : ℕ)
    (step : ∀ F : ℕ → ℝ, Win (fun μ => P μ ∧ ∀ i ≤ nBlocks,
      spent μ p x y (i * (2*n)) = F i) d) : Win P (d + 4*(nBlocks+1)) := by
  let j (i : ℕ) := i*(2*n)
  rw [show d+4*(nBlocks+1)=d+(nBlocks+1)+(nBlocks+1)+(nBlocks+1)+(nBlocks+1) by omega]
  apply read 0 (p 0) (x ∘ j) nBlocks
  intro w
  apply read 1 (p 0) (x ∘ j) nBlocks
  intro u
  apply read 0 (p 1) (y ∘ j) nBlocks
  intro v
  apply read 1 (p 1) (y ∘ j) nBlocks
  intro z
  apply relax (step (fun i => w i+u i+v i+z i))
  rintro μ _ ⟨⟨⟨⟨g,W⟩,U⟩,V⟩,Z⟩
  refine ⟨g,?_⟩
  intro i hi
  rw [←W i hi,←U i hi,←V i hi,←Z i hi]
  rfl

def length (n m : ℕ) := (4*m)*(2*n)
def limit (n m : ℕ) := n+10 + 4*(4*m+1) + 6*length n m

lemma solve (hn : 0<n) (hm : 0 < m) (a : A n) (base : Legal (0,1) p) (Δ : ℝ)
    (data : ∀ μ, is_cake_profile μ → P μ → Base μ a p ∧ Margin μ p m ∧
      0 ≤ Δ ∧ 2*Δ = val μ 0 (p 0) - val μ 0 (p 1)) :
    Win P (limit n m) := by
  apply walk a base (length n m) Δ
  · intro μ h g
    exact ⟨(data _ h g).1.equal _ _,(data _ h g).2.2⟩
  intro x y f E
  apply potential p x y (4*m)
  intro F
  by_cases ok : 0 ≤ F 0 ∧ F (4*m) ≤ 4
  · obtain ⟨j,hj,e⟩ := cheap F hm ok.1 ok.2
    have r : j*(2*n)+2*n ≤ length n m := by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hj
    apply complete (a:=a) (m:=m) hn base E f r
    rintro μ h ⟨⟨g,T⟩,V⟩
    obtain ⟨B,D,_⟩ := data _ h g
    refine ⟨B,D,T,?_⟩
    rw [←Nat.succ_mul,V _ hj,V _ hj.le]
    exact e
  apply empty _ a
  rintro μ h ⟨⟨g,T⟩,V⟩
  apply ok
  constructor
  · rw [←V 0 (Nat.zero_le _),Nat.zero_mul]
    simp only [spent,E.x0,E.y0,zero h,add_zero,le_refl]
  rw [←V _ le_rfl]
  have ub (i j : A n) : val μ i (p j) ≤ 1 :=
    (base.le h _ _).trans_eq (by simp [val,MeasureTheory.Measure.real,(h i).2.2])
  change spent μ p x y (length n m) ≤ 4
  unfold spent
  linarith only [(preMax h 0 (p 0) E.xend).trans (ub 0 0),(preMax h 1 (p 0) E.xend).trans (ub 1 0),
    (preMax h 0 (p 1) E.yend).trans (ub 0 1),(preMax h 1 (p 1) E.yend).trans (ub 1 1)]

def Input (μ : M n) (a : A n) (m : ℕ) :=
  (∀ j : Fin n, μ j.succ.succ = μ a) ∧
  ∀ t : ℕ → ℝ, Line (0,1) (n+2) t → (∀ i j : A n, val μ a (cell t i) = val μ a (cell t j)) →
    ∃ r : Equiv.Perm (A n), Margin μ (cell t ∘ r) m

lemma start (hn : 0<n) (hm : 0 < m) (a : A n) :
    Win (fun μ => Input μ a m) (limit n m + (n+2) + (n+2) + (n+2)) := by
  apply grid (by omega) a (0,1) zero_le_one le_rfl
  intro t e
  apply rowAsk 0 (cell t)
  intro w
  apply rowAsk 1 (cell t)
  intro v
  let Q (μ : M n) := ((Input μ a m ∧
      ∀ i j : A n, val μ a (cell t i) = val μ a (cell t j)) ∧
      ∀ j : A n, val μ 0 (cell t j) = w j) ∧ ∀ j : A n, val μ 1 (cell t j) = v j
  change Win Q (limit n m)
  by_cases ok : ∃ μ, is_cake_profile μ ∧ Q μ
  case neg => exact empty (fun μ h g => ok ⟨μ,h,g⟩) a
  obtain ⟨ν,_,q⟩ := ok
  obtain ⟨r,mar⟩ := q.1.1.1.2 _ e q.1.1.2
  have ord : ∃ r : Equiv.Perm (A n), Margin ν (cell t ∘ r) m ∧ w (r 1) ≤ w (r 0) := by
    rcases le_total (w (r 1)) (w (r 0)) with l|l
    · exact ⟨r,mar,l⟩
    refine ⟨(Equiv.swap 0 1).trans r,?_,by simpa using l⟩
    intro i hi j hj
    have e := mar i hi j hj
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hj.1 hj.2] at e ⊢
    linarith only [e]
  obtain ⟨s,ms,sl⟩ := ord
  apply solve hn hm a (e.legal.perm s) ((w (s 0)-w (s 1))/2)
  intro μ h g
  refine ⟨⟨g.1.1.1.1,fun _ _ => g.1.1.2 _ _⟩,?_,by linarith,?_⟩
  · intro i hi j hj
    have v := ms i hi j hj
    rcases hi with rfl|rfl
    · simp only [Function.comp_apply,q.1.2,g.1.2] at v ⊢; exact v
    simp only [Function.comp_apply,q.2,g.2] at v ⊢
    exact v
  simp only [Function.comp_apply,g.1.2]
  ring

end
end CakeOrbit

theorem cake_two_stock_margin_query_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin (n+2)) :
    ∃ p : RwCakeProtocol (n+2),
      rw_cake_queries_le (n+10 + 4*(4*m+1) + 6*((4*m)*(2*n)) + (n+2) + (n+2) + (n+2)) p ∧
      ∀ μ : Fin (n+2) → MeasureTheory.Measure ℝ, is_cake_profile μ →
        ((∀ j : Fin n, μ j.succ.succ = μ a) ∧
          ∀ t : ℕ → ℝ, t 0=0 ∧ t (n+2)=1 ∧ (∀ k<n+2, t k ≤ t (k+1)) →
            let V (i j : Fin (n+2)) := (μ i).real (Set.Icc (t j.val) (t (j.val+1)))
            (∀ i j, V a i = V a j) →
              ∃ r : Equiv.Perm (Fin (n+2)), ∀ i, i=0 ∨ i=1 → ∀ j, (j≠0 ∧ j≠1) →
                2*V i (r j) + 3*(1/(m:ℝ)) ≤ V i (r 0) + V i (r 1)) →
        rw_cake_envy_free_intervals 2 μ p := by
  exact CakeOrbit.start hn hm a
