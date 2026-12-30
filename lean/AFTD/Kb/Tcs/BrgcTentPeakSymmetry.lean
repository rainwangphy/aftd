import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# brgc_tent_peak_symmetry

Topic: combinatorics   Node: c55fe526f57c

Provenance: helper lemma. OP-392, arXiv:2610.24758, Conjecture 1. Original tent map argument, with its proof guide in state/campaigns/brgc_necklace_order_consecutive_adjacent_of_prime.

Let T(x) = min(2x,2(N−x)). A peak of depth n in (0,N) hits N at step n and strictly dominates every other preterminal iterate. Suppose adjacent peaks P < Q of depth n straddle a point c and the m-th iterate equals N−2^m |x−c| on [P,Q], with 0 < m < n. Assume all intermediate positive iterates before m are below the diagonal there. If m does not divide n, then P+Q=2c.
-/

namespace BrgcPeak
noncomputable def T (N x : ℝ) : ℝ := min (2*x) (2*(N-x))
def Peak (N : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ x < N ∧ (T N)^[n] x = N ∧ ∀ j : ℕ, 0 < j → j < n → (T N)^[j] x < x
end BrgcPeak

namespace BrgcPeak
theorem dist_iter (N x y : ℝ) (j : ℕ) :
    |(T N)^[j] x - (T N)^[j] y| ≤ 2^j * |x-y| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    have f (a b : ℝ) : |T N a - T N b| ≤ 2*|a-b| := by
      have h₁ := le_abs_self (a-b)
      have h₂ := neg_le_abs (a-b)
      unfold T
      rw [abs_le]
      rcases le_total (2*a) (2*(N-a)) with ha|ha <;>
        rcases le_total (2*b) (2*(N-b)) with hb|hb <;>
          simp only [min_eq_left, min_eq_right, ha, hb] <;> constructor <;> linarith
    exact (f _ _).trans (by linarith)

lemma nonneg_iter {N x : ℝ} (lx : 0 ≤ x) (ux : x ≤ N) (j : ℕ) :
    0 ≤ (T N)^[j] x ∧ (T N)^[j] x ≤ N := by
  induction j with
  | zero => exact ⟨lx,ux⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h (z : ℝ) (a : 0 ≤ z) (b : z ≤ N) : 0 ≤ T N z ∧ T N z ≤ N := by
      unfold T
      refine ⟨le_min (by linarith) (by linarith),min_le_iff.mpr ?_⟩
      by_cases c : 2*z ≤ N
      · exact Or.inl c
      exact Or.inr (by linarith)
    exact h _ ih.1 ih.2

lemma after_top {N x : ℝ} {i j : ℕ} (hN : 0 < N) (hit : (T N)^[i] x = N) (ij : i < j) :
    (T N)^[j] x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_succ_apply', hit]
  have a : T N N = 0 := by simp [T, min_eq_right (by linarith : 0 ≤ 2*N)]
  have b : T N 0 = 0 := by simp [T, min_eq_left (by linarith : 0 ≤ 2*N)]
  rw [a, Function.iterate_fixed b]
end BrgcPeak

namespace BrgcPeak
namespace Cover
variable {N P B a b v : ℝ} {n m s : ℕ}

def OnOrbit (N P : ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∃ i : ℕ, i ≤ n ∧ (T N)^[i] P = a

lemma step (p : Peak N n P) (oa : OnOrbit N P n a) (ha : a ≤ P) :
    OnOrbit N P n (T N a) := by
  obtain ⟨i,hi,rfl⟩ := oa
  have lt : i < n := by
    rcases hi.eq_or_lt with he|he
    · rw [he,p.2.2.1] at ha
      exact (p.2.1.not_ge ha).elim
    · exact he
  exact ⟨i+1,lt,Function.iterate_succ_apply' (T N) i P⟩

lemma ceiling (p : Peak N n P) (oa : OnOrbit N P n a) (ha : P < a) : a = N := by
  obtain ⟨i,hi,rfl⟩ := oa
  rcases hi.eq_or_lt with he|he
  · rw [he,p.2.2.1]
  have h : 0 < i := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Function.iterate_zero_apply] at ha
    exact lt_irrefl _ ha
  exact ((p.2.2.2 i h he).not_ge ha.le).elim

lemma left {x : ℝ} (h : 2*x ≤ N) : T N x = 2*x :=
  min_eq_left (by linarith only [h])

lemma right {x : ℝ} (h : N ≤ 2*x) : T N x = 2*(N-x) :=
  min_eq_right (by linarith only [h])

/-- A tent image has endpoints at the images of the old endpoints or at the peak. -/
lemma image (p : Peak N n P) (oa : OnOrbit N P n a) (ob : OnOrbit N P n b)
    (ab : a ≤ b) (bp : b ≤ P) :
    ∃ l u : ℝ, OnOrbit N P n l ∧ OnOrbit N P n u ∧
      ∀ y : ℝ, (∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ T N x = y) ↔ l ≤ y ∧ y ≤ u := by
  have sa := step p oa (ab.trans bp)
  have sb := step p ob bp
  by_cases hb : 2*b ≤ N
  · refine ⟨_,_,sa,sb,?_⟩
    intro y
    rw [left hb, left (show 2*a ≤ N by linarith only [ab,hb])]
    constructor
    · rintro ⟨x,ax,xb,rfl⟩
      rw [left (show 2*x ≤ N by linarith only [xb,hb])]
      constructor <;> linarith only [ax,xb]
    · rintro ⟨h,k⟩
      refine ⟨y/2, by linarith only [h], by linarith only [k], ?_⟩
      rw [left (show 2*(y/2) ≤ N by linarith only [k,hb])]
      ring
  by_cases ha : N ≤ 2*a
  · refine ⟨_,_,sb,sa,?_⟩
    intro y
    rw [right ha, right (show N ≤ 2*b by linarith only [ab,ha])]
    constructor
    · rintro ⟨x,ax,xb,rfl⟩
      rw [right (show N ≤ 2*x by linarith only [ax,ha])]
      constructor <;> linarith only [ax,xb]
    · rintro ⟨h,k⟩
      refine ⟨N-y/2, by linarith only [k], by linarith only [h], ?_⟩
      rw [right (show N ≤ 2*(N-y/2) by linarith only [k,ha])]
      ring
  have os : OnOrbit N P n (min (T N a) (T N b)) := by
    rcases le_total (T N a) (T N b) with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  refine ⟨_,N,os,⟨n,le_rfl,p.2.2.1⟩,?_⟩
  intro y
  rw [left (le_of_not_ge ha),right (le_of_not_ge hb)]
  constructor
  · rintro ⟨x,ax,xb,rfl⟩
    unfold T
    refine ⟨le_min ?_ ?_,?_⟩
    · exact (min_le_left _ _).trans (by linarith only [ax])
    · exact (min_le_right _ _).trans (by linarith only [xb])
    · rcases le_total (2*x) N with h|h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith only [h])
  · rintro ⟨h,k⟩
    rcases min_le_iff.mp h with h|h
    · refine ⟨y/2, by linarith only [h], by linarith only [k,hb], ?_⟩
      rw [left (show 2*(y/2) ≤ N by linarith only [k])]
      ring
    · refine ⟨N-y/2, by linarith only [k,ha], by linarith only [h], ?_⟩
      rw [right (show N ≤ 2*(N-y/2) by linarith only [k])]
      ring

def Reach (N P B : ℝ) (s : ℕ) (z : ℝ) : Prop :=
  ∃ w : ℝ, B ≤ w ∧ w ≤ P ∧ (T N)^[s] w = z ∧ ∀ j : ℕ, j < s → (T N)^[j] w ≤ P

lemma next_iff {y : ℝ} : Reach N P B (s+1) y ↔
    ∃ x : ℝ, Reach N P B s x ∧ x ≤ P ∧ T N x = y := by
  constructor
  · rintro ⟨w,bw,wp,rfl,e⟩
    exact ⟨(T N)^[s] w, ⟨w,bw,wp,rfl,fun i hi => e i (by omega)⟩,
      e s (by omega), (Function.iterate_succ_apply' (T N) s w).symm⟩
  · rintro ⟨_,⟨w,bw,wp,rfl,e⟩,le,rfl⟩
    refine ⟨w,bw,wp,Function.iterate_succ_apply' (T N) s w,?_⟩
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h|h
    · exact h ▸ le
    · exact e i h

lemma path (bv : B ≤ v) (vp : v ≤ P) (e : ∀ j : ℕ, j < s → (T N)^[j] v ≤ P)
    {k : ℕ} (hk : k ≤ s) : Reach N P B k ((T N)^[k] v) :=
  ⟨v,bv,vp,rfl,fun j h => e j (lt_of_lt_of_le h hk)⟩

lemma bounds (p : Peak N n P) (o : OnOrbit N P n B) (bv : B ≤ v) (vp : v ≤ P)
    (e : ∀ j : ℕ, j < s → (T N)^[j] v ≤ P) {k : ℕ} (hk : k ≤ s) :
    ∃ l u : ℝ, OnOrbit N P n l ∧ OnOrbit N P n u ∧
      ∀ z : ℝ, Reach N P B k z ↔ l ≤ z ∧ z ≤ u := by
  have op : OnOrbit N P n P := ⟨0,Nat.zero_le _,rfl⟩
  induction k with
  | zero =>
    refine ⟨B,P,o,op,?_⟩
    intro z
    constructor
    · rintro ⟨w,bw,wp,rfl,_⟩
      exact ⟨bw,wp⟩
    · rintro ⟨bz,zp⟩
      exact ⟨z,bz,zp,rfl,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨l,u,ol,ou,g⟩ := ih (by omega)
    have hp := e k hk
    obtain ⟨h₁,h₂⟩ := (g _).mp (path bv vp e (show k ≤ s by omega))
    have ot : OnOrbit N P n (min u P) := by
      rcases le_total u P with h|h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    obtain ⟨L,U,oL,oU,w⟩ := image p ol ot (h₁.trans (le_min h₂ hp)) (min_le_right _ _)
    refine ⟨L,U,oL,oU,?_⟩
    intro z
    rw [next_iff,← w]
    simp only [g,le_min_iff,and_assoc]

noncomputable def Clip (N P x : ℝ) := min (T N x) P

lemma cyclic (p : Peak N n P) (hmn : m < n) :
    (Clip N P)^[n] ((T N)^[m] P) = (T N)^[m] P := by
  have eq (k : ℕ) (hk : k < n) : (Clip N P)^[k] P = (T N)^[k] P := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (Clip N P) k P,ih (by omega),Clip,
        ← Function.iterate_succ_apply' (T N) k P,
        min_eq_left (p.2.2.2 _ (Nat.succ_pos k) hk).le]
  have pn : (Clip N P)^[n] P = P := by
    have h : n = (n-1).succ := by omega
    rw [h,Function.iterate_succ_apply' (Clip N P) (n-1) P,eq (n-1) (by omega),Clip,
      ← Function.iterate_succ_apply' (T N) (n-1) P,← h,p.2.2.1,min_eq_right p.2.1.le]
  rw [← eq m hmn,← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,pn]

lemma low (hn : 0 < n) (bp : B ≤ P) (cy : (Clip N P)^[n] B = B) (s : ℕ) :
    ∃ w : ℝ, B ≤ w ∧ w ≤ P ∧ (Clip N P)^[s] w ≤ B := by
  by_contra! h
  have pos (k : ℕ) : B < (Clip N P)^[s*(k+1)] B ∧ (Clip N P)^[s*(k+1)] B ≤ P := by
    induction k with
    | zero =>
      rw [Nat.mul_one]
      constructor
      · exact h B le_rfl bp
      · cases s with
        | zero => exact bp
        | succ s =>
          rw [Function.iterate_succ_apply',Clip]
          exact min_le_right _ _
    | succ k ih =>
      rw [Nat.mul_succ s (k+1), Nat.add_comm, Function.iterate_add_apply]
      constructor
      · exact h _ ih.1.le ih.2
      · cases s with
        | zero => exact ih.2
        | succ s =>
          rw [Function.iterate_succ_apply',Clip]
          exact min_le_right _ _
  have t := (pos (n-1)).1
  rw [Nat.sub_add_cancel hn,Nat.mul_comm,Function.iterate_mul,Function.iterate_fixed cy] at t
  exact lt_irrefl _ t

end Cover
open Cover

theorem cover {N P : ℝ} {n m s : ℕ} {v : ℝ}
    (p : Peak N n P) (hm : 0 < m) (hmn : m < n)
    (hv : (T N)^[m] P ≤ v) (vp : v ≤ P)
    (e : ∀ j : ℕ, j < s → (T N)^[j] v ≤ P)
    (h : P < (T N)^[s] v) (z : ℝ)
    (hz : ((T N)^[m] P ≤ z ∧ z ≤ P) ∨ z = N) :
    ∃ w : ℝ, (T N)^[m] P ≤ w ∧ w ≤ P ∧ (T N)^[s] w = z ∧
      ∀ j : ℕ, j < s → (T N)^[j] w ≤ P := by
  have o : OnOrbit N P n ((T N)^[m] P) := ⟨m,hmn.le,rfl⟩
  obtain ⟨a,b,_,ob,g⟩ := bounds p o hv vp e (le_refl s)
  obtain ⟨la,ub⟩ := (g _).mp (path hv vp e (le_refl s))
  have bn := ceiling p ob (h.trans_le ub)
  have bp := p.2.2.2 m hm hmn
  obtain ⟨w,bw,wp,hc⟩ := low (hm.trans hmn) bp.le (cyclic p hmn) s
  have lift (j : ℕ) (hj : j < s) : Reach N P ((T N)^[m] P) j ((Clip N P)^[j] w) := by
    induction j with
    | zero => exact ⟨w,bw,wp,rfl,fun i hi => by omega⟩
    | succ j ih =>
      have le : (Clip N P)^[j] w ≤ P := by
        cases j with
        | zero => exact wp
        | succ k =>
          rw [Function.iterate_succ_apply',Clip]
          exact min_le_right _ _
      have r := next_iff.mpr ⟨_,ih (by omega),le,rfl⟩
      rw [Function.iterate_succ_apply',Clip]
      rcases le_total (T N ((Clip N P)^[j] w)) P with c|c
      · rwa [min_eq_left c]
      rw [min_eq_right c]
      obtain ⟨l,u,_,_,f⟩ := bounds p o hv vp e hj.le
      have lo := ((f _).mp (path hv vp e hj.le)).1.trans (e _ hj)
      have hi := c.trans ((f _).mp r).2
      exact (f _).mpr ⟨lo,hi⟩
  have hs : 0 < s := by
    by_contra! t
    rw [Nat.eq_zero_of_le_zero t,Function.iterate_zero_apply] at h
    exact h.not_ge vp
  have k : s = (s-1)+1 := by omega
  have lt : s-1 < s := by omega
  have le : (Clip N P)^[s-1] w ≤ P := by
    cases s-1 with
    | zero => exact wp
    | succ i =>
      rw [Function.iterate_succ_apply',Clip]
      exact min_le_right _ _
  have r := next_iff.mpr ⟨_,lift _ lt,le,rfl⟩
  rw [← k] at r
  rw [k,Function.iterate_succ_apply',Clip] at hc
  have lowT : T N ((Clip N P)^[s-1] w) ≤ (T N)^[m] P :=
    (min_le_iff.mp hc).resolve_right bp.not_ge
  have ab := ((g _).mp r).1.trans lowT
  apply (g z).mpr
  rcases hz with ⟨h₁,h₂⟩|rfl
  · exact ⟨ab.trans h₁,h₂.trans (p.2.1.le.trans bn.ge)⟩
  · exact ⟨la.trans (ub.trans bn.le),bn.ge⟩

end BrgcPeak

namespace BrgcPeak

/-- A path is capped until its final hit at the top. The cap is inclusive. -/
def Walk (N D : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  (T N)^[k] x = N ∧ ∀ j : ℕ, j < k → (T N)^[j] x ≤ D

lemma Walk.start {N D x : ℝ} {k : ℕ} (w : Walk N D k x) :
    x ≤ D ∨ x = N := by
  by_cases h : k = 0
  · subst k; exact Or.inr w.1
  · exact Or.inl (w.2 0 (by omega))

lemma Walk.tail {N D x : ℝ} {k s : ℕ} (w : Walk N D k x) (hs : s ≤ k) :
    Walk N D (k-s) ((T N)^[s] x) := by
  constructor
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hs, w.1]
  · intro j hj
    rw [← Function.iterate_add_apply]
    exact w.2 _ (by omega)

lemma Walk.join {N D x z : ℝ} {d s : ℕ} (w : Walk N D d z)
    (eq : (T N)^[s] x = z) (early : ∀ j : ℕ, j < s → (T N)^[j] x ≤ D) :
    Walk N D (s+d) x := by
  constructor
  · rw [Nat.add_comm, Function.iterate_add_apply, eq, w.1]
  · intro j hj
    rcases lt_or_ge j s with js|js
    · exact early j js
    rw [← Nat.sub_add_cancel js, Function.iterate_add_apply, eq]
    exact w.2 _ (by omega)

lemma Peak.pos_iter {N P : ℝ} {n : ℕ} (p : Peak N n P) {i : ℕ} (h : i < n) :
    0 < (T N)^[i] P := by
  have a := nonneg_iter p.1.le p.2.1.le i
  have hN := p.1.trans p.2.1
  by_contra! bad
  have e := le_antisymm bad a.1
  have hz : T N 0 = 0 := by
    unfold T
    rw [min_eq_left (by linarith)]
    ring
  have t := p.2.2.1
  rw [← Nat.sub_add_cancel h.le, Function.iterate_add_apply, e, Function.iterate_fixed hz] at t
  linarith

/-- At the first excursion beyond P, skip the next m steps. After recursion
the prefix can be reconnected using the interval of reachable endpoints. -/
theorem shorten {N P Q : ℝ} {n m : ℕ}
    (p : Peak N n P) (hm : 0 < m) (hmn : m < n)
    (block : ∀ y, P ≤ y → y ≤ Q → (T N)^[m] P ≤ (T N)^[m] y)
    {k : ℕ} {v : ℝ} (av : (T N)^[m] P ≤ v) (path : Walk N Q k v) :
    ∃ d t : ℕ, ∃ w : ℝ, k = d+t*m ∧ (T N)^[m] P ≤ w ∧
      Walk N P d w ∧ (t = 0 → w = v) := by
  classical
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases all : ∀ j : ℕ, j < k → (T N)^[j] v ≤ P
    · exact ⟨k,0,v,by simp,av,⟨path.1,all⟩,fun _ => rfl⟩
    push Not at all
    let s := Nat.find all
    have hs : s < k ∧ P < (T N)^[s] v := Nat.find_spec all
    have early (j : ℕ) (js : j < s) : (T N)^[j] v ≤ P := by
      exact le_of_not_gt (fun he => Nat.find_min all js ⟨js.trans hs.1,he⟩)
    have cut := block _ hs.2.le (path.2 s hs.1)
    have high : (T N)^[m] P ≤ (T N)^[s+m] v := by
      rw [Nat.add_comm, Function.iterate_add_apply]
      exact cut
    have le : s+m ≤ k := by
      by_contra! lt
      rw [after_top (p.1.trans p.2.1) path.1 lt] at high
      exact (p.pos_iter hmn).not_ge high
    obtain ⟨d,t,z,len,az,walk,_⟩ :=
      ih (k-(s+m)) (by omega) high (path.tail le)
    have eql : k = s+d+(t+1)*m := by rw [Nat.add_mul,one_mul]; omega
    by_cases sz : s = 0
    · rw [sz,zero_add] at eql
      exact ⟨d,t+1,z,eql,az,walk,by simp⟩
    have vp : v ≤ P := early 0 (by omega)
    obtain ⟨w,aw,_,e,f⟩ := cover p hm hmn av vp early hs.2 z
      (walk.start.imp_left (fun zp => ⟨az,zp⟩))
    exact ⟨s+d,t+1,w,eql,aw,walk.join e f,by simp⟩

end BrgcPeak

namespace BrgcPeak

lemma Peak.walk {N x : ℝ} {n : ℕ} (p : Peak N n x) : Walk N x n x := by
  refine ⟨p.2.2.1,fun j hj => ?_⟩
  rcases j with _ | j
  · exact le_rfl
  · exact (p.2.2.2 _ (by omega) hj).le

/-- Connect a capped path to a higher starting point. -/
lemma attach {N x y D : ℝ} {m k : ℕ} (hx : 0 < x) (xn : x < N)
    (dx : D < x) (first : ∀ j : ℕ, 0 < j → j < m → (T N)^[j] x < x)
    (go : (T N)^[m] x = y) (path : Walk N D k y) : Peak N (m+k) x := by
  refine ⟨hx,xn,?_,fun j hj h => ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply,go,path.1]
  · rcases lt_or_ge j m with jm|jm
    · exact first j hj jm
    rw [← Nat.sub_add_cancel jm,Function.iterate_add_apply,go]
    exact (path.2 _ (by omega)).trans_lt dx

lemma left_preimage {N P x w c : ℝ} {m : ℕ} (px : P ≤ x) (xc : x < c)
    (form : ∀ z : ℝ, P ≤ z → z ≤ c → (T N)^[m] z = N - 2^m * |z-c|)
    (low : (T N)^[m] x < w) (high : w < N) :
    ∃ y : ℝ, x < y ∧ y < c ∧ (T N)^[m] y = w := by
  rw [form x px xc.le, abs_of_neg (sub_neg.mpr xc)] at low
  have a : (0:ℝ) < 2^m := by positivity
  let y := c - (N-w)/2^m
  have yl : x < y := by
    change x < c - (N-w)/2^m
    rw [lt_sub_comm,div_lt_iff₀ a]
    linarith
  have yu : y < c := sub_lt_self _ (div_pos (sub_pos.mpr high) a)
  refine ⟨y,yl,yu,?_⟩
  rw [form y (px.trans yl.le) yu.le,abs_of_neg (sub_neg.mpr yu)]
  dsimp [y]
  field_simp
  ring

/-- Repeatedly take the increasing inverse branch at the left of the fold. -/
lemma reinsert {N P c : ℝ} {m d : ℕ} (hm : 0 < m) (hp : 0 < P) (pc : P < c)
    (cn : c < N)
    (form : ∀ x : ℝ, P ≤ x → x ≤ c → (T N)^[m] x = N - 2^m * |x-c|)
    (early : ∀ x : ℝ, P ≤ x → x ≤ c → ∀ j : ℕ, 0 < j → j < m → (T N)^[j] x < x)
    {w : ℝ} (path : Walk N P d w) (wp : w ≤ P) (lo : (T N)^[m] P < w)
    (t : ℕ) :
    ∃ x : ℝ, P < x ∧ x < c ∧ Peak N (m+d+t*m) x := by
  induction t with
  | zero =>
    obtain ⟨x,l,u,z⟩ := left_preimage le_rfl pc form lo (wp.trans_lt (pc.trans cn))
    rw [zero_mul,add_zero]
    exact ⟨x,l,u,attach (hp.trans l) (u.trans cn) l (early x l.le u.le) z path⟩
  | succ t ih =>
    obtain ⟨x,l,u,p⟩ := ih
    have bound := p.2.2.2 m hm (by
      by_contra! bad
      have hd : d = 0 := by omega
      have hw := path.1
      rw [hd, Function.iterate_zero_apply] at hw
      linarith)
    obtain ⟨y,v,r,e⟩ := left_preimage l.le u form bound p.2.1
    have peak := attach (hp.trans (l.trans v)) (r.trans cn) v
      (early y (l.trans v).le r.le) e p.walk
    rw [Nat.succ_mul,show m+d+(t*m+m) = m+(m+d+t*m) by omega]
    exact ⟨y,l.trans v,r,peak⟩

end BrgcPeak

/-- Let T(x) = min(2x,2(N−x)). A peak of depth n in (0,N) hits N at step n and strictly dominates every other preterminal iterate. Suppose adjacent peaks P < Q of depth n straddle a point c and the m-th iterate equals N−2^m |x−c| on [P,Q], with 0 < m < n. Assume all intermediate positive iterates before m are below the diagonal there. If m does not divide n, then P+Q=2c. -/
theorem brgc_tent_peak_symmetry {N P Q c : ℝ} {n m : ℕ} (p : BrgcPeak.Peak N n P) (q : BrgcPeak.Peak N n Q)
    (pc : P < c) (cq : c < Q) (hm : 0 < m) (hmn : m < n) (nd : ¬ m ∣ n)
    (fold : ∀ x : ℝ, P ≤ x → x ≤ Q → (BrgcPeak.T N)^[m] x = N - 2^m * |x-c|)
    (early : ∀ x : ℝ, P ≤ x → x ≤ Q → ∀ j : ℕ, 0 < j → j < m → (BrgcPeak.T N)^[j] x < x)
    (gap : ∀ x : ℝ, P < x → x < Q → ¬BrgcPeak.Peak N n x) : P+Q = 2*c := by
  have pq := pc.trans cq
  have pos : (0:ℝ) < 2^m := by positivity
  have left := fold P le_rfl pq.le
  rw [abs_of_neg (sub_neg.mpr pc)] at left
  rcases lt_trichotomy (P+Q) (2*c) with closer|eq|far
  · have right := fold Q pq.le le_rfl
    rw [abs_of_pos (sub_pos.mpr cq)] at right
    have ab : (BrgcPeak.T N)^[m] P < (BrgcPeak.T N)^[m] Q := by
      rw [left,right]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left (by linarith) pos) _
    have block (y : ℝ) (py : P ≤ y) (yq : y ≤ Q) : (BrgcPeak.T N)^[m] P ≤ (BrgcPeak.T N)^[m] y := by
      have hh : |y-c| ≤ -(P-c) := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [left,fold y py yq]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hh pos.le) _
    obtain ⟨d,t,w,len,aw,path,same⟩ :=
      BrgcPeak.shorten p hm hmn block ab.le (q.walk.tail hmn.le)
    have final : n = m+d+t*m := by omega
    have hd : 0 < d := by
      by_contra! zero
      apply nd
      exact ⟨t+1,by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m t]; omega⟩
    have wp : w ≤ P := path.2 0 hd
    have strict : (BrgcPeak.T N)^[m] P < w := by
      rcases aw.eq_or_lt with eq|lt
      · by_cases ht : t = 0
        · rw [same ht] at eq
          exact False.elim (ab.ne eq)
        have small : d+m < n := by have := Nat.mul_pos (by omega : 0 < t) hm; omega
        have hit := path.1
        rw [← eq, ← Function.iterate_add_apply] at hit
        have late := BrgcPeak.after_top (p.1.trans p.2.1) hit small
        exact False.elim ((p.1.trans p.2.1).ne (late.symm.trans p.2.2.1))
      · exact lt
    obtain ⟨x,l,u,h⟩ := BrgcPeak.reinsert hm p.1 pc (cq.trans q.2.1)
      (fun x a b => fold x a (b.trans cq.le))
      (fun x a b => early x a (b.trans cq.le)) path wp strict t
    rw [← final] at h
    exact False.elim (gap x l (u.trans cq) h)
  · exact eq
  · let y := 2*c-P
    have l : P < y := by unfold y; linarith
    have u : y < Q := by unfold y; linarith
    have z : (BrgcPeak.T N)^[m] y = (BrgcPeak.T N)^[m] P := by
      rw [fold y l.le u.le,left, abs_of_pos (by unfold y; linarith : 0 < y-c)]
      unfold y
      ring
    have peak := BrgcPeak.attach (p.1.trans l) (u.trans q.2.1) l
      (early y l.le u.le) z (p.walk.tail hmn.le)
    rw [Nat.add_sub_of_le hmn.le] at peak
    exact False.elim (gap y l u peak)
