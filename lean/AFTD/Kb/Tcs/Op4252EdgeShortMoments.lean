import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252EdgeBranchExpansion
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule

/-!
# op4252_edge_short_moments

Topic: combinatorics   Node: dd7b6d0a6593

Provenance: helper lemma. OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

There exists ε>0 such that for all sufficiently large natural n and all natural d≥12 with n²≤2d and 2−n²/d≤ε the following holds. Use A_j=(j+d−2)/(2j+d−2), B_j=j/(2j+d−2), b_j=B_j A_(j−1) and R_j=j(j−1)/(2(2j+d−4)) at dimension d. Put D=R_(2n+4)−2R_(n+1), g=b_(n+1), u=b_(2n+3). Take real p,t,q,v,α and real weights w_i and nodes x_i indexed by Fin(n+1). Suppose 0<p<A_n, 0<t<1, t²≤64/n, q=A_n(p+t)−tp−g, (D−u+B_n p−A_n t)p=(1−t)(q+g) and (D−g+B_n p−A_n t)q+g b_(n+2)=(1−t)(D−g−u)p+b_n p². Write P_j for the monic spherical zonal modes with values h_j at one and masses m_j. Put W(i,j)=∑_l w_l P_i(x_l)P_j(x_l), G(i,j)=(m_i if i=j and zero otherwise)−α h_i h_j and μ(k)=W(0,k)+α h_0 h_k. Assume v h_n/m_n=p+t, W(i,j)=G(i,j) for i,j≤n and W(n,n+1)=G(n,n+1)+v h_n−t m_n. At every x_l with nonzero weight assume P_(n+1)(x_l)+t P_n(x_l)+v∑_(j<n) h_j P_j(x_l)/m_j=0. Then μ(2n+s)>0 for every natural offset s with 5≤s≤10.
-/

namespace BandJet
open Filter Topology BandTop
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
instance : Add Four := ⟨Four.add⟩
instance : Mul Four := ⟨Four.mul⟩
instance : Sub Four := ⟨Four.sub⟩

def below {α : Type} [Add α] [Mul α] (a c : ℕ → α) (r : ℕ → α) (s : ℕ) : α :=
  (a 1+c 1)*r (s-2) +
    (a 2+a 1*c 1+c 2)*r (s-4) +
    (a 3+a 2*c 1+a 1*c 2+c 3)*r (s-6) +
    (a 4+a 3*c 1+a 2*c 2+a 1*c 3+c 4)*r (s-8)
def leading {α : Type} [Add α] [Mul α] (a : ℕ → α) (r : ℕ → α) (s : ℕ) : α :=
  a 1*r (s-2)+a 2*r (s-4)+a 3*r (s-6)+a 4*r (s-8)
def mix {α : Type} [Add α] [Mul α] [Sub α]
    (z e v : α) (C : ℕ → α) (R : ℕ → α) (s : ℕ) : α :=
  z*(R (s-1)+C 1)-e*(R (s-2)+C 2)+v*(R (s-3)+C 3)-C 0

def tab : ℕ → Four
  | 1 => ⟨1,0,0,0⟩
  | 2 => ⟨1,-4,22,0⟩
  | 3 => ⟨4,-22,166,-2⟩
  | 4 => ⟨4,-34,284,-2⟩
  | 5 => ⟨8,-68,598,-7⟩
  | 6 => ⟨8,-84,774,-7⟩
  | 7 => ⟨34/3,-112,3118/3,-13⟩
  | 8 => ⟨34/3,-376/3,3506/3,-13⟩
  | 9 => ⟨40/3,-412/3,3830/3,-53/3⟩
  | 10 => ⟨40/3,-436/3,1326,-53/3⟩
  | _ => ⟨0,0,0,0⟩

def target : ℕ → Four
  | 1 => ⟨1,0,0,0⟩
  | 2 => ⟨1,-4,22,0⟩
  | 5 | 6 => ⟨0,4,-88,1⟩
  | 7 => ⟨2/3,-16,734/3,-1⟩
  | 8 => ⟨2/3,-56/3,898/3,-1⟩
  | 9 => ⟨0,0,10,1⟩
  | 10 => ⟨0,0,26,1⟩
  | _ => ⟨0,0,0,0⟩

def tableC (s j : ℕ) := below (Jt 1 (2-j:ℚ)) (Jt 1 (s-2:ℚ)) tab (s-j)
def tableR (s : ℕ) := leading (Jt 2 s) tab s

set_option maxHeartbeats 15000000 in
lemma tab_mix (s : ℕ) (hs : 5≤ s) (hu : s≤10) :
    mix (⟨1,-2,6,0⟩ : Four) ⟨0,0,4,0⟩ ⟨0,0,4,0⟩ (tableC s) tab s = tab s := by
  interval_cases s <;> decide +kernel

set_option maxHeartbeats 12000000 in
lemma tab_top (s : ℕ) (hs : 1≤ s) (hu : s≤10) :
    tab s+tableR s = target s ∧ target s-tableR s = tab s := by
  interval_cases s <;> decide +kernel

lemma below_fit {r : Frame} {a c R : ℕ → ℕ → ℝ} {A C S : ℕ → Four} (s : ℕ)
    (ha : ∀ j, Fit r (fun i => a i j) (A j))
    (hc : ∀ j, Fit r (fun i => c i j) (C j))
    (hr : ∀ j, 1≤j → j≤4 → Fit r (fun i => R i (s-2*j)) (S (s-2*j))) :
    Fit r (fun i => below (a i) (c i) (R i) s) (below A C S s) := by
  have h1 := ((ha 1).add (hc 1)).mul (hr 1 (by decide) (by decide))
  have h2 := (((ha 2).add ((ha 1).mul (hc 1))).add (hc 2)).mul (hr 2 (by decide) (by decide))
  have h3 := ((((ha 3).add ((ha 2).mul (hc 1))).add ((ha 1).mul (hc 2))).add (hc 3)).mul
    (hr 3 (by decide) (by decide))
  have h4 := (((((ha 4).add ((ha 3).mul (hc 1))).add ((ha 2).mul (hc 2))).add
    ((ha 1).mul (hc 3))).add (hc 4)).mul (hr 4 (by decide) (by decide))
  exact ((h1.add h2).add h3).add h4

def corr (d n : ℕ) (R : ℕ → ℝ) (s j : ℕ) : ℝ :=
  below (coef d (n+2-j)) (coef d (n+s-2)) R (s-j)

lemma table (r : Data) (R M : ℕ → ℕ → ℝ) (z : ∀ i, R i 0=0)
    (first : ∀ i, M i 1=1 ∧ M i 2=r.q i/r.p i ∧ M i 3=0 ∧ M i 4=0)
    (start : ∀ i s, 1≤ s → s≤10 →
      M i s=R i s+leading (coef (r.d i) (2*r.n i+s)) (R i) s)
    (join : ∀ i s, 5≤ s → s≤10 → R i s =
      mix (1-r.t i) (r.g i+r.B i*r.p i-r.A i*r.t i) (r.p i*r.v i)
        (corr (r.d i) (r.n i) (R i) s) (R i) s) :
    ∀ s, 5≤ s → s≤10 → Fit r.toFrame (fun i => M i s) (target s) := by
  obtain ⟨ratio,step,eta,pv⟩ := branch r
  have top (s : ℕ) (hs : 1≤ s)
      (prev : ∀ j, j< s → Fit r.toFrame (fun i => R i j) (tab j)) :
      Fit r.toFrame (fun i => leading (coef (r.d i) (2*r.n i+s)) (R i) s) (tableR s) := by
    have a := terms r.toRegime (k:=fun i => 2*r.n i+s) 2 s (by intro i; push_cast; ring)
    exact ((((a 1).mul (prev (s-2) (by omega))).add ((a 2).mul (prev (s-4) (by omega)))).add
      ((a 3).mul (prev (s-6) (by omega)))).add ((a 4).mul (prev (s-8) (by omega)))
  have rawF (s : ℕ) (hu : s≤10) : Fit r.toFrame (fun i => R i s) (tab s) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases h0 : s=0
      · subst s
        exact (zeroF _).congr (Eventually.of_forall (fun i => (z i).symm))
      have hs : 1≤ s := by omega
      have prev (j : ℕ) (hj : j< s) := ih j hj (by omega)
      by_cases h4 : s≤4
      · have b : Fit r.toFrame (fun i => M i s) (target s) := by
          interval_cases s
          · exact (oneF _).congr (Eventually.of_forall (fun i => (first i).1.symm))
          · exact ratio.congr (Eventually.of_forall (fun i => (first i).2.1.symm))
          · exact (zeroF _).congr (Eventually.of_forall (fun i => (first i).2.2.1.symm))
          · exact (zeroF _).congr (Eventually.of_forall (fun i => (first i).2.2.2.symm))
        apply ((b.sub (top s hs prev)).retag (tab_top s hs hu).2).congr
        apply Eventually.of_forall
        intro i
        rw [start i s hs hu,add_sub_cancel_right]
      have h5 : 5≤ s := by omega
      have c (j : ℕ) (hj : j ≤ 3) :
          Fit r.toFrame (fun i => corr (r.d i) (r.n i) (R i) s j) (tableC s j) := by
        have a := terms r.toRegime (k:=fun i => r.n i+2-j) 1 (2-j:ℚ) (by
          intro i
          have n8 := (r.spec i).1
          rw [Nat.cast_sub (by omega : j≤r.n i+2)]
          push_cast; ring)
        have b := terms r.toRegime (k:=fun i => r.n i+s-2) 1 (s-2:ℚ) (by
          intro i
          rw [Nat.cast_sub (by omega : 2≤r.n i+s)]
          push_cast; ring)
        exact below_fit (a:=fun i => coef (r.d i) (r.n i+2-j)) (c:=fun i => coef (r.d i) (r.n i+s-2))
          (R:=R) (S:=tab) (s-j) a b (fun k hk _ => prev _ (by omega))
      have a := step.mul ((prev (s-1) (by omega)).add (c 1 (by omega)))
      have b := eta.mul ((prev (s-2) (by omega)).add (c 2 (by omega)))
      have e := pv.mul ((prev (s-3) (by omega)).add (c 3 (by omega)))
      have f := ((a.sub b).add e).sub (c 0 (by omega))
      exact (f.retag (tab_mix s h5 hu)).congr (Eventually.of_forall (fun i => (join i s h5 hu).symm))
  intro s hs hu
  have a := (rawF s hu).add (top s (by omega) (fun j _ => rawF j (by omega)))
  exact (a.retag (tab_top s (by omega) hu).1).congr
    (Eventually.of_forall (fun i => (start i s (by omega) hu).symm))
end
end BandJet

namespace BandJet
open EvenZonal CompactRule BandTop Filter Topology
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 5000
variable {ι : Type} [Fintype ι] {d n : ℕ}
def mRaw (n d : ℕ) (w x : ι → ℝ) (α p : ℝ) (s : ℕ) :=
  BandTop.raw d n (μ w x α d) s / (p*mass d n)

def mNorm (n d : ℕ) (w x : ι → ℝ) (α p : ℝ) (s : ℕ) :=
  μ w x α d (2*n+s) / (p*mass d n)

lemma raw_eq (w x : ι → ℝ) (α p : ℝ) {s : ℕ} (hs : 1≤ s) :
    mNorm n d w x α p s = mRaw n d w x α p s+
      leading (coef d (2*n+s)) (mRaw n d w x α p) s := by
  unfold leading mRaw mNorm
  rw [BandTop.raw,dif_neg (by omega : s≠0)]
  ring

lemma prod (hd : 12≤d) (hn : 8≤n) (w x : ι → ℝ) (α p : ℝ)
    (base : ∀ i≤n, ∀ j≤n, W w x d i j=G d α i j)
    {s : ℕ} (hs : 5≤ s) (hu : s≤10) (j : ℕ) (hj : j≤3) :
    CompactRule.M w x α d (n+s-2) (n+2-j)/(p*mass d n)=
      mRaw n d w x α p (s-j)+corr d n (mRaw n d w x α p) s j := by
  rw [symmM w x α d,top hd hn w x α base _ _ (by omega) (by omega),
    if_neg (by omega : n+2-j ≠ n+s-2),zero_add,calcM]
  rw [show n+2-j+(n+s-2)-2*n=s-j by omega]
  unfold combine corr below mRaw
  ring

lemma fold_eq (hd : 12≤d) (hn : 8≤n) (w x : ι → ℝ) (α p t v : ℝ)
    (base : ∀ i≤n, ∀ j≤n, W w x d i j=G d α i j)
    (vl : v*(h d n/mass d n)=p+t)
    (root : ∀ l, w l ≠ 0 → P d (n+1) (x l)+t*P d n (x l)+v*CompactRule.ker d n (x l)=0)
    (s : ℕ) (hs : 5≤ s) (hu : s≤10) :
    mRaw n d w x α p s = mix (1-t) (b d (n+1)+B d n*p-A d n*t) (p*b d n)
      (corr d n (mRaw n d w x α p) s) (mRaw n d w x α p) s := by
  have a := prod hd hn w x α p base hs hu
  have h0 := a 0 (by decide)
  have h1 := a 1 (by decide)
  have h2 := a 2 (by decide)
  have h3 := a 3 (by decide)
  rw [Nat.sub_zero,Nat.sub_zero] at h0
  rw [show n+2-1=n+1 by omega] at h1
  rw [show n+2-2=n by omega] at h2
  rw [show n+2-3=n-1 by omega] at h3
  have e := sum_relation (by omega : 5≤d) w x α vl root (n+s-2)
  unfold mix
  linear_combination e/(p*mass d n) - h0 - (t-1)*h1 - (b d (n+1)+B d n*p-A d n*t)*h2 +
    p*b d n*h3
end
end BandJet

namespace BandJet
open Filter Topology EvenZonal CompactRule BandTop
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500

lemma all_positive (r : Data) (hy : ∀ i, 0≤r.y i) (M : ℕ → ℕ → ℝ)
    (fit : ∀ s, 5≤ s → s≤10 → Fit r.toFrame (fun i => M i s) (target s)) :
    ∀ᶠ i in atTop, ∀ s, 5≤ s → s≤10 → 0<M i s := by
  have ys : ∀ᶠ i in atTop, 0 < r.h i ∧ 0 ≤ r.y i :=
    Eventually.of_forall (fun i => ⟨r.pos i,hy i⟩)
  have pos (s : ℕ) (h : 5≤ s) (u : s≤10) : ∀ᶠ i in atTop, 0<M i s := by
    by_cases a : s≤6
    · apply (fit s h u).positive1 _ _ _ ys <;> interval_cases s <;> decide
    by_cases b : s≤8
    · have e : 0<((target s).a:ℝ) := by
        have : 7≤ s := by omega
        interval_cases s <;> norm_num [target]
      exact (fit s h u).lim.eventually (lt_mem_nhds e)
    have : 9≤ s := by omega
    apply (fit s h u).positive _ _ _ _ ys <;> interval_cases s <;> decide
  filter_upwards [pos 5 (by decide) (by decide),pos 6 (by decide) (by decide),
    pos 7 (by decide) (by decide),pos 8 (by decide) (by decide),
    pos 9 (by decide) (by decide),pos 10 (by decide) (by decide)] with i h5 h6 h7 h8 h9 h10
  intro s lo hi
  interval_cases s <;> assumption

structure Case where
  n : ℕ
  d : ℕ
  hn : 8≤n
  hd : 12≤d
  hb : n^2≤2*d
  p : ℝ
  t : ℝ
  q : ℝ
  v : ℝ
  α : ℝ
  w : Fin (n+1) → ℝ
  x : Fin (n+1) → ℝ
  hp : 0<p ∧ p<A d n
  ht : 0<t ∧ t<1 ∧ t^2 ≤ 64/(n:ℝ)
  q0 : q=A d n*(p+t)-t*p-b d (n+1)
  first : (R d (2*n+4)-2*R d (n+1)-b d (2*n+3)+B d n*p-A d n*t)*p=(1-t)*(q+b d (n+1))
  second : (R d (2*n+4)-2*R d (n+1)-b d (n+1)+B d n*p-A d n*t)*q+b d (n+1)*b d (n+2) =
    (1-t)*(R d (2*n+4)-2*R d (n+1)-b d (n+1)-b d (2*n+3))*p+b d n*p^2
  vl : v*(h d n/mass d n)=p+t
  base : ∀ i≤n, ∀ j≤n, W w x d i j=G d α i j
  last : W w x d n (n+1) = G d α n (n+1) + (v*h d n-t*mass d n)
  root : ∀ l, w l ≠ 0 → P d (n+1) (x l)+t*P d n (x l)+v*CompactRule.ker d n (x l)=0

def Case.y (c : Case) := 2-(c.n:ℝ)^2/c.d
def Case.m (c : Case) (s : ℕ) := mNorm c.n c.d c.w c.x c.α c.p s
def Case.r (c : Case) (s : ℕ) := mRaw c.n c.d c.w c.x c.α c.p s
lemma Case.yn (c : Case) : 0≤c.y := by
  have hd := c.hd
  have dp : 0<(c.d:ℝ) := by exact_mod_cast (by omega : 0<c.d)
  exact sub_nonneg.mpr ((div_le_iff₀ dp).mpr (by exact_mod_cast c.hb))

lemma Case.lo (c : Case) : c.m 1=1 ∧ c.m 2=c.q/c.p ∧ c.m 3=0 ∧ c.m 4=0 := by
  have hd := c.hd
  have hn := c.hn
  have h5 : 5≤c.d := by omega
  obtain ⟨a,b,j,l⟩ := finite_moments h5 (by omega : 4≤c.n) c.w c.x c.α c.vl c.base c.last c.root
    rfl c.q0 c.first c.second
  unfold Case.m mNorm
  rw [a,b,j,l,div_self (mul_pos c.hp.1 (mpos h5 _)).ne',mul_div_mul_right _ _ (mpos h5 _).ne',
    zero_div]
  simp

lemma Case.pos (c : ℕ → Case) (cn : Tendsto (fun i => (c i).n) atTop atTop)
    (cy : Tendsto (fun i => (c i).y) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ s, 5≤ s → s≤10 → 0<(c i).m s := by
  let R : Regime := {
    h := fun i => 1/((c i).n:ℝ)
    y := fun i => (c i).y
    hz := by simpa [Function.comp_def] using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp cn
    yz := cy
    n := fun i => (c i).n
    d := fun i => (c i).d
    spec := fun i => ⟨(c i).hn,(c i).hd,rfl,rfl⟩ }
  let a : Data := {
    toRegime := R
    p := fun i => (c i).p
    t := fun i => (c i).t
    q := fun i => (c i).q
    hp := fun i => (c i).hp
    ht := fun i => ⟨(c i).ht.1,(c i).ht.2.1,(c i).ht.2.2.trans_eq (by change _ = 64*(1/((c i).n:ℝ)); ring)⟩
    q0 := fun i => (c i).q0
    first := fun i => (c i).first
    second := fun i => (c i).second }
  apply all_positive a (fun i => (c i).yn) (fun i => (c i).m)
  apply table a (fun i => (c i).r) _ _ (fun i => (c i).lo)
  · exact fun i _ h _ => raw_eq _ _ _ _ h
  · exact fun i => fold_eq (c i).hd (c i).hn _ _ _ _ _ _ (c i).base (c i).vl (c i).root
  · intro i
    unfold Case.r mRaw
    rw [BandTop.raw,dif_pos rfl,zero_div]

lemma near :
    ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀ c : Case, N≤c.n → c.y≤ε →
      ∀ s : ℕ, 5≤ s → s≤10 → 0<c.m s := by
  by_contra! bad
  have no (i : ℕ) : ∃ c : Case, i≤c.n ∧ c.y≤1/((i:ℝ)+1) ∧
      ∃ s : ℕ, 5≤ s ∧ s≤10 ∧ c.m s≤0 := bad _ (by positivity) i
  choose c hc hy hs using no
  have cn : Tendsto (fun i => (c i).n) atTop atTop :=
    tendsto_atTop_mono hc tendsto_id
  have cy : Tendsto (fun i => (c i).y) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun i => (c i).yn) hy
    simpa only [one_div,Nat.cast_add,Nat.cast_one,Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨i,v⟩ := (Case.pos c cn cy).exists
  obtain ⟨s,l,u,x⟩ := hs i
  exact (v s l u).not_ge x
end
end BandJet

open EvenZonal CompactRule Filter
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem op4252_edge_short_moments :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 12≤d → n^2≤2*d → 2-(n:ℝ)^2/d ≤ ε →
      ∀ (p t q v α : ℝ) (w x : Fin (n+1) → ℝ),
        let D := R d (2*n+4)-2*R d (n+1)
        0<p → p<A d n → 0<t → t<1 → t^2 ≤ 64/(n:ℝ) →
        q=A d n*(p+t)-t*p-b d (n+1) →
        (D-b d (2*n+3)+B d n*p-A d n*t)*p=(1-t)*(q+b d (n+1)) →
        (D-b d (n+1)+B d n*p-A d n*t)*q+b d (n+1)*b d (n+2) =
          (1-t)*(D-b d (n+1)-b d (2*n+3))*p+b d n*p^2 →
        v*(h d n/mass d n)=p+t →
        (∀ i≤n, ∀ j≤n, W w x d i j=G d α i j) →
        W w x d n (n+1)=G d α n (n+1)+(v*h d n-t*mass d n) →
        (∀ i, w i ≠ 0 → P d (n+1) (x i)+t*P d n (x i)+v*CompactRule.ker d n (x i)=0) →
        ∀ s, 5≤ s → s≤10 → 0<μ w x α d (2*n+s) := by
  obtain ⟨ε,hε,N,hn⟩ := BandJet.near
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop N] with n h8 hn'
  intro d hd hb he p t q v α w x D pp pa tp tu ts q0 h1 h2 vl base last root s hs hu
  let c : BandJet.Case :=
    ⟨n,d,h8,hd,hb,p,t,q,v,α,w,x,⟨pp,pa⟩,⟨tp,tu,ts⟩,q0,h1,h2,vl,base,last,root⟩
  have h := (lt_div_iff₀ (mul_pos pp (mpos (by omega : 5≤d) n))).mp (hn c hn' he s hs hu)
  rw [zero_mul] at h
  exact h
