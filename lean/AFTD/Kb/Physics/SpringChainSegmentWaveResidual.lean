import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SpringChainBandEdgeConcentration
import AFTD.Kb.Tcs.C

/-!
# spring_chain_segment_wave_residual

Topic: classical_mechanics   Node: abc17d222913

Provenance: helper lemma. AFTD helper for the construction of a separated reference in OP-3551 on arXiv:2008.01685, Sections III–V.

Consider a tridiagonal matrix A on 0,…,2n with zero diagonal and squared bonds (nB)²−(i−n)(i−n−1). Suppose B≥1, 0≤a≤nB and h²=(nB)²−a². Take H≥1 integral with 8H≤min(n,h), h≤16BH and n≤256H². There are two trial vectors u,v whose combined amplitude √(uᵢ²+vᵢ²) is the squared positive part of 1−((i−n)/(2H))². On |i−n|≤2H the absolute residual for each vector at 2a is at most 2000B per site.
-/

namespace CradleSegment
open Finset
open CradleBand hiding block
noncomputable section

variable {n H : ℕ} {h B a : ℝ} {b : Seq}

structure Patch (n H : ℕ) (B a h : ℝ) : Prop where
  large : 1 ≤ B
  ax : 0 ≤ a
  ay : a ≤ n*B
  eq : h^2 = ((n:ℝ)*B)^2-a^2
  ph : 1 ≤ H
  left : 8*H ≤ n
  right : 8*(H:ℝ) ≤ h
  cover : h ≤ 16*B*H
  enough : (n:ℝ) ≤ 256*(H:ℝ)^2

theorem choose_patch (pb : 1 ≤ B) (pa : 0 ≤ a) (q : a+50000*B ≤ (n:ℝ)*B) :
    ∃ (H : ℕ) (h : ℝ), Patch n H B a h := by
  have pn : 50000 ≤ (n:ℝ) := le_of_mul_le_mul_right (by linarith) (by linarith : 0 < B)
  have ac : a ≤ (n:ℝ)*B := by linarith
  let h := Real.sqrt (((n:ℝ)*B)^2-a^2)
  have e : h^2 = ((n:ℝ)*B)^2-a^2 := Real.sq_sqrt (by nlinarith)
  have hp : 0 ≤ h := Real.sqrt_nonneg _
  have r : h ≤ n*B := by nlinarith
  have u : (n:ℝ) ≤ h^2 := by
    have s : 1 ≤ (n:ℝ)*B-a := by linarith
    have t : (n:ℝ) ≤ (n:ℝ)*B+a := by nlinarith
    nlinarith [mul_le_mul s t (Nat.cast_nonneg _) (by linarith)]
  let m := min (n:ℝ) h
  have pe : 8 ≤ m := le_min (by linarith) (by nlinarith)
  let H := ⌊m/8⌋₊
  have pH : 1 ≤ H := Nat.le_floor (by push_cast;linarith)
  have b : 8*(H:ℝ) ≤ m := by linarith [Nat.floor_le (by positivity : 0 ≤ m/8)]
  have c : m ≤ 16*(H:ℝ) := by
    have z : 1 ≤ (H:ℝ) := by exact_mod_cast pH
    have s : m/8 < (H:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨H,h,pb,pa,ac,e,pH,?_,b.trans (min_le_right _ _),?_,?_⟩
  · exact_mod_cast (b.trans (min_le_left (n:ℝ) h))
  · have t : h ≤ B*m := by
      rcases min_choice (n:ℝ) h with z|z <;> unfold m <;> rw [z] <;> nlinarith
    linarith only [t,mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ B)]
  · have e : (n:ℝ) ≤ m^2 := by
      rcases min_choice (n:ℝ) h with z|z <;> unfold m <;> rw [z] <;> nlinarith
    nlinarith

def speed (n : ℕ) (h : ℝ) (i : ℕ) :=
  Real.sqrt (h^2-((i:ℝ)-n)*((i:ℝ)-n-1))

def Flat (n : ℕ) (B : ℝ) (b : Seq) :=
  ∀ i : ℕ, 0 < i → i ≤ 2*n →
    b i^2 = ((n:ℝ)*B)^2 - ((i:ℝ)-n)*((i:ℝ)-n-1)

theorem edge_info (c : Patch n H B a h) (g : Flat n B b) (i : ℕ)
    (l : n ≤ i+2*H) (r : i ≤ n+2*H+1) :
    b i^2 = a^2 + speed n h i ^2 ∧ h/2 ≤ speed n h i ∧ speed n h i ≤ h := by
  have m := c.left
  have v := c.ph
  have ch := g i (by omega) (by omega)
  have t : 1 ≤ (H:ℝ) := by exact_mod_cast v
  have h1 := c.right
  have hp : 0 < h := by linarith
  have L : (n:ℝ) ≤ i+2*H := by exact_mod_cast l
  have R : (i:ℝ) ≤ n+2*H+1 := by exact_mod_cast r
  have w : 0 ≤ ((i:ℝ)-n)*((i:ℝ)-n-1) := by
    rcases le_or_gt i n with u|u
    · have s : (i:ℝ) ≤ n := by exact_mod_cast u
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have s : (n:ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt u)
      exact mul_nonneg (by linarith) (by linarith)
  have y : ((i:ℝ)-n)*((i:ℝ)-n-1) ≤ 9*(H:ℝ)^2 := by
    nlinarith [sq_nonneg ((i:ℝ)-n-1/2),
      mul_nonneg (show 0 ≤ (i:ℝ)-n+2*H by linarith)
        (show 0 ≤ (n:ℝ)+2*H+1-i by linarith)]
  have hs : 64*(H:ℝ)^2 ≤ h^2 := by nlinarith
  have z : speed n h i ^2 = h^2-((i:ℝ)-n)*((i:ℝ)-n-1) := Real.sq_sqrt (by linarith)
  have p : 0 ≤ speed n h i := Real.sqrt_nonneg _
  exact ⟨by linarith [c.eq],by nlinarith,by nlinarith⟩

theorem shift (c : Patch n H B a h) (g : Flat n B b) (i : ℕ)
    (l : n ≤ i+2*H) (r : i ≤ n+2*H) :
    |speed n h (i+1) - speed n h i| ≤ 1 := by
  obtain ⟨e,p,_⟩ := edge_info c g i l (by omega)
  obtain ⟨f,q,_⟩ := edge_info c g (i+1) (by omega) (by omega)
  have L : (n:ℝ) ≤ i+2*H := by exact_mod_cast l
  have R : (i:ℝ) ≤ n+2*H := by exact_mod_cast r
  have m := c.left
  have v := c.ph
  have u := g i (by omega) (by omega)
  have w := g (i+1) (by omega) (by omega)
  have t : 1 ≤ (H:ℝ) := by exact_mod_cast v
  have s := c.right
  push_cast at w
  have pos : 0 < speed n h (i+1) + speed n h i := by linarith
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ pos <;> linarith

def win (n H i : ℕ) := shape H ((i:ℝ)-n)

theorem slow (c : Patch n H B a h) (i : ℕ) (l : n ≤ i+2*H) (r : i ≤ n+2*H) :
    |win n H (i+1) - win n H (i-1)| ≤ 4/H := by
  have m := c.left
  have v := c.ph
  have L : (n:ℝ) ≤ i+2*H := by exact_mod_cast l
  have R : (i:ℝ) ≤ n+2*H := by exact_mod_cast r
  have p : 0 < (H:ℝ) := by exact_mod_cast v
  let s := fun x : ℝ => max 0 (4*(H:ℝ)^2-x^2)
  have z (x) : s x ≤ 4*(H:ℝ)^2 := max_le (by positivity) (by linarith [sq_nonneg x])
  let x := (i:ℝ)-n+1
  let y := (i:ℝ)-n-1
  have b : |s x-s y| ≤ 8*H := by
    have d : |(4*(H:ℝ)^2-x^2)-(4*(H:ℝ)^2-y^2)| ≤ 8*(H:ℝ) := by
      unfold x y;rw [abs_le];constructor <;> linarith
    unfold s
    rw [max_comm (0:ℝ),max_comm (0:ℝ)]
    exact (abs_max_sub_max_le_abs _ _ _).trans d
  have z' : |s x+s y| ≤ 8*(H:ℝ)^2 := by
    rw [abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))]
    linarith [z x,z y]
  have t := mul_le_mul b z' (abs_nonneg _) (by positivity)
  unfold win shape
  rw [Nat.cast_sub (show 1 ≤ i by omega)]
  push_cast
  rw [show (i:ℝ)+1-n=x by unfold x;ring,show (i:ℝ)-1-n=y by unfold y;ring,
    div_pow,div_pow,←sub_div,sq_sub_sq,abs_div,abs_of_pos (by positivity : 0 < (4*(H:ℝ)^2)^2)]
  rw [mul_comm |s x-s y|,←abs_mul] at t
  field_simp
  unfold s at t
  linarith only [t]
end
end CradleSegment

namespace CradleSegment
open Finset
noncomputable section
variable {n H : ℕ} {h B a : ℝ} {b : Seq}

def step (t s a : ℝ) (p : ℝ × ℝ) :=
  if t^2=a^2+s^2 ∧ 0 < s then ((a*p.1-s*p.2)/t,(s*p.1+a*p.2)/t) else p

theorem rotation {t s a : ℝ} (e : t^2=a^2+s^2) (p : 0 < s) (z : ℝ × ℝ) :
    t*(step t s a z).1 = a*z.1-s*z.2 ∧ t*(step t s a z).2 = s*z.1+a*z.2 ∧
    t*z.1=a*(step t s a z).1+s*(step t s a z).2 ∧
    t*z.2= -s*(step t s a z).1+a*(step t s a z).2 := by
  have tn : t≠0 := by nlinarith [sq_nonneg a]
  rw [step,if_pos ⟨e,p⟩]
  dsimp
  refine ⟨by field_simp,by field_simp,?_,?_⟩ <;> field_simp <;> rw [e] <;> ring

theorem make_wave (c : Patch n H B a h) (g : Flat n B b) :
    ∃ u v : Seq, (∀ i, u i^2+v i^2=1) ∧ ∀ i : ℕ, n ≤ i+2*H → i ≤ n+2*H →
      b i*u (i-1) = a*u i+speed n h i*v i ∧
      b i*v (i-1) = -speed n h i*u i+a*v i ∧
      b (i+1)*u (i+1) = a*u i-speed n h (i+1)*v i ∧
      b (i+1)*v (i+1) = speed n h (i+1)*u i+a*v i := by
  let w : ℕ → ℝ × ℝ := Nat.rec (motive:=fun _ => ℝ × ℝ) (1,0)
    (fun j => step (b (j+1)) (speed n h (j+1)) a)
  have eq (i) : w (i+1) = step (b (i+1)) (speed n h (i+1)) a (w i) := rfl
  refine ⟨fun i => (w i).1,fun i => (w i).2,?_,?_⟩
  · intro i
    induction i with
    | zero => change (1:ℝ)^2+0^2=1;norm_num
    | succ i ih =>
      dsimp only at ih ⊢
      rw [eq]
      unfold step;split
      · next t =>
        obtain ⟨e,p⟩ := t
        have tn : b (i+1) ≠ 0 := by nlinarith [sq_nonneg a]
        dsimp;field_simp
        linear_combination (a^2+speed n h (i+1)^2)*ih - e
      · exact ih
  intro i l r
  have m := c.left
  have v := c.ph
  have p : 0 < h/2 := by
    have t : 1 ≤ (H:ℝ) := by exact_mod_cast v
    linarith [c.right]
  obtain ⟨e,p1,_⟩ := edge_info c g i l (by omega)
  obtain ⟨f,p2,_⟩ := edge_info c g (i+1) (by omega) (by omega)
  have a1 := rotation e (p.trans_le p1) (w (i-1))
  have a2 := rotation f (p.trans_le p2) (w i)
  have t := eq (i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at t
  rw [←t] at a1
  exact ⟨a1.2.2.1,a1.2.2.2,a2.1,a2.2.1⟩

def packet (n H : ℕ) (u : Seq) : Seq := fun i => win n H i * u i
def diff (b : Seq) (a : ℝ) (u : Seq) (i : ℕ) := act b u i - 2*a*u i

theorem local_bound (c : Patch n H B a h) (g : Flat n B b)
    (i : ℕ) (l : n ≤ i+2*H) (r : i ≤ n+2*H) {u : Seq} {v : ℝ}
    (p : |u i| ≤ 1) (q : |v| ≤ 1)
    (L : b i*u (i-1)=a*u i+speed n h i*v)
    (R : b (i+1)*u (i+1)=a*u i-speed n h (i+1)*v) :
    |diff b a (packet n H u) i| ≤ 2000*B := by
  have ph := c.ph
  have left := c.left
  have pp : 0 < (H:ℝ) := by exact_mod_cast ph
  have f : |win n H (i-1)+win n H (i+1)-2*win n H i| ≤ 4/(H:ℝ)^2 := by
    have e := CradleBand.smooth H ph ((i:ℤ)-n)
    push_cast at e
    unfold win
    rw [Nat.cast_sub (by omega : 1 ≤ i)]
    push_cast
    rw [show (i:ℝ)-1-n=i-n-1 by ring,show (i:ℝ)+1-n=i-n+1 by ring]
    exact e
  have fp : |a*u i| ≤ n*B := by
    rw [abs_mul,abs_of_nonneg c.ax]
    exact (mul_le_of_le_one_right c.ax p).trans c.ay
  have bp := c.large
  have pbb : 0 < B := by linarith
  have ab : |a*u i*(win n H (i-1)+win n H (i+1)-2*win n H i)| ≤ 1024*B := by
    rw [abs_mul]
    apply (mul_le_mul fp f (abs_nonneg _) (by positivity)).trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right c.enough (by linarith : 0 ≤ B)]
  have ss : |speed n h i*v| ≤ 16*B*H := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ speed n h i from Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) q).trans
      ((edge_info c g i l (by omega)).2.2.trans c.cover)
  have sb : |speed n h i*v*(win n H (i+1)-win n H (i-1))| ≤ 64*B := by
    rw [abs_mul]
    apply (mul_le_mul ss (slow c i l r) (abs_nonneg _) (by positivity)).trans
    field_simp
    <;> linarith
  have wb : |(speed n h (i+1)-speed n h i)*v*win n H (i+1)| ≤ 1 := by
    rw [abs_mul,abs_mul]
    apply mul_le_one₀ (mul_le_one₀ (shift c g i l r) (abs_nonneg _) q) (abs_nonneg _)
    unfold win
    rw [abs_of_nonneg (CradleBand.shape_unit pp _).1]
    exact (CradleBand.shape_unit pp _).2
  have z : diff b a (packet n H u) i =
      a*u i*(win n H (i-1)+win n H (i+1)-2*win n H i) -
      speed n h i*v*(win n H (i+1)-win n H (i-1)) -
      (speed n h (i+1)-speed n h i)*v*win n H (i+1) := by
    unfold diff act packet
    linear_combination win n H (i-1)*L + win n H (i+1)*R
  rw [z,abs_le]
  obtain ⟨a1,a2⟩ := abs_le.mp ab
  obtain ⟨s1,s2⟩ := abs_le.mp sb
  obtain ⟨w1,w2⟩ := abs_le.mp wb
  constructor <;> linarith
end
end CradleSegment

theorem spring_chain_segment_wave_residual {n H : ℕ} {h B a : ℝ} {b : ℕ → ℝ}
    (c : CradleSegment.Patch n H B a h) (g : CradleSegment.Flat n B b) :
    ∃ u v : ℕ → ℝ, (∀ i, u i^2+v i^2=CradleSegment.win n H i^2) ∧
      ∀ i, n ≤ i+2*H → i ≤ n+2*H →
        |CradleSegment.diff b a u i| ≤ 2000*B ∧ |CradleSegment.diff b a v i| ≤ 2000*B := by
  obtain ⟨u,v,p,q⟩ := CradleSegment.make_wave c g
  refine ⟨CradleSegment.packet n H u,CradleSegment.packet n H v,?_,?_⟩
  · intro i
    unfold CradleSegment.packet
    linear_combination (CradleSegment.win n H i)^2*p i
  intro i l r
  obtain ⟨L,M,R,T⟩ := q i l r
  have pu : |u i| ≤ 1 := abs_le.mpr ⟨by nlinarith [p i,sq_nonneg (v i)],by nlinarith [p i,sq_nonneg (v i)]⟩
  have pv : |v i| ≤ 1 := abs_le.mpr ⟨by nlinarith [p i,sq_nonneg (u i)],by nlinarith [p i,sq_nonneg (u i)]⟩
  refine ⟨CradleSegment.local_bound c g i l r pu pv L R,
    CradleSegment.local_bound c g i l r pv (v:=-u i) (by simpa using pu) ?_ ?_⟩
  · linarith
  · linarith
