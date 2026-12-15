import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# spring_chain_quadratic_segment_ratios

Topic: classical_mechanics   Node: d6f37d993661

Provenance: helper lemma. AFTD helper for the construction of a separated reference in OP-3551 on arXiv:2008.01685, Sections III–V.

For n≥1, B≥2 and s>0, use the positive tridiagonal bonds bᵢ²=(nB)²−(i−n)(i−n−1) for 1≤i≤2n. There is a positive symmetric sequence d on 0,…,n with dᵢ b_{2i+1}=d_{i+1} b_{2i+2}. For masses dᵢ² and springs (s dᵢ b_{2i+1})² the contrast is at most 1+2/B².
-/

namespace CradleSegment
open Finset
noncomputable section

variable {n : ℕ} {b d : Seq} {B : ℝ}

structure Profile (n : ℕ) (b d : Seq) : Prop where
  pos : ∀ i, i ≤ n → 0 < d i
  rev : ∀ i, i ≤ n → d (n-i) = d i
  adj : ∀ i, i < n → d i*b (2*i+1) = d (i+1)*b (2*i+2)

theorem mirror (c : Chain (2*n) b) (g : Flat n B b) {i j : ℕ} (p : 0 < i) (q : 0 < j)
    (e : i+j=2*n+1) : b i=b j := by
  have k : (i:ℝ)+j=2*n+1 := by exact_mod_cast e
  have v : b i^2=b j^2 := by
    rw [g i p (by omega),g j q (by omega),show (i:ℝ)=2*n+1-j by linarith]
    ring
  exact (sq_eq_sq₀ (c.p _ p (by omega)).le (c.p _ q (by omega)).le).mp v

theorem create (c : Chain (2*n) b) (g : Flat n B b) : ∃ d, Profile n b d := by
  let w : Seq := Nat.rec (motive:=fun _ => ℝ) 1 (fun i t => t*b (2*i+1)/b (2*i+2))
  have e (i) : w (i+1) = w i*b (2*i+1)/b (2*i+2) := rfl
  have p (i) (l : i ≤ n) : 0 < w i := by
    induction i with
    | zero => exact one_pos
    | succ i ih =>
      rw [e];exact div_pos (mul_pos (ih (by omega)) (c.p _ (by omega) (by omega)))
        (c.p _ (by omega) (by omega))
  have f (i) (l : i < n) : w i*b (2*i+1)=w (i+1)*b (2*i+2) := by
    rw [e,div_mul_cancel₀ _ (c.p _ (by omega) (by omega)).ne']
  refine ⟨fun i => w i+w (n-i),fun i l => add_pos (p _ l) (p _ (by omega)),?_,?_⟩
  · intro i l;rw [Nat.sub_sub_self l,add_comm]
  intro i l
  have a := f (n-(i+1)) (by omega)
  rw [show n-(i+1)+1=n-i by omega,mirror c g (j:=2*i+2) (by omega) (by omega) (by omega),
    mirror c g (i:=2*(n-(i+1))+2) (j:=2*i+1) (by omega) (by omega) (by omega)] at a
  rw [add_mul,add_mul,f i l,a]

def edge (b d : Seq) (i : ℕ) := d i*b (2*i+1)

theorem rev_edge (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    (i) (l : i < n) : edge b d (n-1-i) = edge b d i := by
  unfold edge
  rw [f.adj i l,show n-1-i=n-(i+1) by omega,f.rev (i+1) l,
    mirror c g (j:=2*i+2) (by omega) (by omega) (by omega)]

theorem rise (pn : 1 ≤ n) (c : Chain (2*n) b) (g : Flat n B b) (i : ℕ)
    (p : 1 ≤ i) (q : i ≤ n) : b i ≤ b (i+1) := by
  apply le_of_sq_le_sq _ (c.p _ (by omega) (by omega)).le
  rw [g i p (by omega),g (i+1) (by omega) (by omega)]
  push_cast
  linarith [show (i:ℝ) ≤ n by exact_mod_cast q]

theorem left (pn : 1 ≤ n) (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    (i : ℕ) (l : 2*i ≤ n) : d i ≤ d 0 ∧ d 0*b 1 ≤ edge b d i := by
  induction i with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have d' := f.adj i (by omega)
    have p := (f.pos i (by omega)).le
    have r := (f.pos (i+1) (by omega)).le
    have z := rise pn c g (2*i+1) (by omega) (by omega)
    have t := rise pn c g (2*i+2) (by omega) (by omega)
    constructor
    · apply le_trans _ u
      apply le_of_mul_le_mul_right _ (c.p (2*i+2) (by omega) (by omega))
      rw [←d'];exact mul_le_mul_of_nonneg_left z p
    · apply v.trans
      unfold edge
      rw [d',show 2*(i+1)+1=2*i+2+1 by omega]
      exact mul_le_mul_of_nonneg_left t r

theorem ratios (pn : 1 ≤ n) (pb : 2 ≤ B) (c : Chain (2*n) b) (g : Flat n B b)
    (f : Profile n b d) (s : ℝ) (ps : 0 < s) :
    spring_chain_contrast (n:=n) (fun i => (d i.val)^2)
      (fun i => (s*edge b d i.val)^2) ≤ 1+2/B^2 := by
  let A := (n:ℝ)*B
  let C := b 1
  have P := c.p 1 (by omega) (by omega)
  have pn' : 1 ≤ (n:ℝ) := by exact_mod_cast pn
  have pB : 0 < B := by linarith
  have pa : 0 < A := mul_pos (by linarith) pB
  have pc : 0 < C := P
  have h : A^2 ≤ (1+2/B^2)*C^2 := by
    have r : C^2=A^2-((n:ℝ)-1)*n := by
      unfold A C;rw [g _ (by omega) (by omega)];push_cast;ring
    rw [r];unfold A
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ B^2-4 by nlinarith) (sq_nonneg (n:ℝ)),
      mul_nonneg (sq_nonneg B) (Nat.cast_nonneg n),sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  have top (i : ℕ) (l : i < n) : b (2*i+1) ≤ A := by
    apply le_of_sq_le_sq _ pa.le
    rw [g _ (by omega) (by omega)]
    rcases le_or_gt (2*i+1) n with y|y
    · have z : ((2*i+1:ℕ):ℝ) ≤ n := by exact_mod_cast y
      exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    · have z : (n:ℝ)+1 ≤ ((2*i+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_of_lt y)
      exact sub_le_self _ (mul_nonneg (by linarith) (by linarith))
  have m (i) (l : i ≤ n) : d i ≤ d 0 ∧ d 0*C ≤ d i*A := by
    have r (j) (q : 2*j ≤ n) : d j ≤ d 0 ∧ d 0*C ≤ d j*A := by
      obtain ⟨a,v⟩ := left pn c g f j q
      exact ⟨a,v.trans (mul_le_mul_of_nonneg_left (top j (by omega)) (f.pos _ (by omega)).le)⟩
    rcases le_or_gt (2*i) n with v|v
    · exact r _ v
    simpa only [f.rev i l] using r (n-i) (by omega)
  have k (i) (l : i < n) : d 0*C ≤ edge b d i ∧ edge b d i ≤ d 0*A := by
    constructor
    · rcases le_or_gt (2*i) n with v|v
      · exact (left pn c g f i v).2
      rw [←rev_edge c g f i l]
      exact (left pn c g f _ (by omega)).2
    exact mul_le_mul (m i l.le).1 (top i l) (c.p _ (by omega) (by omega)).le (f.pos _ (by omega)).le
  have ep (i : Fin n) : 0 < edge b d i.val :=
    mul_pos (f.pos _ i.isLt.le) (c.p _ (by omega) (by omega))
  have mp (i : Fin (n+1)) : 0 < d i.val := f.pos _ (by omega)
  rw [spring_chain_contrast_le_iff _ _ (fun i => pow_pos (mp i) 2)
    (fun i => pow_pos (mul_pos ps (ep i)) 2)]
  have r : 0 ≤ 1+2/B^2 := by positivity
  constructor
  · intro i j
    apply le_of_mul_le_mul_right _ (pow_pos pc 2)
    have t := (mul_le_mul_of_nonneg_right (m i.val (by omega)).1 pc.le).trans (m j.val (by omega)).2
    have w := pow_le_pow_left₀ (mul_pos (mp i) pc).le t 2
    linarith only [w,mul_le_mul_of_nonneg_left h (sq_nonneg (d j.val))]
  · intro i j
    have z := f.pos 0 (by omega)
    have u := pow_le_pow_left₀ (mul_pos ps (ep i)).le (mul_le_mul_of_nonneg_left (k i.val i.isLt).2 ps.le) 2
    have v := pow_le_pow_left₀ (mul_pos ps (mul_pos z pc)).le
      (mul_le_mul_of_nonneg_left (k j.val j.isLt).1 ps.le) 2
    linarith only [u,mul_le_mul_of_nonneg_left v r,
      mul_le_mul_of_nonneg_left h (sq_nonneg (s*d 0))]
end
end CradleSegment

theorem spring_chain_quadratic_segment_ratios {n : ℕ} {b : ℕ → ℝ} {B s : ℝ} (pn : 1 ≤ n)
    (pb : 2 ≤ B) (ps : 0 < s) (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b) :
    ∃ d : ℕ → ℝ, CradleSegment.Profile n b d ∧
      spring_chain_contrast (n:=n) (fun i => d i.val^2)
        (fun i => (s*CradleSegment.edge b d i.val)^2) ≤ 1+2/B^2 := by
  obtain ⟨d,f⟩ := CradleSegment.create c g
  exact ⟨d,f,CradleSegment.ratios pn pb c g f s ps⟩
