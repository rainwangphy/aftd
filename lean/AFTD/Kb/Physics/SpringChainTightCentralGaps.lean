import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainFullQuadraticTaper
import AFTD.Kb.Physics.SpringChainFullQuadraticGrid
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum

/-!
# spring_chain_tight_central_gaps

Topic: classical_mechanics   Node: d1525aa62582

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. For each gap take the nearest full eigenvalue to its midpoint. The quadratic cutoff with h=(n+1)² vanishes at both omitted neighbors, so the residual inside is exactly the restricted full residual. The squared tail loss is at most h²/1000 times the original energy. Apply the gap quadratic form and the lower gap identity.

For integers 10000≤n≤L with 1000L≤1001n there is a tridiagonal system on 0 through 2n with positive inner bonds, zero exterior bonds and inner squares L(L+1)−(i−n)(i−n−1). It has n+1 eigenmodes normalized at site zero, with eigenvalues starting at zero and successive gaps between 2 and 11/2 inclusive.
-/

open Finset CradleSegment
set_option maxHeartbeats 3200000
set_option maxRecDepth 3000
namespace CradleInterior
noncomputable section
variable {n L : ℕ} {g b u w : Seq} {x z h : ℝ}

lemma nearest (lo : 0 ≤ z) (hi : z ≤ 2*(L:ℝ)+1) : ∃ j : ℕ, j ≤ L ∧ |2*(j:ℝ)-z| ≤ 1 := by
  let r := (z+1)/2
  have p : 0 ≤ r := by unfold r;linarith
  by_cases h : ⌊r⌋₊ ≤ L
  · refine ⟨_,h,abs_le.mpr ?_⟩
    have l := Nat.floor_le p
    have u := Nat.lt_floor_add_one r
    unfold r at *
    constructor <;> linarith
  have e : (L:ℝ)+1 ≤ (⌊r⌋₊:ℝ) := by exact_mod_cast (show L+1 ≤ ⌊r⌋₊ by omega)
  have y := e.trans (Nat.floor_le p)
  unfold r at y
  exact ⟨_,le_rfl,abs_le.mpr (by constructor <;> linarith)⟩

lemma restrict (l : n ≤ L) (c : Chain (2*L) g) (d : Chain (2*n) b)
    (same : ∀ i, 0 < i → i ≤ 2*n → b i=g (i+(L-n)))
    (u : Seq) (i : ℕ) (hi : i ≤ 2*n) :
    let w := fun j : ℕ => (((n:ℝ)+1)^2-((j:ℝ)-L)^2)*u j
    act b (fun j => w (j+(L-n))) i = act g w (i+(L-n)) := by
  intro w
  have e : ((L-n:ℕ):ℝ)=(L:ℝ)-n := Nat.cast_sub l
  unfold act
  dsimp only
  congr 1
  · by_cases f : i=0
    · rw [f,d.z,zero_mul,zero_add]
      by_cases a : L=n
      · rw [a,Nat.sub_self,c.z,zero_mul]
      have z : w (L-n-1)=0 := by
        unfold w
        rw [Nat.cast_sub (by omega),e,Nat.cast_one];ring
      rw [z,mul_zero]
    rw [same _ (by omega) hi,show i-1+(L-n)=i+(L-n)-1 by omega]
  rw [show i+1+(L-n)=i+(L-n)+1 by omega]
  by_cases f : i=2*n
  · rw [f,d.e,zero_mul]
    have z : w (2*n+(L-n)+1)=0 := by
      unfold w
      rw [Nat.cast_add,Nat.cast_add,e];push_cast;ring
    rw [z,mul_zero]
  rw [same _ (by omega) (by omega),show i+1+(L-n)=i+(L-n)+1 by omega]

lemma tail (l : n ≤ L) (hL : 1000*L ≤ 1001*n) (u : Seq) :
    let h := ((n:ℝ)+1)^2
    let w := fun j : ℕ => (h-((j:ℝ)-L)^2)*u j
    let I := (range (2*n+1)).image (fun j => j+(L-n))
    (∑ j ∈ range (2*L+1), w j^2) ≤ (∑ j ∈ I, w j^2) +
      h^2/1000 * (∑ i ∈ range (2*L+1), u i^2) := by
  intro h w I
  have sub : I ⊆ range (2*L+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    omega
  rw [←sum_sdiff (f:=fun i => w i^2) sub]
  have loss : (∑ i ∈ range (2*L+1) \ I, w i^2) ≤ h^2/1000 * (∑ i ∈ range (2*L+1), u i^2) := by
    rw [mul_sum]
    refine le_trans (b:=(∑ j ∈ range (2*L+1) \ I, h^2/1000 * u j^2)) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => by positivity))
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    rw [mem_range] at a
    have outside : i+n+1 ≤ L ∨ L+n+1 ≤ i := by
      by_contra! r
      apply b
      exact mem_image.mpr ⟨i-(L-n),mem_range.mpr (by omega),by omega⟩
    have g : (n:ℝ)+1 ≤ |(i:ℝ)-L| := by
      rcases outside with r|r
      · have : (i:ℝ)+n+1 ≤ L := by exact_mod_cast r
        exact (show (n:ℝ)+1 ≤ -((i:ℝ)-L) by linarith).trans (neg_le_abs _)
      have : (L:ℝ)+n+1 ≤ i := by exact_mod_cast r
      exact (show (n:ℝ)+1 ≤ (i:ℝ)-L by linarith).trans (le_abs_self _)
    have e : |(i:ℝ)-L| ≤ L := by
      have : (i:ℝ) ≤ 2*L := by exact_mod_cast (show i ≤ 2*L by omega)
      rw [abs_le];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
    have m : |(i:ℝ)-L| ≤ 1001/1000*((n:ℝ)+1) := by
      have : 1000*(L:ℝ) ≤ 1001*n := by exact_mod_cast hL
      linarith
    have lo := pow_le_pow_left₀ (by positivity) g 2
    have up := pow_le_pow_left₀ (abs_nonneg _) m 2
    rw [sq_abs] at lo up
    have p : 0 ≤ h := by unfold h;positivity
    have ub : |h-((i:ℝ)-L)^2| ≤ h/100 := by
      unfold h at *
      rw [abs_le];constructor <;> linarith
    have z := pow_le_pow_left₀ (abs_nonneg _) ub 2
    rw [sq_abs] at z
    unfold w
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith only [z,sq_nonneg h]) (sq_nonneg _)
  linarith

lemma cover (big : 10000 ≤ n) (l : n ≤ L) (hL : 1000*L ≤ 1001*n)
    (c : Chain (2*L) g) (d : Chain (2*n) b)
    (law : ∀ i : ℕ, i ≤ 2*L+1 → g i^2=(i:ℝ)*(2*L+1-i))
    (same : ∀ i, 0 < i → i ≤ 2*n → b i=g (i+(L-n)))
    (e : mode (2*L) g x u) (sx : |x| ≤ 2*L) (st : |x-z| ≤ 1) :
    ∃ v : Seq, (∑ i ∈ range (2*n+1), (act b v i-z*v i)^2) <
      (11/4)^2*(∑ i ∈ range (2*n+1), v i^2) := by
  let h := ((n:ℝ)+1)^2
  let w := fun j : ℕ => (h-((j:ℝ)-L)^2)*u j
  let I := (range (2*n+1)).image (fun j => j+(L-n))
  have p : (10000:ℝ) ≤ n := by exact_mod_cast big
  have r : (1000:ℝ)*L ≤ 1001*n := by exact_mod_cast hL
  have t : (L:ℝ)+1 ≤ 1001/1000*((n:ℝ)+1) := by linarith
  have ph : 10000 ≤ h := by unfold h;nlinarith
  have cap : (L:ℝ)*(L+1) ≤ 101*h/100 := by
    unfold h
    nlinarith only [pow_le_pow_left₀ (by positivity) t 2, sq_nonneg ((n:ℝ)+1), Nat.cast_nonneg (α:=ℝ) L]
  have ub : |x| ≤ h/100 := by unfold h;nlinarith
  have test := spring_chain_full_quadratic_taper c.z c.e law e ph cap ub st
  have pos : 0 < h^2*(∑ i ∈ range (2*L+1), u i^2) :=
    mul_pos (by linarith [show 0<h by linarith,one_le_pow₀ (show 1≤h by linarith) (n:=2)])
      (sum_pos' (fun i _ => sq_nonneg _) ⟨0,mem_range.mpr (by omega),by rw [e.1];norm_num⟩)
  have sub : I ⊆ range (2*L+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢;omega
  have incl : (∑ j ∈ I, (act g w j-z*w j)^2) ≤ ∑ j ∈ range (2*L+1), (act g w j-z*w j)^2 :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  have del := tail l hL u
  have bound : (∑ j ∈ I, (act g w j-z*w j)^2) < (11/4)^2*(∑ j ∈ I, w j^2) := by
    dsimp only at test del
    unfold w I h at *
    linarith only [incl,del,pos,test,sum_nonneg (s:=(range (2*n+1)).image
      (fun j => j+(L-n))) (fun j _ => sq_nonneg ((((n:ℝ)+1)^2-((j:ℝ)-L)^2)*u j))]
  refine ⟨fun j => w (j+(L-n)),?_⟩
  have inj : Set.InjOn (fun j => j+(L-n)) ↑(range (2*n+1)) := by
    intro i _ j _ e
    exact Nat.add_right_cancel e
  unfold I at bound
  rw [sum_image inj,sum_image inj] at bound
  refine lt_of_eq_of_lt (sum_congr rfl ?_) bound
  intro i hi
  rw [show act b (fun j => w (j+(L-n))) i = act g w (i+(L-n)) from
    restrict l c d same u i (by rw [mem_range] at hi;omega)]
end
end CradleInterior

theorem spring_chain_tight_central_gaps {n L : ℕ} (big : 10000 ≤ n) (l : n ≤ L)
    (hL : 1000*L ≤ 1001*n) :
    ∃ b : ℕ → ℝ, CradleSegment.Chain (2*n) b ∧
      (∀ i : ℕ, 0 < i → i ≤ 2*n →
        b i^2=(L:ℝ)*(L+1)-((i:ℝ)-n)*((i:ℝ)-n-1)) ∧
      ∃ u : Fin (n+1) → ℝ, u 0=0 ∧ (∀ j, ∃ w, CradleSegment.mode (2*n) b (u j) w) ∧
        ∀ i : Fin n, 2 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 11/2 := by
  obtain ⟨g,c,law,modes⟩ := spring_chain_full_quadratic_grid L (by omega)
  let b := fun i => if 0 < i ∧ i ≤ 2*n then g (i+(L-n)) else 0
  have same (i) (p : 0 < i) (q : i ≤ 2*n) : b i=g (i+(L-n)) := if_pos ⟨p,q⟩
  have d : Chain (2*n) b := by
    refine ⟨by simp [b],by simp [b],?_⟩
    intro i p q;rw [same _ p q]; exact c.p _ (by omega) (by omega)
  have raw (i) (p : 0 < i) (q : i ≤ 2*n) :
      b i^2=(L:ℝ)*(L+1)-((i:ℝ)-n)*((i:ℝ)-n-1) := by
    rw [same i p q,law _ (by omega),Nat.cast_add,Nat.cast_sub l]
    ring
  obtain ⟨u,z,m,t⟩ := CradleInterior.sorted d
  refine ⟨b,d,raw,u,z,m,fun i => ?_⟩
  obtain ⟨p,lt,formpos,s⟩ := t i
  obtain ⟨v,x⟩ := m i.castSucc
  obtain ⟨w,y⟩ := m i.succ
  have ln : (n:ℝ) ≤ L := by exact_mod_cast l
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have sq : (n:ℝ)^2 ≤ (L:ℝ)^2 := pow_le_pow_left₀ np.le ln 2
  constructor
  · refine spring_chain_quadratic_gap_lower (C:=(L:ℝ)*(L+1)-n*((n:ℝ)-1))
      (by omega) d.z d.e ?_ ?_ ?_ ?_ x y lt s
    · push_cast;linarith
    · intro k pk hk
      rw [raw (k+1) (by omega) (by omega),raw k pk hk.le]
      push_cast;ring
    · rw [raw 1 (by omega) (by omega)]
      push_cast;ring
    rw [raw (2*n) (by omega) le_rfl]
    push_cast;ring
  let B := Real.sqrt ((L:ℝ)*(L+1))/n
  have hi : 1 ≤ B := by
    unfold B
    rw [le_div_iff₀ np,one_mul,Real.le_sqrt np.le (by positivity)]
    linarith
  have flat : Flat n B b := by
    intro j pj qj
    unfold B
    rw [raw _ pj qj,mul_div_cancel₀ _ np.ne',Real.sq_sqrt (by positivity)]
  have top := CradleSegment.upper hi d flat y
  have ul : u i.succ ≤ 2*L+1 := by
    unfold B at top
    rw [mul_assoc,mul_div_cancel₀ _ np.ne'] at top
    have sy := Real.sq_sqrt (by positivity : 0 ≤ (L:ℝ)*(L+1))
    nlinarith
  let a := (u i.castSucc+u i.succ)/2
  obtain ⟨j,jl,small⟩ := CradleInterior.nearest (L:=L) (z:=a)
    (by unfold a;linarith) (by unfold a;linarith)
  obtain ⟨r,mr⟩ := modes j jl
  have j2 : |2*(j:ℝ)| ≤ 2*L := by rw [abs_of_nonneg (by positivity)];gcongr
  obtain ⟨f,bound⟩ := CradleInterior.cover big l hL c d law same mr j2 small
  have test := formpos f
  have e : form (2*n) b (u i.castSucc) (u i.succ) f =
      (∑ k ∈ range (2*n+1), (act b f k-a*f k)^2) -
        ((u i.succ-u i.castSucc)/2)^2*(∑ k ∈ range (2*n+1), f k^2) := by
    unfold form
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold a;ring
  rw [e] at test
  by_contra! huge
  have h : (11/4:ℝ)^2 ≤ ((u i.succ-u i.castSucc)/2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  linarith only [test,bound,mul_le_mul_of_nonneg_right h
    (sum_nonneg (s:=range (2*n+1)) (fun k _ => sq_nonneg (f k)))]
