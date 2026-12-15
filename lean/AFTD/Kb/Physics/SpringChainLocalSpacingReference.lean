import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum
import AFTD.Kb.Physics.SpringChainSpacedReference
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainQuadraticGapUpper
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.V

/-!
# spring_chain_local_spacing_reference

Topic: classical_mechanics   Node: 7db12b0e8f50

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For 4 ≤ B ≤ n and s>0 the symmetric free reference chain with contrast at most 1+2/B² and successive frequency gaps between 2s and 200000Bs can have all frequencies uᵢ≤2nsB, all kᵢ≤(1+2/B²)(nsB)²mⱼ, and every separation |uⱼ−uᵢ| for j≠i satisfying 32n²|uⱼ−uᵢ|²≥4(nsB)²−uᵢ². This last estimate improves the minimum spacing away from the upper edge.
-/

namespace CradleEdge
open CradleSegment Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {B x y : ℝ} {b u v : Seq}

def amplitude (b u : Seq) (x : ℝ) (i : ℕ) :=
    b i^2*(u (i-1)^2+u i^2) - b i*x*u (i-1)*u i

theorem next_amp (eu : mode (2*n) b x u) (i : ℕ) (hi : i ≤ 2*n) :
    amplitude b u x (i+1) - amplitude b u x i = (b (i+1)^2 - b i^2)*u i^2 := by
  have e := eu.2 i hi
  unfold act at e
  unfold amplitude
  rw [Nat.add_sub_cancel]
  linear_combination (b (i+1)*u (i+1)-b i*u (i-1))*e

theorem amp_bound (pn : 1 ≤ n) (c : Chain (2*n) b) (g : Flat n B b) (eu : mode (2*n) b x u)
    (j : ℕ) (hj : j ≤ 2*n) :
    (4*((n:ℝ)*B)^2-x^2-20*(n:ℝ)^2)*u j^2 ≤ 4*((n:ℝ)*B)^2 := by
  obtain ⟨i,hi,maxi⟩ := exists_max_image (range (2*n+1)) (fun i => u i^2) ⟨0,by simp⟩
  have il : i ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp hi)
  have h (k : ℕ) (pk : 1 ≤ k) (hk : k ≤ 2*n) :
      amplitude b u x k ≤ ((n:ℝ)*B)^2 + 2*n*k*u i^2 := by
    induction k with
    | zero => omega
    | succ k ih =>
      have e := next_amp eu k (by omega)
      rcases Nat.eq_zero_or_pos k with z|p
      · subst k
        have a : amplitude b u x 0 = 0 := by simp [amplitude,c.z]
        rw [a,c.z,eu.1,g 1 (by omega) hk] at e
        push_cast at e ⊢
        have np : (1:ℝ) ≤ n := by exact_mod_cast pn
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (u i))]
      specialize ih p (by omega)
      have t : b (k+1)^2-b k^2 ≤ 2*(n:ℝ) := by
        rw [g _ (by omega) hk,g _ p (by omega)]
        push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
      have m := mul_le_mul t (maxi k (mem_range.mpr (by omega))) (sq_nonneg _)
        (show 0 ≤ 2*(n:ℝ) by positivity)
      push_cast
      linarith only [ih,e,m]
  let H := 4*((n:ℝ)*B)^2-x^2-20*(n:ℝ)^2
  by_cases hp : 0 ≤ H
  · refine (mul_le_mul_of_nonneg_left (maxi j (mem_range.mpr (by omega))) hp).trans ?_
    unfold H
    rcases Nat.eq_zero_or_pos i with hz|hz
    · rw [hz,eu.1]; nlinarith
    have a := h i hz il
    have t : (i:ℝ) ≤ 2*n := by exact_mod_cast il
    have s : ((n:ℝ)*B)^2 - (n:ℝ)^2 ≤ b i^2 := by
      rw [g _ hz il]
      have it : (1:ℝ) ≤ i := by exact_mod_cast hz
      nlinarith [mul_nonneg (sub_nonneg.mpr it) (sub_nonneg.mpr t)]
    unfold amplitude at a
    linarith only [a,sq_nonneg (2*b i*u (i-1)-x*u i),
      mul_le_mul_of_nonneg_right s (sq_nonneg (u i)),
      mul_le_mul_of_nonneg_right t (show 0 ≤ (n:ℝ)*u i^2 by positivity)]
  exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hp).le (sq_nonneg _)).trans (by positivity)

theorem local_gap (pn : 1 ≤ n) (pb : 4 ≤ B) (bn : B ≤ n)
    (c : Chain (2*n) b) (g : Flat n B b) (eu : mode (2*n) b x u) (ev : mode (2*n) b y v)
    (px : 0 ≤ x) (lt : x < y) (sq : strict (2*n) b x y) :
    4*((n:ℝ)*B)^2-x^2 ≤ 32*(n:ℝ)^2*(y-x)^2 := by
  let D := ((n:ℝ)*B)^2
  let C := D-(n:ℝ)*((n:ℝ)-1)
  let H := 4*D-y^2-20*(n:ℝ)^2
  have np : (1:ℝ) ≤ n := by exact_mod_cast pn
  have dp : 0 < D := by unfold D;positivity
  have dl : D ≤ 2*(C-2*n) := by
    have t : 4*(n:ℝ) ≤ n*B := by nlinarith
    unfold C D;nlinarith [pow_le_pow_left₀ (by positivity) t 2]
  have init : b 1^2=C := by rw [g 1 (by omega) (by omega)];unfold C D;push_cast;ring
  have last : b (2*n)^2=C := by rw [g _ (by omega) le_rfl];unfold C D;push_cast;ring
  have law (i : ℕ) (p : 0 < i) (l : i < 2*n) :
      b (i+1)^2-b i^2 = ((2*n:ℕ):ℝ)-2*i := by
    rw [g _ (by omega) l,g _ p l.le];push_cast;ring
  have h := telesc c.z eu ev law init (2*n) (by omega) le_rfl
  have a : S u v (2*n+1)=0 := by
    have d := wr c.z eu ev (2*n+1) le_rfl
    unfold CradleSegment.W at d
    rw [c.e,zero_mul] at d
    exact (mul_eq_zero.mp d.symm).resolve_left (sub_pos.mpr lt).ne'
  rw [sn] at a
  have j : J b u v (2*n)=0 := by simp [J,c.e]
  rw [j,last] at h
  push_cast at h
  have r := positive_sum c.z eu ev lt sq (2*n) (by omega) le_rfl
  let Z := ∑ i ∈ range (2*n), S u v (i+1)
  have zp : 0 < Z :=
    sum_pos (fun i hi => positive_sum c.z eu ev lt sq _ (by omega) (mem_range.mp hi))
      ⟨0,mem_range.mpr (by omega)⟩
  have t : D ≤ (y-x)^2*Z := by
    unfold Z at *
    linarith only [h,dl,zp,congrArg (fun v : ℝ => 2*C*v) a,
      mul_nonneg (show 0 ≤ C-2*n by linarith) r.le]
  have gap := CradleSegment.lower pn (by linarith) c g eu ev lt sq
  have h1 : H ≤ 16*(n:ℝ)^2*(y-x)^2 := by
    rcases le_or_gt H 0 with hn|hn
    · exact hn.trans (by positivity)
    have s (i : ℕ) (hi : i < 2*n) : H*S u v (i+1) ≤ 2*n*(4*D) := by
      unfold S; rw [mul_sum]
      calc
        _ ≤ ∑ _k ∈ range (i+1), 4*D := by
          refine sum_le_sum fun l hl => ?_
          have le : l ≤ 2*n := by have := mem_range.mp hl;omega
          have p := amp_bound pn c g eu l le
          have q := amp_bound pn c g ev l le
          have m := mul_nonneg hn.le (sq_nonneg (u l-v l))
          unfold H D at *
          linarith only [p,q,m,mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ px lt.le 2) (sq_nonneg (u l))]
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ 2*n from hi)) (by positivity)
    have y1 : H*Z ≤ 16*(n:ℝ)^2*D := by
      unfold Z;rw [mul_sum]
      refine (sum_le_sum (s:=range (2*n)) (fun i hi => s i (mem_range.mp hi))).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul];push_cast;exact le_of_eq (by ring)
    apply le_of_mul_le_mul_right _ dp
    linarith only [mul_le_mul_of_nonneg_left t hn.le,
      mul_le_mul_of_nonneg_left y1 (sq_nonneg (y-x))]
  have m := CradleSegment.upper (by linarith) c g ev
  have y1 : y+x ≤ 4*(n:ℝ)^2 := by nlinarith
  have y2 : 2*(n:ℝ)^2*(y-x) ≤ (n:ℝ)^2*(y-x)^2 := by
    apply le_trans (le_of_eq (show 2*(n:ℝ)^2*(y-x)=(n:ℝ)^2*(2*(y-x)) by ring))
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  unfold H D at h1
  linarith only [h1,y2,mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (y-x)),mul_le_mul_of_nonneg_right y1 (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_left (show 4 ≤ (y-x)^2 by nlinarith) (sq_nonneg (n:ℝ))]
end
end CradleEdge

theorem CradleEdge.spectrum {n : ℕ} {B : ℝ} {b : ℕ → ℝ}
    (pn : 1 ≤ n) (p4 : 4 ≤ B) (bn : B ≤ n) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) :
    ∃ u : Fin (n+1) → ℝ, u 0=0 ∧ (∀ j, ∃ w, CradleSegment.mode (2*n) b (u j) w) ∧
      ∀ i : Fin n, 2 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 200000*B ∧
        4*((n:ℝ)*B)^2-u i.castSucc^2 ≤ 32*(n:ℝ)^2*(u i.succ-u i.castSucc)^2 := by
  have pb : 2 ≤ B := by linarith
  classical
  obtain ⟨V,f⟩ := spring_chain_segment_forms c
  let s := Finset.univ.image V.L
  have h : s.card = 2*n+1 := by
    rw [show s = Finset.univ.image V.L from rfl,
      Finset.card_image_of_injective _ (CradleSegment.simple c V)]
    simp [CradleSegment.Idx]
  let L := s.orderEmbOfFin h
  have mem (i) : ∃ j, V.L j = L i := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem h i)
    exact ⟨j,e⟩
  have ref : (fun i : Fin (2*n+1) => -L i.rev) = L := by
    refine Finset.orderEmbOfFin_unique h ?_ ?_
    · intro i
      obtain ⟨j,t⟩ := mem i.rev
      obtain ⟨k,a⟩ := CradleSegment.reflected c V j
      rw [t] at a
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,a⟩
    exact fun i j lt => neg_lt_neg (L.strictMono (Fin.rev_lt_rev.mpr lt))
  let u := fun i : Fin (n+1) => L (CradleSegment.mid i)
  have e (i) : ∃ w, CradleSegment.mode (2*n) b (u i) w := by
    obtain ⟨j,t⟩ := mem (CradleSegment.mid i)
    unfold u;rw [←t];exact CradleSegment.normalize c V j
  have z : u 0=0 := by
    have t := congrFun ref (CradleSegment.mid (0 : Fin (n+1)))
    have a : (CradleSegment.mid (0 : Fin (n+1))).rev = CradleSegment.mid (0 : Fin (n+1)) := by
      ext; simp [CradleSegment.mid,Fin.val_rev];omega
    change -L (CradleSegment.mid (0 : Fin (n+1))).rev = u 0 at t
    rw [a] at t
    change -u 0 = u 0 at t
    linarith
  refine ⟨u,z,e,?_⟩
  intro i
  have p : 0 ≤ u i.castSucc := by
    rw [←z];apply L.monotone; apply Fin.le_def.mpr; simp [CradleSegment.mid]
  have l : u i.castSucc < u i.succ := by
    apply L.strictMono;apply Fin.lt_def.mpr;simp [CradleSegment.mid]
  have a (j) : 0 ≤ (V.L j-u i.castSucc)*(V.L j-u i.succ) := by
    have r : V.L j ∈ Set.range L := by
      rw [show Set.range L = _ from s.range_orderEmbOfFin h]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    obtain ⟨k,t⟩ := r
    rw [←t]
    rcases le_or_gt k (CradleSegment.mid i.castSucc) with o|o
    · have v : L k ≤ u i.castSucc := L.monotone o
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have w : CradleSegment.mid i.succ ≤ k := by
        change n+i.val+1 ≤ k.val
        change n+i.val < k.val at o
        exact o
      have v : u i.succ ≤ L k := L.monotone w
      exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨q,t⟩ := f _ _ a
  obtain ⟨v,x⟩ := e i.castSucc
  obtain ⟨w,y⟩ := e i.succ
  exact ⟨CradleSegment.lower pn pb c g x y l t,
    spring_chain_quadratic_gap_upper (by linarith) p (CradleSegment.upper (by linarith) c g y) g q,
    CradleEdge.local_gap pn p4 bn c g x y p l t⟩

theorem spring_chain_local_spacing_reference {n : ℕ} {B s : ℝ} (pn : 1 ≤ n) (p4 : 4 ≤ B) (bn : B ≤ n) (ps : 0 < s) :
    ∃ (u m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      Nonempty (CradleCuts.Spectral (fun i => u i^2) m k) ∧
      u 0=0 ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      (∀ i : Fin n, 2*s ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 200000*B*s) ∧
      spring_chain_contrast m k ≤ 1+2/B^2 ∧
      (∀ i j, k i ≤ (1+2/B^2)*((n:ℝ)*s*B)^2*m j) ∧
      (∀ i, u i ≤ 2*n*s*B) ∧
      (∀ i j, i ≠ j → 4*((n:ℝ)*s*B)^2-u i^2 ≤ 32*(n:ℝ)^2*(u j-u i)^2) := by
  have pb : 2 ≤ B := by linarith
  obtain ⟨b,c,g⟩ := CradleSegment.generate pn pb
  obtain ⟨v,z,w,r⟩ := CradleEdge.spectrum pn p4 bn c g
  obtain ⟨d,f,t⟩ := spring_chain_quadratic_segment_ratios pn pb ps c g
  let u := fun i => s*v i
  let m := fun i : Fin (n+1) => d i.val^2
  let k := fun i : Fin n => (s*CradleSegment.edge b d i.val)^2
  have mm (i) : m i.rev = m i := by
    unfold m;rw [show i.rev.val = n-i.val by simp [Fin.val_rev],f.rev _ (by omega)]
  have km (i) : k i.rev = k i := by
    unfold k;rw [Fin.val_rev,show n-(i.val+1)=n-1-i.val by omega,CradleSegment.rev_edge c g f _ i.isLt]
  have g0 : u 0=0 := by simp [u,z]
  have a (i : Fin n) : 2*s ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 200000*B*s := by
    obtain ⟨l,h,_⟩ := r i
    unfold u
    rw [←mul_sub,mul_comm 2,mul_comm (200000*B)]
    exact ⟨mul_le_mul_of_nonneg_left l ps.le,mul_le_mul_of_nonneg_left h ps.le⟩
  have mono : StrictMono u := by
    rw [Fin.strictMono_iff_lt_succ];intro i;linarith [(a i).1]
  have p (i) : 0 ≤ u i := g0 ▸ mono.monotone (Fin.zero_le _)
  have h : StrictMono (fun i => u i^2) := fun i j l => (sq_lt_sq₀ (p i) (p j)).mpr (mono l)
  have spec : Nonempty (CradleCuts.Spectral (fun i => u i^2) m k) := by
    refine CradleCuts.makeSpectral (by simp [g0]) h.injective ?_ ?_ mm km ?_
    · intro i;exact pow_pos (f.pos _ (by omega)) _
    · intro i
      have y := c.p (2*i.val+1) (by omega) (by omega)
      exact pow_pos (mul_pos ps (mul_pos (f.pos i.val i.isLt.le) y)) _
    intro j
    obtain ⟨u',e⟩ := w j
    exact CradleSegment.convert_mode c f e s
  refine ⟨u,m,k,spec,g0,mm,km,a,t,?_,?_,?_⟩
  · intro i j
    obtain ⟨V⟩ := spec
    have h : spring_chain_contrast m k ≤ 1+2/B^2 := t
    rw [spring_chain_contrast_le_iff m k V.hm V.hk] at h
    have le : b (2*i.val+1)^2 ≤ ((n:ℝ)*B)^2 := by
      rw [g _ (by omega) (by omega)]
      by_cases ij : 2*i.val+1 ≤ n
      · have l : ((2*i.val+1:ℕ):ℝ) ≤ n := by exact_mod_cast ij
        exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      have l : (n:ℝ)+1 ≤ ((2*i.val+1:ℕ):ℝ) := by exact_mod_cast (show n+1 ≤ 2*i.val+1 by omega)
      exact sub_le_self _ (mul_nonneg (by linarith) (by linarith))
    calc
      k i ≤ ((n:ℝ)*s*B)^2*m i.castSucc := by
        unfold k m CradleSegment.edge
        rw [Fin.val_castSucc]
        linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg (s*d i.val))]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (h.1 i.castSucc j) (sq_nonneg ((n:ℝ)*s*B))]
  · intro i
    obtain ⟨w',e⟩ := w i
    unfold u
    linarith only [mul_le_mul_of_nonneg_left (CradleSegment.upper (by linarith) c g e) ps.le]
  have dir (i j : Fin (n+1)) (ij : i < j) :
      4*((n:ℝ)*s*B)^2-u i^2 ≤ 32*(n:ℝ)^2*(u j-u i)^2 := by
    obtain ⟨l,rfl⟩ : ∃ l : Fin n, i=l.castSucc := ⟨⟨i.val,by omega⟩,rfl⟩
    have f : u l.succ ≤ u j := mono.monotone (show l.val+1 ≤ j.val from ij)
    have g : 4*((n:ℝ)*s*B)^2-u l.castSucc^2 ≤ 32*(n:ℝ)^2*(u l.succ-u l.castSucc)^2 := by
      unfold u
      linarith only [mul_le_mul_of_nonneg_left (r l).2.2 (sq_nonneg s)]
    exact g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [(a l).1])
      (sub_le_sub f le_rfl) 2) (by positivity))
  intro i j ij
  rcases lt_or_gt_of_ne ij with l|l
  · exact dir i j l
  linarith only [dir j i l,pow_le_pow_left₀ (p j) (mono l).le 2]
