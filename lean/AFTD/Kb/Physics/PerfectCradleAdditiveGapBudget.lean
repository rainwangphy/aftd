import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainUpperBandDiscrepancyStability
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainLocalSpacingReference
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.PerfectCradleLogarithmicGapBudget
import AFTD.Kb.Physics.PerfectCradleLinearGapBudget
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSpacedReference
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.PerfectCradleExponentialGapBudget
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# perfect_cradle_additive_gap_budget

Topic: classical_mechanics   Node: db5d0459d91a

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For all natural n,D,Q,H with n≥1, Q≥1, D odd, 10²⁶(Q²+H+1)≤D and 8(n+1)(nD)²≤2ᴴ, there exist n+1 positive masses and n positive springs forming a free reflection-symmetric chain with successive frequency gaps positive odd integers at most D and spring_chain_contrast at most 1+1/Q².
-/

namespace CradleSharp
open Finset CradleCuts CradleScale
noncomputable section
set_option maxHeartbeats 3000000
variable {n D H : ℕ} {s B G t : ℝ} {f p u v : Vec n}
theorem reference {n : ℕ} {B s : ℝ} (pn : 1 ≤ n) (p16 : 16 ≤ B) (bn : B ≤ n) (ps : 0 < s) :
    ∃ (u m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      ∃ V : CradleCuts.Spectral (fun i => u i^2) m k,
      u 0=0 ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      (∀ i : Fin n, 2*s ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 200000*B*s) ∧
      spring_chain_contrast m k ≤ 1+2/B^2 ∧
      (∀ j, u j^2 ≤ ((n:ℝ)*s*B)^2 → ∀ i, n*V.p j*m i*(V.v i j)^2 ≤ 64) ∧
      (∀ j, u j^2 ≤ ((n:ℝ)*s*B)^2 → ∀ i : Fin n,
        n*V.p j*u j^2*(CradleScale.F V i j)^2 ≤ 64*k i) ∧
      (∀ i j, k i ≤ (1+2/B^2)*((n:ℝ)*s*B)^2*m j) ∧
      (∀ i, u i ≤ 2*n*s*B) ∧
      (∀ i j, i ≠ j → 4*((n:ℝ)*s*B)^2-u i^2 ≤ 32*(n:ℝ)^2*(u j-u i)^2) := by
  have p4 : 4 ≤ B := by linarith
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
  obtain ⟨V⟩ := spec
  have sv (j) (hj : j ≠ 0) := spring_chain_quadratic_low_mode_delocalization pn p16 ps c g f V
    j (by rw [←show u 0^2 = 0 by simp [g0]];exact h (Fin.pos_of_ne_zero hj))
  refine ⟨u,m,k,V,g0,mm,km,a,t,?_,?_,?_,?_,?_⟩
  · intro j l i
    by_cases hj : j=0
    · subst j
      have r : spring_chain_contrast m k ≤ 1+2/B^2 := t
      have b2 : 1+2/B^2 ≤ 2 := by
        have q : 2/B^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith
        linarith
      have r' := r.trans b2
      rw [spring_chain_contrast_le_iff m k V.hm V.hk] at r'
      have S : ((n:ℝ)+1)*m i ≤ 2*∑ j, m j := by
        have g := sum_le_sum (s:=univ) (fun j _ => r'.1 i j)
        rw [mul_sum]
        simpa [nsmul_eq_mul] using g
      have T : (∑ j, m j)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
      rw [V.dc,one_pow,mul_one]
      linarith only [mul_le_mul_of_nonneg_right S (V.pp 0).le,T,mul_pos (V.hm i) (V.pp 0)]
    exact (sv j hj l).1 i
  · intro j l i
    by_cases hj : j=0
    · subst j
      simp only [g0,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
      exact mul_nonneg (by norm_num) (V.hk i).le
    exact (sv j hj l).2 i
  · intro i j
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

def paste (f v p : Vec n) (G : ℝ) (i) :=
  if f i ≤ 3*((n:ℝ)*100*G)/5 then v i else p i

theorem near (a : CradleLowPick.Near f v) (b : CradleLowPick.Near f p) :
    CradleLowPick.Near f (paste f v p G) := by
  intro i;unfold paste;split
  · exact a i
  exact b i

theorem pasted (vf : ∀ i, 3*((n:ℝ)*100*G)/5 < f i → v i=f i) :
    paste f v f G = v := by
  funext i;unfold paste;split
  · rfl
  rename_i h;exact (vf i (not_le.mp h)).symm

theorem restrict_high (mf : StrictMono f) (a : smallSums u p) (v : Vec n) (G : ℝ) :
    smallSums (paste f v u G) (paste f v p G) := by
  intro S c
  let T := S.filter fun i => ¬f i ≤ 3*((n:ℝ)*100*G)/5
  have iv : interval T := by
    intro i hi k hk j l r
    obtain ⟨z,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨c i z k (mem_filter.mp hk).1 j l r,
      fun h => t ((mf.monotone l).trans h)⟩
  have e : (∑ j ∈ S, (paste f v p G j-paste f v u G j))=∑ j ∈ T, (p j-u j) := by
    unfold T;rw [sum_filter]
    exact sum_congr rfl fun j _ => by unfold paste;split_ifs <;> simp
  rw [e];exact a T iv

theorem above (hn : 1 ≤ n) (pg : 38400 ≤ G)
    (a : CradleLowPick.Near f u) (b : CradleLowPick.Near f p) (v : Vec n) (i)
    (ne : paste f v u G i ≠ paste f v p G i) :
    ((n:ℝ)*100*G)/2 ≤ paste f v u G i ∧ ((n:ℝ)*100*G)/2 ≤ paste f v p G i := by
  have h : ¬ f i ≤ 3*((n:ℝ)*100*G)/5 := by
    intro h;apply ne;simp [paste,h]
  have g : G ≤ (n:ℝ)*G := le_mul_of_one_le_left (by linarith) (by exact_mod_cast hn)
  unfold paste
  rw [if_neg h,if_neg h]
  constructor <;> linarith only [h,g,pg,(abs_le.mp (a i)).1,(abs_le.mp (b i)).1]

theorem rounded (v0 : v 0=0) (p0 : p 0=0)
    (coset : ∀ i, i≠0 → f i ≤ 3*((n:ℝ)*100*G)/5 → ∃ r : ℤ, v i=p i+2*(r:ℝ))
    (old : ∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ p i.succ-p i.castSucc=r)
    (lo : ∀ i j, i < j → s ≤ paste f v p G j-paste f v p G i) (ps : 0 < s)
    (gap : ∀ i : Fin n, f i.succ-f i.castSucc ≤ (D:ℝ)-8)
    (ne : CradleLowPick.Near f (paste f v p G)) (i : Fin n) :
    ∃ r : ℕ, Odd r ∧ r ≤ D ∧ paste f v p G i.succ-paste f v p G i.castSucc = r := by
  let w := paste f v p G
  have h (j) : ∃ z : ℤ, w j=p j+2*(z:ℝ) := by
    by_cases e : j=0
    · exact ⟨0,by simp [w,paste,e,v0,p0]⟩
    unfold w paste;split
    · exact coset j e ‹_›
    exact ⟨0,by simp⟩
  obtain ⟨a,ha⟩ := h i.succ
  obtain ⟨b,hb⟩ := h i.castSucc
  obtain ⟨r,⟨l,rl⟩,_,hr⟩ := old i
  let q := (l:ℤ)+a-b
  have eq : w i.succ-w i.castSucc=2*(q:ℝ)+1 := by
    rw [rl] at hr;push_cast at hr
    unfold q;push_cast
    linarith only [ha,hb,hr]
  have low : 0 < w i.succ-w i.castSucc := ps.trans_le (lo _ _ Fin.castSucc_lt_succ)
  have q0 : 0 ≤ q := by
    by_contra! t
    have f : (q:ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
    linarith only [eq,low,f]
  have cp : w i.succ-w i.castSucc=((2*q.toNat+1:ℕ):ℝ) := by
    rw [eq]
    have e : (q.toNat:ℝ)=(q:ℝ) := by exact_mod_cast Int.toNat_of_nonneg q0
    push_cast;rw [e]
  refine ⟨2*q.toNat+1,⟨q.toNat,rfl⟩,?_,cp⟩
  have top : w i.succ-w i.castSucc ≤ D := by
    change paste f v p G i.succ-paste f v p G i.castSucc ≤ D
    linarith only [gap i,(abs_le.mp (ne i.succ)).2,(abs_le.mp (ne i.castSucc)).1]
  exact_mod_cast (cp.symm.trans_le top)

def first (G : ℝ) (H : ℕ) :=
  (Real.exp (3*(384/G)+2*(10^14/G)+256*((H:ℝ)+1)*(384/G)^2))^6

def rad (s B : ℝ) :=
  7*(8192/(s*B))+48*(32768/s^2)+96*(8192/(s*B))^2

def last (s B : ℝ) := (1+2*rad s B)^2

theorem synthesis {L : ℕ} (hn : 1 ≤ n) (odd : Odd D) (ps : 6400 ≤ s)
    (pb : 16 ≤ B) (bn : B ≤ n) (pg : 38400 ≤ G) (ge : 100*G=s*B)
    (both : 200000*B*s ≤ (D:ℝ)-8)
    (pt : 0<t) (ut : t≤1) (box : ((n:ℝ)*D)^2 ≤ t*2^H)
    (small : t*(((n:ℝ)+1)*2) ≤ 1)
    (lo : n+1 ≤ 2^L) (hi : 2^L ≤ 2*(n+1)) (lg : 1000*((L:ℝ)+1) ≤ G)
    (short : rad s B ≤ 1/2)
    (lim : last s B*(last s B*(first G H*(1+2/B^2))) ≤ 1+64/B^2) :
    ∃ (m : Vec n) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+64/B^2 := by
  have sp : 0 < s := by linarith
  have bp : 0 < B := by linarith
  have eq : (n:ℝ)*100*G=(n:ℝ)*s*B := by linarith only [congrArg (fun q => (n:ℝ)*q) ge]
  let R := 1+2/B^2
  let S := first G H*R
  let U := last s B*S
  have pr : 0 < R := by unfold R;positivity
  have ur : R ≤ 2 := by
    have z : 2/B^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith only [pb]
    unfold R;linarith
  have at1 : 1 ≤ last s B := one_le_pow₀ (le_add_of_nonneg_right (by unfold rad;positivity))
  have pt1 := zero_lt_one.trans_le at1
  have pS : 0 < S := by unfold S first;positivity
  have pU : 0 < U := mul_pos pt1 pS
  have uU : U ≤ 1+64/B^2 := (le_mul_of_one_le_left pU.le at1).trans lim
  have uS : S ≤ 1+64/B^2 := (le_mul_of_one_le_left pS.le at1).trans uU
  obtain ⟨f,m,k,V,h0,mm,km,g,old,du,dv,cr,ub,gs⟩ := reference hn pb bn sp
  have g' (i : Fin n) : 2*s ≤ f i.succ-f i.castSucc ∧ f i.succ-f i.castSucc ≤ 2*10^7*G :=
    ⟨(g i).1,by linarith only [(g i).2,ge]⟩
  have g'' (i j) (ne : i≠j) : 4*((n:ℝ)*100*G)^2-f i^2 ≤ 32*(n:ℝ)^2*(f j-f i)^2 := by
    rw [eq];exact gs i j ne
  let h : CradleLowPick.Ref f s G := ⟨hn,ps,pg,h0,g',g''⟩
  have b (i : Fin n) : s+4 ≤ f i.succ-f i.castSucc ∧ f i.succ-f i.castSucc ≤ (D:ℝ)-4 :=
    ⟨by linarith only [(g i).1,ps],by linarith only [(g i).2,both]⟩
  have ps' : 3200 ≤ s := by linarith only [ps]
  obtain ⟨p,y,p0,y0,gaps,fy,yp,s1,s2,pf,yf⟩ := CradleScale.paired_round h0 odd ps' b
  obtain ⟨_,bf⟩ := CradleScale.box h0 ps' (CradleScale.separated (v:=f) ps' b (by simp))
  have d1 : ∀ j, f j^2 ≤ ((n:ℝ)*100*G)^2 → ∀ i, n*V.p j*m i*(V.v i j)^2 ≤ 64 := by
    rw [eq];exact du
  have d2 : ∀ j, f j^2 ≤ ((n:ℝ)*100*G)^2 → ∀ i : Fin n,
      n*V.p j*f j^2*(F V i j)^2 ≤ 64*k i := by rw [eq];exact dv
  obtain ⟨v,M,K,⟨W⟩,v0,nv,mm',km',ident,coset,ov,cv⟩ :=
    spring_chain_low_band_rounding hn V p ps pg h0 g' g'' lo hi lg pt ut
      (fun i => (bf i).trans box) small mm km pr.le ur old (by rw [eq];exact cr) d1 d2
  rw [eq] at cv
  let a := paste f v y G
  let w := paste f v p G
  have h1 : CradleLowPick.Near f p := fun i => (pf i).trans (by norm_num)
  have h2 : CradleLowPick.Near f y := fun i => (yf i).trans (by norm_num)
  have h3 : CradleLowPick.Near f a := near nv h2
  have h4 : CradleLowPick.Near f w := near nv h1
  have a0 : a 0=0 := by unfold a paste;split <;> assumption
  have w0 : w 0=0 := by unfold w paste;split <;> assumption
  have mf := CradleLowPick.mono h (CradleLowPick.self f)
  have sm1 : smallSums v a := by
    have r := restrict_high mf s1 v G
    rw [pasted ident] at r;exact r
  have sm2 : smallSums a w := restrict_high mf s2 v G
  have va (i) (q : (-1:ℝ)^i.val=1) : v i=a i := by
    have e := congrFun (pasted ident) i
    exact e.symm.trans (by simp only [a,paste,fy i q])
  have aw (i) (q : (-1:ℝ)^i.val = -1) : a i=w i := by simp only [a,w,paste,yp i q]
  have far1 (i) (ne : v i≠a i) :
      (n:ℝ)*s*B/2 ≤ v i ∧ (n:ℝ)*s*B/2 ≤ a i := by
    have t := above hn pg (CradleLowPick.self f) h2 v i
    rw [pasted ident,eq] at t
    exact t ne
  have far2 (i) (ne : a i≠w i) :
      (n:ℝ)*s*B/2 ≤ a i ∧ (n:ℝ)*s*B/2 ≤ w i := by
    rw [←eq];exact above hn pg h2 h1 v i ne
  obtain ⟨m1,k1,⟨X⟩,m1r,k1r,_⟩ := CradleLowPick.realize a0 (CradleLowPick.mono h h3)
  have firststep : spring_chain_contrast m1 k1 ≤ U ∧ ∀ i j, k1 i ≤ U*((n:ℝ)*s*B)^2*m1 j :=
    spring_chain_upper_band_discrepancy_stability hn W X v0 a0 ps pb bn nv h3 ub gs
      (CradleLowPick.separated h nv) (CradleLowPick.separated h h3) mm' m1r km' k1r
      (by norm_num : (1:ℝ)^2=1) va far1 sm1 pS.le uS ov cv short
  obtain ⟨m2,k2,⟨Y⟩,m2r,k2r,det⟩ := CradleLowPick.realize w0 (CradleLowPick.mono h h4)
  have laststep : spring_chain_contrast m2 k2 ≤ last s B*U :=
    (spring_chain_upper_band_discrepancy_stability hn X Y a0 w0 ps pb bn h3 h4 ub gs
      (CradleLowPick.separated h h3) (CradleLowPick.separated h h4) m1r m2r k1r k2r
      (by norm_num : (-1:ℝ)^2=1) aw far2 sm2 pU.le uU firststep.1 firststep.2 short).1
  exact ⟨m2,k2,⟨Y.hm,Y.hk,m2r,k2r,w,w0,det,rounded v0 p0 coset gaps
    (CradleLowPick.separated h h4) sp (fun i => (g i).2.trans both) h4⟩,laststep.trans lim⟩

theorem budget (pb : 16 ≤ B) (pg : 10^16*B^2 ≤ G)
    (lg : (H:ℝ)+1 ≤ G) (ge : 100*G=s*B) :
    rad s B ≤ 1/2 ∧ last s B*(last s B*(first G H*(1+2/B^2))) ≤ 1+64/B^2 := by
  have bp : 0 < B := by linarith
  have b1 : 1 ≤ B^2 := one_le_pow₀ (by linarith)
  have gp : 0 < G := by linarith only [b1,pg]
  have bs : B ≤ s := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [pg,ge,b1]
  have sp := bp.trans_le bs
  let y := 1/B^2
  have yp : 0 < y := by unfold y;positivity
  have yu : y ≤ 1 := by unfold y;rw [div_le_iff₀ (by positivity)];linarith only [b1]
  have ry : 0 ≤ rad s B := by unfold rad;positivity
  have rs : rad s B ≤ y/100 := by
    have e : 8192/(s*B) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith only [pg,ge,b1]
    have e' : (8192/(s*B))^2 ≤ 8192/(s*B) := by nlinarith only [e,show 0 ≤ 8192/(s*B) by positivity]
    have a : 32768/s^2 ≤ 32768/(s*B) := by
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos sp bp)
        (by linarith only [mul_le_mul_of_nonneg_left bs sp.le])
    refine le_trans (b:=10^7/(s*B)) ?_ ?_
    · unfold rad
      linarith only [a,e',show 0 ≤ 1/(s*B) by positivity,
        show 8192/(s*B)=8192*(1/(s*B)) by ring,show 32768/(s*B)=32768*(1/(s*B)) by ring,
        show 10^7/(s*B)=10^7*(1/(s*B)) by ring]
    unfold y;field_simp
    apply le_of_mul_le_mul_right _ bp
    linarith only [pg,ge,b1]
  have high : last s B*last s B ≤ 1+y/4 := by
    unfold last
    rw [←pow_add]
    exact CradleSegment.grow (by positivity) yp.le yu (by push_cast;linarith only [rs,yp])
  let c := 3*(384/G)+2*(10^14/G)+256*((H:ℝ)+1)*(384/G)^2
  have pc : 0 ≤ c := by unfold c;positivity
  have small : 6*c ≤ y/2 := by
    have q : 256*((H:ℝ)+1)*(384/G)^2 ≤ 256*G*(384/G)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [lg]) (sq_nonneg _)
    have d : c ≤ 3*10^14/G := by
      unfold c
      refine (add_le_add le_rfl q).trans ?_
      field_simp;norm_num
    refine (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ)≤6)).trans ?_
    unfold y;field_simp
    linarith only [pg,b1]
  have low : first G H ≤ 1+y := by
    change Real.exp c ^ 6 ≤ _
    rw [←Real.exp_nat_mul,Nat.cast_ofNat]
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith only [small,yu])).trans ?_
    rw [div_le_iff₀ (by linarith only [small,yu])]
    linarith only [small,mul_le_mul_of_nonneg_right small yp.le,mul_le_mul_of_nonneg_left yu yp.le]
  have pf : 0 < first G H := by unfold first;positivity
  have comp : last s B*last s B*first G H ≤ 1+2*y := by
    refine (mul_le_mul high low pf.le (by positivity)).trans ?_
    nlinarith only [yp,yu]
  refine ⟨by linarith only [rs,yu],?_⟩
  rw [←mul_assoc,←mul_assoc]
  rw [show 2/B^2=2*y by unfold y;ring,show 64/B^2=64*y by unfold y;ring]
  refine (mul_le_mul_of_nonneg_right comp (by positivity : 0 ≤ 1+2*y)).trans ?_
  nlinarith only [yp,yu]

end
end CradleSharp

set_option maxHeartbeats 3000000

theorem perfect_cradle_additive_gap_budget {n D Q H : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ Q)
    (odd : Odd D) (large : 10^26 * (Q^2+H+1) ≤ D) (room : 8*(n+1)*(n*D)^2 ≤ 2^H) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+1/(Q:ℝ)^2 := by
  let B := 16*(Q:ℝ)
  let G := 10^16*(B^2+H+1)
  let s := 100*G/B
  let t := 1/(8*((n:ℝ)+1))
  have y : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have pB : 16 ≤ B := by unfold B;linarith
  have bp : 0 < B := by linarith
  have b1 : 1 ≤ B^2 := one_le_pow₀ (by linarith)
  have pg : 10^16*B^2 ≤ G := by unfold G;linarith only [Nat.cast_nonneg (α:=ℝ) H]
  have ge : 100*G = s*B := (div_mul_cancel₀ _ bp.ne').symm
  have g : 38400 ≤ G := by linarith only [b1,pg]
  have ps : 6400 ≤ s := by
    unfold s; rw [le_div_iff₀ bp]
    nlinarith only [pg,pB]
  have pt : 0 < t := by unfold t;positivity
  have ut : t ≤ 1 := by
    unfold t;rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have bl : 8*((n:ℝ)+1)*((n:ℝ)*D)^2 ≤ 2^H := by exact_mod_cast room
  have b : ((n:ℝ)*D)^2 ≤ t*2^H := by unfold t;field_simp;linarith only [bl]
  have big : 10^26*((Q:ℝ)^2+H+1) ≤ D := by exact_mod_cast large
  have big' : 10^26*(Q:ℝ)^2 ≤ D := by
    linarith only [big,Nat.cast_nonneg (α:=ℝ) H]
  have dp : 0 < (D:ℝ) := by nlinarith only [big',y]
  by_cases bn : B ≤ n
  · let L := Nat.clog 2 (n+1)
    have lo : n+1 ≤ 2^L := Nat.le_pow_clog (by decide) _
    have hi : 2^L ≤ 2*(n+1) := by
      have d : 0 < L := Nat.clog_pos (by decide) (by omega)
      have v : 2^(L-1) < n+1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      conv_lhs => rw [show L=L-1+1 by omega,pow_succ]
      omega
    have lh : (L:ℝ) ≤ H := by
      have d' : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by rintro rfl;norm_num at dp)
      have p : 1 ≤ (n*D)^2 := Nat.one_le_pow _ _ (Nat.mul_pos hn d')
      have l : n+1 ≤ 2^H := le_trans (le_trans (by omega : n+1 ≤ 8*(n+1))
        (Nat.le_mul_of_pos_right _ p)) room
      exact_mod_cast (show L ≤ H from Nat.clog_le_of_le_pow l)
    have lg : 1000*((L:ℝ)+1) ≤ G := by
      unfold G;linarith only [lh,b1,Nat.cast_nonneg (α:=ℝ) H]
    have both : 200000*B*s ≤ (D:ℝ)-8 := by
      unfold G B at ge
      linarith only [ge,big,one_le_pow₀ y (n:=2),Nat.cast_nonneg (α:=ℝ) H,show B=16*(Q:ℝ) by rfl,
        show B*s=16*(Q:ℝ)*s by rfl]
    have small : t*(((n:ℝ)+1)*2) ≤ 1 := by unfold t;field_simp;norm_num
    obtain ⟨sd,lim⟩ := CradleSharp.budget (H:=H) pB pg
      (by unfold G;linarith only [b1,Nat.cast_nonneg (α:=ℝ) H]) ge
    obtain ⟨m,k,a,r⟩ := CradleSharp.synthesis hn odd ps pB bn g ge both pt ut b small lo hi lg sd lim
    refine ⟨m,k,a,r.trans (add_le_add_right ?_ 1)⟩
    unfold B;field_simp;norm_num
  have hd : 10^13*((n:ℝ)+1) ≤ D := by unfold B at bn;nlinarith
  obtain ⟨m,k,a,r⟩ := perfect_cradle_linear_gap_budget n D hn hd
  refine ⟨m,k,a,r.trans (add_le_add_right ?_ 1)⟩
  rw [div_le_div_iff₀ dp (by positivity)];nlinarith
