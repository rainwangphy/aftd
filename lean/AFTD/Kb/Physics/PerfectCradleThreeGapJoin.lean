import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainThreeGapDeepUniformBound
import AFTD.Kb.Physics.SpringChainRemoteBandUniformBound
import AFTD.Kb.Physics.PerfectCradleLengthIndependentGapBudget
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.CradleParityIntervalDiscrepancy
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainResolventIntervalComparability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# perfect_cradle_three_gap_join

Topic: classical_mechanics   Node: 23851772bc08

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

Assume the binary sequence rounding guarantee with increments in [0.01,0.99], pointwise error at most two and separate parity prefix sums of magnitude at most 10¹³. Also assume the tuned quadratic reference exists at each n≥10⁶⁰ with the displayed spectral, gap and profile conditions and contrast at most 40000. Then there is an absolute bound on mass and spring contrast for every positive length parameter n using only odd gaps 1 and 3.
-/

section
open Finset
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500
namespace CradleJoin
lemma interval {m n : ℕ} {d : ℕ → ℝ} (hd : ∀ i, i ≤ n+1 → ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
        |∑ j ∈ Finset.range i, d (2*j+s)| ≤ 10^13)
    {u v : Fin (n+1) → ℝ}
    (e : ∀ j, v j-u j=if m<j.val then 2*d (j.val-m) else 0) :
    ∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        10^14*Real.sqrt ((j.val:ℝ)+1-i.val) := by
  let b := fun h l : ℕ => if m<2*l+h then 2*d (2*l+h-m) else 0
  apply cradle_parity_interval_discrepancy (by norm_num : (0:ℝ)≤10^14) (fun j => v j-u j) b
  · intro j
    unfold b
    rw [show 2*(j.val/2)+j.val%2=j.val by omega,e]
  intro h hh i j hij top
  let p := (m+2-h)/2
  let s := 2*p+h-m
  have l : 1 ≤ s := by unfold s p;omega
  have r : s ≤ 2 := by unfold s p;omega
  have incr (a : ℕ) :
      ∑ t ∈ range a, b h t=2*∑ k ∈ range (a-p), d (2*k+s) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ,ih]
      by_cases q : p ≤ a
      · have e : m<2*a+h := by unfold p at q;omega
        have k : 2*(a-p)+s=2*a+h-m := by unfold s p at *;omega
        rw [show a+1-p=a-p+1 by omega,sum_range_succ,k,mul_add]
        unfold b;rw [if_pos e]
      have z : ¬m<2*a+h := by unfold p at q;omega
      rw [show a+1-p=a-p by omega,show b h a=0 from if_neg z,add_zero]
  rw [sum_Ico_eq_sub _ hij.le,incr,incr]
  have h1 := hd (j-p) (by omega) s l r
  have h2 := hd (i-p) (by omega) s l r
  have a : (1:ℝ) ≤ Real.sqrt ((j-i:ℕ):ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ j-i by omega))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2,a]

lemma extend {n : ℕ} {f : Fin (n+1) → ℝ} (m : Fin (n+1))
    (diff : ∀ i : Fin n, 102/100 ≤ f i.succ-f i.castSucc ∧ f i.succ-f i.castSucc ≤ 297/100) :
    ∃ x : ℕ → ℝ, (∀ j, m ≤ j → x (j.val-m.val)=(f j-j.val)/2) ∧
      ∀ i, 1/100 ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ 99/100 := by
  let a := (f (Fin.last n)-(n:ℝ))/2
  let x := fun i : ℕ => if h : m.val+i ≤ n then
      (f ⟨m.val+i,by omega⟩-((m.val+i:ℕ):ℝ))/2 else a+(((m.val+i:ℕ):ℝ)-n)/2
  have e (i : ℕ) (j : Fin (n+1)) (ij : m.val+i=j.val) : x i=(f j-j.val)/2 := by
    unfold x
    rw [dif_pos (by omega : m.val+i ≤ n),show (⟨m.val+i,_⟩ : Fin (n+1))=j from Fin.ext ij,ij]
  refine ⟨x,fun j h => e _ j (by omega),?_⟩
  intro i
  by_cases h : m.val+i<n
  · let l : Fin n := ⟨m.val+i,h⟩
    rw [e _ l.succ (by simp [l,Nat.add_assoc]),e _ l.castSucc rfl,Fin.val_succ,Fin.val_castSucc,
      Nat.cast_succ]
    constructor <;> linarith only [diff l]
  have tail (k : ℕ) (hk : n ≤ m.val+k) : x k=a+(((m.val+k:ℕ):ℝ)-n)/2 := by
    rcases hk.eq_or_lt with h|h
    · rw [e k (Fin.last n) h.symm,h.symm,Fin.val_last]
      unfold a;ring
    unfold x;rw [dif_neg h.not_ge]
  rw [tail _ (by omega),tail _ (by omega)]
  push_cast
  constructor <;> linarith
end CradleJoin

theorem cradle_three_gap_binary_completion
    (binary : ∀ {x : ℕ → ℝ} {z : ℤ} (N : ℕ),
      |(z:ℝ)-x 0| ≤ 2 →
      (∀ i, 1/100 ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ 99/100) →
      ∃ v : ℕ → ℤ, v 0=z ∧ (∀ i, i < 2*N → v i ≤ v (i+1) ∧ v (i+1) ≤ v i+1) ∧
        (∀ i, i ≤ 2*N → |(v i:ℝ)-x i| ≤ 2) ∧
        ∀ i, i ≤ N → ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
          |∑ j ∈ Finset.range i, ((v (2*j+s):ℝ)-x (2*j+s))| ≤ 10^13)
    {n : ℕ} {u v : Fin (n+1) → ℝ} {s : ℝ} (pn : 10^60 ≤ n)
    (ps : 51/100 ≤ s) (ss : s ≤ 54/100) (mono : StrictMono u) (u0 : u 0=0)
    (gap : ∀ j : Fin n, 2 ≤ u j.succ-u j.castSucc ∧ u j.succ-u j.castSucc ≤ 11/2)
    (v0 : v 0=0) (short : ∀ j, |v j-s*u j| ≤ 501/500)
    (fixed : ∀ j, (n:ℝ)/10^44 < u j → v j=s*u j)
    (low : ∀ i : Fin n, u i.succ ≤ (n:ℝ)/10^44 → v i.succ-v i.castSucc=1 ∨ v i.succ-v i.castSucc=3) :
    ∃ w : Fin (n+1) → ℝ, w 0=0 ∧
      (∀ i : Fin n, w i.succ-w i.castSucc=1 ∨ w i.succ-w i.castSucc=3) ∧
      (∀ j, |w j-v j| ≤ 4) ∧
      (∀ j, v j ≠ w j → (n:ℝ)/10^46 ≤ v j ∧ (n:ℝ)/10^46 ≤ w j) ∧
      ∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
        |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then w l-v l else 0)| ≤
          10^14*Real.sqrt ((j.val:ℝ)+1-i.val) := by
  let T := (n:ℝ)/10^44
  have np : 10^60 ≤ (n:ℝ) := by exact_mod_cast pn
  let H := univ.filter (fun j => u j ≤ T)
  have start : (0 : Fin (n+1)) ∈ H := mem_filter.mpr ⟨mem_univ _,by rw [u0];unfold T;positivity⟩
  let m := H.max' ⟨0,start⟩
  have lm : u m ≤ T := (mem_filter.mp (H.max'_mem _)).2
  have high (j) (h : m<j) : T < u j := lt_of_not_ge (fun e =>
    h.not_ge (le_max' H j (mem_filter.mpr ⟨mem_univ _,e⟩)))
  have lat (j : Fin (n+1)) (hj : j ≤ m) : ∃ z : ℤ, v j=j.val+2*(z:ℝ) := by
    induction j using Fin.induction with
    | zero => exact ⟨0,by simp [v0]⟩
    | succ i ih =>
      obtain ⟨z,eq⟩ := ih (i.castSucc_lt_succ.le.trans hj)
      rcases low i ((mono.monotone hj).trans lm) with a|a
      · exact ⟨z,by rw [Fin.val_succ,Nat.cast_succ];rw [Fin.val_castSucc] at eq;linarith⟩
      exact ⟨z+1,by rw [Fin.val_succ,Nat.cast_succ,Int.cast_add,Int.cast_one];rw [Fin.val_castSucc] at eq;linarith⟩
  obtain ⟨z,eq⟩ := lat m le_rfl
  let f := fun j => s*u j
  obtain ⟨x,ex,dx⟩ := CradleJoin.extend (f:=f) m (CradleThree.scaled ps ss gap)
  have zx : |(z:ℝ)-x 0| ≤ 2 := by
    have e := ex m le_rfl
    rw [Nat.sub_self] at e
    unfold f at e
    rw [abs_le];constructor <;> linarith only [eq,e,abs_le.mp (short m)]
  obtain ⟨r,r0,steps,size,cost⟩ := binary (n+1) zx dx
  let w := fun j : Fin (n+1) => if j ≤ m then v j else j.val+2*(r (j.val-m.val):ℝ)
  let d := fun t => (r t:ℝ)-x t
  have wt (j : Fin (n+1)) (hj : m ≤ j) : w j=j.val+2*(r (j.val-m.val):ℝ) := by
    rcases hj.eq_or_lt with rfl|l
    · simp [w,r0,eq]
    exact if_neg l.not_ge
  have diff (j) : w j-v j=if m.val<j.val then 2*d (j.val-m.val) else 0 := by
    by_cases a : m<j
    · rw [if_pos (show m.val<j.val from a),wt _ a.le,fixed _ (high j a)]
      unfold d
      rw [ex _ a.le]
      unfold f;ring
    have l := le_of_not_gt a
    simp [w,l,show ¬m.val<j.val from a]
  have cost' (j) : |w j-v j| ≤ 4 := by
    rw [diff]
    split
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      unfold d
      linarith only [size (j.val-m.val) (by omega)]
    norm_num
  refine ⟨w,by simp [w,v0],?_,cost',?_,CradleJoin.interval (m:=m.val) (d:=d) cost diff⟩
  · intro i
    by_cases h : i.succ ≤ m
    · have l := i.castSucc_lt_succ.le.trans h
      simpa only [w,if_pos h,if_pos l] using low i ((mono.monotone h).trans lm)
    have l : m ≤ i.castSucc := by
      simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc] at h ⊢;omega
    have lm : m.val ≤ i.val := l
    rw [wt _ (l.trans i.castSucc_lt_succ.le),wt _ l,Fin.val_succ,Fin.val_castSucc,
      show i.val+1-m.val=i.val-m.val+1 by omega,Nat.cast_succ]
    obtain ⟨a,b⟩ := steps (i.val-m.val) (by omega)
    rcases (show r (i.val-m.val+1)=r (i.val-m.val) ∨ r (i.val-m.val+1)=r (i.val-m.val)+1 by omega) with e|e
    · left;rw [e];ring
    right;rw [e];push_cast;ring
  intro j ne
  have l : m<j := lt_of_not_ge (fun q => ne (by simp [w,q]))
  have a := high j l
  unfold T at a
  have b := (le_of_lt a).trans_eq rfl
  have h : (n:ℝ)/10^46+4 ≤ v j := by
    rw [fixed _ a]
    linarith only [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ s),
      mul_le_mul_of_nonneg_right ps (Nat.cast_nonneg (α:=ℝ) n),np]
  exact ⟨by linarith,by linarith [abs_le.mp (cost' j)]⟩
end

open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500

namespace CradleJoin
lemma contrast {n : ℕ} {m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (pm : ∀ i, 0 < m i) (pk : ∀ i, 0 < k i)
    (pM : ∀ i, 0 < M i) (pK : ∀ i, 0 < K i)
    {A B z : ℝ} (pa : 0<A) (pb : 0<B) (pz : 0<z) (old : spring_chain_contrast m k ≤ B)
    (mass : ∀ i, m i ≤ A*(M i/z) ∧ M i/z ≤ A*m i)
    (spring : ∀ i, k i ≤ A*(K i/z) ∧ K i/z ≤ A*k i) :
    spring_chain_contrast M K ≤ A^2*B := by
  have cmp := (spring_chain_contrast_le_iff _ _ pm pk _).mp old
  rw [spring_chain_contrast_le_iff _ _ pM pK]
  constructor
  · intro i j
    simpa only [mul_one] using CradleUniform.trans (b:=1) (R:=B) pa pb one_pos pz
      (mass i).2 (mass j).1 (by rw [mul_one];exact cmp.1 _ _)
  intro i j
  simpa only [mul_one] using CradleUniform.trans (b:=1) (R:=B) pa pb one_pos pz
    (spring i).2 (spring j).1 (by rw [mul_one];exact cmp.2 _ _)

lemma finite (L : ℕ) :
    ∃ C : ℝ, ∀ n < L, ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n 3 m k ∧ spring_chain_contrast m k ≤ C := by
  induction L with
  | zero => exact ⟨1,fun n hn => by omega⟩
  | succ L ih =>
    obtain ⟨C,old⟩ := ih
    let u := fun i : Fin (L+1) => (i.val:ℝ)
    have u0 : u 0=0 := by simp [u]
    have mu : StrictMono u := fun i j h => Nat.cast_lt.mpr h
    obtain ⟨m,k,⟨V⟩,mm,kk,det⟩ := CradleLowPick.realize u0 mu
    refine ⟨max C (spring_chain_contrast m k),?_⟩
    intro n hn
    by_cases e : n=L
    · subst n
      refine ⟨m,k,⟨V.hm,V.hk,mm,kk,u,u0,det,?_⟩,le_max_right _ _⟩
      intro i
      exact ⟨1,by decide,by decide,by simp [u]⟩
    obtain ⟨m',k',c,b⟩ := old n (by omega)
    exact ⟨m',k',c,b.trans (le_max_left _ _)⟩
end CradleJoin

theorem perfect_cradle_three_gap_join
    (binary : ∀ {x : ℕ → ℝ} {z : ℤ} (N : ℕ),
      |(z:ℝ)-x 0| ≤ 2 →
      (∀ i, 1/100 ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ 99/100) →
      ∃ v : ℕ → ℤ, v 0=z ∧ (∀ i, i < 2*N → v i ≤ v (i+1) ∧ v (i+1) ≤ v i+1) ∧
        (∀ i, i ≤ 2*N → |(v i:ℝ)-x i| ≤ 2) ∧
        ∀ i, i ≤ N → ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
          |∑ j ∈ Finset.range i, ((v (2*j+s):ℝ)-x (2*j+s))| ≤ 10^13)
    (ref : ∀ n : ℕ, 10^60 ≤ n →
      ∃ (B s : ℝ) (b d : ℕ → ℝ) (u : Fin (n+1) → ℝ),
        20001/20000 ≤ B ∧ B ≤ 20003/20000 ∧
        51/100 ≤ s ∧ s ≤ 54/100 ∧
        s*Real.pi = (1+(Real.sqrt 2-1)/8)*(∑ j ∈ Finset.range n, 1/b (2*j+1)) ∧
        CradleSegment.Chain (2*n) b ∧ CradleSegment.Flat n B b ∧ CradleSegment.Profile n b d ∧
        u 0=0 ∧ StrictMono u ∧
        (∀ i : Fin n, 2 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 11/2) ∧
        Nonempty (CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
          (fun i => (CradleSegment.edge b d i.val)^2)) ∧
        spring_chain_contrast (n:=n) (fun i => d i.val^2)
          (fun i => (s*CradleSegment.edge b d i.val)^2) ≤ 40000) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n 3 m k ∧
        spring_chain_contrast m k ≤ C := by
  obtain ⟨A,pa,deep⟩ := spring_chain_three_gap_deep_uniform_bound
  obtain ⟨B,pb,high⟩ := spring_chain_remote_band_uniform_bound (10^14) (10^46) (by norm_num) (by norm_num)
  obtain ⟨C,small⟩ := CradleJoin.finite (10^60)
  have ap : 0<A := by linarith
  have bp : 0<B := by linarith
  refine ⟨max C (B^2*(A^2*40000)),?_⟩
  intro n hn
  by_cases pn : 10^60 ≤ n
  swap
  · obtain ⟨m,k,h,t⟩ := small n (lt_of_not_ge pn)
    exact ⟨m,k,h,t.trans (le_max_left _ _)⟩
  obtain ⟨b,s,l,d,u,pb',sb,ps,ss,tune,c,g,f,u0,mono,gap,⟨V⟩,start⟩ := ref n pn
  obtain ⟨v,v0,short,fixed,low,vs,test⟩ := deep pn pb' sb ps ss c g f mono u0 gap V tune
  obtain ⟨w,w0,step,move,far,cost⟩ := cradle_three_gap_binary_completion binary pn ps ss mono u0 gap v0 short fixed low
  have wg (i : Fin n) : 1 ≤ w i.succ-w i.castSucc ∧ w i.succ-w i.castSucc ≤ 3 := by
    rcases step i with e|e <;> constructor <;> linarith only [e]
  have vm : StrictMono v := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have h := (vs i.castSucc i.succ i.castSucc_lt_succ.le).1
    rw [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ] at h
    linarith
  have wm : StrictMono w := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i;linarith only [(wg i).1]
  obtain ⟨m,k,⟨W⟩,mm,kk,_⟩ := CradleLowPick.realize v0 vm
  obtain ⟨p,q,⟨U⟩,pp,qq,det⟩ := CradleLowPick.realize w0 wm
  obtain ⟨z,pz,mass,spring⟩ := test W mm kk
  have sp : 0<s := by linarith
  have pk (i : Fin n) : 0 < (s*CradleSegment.edge l d i.val)^2 := pow_pos
    (mul_pos sp (mul_pos (f.pos _ i.isLt.le) (c.p _ (by omega) (by omega)))) 2
  have mid := CradleJoin.contrast V.hm pk W.hm W.hk ap (by norm_num : (0:ℝ)<40000) pz start mass spring
  have ws (i j : Fin (n+1)) (ij : i ≤ j) :
      ((j.val:ℝ)-i.val)/100 ≤ w j-w i := by
    have le : (i.val:ℝ) ≤ j.val := by exact_mod_cast ij
    linarith only [le,(CradleThree.telescope w wg i j ij).1]
  have vt (i) : v i ≤ (10:ℝ)^46*n := by
    have t := (vs 0 i (Fin.zero_le _)).2
    simp only [v0,sub_zero,Fin.val_zero,Nat.cast_zero] at t
    linarith only [t,show (i.val:ℝ)≤n by exact_mod_cast Nat.le_of_lt_succ i.isLt,Nat.cast_nonneg (α:=ℝ) n]
  have wt (i) : w i ≤ (10:ℝ)^46*n := by
    have t := (CradleThree.telescope w wg 0 i (Fin.zero_le _)).2
    simp only [w0,sub_zero,Fin.val_zero,Nat.cast_zero] at t
    linarith only [t,show (i.val:ℝ)≤n by exact_mod_cast Nat.le_of_lt_succ i.isLt,Nat.cast_nonneg (α:=ℝ) n]
  let a := W.p 0*CradleWave.P (fun j => v j^2)/(U.p 0*CradleWave.P (fun j => w j^2))
  have den := mul_pos (U.pp 0) (CradleWalk.prod_pos wm w0)
  have pz' : 0<a := div_pos (mul_pos (W.pp 0) (CradleWalk.prod_pos vm v0)) den
  obtain ⟨hm,hk⟩ := high hn W U v0 w0 (fun i j h => (vs i j h).1) ws move cost vt wt far mm pp kk qq a pz'
    (div_mul_cancel₀ _ den.ne')
  have last := CradleJoin.contrast W.hm W.hk U.hm U.hk bp (by positivity : 0<A^2*40000) pz' mid hm hk
  refine ⟨p,q,⟨U.hm,U.hk,pp,qq,w,w0,det,?_⟩,last.trans (le_max_right _ _)⟩
  intro i
  rcases step i with h|h
  · exact ⟨1,by decide,by decide,by simpa using h⟩
  exact ⟨3,by decide,by decide,by simpa using h⟩
