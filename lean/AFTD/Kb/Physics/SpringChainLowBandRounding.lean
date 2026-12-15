import AFTD.Prelude
import AFTD.Kb.Physics.CradleMatrixSquareTransfer
import AFTD.Kb.Physics.CradleSquaredPairSeparation
import AFTD.Kb.Physics.CradleParityWeightSelection
import AFTD.Kb.Physics.SpringChainRelativeMomentTransport
import AFTD.Kb.Physics.SpringChainSignedFluxStability
import AFTD.Kb.Physics.SpringChainLowResponseRows
import AFTD.Kb.Physics.CradleInverseSinePartialSums
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainParityStability
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_low_band_rounding

Topic: classical_mechanics   Node: 3c7637ada25b

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Take natural n≥1,H,L with n+1≤2ᴸ≤2(n+1), real s≥6400 and G≥max(38400,1000(L+1)), and put Q=100nG. Let a symmetric free chain have masses m, springs k and spectral data V at f², with f₀=0, adjacent increments of f in [2s,2·10⁷G], and 4Q²−fᵢ²≤32n²(fⱼ−fᵢ)² whenever i≠j. Assume 0<t≤1, 2(n+1)t≤1, every fᵢ²≤t2ᴴ, contrast at most R in [0,2] and all kᵢ≤RQ² mⱼ. For each j with fⱼ²≤Q² require n V.pⱼ mᵢ (V.vᵢⱼ)²≤64 at every site and n V.pⱼ fⱼ² (∑_{l≤i}mₗ V.vₗⱼ)²≤64 kᵢ at each spring. For any real offsets p, there is a symmetric free chain with masses M, springs K and spectral data at v² with v₀=0 and |vᵢ−fᵢ|≤4, vᵢ=fᵢ if fᵢ>3Q/5 and vᵢ−pᵢ an even integer for i≠0 and fᵢ≤3Q/5. Its contrast is at most b⁶R and Kᵢ≤b⁶RQ² Mⱼ for all i,j, with b=exp(3·384/G+2·10¹⁴/G+256(H+1)(384/G)²).
-/

namespace CradleSelect
open CradleScale CradleCuts Finset Polynomial
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {P S J : Finset (Fin (n+1))}
  {u v m M x y z : Vec n} {k K : Fin n → ℝ} {C G σ c : ℝ}

theorem scale (hn : 0 < n)
    (V : Spectral (fun j => u j^2) m k) (W : Spectral (fun j => v j^2) M K)
    (h0 : u 0=0) (g0 : v 0=0) (a : StrictMono u) (b : StrictMono v)
    (ss : σ^2=1) (fixed : ∀ j, j ∈ P ↔ (-1:ℝ)^j.val=σ)
    (dis : Disjoint P S) (stop : ∀ i ∉ S, v i=u i) :
    ∃ c, 0 < c ∧ c*(W.p 0*CradleWave.P (fun j => v j^2)) =
      V.p 0*CradleWave.P (fun j => u j^2) ∧
      moments n (fun j => u j^2) (fun j => V.p j*(1+adjust P S u v j))
        (fun j => v j^2) (wf W c) := by
  let x := fun i => u i^2
  let y := fun i => v i^2
  have pu (i) : 0 ≤ u i := h0 ▸ a.monotone (Fin.zero_le i)
  have pv (i) : 0 ≤ v i := g0 ▸ b.monotone (Fin.zero_le i)
  have hx : StrictMono x := fun i j h => (sq_lt_sq₀ (pu i) (pu j)).mpr (a h)
  have hy : StrictMono y := fun i j h => (sq_lt_sq₀ (pv i) (pv j)).mpr (b h)
  have x0 : x 0 = 0 := by simp [x,h0]
  have y0 : y 0 = 0 := by simp [y,g0]
  let c := V.p 0*CradleWave.P x/(W.p 0*CradleWave.P y)
  have pc : 0 < c := div_pos (mul_pos (V.pp _) (CradleWave.pp hx x0))
    (mul_pos (W.pp _) (CradleWave.pp hy y0))
  have eq : c*(W.p 0*CradleWave.P y) = V.p 0*CradleWave.P x :=
    div_mul_cancel₀ _ (mul_pos (W.pp _) (CradleWave.pp hy y0)).ne'
  have fj (j) (hj : j ∈ P) : v j=u j :=
    stop j (fun m => disjoint_left.mp dis hj m)
  have prod (j) (hj : j ∈ P) :
      V.p j*(∏ i ∈ S, |u j^2-u i^2|/|u j^2-v i^2|) = c*W.p j := by
    have sub : S ⊆ univ.erase j := by
      intro i hi
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      exact fun h => disjoint_left.mp dis hj (h ▸ hi)
    have ratio : (∏ i ∈ S, |u j^2-u i^2|/|u j^2-v i^2|) = scaleP x j/scaleP y j := by
      rw [scaleP,scaleP,←prod_div_distrib]
      apply prod_subset_one_on_sdiff sub
      · intro i hi
        obtain ⟨m,n⟩ := mem_sdiff.mp hi
        have e : |x j-x i| ≠ 0 := abs_ne_zero.mpr
          (sub_ne_zero.mpr (hx.injective.ne (Ne.symm (mem_erase.mp m).1)))
        have r : y j-y i=x j-x i := by simp [x,y,stop i n,fj j hj]
        rw [r,div_self e]
      intro i _
      simp [x,y,fj j hj]
    have p : 0 < scaleP y j := prod_pos fun i hi =>
      abs_pos.mpr (sub_ne_zero.mpr (hy.injective.ne (Ne.symm (mem_erase.mp hi).1)))
    rw [ratio,←mul_div_assoc,div_eq_iff p.ne',mul_assoc c,product_identity V hn x0 hx,
      product_identity W hn y0 hy]
    exact eq.symm
  refine ⟨c,pc,eq,?_⟩
  intro f d
  have l := CradleScale.top V x0 hx hn f d
  have r := CradleScale.top W y0 hy hn f d
  have en (i) : V.p i*(1+adjust P S u v i)*f.eval (x i) = wf W c i*f.eval (y i) +
      σ*(c*(W.p i*(-1:ℝ)^i.val*f.eval (y i))-V.p i*(-1:ℝ)^i.val*f.eval (x i)) := by
    have h : ((-1:ℝ)^i.val)^2 = σ^2 := by rw [ss,←pow_mul,mul_comm,pow_mul];norm_num
    unfold adjust wf
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with g|g
    · have m := (fixed i).mpr g
      have t : y i=x i := by simp [y,x,fj i m]
      rw [if_pos m,g,t]
      linear_combination 2*f.eval (x i)*prod i m + (V.p i*f.eval (x i)-c*W.p i*f.eval (x i))*ss
    have m : i ∉ P := by
      intro a
      have q : σ=0 := by linarith only [(fixed i).mp a,g]
      simp [q] at ss
    rw [if_neg m,g]
    linear_combination (c*W.p i*f.eval (y i)-V.p i*f.eval (x i))*ss
  change (∑ i, V.p i*(1+adjust P S u v i)*f.eval (x i)) = ∑ i, wf W c i*f.eval (y i)
  simp_rw [en]
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,←mul_sum,l,r,←mul_assoc c,eq,sub_self,mul_zero,add_zero]

theorem still (V : Spectral x m k) (W : Spectral y M K) (hx : Function.Injective x)
    (B : Fin (n+1) → Vec n)
    (transport : ∀ h : Vec n, moments n x (fun j => z j + V.p j*∑ i, B j i*h i)
      y (fun i => c*W.p i*(1+h i))) (i j) (fi : y i=x i) (ne : j ≠ i) :
    B j i=0 := by
  let f := Lagrange.basis univ x j
  have df : f.natDegree ≤ n := by
    rw [show f=_ from rfl,Lagrange.natDegree_basis hx.injOn (mem_univ _)]
    simp
  have fj : f.eval (x j)=1 := Lagrange.eval_basis_self hx.injOn (mem_univ _)
  have other (k) (h : k≠j) : f.eval (x k)=0 :=
    Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ _)
  have a := transport (fun l => if l=i then 1 else 0) f df
  have b := transport (fun _ => 0) f df
  rw [sum_eq_single j] at a b
  · have r (l) : c*W.p l*(1+(if l=i then 1 else 0))*f.eval (y l)=c*W.p l*(1+0)*f.eval (y l) := by
      by_cases t : l=i
      · rw [t,fi,other _ (Ne.symm ne),mul_zero,mul_zero]
      rw [if_neg t]
    simp_rw [r] at a
    have t := a.trans b.symm
    simp only [fj,mul_one,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,sum_const_zero,
      add_zero,add_eq_left] at t
    exact (mul_eq_zero.mp t).resolve_left (V.pp j).ne'
  all_goals first | intro l _ h; rw [other l h,mul_zero] | simp

structure Rows (A : ℕ → Vec n) (I : Finset (Fin (n+1))) (C : ℝ) (L : ℕ) : Prop where
  start : ∑ j, (A 0 j)^2 ≤ C^2
  inc : ∀ i l : ℕ, i ≤ l → l < 2^L → ∑ j, (A l j-A i j)^2 ≤ C^2*(((l:ℝ)-i)/2^L)
  total : ∀ i, i < 2^L → ∑ j, |A i j| ≤ C*((L:ℝ)+1)
  support : ∀ i, ∀ j ∉ I, A i j=0

variable {I : Finset (Fin (n+1))} {A : ℕ → Vec n}

theorem restrict (h : Rows A I C L) (pc : 0 < C) (P : Finset (Fin (n+1))) :
    Control A P (P ∩ I) C L := by
  constructor
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans h.start
  · intro i l il hl
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans (h.inc _ _ il hl)
  · intro i hi
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans (h.total i hi)
  intro i _
  refine le_trans (le_of_eq (sum_eq_zero ?_)) pc.le
  intro j hj
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  rw [h.support i j (fun e => b (mem_inter.mpr ⟨a,e⟩)),abs_zero]

theorem change (h : Rows A I C L)
    {B : Fin (n+1) → Vec n} (row : ∀ j, ∑ i, |B j i| ≤ 3)
    (col : ∀ i, ∑ j, |B j i| ≤ 3)
    (fix : ∀ i ∉ I, ∀ j, j ≠ i → B j i=0) :
    Rows (fun r i => ∑ j, A r j*B j i) I (3*C) L := by
  constructor
  · refine (cradle_matrix_square_transfer B row col (A 0)).trans ?_
    linarith only [h.start]
  · intro l r lr hr
    simp only [←sum_sub_distrib,←sub_mul]
    refine (cradle_matrix_square_transfer B row col (fun j => A r j-A l j)).trans ?_
    linarith only [h.inc l r lr hr]
  · intro i hi
    calc
      _ ≤ ∑ k, ∑ j, |A i j| * |B j k| := sum_le_sum fun k _ => by
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => A i j*B j k) univ
      _ ≤ 3*∑ j, |A i j| := by
        rw [sum_comm,mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [←mul_sum,mul_comm (3:ℝ)]
        exact mul_le_mul_of_nonneg_left (row j) (abs_nonneg _)
      _ ≤ _ := by linarith only [h.total i hi]
  intro r i hi
  apply sum_eq_zero
  intro j _
  by_cases ne : j=i
  · rw [ne,h.support r i hi,zero_mul]
  rw [fix i hi j ne,mul_zero]

theorem combine (_h : Rows A I C L) {B : Fin (n+1) → Vec n}
    (row : ∀ j, ∑ i, |B j i| ≤ 3) {b f : Vec n}
    (pg : 0 < G)
    (eb : ∀ i, |b i| ≤ 96/G) (ef : ∀ i, |f i| ≤ 96/G)
    (c1 : ∀ i, i < 2^L → |∑ j, A i j*b j| ≤ 3*10^7*C/G)
    (c2 : ∀ i, i < 2^L → |∑ j, (∑ k, A i k*B k j)*f j| ≤ 3*10^7*(3*C)/G) :
    let z := fun j => b j + ∑ k, B j k*f k
    (∀ i, |z i| ≤ 384/G) ∧
      ∀ i, i < 2^L → |∑ j, A i j*z j| ≤ 12*10^7*C/G := by
  dsimp only
  constructor
  · intro i
    apply (abs_add_le _ _).trans
    refine (add_le_add (eb i) ((abs_sum_le_sum_abs _ _).trans ?_)).trans
      (show 96/G+3*(96/G) ≤ 384/G by exact le_of_eq (by ring))
    calc
      _ ≤ ∑ k, |B i k| *(96/G) := sum_le_sum fun k _ => by
        rw [abs_mul];exact mul_le_mul_of_nonneg_left (ef k) (abs_nonneg _)
      _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right (row i) (by positivity)
  intro i hi
  have e : (∑ j, A i j*(b j+∑ k, B j k*f k)) =
      (∑ j, A i j*b j)+(∑ j, (∑ k, A i k*B k j)*f j) := by
    simp only [mul_add,mul_sum,sum_mul,sum_add_distrib,mul_assoc]
    rw [sum_comm (f:=fun j k => A i j*(B j k*f k))]
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add (c1 i hi) (c2 i hi)).trans_eq (by ring))

end
end CradleSelect






namespace CradleLowPick
open CradleScale Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2400000
variable {n L : ℕ} {f u : Vec n} {s G σ : ℝ}

def band (f : Vec n) (G : ℝ) :=
  univ.filter fun i => f i ≤ (n:ℝ)*100*G
def low (f : Vec n) (G : ℝ) (i) := f i ≤ 3*((n:ℝ)*100*G)/5
def fixed (n : ℕ) (σ : ℝ) := univ.filter fun i : Fin (n+1) => sign i = σ
def movers (f : Vec n) (G σ : ℝ) :=
  univ.filter fun i => i ≠ 0 ∧ sign i ≠ σ ∧ f i ≤ 3*((n:ℝ)*100*G)/5

structure Ref (f : Vec n) (s G : ℝ) : Prop where
  hn : 1 ≤ n
  ps : 6400 ≤ s
  pg : 38400 ≤ G
  zero : f 0=0
  gap : ∀ i : Fin n, 2*s ≤ f i.succ-f i.castSucc ∧ f i.succ-f i.castSucc ≤ 2*10^7*G
  geo : ∀ i j, i≠j → 4*((n:ℝ)*100*G)^2-f i^2 ≤ 32*(n:ℝ)^2*(f j-f i)^2

def Near (f u : Vec n) := ∀ i, |u i-f i| ≤ 4
theorem self (f : Vec n) : Near f f := by intro i;norm_num

theorem inb (f : Vec n) (G : ℝ) (i) : i ∈ band f G ↔ f i ≤ (n:ℝ)*100*G := by simp [band]
theorem infix_set (n : ℕ) (σ : ℝ) (i) : i ∈ fixed n σ ↔ sign i=σ := by simp [fixed]
theorem inm (f : Vec n) (G σ : ℝ) (i) :
    i ∈ movers f G σ ↔ i ≠ 0 ∧ sign i ≠ σ ∧ low f G i := by simp [movers,low]
theorem disjoint (f : Vec n) (G σ : ℝ) : Disjoint (fixed n σ) (movers f G σ) := by
  exact disjoint_left.mpr fun i p q => ((inm _ _ _ _).mp q).2.1 ((infix_set _ _ _).mp p)

variable (h : Ref f s G)
include h
theorem gp : 0 < G := by linarith only [h.pg]
theorem np : 1 ≤ (n:ℝ) := by exact_mod_cast h.hn
theorem Qg : 100*G ≤ (n:ℝ)*100*G := by
  linarith only [mul_le_mul_of_nonneg_right (np h) (gp h).le]
theorem separated (w : Near f u) :
    ∀ i j, i < j → s ≤ u j-u i := by
  have a (i : Fin n) : s ≤ u i.succ-u i.castSucc := by
    obtain ⟨p,q⟩ := abs_le.mp (w i.succ)
    obtain ⟨r,t⟩ := abs_le.mp (w i.castSucc)
    linarith only [p,t,(h.gap i).1,h.ps]
  have mu : StrictMono u := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => sub_pos.mp (by linarith only [a i,h.ps])
  intro i j il
  cases j using Fin.cases with
  | zero => exact False.elim (il.not_ge (Fin.zero_le _))
  | succ j =>
    have e : i ≤ j.castSucc := by
      change i.val < j.val+1 at il
      exact Nat.le_of_lt_succ il
    linarith only [a j,mu.monotone e]

theorem mono (w : Near f u) : StrictMono u := fun i j il =>
  sub_pos.mp (by linarith only [h.ps,separated h w i j il])

theorem nonneg (i) : 0 ≤ f i := h.zero ▸ (mono h (self f)).monotone (Fin.zero_le i)

theorem grow (i : Fin n) (lo : i.succ ∈ band f G) :
    10*G ≤ f i.succ-f i.castSucc := by
  have y := (inb _ _ _).mp lo
  have a := pow_le_pow_left₀ (nonneg h _) y 2
  have p : (0:ℝ)<n := by linarith only [np h]
  by_contra! w
  have v := pow_lt_pow_left₀ w (show 0 ≤ f i.succ-f i.castSucc by linarith only [(h.gap i).1,h.ps])
    (by decide : (2:ℕ) ≠ 0)
  have r := mul_lt_mul_of_pos_left v (sq_pos_of_pos p)
  have t := h.geo i.succ i.castSucc (Ne.symm Fin.castSucc_lt_succ.ne)
  linarith only [a,r,t,show 0 ≤ (n:ℝ)^2*G^2 by positivity]

theorem above (i j) (ij : i ≤ j) : f j-f i ≤ ((j.val:ℝ)-i.val)*(2*10^7*G) := by
  induction j using Fin.induction with
  | zero =>
    have eq : i=0 := le_antisymm ij (Fin.zero_le _)
    simp [eq]
  | succ j ih =>
    by_cases e : i=j.succ
    · simp [e]
    have p : i.val < j.val+1 := show i < j.succ from lt_of_le_of_ne ij e
    have r := ih (show i ≤ j.castSucc from Nat.le_of_lt_succ p)
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc] at r ⊢
    linarith only [r,(h.gap j).2]

theorem below (i j) (ij : i ≤ j) (lo : j ∈ band f G) :
    ((j.val:ℝ)-i.val)*(10*G) ≤ f j-f i := by
  induction j using Fin.induction with
  | zero =>
    have eq : i=0 := le_antisymm ij (Fin.zero_le _)
    simp [eq]
  | succ j ih =>
    by_cases e : i=j.succ
    · simp [e]
    have p : i.val < j.val+1 := show i < j.succ from lt_of_le_of_ne ij e
    have ln : j.castSucc ∈ band f G := (inb _ _ _).mpr
      (((mono h (self f)) Fin.castSucc_lt_succ).le.trans ((inb _ _ _).mp lo))
    have r := ih (show i ≤ j.castSucc from Nat.le_of_lt_succ p) ln
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc] at r ⊢
    linarith only [r,grow h j lo]

theorem inside {i} (hi : low f G i) : i ∈ band f G := by
  rw [inb];unfold low at hi;linarith only [hi,Qg h,h.pg]

theorem space (w : Near f u) {i j} (_lo : i ∈ band f G) (li : j ∈ band f G) (ij : i < j) :
    G*((j.val:ℝ)-i.val) ≤ u j-u i := by
  have a : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
  have b := mul_le_mul_of_nonneg_left a (gp h).le
  linarith only [b,below h i j ij.le li,h.pg,(abs_le.mp (w i)).2,(abs_le.mp (w j)).1]

theorem apart (w : Near f u) {i j} (lo : i ∈ band f G) (li : j ∈ band f G) (ne : i≠j) :
    G*|(i.val:ℝ)-j.val| ≤ |u i-u j| := by
  rcases lt_or_gt_of_ne ne with d|d
  · rw [abs_sub_comm,abs_sub_comm (u i) (u j),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr d.le))]
    exact (space h w lo li d).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr d.le))]
  exact (space h w li lo d).trans (le_abs_self _)

theorem extend (w : Near f u) {i j} (lo : low f G i) (ne : i≠j) :
    G*|(i.val:ℝ)-j.val| ≤ |u i-u j| := by
  by_cases b : j ∈ band f G
  · exact apart h w (inside h lo) b ne
  have jh := not_le.mp (mt (inb _ _ _).mpr b)
  have ai : (i.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have aj : (j.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have z : |(i.val:ℝ)-j.val| ≤ n := by
    rw [abs_le]
    constructor <;> linarith only [ai,aj,Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
  unfold low at lo
  refine (mul_le_mul_of_nonneg_left z (gp h).le).trans ?_
  linarith only [h.pg,Qg h,lo,jh,(abs_le.mp (w i)).2,(abs_le.mp (w j)).1,neg_le_abs (u i-u j)]

omit h in
theorem sep_one {i j : Fin (n+1)} (ne : i ≠ j) : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by
  rcases lt_or_gt_of_ne ne with e|e
  · have a : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from e)
    linarith only [a,neg_le_abs ((i.val:ℝ)-j.val)]
  have a : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from e)
  linarith only [a,le_abs_self ((i.val:ℝ)-j.val)]

theorem jumps (w : Near f u) (σ : ℝ)
    (i) (hi : i ∈ movers f G σ) (j) (hj : j ∈ movers f G σ)
    (ij : i < j) (next : ∀ l ∈ movers f G σ, i < l → j ≤ l) :
    u j-u i ≤ 10^8*G := by
  have d : j.val ≤ i.val+2 := by
    by_contra! t
    let l : Fin (n+1) := ⟨i.val+2,by omega⟩
    have ll : l < j := t
    have sn : sign l = sign i := by simp [sign,l,pow_add]
    have a : l ∈ movers f G σ := by
      apply (inm _ _ _ _).mpr
      have b := (inm _ _ _ _).mp hi
      refine ⟨by simp [l],by rw [sn];exact b.2.1,?_⟩
      exact ((mono h (self f)) ll).le.trans ((inm _ _ _ _).mp hj).2.2
    exact ll.not_ge (next l a (by change i.val < i.val+2;omega))
  have t : (j.val:ℝ) ≤ i.val+2 := by exact_mod_cast d
  linarith only [above h i j ij.le,(abs_le.mp (w j)).2,(abs_le.mp (w i)).1,
    mul_le_mul_of_nonneg_right t (gp h).le,h.pg]

theorem pick {C : ℝ} (p : Vec n) (A : ℕ → Vec n)
    (rows : CradleSelect.Rows A (band f G) C L) (pc : 0 < C) (lg : (L:ℝ)+1 ≤ G)
    (w : Near f u) (u0 : u 0=0) (σ : ℝ) :
    ∃ v : Vec n, (∀ i ∉ movers f G σ, v i=u i) ∧
      (∀ i ∈ movers f G σ, ∃ r : ℤ, v i=p i+2*(r:ℝ)) ∧
      (∀ i, |v i-u i| ≤ 4) ∧
      (∀ i, |CradleSelect.adjust (fixed n σ) (movers f G σ) u v i| ≤ 96/G) ∧
      ∀ i, i < 2^L → |∑ j, A i j*CradleSelect.adjust (fixed n σ) (movers f G σ) u v j| ≤
         3*10^7*C/G := by
  have a (i j : Fin (n+1)) (ne : i ≠ j) : G ≤ G*|(i.val:ℝ)-j.val| :=
    le_mul_of_one_le_right (gp h).le (sep_one ne)
  have sm := mono h w
  have pos (i) : 0 ≤ u i := u0 ▸ sm.monotone (Fin.zero_le i)
  refine CradleSelect.choose p A (CradleSelect.restrict rows pc (fixed n σ)) inter_subset_left
    (by linarith only [h.pg]) pc lg pos sm ?_ ?_ ?_ (jumps h w σ)
  · intro i hi j _ ne
    exact (a i j ne).trans (extend h w ((inm _ _ _ _).mp hi).2.2 ne)
  · intro i hi j hj ne
    exact (a i j ne).trans (apart h w (mem_inter.mp hi).2 (mem_inter.mp hj).2 ne)
  intro i hi j hj
  have ne : j≠i := fun e => disjoint_left.mp (disjoint f G σ) hi (e ▸ hj)
  rw [abs_sub_comm]
  exact (a j i ne).trans (extend h w ((inm _ _ _ _).mp hj).2.2 ne)

theorem size (w : Near f u) (u0 : u 0=0) (stop : ∀ i, ¬low f G i → u i=f i)
    (lo : n+1 ≤ 2^L) (lg : 1000*((L:ℝ)+1) ≤ G) (i) :
    (∑ j, (|u i^2-f i^2|+|u j^2-f j^2|)/|u i^2-u j^2|) ≤ 1/2 := by
  have a : 0 < G := gp h
  have pos (j) : 0 ≤ u j := u0 ▸ (mono h w).monotone (Fin.zero_le j)
  let t : ℝ := (L:ℝ)+1
  have p : 1 ≤ t := by unfold t;simp
  have lg' : 1+Real.log ((n+1:ℕ):ℝ) ≤ t := by
    have b := Real.log_le_log (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ))
      (show ((n+1:ℕ):ℝ) ≤ 2^L by exact_mod_cast lo)
    rw [Real.log_pow] at b
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    unfold t;linarith only [b,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) L)]
  have harm : (∑ j, (1:ℝ)/CradleFast.sep j i) ≤ 3*t := by
    have u := (CradleFast.harmonicBounds i t lg').2.2
    have e : (univ : Finset (Fin (n+1))).erase 0 = CradleFast.band (n+1) := by
      ext j
      simp only [CradleFast.band,mem_erase,mem_filter,mem_univ,and_true,true_and]
      exact ⟨Fin.pos_of_ne_zero,fun c q => by rw [q] at c;exact (Nat.lt_irrefl _ c)⟩
    rw [←add_sum_erase _ _ (mem_univ 0),e]
    have h1 : 1/CradleFast.sep 0 i ≤ 1 :=
      (one_div_le_one_div_of_le one_pos (le_add_of_nonneg_right (abs_nonneg _))).trans (by norm_num)
    linarith only [u,h1,p]
  have term (j) : (|u i^2-f i^2|+|u j^2-f j^2|)/|u i^2-u j^2| ≤
      (32/G)*(1/CradleFast.sep j i) := by
    have rhs : 0 ≤ 32/G*(1/CradleFast.sep j i) :=
      mul_nonneg (by positivity) (one_div_nonneg.mpr (CradleFast.sep_pos _ _).le)
    by_cases e : i=j
    · rw [e,sub_self,abs_zero,div_zero];simpa [e] using rhs
    by_cases q : low f G i ∨ low f G j
    · have r := sep_one e
      have u1 : G*|(i.val:ℝ)-j.val| ≤ |u i-u j| := by
        rcases q with l|l
        · exact extend h w l e
        rw [abs_sub_comm,abs_sub_comm (u i) (u j)];exact extend h w l (Ne.symm e)
      refine (cradle_squared_pair_separation (pos i) (pos j) (nonneg h i) (nonneg h j)
        (w i) (w j) r (by linarith only [h.pg]) u1).trans ?_
      rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos a (by linarith only [r]))
        (mul_pos a (CradleFast.sep_pos _ _))]
      rw [CradleFast.sep,abs_sub_comm (j.val:ℝ) (i.val:ℝ)]
      linarith only [mul_le_mul_of_nonneg_left r a.le]
    push Not at q
    simpa [stop i q.1,stop j q.2] using rhs
  refine (sum_le_sum fun j _ => term j).trans ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left harm (show 0 ≤ 32/G by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ a]
  change 1000*t ≤ G at lg
  linarith only [lg,p]

end
end CradleLowPick


namespace CradleLowPick
open CradleScale Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 3000000
variable {n L H : ℕ} {f u v m : Vec n} {k : Fin n → ℝ} {s G C t R : ℝ}

theorem realize (u0 : u 0=0) (a : StrictMono u) :
    ∃ (m : Vec n) (k : Fin n → ℝ),
      Nonempty (Spectral (fun i => u i^2) m k) ∧
      (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - u j^2 • Matrix.diagonal m).det = 0 := by
  let y := fun i => u i^2
  have p (i) : 0 ≤ u i := u0 ▸ a.monotone (Fin.zero_le i)
  have hy : StrictMono y := fun i j h => (sq_lt_sq₀ (p i) (p j)).mpr (a h)
  have y0 : y 0=0 := by simp [y,u0]
  obtain ⟨ma,ka,ha,hb,hc,hd,he⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - y j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum y y0 hy⟩
  exact ⟨ma,ka,CradleCuts.makeSpectral y0 hy.injective ha hb hc hd he,hc,hd,he⟩

theorem square (u0 : u 0=0) (a : StrictMono u) :
    StrictMono (fun i => u i^2) := by
  have p (i) : 0 ≤ u i := u0 ▸ a.monotone (Fin.zero_le i)
  exact fun i j h => (sq_lt_sq₀ (p i) (p j)).mpr (a h)

theorem data (h : Ref f s G) (lo : n+1 ≤ 2^L) (hi : 2^L ≤ 2*(n+1))
    (V : Spectral (fun i => f i^2) m k)
    (old : spring_chain_contrast m k ≤ 2)
    (cr : ∀ i j, k i ≤ 2*((n:ℝ)*100*G)^2*m j)
    (du : ∀ j, f j^2 ≤ ((n:ℝ)*100*G)^2 → ∀ i, n*V.p j*m i*(V.v i j)^2 ≤ 64)
    (dv : ∀ j, f j^2 ≤ ((n:ℝ)*100*G)^2 → ∀ i : Fin n,
      n*V.p j*f j^2*(F V i j)^2 ≤ 64*k i) :
    ∃ A : ℕ → Vec n, CradleSelect.Rows A (band f G) 100000 L ∧
      ∀ i : Fin n, ∑ j, |V.p j*V.v i.castSucc j*F V i j-A i.val j| ≤ 2 := by
  have hx := square h.zero (mono h (self f))
  have t : 0 ≤ (n:ℝ)*100*G := by have := gp h;positivity
  have e (j) : f j^2 ≤ ((n:ℝ)*100*G)^2 ↔ j ∈ band f G := by
    rw [inb,sq_le_sq₀ (nonneg h j) t]
  have lower (j) (q : f j^2 ≤ ((n:ℝ)*100*G)^2) :
      ((j.val:ℝ)*G)^2 ≤ f j^2 := by
    have m := below h 0 j (Fin.zero_le j) ((e j).mp q)
    simp only [h.zero,Fin.val_zero,Nat.cast_zero,sub_zero] at m
    have := gp h
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith only [m,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) this.le]
  rw [spring_chain_contrast_le_iff m k V.hm V.hk] at old
  obtain ⟨A,stop,rest,start,inc,total⟩ := spring_chain_low_response_rows h.hn lo hi V
    (by simp [h.zero]) hx.injective (fun _ => sq_nonneg _) old.1 old.2 (gp h) cr lower du dv
  exact ⟨A,⟨start,inc,total,fun i j ne => stop i j (not_le.mp (mt (e j).mp ne))⟩,rest⟩

theorem two (h : Ref f s G) (lo : n+1 ≤ 2^L) (lg : 1000*((L:ℝ)+1) ≤ G)
    (V : Spectral (fun i => f i^2) m k) (p : Vec n)
    (A : ℕ → Vec n) (pc : 0 < C) (rows : CradleSelect.Rows A (band f G) C L) :
    ∃ (v M : Vec n) (K : Fin n → ℝ), ∃ U : Spectral (fun i => v i^2) M K,
      v 0=0 ∧ Near f v ∧ (∀ i, M i.rev=M i) ∧ (∀ i, K i.rev=K i) ∧
      (∀ i, ¬low f G i → v i=f i) ∧
      (∀ i, i≠0 → low f G i → ∃ r : ℤ, v i=p i+2*(r:ℝ)) ∧
      ∃ (c : ℝ) (z : Vec n), 0 < c ∧ (∀ i, |z i| ≤ 384/G) ∧
        moments n (fun i => f i^2) (fun i => V.p i*(1+z i)) (fun i => v i^2) (wf U c) ∧
        ∀ i, i < 2^L → |∑ j, A i j*z j| ≤ 12*10^7*C/G := by
  have pg := gp h
  have t : (L:ℝ)+1 ≤ G := by linarith only [lg,Nat.cast_nonneg (α:=ℝ) L]
  have mf := mono h (self f)
  obtain ⟨u,us,up,un,ub,uc⟩ := pick h p A rows pc t (self f) h.zero 1
  have uf : Near f u := un
  have u0 : u 0=0 := (us 0 (by simp [movers])).trans h.zero
  have mu := mono h uf
  have static (i) (q : ¬low f G i) := us i (fun e => q ((inm _ _ _ _).mp e).2.2)
  obtain ⟨a,b,⟨W⟩,_,_,_⟩ := realize u0 mu
  obtain ⟨c1,p1,scale1,q1⟩ := CradleSelect.scale h.hn V W h.zero u0 mf mu
    (by norm_num : (1:ℝ)^2=1) (infix_set n 1) (disjoint f G 1) us
  have hx := square h.zero mf
  obtain ⟨B,row,col,trans⟩ := spring_chain_relative_moment_transport h.hn V W hx (square u0 mu)
    (by simp [h.zero]) (by simp [u0]) p1 scale1 q1 (size h uf u0 static lo lg)
  let A' := fun r i => ∑ j, A r j*B j i
  have new : CradleSelect.Rows A' (band f G) (3*C) L := by
    apply CradleSelect.change rows row col
    intro i hi j ne
    have e := static i (mt (fun q => inside h q) hi)
    exact CradleSelect.still V W hx.injective B trans i j (by rw [e]) ne
  obtain ⟨v,vs,vp,vn,vb,vc⟩ := pick h p A' new (mul_pos (by norm_num) pc) t uf u0 (-1)
  have v0 : v 0=0 := (vs 0 (by simp [movers])).trans u0
  have vf : Near f v := by
    intro i
    by_cases m : i ∈ movers f G (-1)
    · have l : i ∉ movers f G 1 := by
        intro e
        have q := ((inm _ _ _ _).mp m).2.1
        have r := ((inm _ _ _ _).mp e).2.1
        have s : sign i^2= (1:ℝ)^2 := by
          unfold sign;rw [←pow_mul,mul_comm,pow_mul];norm_num
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp s).elim r q
      rw [←us i l];exact vn _
    rw [vs i m];exact un _
  obtain ⟨M,K,⟨U⟩,mm,km,_⟩ := realize v0 (mono h vf)
  obtain ⟨c2,p2,_,q2⟩ := CradleSelect.scale h.hn W U u0 v0 mu (mono h vf)
    (by norm_num : (-1:ℝ)^2=1) (infix_set n (-1)) (disjoint f G (-1)) vs
  let r := CradleSelect.adjust (fixed n 1) (movers f G 1) f u
  let d := CradleSelect.adjust (fixed n (-1)) (movers f G (-1)) u v
  have both := CradleSelect.combine rows row pg ub vb uc vc
  refine ⟨v,M,K,U,v0,vf,mm,km,?_,?_,c1*c2,fun i => r i+∑ j, B i j*d j,
    mul_pos p1 p2,both.1,?_,both.2⟩
  · intro i ne
    exact (vs i (fun e => ne ((inm _ _ _ _).mp e).2.2)).trans (static i ne)
  · intro i ne l
    by_cases hi : i ∈ movers f G (-1)
    · exact vp i hi
    have m : sign i ≠ 1 := by
      intro q
      exact hi ((inm _ _ _ _).mpr ⟨ne,by rw [q];norm_num,l⟩)
    rw [vs i hi]
    exact up i ((inm _ _ _ _).mpr ⟨ne,m,l⟩)
  intro g dg
  calc
    _ = (∑ i, (V.p i*(1+r i)+V.p i*∑ j, B i j*d j)*g.eval (f i^2)) := by
      refine sum_congr rfl fun i _ => ?_;ring
    _ = ∑ i, c1*W.p i*(1+d i)*g.eval (u i^2) := trans d g dg
    _ = c1*(∑ i, W.p i*(1+d i)*g.eval (u i^2)) := by
      rw [mul_sum];exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      change c1*(∑ i, W.p i*(1+CradleSelect.adjust _ _ u v i)*g.eval (u i^2)) = _
      rw [q2 g dg,mul_sum]
      exact sum_congr rfl fun i _ => by unfold wf;ring

end
end CradleLowPick

open CradleLowPick Finset
set_option maxHeartbeats 4000000

theorem spring_chain_low_band_rounding {n H L : ℕ} (hn : 1 ≤ n)
    {f m : Fin (n+1) → ℝ} {k : Fin n → ℝ} {s G t R : ℝ}
    (V : CradleCuts.Spectral (fun i => f i^2) m k) (p : Fin (n+1) → ℝ)
    (ps : 6400 ≤ s) (pg : 38400 ≤ G)
    (zero : f 0=0)
    (gap : ∀ i : Fin n, 2*s ≤ f i.succ-f i.castSucc ∧ f i.succ-f i.castSucc ≤ 2*10^7*G)
    (geo : ∀ i j, i≠j → 4*((n:ℝ)*100*G)^2-f i^2 ≤ 32*(n:ℝ)^2*(f j-f i)^2)
    (lo : n+1 ≤ 2^L) (hi : 2^L ≤ 2*(n+1)) (lg : 1000*((L:ℝ)+1) ≤ G)
    (pt : 0<t) (ut : t≤1) (mx : ∀ i, f i^2 ≤ t*2^H) (small : t*(((n:ℝ)+1)*2) ≤ 1)
    (mm : ∀ i, m i.rev=m i) (km : ∀ i, k i.rev=k i)
    (pr : 0 ≤ R) (ur : R ≤ 2) (old : spring_chain_contrast m k ≤ R)
    (cr : ∀ i j, k i ≤ R*((n:ℝ)*100*G)^2*m j)
    (du : ∀ j, f j^2 ≤ ((n:ℝ)*100*G)^2 → ∀ i, n*V.p j*m i*(V.v i j)^2 ≤ 64)
    (dv : ∀ j, f j^2 ≤ ((n:ℝ)*100*G)^2 → ∀ i : Fin n,
      n*V.p j*f j^2*(CradleScale.F V i j)^2 ≤ 64*k i) :
    let b := Real.exp (3*(384/G)+2*(10^14/G)+256*((H:ℝ)+1)*(384/G)^2)
    ∃ (v M : Fin (n+1) → ℝ) (K : Fin n → ℝ),
      Nonempty (CradleCuts.Spectral (fun i => v i^2) M K) ∧
      v 0=0 ∧ (∀ i, |v i-f i| ≤ 4) ∧ (∀ i, M i.rev=M i) ∧ (∀ i, K i.rev=K i) ∧
      (∀ i, 3*((n:ℝ)*100*G)/5 < f i → v i=f i) ∧
      (∀ i, i≠0 → f i ≤ 3*((n:ℝ)*100*G)/5 → ∃ r : ℤ, v i=p i+2*(r:ℝ)) ∧
      spring_chain_contrast M K ≤ b^6*R ∧ ∀ i j, K i ≤ b^6*R*((n:ℝ)*100*G)^2*M j := by
  let h : Ref f s G := ⟨hn,ps,pg,zero,gap,geo⟩
  have pos := gp h
  have op := old.trans ur
  obtain ⟨A,rows,rest⟩ := CradleLowPick.data h lo hi V op (fun i j =>
    (cr i j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ur
      (sq_nonneg _)) (V.hm j).le)) du dv
  obtain ⟨v,M,K,W,v0,vf,sm,sk,fixed,round,c,z,pc,bound,mom,ctrl⟩ :=
    CradleLowPick.two h lo lg V p A (by norm_num) rows
  have hx := CradleLowPick.square zero (CradleLowPick.mono h (CradleLowPick.self f))
  let Z := fun i => V.p i*(1+z i)
  have diff (i) : Z i-V.p i=V.p i*z i := by unfold Z;ring
  have ne : CradleScale.near (384/G) (CradleScale.wf V 1) Z := by
    intro i
    rw [CradleScale.wf,one_mul,abs_sub_comm,diff,abs_mul,abs_of_pos (V.pp _),mul_comm]
    exact mul_le_mul_of_nonneg_right (bound _) (V.pp _).le
  have fl (i) (hi : i≠0) : 1 ≤ f i^2 := by
    have q := CradleLowPick.separated h (CradleLowPick.self f) 0 i (Fin.pos_of_ne_zero hi)
    nlinarith only [q,zero,ps,sq_nonneg (f i-1)]
  have st : CradleScale.Shift V W Z c t (384/G) H :=
    ⟨by simp [zero],by simp [v0],fl,mx,pt,ut,CradleScale.fraction V op pt small,by positivity,
      by rw [div_le_iff₀ pos];linarith only [pg],pc,ne,mom,mm,sm,km,sk⟩
  have corr (i : Fin n) :
      |∑ j, (Z j-V.p j)*V.v i.castSucc j*CradleScale.F V i j| ≤ 10^14/G := by
    let D := fun j => V.p j*V.v i.castSucc j*CradleScale.F V i j-A i.val j
    have h : |∑ j, D j*z j| ≤ 2*(384/G) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j, |D j| * (384/G) := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul];exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)
        _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right (rest i) (by positivity)
    have eq : (∑ j, (Z j-V.p j)*V.v i.castSucc j*CradleScale.F V i j) =
        (∑ j, A i.val j*z j)+(∑ j, D j*z j) := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [diff];unfold D;ring
    rw [eq]
    refine (abs_add_le _ _).trans ((add_le_add (ctrl i.val (by omega)) h).trans ?_)
    rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by norm_num) pos.le
  have np : (0:ℝ)<n := by exact_mod_cast hn
  exact ⟨v,M,K,⟨W⟩,v0,vf,sm,sk,fun i r => fixed i (not_le.mpr r),round,
    spring_chain_signed_flux_stability hn st hx.injective (by positivity) corr pr
      (by positivity) old cr⟩
