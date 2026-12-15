import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainReflectedDisplacement
import AFTD.Kb.Physics.SpringChainTwoModePrefix
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# spring_chain_parity_cauchy_covariance

Topic: classical_mechanics   Node: 5ffc278d160b

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For free chain spectral data V with strictly increasing x and symmetric m,k, let n=2c+1 or 2c+2. Write aⱼ=V.v at c+1 and bⱼ=V.v at c for mode j. Put w=V.p and g=4k_c in the former case or 2k_c in the latter. For even j,l one has g²aⱼaₗ∑_{i odd} wᵢ bᵢ²/((xᵢ−xⱼ)(xᵢ−xₗ))=[j=l]/wⱼ−[n=2c+2] m_{c+1}aⱼaₗ. For odd j,l one has g²bⱼbₗ∑_{i even} wᵢ xᵢ aᵢ²/((xᵢ−xⱼ)(xᵢ−xₗ))=[j=l]xⱼ/wⱼ−[n=2c+1]4k_c bⱼbₗ.
-/

namespace CradleMidpoint
open Finset CradleScale
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}
variable (V : Spectral x m k) (c : Fin n)

def sg (j : Fin (n+1)) := (-1:ℝ)^j.val
def D (a : Fin (n+1)) : ℝ :=
  (if a ≤ c.castSucc then 1 else 0) - (if a.rev ≤ c.castSucc then 1 else 0)
def column (j l : Fin (n+1)) :=
  ∑ a, m a*V.v a j*V.v a l*D c a
def g (k : Fin n → ℝ) (c : Fin n) : ℝ := (if n=2*c.val+1 then 4 else 2)*k c

theorem norm (j : Fin (n+1)) : sg j^2=1 := by
  unfold sg
  rw [←pow_mul,mul_comm,pow_mul];norm_num

theorem expand (j a : Fin (n+1)) :
    ∑ l, V.p l*V.v a l*column V c j l=D c a*V.v a j := by
  calc
    _ = ∑ b, m b*V.v b j*D c b*(∑ l, V.p l*V.v a l*V.v b l) := by
      simp only [column,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by ring
    _ = _ := by
      simp_rw [V.orth]
      rw [sum_eq_single_of_mem a (mem_univ a),if_pos rfl]
      · field_simp [(V.hm a).ne']
      intro b _ ne;rw [if_neg (Ne.symm ne),mul_zero]

variable {V c}
structure Center (V : Spectral x m k) (c : Fin n) : Prop where
  size : n=2*c.val+1 ∨ n=2*c.val+2
  hx : StrictMono x
  mm : ∀ i, m i.rev=m i
  km : ∀ i, k i.rev=k i
variable (h : Center V c)
include h
theorem reflect (a j : Fin (n+1)) :
    V.v a.rev j=sg j*V.v a j := spring_chain_reflected_displacement V h.hx h.mm h.km _ _

theorem left (j l : Fin (n+1)) :
    column V c j l=(1-sg j*sg l)*(∑ a ∈ pre c.castSucc, m a*V.v a j*V.v a l) := by
  let b := fun a => m a*V.v a j*V.v a l
  let y := fun a => b a*(if a.rev ≤ c.castSucc then (1:ℝ) else 0)
  let u := ∑ a ∈ pre c.castSucc, b a
  have eq : ∑ a, y a=sg j*sg l*u := by
    rw [←Equiv.sum_comp (Fin.revPerm (n:=n+1)) y]
    unfold u
    rw [pre,sum_filter,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change b a.rev*(if a.rev.rev ≤ c.castSucc then (1:ℝ) else 0) = _
    unfold b;rw [Fin.rev_rev,h.mm,reflect h,reflect h]
    split <;> ring
  have ef : column V c j l=u-∑ a, y a := by
    unfold u
    rw [pre,sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold D y b
    split_ifs <;> ring
  change _ = (1-sg j*sg l)*u
  rw [ef,eq];ring

theorem stop (j l : Fin (n+1)) (same : sg j=sg l) : column V c j l=0 := by
  rw [left h,same,←sq,norm,sub_self,zero_mul]

theorem boundary (j : Fin (n+1)) (odd : sg j= -1) :
    (if n=2*c.val+1 then V.v c.succ j + V.v c.castSucc j else V.v c.succ j)=0 := by
  have t := h.size
  split_ifs with a
  · have eq : c.castSucc.rev = c.succ := by
      rw [Fin.ext_iff,Fin.val_rev,Fin.val_succ,Fin.val_castSucc];omega
    rw [←eq,reflect h,odd];ring
  have eq : c.succ.rev=c.succ := by
    rw [Fin.ext_iff,Fin.val_rev,Fin.val_succ];omega
  have e := reflect h c.succ j
  rw [eq,odd] at e;linarith

theorem kernel (j l : Fin (n+1)) (ej : sg j = 1) (ol : sg l = -1) :
    (x l-x j)*column V c j l = g k c*V.v c.succ j*V.v c.castSucc l := by
  have b := boundary h l ol
  have q := spring_chain_two_mode_prefix V c j l
  rw [left h,ej,ol,g]
  split_ifs at b ⊢ with a
  · have r : c.castSucc.rev=c.succ := by
      rw [Fin.ext_iff,Fin.val_rev,Fin.val_succ,Fin.val_castSucc];omega
    have f := reflect h c.castSucc j
    rw [r,ej,one_mul] at f
    rw [←f] at q
    linear_combination -2*q - 2*k c*V.v c.succ j*b
  linear_combination -2*q - 2*k c*V.v c.castSucc j*b

theorem ortho (j l : Fin (n+1)) :
    (∑ a, V.p a*column V c j a*column V c l a) =
      (if j=l then 1/V.p j else 0) -
        if n=2*c.val+1 then 0 else m c.succ*V.v c.succ j*V.v c.succ l := by
  let b := fun a => m a*V.v a j*V.v a l
  have w : (∑ i, b i)=(if j=l then 1/V.p j else 0) := by
    have eq : (∑ i, b i)*V.p l=if j=l then 1 else 0 := by
      rw [←V.complete]
      congr 1
      exact sum_congr rfl fun i _ => by unfold b;ring
    split_ifs at eq ⊢ with u
    · subst l;exact (eq_div_iff (V.pp j).ne').mpr eq
    exact (mul_eq_zero.mp eq).resolve_right (V.pp _).ne'
  have full : (∑ a, V.p a*column V c j a*column V c l a)=
      ∑ i, b i*D c i^2 := by
    calc
      _ = ∑ i, m i*V.v i l*D c i*(∑ a, V.p a*V.v i a*column V c j a) := by
        have g (a) : column V c l a=∑ i, m i*V.v i l*V.v i a*D c i := rfl
        conv_lhs => simp only [g,mul_sum]
        conv_rhs => simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
      _ = _ := sum_congr rfl fun i _ => by rw [expand];unfold b;ring
  rw [full,←w]
  have s := h.size
  by_cases u : n=2*c.val+1
  · rw [if_pos u,sub_zero]
    refine sum_congr rfl fun i _ => ?_
    have y : D c i^2=1 := by
      simp only [D,Fin.le_def,Fin.val_rev,Fin.val_castSucc];split_ifs <;> norm_num <;> omega
    rw [y,mul_one]
  rw [if_neg u]
  change _ = (∑ i, b i) - b c.succ
  rw [←sum_erase_eq_sub (mem_univ c.succ)]
  have z : D c c.succ=0 := by
    simp only [D,Fin.le_def,Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> norm_num <;> omega
  rw [←sum_erase_add (f:=fun i => b i*D c i^2) _ (mem_univ c.succ),z]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have a := (mem_erase.mp hi).1
  rw [ne_eq,Fin.ext_iff,Fin.val_succ] at a
  have y : D c i^2=1 := by
    simp only [D,Fin.le_def,Fin.val_rev,Fin.val_castSucc];split_ifs <;> norm_num <;> omega
  rw [y,mul_one]

omit h in
theorem transpose_col (V : Spectral x m k) (c : Fin n) (i j : Fin (n+1)) : column V c i j=column V c j i :=
  sum_congr rfl fun _ _ => by ring

theorem form (j l : Fin (n+1)) (ej : sg j=1) (ol : sg l = -1) :
    column V c j l = g k c*V.v c.succ j*V.v c.castSucc l/(x l-x j) := by
  have ne : l≠j := by intro r;rw [r,ej] at ol;norm_num at ol
  exact (eq_div_iff (sub_ne_zero.mpr (h.hx.injective.ne ne))).mpr
    ((mul_comm _ _).trans (kernel h j l ej ol))

theorem oddenergy (j l : Fin (n+1)) (oj : sg j= -1) (ol : sg l= -1) :
    (∑ a, V.p a*x a*column V c j a*column V c l a) =
      (if j=l then x j/V.p j else 0) -
        if n=2*c.val+1 then 4*k c*V.v c.castSucc j*V.v c.castSucc l else 0 := by
  let E := fun i => if sg i=1 then V.v c.succ i else 0
  have z (a) : x a*column V c j a =
      x j*column V c j a - g k c*E a*V.v c.castSucc j := by
    rcases sq_eq_one_iff.mp (norm a) with e|e
    · rw [transpose_col V c j a]
      unfold E;rw [if_pos e]
      linarith only [kernel h a j e oj]
    rw [stop h j a (oj.trans e.symm)]
    norm_num [E,e]
  have r := ortho h j l
  have y : (∑ a, V.p a*x a*column V c j a*column V c l a) =
      x j*(∑ a, V.p a*column V c j a*column V c l a) -
      g k c*V.v c.castSucc j*(∑ a, V.p a*E a*column V c l a) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    linear_combination V.p a*column V c l a*z a
  have u : (∑ a, V.p a*E a*column V c l a) = D c c.succ*V.v c.succ l := by
    rw [←expand V c l c.succ]
    refine sum_congr rfl fun a _ => ?_
    rcases sq_eq_one_iff.mp (norm a) with e|e
    · rw [show E a=_ from if_pos e]
    rw [stop h l a (ol.trans e.symm),mul_zero,mul_zero]
  rw [y,r,u]
  have o := boundary h l ol
  by_cases mid : n=2*c.val+1
  · have eq : D c c.succ= -1 := by
      simp only [D,Fin.le_def,Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> norm_num <;> omega
    rw [if_pos mid] at o
    rw [if_pos mid,if_pos mid,g,if_pos mid,eq,show V.v c.succ l= -V.v c.castSucc l by linarith only [o]]
    split <;> ring
  rw [if_neg mid] at o
  rw [if_neg mid,if_neg mid,o]
  split <;> ring

end
end CradleMidpoint

open CradleMidpoint Finset
set_option maxHeartbeats 2000000

theorem spring_chain_parity_cauchy_covariance {n : ℕ} {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (hx : StrictMono x)
    (mm : ∀ i, m i.rev=m i) (km : ∀ i, k i.rev=k i)
    (c : Fin n) (size : n=2*c.val+1 ∨ n=2*c.val+2) :
    let a := V.v c.succ
    let b := V.v c.castSucc
    let g := (if n=2*c.val+1 then 4 else 2)*k c
    (∀ j l : Fin (n+1), (-1:ℝ)^j.val=1 → (-1:ℝ)^l.val=1 →
      g^2*a j*a l*(∑ i ∈ univ.filter (fun i : Fin (n+1) => (-1:ℝ)^i.val= -1),
        V.p i*(b i)^2/((x i-x j)*(x i-x l))) =
        (if j=l then 1/V.p j else 0) - if n=2*c.val+1 then 0 else m c.succ*a j*a l) ∧
    (∀ j l : Fin (n+1), (-1:ℝ)^j.val= -1 → (-1:ℝ)^l.val= -1 →
      g^2*b j*b l*(∑ i ∈ univ.filter (fun i : Fin (n+1) => (-1:ℝ)^i.val=1),
        V.p i*x i*(a i)^2/((x i-x j)*(x i-x l))) =
        (if j=l then x j/V.p j else 0) - if n=2*c.val+1 then 4*k c*b j*b l else 0) := by
  have h : Center V c := ⟨size,hx,mm,km⟩
  dsimp only
  constructor
  · intro j l ej el
    rw [←ortho h j l,mul_sum,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases sq_eq_one_iff.mp (CradleMidpoint.norm i) with e|e
    · rw [if_neg (by change ¬ sg i= -1;rw [e];norm_num),stop h j i (ej.trans e.symm)]
      ring
    rw [if_pos (show (-1:ℝ)^i.val= -1 from e),form h j i ej e,form h l i el e]
    unfold CradleMidpoint.g
    simp only [div_eq_mul_inv,mul_inv]
    ring
  intro j l oj ol
  rw [←oddenergy h j l oj ol,mul_sum,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases sq_eq_one_iff.mp (CradleMidpoint.norm i) with e|e
  · rw [if_pos (show (-1:ℝ)^i.val=1 from e),transpose_col V c j i,transpose_col V c l i,form h i j e oj,form h i l e ol]
    unfold CradleMidpoint.g
    rw [show (x i-x j)*(x i-x l) = (x j-x i)*(x l-x i) by ring]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [if_neg (by change ¬ sg i=1;rw [e];norm_num),stop h j i (oj.trans e.symm)]
  ring
