import AFTD.Prelude
import AFTD.Kb.Tcs.QubitTwoClassRetainedGramBudget
import AFTD.Kb.Tcs.QubitFourObservablesSeparateHollowSupports
import AFTD.Kb.Tcs.QubitDiagonalLocalMinimumTwoBlocks
import AFTD.Kb.Tcs.QubitRepeatedBlocksStrictCrossVariation
import AFTD.Kb.Tcs.QubitRowDispersionAfterDiscardingObservables
import AFTD.Kb.Tcs.QubitOrthogonalFamilyFromTwoClasses
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.QubitFourByFourCrossVariations
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# qubit_two_class_row_deficit_witness

Topic: quantum   Node: 62fd9f68762d

Provenance: helper lemma. OP-3544. IN-2261, testing the proposed local escape implication for the row-dispersion approach to the critical scalar compression problem motivated by arXiv:2612.14414 equation (3). Experiments 67017, 67019, 67023, 67024 and 67026.

Given any finite abelian group of order 16384, in dimension 131072 there are n−1 trace-orthonormal traceless Hermitian matrices with a local minimum of diagonal energy D in the standard basis and twice the row dispersion strictly less than n²D. In every basis hollowing all the off-diagonal parts, every column is supported on a single class of original diagonal values. In fact the support conclusion holds for every square array whose columns have zero expectations on the erased matrices.
-/

namespace QCarry
open Matrix Complex Finset QWindow
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {J T K L : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] [Fintype K] [Fintype L]
variable {n : ℕ}
local notation "Sq" => Matrix J J ℂ

lemma scaledCharge (e : Fin n ≃ J) (s : ℝ) (X : Sq) :
    charge ((s:ℂ) • pull e X) = s^2 * charge X := by
  simp only [charge, pull,Matrix.smul_apply,submatrix_apply,smul_eq_mul,
    Complex.normSq_mul,Complex.normSq_ofReal,← mul_sum, ← sq]
  rw [Equiv.sum_comp e (fun i => normSq (X i i))]

lemma scaledMass (e : Fin n ≃ J) (f : Fin (n-1) ≃ T) (s : ℝ) (A : T → Sq) :
    QFlat.diagMass (liftFam e f s A) = s^2 * energy A := by
  change (∑ j, charge ((s:ℂ) • pull e (A (f j)))) = _
  simp_rw [scaledCharge]
  rw [← mul_sum,Equiv.sum_comp f (fun t => charge (A t))]
  rfl

lemma argue (e : Fin n ≃ J) (f : Fin (n-1) ≃ T) (hn : 4 ≤ n) (A : T → Sq)
    (D : K → Sq) (E : L → Sq)
    (hh : ∀ t, (A t)ᴴ=A t) (ht : ∀ t, (A t).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then (n:ℂ) else 0)
    (hc : ∀ i, cov A i = cov D i + cov E i)
    (he : ∀ l, ∃ t, E l = A t)
    (hmin : ∃ ε : ℝ, 0 < ε ∧ ∀ U : Sq, Uᴴ*U = 1 →
      (∑ i, ∑ j, normSq ((U-1) i j)) < ε → energy A ≤ energyAt A U)
    (hdisp : 2 * (deviation D + (Fintype.card L:ℝ)*n) < (n:ℝ)*energy A)
    (hrigid : ∀ U : Sq, (∀ t i, (Uᴴ * del (A t) * U) i i=0) →
      ∀ t i j l, U i l ≠ 0 → U j l ≠ 0 → A t i i = A t j j) :
    ∃ X : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (X i).IsHermitian) ∧ (∀ i, (X i).trace = 0) ∧
    (∀ i j, (X i * X j).trace = if i=j then 1 else 0) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (Fin n) (Fin n) ℂ,
      Uᴴ * U = 1 → (∑ i, ∑ j, normSq ((U - 1) i j)) < ε →
      QFlat.diagMass X ≤ QFlat.diagMass (QFlat.changeBasis X U)) ∧
    2 * qubit_row_dispersion X < (n:ℝ)^2 * QFlat.diagMass X ∧
    ∀ U : Matrix (Fin n) (Fin n) ℂ,
      (∀ t i, (Uᴴ * Matrix.of (QFlat.off (X t)) * U) i i = 0) →
      ∀ t i j l, U i l ≠ 0 → U j l ≠ 0 → X t i i = X t j j := by
  have np : 0 < n := by omega
  let s : ℝ := Real.sqrt (1/n)
  have hs : (n:ℝ)*s^2=1 := by unfold s; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hz : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold s; positivity)
  have hc' : (n:ℂ)*s^2 = 1 := by exact_mod_cast hs
  refine ⟨liftFam e f s A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change ((s:ℂ) • pull e (A (f i)))ᴴ = _
    simp [liftFam,pull, Matrix.conjTranspose_submatrix,hh]
  · intro i; simp [liftFam,trace_smul,pull_trace,ht]
  · intro i j
    rw [liftFam,liftFam,Matrix.smul_mul,Matrix.mul_smul,pull_mul,trace_smul,trace_smul,
      pull_trace,hg]
    by_cases h : i=j
    · subst j; simp only [if_true,smul_eq_mul]; linear_combination (norm := ring) hc'
    · simp [h]
  · obtain ⟨ε,hp,h⟩ := hmin
    refine ⟨ε,hp,fun U hu hclose => ?_⟩
    let Z := U.submatrix e.symm e.symm
    have zu : Zᴴ*Z=1 := by
      simp only [Z, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm, hu]
      ext i j; simp [Matrix.one_apply]
    have close : (∑ i, ∑ j, normSq ((Z-1) i j)) < ε := by
      have q (i j : J) : (Z-1) i j = (U-1) (e.symm i) (e.symm j) := by simp [Z,Matrix.one_apply]
      simp_rw [q]
      have g (i : J) := Equiv.sum_comp e.symm (fun j => normSq ((U-1) (e.symm i) j))
      simp_rw [g]
      rwa [Equiv.sum_comp e.symm (fun i => ∑ j, normSq ((U-1) i j))]
    have pu : U = pull e Z := by ext i j; simp [pull,Z]
    have px : Uᴴ = pull e Zᴴ := by rw [pu]; rfl
    have eq (i) : Uᴴ * liftFam e f s A i * U = (s:ℂ) • pull e (Zᴴ * A (f i) * Z) := by
      rw [px,pu,liftFam, Matrix.mul_smul,Matrix.smul_mul,pull_mul,pull_mul]
    rw [scaledMass]
    apply le_trans (mul_le_mul_of_nonneg_left (h Z zu close) (sq_nonneg s))
    apply le_of_eq
    change _ = ∑ i, charge (Uᴴ * liftFam e f s A i * U)
    simp_rw [eq,scaledCharge]
    rw [← mul_sum,Equiv.sum_comp f (fun i => charge (Zᴴ*A i*Z))]
    rfl
  · have h1 (l) : (E l)ᴴ = E l := by obtain ⟨t,rfl'⟩ := he l; rw [rfl',hh]
    have h2 (l) : (E l * E l).trace = (n:ℂ) := by obtain ⟨t,rfl'⟩ := he l; rw [rfl',hg,if_pos rfl]
    rw [scaledMass]
    refine (mul_le_mul_of_nonneg_left (disp e f A D E s hs hc h1 h2) (by norm_num : (0:ℝ)≤2)).trans_lt
      (hdisp.trans_eq ?_)
    linear_combination (norm := ring) -(n:ℝ)*energy A*hs
  · intro U hu t i j l hi hj
    let Z := U.submatrix e.symm e.symm
    have pu : U = pull e Z := by ext x y; simp [pull,Z]
    have px : Uᴴ = pull e Zᴴ := by rw [pu]; rfl
    have z0 (k : T) (r : J) : (Zᴴ*del (A k)*Z) r r=0 := by
      have w := hu (f.symm k) (e.symm r)
      have v : Matrix.of (QFlat.off (liftFam e f s A (f.symm k))) = (s:ℂ) • pull e (del (A k)) := by
        ext x y
        by_cases h : x=y <;> simp [QFlat.off,liftFam,pull,del,h]
      rw [v,px,pu,Matrix.mul_smul,Matrix.smul_mul,pull_mul,pull_mul] at w
      simpa [pull,hz] using w
    have h0 := hrigid Z z0 (f t) (e i) (e j) (e l) (by simpa [Z]) (by simpa [Z])
    simp [liftFam,pull,h0]
end
end QCarry

namespace QTile
open Matrix Complex Finset QWindow QGuard QCarry
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def w : K → ℝ := ![17,17,17,11]
def v : K → ℝ := ![89,89,89,77]
def wk (G : Type) : Sites G → ℝ := fun i => w i.2
def vk (σ : G → ℝ) : Sites G → ℝ := fun i => σ i.1 * v i.2
lemma wk_ne (i : Sites G) : wk G i ≠ 0 := by
  rcases i with ⟨g,i⟩; fin_cases i <;> norm_num [wk,w,Matrix.cons_val]
lemma vk_ne (σ : G → ℝ) (h : ∀ g, σ g ^2=1) (i : Sites G) : vk σ i ≠ 0 := by
  rcases i with ⟨g,i⟩
  have hg : σ g ≠ 0 := fun z => by simpa [z] using h g
  fin_cases i <;> norm_num [vk,v,Matrix.cons_val,hg]


end
end QTile

namespace QTile
open Matrix Complex Finset QWindow QGuard QCarry
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma signsBy {A : Type} [Fintype A] (e : G ≃ Fin 2 × A) :
    ∃ σ : G → ℝ, (∀ g, σ g ^2 = 1) ∧ ∑ g, σ g = 0 := by
  let z : Fin 2 × A → ℝ := fun i => if i.1=0 then 1 else -1
  refine ⟨fun g => z (e g),fun g => ?_,?_⟩
  · by_cases e0 : (e g).1=0 <;> simp [z,e0]
  · rw [e.sum_comp z,Fintype.sum_prod_type,Fin.sum_univ_two]
    simp [z]

lemma signs (h : Fintype.card G=16384) :
    ∃ σ : G → ℝ, (∀ g, σ g ^2 = 1) ∧ ∑ g, σ g = 0 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 16384=2*m := ⟨8192,by decide⟩
  have eq : Fintype.card G = Fintype.card (Fin 2 × Fin m) := by
    rw [h,hm,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact signsBy (Fintype.equivOfCardEq eq)
end
end QTile

namespace QTile
open Matrix Complex Finset QWindow QGuard QCarry
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

attribute [local simp] unequal01 unequal02 unequal03 unequal10 unequal12 unequal13 unequal20 unequal21 unequal23 unequal30 unequal31 unequal32
lemma symP (H : Z) (hz : Hᴴ=H) (r : ∀ i j, conj (H i j) = H i j)
    (i j : Sites G) : rep G H j i = rep G H i j := by
  have e : H j.2 i.2 = H i.2 j.2 := by
    simpa only [conjTranspose_apply,Complex.star_def,r] using
      congrArg (fun M : Z => M i.2 j.2) hz
  simp only [rep,of_apply,e,eq_comm]

lemma ortho (s : G → ℝ) (H : Z) (f : K → ℝ)
    (h : (H * bar f).trace = 0) :
    (rep G H * bar (fun i : Sites G => s i.1 * f i.2)).trace = 0 := by
  have z (g : G) (i j : K) :
      bar (fun x : Sites G => s x.1 * f x.2) (g,j) (g,i) = (s g:ℂ)^2 * bar f j i := by
    by_cases ij : j=i <;> simp [bar,del,out,ij] <;> ring
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply, Fintype.sum_prod_type,rep,of_apply,
    ite_mul,zero_mul]
  simp [z]
  apply sum_eq_zero
  intro g _
  have q : (∑ i, ∑ j, H i j * ((s g:ℂ)^2 * bar f j i)) = (s g:ℂ)^2 * (H * bar f).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [q,h,mul_zero]

lemma orthB : (rep G (P B) * bar (wk G)).trace = 0 := by
  have h : (P B * bar w).trace = 0 := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_four]
    norm_num [P, B,bar,del,out,w,Matrix.cons_val,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]
    ring
  unfold wk
  simpa only [one_mul] using ortho (fun _ : G => 1) (P B) w h
lemma orthC (σ : G → ℝ) : (rep G (P C) * bar (vk σ)).trace = 0 := by
  apply ortho σ (P C) v
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_four]
  norm_num [P,C,bar,del,out,v,Matrix.cons_val,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]
  ring


end
end QTile

namespace QTile
open Matrix Complex Finset QWindow QGuard QCarry
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma ob (σ : G → ℝ) (hz : ∑ g, σ g = 0) (t : Sites G) :
    (spread t * (out (wk G) (vk σ))ᴴ).trace = 0 := by
  rw [outH]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply, Fintype.sum_prod_type,
    spread,of_apply,out,vk,wk,ite_mul,zero_mul]
  have eq (g h : G) : g+h=t.1 ↔ g=t.1-h := eq_sub_iff_add_eq.symm
  conv_lhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
    enter [2,h]
    rw [sum_comm]
  simp only [eq,Fintype.sum_ite_eq',Complex.ofReal_mul]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← mul_sum,← sum_mul,← sum_mul,← Complex.ofReal_sum,hz]
  simp


end
end QTile

namespace QTile
open Matrix Complex Finset QWindow QGuard QCarry
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma spreadNorm (hc : Fintype.card G=16384) (t r : Sites G) :
    (bridge (spread t) * bridge (spread r)).trace =
      if t=r then 131072 else 0 := by
  rcases t with ⟨d,a⟩
  rcases r with ⟨e,b⟩
  rw [bij,Fintype.sum_prod_type]
  have eq (g : G) :
      ∑ i, ∑ j : Sites G, (spread (d,a) (g,i) j * conj (spread (e,b) (g,i) j) +
        conj (spread (d,a) (g,i) j) * spread (e,b) (g,i) j) =
      if (d,a)=(e,b) then (8:ℂ) else 0 := by
    by_cases h : d=e
    · subst e
      have he (k : G) : g+k=d ↔ k=d-g := eq_sub_iff_add_eq'.symm
      simp only [Fintype.sum_prod_type,Prod.mk.injEq,true_and,he,spread,of_apply]
      rw [← localGram]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single_of_mem (d-g) (mem_univ _)]
      · simp
      · intro k _ hk; simp [hk]
    · rw [if_neg (fun v => h (Prod.mk.inj v).1)]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      simp only [spread,of_apply]
      split_ifs <;> first | (exfalso; exact h (by first | grind | assumption)) | simp
  simp_rw [eq]
  split <;> norm_num [hc]
end
end QTile

namespace QTile
open Matrix Complex Finset QWindow QGuard QCarry QMask
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Type} [Fintype S] [DecidableEq S]
variable (L : Links S (Sites G)) (σ : G → ℝ)
abbrev Idx (G S : Type) := Unit ⊕ Sites G ⊕ K ⊕ S
def rest : K ⊕ S → Full G := Sum.elim (units (wk G) (vk σ)) (masks L)
def allM : Idx G S → Full G := team (rep G (P B)) (rep G (P C)) spread (rest L σ)
def skip (σ : G → ℝ) : Unit ⊕ K → Full G :=
  Sum.elim (fun _ => twin (rep G (P B)) (rep G (P C))) (units (wk G) (vk σ))
lemma hollow (l : K ⊕ S) (i : Both G) : rest L σ l i i = 0 := by
  rcases l with k|s
  · simp [rest,units,gd]
  · cases i <;> simp [rest,masks,twin,fixed]
lemma keep (i : Both G) : cov (allM L σ) i = cov (good L) i + cov (skip σ) i := by
  ext j k
  simp only [Matrix.add_apply,cov_apply,Fintype.sum_sum_type,allM,good,skip,team,rest,
    Sum.elim_inl,Sum.elim_inr]
  abel
lemma skip_mem (l : Unit ⊕ K) : ∃ t, skip σ l = allM L σ t := by
  rcases l with i|j
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inr (.inl j)),rfl⟩
lemma hermAll (t : Idx G S) : (allM L σ t)ᴴ = allM L σ t := by
  rcases t with _|i|i|s
  · exact twinH _ _ (repH _ pHerm.1) (repH _ pHerm.2)
  · exact bridgeH _
  · change (units _ _ _)ᴴ = units _ _ _
    simp [units,gh]
  · exact twinH _ _ (mh L s) (mh L s)
lemma diag1 (i : Sites G) : rep G (P B) i i = (a:ℂ) := by simp [rep,(pDiag _).1]
lemma diag2 (i : Sites G) : rep G (P C) i i = -(a:ℂ) := by simp [rep,(pDiag _).2]
lemma traceAll (t : Idx G S) : (allM L σ t).trace = 0 := by
  rcases t with _|i|l
  · change (twin (rep G (P B)) (rep G (P C))).trace = 0
    simp [twin,btrace,Matrix.trace,diag1,diag2]
  · change (bridge (spread i)).trace = 0
    simp [bridge,btrace]
  · change (rest L σ l).trace=0
    simp [Matrix.trace,hollow]
lemma gramAll (hc : Fintype.card G=16384) (hs : ∀ g, σ g ^2=1) (hz : ∑ g, σ g=0)
    (i j : Idx G S) : (allM L σ i * allM L σ j).trace = if i=j then 131072 else 0 := by
  have sj : Fintype.card (Sites G)=65536 := by simp [Sites,hc]
  have s : (rep G (P B) * rep G (P B)).trace + (rep G (P C) * rep G (P C)).trace=131072 := by
    rw [repTrace,repTrace,← mul_add,pGram,hc]; norm_num
  exact totals _ _ spread L _ _ wk_ne (vk_ne σ hs) sj
    (symP _ pHerm.1 (by intros; simp [P])) (symP _ pHerm.2 (by intros; simp [P]))
    orthB (orthC σ) (ob σ hz) s (spreadNorm hc) i j

lemma rigid (hc : Fintype.card G=16384) (hs : ∀ g, σ g ^2=1) (U : Full G)
    (h : ∀ t i, (Uᴴ * del (allM L σ t) * U) i i=0)
    (t : Idx G S) (i j l : Both G) (hi : U i l ≠ 0) (hj : U j l ≠ 0) :
    allM L σ t i i = allM L σ t j j := by
  have ij : ∃ i j : Sites G, i≠j := by
    have hJ : 1<Fintype.card (Sites G) := by simp [Sites,hc]
    haveI := Fintype.one_lt_card_iff_nontrivial.mp hJ
    exact exists_pair_ne _
  have base (k : K) : (Uᴴ * guard (wk G) (vk σ) k * U) l l=0 := by
    have z : (Uᴴ * del (units (wk G) (vk σ) k) * U) l l=0 := h (.inr (.inr (.inl k))) l
    have fixed : del (units (wk G) (vk σ) k) = units (wk G) (vk σ) k := by
      ext x y; by_cases e : x=y <;> simp [del,e,units,gd]
    have nz := (pos _ (gh _ _ k) (gn _ _ wk_ne (vk_ne σ hs) ij k)).1.ne'
    rw [fixed,units,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (ofReal_ne_zero.mpr nz)
  have dis := noMix _ _ wk_ne (vk_ne σ hs) U l base
  rcases t with z|z|z
  · cases i <;> cases j <;>
      simp only [allM,team,Sum.elim_inl,twin,fromBlocks_apply₁₁,fromBlocks_apply₂₂,diag1,diag2]
    · exact (dis.elim (fun d => hi (d _)) (fun d => hj (d _))).elim
    · exact (dis.elim (fun d => hj (d _)) (fun d => hi (d _))).elim
  · cases i <;> cases j <;> rfl
  · exact (hollow L σ z i).trans (hollow L σ z j).symm

lemma fullEnergy (hc : Fintype.card G=16384) :
    energy (allM L σ) = 131072 * a^2 := by
  rw [allM,mass _ _ _ _ (hollow L σ),twin,charge_split]
  simp only [charge,diag1,diag2,normSq_neg,normSq_ofReal,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Sites G) = 65536 by simp [Sites,hc]]
  push_cast; ring
end
end QTile

namespace QTile
open Matrix Complex Finset QWindow QGuard QCarry QMask
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma witness {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (hc : Fintype.card G=16384)
    {n : ℕ} (hn : n=131072) :
    ∃ X : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (X i).IsHermitian) ∧ (∀ i, (X i).trace = 0) ∧
    (∀ i j, (X i * X j).trace = if i=j then 1 else 0) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (Fin n) (Fin n) ℂ,
      Uᴴ * U = 1 → (∑ i, ∑ j, normSq ((U - 1) i j)) < ε →
      QFlat.diagMass X ≤ QFlat.diagMass (QFlat.changeBasis X U)) ∧
    2 * qubit_row_dispersion X < (n:ℝ)^2 * QFlat.diagMass X ∧
    ∀ U : Matrix (Fin n) (Fin n) ℂ,
      (∀ t i, (Uᴴ * Matrix.of (QFlat.off (X t)) * U) i i = 0) →
      ∀ t i j l, U i l ≠ 0 → U j l ≠ 0 → X t i i = X t j j := by
  have hj : Fintype.card (Sites G) = 65536 := by norm_num [Sites,hc]
  obtain ⟨s,hs,⟨L⟩⟩ := getLinks hj
  have hcard : Fintype.card (↥s) = 65530 := (Fintype.card_coe _).trans hs
  obtain ⟨σ,hσ,zσ⟩ := signs hc
  have e : Fintype.card (Fin n) = Fintype.card (Both G) := by
    rw [Fintype.card_fin,hn,Fintype.card_sum,hj]
  have f : Fintype.card (Fin (n-1)) = Fintype.card (Idx G (↥s)) := by
    rw [Fintype.card_fin,hn,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
      Fintype.card_unit,hj,hcard,Fintype.card_fin]
  apply argue (Fintype.equivOfCardEq e) (Fintype.equivOfCardEq f) (by omega)
    (allM L σ) (good L) (skip σ) (hermAll L σ) (traceAll L σ) _ (keep L σ)
    (skip_mem L σ) _ _ (rigid L σ hc hσ)
  · intro i j; rw [gramAll L σ hc hσ zσ, hn]; norm_num
  · exact QWindow.suffice a _ _ _ _ diag1 diag2 (hollow L σ) strict
  · rw [fullEnergy L σ hc, hn, Fintype.card_sum, Fintype.card_unit,Fintype.card_fin]
    have bd := bound L hc hcard
    norm_num at bd ⊢
    exact bd
end
end QTile

theorem qubit_two_class_row_deficit_witness {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (hc : Fintype.card G=16384)
    {n : ℕ} (hn : n=131072) :
    ∃ X : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (X i).IsHermitian) ∧ (∀ i, (X i).trace = 0) ∧
    (∀ i j, (X i * X j).trace = if i=j then 1 else 0) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → (∑ i, ∑ j, Complex.normSq ((U - 1) i j)) < ε →
      QFlat.diagMass X ≤ QFlat.diagMass (QFlat.changeBasis X U)) ∧
    2 * qubit_row_dispersion X < (n:ℝ)^2 * QFlat.diagMass X ∧
    ∀ U : Matrix (Fin n) (Fin n) ℂ,
      (∀ t i, (U.conjTranspose * Matrix.of (QFlat.off (X t)) * U) i i = 0) →
      ∀ t i j l, U i l ≠ 0 → U j l ≠ 0 → X t i i = X t j j := by exact QTile.witness hc hn
