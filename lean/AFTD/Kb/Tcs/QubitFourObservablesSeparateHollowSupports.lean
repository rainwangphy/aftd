import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRowDispersionAfterDiscardingObservables
import AFTD.Kb.Tcs.QubitDiagonalLocalMinimumTwoBlocks
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# qubit_four_observables_separate_hollow_supports

Topic: quantum   Node: bd9d93ca8e97

Provenance: helper lemma. OP-3544. IN-2261, testing the proposed local escape implication for the row-dispersion approach to the critical scalar compression problem motivated by arXiv:2612.14414 equation (3). Experiments 67017, 67019, 67023, 67024 and 67026.

Let u and v be real weight vectors with no zero coordinates. Use the two real rank-one matrices uuᵀ and vvᵀ on separate blocks with their diagonals erased, and the two Hermitian matrices with upper right blocks uvᵀ and iuvᵀ respectively, zero diagonal blocks. If a column has expectation zero for all four matrices then it vanishes on one block.
-/

namespace QGuard
open Matrix Complex Finset QWindow QCarry
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {J : Type} [Fintype J] [DecidableEq J]
local notation "Sq" => Matrix J J ℂ
local notation "Big" => Matrix (J ⊕ J) (J ⊕ J) ℂ
local notation "Vec" => J → ℂ

def out (u v : J → ℝ) : Sq := Matrix.of fun i j => (u i:ℂ)*v j
def bar (u : J → ℝ) : Sq := del (out u u)
def guard (u v : J → ℝ) : Fin 4 → Big :=
  ![twin (bar u) 0,twin 0 (bar v),bridge (out u v),bridge (I • out u v)]
def ev (u : J → ℝ) (x : Vec) := ∑ i, (u i:ℂ)*x i
def pair (x : Vec) (M : Sq) (y : Vec) := ∑ i, ∑ j, conj (x i) * M i j * y j

lemma barH (u : J → ℝ) : (bar u)ᴴ = bar u := by
  ext i j; by_cases h : i=j
  · subst j; simp [bar,del]
  · simp [bar,del,h,Ne.symm h,out,mul_comm]
lemma barS (u : J → ℝ) (i j : J) : bar u j i = bar u i j := by
  simp [bar,del,out,eq_comm,mul_comm]
lemma outH (u v : J → ℝ) : (out u v)ᴴ = out v u := by
  ext; simp [out,mul_comm]
lemma twinH (M N : Sq) (h : Mᴴ=M) (k : Nᴴ=N) : (twin M N)ᴴ=twin M N := by
  simp [twin,fromBlocks_conjTranspose,h,k]
lemma bridgeH (M : Sq) : (bridge M)ᴴ=bridge M := by
  simp [bridge,fromBlocks_conjTranspose]
lemma gh (u v : J → ℝ) (k : Fin 4) : (guard u v k)ᴴ = guard u v k := by
  fin_cases k
  · exact twinH _ _ (barH _) conjTranspose_zero
  · exact twinH _ _ conjTranspose_zero (barH _)
  · exact bridgeH _
  · exact bridgeH _
lemma gd (u v : J → ℝ) (k : Fin 4) (i : J ⊕ J) : guard u v k i i = 0 := by
  fin_cases k <;> cases i <;> try rfl
  all_goals simp [guard,twin,bridge,bar,del,Matrix.cons_val]
lemma gn (u v : J → ℝ) (hu : ∀ i, u i≠0) (hv : ∀ i, v i≠0)
    (ij : ∃ i j : J, i≠j) (k : Fin 4) : guard u v k ≠ 0 := by
  obtain ⟨i,j,h⟩ := ij
  intro e
  fin_cases k
  · have g : bar u i j = 0 := congrArg (fun M : Big => M (.inl i) (.inl j)) e
    simp [bar,del,out,h,hu] at g
  · have g : bar v i j = 0 := congrArg (fun M : Big => M (.inr i) (.inr j)) e
    simp [bar,del,out,h,hv] at g
  · have g : out u v i j = 0 := congrArg (fun M : Big => M (.inl i) (.inr j)) e
    simp [out,hu,hv] at g
  · have g : (I • out u v) i j = 0 := congrArg (fun M : Big => M (.inl i) (.inr j)) e
    simp [out,hu,hv] at g

lemma pair_out (u v : J → ℝ) (x y : Vec) : pair x (out u v) y = conj (ev u x) * ev v y := by
  simp only [pair,out,of_apply,ev,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma entry (U : Big) (l : J ⊕ J) (A B C D : Sq) :
    let x := fun i => U (.inl i) l
    let y := fun i => U (.inr i) l
    (Uᴴ * fromBlocks A B C D * U) l l =
      pair x A x + pair x B y + (pair y C x + pair y D y) := by
  intro x y
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    mul_add,mul_sum,sum_add_distrib,pair,x,y,mul_assoc]
  abel

lemma pair_zero (x y : Vec) : pair x 0 y = 0 := by simp [pair]
lemma pair_smul (z : ℂ) (M : Sq) (x y : Vec) : pair x (z • M) y = z * pair x M y := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma vanish (u : J → ℝ) (hu : ∀ i, u i≠0) (x : Vec) (h : pair x (bar u) x = 0)
    (he : ev u x = 0) : ∀ i, x i = 0 := by
  have t : pair x (out u u) x = pair x (bar u) x + ∑ i, (↑(normSq ((u i:ℂ)*x i)):ℂ) := by
    simp only [pair,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have z (j : J) : conj (x i) * out u u i j * x j =
        conj (x i) * bar u i j * x j +
          if i=j then (↑(normSq ((u i:ℂ)*x i)):ℂ) else 0 := by
      by_cases ij : i=j
      · subst j
        rw [if_pos rfl, normSq_eq_conj_mul_self]
        simp [bar,del,out]
        ring
      · simp [bar,del,ij]
    simp [z,sum_add_distrib]
  rw [pair_out,he,h,map_zero,mul_zero,zero_add,← Complex.ofReal_sum] at t
  have ht := Complex.ofReal_eq_zero.mp t.symm
  intro i
  have f := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun j _ => normSq_nonneg ((u j:ℂ)*x j))).mp ht i (mem_univ _)
  simpa [hu] using f

lemma noMix (u v : J → ℝ) (hu : ∀ i, u i≠0) (hv : ∀ i, v i≠0)
    (U : Big) (l : J ⊕ J) (h : ∀ k, (Uᴴ * guard u v k * U) l l = 0) :
    (∀ i, U (.inl i) l = 0) ∨ (∀ i, U (.inr i) l = 0) := by
  let x := fun i => U (.inl i) l
  let y := fun i => U (.inr i) l
  have h1 : pair x (bar u) x = 0 := by
    have q : (Uᴴ * twin (bar u) 0 * U) l l = 0 := h 0
    simpa only [twin,entry,pair_zero,add_zero] using q
  have h2 : pair y (bar v) y = 0 := by
    have q : (Uᴴ * twin 0 (bar v) * U) l l = 0 := h 1
    simpa only [twin,entry,pair_zero,zero_add,add_zero] using q
  have h3 : (Uᴴ * bridge (out u v) * U) l l = 0 := h 2
  have h4 : (Uᴴ * bridge (I • out u v) * U) l l = 0 := h 3
  simp only [bridge,entry,pair_zero,add_zero,zero_add,conjTranspose_smul,outH,pair_smul,
    Complex.star_def,Complex.conj_I] at h3 h4
  have e : I * pair x (out u v) y = 0 := by
    unfold x y
    linear_combination (norm := ring) (I*h3+h4)/2
  rw [pair_out] at e
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left I_ne_zero) with left|right
  · exact Or.inl (vanish u hu x h1 (by simpa using left))
  · exact Or.inr (vanish v hv y h2 right)
end
end QGuard

theorem qubit_four_observables_separate_hollow_supports {J : Type} [Fintype J] [DecidableEq J] (u v : J → ℝ)
    (hu : ∀ i, u i≠0) (hv : ∀ i, v i≠0)
    (U : Matrix (J ⊕ J) (J ⊕ J) ℂ) (l : J ⊕ J)
    (h : ∀ k, (U.conjTranspose * QGuard.guard u v k * U) l l = 0) :
    (∀ i, U (.inl i) l = 0) ∨ (∀ i, U (.inr i) l = 0) := by exact QGuard.noMix u v hu hv U l h
