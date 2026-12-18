import AFTD.Prelude
import AFTD.Kb.Tcs.QubitFourByFourCrossVariations
import AFTD.Kb.Tcs.QubitDiagonalLocalMinimumTwoBlocks
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# qubit_repeated_blocks_strict_cross_variation

Topic: quantum   Node: ed02598c18e6

Provenance: helper lemma. OP-3544. IN-2261, testing the proposed local escape implication for the row-dispersion approach to the critical scalar compression problem motivated by arXiv:2612.14414 equation (3). Experiments 67017, 67019, 67023, 67024 and 67026.

Repeat the two four by four blocks on a finite abelian group G, with four cross patterns per group element linking two copies whose indices sum to that element. The score at the identity is strictly positive for every nonzero cross variation X paired with −Xᴴ.
-/

namespace QTile
open Matrix Complex Finset QWindow
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
abbrev Sites (G : Type) := G × K
abbrev Block (G : Type) := Matrix (Sites G) (Sites G) ℂ
abbrev Both (G : Type) := Sites G ⊕ Sites G
abbrev Full (G : Type) := Matrix (Both G) (Both G) ℂ

def rep (G : Type) [DecidableEq G] (H : Z) : Block G :=
  Matrix.of fun i j => if i.1=j.1 then H i.2 j.2 else 0
def spread (k : Sites G) : Block G :=
  Matrix.of fun i j => if i.1+j.1=k.1 then V k.2 i.2 j.2 else 0
def cut (X : Block G) (g h : G) : Z :=
  Matrix.of fun i j => X (g,i) (h,j)

lemma repH (H : Z) (h : Hᴴ=H) : (rep G H)ᴴ = rep G H := by
  ext ⟨g,i⟩ ⟨d,j⟩
  simp only [rep,conjTranspose_apply,of_apply]
  split_ifs with a b c
  · exact congrArg (fun M : Z => M i j) h
  · exact (b a.symm).elim
  · exact (a c.symm).elim
  · exact star_zero _

lemma repTrace (H D : Z) :
    (rep G H * rep G D).trace = Fintype.card G * (H*D).trace := by
  simp [rep,Matrix.trace, Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

lemma repQuad (H : Z) (X : Block G) :
    (Xᴴ * rep G H * X).trace.re = ∑ g, ∑ h, ((cut X g h)ᴴ * H * (cut X g h)).trace.re := by
  simp only [Matrix.trace,diag_apply, Matrix.mul_apply,conjTranspose_apply,rep,of_apply,
    Fintype.sum_prod_type,cut,mul_ite,mul_zero,sum_ite_eq',sum_ite_eq,Complex.re_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  simp

lemma repQuadC (H : Z) (X : Block G) :
    ((-Xᴴ)ᴴ * rep G H * (-Xᴴ)).trace.re =
      ∑ g, ∑ h, ((-(cut X g h)ᴴ)ᴴ * H * (-(cut X g h)ᴴ)).trace.re := by
  rw [repQuad,sum_comm]
  have h (g d : G) : cut (-Xᴴ) d g = -(cut X g d)ᴴ := by ext; rfl
  simp_rw [h]

lemma dleft (X : Block G) (t : G) (j : K) :
    diagSq (spread (t,j) * (-Xᴴ)) = ∑ g, diagSq (V j * (-(cut X g (t-g))ᴴ)) := by
  have eq (g : G) (i : K) :
      (spread (t,j) * (-Xᴴ)) (g,i) (g,i) = (V j * (-(cut X g (t-g))ᴴ)) i i := by
    simp [spread,Matrix.mul_apply, Fintype.sum_prod_type,cut,ite_mul,
      show ∀ h : G, g+h=t ↔ h=t-g by intro; exact eq_sub_iff_add_eq'.symm]
  simp only [diagSq,Fintype.sum_prod_type,eq]

lemma dright (X : Block G) (t : G) (j : K) :
    diagSq (Xᴴ * spread (t,j)) = ∑ h, diagSq ((cut X (t-h) h)ᴴ * V j) := by
  have eq (h : G) (i : K) :
      (Xᴴ * spread (t,j)) (h,i) (h,i) = ((cut X (t-h) h)ᴴ * V j) i i := by
    simp [spread,Matrix.mul_apply, Fintype.sum_prod_type,cut,mul_ite,
      show ∀ g : G, g+h=t ↔ g=t-h by intro; exact eq_sub_iff_add_eq.symm]
  simp only [diagSq,Fintype.sum_prod_type,eq]

lemma slide (f : G → G → ℝ) :
    (∑ t, ∑ g, f g (t-g)) = ∑ g, ∑ h, f g h := by
  rw [sum_comm]
  exact sum_congr rfl fun g _ => (Equiv.subRight g).sum_comp (f g)

lemma whole (X : Block G) :
    score a (rep G (P B)) (rep G (P C)) spread 1 1 X (-Xᴴ) =
    ∑ g, ∑ h, score a (P B) (P C) V 1 1 (cut X g h) (-(cut X g h)ᴴ) := by
  rw [score,repQuadC,repQuad]
  simp only [score,conjTranspose_one,Matrix.one_mul,Matrix.mul_one, Fintype.sum_prod_type,
    dleft,dright,sum_sub_distrib,sum_add_distrib,mul_sub,mul_sum]
  congr 1
  rw [sum_comm, sum_comm (f:=fun t j => ∑ h, diagSq ((cut X (t-h) h)ᴴ * V j))]
  have e (f : G → G → K → ℝ) :
      (∑ j, ∑ g, ∑ h, f g h j) = ∑ g, ∑ h, ∑ j, f g h j := by
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_comm
  congr 1
  · rw [← e (fun g h j => diagSq (V j * (-(cut X g h)ᴴ)))]
    exact sum_congr rfl fun j _ => slide (fun g h => diagSq (V j * (-(cut X g h)ᴴ)))
  · rw [← e (fun g h j => diagSq ((cut X g h)ᴴ * V j))]
    refine sum_congr rfl fun j _ => ?_
    exact (slide (fun h g => diagSq ((cut X g h)ᴴ * V j))).trans sum_comm

lemma strict (X : Block G) (hx : X ≠ 0) :
    0 < score a (rep G (P B)) (rep G (P C)) spread 1 1 X (-Xᴴ) := by
  rw [whole]
  apply lt_of_lt_of_le _ (sum_le_sum fun g _ => sum_le_sum fun h _ => finite_score (cut X g h))
  have v (Y : Z) : size (reT Y) + size (imT Y) = ∑ i, ∑ j, normSq (Y i j) := by
    simp only [size,reT,imT,of_apply,Complex.normSq_apply,sq,sum_add_distrib]
  have ex : ∃ g h i j, X (g,i) (h,j) ≠ 0 := by
    by_contra! h
    exact hx (Matrix.ext fun ⟨g,i⟩ ⟨d,j⟩ => h g d i j)
  obtain ⟨g,d,i,j,h⟩ := ex
  simp_rw [v,cut,of_apply]
  have hn (g d : G) (i : K) : 0 ≤ ∑ j, normSq (X (g,i) (d,j)) :=
    sum_nonneg fun _ _ => normSq_nonneg _
  apply sum_pos' (fun g _ => sum_nonneg fun d _ =>
    div_nonneg (sum_nonneg fun i _ => hn g d i) (by norm_num))
  refine ⟨g,mem_univ _,sum_pos' (fun d _ =>
    div_nonneg (sum_nonneg fun i _ => hn g d i) (by norm_num)) ?_⟩
  refine ⟨d,mem_univ _,div_pos ?_ (by norm_num)⟩
  exact sum_pos' (fun i _ => hn g d i) ⟨i,mem_univ _,
    sum_pos' (fun _ _ => normSq_nonneg _) ⟨j,mem_univ _,Complex.normSq_pos.mpr h⟩⟩

end
end QTile

theorem qubit_repeated_blocks_strict_cross_variation {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : QTile.Block G) (hx : X ≠ 0) :
    0 < QWindow.score QTile.a (QTile.rep G (QTile.P QTile.B)) (QTile.rep G (QTile.P QTile.C))
      QTile.spread 1 1 X (-X.conjTranspose) := by exact QTile.strict X hx
