import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252MonicZonalProducts

/-!
# op4252_compact_quadrature

Topic: combinatorics   Node: 1e3060eeb836

Provenance: helper lemma. OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Use the monic zonal basis P_i, its endpoint values h_i and angular square masses m_i. Take d≥5 and n≥4 with n²≤2d. Put K equal to the sum of h_i²/m_i for i<n. Suppose α≥0, t²≤1/n, |v|h_n/m_n≤2, α(K+h_n²/m_n)<1 and v(1−αK)=α(h_(n+1)+t h_n). There is a nonnegative rule W on n+1 real nodes, every positive-weight node satisfying x²≤512/n, such that W(P_i P_j)=δ_ij m_i−α h_i h_j through i,j≤n. Moreover W(P_n P_(n+1))=v h_n−t m_n−α h_n h_(n+1), and W(P_(n+1)²)=−t W(P_n P_(n+1))+v α h_(n+1) K.
-/

namespace CompactRule
open Matrix Finset
open scoped MatrixOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

lemma simultaneous {ι : Type} [Fintype ι] [DecidableEq ι] (G H : Matrix ι ι ℝ)
    (hg : G.PosDef) (hh : H.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (x : ι → ℝ),
      Uᴴ * U = G ∧ Uᴴ * diagonal x * U = H ∧
      ∀ y : ι → ℝ, (∀ i, ∑ j, U j i * y j = 0) → ∀ l, y l = 0 := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hb
  have bu : IsUnit B := isUnit_of_mul_isUnit_right (hb ▸ hg.isUnit : IsUnit (Bᴴ*B))
  let W := B⁻¹
  have wi : W*B = 1 := Matrix.nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp bu)
  have hs : (Wᴴ*H*W).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hh.eq,mul_assoc]
  let E := hs.eigenvectorUnitary
  let U := (E : Matrix ι ι ℝ)ᴴ * B
  have ug : Uᴴ * U = G := by
    unfold U
    rw [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc,← mul_assoc (E : Matrix ι ι ℝ),
      show (E : Matrix ι ι ℝ) * (E : Matrix ι ι ℝ)ᴴ = 1 from E.property.2,one_mul,hb]
  refine ⟨U,hs.eigenvalues,ug,?_,?_⟩
  · have e : Wᴴ*H*W = (E : Matrix ι ι ℝ) * diagonal hs.eigenvalues * (E : Matrix ι ι ℝ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,E,Function.comp_def] using
        hs.spectral_theorem
    calc
      _ = Bᴴ * (Wᴴ*H*W) * B := by
        conv => rhs; rw [e]
        unfold U
        rw [conjTranspose_mul,conjTranspose_conjTranspose]
        simp only [mul_assoc]
      _ = H := by
        rw [← mul_assoc,← mul_assoc,← conjTranspose_mul,wi,conjTranspose_one,one_mul,
            mul_assoc,wi,mul_one]
  · intro y hy l
    have un : IsUnit Uᴴ := isUnit_of_mul_isUnit_left (ug.symm ▸ hg.isUnit : IsUnit (Uᴴ*U))
    have eq : Uᴴ *ᵥ y = Uᴴ *ᵥ 0 := by
      rw [mulVec_zero]
      ext i
      simpa [mulVec,dotProduct] using hy i
    exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr un eq) l

lemma positive {ι : Type} [Fintype ι] [DecidableEq ι] (m e : ι → ℝ) (α : ℝ)
    (hm : ∀ i, 0 < m i) (ha : 0 ≤ α) (hα : α * (∑ i, e i ^ 2 / m i) < 1) :
    (Matrix.of fun i j => (if i=j then m i else 0) - α * e i * e j).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [conjTranspose_apply,star_trivial,of_apply]
    by_cases h : i=j
    · subst j; rfl
    · rw [if_neg h,if_neg (Ne.symm h)]; ring
  intro u hu
  let y := ∑ i, e i * u i
  let S := ∑ i, m i * (u i)^2
  have sp : 0 < S := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    change u i ≠ 0 at hi
    exact sum_pos' (fun j _ => mul_nonneg (hm j).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (hm i) (sq_pos_of_ne_zero hi)⟩
  have r : y^2 ≤ (∑ i, e i ^ 2 / m i) * S := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => div_nonneg (sq_nonneg _) (hm i).le
    · exact fun i _ => mul_nonneg (hm i).le (sq_nonneg _)
    · intro i _
      have := hm i
      field_simp
      <;> exact le_of_eq (by ring)
  have ep : 0 < S - α*y^2 := sub_pos.mpr (calc
    _ ≤ α * ((∑ i, e i ^ 2 / m i) * S) := mul_le_mul_of_nonneg_left r ha
    _ < S := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left sp hα)
  refine lt_of_lt_of_eq ep ?_
  symm
  simp only [dotProduct,mulVec,of_apply,Pi.star_apply,star_trivial,sub_mul,ite_mul,zero_mul,
    sum_sub_distrib,sum_ite_eq,mem_univ,if_true,mul_assoc,← mul_sum]
  unfold S y
  conv => rhs; rw [sq (∑ i, e i*u i),← mul_assoc α,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring
end
end CompactRule

namespace CompactRule
open EvenZonal Matrix Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
def K (d n : ℕ) := ∑ i ∈ range n, h d i ^ 2 / mass d i
def G (d : ℕ) (α : ℝ) (i j : ℕ) :=
  (if i=j then mass d i else 0) - α*h d i*h d j
def H (d n : ℕ) (α t v : ℝ) (i j : ℕ) :=
  (if i+1=j then mass d j else 0) + (if j+1=i then mass d i else 0)
    - α*h d i*h d j + if i=n ∧ j=n then v*h d n-t*mass d n else 0

lemma columns {d n : ℕ} (hd : 5 ≤ d) (α t v : ℝ) (ha : 0 ≤ α) (small : α*K d (n+1) < 1) :
    ∃ (U : ℕ → Fin (n+1) → ℝ) (x : Fin (n+1) → ℝ),
      (∀ i ≤ n, ∀ j ≤ n, ∑ l, U i l * U j l = G d α i j) ∧
      (∀ i ≤ n, ∀ j ≤ n, ∑ l, U i l * (x l * U j l) = H d n α t v i j) ∧
      ∀ y : Fin (n+1) → ℝ, (∀ i ≤ n, ∑ l, U i l * y l = 0) → ∀ l, y l = 0 := by
  let g : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => G d α i j
  let a : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => H d n α t v i j
  have gp : g.PosDef := by
    have p := positive (fun i : Fin (n+1) => mass d i) (fun i => h d i) α
      (fun i => mpos hd i) ha (by rw [Fin.sum_univ_eq_sum_range (fun i => h d i^2 / mass d i)]; exact small)
    convert p using 1
    ext i j
    simp [g,G,Fin.ext_iff]
  have ah : a.IsHermitian := by
    ext i j
    simp only [a,conjTranspose_apply,of_apply,H,star_trivial]
    simp only [and_comm]
    ring
  obtain ⟨B,x,gB,aB,inj⟩ := simultaneous g a gp ah
  let U (i : ℕ) (l : Fin (n+1)) := if h : i ≤ n then B l ⟨i,by omega⟩ else 0
  have eq (i) (hi : i ≤ n) (l) : U i l = B l ⟨i,by omega⟩ := dif_pos hi
  refine ⟨U,x,?_,?_,?_⟩
  · intro i hi j hj
    simpa only [eq i hi,eq j hj,Matrix.mul_apply,conjTranspose_apply,star_trivial,g,of_apply]
      using congrFun (congrFun gB ⟨i,by omega⟩) ⟨j,by omega⟩
  · intro i hi j hj
    rw [mul_assoc] at aB
    simpa only [eq i hi,eq j hj,diagonal_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,mul_apply,conjTranspose_apply,star_trivial,
      a,of_apply] using congrFun (congrFun aB ⟨i,by omega⟩) ⟨j,by omega⟩
  · intro y hy
    refine inj y (fun i => ?_)
    simpa only [eq i.val (by omega)] using hy i (by omega)

lemma hstep {d : ℕ} (hd : 5 ≤ d) (j : ℕ) :
    h d j = h d (j+1)+b d j*h d (j-1) := by
  simpa only [pone hd,one_mul] using step hd j 1

lemma HG {d n : ℕ} (hd : 5 ≤ d) (α t v : ℝ) (i j : ℕ) :
    H d n α t v i j - b d j * G d α i (j-1) =
      G d α i (j+1) + if i=n ∧ j=n then v*h d n-t*mass d n else 0 := by
  unfold H G
  have e : (if i+1=j then mass d j else 0) =
      b d j * (if i=j-1 then mass d i else 0) := by
    by_cases h : i+1=j
    · subst j; simp [mass]
    rw [if_neg h]
    by_cases hz : j=0
    · subst j; simp [b,B]
    rw [if_neg (by omega : i ≠ j-1),mul_zero]
  rw [e]
  simp only [eq_comm (a:=j+1) (b:=i)]
  linear_combination -α*h d i*hstep hd j

lemma repr {d n : ℕ} (hd : 5 ≤ d) (α t v : ℝ)
    (U : ℕ → Fin (n+1) → ℝ) (x : Fin (n+1) → ℝ)
    (g : ∀ i ≤ n, ∀ j ≤ n, ∑ l, U i l * U j l = G d α i j)
    (a : ∀ i ≤ n, ∀ j ≤ n, ∑ l, U i l * (x l * U j l) = H d n α t v i j)
    (inj : ∀ y : Fin (n+1) → ℝ, (∀ i ≤ n, ∑ l, U i l * y l = 0) → ∀ l, y l = 0) :
    ∀ j ≤ n, ∀ l, U j l = U 0 l * P d j (x l) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj l
    cases j with
    | zero => simp [pzero hd]
    | succ j =>
      let y (m : Fin (n+1)) := x m*U j m-b d j*U (j-1) m-U (j+1) m
      have eq (i : ℕ) (hi : i ≤ n) : ∑ m, U i m * y m = 0 := by
        simp only [y,mul_sub,sum_sub_distrib,mul_left_comm (U i _) (b d j),← mul_sum]
        rw [a i hi j (by omega),g i hi (j-1) (by omega),g i hi (j+1) hj,
          HG hd α t v i j,if_neg (by omega : ¬(i=n ∧ j=n))]
        ring
      have u := inj y eq l
      unfold y at u
      rw [ih j (by omega) (by omega),ih (j-1) (by omega) (by omega)] at u
      linear_combination U 0 l * step hd j (x l) - u
end
end CompactRule

namespace CompactRule
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

def ker (d n : ℕ) (x : ℝ) := ∑ i ∈ range n, (h d i/mass d i) * P d i x

lemma kerG {d n : ℕ} (hd : 5 ≤ d) (α : ℝ) (i : ℕ) (hi : i ≤ n) :
    ∑ j ∈ range n, (h d j/mass d j)*G d α i j =
      (if i=n then 0 else h d i) - α*h d i*K d n := by
  have term (j : ℕ) : (h d j/mass d j)*G d α i j =
      (if i=j then h d i else 0) - α*h d i*(h d j^2/mass d j) := by
    unfold G
    split
    · subst j
      have := mpos hd i
      field_simp
    · ring
  simp only [term,sum_sub_distrib,sum_ite_eq,mem_range,← mul_sum,K]
  split_ifs <;> first | rfl | omega

def W {ι : Type} [Fintype ι] (w x : ι → ℝ) (d i j : ℕ) :=
  ∑ l, w l * (P d i (x l)*P d j (x l))

lemma rule {d n : ℕ} (hd : 5 ≤ d) (α t v : ℝ) (ha : 0 ≤ α) (small : α*K d (n+1) < 1)
    (hv : v * (1-α*K d n) = α * (h d (n+1)+t*h d n)) :
    ∃ w x : Fin (n+1) → ℝ, (∀ l, 0 ≤ w l) ∧
      (∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j) ∧
      (∀ i ≤ n, W w x d i (n+1) = G d α i (n+1) +
        if i=n then v*h d n-t*mass d n else 0) ∧
      (∀ l, w l ≠ 0 → P d (n+1) (x l)+t*P d n (x l)+v*ker d n (x l) = 0) ∧
      W w x d (n+1) (n+1) = -t * W w x d n (n+1) + v*α*h d (n+1)*K d n := by
  obtain ⟨U,x,g,a,inj⟩ := columns hd α t v ha small
  have pu := repr hd α t v U x g a inj
  let w := fun l => (U 0 l)^2
  have base (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) : W w x d i j = G d α i j := by
    rw [← g i hi j hj]
    apply sum_congr rfl
    intro l _
    rw [pu i hi,pu j hj]
    unfold w
    ring
  have last (i : ℕ) (hi : i ≤ n) : W w x d i (n+1) = G d α i (n+1) +
      if i=n then v*h d n-t*mass d n else 0 := by
    rw [← show H d n α t v i n - b d n * G d α i (n-1) =
      G d α i (n+1)+(if i=n then v*h d n-t*mass d n else 0) by simpa using HG (n:=n) hd α t v i n,
      ← a i hi n le_rfl,← base i hi (n-1) (by omega)]
    unfold W
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    rw [pu i hi,pu n le_rfl]
    unfold w
    linear_combination -(U 0 l)^2 * P d i (x l) * step hd n (x l)
  let Q := fun y => P d (n+1) y+t*P d n y+v*ker d n y
  have root (l) : w l ≠ 0 → Q (x l) = 0 := by
    intro hw
    have eq (i : ℕ) (hi : i ≤ n) : ∑ l, U i l * (U 0 l * Q (x l)) = 0 := by
      calc
        _ = W w x d i (n+1) + t * W w x d i n +
              v * (∑ j ∈ range n, (h d j / mass d j) * W w x d i j) := by
          unfold W
          simp only [mul_sum]
          rw [sum_comm (s:=range n)]
          rw [← sum_add_distrib,← sum_add_distrib]
          apply sum_congr rfl
          intro l _
          rw [pu i hi]
          unfold w Q ker
          simp only [mul_add,mul_sum]
          congr 1
          · ring
          · apply sum_congr rfl; intro j _; ring
        _ = 0 := by
          rw [last i hi,base i hi n le_rfl,
            sum_congr rfl (fun j hj => congrArg (fun y => h d j / mass d j * y)
              (base i hi j (by have := mem_range.mp hj; omega))),kerG hd α i hi]
          unfold G
          rw [if_neg (by omega : i≠n+1)]
          split
          · subst i
            linear_combination h d n * hv
          · linear_combination h d i * hv
    exact (mul_eq_zero.mp (inj _ eq l)).resolve_left (by intro h; simp [w,h] at hw)
  refine ⟨w,x,fun l => sq_nonneg _,base,last,root,?_⟩
  have eq : W w x d (n+1) (n+1) + t * W w x d n (n+1) +
      v * (∑ j ∈ range n, (h d j / mass d j) * W w x d j (n+1)) = 0 := by
    unfold W
    simp only [mul_sum]
    rw [sum_comm (s:=range n),← sum_add_distrib,← sum_add_distrib]
    apply sum_eq_zero
    intro l _
    by_cases hw : w l = 0
    · simp [hw]
    have z := root l hw
    unfold Q ker at z
    have e := congrArg (fun y => w l * (y*P d (n+1) (x l))) z
    simp only [add_mul,mul_add,sum_mul,mul_sum,zero_mul,mul_zero] at e
    convert e using 1
    congr 1
    · ring
    · apply sum_congr rfl; intro j _; ring
  have z : (∑ j ∈ range n, (h d j / mass d j) * W w x d j (n+1)) =
      -α*h d (n+1)*K d n := by
    unfold K
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [last j (by omega),if_neg (by omega : j≠n)]
    unfold G
    rw [if_neg (by omega : j≠n+1)]
    ring
  rw [z] at eq
  linear_combination eq
end
end CompactRule

namespace CompactRule
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

lemma bsmall {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d)
    (i : ℕ) (hi : i ≤ 3*n) :
    0 ≤ b d i ∧ b d i ≤ B d i ∧ B d i ≤ 8/n ∧ 1/2 ≤ A d i ∧ A d i ≤ 1 := by
  have h5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n:ℝ)^2 ≤ 2*d := by exact_mod_cast hb
  have hn' : 0 < (n:ℝ) := by linarith
  have hi' : (i:ℝ) ≤ 3*n := by exact_mod_cast hi
  have den : 0 < 2*(i:ℝ)+d-2 := by linarith
  have up (k : ℕ) : A d k ≤ 1 := by
    unfold A
    exact (div_le_iff₀ (by linarith : 0 < 2*(k:ℝ)+d-2)).mpr (by linarith)
  have bp : 0 ≤ B d i := div_nonneg (by positivity) den.le
  refine ⟨mul_nonneg bp (apos hd _).le,mul_le_of_le_one_right bp (up _),?_,?_,up i⟩
  · unfold B
    rw [div_le_div_iff₀ den hn']
    nlinarith
  · unfold A
    rw [le_div_iff₀ den]
    linarith

lemma growth {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d)
    {x : ℝ} (hx : 512/(n:ℝ) < x^2) (i : ℕ) (hi : i ≤ n) :
    0 < |P d i x| ∧ |x| * |P d i x| ≤ 2 * |P d (i+1) x| ∧
    |x| * |ker d i x| ≤ 32/n * (h d i/mass d i) * |P d i x| := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have xp : 0 < |x| := abs_pos.mpr (by intro e; rw [e,zero_pow (by decide)] at hx; linarith [div_pos (by norm_num : (0:ℝ)<512) np])
  have xg : 32/(n:ℝ) ≤ |x| := by
    have k : (32/(n:ℝ))^2 ≤ 512/n := by field_simp; linarith
    nlinarith [sq_abs x,show (0:ℝ) < 32/n by positivity]
  induction i with
  | zero =>
    have eq := step hd 0 x
    simp [pzero hd,b,B] at eq
    simp [pzero hd,← eq,ker,h,mass]
    constructor
    · linarith [abs_nonneg x]
    · positivity
  | succ i ih =>
    obtain ⟨p,s,r⟩ := ih (by omega)
    obtain ⟨bp,bu,Bu,_⟩ := bsmall hd hn hb (i+1) (by omega)
    have q : 0 < |P d (i+1) x| := by linarith [mul_pos xp p]
    refine ⟨q,?_,?_⟩
    · have st := step hd (i+1) x
      rw [Nat.add_sub_cancel] at st
      have tri : |x| * |P d (i+1) x| ≤ |P d (i+2) x| + b d (i+1)*|P d i x| := by
        rw [← abs_mul,st]
        simpa only [abs_mul,abs_of_nonneg bp] using
          abs_add_le (P d (i+2) x) (b d (i+1) * P d i x)
      have k : 4*b d (i+1) ≤ x^2 := by
        have le := bu.trans Bu
        linarith [show 512/(n:ℝ)=64*(8/n) by ring,show 0 ≤ 8/(n:ℝ) by positivity]
      have a := mul_le_mul_of_nonneg_right k p.le
      rw [← sq_abs] at a
      nlinarith [mul_le_mul_of_nonneg_left s xp.le]
    · have hp := hpos hd i
      have mp := mpos hd i
      have sp : 0 ≤ (h d i/mass d i)*|P d i x| := by positivity
      have k : |ker d i x| ≤ h d i/mass d i * |P d i x| := by
        apply le_of_mul_le_mul_left _ xp
        exact r.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right xg sp)
      have nextK : |ker d (i+1) x| ≤ 2*(h d i/mass d i)*|P d i x| := by
        rw [ker,sum_range_succ]
        apply le_trans (abs_add_le _ _)
        rw [abs_mul,abs_of_pos (div_pos hp mp)]
        unfold ker at k
        linarith
      have e : h d i/mass d i = B d (i+1)*(h d (i+1)/mass d (i+1)) := by
        have pp := bpos hd (Nat.succ_pos i)
        have aa := apos hd i
        have bb : 0 < B d (i+1) := by
          simp only [b] at pp
          exact pos_of_mul_pos_left pp aa.le
        rw [h,mass]
        simp only [b,Nat.add_sub_cancel]
        field_simp
      calc
        _ ≤ |x| * (2*(h d i/mass d i)*|P d i x|) := mul_le_mul_of_nonneg_left nextK xp.le
        _ ≤ 4*(h d i/mass d i)*|P d (i+1) x| := by
          linarith only [mul_le_mul_of_nonneg_left s (div_pos hp mp).le]
        _ ≤ _ := by
          rw [e,← mul_assoc]
          have hpp := hpos hd (i+1)
          have := mpos hd (i+1)
          gcongr
          linarith [show 32/(n:ℝ)=4*(8/n) by ring]
end
end CompactRule

namespace CompactRule
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
lemma support {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d)
    {x t v : ℝ} (ht : t^2 ≤ 1/(n:ℝ)) (hv : |v| * (h d n/mass d n) ≤ 2)
    (root : P d (n+1) x + t*P d n x + v*ker d n x = 0) : x^2 ≤ 512/n := by
  by_contra! hx
  obtain ⟨np,g,k⟩ := growth hd hn hb hx n le_rfl
  have a : |x| * |P d n x| ≤ 2*(|t| * |P d n x|+|v| * |ker d n x|) := by
    apply g.trans
    rw [show P d (n+1) x = -(t*P d n x + v*ker d n x) by linarith,abs_neg,
        ← abs_mul,← abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have b' : x^2 ≤ 2*|x| * |t|+128/n := by
    apply le_of_mul_le_mul_right _ np
    rw [← sq_abs x,show 128/(n:ℝ) = 4*(32/n) by ring]
    have l := mul_le_mul_of_nonneg_right hv (show 0 ≤ (32/(n:ℝ))*|P d n x| by positivity)
    linarith only [l,mul_le_mul_of_nonneg_left k (abs_nonneg v),
      mul_le_mul_of_nonneg_left a (abs_nonneg x)]
  nlinarith [sq_abs x,sq_abs t,sq_nonneg (|x| - 2*|t|),
    show 512/(n:ℝ) = 4*(128/n) by ring,show 128/(n:ℝ) = 128*(1/n) by ring]

def Y (d n : ℕ) := (n:ℝ)*(d+2*n-3)/(((d:ℝ)-1)*(d+2*n-2))

lemma kernel_mass {d : ℕ} (hd : 5 ≤ d) (n : ℕ) :
    K d n = (h d n ^ 2 / mass d n)*Y d n := by
  have h5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  induction n with
  | zero => simp [K,Y]
  | succ n ih =>
    have hp := hpos hd n
    have mp := mpos hd n
    have e : K d (n+1) = K d n + h d n ^ 2 / mass d n := by rw [K,sum_range_succ]; rfl
    rw [e,ih,h,mass]
    simp only [Y,b,A,B,Nat.succ_sub_one,Nat.cast_succ]
    field_simp (disch := (first | positivity | linarith))
    ring
end
end CompactRule

open EvenZonal in
theorem op4252_compact_quadrature (d n : ℕ) (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d)
    (α t v : ℝ) (ha : 0 ≤ α) (ht : t^2 ≤ 1/(n:ℝ)) (hw : |v| * (h d n/mass d n) ≤ 2) :
    let K := ∑ i ∈ Finset.range n, (h d i)^2 / mass d i
    let W (w x : Fin (n+1) → ℝ) (i j : ℕ) := ∑ l, w l * (P d i (x l)*P d j (x l))
    α * (K + (h d n)^2 / mass d n) < 1 →
    v * (1-α*K) = α * (h d (n+1)+t*h d n) →
    ∃ w x : Fin (n+1) → ℝ, (∀ l, 0 ≤ w l) ∧ (∀ l, w l ≠ 0 → x l ^ 2 ≤ 512/n) ∧
      (∀ i ≤ n, ∀ j ≤ n, W w x i j = (if i=j then mass d i else 0) - α*h d i*h d j) ∧
      W w x n (n+1) = v*h d n - t*mass d n - α*h d n*h d (n+1) ∧
      W w x (n+1) (n+1) = -t * W w x n (n+1) + v*α*h d (n+1)*K := by
  intro K W small hv
  obtain ⟨w,x,wp,base,last,r,q⟩ := CompactRule.rule (n:=n) hd α t v ha
    (by rw [CompactRule.K,Finset.sum_range_succ]; exact small) hv
  refine ⟨w,x,wp,fun l hl => CompactRule.support hd hn hb ht hw (r l hl),base,?_,q⟩
  have e := last n le_rfl
  simp only [CompactRule.G,if_true,if_neg (show n ≠ n+1 by omega)] at e
  unfold W
  unfold CompactRule.W at e
  linarith
