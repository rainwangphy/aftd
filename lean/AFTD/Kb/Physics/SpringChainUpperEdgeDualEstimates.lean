import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SpringChainLocalWeightBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# spring_chain_upper_edge_dual_estimates

Topic: classical_mechanics   Node: 4728edd60558

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let V be finite free-chain spectral data with positive masses m and stiffnesses k and spectral weights V.p. Assume every squared frequency xⱼ lies in [0,4M) and each stiffness is at most M times every mass. For any edge i from site i to site i+1 put Fᵢⱼ=∑_{l≤i}mₗvₗⱼ. Then ∑ⱼ V.pⱼ xⱼ(2Fᵢⱼ−mᵢvᵢⱼ)²/(4M−xⱼ) ≤ mᵢ and ∑ⱼ V.pⱼ kᵢ(vᵢⱼ+vᵢ₊₁,ⱼ)²/(4M−xⱼ) ≤ 1.
-/

namespace CradleDual
open CradleCuts CradleScale Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ} {M : ℝ}

def row (V : Spectral x m k) (a : Vec n) := fun i => ∑ j, a j*V.p j*V.v i j
def shifted (x a : Vec n) := fun j => x j*a j

theorem coeff (V : Spectral x m k) (a : Vec n) (j) :
    ∑ i, m i*V.v i j*row V a i = a j := by
  unfold row
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ l, a l * (∑ i, m i*V.v i j*(V.v i l*V.p l)) := by
      apply sum_congr rfl
      intro l _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [CradleEdge.rev_cols V]

theorem modal (V : Spectral x m k) (a c : Vec n) :
    ∑ i, m i*row V a i*row V c i = ∑ j, V.p j*a j*c j := by
  calc
    _ = ∑ i, ∑ j, V.p j*a j*(m i*V.v i j*row V c i) := by
      apply sum_congr rfl
      intro i _
      unfold row;rw [mul_sum _ _ (m i),sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_comm];simp_rw [←mul_sum,coeff]

theorem act (V : Spectral x m k) (a : Vec n) (i) :
    (spring_chain_stiffness k).mulVec (row V a) i = m i*row V (shifted x a) i := by
  simp only [Matrix.mulVec,dotProduct,row,mul_sum,shifted]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = a j*V.p j*(∑ l, spring_chain_stiffness k i l * V.v l j) := by
      rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [V.col j i];ring

theorem energy (V : Spectral x m k) (a : Vec n) :
    ∑ i : Fin n, k i*(row V a i.castSucc-row V a i.succ)^2 =
    ∑ j, V.p j*(x j*a j)*a j := by
  calc
    _ = CradleModes.E k (row V a) (row V a) := by
      exact sum_congr rfl fun _ _ => by ring
    _ = ∑ i, m i*row V (shifted x a) i*row V a i := by
      rw [CradleMean.energy,dotProduct]
      exact sum_congr rfl fun _ _ => by rw [act,mul_comm (row V a _)]
    _ = _ := modal V (shifted x a) a

def H (m u : Vec n) := fun i => ∑ l ∈ pre i, m l*u l

theorem modal_prefix (V : Spectral x m k) (a : Vec n) (i : Fin n) :
    H m (row V (shifted x a)) i.castSucc = ∑ j, V.p j*x j*a j*CradleScale.F V i j := by
  simp only [H,row,mul_sum,CradleScale.F,shifted]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem derivative (V : Spectral x m k) (a : Vec n) (i : Fin n) :
    H m (row V (shifted x a)) i.castSucc = k i*(row V a i.castSucc-row V a i.succ) := by
  rw [modal_prefix,row,row,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun j _ => by linear_combination V.p j*a j*flux V i j

theorem vanish (V : Spectral x m k) (a : Vec n) :
    H m (row V (shifted x a)) (Fin.last n) = 0 := by
  have h := CradleMean.energy k (row V a) (fun _ => 1)
  have s : pre (Fin.last n) = univ := by ext l;simp [CradleScale.pre,Fin.le_last]
  rw [H,s]
  rw [dotProduct] at h
  simp only [act,one_mul] at h
  simpa [CradleModes.E] using h.symm

theorem first (u : Vec n) : H m u 0 - m 0*u 0 = 0 := by
  have s : pre (0 : Fin (n+1)) = {0} := by
    ext i
    rw [CradleScale.mem,mem_singleton]
    exact ⟨fun l => le_antisymm l (Fin.zero_le _),fun e => e.le⟩
  rw [H,s,sum_singleton,sub_self]

theorem advance (u : Vec n) (i : Fin n) :
    H m u i.succ - m i.succ*u i.succ = H m u i.castSucc := by
  have eq : pre i.succ = insert i.succ (pre i.castSucc) := by
    ext a
    rw [CradleScale.mem,mem_insert,CradleScale.mem]
    change a.val ≤ i.val+1 ↔ a=i.succ ∨ a.val ≤ i.val
    constructor
    · intro y
      by_cases w : a.val=i.val+1
      · left;exact Fin.ext w
      right;omega
    rintro (rfl|y)
    · exact le_rfl
    omega
  unfold H
  rw [eq,sum_insert (by rw [CradleScale.mem];exact Fin.castSucc_lt_succ.not_ge)]
  ring

theorem site (V : Spectral x m k) (hk : ∀ i j, k i ≤ M*m j) (a : Vec n)
    (i : Fin n) :
    let u := row V (shifted x a)
    (2*H m u i.castSucc - m i.castSucc*u i.castSucc)^2/m i.castSucc ≤
      ∑ j, V.p j*x j*(4*M-x j)*a j^2 := by
  let u := row V (shifted x a)
  let v := row V a
  let A := fun l => (2*H m u l-m l*u l)^2/m l
  have t (l : Fin n) (r : Fin (n+1)) : (H m u l.castSucc)^2/m r ≤
      M*(k l*(v l.castSucc - v l.succ)^2) := by
    unfold u v
    rw [derivative,mul_pow,div_le_iff₀ (V.hm _)]
    linarith only [mul_le_mul_of_nonneg_right (hk l r)
      (mul_nonneg (V.hk l).le (sq_nonneg (row V a l.castSucc-row V a l.succ)))]
  have t1 : ∑ l, (H m u l)^2/m l ≤ M*∑ j, V.p j*(x j*a j)*a j := by
    rw [Fin.sum_univ_castSucc,show H m u (Fin.last n)=0 from vanish V a,←energy,mul_sum]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero]
    exact sum_le_sum fun l _ => t l l.castSucc
  have t2 : ∑ l, (H m u l-m l*u l)^2/m l ≤ M*∑ j, V.p j*(x j*a j)*a j := by
    rw [Fin.sum_univ_succ,first,←energy,mul_sum]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,zero_add,advance]
    exact sum_le_sum fun l _ => t l l.succ
  have p : A i.castSucc ≤ ∑ l, A l :=
    single_le_sum (f:=A) (fun l _ => div_nonneg (sq_nonneg _) (V.hm l).le) (mem_univ _)
  have h : (∑ l, A l) + (∑ l, m l*u l*u l) =
      2*(∑ l, (H m u l)^2/m l)+2*(∑ l, (H m u l-m l*u l)^2/m l) := by
    rw [←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro l _
    unfold A
    have := V.hm l
    field_simp;ring
  have m1 : (∑ l, m l*u l*u l) = ∑ j, V.p j*(x j*a j)*(x j*a j) :=
    modal V (shifted x a) (shifted x a)
  have m2 : ∑ j, V.p j*x j*(4*M-x j)*a j^2 =
      4*M*(∑ j, V.p j*(x j*a j)*a j) - ∑ j, V.p j*(x j*a j)*(x j*a j) := by
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  refine p.trans ?_
  linarith only [h,t1,t2,m1,m2]

theorem bond (V : Spectral x m k) (hk : ∀ i j, k i ≤ M*m j) (pm : 0 ≤ M)
    (a : Vec n) (i : Fin n) :
    let v := row V a
    k i*(v i.castSucc+v i.succ)^2 ≤ ∑ j, V.p j*(4*M-x j)*a j^2 := by
  let v := row V a
  let A := fun i : Fin n => k i*(v i.castSucc+v i.succ)^2
  let B := fun i : Fin n => k i*(v i.castSucc-v i.succ)^2
  let C := fun l => m l*v l*v l
  have p : A i ≤ ∑ l, A l :=
    single_le_sum (f:=A) (fun l _ => mul_nonneg (V.hk _).le (sq_nonneg _)) (mem_univ _)
  have g (l) : 0 ≤ C l := by unfold C; nlinarith [mul_nonneg (V.hm l).le (sq_nonneg (v l))]
  have h : (∑ l, A l)+(∑ l, B l) ≤
      2*M*((∑ l : Fin n, C l.castSucc)+(∑ l : Fin n, C l.succ)) := by
    rw [←sum_add_distrib,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro l _
    unfold A B C
    linarith only [mul_le_mul_of_nonneg_right (hk l l.castSucc) (sq_nonneg (v l.castSucc)),
      mul_le_mul_of_nonneg_right (hk l l.succ) (sq_nonneg (v l.succ))]
  have c : ∑ l, C l = ∑ j, V.p j*a j*a j := modal V a a
  have b : ∑ l, B l = ∑ j, V.p j*(x j*a j)*a j := energy V a
  have d : ∑ j, V.p j*(4*M-x j)*a j^2 = 4*M*(∑ l, C l)-(∑ l, B l) := by
    rw [b,c,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h1 : (∑ l : Fin n, C l.castSucc)+(∑ l : Fin n, C l.succ) ≤ 2*∑ l, C l := by
    linarith only [Fin.sum_univ_castSucc C,Fin.sum_univ_succ C,g 0,g (Fin.last n)]
  refine p.trans ?_
  linarith only [d,h,mul_le_mul_of_nonneg_left h1 pm]

theorem dual {y T : ℝ} (pt : 0 < T) (h : y^2/T ≤ y) : y ≤ T := by
  have q := (div_le_iff₀ pt).mp h
  nlinarith [sq_nonneg (y-T)]

end
end CradleDual

open CradleDual Finset

theorem spring_chain_upper_edge_dual_estimates {n : ℕ} {M : ℝ}
    {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (hx : ∀ j, 0 ≤ x j ∧ x j < 4*M)
    (hk : ∀ i j, k i ≤ M*m j) (i : Fin n) :
    (∑ j, V.p j * x j * (2*CradleScale.F V i j - m i.castSucc*V.v i.castSucc j)^2 /
      (4*M-x j)) ≤ m i.castSucc ∧
    (∑ j, V.p j * k i * (V.v i.castSucc j + V.v i.succ j)^2 / (4*M-x j)) ≤ 1 := by
  have g (j) : 0 < 4*M-x j := sub_pos.mpr (hx j).2
  have pm : 0 ≤ M := by linarith [(hx 0).1,(hx 0).2]
  constructor
  · let b := fun j => 2*CradleScale.F V i j - m i.castSucc*V.v i.castSucc j
    let a := fun j => b j/(4*M-x j)
    let S := ∑ j, V.p j*x j*b j^2/(4*M-x j)
    have e : 2*H m (row V (shifted x a)) i.castSucc -
        m i.castSucc*row V (shifted x a) i.castSucc = S := by
      rw [CradleDual.modal_prefix,row,mul_sum,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold shifted a b
      have := g j
      field_simp
    have f : ∑ j, V.p j*x j*(4*M-x j)*a j^2 = S := by
      apply sum_congr rfl
      intro j _
      have := g j
      unfold a
      field_simp
    have t := site V hk a i
    dsimp only at t
    rw [e,f] at t
    exact dual (V.hm _) t
  let b := fun j => V.v i.castSucc j + V.v i.succ j
  let a := fun j => b j/(4*M-x j)
  let S := ∑ j, V.p j*b j^2/(4*M-x j)
  have e : row V a i.castSucc+row V a i.succ = S := by
    rw [row,row,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold a b
    have := g j
    field_simp
  have f : ∑ j, V.p j*(4*M-x j)*a j^2 = S := by
    apply sum_congr rfl
    intro j _
    have := g j
    unfold a
    field_simp
  have t := bond V hk pm a i
  dsimp only at t
  rw [e,f] at t
  have l : (k i*S)^2 ≤ k i*S := by
    linarith only [mul_le_mul_of_nonneg_left t (V.hk i).le]
  calc
    _ = k i*S := by
      unfold S
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by unfold b;ring
    _ ≤ 1 := by nlinarith [sq_nonneg (k i*S-1)]
