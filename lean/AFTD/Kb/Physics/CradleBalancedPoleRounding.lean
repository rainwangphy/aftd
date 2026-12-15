import AFTD.Prelude
import AFTD.Kb.Physics.CradleCumulativeResponseRounding
import AFTD.Kb.Physics.CradleCauchyDifferenceBound
import AFTD.Kb.Physics.CradleQuarticRounding
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.PrefixSum
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# cradle_balanced_pole_rounding

Topic: classical_mechanics   Node: d3ec7b9dd451

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let n,d,L be natural, G,C positive reals, x a list of d nonnegative numbers separated by at least G, y an ordered nondecreasing list of n+1 nonnegative numbers at distance at least G from every x and with successive gaps at most 10⁸ G. Let offset be any real list of n+1 entries and A a sequence of real rows with d entries. Suppose the first row has squared Euclidean norm at most C² and the squared distance between rows i and j for 0≤i≤j<2ᴸ is at most C²(j−i)/2ᴸ. One can choose v in offset plus the even integer lattice, with every prefix sum of v−y bounded in absolute value by two, so that for each i<2ᴸ the absolute value of ∑ₖ Aᵢₖ ∑ⱼ(vⱼ−yⱼ)(1/(xₖ−yⱼ)+1/(−xₖ−yⱼ)) is at most 10⁷ C/G.
-/

namespace CradleBalance
open Finset CradleResponse
noncomputable section
set_option maxHeartbeats 1600000
variable {n d L : ℕ} {x : Fin d → ℝ} {y : Fin (n+1) → ℝ} {G C : ℝ}

def prev (p : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons 0 (fun i : Fin n => p i.castSucc)

def diff (p : Fin (n+1) → ℝ) (i) := p i-prev p i

theorem pr0 (p : Fin (n+1) → ℝ) : prev p 0=0 := by simp [prev]
theorem prs (p : Fin (n+1) → ℝ) (i : Fin n) : prev p i.succ=p i.castSucc := by simp [prev]

theorem link (p q : Fin (n+1) → ℝ) :
    (∑ j, diff p j*q j) = ∑ j, p j*tail q j := by
  have z (i : Fin n) : tail q i.castSucc = q i.castSucc - q i.succ := by
    rw [tail,dif_pos (show i.castSucc.val<n from i.isLt)]
    rfl
  have e : tail q (Fin.last n) = q (Fin.last n) := by simp [tail]
  simp only [diff,sub_mul,sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun i => prev p i*q i),Fin.sum_univ_castSucc (fun i => p i*q i),
    Fin.sum_univ_castSucc (fun i => p i*tail q i)]
  simp only [pr0,zero_mul,zero_add,prs,z,e,mul_sub,sum_sub_distrib]
  ring

theorem prefix_sum (p : Fin (n+1) → ℝ) (i) :
    ∑ j ∈ Iic i, diff p j = p i := by
  induction i using Fin.induction with
  | zero =>
    have s : Iic (0:Fin (n+1)) = {0} := by ext; simp
    simp [s,diff,pr0]
  | succ i ih =>
    have h : Iic i.succ = insert i.succ (Iic i.castSucc) := by
      ext j
      rw [mem_Iic,mem_insert,mem_Iic,Fin.le_def,Fin.ext_iff,Fin.le_def,Fin.val_succ,Fin.val_castSucc]
      omega
    rw [h,sum_insert (by simp),ih,diff,prs]
    ring

def pole2 (x y : ℝ) := 1/(x-y)+1/(-x-y)

theorem kernel (pG : 0 < G) (px : ∀ i, 0 ≤ x i) (py : ∀ i, 0 ≤ y i)
    (sep : ∀ i j, i ≠ j → G ≤ |x i-x j|) (far : ∀ j i, G ≤ |x j-y i|)
    (hy : Monotone y) (gap : ∀ i : Fin n, y i.succ-y i.castSucc ≤ 10^8*G)
    (w : Fin d → ℝ) :
    let F := fun i => ∑ j, w j*pole2 (x j) (y i)
    ∑ i, (tail F i)^2 ≤ ((10^5/G)^2)*∑ j, (w j)^2 := by
  let Y := fun i => y i/G
  let f := fun (v : Fin d → ℝ) i => ∑ j, w j*(1/(v j/G-Y i))
  have part (v : Fin d → ℝ) (sv : ∀ i j, i ≠ j → G ≤ |v i-v j|)
      (dv : ∀ j i, G ≤ |v j-y i|) :
      ∑ i, (tail (f v) i)^2 ≤ 20*10^8*∑ j, (w j)^2 := by
    rw [cost]
    have a (r s : ℝ) (h : G ≤ |r-s|) : 1 ≤ |r/G-s/G| := by
      rw [←sub_div,abs_div,abs_of_pos pG,le_div_iff₀ pG,one_mul]
      exact h
    apply cradle_cauchy_difference_bound (fun i => v i/G) Y
      (fun i j n => a _ _ (sv i j n)) (fun i j => a _ _ (dv i j))
      (fun i j h => div_le_div_of_nonneg_right (hy h) pG.le) (by norm_num) _ w
    intro i
    unfold Y; rw [←sub_div,div_le_iff₀ pG];exact gap i
  let v := fun i => -x i
  have pos := part x sep far
  have neg := part v (fun i j t => by simp only [v,neg_sub_neg,abs_sub_comm (x j) (x i)];exact sep i j t)
    (fun i j => (far i j).trans (by
      change |x i-y j| ≤ |-x i-y j|
      apply abs_le.mpr
      constructor <;> linarith [px i,py j,neg_le_abs (-x i-y j)]))
  let F := fun i => ∑ j, w j*pole2 (x j) (y i)
  have dec (i) : f x i + f v i = G*F i := by
    unfold f F
    rw [←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold Y v pole2
    rw [←sub_div,←sub_div,div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  have entry (i) : G*tail F i = tail (f x) i+tail (f v) i := by
    unfold tail
    split_ifs
    · rw [mul_sub,←dec,←dec];ring
    rw [dec]
  have g : G^2*∑ i, (tail F i)^2 ≤ 10^10*∑ j, w j^2 := by
    calc
      _ ≤ 2*(∑ i, (tail (f x) i)^2)+2*(∑ i, (tail (f v) i)^2) := by
        simp only [mul_sum,←sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [←mul_pow,entry]
        linarith only [sq_nonneg (tail (f x) i-tail (f v) i)]
      _ ≤ _ := by linarith only [pos,neg,show 0 ≤ ∑ j, w j^2 from sum_nonneg fun _ _ => sq_nonneg _]
  dsimp only
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  change (∑ i, (tail F i)^2)*G^2 ≤ _
  linarith only [g]

end
end CradleBalance

open Finset CradleBalance CradleResponse
set_option maxHeartbeats 2000000

theorem cradle_balanced_pole_rounding {n d L : ℕ} {G C : ℝ}
    (x : Fin d → ℝ) (y offset : Fin (n+1) → ℝ)
    (pG : 0 < G) (pC : 0 < C)
    (px : ∀ i, 0 ≤ x i) (py : ∀ i, 0 ≤ y i)
    (sep : ∀ i j, i ≠ j → G ≤ |x i-x j|) (far : ∀ j i, G ≤ |x j-y i|)
    (hy : Monotone y) (gap : ∀ i : Fin n, y i.succ-y i.castSucc ≤ 10^8*G)
    (A : ℕ → Fin d → ℝ) (start : ∑ k, (A 0 k)^2 ≤ C^2)
    (inc : ∀ i j : ℕ, i ≤ j → j < 2^L →
      ∑ k, (A j k-A i k)^2 ≤ C^2*(((j:ℝ)-i)/2^L)) :
    ∃ v : Fin (n+1) → ℝ, (∀ i, ∃ r : ℤ, v i = offset i+2*(r:ℝ)) ∧
      (∀ i, |∑ j ∈ Iic i, (v j-y j)| ≤ 2) ∧
      ∀ i, i < 2^L → |∑ k, A i k*∑ j, (v j-y j)*(1/(x k-y j)+1/(-x k-y j))| ≤
        10^7*C/G := by
  let R := (10^5/G)*C
  have pr : 0 < R := by unfold R;positivity
  let F := fun (w : Fin d → ℝ) i => ∑ j, w j*pole2 (x j) (y i)
  let B := fun i j => tail (F (A i)) j / R
  have bound (w : Fin d → ℝ) (t : ℝ) (h : ∑ k, (w k)^2 ≤ C^2*t) :
      ∑ j, (tail (F w) j/R)^2 ≤ t := by
    simp only [div_pow,←sum_div]
    rw [div_le_iff₀ (by positivity)]
    refine (CradleBalance.kernel pG px py sep far hy gap w).trans ?_
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
    unfold R;ring
  have g0 : ∑ j, B 0 j^2 ≤ 1 := bound _ _ (by simpa using start)
  have g1 (i j) (ij : i ≤ j) (hj : j < 2^L) :
      ∑ k, (B j k-B i k)^2 ≤ ((j:ℝ)-i)/2^L := by
    let w := fun k => A j k-A i k
    have eq : F w = fun k => F (A j) k-F (A i) k := by
      funext k; simp only [w,F,sub_mul,sum_sub_distrib]
    have u (k) : B j k-B i k = tail (F w) k/R := by rw [eq,CradleResponse.dot];unfold B;ring
    simp only [u]
    exact bound w _ (inc i j ij hj)
  let X := fun i => ∑ j ∈ Iic i, (y j-offset j)/2
  let u := fun i => Int.fract (X i)
  obtain ⟨a,ha,q⟩ := cradle_quartic_rounding B u
    (fun j => ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩) g0 g1
  let E := fun i => 2*(a i-u i)
  let v := fun i => y i+CradleBalance.diff E i
  have ev (i) : v i-y i = CradleBalance.diff E i := by simp [v]
  refine ⟨v,?_,?_,?_⟩
  · have whole (i) : ∃ k : ℤ, 2*X i + E i = 2*(k:ℝ) := by
      have h : (⌊X i⌋:ℝ)+u i = X i := Int.floor_add_fract _
      rcases ha i with h'|h'
      · exact ⟨⌊X i⌋,by unfold E;linarith⟩
      exact ⟨⌊X i⌋+1,by unfold E;push_cast;linarith⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      obtain ⟨k,h⟩ := whole 0
      have s : Iic (0:Fin (n+1)) = {0} := by ext; simp
      simp [X,s] at h
      refine ⟨k,?_⟩
      unfold v;rw [CradleBalance.diff,pr0]
      linarith
    | succ i =>
      obtain ⟨k,h⟩ := whole i.succ
      obtain ⟨r,t⟩ := whole i.castSucc
      have s : Iic i.succ = insert i.succ (Iic i.castSucc) := by
        ext j;rw [mem_Iic,mem_insert,mem_Iic,Fin.le_def,Fin.ext_iff,Fin.le_def,Fin.val_succ,Fin.val_castSucc];omega
      have c : X i.succ = (y i.succ-offset i.succ)/2 + X i.castSucc := by
        unfold X;rw [s,sum_insert (by simp)]
      refine ⟨k-r,?_⟩
      unfold v;rw [CradleBalance.diff,prs]
      push_cast;linarith only [h,t,c]
  · intro i
    simp only [ev,CradleBalance.prefix_sum]
    have l : 0 ≤ u i := Int.fract_nonneg _
    have r : u i < 1 := Int.fract_lt_one _
    unfold E; rw [abs_le]
    rcases ha i with h|h <;> constructor <;> linarith only [h,l,r]
  intro i hi
  have h := q i hi
  unfold B at h
  simp only [←mul_div_assoc,←sum_div,abs_div,abs_of_pos pr,div_le_iff₀ pr] at h
  have eq : (∑ k, A i k*∑ j, (v j-y j)*(1/(x k-y j)+1/(-x k-y j))) =
      2*(∑ j, (a j-u j)*tail (F (A i)) j) := by
    calc
      _ = ∑ j, CradleBalance.diff E j * F (A i) j := by
        simp only [mul_sum,F]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [ev];unfold pole2;ring
      _ = _ := by
        rw [link,mul_sum]
        exact sum_congr rfl fun j _ => by unfold E;ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ ≤ 100*R := by linarith only [pr]
    _ = _ := by unfold R;ring
