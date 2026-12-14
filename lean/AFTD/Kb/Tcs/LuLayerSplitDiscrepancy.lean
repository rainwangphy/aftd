import AFTD.Prelude
import AFTD.Kb.Tcs.LuPrimeSplitDiscrepancy
import AFTD.Kb.Tcs.LuMediumSplitConcentration
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuDataLargeFactorDensity
import AFTD.Kb.Tcs.LuRootLayerConcentration
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# lu_layer_split_discrepancy

Topic: graphs   Node: 1983b7f506fb

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. A mean absolute error estimate for the degree layers in the polynomial prefix route. Selection hypothesis intended for use with lu_medium_split_product.

Let q≥5 be the field size, 2,n,K nonzero in the field, d≥2, n²≤q^floor(d/2), R₀=16d²+11, 18R₀≤L, 2L≤m≤n and τ≥0. Let S be monic split primes of degree j from 2 to d/2, q^j≥m and B=∑2/q^j positive. Suppose for every monic E of degree L to m−L with ≥B/2 of these primes occurring once, X^b E has a monic factor P coprime to its cofactor, r≤deg P≤L/2, all primes of P of degree ≥r and norm ≥4 deg P, and τ² times the root count modulo P at least 32(q−1)^r. For each monic D of degree m test the roots Y of H(n,K) modulo X^b D for r splits against any nonzero A(D) of degree e+2(m+b)−1 and X^eY(X²). Summed over D, the absolute difference between the passing count and ((q−1)/q)^r times the root count is at most (2τ+32/B+1000R₀/L+2L/m) times the total root count.
-/

namespace LUCentral
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {q : ℝ} {n d m j s L : ℕ} {a : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
variable (h : Data q n a f)
include h

lemma acc_bound (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2))
    (mn : m ≤ n) (hr : 2*radius d ≤ m) : acc a m ≤ 2*m*a m := by
  have z := (radii d).1
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by linarith)
  linarith only [(h.ends hd hq mn).1,mul_le_mul_of_nonneg_right hr (h.acc_pos m)]

lemma lower (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (mn : m ≤ n)
    (hs : s ≤ m) (hr : 2*radius d ≤ s) :
    ((s:ℝ)-2*radius d)*acc a m ≤ (s:ℝ)*m*a s := by
  have e := h.proportion hd hq mn hs
  have R := (radii d).1
  have l : (s:ℝ) ≤ m := by exact_mod_cast hs
  have u := mul_le_mul_of_nonneg_left e (show 0 ≤ (s:ℝ)-radius d by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by linarith)
  linarith only [u,mul_le_mul_of_nonneg_left (h.ends hd hq (hs.trans mn)).1
    (Nat.cast_nonneg m),mul_nonneg (sq_nonneg (radius d)) (h.acc_pos m)]

lemma mass_gap (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2))
    (mn : m ≤ n) (hs : j+s=m) (hj : d ≤ j) (ls : L ≤ s) (hr : 2*radius d ≤ L) :
    (L:ℝ)*(a m-(f j m-2*f j s/q^j)) ≤ 8*radius d*a m := by
  have lm : (L:ℝ) ≤ m := by exact_mod_cast (show L ≤ m by omega)
  have sl : (L:ℝ) ≤ s := by exact_mod_cast ls
  have z : 27 ≤ radius d := by
    have v : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    unfold radius;nlinarith
  have m0 : 0 < (m:ℝ) := by linarith
  have s0 : 0 < (s:ℝ) := by linarith
  have am := h.acc_pos m
  have r0 : 0 ≤ radius d := by linarith
  have sm : s ≤ m := by omega
  have l : ((L:ℝ)-2*radius d)*acc a m ≤ (L:ℝ)*m*a s := by
    apply le_of_mul_le_mul_left _ s0
    linarith only [mul_le_mul_of_nonneg_left (lower h hd hq mn sm (by linarith))
      (Nat.cast_nonneg L),mul_le_mul_of_nonneg_right sl (mul_nonneg r0 am)]
  have u : (L:ℝ)*m*a m ≤ ((L:ℝ)+radius d)*acc a m := by
    apply le_of_mul_le_mul_left _ m0
    linarith only [mul_le_mul_of_nonneg_left (h.ends hd hq mn).2 (Nat.cast_nonneg L),
      mul_le_mul_of_nonneg_right lm (mul_nonneg r0 am)]
  have err : (L:ℝ)*m*(a s-f j m) ≤ 21*acc a m := by
    have far := h.far hd hq (show 0 < m by omega) mn hs hj
    rw [mul_div_assoc 6] at far
    have v : (L:ℝ)*(acc a m/m) ≤ acc a m := by
      rw [←mul_div_assoc,div_le_iff₀ m0,mul_comm]
      exact mul_le_mul_of_nonneg_left lm am
    have e := mul_le_mul_of_nonneg_left (neg_le_abs (f j m-a s)) m0.le
    have e' := mul_le_mul_of_nonneg_left (e.trans far) (Nat.cast_nonneg L)
    linarith only [e',v,mul_le_mul_of_nonneg_right sl (h.pos s),h.coarse s,h.mono sm]
  have rep : (L:ℝ)*m*(2*f j s/q^j) ≤ 6*acc a m := by
    have p := h.field
    have q0 : 0 < q := by linarith
    have w : (L:ℝ)*m ≤ q^j := by
      have t : (m:ℝ) ≤ n := by exact_mod_cast mn
      apply le_trans _ (hq.trans (pow_le_pow_right₀ (by linarith) (show d/2 ≤ j by omega)))
      rw [pow_two]
      exact mul_le_mul (lm.trans t) t m0.le (Nat.cast_nonneg _)
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have b := (h.residue j s (by omega)).trans
      (mul_le_mul_of_nonneg_left (h.mono sm) (by norm_num : (0:ℝ) ≤ 3))
    linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (L:ℝ)*m),
      mul_le_mul_of_nonneg_right w am]
  apply le_of_mul_le_mul_left _ m0
  linarith only [l,u,err,rep,mul_le_mul_of_nonneg_right z am,
    mul_le_mul_of_nonneg_left (acc_bound h hd hq mn (by linarith)) r0]

end
end LUCentral

namespace LUCentral
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n d j m s r e L b t : ℕ} {K : F} {E : F[X]}

def cohort (G : F[X] → ℝ) (j s : ℕ) :=
  (j:ℝ)*∑ E ∈ mons F s, ∑ Q ∈ primes F j, G (E*Q)

lemma repeated (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (b j s : ℕ) :
    groupMass n K b j (j+s) ≤ cohort (rootWeight n K b) j s + 2*groupMass n K b j s := by
  let W := rootWeight n K b
  unfold groupMass cohort
  rw [sum_comm (s:=mons F s),mul_left_comm 2,←mul_add,mul_sum _ _ 2,←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hm,hi,hp⟩ := mem_primes.mp hp
  rw [←hp,mark_step _ ⟨hm,hi⟩,primeMass,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun E hE => ?_
  have v := LUMedium.local_le h2 hn hk ⟨hm,hi⟩ (mem_mons.mp hE).1 b
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) (multiplicity p E))]

lemma lower_weight (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (mn : m ≤ n) (hs : j+s=m) (hj : d ≤ j) (ls : L ≤ s) (hr : 2*radius d ≤ L) (b : ℕ) :
    (1-8*radius d/L)*(amount n K b m:ℝ) ≤ cohort (rootWeight n K b) j s := by
  have h := mass_gap (from_roots h2 hn hk hq b) hd hpow mn hs hj ls hr
  have l0 : 0 < (L:ℝ) := by linarith [(radii d).1]
  have q0 : 0 < (Nat.card F:ℝ) := by exact_mod_cast (show 0 < Nat.card F by omega)
  have v : 2*(groupMass n K b j s/(Nat.card F:ℝ)^s)/(Nat.card F:ℝ)^j =
      2*groupMass n K b j s/(Nat.card F:ℝ)^m := by
    rw [←mul_div_assoc,div_div,←pow_add,add_comm s j,hs]
  rw [v,←sub_div,←sub_div,←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right
    (by positivity)] at h
  have u := repeated h2 hn hk b j s
  rw [hs] at u
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left u l0.le]

lemma mark_subset (G : F[X] → ℝ) (pos : ∀ E ∈ mons F m, 0 ≤ G E)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 m) :
    ∑ j ∈ S, cohort G j (m-j) ≤ (m:ℝ) * ∑ D ∈ mons F m, G D := by
  have v (j : ℕ) (hj : j ∈ Icc 1 m) (Q : F[X]) (hQ : Q ∈ primes F j)
      (E : F[X]) (hE : E ∈ mons F (m-j)) : 0 ≤ G (E*Q) := by
    obtain ⟨a,b⟩ := mem_mons.mp hE
    obtain ⟨p,i,c⟩ := mem_primes.mp hQ
    have h := mem_Icc.mp hj
    exact pos _ (mem_mons.mpr ⟨a.mul p,by rw [natDegree_mul a.ne_zero p.ne_zero,b,c];omega⟩)
  rw [lu_monic_marked_factor_identity]
  apply le_trans (b:=∑ j ∈ Icc 1 m, cohort G j (m-j))
  · apply sum_le_sum_of_subset_of_nonneg hs
    intro j hj _
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun E hE => sum_nonneg fun Q hQ =>
      v j hj Q hQ E hE)
  refine sum_le_sum fun j hj => ?_
  rw [cohort,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun Q hQ => sum_le_sum fun E hE =>
    le_mul_of_one_le_left (v j hj Q hQ E hE) (by simp)

end
end LUCentral

namespace LUCentral
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n d j m s r e L b t : ℕ} {K : F} {E : F[X]}

lemma total_bound (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (mn : m ≤ n) (lm : 2*L ≤ m) (hr : 2*radius d ≤ L) (b : ℕ)
    {η : ℝ} (p0 : 0 ≤ η) (G : F[X] → ℝ) (dom : ∀ D ∈ mons F m, G D ≤ rootWeight n K b D)
    (good : ∀ j ∈ Icc L (m-L), cohort G j (m-j) ≤
      η * ((Nat.card F:ℝ)^j * (amount n K b (m-j):ℝ))) :
    ∑ D ∈ mons F m, G D ≤
      (2*η+8*radius d/L+2*L/(m:ℝ)) * (amount n K b m:ℝ) := by
  let S := Icc L (m-L)
  let W := rootWeight n K b
  let A := (amount n K b m:ℝ)
  let q := (Nat.card F:ℝ)
  let a := fun i => (amount n K b i:ℝ)/q^i
  obtain ⟨r1,rd⟩ := radii d
  have l0 : 0 < (L:ℝ) := by linarith
  have lp : 0 < L := by exact_mod_cast l0
  have dl : d ≤ L := by exact_mod_cast (show (d:ℝ) ≤ L by linarith)
  have m0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have l' : (L:ℝ) ≤ m := by exact_mod_cast (show L ≤ m by omega)
  have q0 : 0 < q := by unfold q;exact_mod_cast (show 0 < Nat.card F by omega)
  have A0 : 0 ≤ A := by unfold A;positivity
  have inS : S ⊆ Icc 1 m := by
    intro j hj
    obtain ⟨u,v⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have low : ((m:ℝ)-2*L-8*(radius d/L)*m)*A ≤ ∑ j ∈ S, cohort W j (m-j) := by
    apply le_trans (b:=∑ _j ∈ S, (1-8*radius d/L)*A)
    · rw [sum_const,nsmul_eq_mul,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ A0
      have sc : (S.card:ℝ) = m-2*(L:ℝ)+1 := by
        unfold S
        rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega)]
        ring
      rw [sc]
      field_simp
      have x : 0 ≤ 2*(L:ℝ)-1 := by linarith
      linarith only [l0,mul_nonneg (show 0 ≤ radius d by linarith) x]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨u,v⟩ := mem_Icc.mp hj
    exact lower_weight h2 hn hk hq hd hpow mn (Nat.add_sub_of_le (by omega : j ≤ m))
      (by omega) (by omega) hr b
  have up : ∑ j ∈ S, cohort G j (m-j) ≤ η*(2*m*A) := by
    have t : acc a m ≤ 2*m*a m := acc_bound (from_roots h2 hn hk hq b)
      hd hpow mn (by linarith)
    apply (sum_le_sum good).trans
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ p0
    apply le_trans (b:=q^m*acc a m)
    · have v : ∑ j ∈ S, a (m-j) ≤ acc a m := by
        unfold acc
        have hi : Set.InjOn (fun j => m-j) S := by
          intro i hi k hk e
          have v := mem_Icc.mp (inS hi)
          have u := mem_Icc.mp (inS hk)
          dsimp at e
          omega
        rw [←sum_image (f:=a) hi]
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi'
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
          have h := mem_Icc.mp (inS hj)
          exact mem_range.mpr (by omega)
        intro i _ _
        unfold a;positivity
      apply le_trans _ (mul_le_mul_of_nonneg_left v (by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have h := (mem_Icc.mp (inS hj)).2
      have u : q^m=q^j*q^(m-j) := by rw [←pow_add,Nat.add_sub_of_le h]
      unfold a
      rw [u]
      change q^j*_ ≤ _
      exact le_of_eq (by field_simp)
    apply (mul_le_mul_of_nonneg_left t (by positivity)).trans
    change q^m*(2*m*(A/q^m)) ≤ _
    exact le_of_eq (by field_simp)
  have v := mark_subset (fun D => W D-G D) (m:=m)
    (fun D h => sub_nonneg.mpr (dom D h)) S inS
  have split (j : ℕ) : cohort (fun D => W D-G D) j (m-j) = cohort W j (m-j)-cohort G j (m-j) := by
    simp [cohort,sum_sub_distrib,mul_sub]
  simp_rw [split] at v
  have eq : ∑ D ∈ mons F m, W D = A := root_mass_eq ..
  rw [sum_sub_distrib,sum_sub_distrib,eq] at v
  change _ ≤ _ * A
  apply le_of_mul_le_mul_left _ m0
  rw [←mul_assoc,mul_add,mul_div_cancel₀ _ m0.ne']
  rw [mul_div_assoc 8]
  linarith only [low,up,v]

end
end LUCentral

namespace LUCentral
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n d j m s r e L b t : ℕ} {K : F} {E : F[X]}

def diff (n b e r : ℕ) (K : F) (A : F[X] → F[X]) (D : F[X]) : ℝ :=
  |LUTransfer.passing n K (A D) (X^b*D) e r -
    (((Nat.card F-1:ℕ):ℝ)^r/(Nat.card F:ℝ)^r)*rootWeight n K b D|

lemma trivial_bound (n b e r : ℕ) (K : F) (A : F[X] → F[X]) (D : F[X]) :
    diff n b e r K A D ≤ rootWeight n K b D := by
  let q := (Nat.card F:ℝ)
  let U := LUTransfer.passing n K (A D) (X^b*D) e r
  let W := rootWeight n K b D
  let C := (((Nat.card F-1:ℕ):ℝ)^r/q^r)
  have l : 0 ≤ W := rho_pos ..
  have v : U ≤ W := Nat.cast_le.mpr (card_filter_le ..)
  have u : 0 ≤ U := Nat.cast_nonneg _
  have q0 : 0 < q := by unfold q;exact_mod_cast Nat.card_pos
  have c : C ≤ 1 := by
    unfold C
    rw [div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by positivity) (by unfold q;exact_mod_cast Nat.sub_le ..) _
  have c0 : 0 ≤ C := by unfold C;positivity
  change |U-C*W| ≤ W
  rw [abs_le]
  constructor <;> linarith only [v,l,u,mul_nonneg c0 l,mul_le_mul_of_nonneg_right c l]

lemma crude (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hj : 0 < j)
    (b e r : ℕ) (A : F[X] → F[X]) (hE : E.Monic) :
    (j:ℝ)*(∑ Q ∈ primes F j, diff n b e r K A (E*Q)) ≤
      (Nat.card F:ℝ)^j * (2*rootWeight n K b E) := by
  have v (Q : F[X]) (h : Q ∈ primes F j) :
      diff n b e r K A (E*Q) ≤ 2*rootWeight n K b E :=
    (trivial_bound ..).trans (LUMedium.local_le h2 hn hk
      ⟨(mem_primes.mp h).1,(mem_primes.mp h).2.1⟩ hE b)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum v) (Nat.cast_nonneg j)).trans
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast LUCount.upper F j hj)
    (mul_nonneg (by norm_num) (rho_pos ..))

def ample (n b L r : ℕ) (K : F) (τ : ℝ) (E : F[X]) : Prop :=
  ∃ P R : F[X], P.Monic ∧ R.Monic ∧ X^b*E=P*R ∧ IsCoprime P R ∧ r ≤ P.natDegree ∧
    2*P.natDegree ≤ L ∧ (∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      r ≤ p.natDegree ∧ 4*P.natDegree ≤ Nat.card F^p.natDegree) ∧
    32*((Nat.card F-1:ℕ):ℝ)^r ≤ τ^2*rho n K P

lemma fine (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hj : 0 < j) (jl : L ≤ j) (jm : j ≤ m) (hE : E ∈ mons F (m-j))
    {τ : ℝ} (τ0 : 0 ≤ τ) (enough : ample n b L r K τ E)
    (A : F[X] → F[X]) (ha : ∀ D ∈ mons F m, A D ≠ 0 ∧ (A D).natDegree+1=e+2*(m+b)) :
    (j:ℝ)*(∑ Q ∈ primes F j, diff n b e r K A (E*Q)) ≤
      (Nat.card F:ℝ)^j * (τ*rootWeight n K b E) := by
  obtain ⟨P,R,hp,hR,u,cp,hr,sp,medium,size⟩ := enough
  obtain ⟨he,de⟩ := mem_mons.mp hE
  have h := congrArg natDegree u
  rw [natDegree_mul (monic_X_pow b).ne_zero he.ne_zero,natDegree_X_pow,de,
    natDegree_mul hp.ne_zero hR.ne_zero] at h
  let q := (Nat.card F:ℝ)
  have q0 : 0 < q := by unfold q;exact_mod_cast (show 0 < Nat.card F by omega)
  have ad (Q : F[X]) (v : Q ∈ primes F j) :
      A (E*Q) ≠ 0 ∧ (A (E*Q)).natDegree+1=e+2*(R.natDegree+j+P.natDegree) := by
    obtain ⟨p,_,dQ⟩ := mem_primes.mp v
    have a := ha (E*Q) (mem_mons.mpr ⟨he.mul p,by rw [natDegree_mul he.ne_zero p.ne_zero,dQ,de];omega⟩)
    exact ⟨a.1,by omega⟩
  have sz : 32*(q^r)^2*((Nat.card F-1:ℕ):ℝ)^r ≤ (q^r*τ)^2*rho n K P := by
    linarith only [mul_le_mul_of_nonneg_left size (sq_nonneg (q^r))]
  have v := lu_prime_split_discrepancy h2 hn hk hq hp hR cp hj hr (sp.trans jl)
    medium (fun Q => A (E*Q)) ad (by positivity : 0 ≤ q^r*τ) sz
  apply le_of_mul_le_mul_left _ (pow_pos q0 r)
  rw [mul_left_comm,mul_sum]
  apply le_trans _ (v.trans (le_of_eq ?_))
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
    refine sum_le_sum fun Q hQ => ?_
    have w : X^b*(E*Q)=P*(R*Q) := by rw [←mul_assoc,u,mul_assoc]
    unfold diff rootWeight
    rw [w,←abs_of_pos (pow_pos q0 r),←abs_mul,mul_sub,abs_of_pos (pow_pos q0 r)]
    have c : q^r * ((((Nat.card F-1:ℕ):ℝ)^r/q^r)*rho n K (P*(R*Q))) =
        ((Nat.card F-1:ℕ):ℝ)^r * rho n K (P*(R*Q)) := by field_simp
    rw [c]
    exact le_rfl
  · unfold rootWeight q
    rw [u]
    ring

end
end LUCentral

namespace LUCentral
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n d j m s r e L b t : ℕ} {K : F} {E : F[X]}

lemma cohort_bound (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (mn : m ≤ n) (hr : 18*radius d ≤ L) (hj : j ∈ Icc L (m-L))
    {τ : ℝ} (τ0 : 0 ≤ τ) (S : Finset F[X])
    (hs : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2 ∧
      2 ≤ p.natDegree ∧ 2*p.natDegree ≤ d ∧ m ≤ Nat.card F^p.natDegree)
    {B : ℝ} (B0 : 0 < B) (hB : B=∑ p ∈ S, 2/(Nat.card F:ℝ)^p.natDegree)
    (enough : ∀ E ∈ mons F (m-j),
      B ≤ 2*((S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card:ℝ) → ample n b L r K τ E)
    (A : F[X] → F[X]) (ha : ∀ D ∈ mons F m, A D ≠ 0 ∧ (A D).natDegree+1=e+2*(m+b)) :
    cohort (diff n b e r K A) j (m-j) ≤
      (τ+16/B+496*radius d/L) * ((Nat.card F:ℝ)^j * (amount n K b (m-j):ℝ)) := by
  let W := rootWeight n K b
  let Z := fun E : F[X] => (S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card
  let q := (Nat.card F:ℝ)
  let s := m-j
  let M := (amount n K b (m-j):ℝ)
  have M0 : 0 ≤ M := Nat.cast_nonneg _
  have q0 : 0 < q := by unfold q;exact_mod_cast (show 0 < Nat.card F by omega)
  have R := (radii d).1
  have l0 : 0 < (L:ℝ) := by linarith
  have lp : 0 < L := by exact_mod_cast l0
  obtain ⟨lj,jm⟩ := mem_Icc.mp hj
  have ls : (L:ℝ) ≤ s := by exact_mod_cast (show L ≤ s by unfold s;omega)
  have u (E : F[X]) (hE : E ∈ mons F (m-j)) :
      (j:ℝ)*(∑ Q ∈ primes F j, diff n b e r K A (E*Q)) ≤
        q^j*(τ*W E+8/B^2*(W E*((Z E:ℝ)-B)^2)) := by
    have p : 0 ≤ W E := rho_pos ..
    rcases le_or_gt B (2*(Z E:ℝ)) with v|v
    · apply (fine h2 hn hk hq (by omega) lj (by omega) hE τ0 (enough E hE v) A ha).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    apply (crude h2 hn hk (show 0<j by omega) b e r A (mem_mons.mp hE).1).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_add_of_nonneg_of_le (mul_nonneg τ0 p)
    change 2*W E ≤ _
    have l : B^2 ≤ 4*((Z E:ℝ)-B)^2 := by
      nlinarith [sq_nonneg (B-2*(Z E:ℝ)),mul_nonneg (sub_nonneg.mpr v.le) B0.le]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left l p]
  have z : ∑ E ∈ mons F (m-j), W E * ((Z E:ℝ)-B)^2 ≤ (2*B+62*(radius d/L)*B^2)*M := by
    have u := lu_medium_split_concentration b h2 hn hk hq hd hpow (m:=m-j)
      (by linarith : 18*radius d ≤ (s:ℝ)) (by omega) S
      (fun p hp => by
        obtain ⟨x,y,z,h,l,w⟩ := hs p hp
        exact ⟨x,y,z,h,l,by omega⟩)
    dsimp only at u
    rw [←hB] at u
    apply u.trans
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by linarith) l0 ls) (by norm_num)) (sq_nonneg _)) _) M0
  rw [cohort,mul_sum]
  apply (sum_le_sum u).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
  have eq : ∑ E ∈ mons F (m-j), W E = M := root_mass_eq ..
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 8/B^2)) _)
    (by positivity : 0 ≤ q^j))
  change _ ≤ (τ+16/B+496*radius d/L)*(q^j*M)
  exact le_of_eq (by field_simp;ring)

end
end LUCentral

open Polynomial LUCount LUPoly Finset Classical LUMark LUMass LUGap in
theorem lu_layer_split_discrepancy {F : Type} [Field F] [Fintype F] {K : F}
    {n m b d L r e : ℕ} {τ : ℝ}
    (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (mn : m ≤ n) (lm : 2*L ≤ m) (hr : 18*radius d ≤ L) (τ0 : 0 ≤ τ) (S : Finset F[X])
    (hs : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2 ∧
      2 ≤ p.natDegree ∧ 2*p.natDegree ≤ d ∧ m ≤ Nat.card F^p.natDegree)
    {B : ℝ} (B0 : 0 < B) (hB : B=∑ p ∈ S, 2/(Nat.card F:ℝ)^p.natDegree)
    (enough : ∀ E : F[X], E.Monic → L ≤ E.natDegree → E.natDegree ≤ m-L →
      B ≤ 2*((S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card:ℝ) →
        ∃ P R : F[X], P.Monic ∧ R.Monic ∧ X^b*E=P*R ∧ IsCoprime P R ∧ r ≤ P.natDegree ∧
          2*P.natDegree ≤ L ∧ (∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
            r ≤ p.natDegree ∧ 4*P.natDegree ≤ Nat.card F^p.natDegree) ∧
          32*((Nat.card F-1:ℕ):ℝ)^r ≤ τ^2*rho n K P)
    (A : F[X] → F[X]) (ha : ∀ D ∈ mons F m, A D ≠ 0 ∧ (A D).natDegree+1=e+2*(m+b)) :
    ∑ D ∈ mons F m,
      |(((solutions n K (X^b*D)).filter fun Y => splitTest (A D) (subst2 e Y) r).card:ℝ) -
        (((Nat.card F-1:ℕ):ℝ)^r/(Nat.card F:ℝ)^r)*rootWeight n K b D| ≤
      (2*τ+32/B+1000*radius d/L+2*L/(m:ℝ))*(amount n K b m:ℝ) := by
  have R := (radii d).1
  have p : 0 ≤ radius d := by linarith
  have eq : 2*τ+32/B+1000*radius d/L+2*L/(m:ℝ) =
      2*(τ+16/B+496*radius d/L)+8*radius d/L+2*L/(m:ℝ) := by ring
  rw [eq]
  refine LUCentral.total_bound h2 hn hk hq hd hpow mn lm (by linarith) b
    (by positivity) (LUCentral.diff n b e r K A) (fun D _ => LUCentral.trivial_bound ..) ?_
  intro j hj
  refine LUCentral.cohort_bound h2 hn hk hq hd hpow mn hr hj τ0 S hs B0 hB ?_ A ha
  intro E hE v
  obtain ⟨a,w⟩ := mem_mons.mp hE
  have z := mem_Icc.mp hj
  exact enough E a (by omega) (by omega) v
