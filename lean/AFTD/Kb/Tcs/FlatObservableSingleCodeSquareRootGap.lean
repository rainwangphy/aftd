import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableCompressionColumns
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableKernelTraceGap
import AFTD.Kb.Tcs.FlatObservableFamilyPurity
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# flat_observable_single_code_square_root_gap

Topic: quantum   Node: 96293a9a3ec8

Provenance: original. Related work: OP-4066. Builds on the scalar compression and column estimates. Related to arXiv:2610.36076, Theorem 2, on Pauli subsets and arXiv:2509.17782 on operator system colorings.

Let k ≥ 2, r = k² and m ≥ 0 be integers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that c is positive real and for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Suppose that there is a Hermitian projection P of trace k for which each P A i P is a complex scalar multiple of P. Then m+r+1 ≤ k(r+1) and the square of k(r+1)−(m+r+1) is at most 25600 k.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatKer
noncomputable section
open QUniform FlatCode FlatAction
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
variable {r m n k : ℕ} {A : Fam r m} {D : Mat r}

def corner (D : Mat r) : Mat r →ₗ[ℂ] Mat r where
  toFun X := D * X * (1-D)
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp

lemma corner_trace (D : Mat r) :
    LinearMap.trace ℂ (Mat r) (corner D) = D.trace * ((1 : Mat r)-D).trace := by
  have split : corner D = ∑ i : Fin r, ∑ j : Fin r,
      (Matrix.entryLinearMap ℂ ℂ i j).smulRight
        (corner D (Matrix.single i j 1)) := by
    apply LinearMap.ext
    intro X
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.smulRight_apply,
      Matrix.entryLinearMap_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have diag (i j : Fin r) :
      corner D (Matrix.single i j 1) i j = D i i * ((1 : Mat r)-D) j j := by
    change (D * Matrix.single i j (1 : ℂ) * (1-D)) i j = _
    rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ _)]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  rw [split]
  simp only [map_sum, LinearMap.trace_smulRight, Matrix.entryLinearMap_apply, diag,
    Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_mul]
  exact sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

lemma corner_rank (dd : D*D=D) (dk : D.trace=k) :
    Module.finrank ℂ (LinearMap.range (corner D)) + k*k = k*r := by
  have ee : ((1 : Mat r)-D)*(1-D) = 1-D := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, dd,
      sub_self, sub_zero]
  have hp : LinearMap.IsProj (LinearMap.range (corner D)) (corner D) := by
    refine ⟨fun x => ⟨x,rfl⟩, ?_⟩
    rintro _ ⟨x,rfl⟩
    change D * (D * x * (1-D)) * (1-D) = D * x * (1-D)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, dd, Matrix.mul_assoc (D*x), ee]
  have h := hp.trace
  rw [corner_trace, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, dk] at h
  have z : (Module.finrank ℂ (LinearMap.range (corner D)) : ℂ) + (k:ℂ)*k =
      (k:ℂ)*r := by rw [← h]; ring
  exact_mod_cast z

def synth (A : Fam r m) : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] Mat r where
  toFun x := ∑ i, x i • A i
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum, smul_smul]

lemma synth_coeff (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (A i * synth A x).trace = x i := by
  change (A i * ∑ j, x j • A j).trace = _
  simp [Matrix.mul_sum, trace_sum, hg]

lemma synth_inner (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (x y : EuclideanSpace ℂ (Fin m)) :
    ((synth A x)ᴴ * synth A y).trace = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ((∑ i, x i • A i)ᴴ * synth A y).trace = ∑ i, y i * star (x i)
  simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.smul_mul,
    trace_sum, trace_smul, smul_eq_mul]
  exact sum_congr rfl fun i _ => by rw [(ha i).eq, synth_coeff hg, mul_comm]

lemma exists_family (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (dd : D*D=D) (dk : D.trace=k)
    {a : Fin m → ℂ} (ac : ∀ i, D * A i * D = a i • D)
    (size : m + k*k = k*r + 1 + n) :
    ∃ Y : Fam r n, (∀ j, part A (Y j) = Y j) ∧
      (∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0) ∧
      ∀ j, D * Y j = 0 := by
  let scalar : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] ℂ := {
    toFun := fun x => ∑ i, x i * a i
    map_add' := by intros; simp [add_mul, sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum, mul_assoc] }
  let F := ((corner D).rangeRestrict.comp (synth A)).prod scalar
  have hdim := F.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hdim
  have hr := (LinearMap.range F).finrank_le
  rw [Module.finrank_prod, Module.finrank_self] at hr
  have hc := corner_rank dd dk
  have hn : n ≤ Module.finrank ℂ (LinearMap.ker F) := by omega
  let b := stdOrthonormalBasis ℂ (LinearMap.ker F)
  let u (i : Fin n) : EuclideanSpace ℂ (Fin m) := b (i.castLE hn)
  refine ⟨fun i => synth A (u i), ?_, ?_, ?_⟩
  · intro i
    unfold part
    change (∑ j, (A j * synth A (u i)).trace • A j) = ∑ j, u i j • A j
    simp only [synth_coeff hg]
  · intro i j
    rw [synth_inner ha hg]
    have e := b.inner_eq_ite (i.castLE hn) (j.castLE hn)
    simp only [Fin.castLE_inj] at e
    exact e
  · intro i
    have h : F (u i) = 0 := LinearMap.mem_ker.mp (b (i.castLE hn)).property
    have hz : D * synth A (u i) * (1-D) = 0 :=
      congrArg (fun v : (LinearMap.range (corner D)) × ℂ => (v.1 : Mat r)) h
    have hs : (∑ j, u i j * a j) = 0 := congrArg Prod.snd h
    have hd : D * synth A (u i) * D = 0 := by
      change D * (∑ j, u i j • A j) * D = 0
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul,
        ac, smul_smul, ← sum_smul, hs, zero_smul]
    rwa [Matrix.mul_sub, Matrix.mul_one, hd, sub_zero] at hz

end
end FlatKer

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatDeficit
noncomputable section
open QUniform FlatCode FlatAction FlatCov FlatPair
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {t c : ℝ} {P B : Mat r} {Z : Fam r n}

lemma residual_energy (z : Mark A k t P B) (hr : (r:ℝ)=(k:ℝ)^2) :
    energy (1 + B - (k:ℂ) • P) = (r:ℝ)*(k-1-t) := by
  have ei : energy (1:Mat r) = r := by simp [energy]
  have ed : energy P = k := by simp [energy,z.ph.eq,z.pp,z.pk]
  rw [minus,diag_cross,esc,ei,ed,z.bn,conjTranspose_add,conjTranspose_one,z.bh.eq,
      Matrix.one_mul, Matrix.mul_one,z.bt,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,
      z.be,trace_smul,trace_add,trace_smul,z.pk,hr]
  norm_num [Complex.normSq_apply]
  ring

lemma bias (z : Mark A k t P B)
    (zg : ∀ i j, ((Z i)ᴴ*Z j).trace=if i=j then 1 else 0)
    (zd : ∀ j, P*Z j=0) (hr : (r:ℝ)=(k:ℝ)^2) :
    ((n:ℝ)+∑ j, ((Z j)ᴴ*(B*Z j)).trace.re)^2 ≤
      (r:ℝ)*(k-1-t)*energy (mass (fun i => (Z i)ᴴ)) := by
  let M : Mat r := 1 + B - (k:ℂ) • P
  let L := mass (fun i => (Z i)ᴴ)
  have mh : Mᴴ=M := by simp [M,z.bh.eq,z.ph.eq]
  have tr (i : Fin n) : (M*(Z i*(Z i)ᴴ)).trace =
      1 + ((Z i)ᴴ*(B*Z i)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm]
    simp only [M, Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,zd,
      smul_zero,sub_zero,Matrix.mul_add,trace_add,zg,if_true]
  have ee : (Mᴴ*L).trace.re = (n:ℝ)+∑ j, ((Z j)ᴴ*(B*Z j)).trace.re := by
    simp [L,mass,mh,Matrix.mul_sum,trace_sum,tr,Complex.re_sum,sum_add_distrib]
  have q := cs (fun _ : Fin 1 => M) (fun _ : Fin 1 => L)
  have g : Complex.normSq (Mᴴ*L).trace ≤ energy M * energy L := by simpa using q
  rw [← ee,← residual_energy z hr]
  apply le_trans _ g
  rw [Complex.normSq_apply]
  nlinarith only [sq_nonneg (Mᴴ*L).trace.im]

lemma numeric {b d u w k n : ℝ} (hk : 12 ≤ k) (hb : 0 < b)
    (hd : b=(k^2+1)*d) (he : (k*(k-5)*(k-1)+7)*d < 2*k*w)
    (hp : u^2 ≤ 100*n) (hu : 0 ≤ u) (hw : w^2 ≤ k^2*d*u) : b^2 ≤ 25600*n := by
  have kp : 0 < k := by linarith
  have dp : 0 < d := pos_of_mul_pos_right (hd ▸ hb : 0 < (k^2+1)*d) (by positivity)
  have g : k*(k^2+1) ≤ 2*(k*(k-5)*(k-1)+7) := by nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ k-12 by linarith)]
  have w4 : b ≤ 4*w := by
    apply le_of_mul_le_mul_left _ kp
    rw [hd]
    linarith only [he,mul_le_mul_of_nonneg_right g dp.le]
  have g2 : b^2 ≤ 16*(b*u) := by
    have v : k^2*d ≤ b := by rw [hd]; linarith
    linarith only [hw,mul_le_mul_of_nonneg_right v hu,pow_le_pow_left₀ hb.le w4 2]
  have ul : b ≤ 16*u := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [g2]
  linarith only [pow_le_pow_left₀ hb.le ul 2,hp]
end
end FlatDeficit

theorem flat_observable_single_code_square_root_gap {r m k : ℕ} (hr : r=k^2) (hk : 2 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    m+r+1 ≤ k*(r+1) ∧ (k*(r+1)-(m+r+1))^2 ≤ 25600*k := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have hr' : 2 ≤ r := by rw [hr]; nlinarith
  have kp : 0 < k := by omega
  have lower := flat_observable_compression_columns hr' kp A c hc ha ht hg hf P ph pp pk hp
  have upper := (flat_observable_scalar_compression_bound hr' kp A c hc ha ht hg hf P ph pp pk hp).2
  have up : m+r+1 ≤ k*(r+1) := by
    apply Nat.le_of_mul_le_mul_left _ kp
    rwa [← Nat.mul_assoc,← sq,← hr]
  refine ⟨up,?_⟩
  let g := k*(r+1)-(m+r+1)
  have gs : m+r+1+g=k*(r+1) := Nat.add_sub_of_le up
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le lower
  have kr : k ≤ r := by rw [hr]; nlinarith
  have sn : m+k*k=k*r+1+n := by
    rw [Nat.mul_sub] at hn
    have l := Nat.mul_le_mul_left k kr
    omega
  have ng : n+g+2=k := by
    rw [pow_two] at hr
    rw [Nat.mul_add,Nat.mul_one] at gs
    omega
  change g^2 ≤ _
  by_cases gp : g=0
  · simp [gp]
  by_cases big : 12 ≤ k
  swap
  · have lim : g^2 ≤ 11^2 := Nat.pow_le_pow_left (by omega) _
    omega
  let t := c*(r:ℝ)
  have st : (m:ℝ) = t*(r+1) := by rw [QUniform.scale h ht hg]; unfold t; ring
  have er : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have eg : (g:ℝ) = (r+1)*((k:ℝ)-1-t) := by
    have gr : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    linarith only [st,gr]
  have nc : (n:ℝ)*c ≤ 1 := by
    have q : t+1 ≤ (k:ℝ) := by
      apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)+1 by positivity)
      linarith only [eg, show 0 ≤ (g:ℝ) by positivity]
    have nn : (n:ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ) by positivity)
    unfold t at q
    rw [er] at q
    linarith only [q,mul_le_mul_of_nonneg_right nn (show 0 ≤ c*k by positivity)]
  have hp0 := hp
  choose a ac using hp0
  obtain ⟨Z,zp,zg,zd⟩ := FlatKer.exists_family ha hg pp pk ac sn
  obtain ⟨B,z⟩ := FlatPair.build hr hk hc h ha ht hg (t:=t) rfl ph pp pk hp
  let Y := fun j => (Z j)ᴴ
  have yp : ∀ j, QUniform.part A (Y j)=Y j := by
    intro j
    rw [show Y j = (Z j)ᴴ by rfl,← FlatAction.part_star ha,zp]
  have yg : ∀ i j, ((Y i)ᴴ * Y j).trace=if i=j then 1 else 0 := by
    intro i j
    unfold Y
    rw [conjTranspose_conjTranspose,trace_mul_comm,zg]
    by_cases e : i=j <;> simp [e,Ne.symm]
  have p := FlatCov.purity h hc ha hg yp yg nc
  have v := FlatDeficit.bias z zg zd er
  have l := flat_observable_kernel_trace_gap hr (by omega) A c hc ha ht hg hf P ph pp pk hp
    sn (by omega) Z zp zg zd
  change _ < 2*(k:ℝ)*(n+∑ j, ((Z j)ᴴ * (((k:ℂ) • QUniform.part A P) * Z j)).trace.re) at l
  rw [← z.link] at l
  have gp' : 0 < (g:ℝ) := by exact_mod_cast (by omega : 0 < g)
  have big' : 12 ≤ (k:ℝ) := by exact_mod_cast big
  have b := FlatDeficit.numeric big' gp' (by rw [← er]; exact eg :
    (g:ℝ)=((k:ℝ)^2+1)*(k-1-t)) l p (FlatAction.ep _) (by rw [← er]; exact v)
  have nk : (n:ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
  exact_mod_cast (show (g:ℝ)^2 ≤ 25600*(k:ℝ) by linarith only [b,nk])
