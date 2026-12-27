import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_family_purity

Topic: quantum   Node: 3e95feb96ec3

Provenance: helper lemma. OP-4066. Concentration estimate for small orthonormal families in the complex observable span. The estimate does not assume a scalar compression.

Let r, m and n be nonnegative integers. Let A be m Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that c is a positive real and that for every complex column x of length r, the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Let Y be n complex matrices with trace((Y i)ᴴ Y j) equal to the Kronecker delta, such that Y j equals the sum of trace(A i Y j) times A i over i for every j. Write E for the sum over i of (Y i)ᴴ Y i. If n c ≤ 1, then the square of the real part of trace(E E) is at most 100 n.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Finset Matrix

namespace FlatCov

set_option maxHeartbeats 650000 in
lemma fourth {r : ℕ} (v : Fin r → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hb : ∀ S : Finset (Fin r), (∑ i ∈ S, v i)^3 ≤ 64 * (S.card : ℝ)^2) :
    ∑ i, (v i)^4 ≤ 1024 := by
  have cap (i : Fin r) : v i ≤ 4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num : (0 : ℝ) ≤ 4)
    have hs := hb {i}
    norm_num at hs ⊢
    exact hs
  -- Raise a common lower threshold to the smallest remaining value, then erase it.
  have layer (S : Finset (Fin r)) : ∀ a : ℝ, 0 ≤ a → a ≤ 4 →
      (∀ i ∈ S, a ≤ v i) → (∑ i ∈ S, ((v i)^4 - a^4)) ≤ 256 * (4 - a) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro a ha ha4 low
      rcases S.eq_empty_or_nonempty with rfl | hn
      · rw [sum_empty]
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr ha4)
      obtain ⟨i, hi, hm⟩ := S.exists_min_image v hn
      have hv0 := hv i
      have hdiff := sub_nonneg.mpr (low i hi)
      have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hn
      have hmin : (S.card : ℝ) * v i ≤ ∑ j ∈ S, v j := by
        have e : (∑ _j ∈ S, v i) ≤ ∑ j ∈ S, v j := sum_le_sum hm
        rwa [sum_const, nsmul_eq_mul] at e
      have hcube : (S.card : ℝ) * (v i)^3 ≤ 64 := by
        apply le_of_mul_le_mul_left _ (pow_pos hc 2)
        calc
          _ = ((S.card : ℝ) * v i)^3 := by ring
          _ ≤ (∑ j ∈ S, v j)^3 := pow_le_pow_left₀ (mul_nonneg hc.le hv0) hmin 3
          _ ≤ 64 * (S.card : ℝ)^2 := hb S
          _ = _ := by ring
      have hstep : (S.card : ℝ) * ((v i)^4 - a^4) ≤ 256 * (v i - a) := by
        have he : (v i)^4 - a^4 ≤ 4 * (v i)^3 * (v i - a) := by
          have hp : 0 ≤ (v i - a)^2 * (3 * (v i)^2 + 2 * a * v i + a^2) := by
            positivity
          apply sub_nonneg.mp
          rw [show 4 * (v i)^3 * (v i - a) - ((v i)^4 - a^4) =
            (v i - a)^2 * (3 * (v i)^2 + 2 * a * v i + a^2) by ring]
          exact hp
        calc
          _ ≤ (S.card : ℝ) * (4 * (v i)^3 * (v i - a)) :=
            mul_le_mul_of_nonneg_left he hc.le
          _ = (S.card : ℝ) * (v i)^3 * (4 * (v i - a)) := by ring
          _ ≤ 64 * (4 * (v i - a)) :=
            mul_le_mul_of_nonneg_right hcube (mul_nonneg (by norm_num) hdiff)
          _ = _ := by ring
      have hrest := ih (S.erase i) (erase_ssubset hi) (v i) hv0 (cap i)
        (fun j hj => hm j (mem_erase.mp hj).2)
      calc
        _ = ∑ j ∈ S, (((v j)^4 - (v i)^4) + ((v i)^4 - a^4)) := by
          apply sum_congr rfl
          intro j _
          ring
        _ = (∑ j ∈ S.erase i, ((v j)^4 - (v i)^4)) +
              (S.card : ℝ) * ((v i)^4 - a^4) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul,
            ← sum_erase_add S (fun j => (v j)^4 - (v i)^4) hi, sub_self, add_zero]
        _ ≤ 256 * (4 - v i) + 256 * (v i - a) := add_le_add hrest hstep
        _ = _ := by ring
  have hf := layer univ 0 le_rfl (by norm_num) (fun i _ => hv i)
  norm_num at hf
  exact hf

end FlatCov

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatCov
noncomputable section
open QUniform FlatCode FlatAction
set_option maxHeartbeats 1800000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
variable {r m n : ℕ} {A : Fam r m} {Y : Fam r n} {c : ℝ} {L : Mat r}

lemma single_lim {w : ℝ} (hw : 0 ≤ w)
    (h : w^2 ≤ w+1+Real.sqrt (2*(w^2+w))) : w ≤ 4 := by
  by_contra! bad
  have e : Real.sqrt (2*(w^2+w)) ≤ 2*w := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  nlinarith

lemma subset_lim {w j : ℝ} (hj : 1 ≤ j) (hw : 0 ≤ w) (hw' : w ≤ 4*j)
    (h : w^2 ≤ w+j+Real.sqrt ((j+j^2)*(4*w+w))) : w^3 ≤ 64*j^2 := by
  rcases le_or_gt w 4 with hw4|hw4
  · have u := pow_le_pow_left₀ hw hw4 3
    nlinarith [sq_nonneg (j-1)]
  have j0 : 0 ≤ j := by linarith
  have g := Real.sq_sqrt hw
  have hsr : 2 ≤ Real.sqrt w := by nlinarith [Real.sqrt_nonneg w]
  have e : Real.sqrt ((j+j^2)*(4*w+w)) ≤ 4*j*Real.sqrt w := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,g]
    nlinarith [mul_le_mul_of_nonneg_right (show 5*(j+j^2) ≤ 16*j^2 by nlinarith) hw]
  have h1 : w^2 ≤ 8*j*Real.sqrt w := by
    nlinarith [mul_le_mul_of_nonneg_left hsr j0]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow,g] at h2
  apply le_of_mul_le_mul_right _ (show 0 < w by linarith)
  linarith only [h2]

lemma end_lim {b u h : ℝ} (bn : 1 ≤ b) (_hu : 0 ≤ u) (hn : 0 ≤ h)
    (hu' : u ≤ 4*b) (h0 : u^2 ≤ b*h)
    (he : b*h ≤ 5*u+Real.sqrt ((u+b^2)*(1024+h))) : u^2 ≤ 100*b := by
  have bp : 0 < b := by linarith
  have a : u+b^2 ≤ 5*b^2 := by nlinarith
  have e : Real.sqrt ((u+b^2)*(1024+h)) ≤ b * Real.sqrt (5*(1024+h)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ 1024+h by positivity)]
  have e' : h ≤ 20+Real.sqrt (5*(1024+h)) := by
    apply le_of_mul_le_mul_left _ bp
    linarith only [he,e,hu']
  have lim : h ≤ 100 := by
    by_contra! bad
    have sqr := Real.sq_sqrt (show 0 ≤ 5*(1024+h) by positivity)
    nlinarith [pow_le_pow_left₀ (show 0 ≤ h-20 by linarith)
      (show h-20 ≤ Real.sqrt (5*(1024+h)) by linarith) 2]
  linarith only [h0,mul_le_mul_of_nonneg_left lim bp.le]

lemma norm2 (x : ℝ) : Complex.normSq (x:ℂ) = x^2 := by
  rw [Complex.normSq_ofReal,sq]

lemma mass_psd (Y : Fam r n) : (mass Y).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

lemma sum_tr (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0) :
    (mass Y).trace = n := by simp [mass,trace_sum,yg]

lemma factor (lh : L.PosSemidef) : ∃ B : Mat r, B*Bᴴ=L := by
  let U : Mat r := lh.1.eigenvectorUnitary
  let d := fun i => (lh.1.eigenvalues i : ℂ)
  let f := fun i => (Real.sqrt (lh.1.eigenvalues i) : ℂ)
  have ev : L = U * diagonal d * Uᴴ := by
    simpa [U,d,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using lh.1.spectral_theorem
  have diag : (diagonal f : Mat r)ᴴ = diagonal f := by
    ext i j
    by_cases e : i=j <;> simp [f,e,Ne.symm]
  have fd : (fun i => f i * f i) = d := by
    funext i
    unfold f d
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (lh.eigenvalues_nonneg i)]
  exact ⟨U*diagonal f,by
    rw [conjTranspose_mul,diag,← Matrix.mul_assoc,Matrix.mul_assoc U,
      diagonal_mul_diagonal,fd,← ev]⟩

lemma top_test (h : flat A c) (hc : 0 < c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ v, part A (Y v)=Y v) (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (nc : n*c ≤ 1) :
    let v := (mass_psd Y).1.eigenvalues
    (∀ i, v i ≤ 4) ∧ ∑ i, (v i)^4 ≤ 1024 := by
  let p := mass_psd Y
  let U : Mat r := p.1.eigenvectorUnitary
  let v := p.1.eigenvalues
  let T := fun f : Fin r → ℝ => U * diagonal (fun i => (f i : ℂ)) * Uᴴ
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self p.1.eigenvectorUnitary
  have ev : mass Y = T v := by
    simpa [T,U,v,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using p.1.spectral_theorem
  have prod (f g : Fin r → ℝ) : T f * T g = T (fun i => f i*g i) := by
    unfold T
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U,diagonal_mul_diagonal]
    simp
  have tr (f : Fin r → ℝ) : (T f).trace = ((∑ i, f i : ℝ) : ℂ) := by
    unfold T
    rw [trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,trace_diagonal,Complex.ofReal_sum]
  have starT (f : Fin r → ℝ) : (T f)ᴴ = T f := by
    have diag : (diagonal (fun i => (f i:ℂ)) : Mat r)ᴴ = diagonal (fun i => (f i:ℂ)) := by
      ext i j
      by_cases e : i=j <;> simp [e,Ne.symm]
    unfold T
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,diag,Matrix.mul_assoc]
  have key (S : Finset (Fin r)) :
      (∑ i ∈ S, v i)^2 ≤ (∑ i ∈ S, v i)+(S.card:ℝ)+
        Real.sqrt (((S.card:ℝ)+S.card^2)*((∑ i ∈ S, (v i)^2)+∑ i ∈ S, v i)) := by
    let f : Fin r → ℝ := fun i => if i ∈ S then 1 else 0
    let L := T f
    have lh : L.IsHermitian := starT _
    have ll : L*L=L := by
      dsimp only [L]
      rw [prod]
      congr 1
      ext i
      simp [f]
    have ht : L.trace = (S.card : ℂ) := by simp [L,tr,f]
    have le : energy L = (S.card:ℝ) := by
      rw [energy,lh.eq,ll,ht,Complex.natCast_re]
    have u : (mass Y*L).trace.re = ∑ i ∈ S, v i := by
      rw [ev,prod,tr,Complex.ofReal_re]
      simp [f]
    have z : (mass Y*L*mass Y*L).trace.re = ∑ i ∈ S, (v i)^2 := by
      rw [ev,prod,prod,prod,tr,Complex.ofReal_re]
      simp [f,sq]
    have g := gram_le ha hg yp yg lh
    rw [Matrix.mul_assoc,ll,u] at g
    have w := (first_moment Y L).trans (bound h hc ha hg yp yg nc L (L:=L)
      (by rw [lh.eq,ll]))
    rw [z,Matrix.mul_assoc,ll,u,le,ht,show Complex.normSq (S.card : ℂ) =
        (S.card:ℝ)^2 by simpa using norm2 S.card] at w
    refine w.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
    push_cast
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl g) (add_nonneg (Nat.cast_nonneg S.card) (sq_nonneg _))
  have cap (i : Fin r) : v i ≤ 4 := by
    apply single_lim (p.eigenvalues_nonneg i)
    have g := key {i}
    norm_num at g ⊢
    exact g
  refine ⟨cap, fourth v (fun i => p.eigenvalues_nonneg i) ?_⟩
  intro S
  rcases S.eq_empty_or_nonempty with rfl|hn
  · norm_num
  have u : (∑ i ∈ S, (v i)^2) ≤ 4 * ∑ i ∈ S, v i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (cap i) (p.eigenvalues_nonneg i)
  have w : (∑ i ∈ S, v i) ≤ 4 * S.card := by
    simpa [mul_comm] using sum_le_sum (s:=S) (f:=v) (g:=fun _ => (4:ℝ)) (fun i _ => cap i)
  refine subset_lim (by exact_mod_cast card_pos.mpr hn : 1 ≤ (S.card:ℝ))
    (sum_nonneg fun i _ => p.eigenvalues_nonneg i) w ?_
  have z := key S
  push_cast at z
  exact z.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (add_le_add u le_rfl) (add_nonneg (Nat.cast_nonneg S.card) (sq_nonneg _)))))

lemma purity (h : flat A c) (hc : 0 < c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ v, part A (Y v)=Y v) (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (nc : n*c ≤ 1) : energy (mass Y)^2 ≤ 100*(n:ℝ) := by
  by_cases nz : n=0
  · subst n; simp [energy,mass]
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let p := mass_psd Y
  let U : Mat r := p.1.eigenvectorUnitary
  let v := p.1.eigenvalues
  let T := fun f : Fin r → ℝ => U * diagonal (fun i => (f i : ℂ)) * Uᴴ
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self p.1.eigenvectorUnitary
  have ev : mass Y = T v := by
    simpa [T,U,v,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using p.1.spectral_theorem
  have prod (f g : Fin r → ℝ) : T f * T g = T (fun i => f i*g i) := by
    unfold T
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U,diagonal_mul_diagonal]
    simp
  have tr (f : Fin r → ℝ) : (T f).trace = ((∑ i, f i : ℝ) : ℂ) := by
    unfold T
    rw [trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,trace_diagonal,Complex.ofReal_sum]
  have cap : (∀ i, v i ≤ 4) ∧ ∑ i, (v i)^4 ≤ 1024 := top_test h hc ha hg yp yg nc
  have sumv : (∑ i, v i) = n := by
    have e := sum_tr yg
    rw [ev,tr] at e
    exact_mod_cast e
  have en : energy (mass Y) = ∑ i, v i*v i := by
    rw [energy,p.1.eq,ev,prod,tr,Complex.ofReal_re]
  have enle : energy (mass Y) ≤ 4*n := by
    rw [en,← sumv,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (cap.1 i) (p.eigenvalues_nonneg i)
  have e3 : (mass Y*mass Y*mass Y).trace.re ≤ 4*energy (mass Y) := by
    rw [en,ev,prod,prod,tr,Complex.ofReal_re,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm (v i*v i)]
    exact mul_le_mul_of_nonneg_right (cap.1 i) (mul_self_nonneg _)
  have e4 : (mass Y*mass Y*mass Y*mass Y).trace.re ≤ 1024 := by
    rw [ev,prod,prod,prod,tr,Complex.ofReal_re]
    simpa only [show ∀ x : ℝ, x*x*x*x=x^4 by intro; ring] using
      (show (∑ i, v i*v i*v i*v i) ≤ 1024 from by
        convert cap.2 using 1
        exact sum_congr rfl fun i _ => by ring)
  obtain ⟨B,b⟩ := factor p
  have g := bound h hc ha hg yp yg nc B b
  rw [sum_tr yg,show Complex.normSq (n:ℂ)=(n:ℝ)^2 by simpa using norm2 n] at g
  have lm := first_moment Y (mass Y)
  rw [show (mass Y * mass Y).trace.re = energy (mass Y) by rw [energy,p.1.eq]] at lm
  refine end_lim nn (ep _) (show 0 ≤ gram Y (mass Y) from
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) enle lm ?_
  refine g.trans (add_le_add (by linarith only [e3]) (Real.sqrt_le_sqrt ?_))
  exact mul_le_mul_of_nonneg_left (add_le_add e4 le_rfl) (add_nonneg (ep _) (sq_nonneg _))
end
end FlatCov

theorem flat_observable_family_purity {r m n : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (Y : Fin n → Matrix (Fin r) (Fin r) ℂ)
    (yp : ∀ j, (∑ i, (A i * Y j).trace • A i) = Y j)
    (yg : ∀ i j, ((Y i).conjTranspose * Y j).trace = if i=j then 1 else 0)
    (nc : (n:ℝ)*c ≤ 1) :
    let L := ∑ i, (Y i).conjTranspose * Y i
    (L*L).trace.re^2 ≤ 100*(n:ℝ) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have t := FlatCov.purity h hc ha hg (Y:=Y) yp yg nc
  rw [FlatAction.energy,(FlatCov.mass_psd Y).1.eq] at t
  exact t
