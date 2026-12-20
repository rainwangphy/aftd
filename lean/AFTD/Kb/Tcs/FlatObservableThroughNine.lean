import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableEightDiagramMatches
import AFTD.Kb.Tcs.FlatObservableEightCertificateSum
import AFTD.Kb.Tcs.FlatObservableNineDiagramMatches
import AFTD.Kb.Tcs.FlatObservableNineCertificateSum
import AFTD.Kb.Tcs.FlatObservableThroughSeven
import AFTD.Kb.Tcs.FlatObservableCubicBound
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# flat_observable_through_nine

Topic: quantum   Node: 018c44b3b105

Provenance: original. Related work: OP-4066, motivated by arXiv:2610.36076 Theorem 2. The trace method of flat_observable_through_seven with the one-label certificates found in experiments 70198, 70200 and 70201.

Let r and m be natural numbers with 2 ≤ r ≤ 9 and m ≥ 1. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose c is a positive real number and for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Then r(r+1)² ≤ (m+r+1)².
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace Proof8
open FlatMoment UpperGram
open QUniform
noncomputable section
set_option maxHeartbeats 220000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma impossible {B : Fam 8 16} (h : Conditions B) : False := by
  have he := aggregate _ (FlatMoment.F B ∘ pick reps) flat_observable_eight_certificate_sum
  rw [econs,eapp,etimes,collect_ok h.herm _ _ _ (flat_observable_eight_diagram_matches).2,path_ok h _ _ (flat_observable_eight_diagram_matches).1,add_zero,
    Function.comp_apply,show pick reps 0 = [] from rfl,blank] at he
  have e : 0 ≤ evalTerms (FlatMoment.F B) paired := half_pos h.herm (by decide) atlas w y
  have g : 0 < ((47913221740004334142507403750240805229842417717647482777796985237087317989951491159028368:ℤ):ℝ)*(↑(16:ℕ):ℝ)^6 +
      ((9216:ℤ):ℝ)*evalTerms (FlatMoment.F B) paired := by positivity
  exact g.ne he.symm

end
end Proof8

theorem flat_observable_through_eight {r m : ℕ} (hr : 2 ≤ r) (hs : r ≤ 8) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2) :
    r*(r+1)^2 ≤ (m+r+1)^2 := by
  by_cases h : r ≤ 7
  · exact flat_observable_through_seven hr h hm A c p ha ht hg hf
  have eqr : r = 8 := by omega
  subst r
  have q := (flat_observable_cubic_bound hr hm A ha ht hg hf).1
  by_cases hl : 17 ≤ m
  · nlinarith
  have eqm : m = 16 := by
    by_contra he
    have hu : m ≤ 15 := by omega
    nlinarith
  subst m
  have hflat : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f,Matrix.mul_one] using hf x
  have hc := QUniform.scale hflat ht hg
  norm_num at hc
  have ec : c = 16/72 := by linarith
  subst c
  exact (Proof8.impossible (B:=A) ⟨ha,ht,hg,hflat⟩).elim

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace Proof9
open FlatMoment UpperGram
open QUniform
noncomputable section
set_option maxHeartbeats 220000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma impossible {B : Fam 9 19} (h : Conditions B) : False := by
  have he := aggregate _ (FlatMoment.F B ∘ pick reps) flat_observable_nine_certificate_sum
  rw [econs,eapp,etimes,collect_ok h.herm _ _ _ (flat_observable_nine_diagram_matches).2,path_ok h _ _ (flat_observable_nine_diagram_matches).1,add_zero,
    Function.comp_apply,show pick reps 0 = [] from rfl,blank] at he
  have e : 0 ≤ evalTerms (FlatMoment.F B) paired := half_pos h.herm (by decide) atlas w y
  have g : 0 < ((21862088734896108029469480324635107735798164933092186489338298613847772195377124980887213578910:ℤ):ℝ)*(↑(19:ℕ):ℝ)^6 +
      ((450018990:ℤ):ℝ)*evalTerms (FlatMoment.F B) paired := by positivity
  exact g.ne he.symm

end
end Proof9

theorem flat_observable_through_nine {r m : ℕ} (hr : 2 ≤ r) (hs : r ≤ 9) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2) :
    r*(r+1)^2 ≤ (m+r+1)^2 := by
  by_cases h : r ≤ 8
  · exact flat_observable_through_eight hr h hm A c p ha ht hg hf
  have eqr : r = 9 := by omega
  subst r
  have q := (flat_observable_cubic_bound hr hm A ha ht hg hf).1
  by_cases hl : 20 ≤ m
  · nlinarith
  have eqm : m = 19 := by
    by_contra he
    have hu : m ≤ 18 := by omega
    nlinarith
  subst m
  have hflat : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f,Matrix.mul_one] using hf x
  have hc := QUniform.scale hflat ht hg
  norm_num at hc
  have ec : c = 19/90 := by linarith
  subst c
  exact (Proof9.impossible (B:=A) ⟨ha,ht,hg,hflat⟩).elim
