import AFTD.Prelude
import AFTD.Kb.Tcs.LuReflectionMinimum
import AFTD.Kb.Tcs.LuReflectedHalvesIff
import AFTD.Kb.Tcs.LuPowerReflection
import AFTD.Kb.Tcs.LuJointMatchingEnds
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuWeightedWord

/-!
# lu_minimal_reflection_iff

Topic: graphs   Node: bf0a0df0e803

Provenance: helper lemma. OP-3475, arXiv:2612.15984 Conjecture 1. Weighted transfers in the local quotient. See also experiments 65052 and 65069.

Let F have odd characteristic and d≥2. The transfer trace can be X^d at length d if and only if a prescribed nonzero ground-field multiple of the reflection matrix J occurs modulo X^d at the shortest possible length 2d+2. The endpoint weights of the reflection are unrestricted.
-/

set_option maxHeartbeats 3800000
set_option maxRecDepth 5500
namespace LUMinimal
open LUPhase LUEnds Matrix Polynomial LUTight
variable {F R : Type} [Field F] [CommRing R] {d : ℕ}
lemma build (x a : R) (A B : Two R) (e : B=LUTight.flip x A) :
    gen x a*A*(rev x*B.adjugate*rev x)*gen x (-a) = (a*B.det) • rev x := by
  have p : A*rev x=rad (-1) 1*B := by
    rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two] <;> simp [LUTight.flip,rad,rev] <;> ring
  have k : gen x a*rad (-1) 1*rev x*gen x (-a)=a • rev x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gen,rad,rev,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] <;> ring
  rw [←mul_assoc,←mul_assoc,mul_assoc _ A,p,←mul_assoc,mul_assoc _ B B.adjugate,
    mul_adjugate,Matrix.mul_smul,mul_one,Matrix.smul_mul,Matrix.smul_mul,k,smul_smul,mul_comm]

lemma eraseOuter {s : List F} (hs : s.length=2*d+2) :
    ∃ a b : F, ∃ u v : List F, u.length=d ∧ v.length=d ∧ s=[a]++u++v.reverse++[b] := by
  obtain _|⟨a,t⟩ := s
  · simp at hs
  have ht : t.length=2*d+1 := by simp at hs;omega
  obtain ⟨w,j,hw,hj,e⟩ := LUMinimal.split ht
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hj
  rw [e]
  obtain ⟨u,v,hu,hv,rfl⟩ := LUMinimal.split (j:=d) (k:=d) (by omega : w.length=d+d)
  exact ⟨a,b,u,v,hu,hv,by simp⟩
end LUMinimal

open LUPhase LUEnds Polynomial in
theorem lu_minimal_reflection_iff {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    {d : ℕ} (hd : 2≤d) {c : F} (hc : c≠0) :
    (∃ w ∈ words F d, (LUJac.P X w.reverse).trace=X^d) ↔
      ∃ s ∈ words F (2*d+2), word d s=embed F d c • rev (LUEnds.point F d) := by
  constructor
  · intro he
    obtain ⟨u,hu,v,hv,e⟩ := (lu_reflected_halves_iff h2 hd).mp he
    obtain ⟨lu,nu⟩ := LUPhase.mem.mp hu
    obtain ⟨lv,nv⟩ := LUPhase.mem.mp hv
    have vp : v.prod≠0 := List.prod_ne_zero (fun h => nv _ h rfl)
    let a := c/v.prod
    have na : a≠0 := div_ne_zero hc vp
    refine ⟨[a]++u++v.reverse++[-a], LUPhase.mem.mpr ⟨by simp [lu,lv];omega,?_⟩,?_⟩
    · intro y hy
      simp only [List.mem_append,List.mem_singleton,List.mem_reverse] at hy
      rcases hy with ((rfl|h)|h)|rfl
      · exact na
      · exact nu _ h
      · exact nv _ h
      exact neg_ne_zero.mpr na
    have hdv := LUMinimal.build _ (embed F d a) _ _ e
    rw [det_word,←map_mul,show a*v.prod=c by exact div_mul_cancel₀ c vp] at hdv
    unfold word
    rw [cat,cat,cat,LUTight.backwards,prod,prod,mul_one,prod,prod,mul_one,map_neg]
    exact hdv
  · rintro ⟨s,hs,e⟩
    obtain ⟨ls,ns⟩ := LUPhase.mem.mp hs
    obtain ⟨a,b,u,v,lu,lv,rfl⟩ := LUMinimal.eraseOuter ls
    have na : a≠0 := ns _ (by simp)
    have nb : b≠0 := ns _ (by simp)
    have nu : ∀ x ∈ u, x≠0 := fun x h => ns _ (by simp [h])
    have nv : v.prod≠0 := List.prod_ne_zero (fun h => ns 0 (by simp [h]) rfl)
    let r := c/(b*v.prod)
    have t := LUMinimal.identify (by omega) lu lv (LUMinimal.endRel na nb nv e)
    obtain _|⟨y,w⟩ := u
    · simp at lu;omega
    have ny : y≠0 := nu _ (by simp)
    have nr : r≠1 := by
      intro h
      unfold r at h
      rw [h,map_one] at t
      simp only [sub_self,zero_mul,add_zero,one_mul,sub_zero,sub_eq_zero] at t
      exact LUMinimal.nonscalar y ny w (by simp at lu;omega) t
    refine ⟨y/(1-r)::w,LUPhase.mem.mpr ⟨lu,?_⟩,?_⟩
    · simp only [List.forall_mem_cons] at nu ⊢
      exact ⟨div_ne_zero ny (sub_ne_zero.mpr (Ne.symm nr)),nu.2⟩
    rw [transfer_eq]
    exact LUMinimal.scale r nr y w t
