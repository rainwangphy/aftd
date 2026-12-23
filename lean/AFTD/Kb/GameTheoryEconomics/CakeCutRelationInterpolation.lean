import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeRationalIndependenceCriterion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_cut_relation_interpolation

Topic: fair_division   Node: 506404cbd318

Provenance: helper lemma. OP-4191, IN-2625. The finite independence hypothesis of cake_rational_independence_criterion can be used to prescribe simultaneous changes on all rational linear relations at any finite set of interior cuts.

Let K be a linearly ordered field with the order topology, and let n agents have order automorphisms E_i of K satisfying this hypothesis. For every finite nonempty set P of points strictly between 0 and 1 there are y in P and an agent c such that for every i other than c, E_i(y) is outside the rational linear span of 1 and the values E_i(x) at all the other x in P. Fix a finite set P of interior points and arbitrary functions b_i from K to K. There are maps u(z,x) in K and rational linear maps L(z,i) from K to K for each parameter z in K. At zero both u(0,·) and every L(0,i) are the identity. For each fixed x and i, u(z,x) and L(z,i)(x) are continuous in z at zero. At every z, u(z,x)=x outside P, L(z,i)(1)=1−z b_i(1), and for x in P we have E_i(u(z,x))=L(z,i)(E_i(x))+z b_i(x).
-/

open Finset Filter Topology
set_option maxHeartbeats 1800000
namespace CakeFlex
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma sep (S : Set K) (x : K) (h : x ∉ Submodule.span ℚ S) :
    ∃ f : K →ₗ[ℚ] ℚ, f x = 1 ∧ ∀ y ∈ S, f y = 0 := by
  obtain ⟨g,ng,hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨(g x)⁻¹ • g, ?_, ?_⟩
  · simp only [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ ng]
  intro y hy
  have hy' : g y ∈ (Submodule.span ℚ S).map g := ⟨y,Submodule.subset_span hy,rfl⟩
  rw [hg,Submodule.mem_bot] at hy'
  simp [hy']

end CakeFlex

theorem cake_cut_relation_interpolation {n : ℕ} {K : Type}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    (E : Fin n → K ≃o K)
    (free : (∀ P : Finset K, P.Nonempty → (∀ z ∈ P, 0 < z ∧ z < 1) →
        ∃ y ∈ P, ∃ c : Fin n, ∀ i ≠ c, E i y ∉
          Submodule.span ℚ (insert 1 (E i '' (↑(P.erase y) : Set K)))))
    (P : Finset K) (inter : ∀ x ∈ P, 0 < x ∧ x < 1) (b : Fin n → K → K) :
    ∃ (u : K → K → K) (L : K → Fin n → K →ₗ[ℚ] K),
      (∀ x, u 0 x = x) ∧ (∀ x, ContinuousAt (fun z => u z x) 0) ∧
      (∀ i x, L 0 i x = x) ∧ (∀ i x, ContinuousAt (fun z => L z i x) 0) ∧
      (∀ z i, L z i 1 = 1 - z * b i 1) ∧
      (∀ z, ∀ x ∉ P, u z x = x) ∧
      (∀ z i, ∀ x ∈ P, E i (u z x) = L z i (E i x) + z * b i x) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|ne
    · refine ⟨fun _ x => x,fun z i => (1 - z * b i 1) • LinearMap.id,
        fun _ => rfl,fun _ => continuousAt_const,?_,?_,?_,fun _ _ _ => rfl,by simp⟩
      · simp
      · intro i x
        simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul]
        fun_prop
      simp
    obtain ⟨y,hy,c,hc⟩ := free P ne inter
    obtain ⟨u,L,u0,uc,l0,lc,l1,out,base⟩ := ih (P.erase y) (erase_ssubset hy)
      (fun x hx => inter x (mem_of_mem_erase hx))
    let S (i : Fin n) : Set K := insert 1 (E i '' (↑(P.erase y) : Set K))
    have existsf (i : Fin n) : ∃ f : K →ₗ[ℚ] ℚ, (i ≠ c → f (E i y) = 1) ∧
        ∀ w ∈ S i, f w = 0 := by
      by_cases eq : i=c
      · exact ⟨0,fun h => (h eq).elim,fun _ _ => rfl⟩
      obtain ⟨f,h,h'⟩ := CakeFlex.sep (S i) _ (hc i eq)
      exact ⟨f,fun _ => h,h'⟩
    choose f fy fs using existsf
    let v (z : K) := (E c).symm (L z c (E c y) + z * b c y)
    have v0 : v 0 = y := by simp [v,l0]
    have vc : ContinuousAt v 0 := (E c).symm.continuous.continuousAt.comp
      ((lc c (E c y)).add (continuousAt_id.mul continuousAt_const))
    let d (z : K) (i : Fin n) := E i (v z) - (L z i (E i y) + z * b i y)
    have d0 (i) : d 0 i = 0 := by simp [d,v0,l0]
    have dc (i) : ContinuousAt (fun z => d z i) 0 :=
      ((E i).continuous.continuousAt.comp vc).sub
        ((lc i (E i y)).add (continuousAt_id.mul continuousAt_const))
    refine ⟨fun z x => if x=y then v z else u z x,
      fun z i => L z i + (f i).smulRight (d z i),?_,?_,?_,?_,?_,?_,?_⟩
    · intro x
      by_cases e : x=y
      · simp [e,v0]
      simp [e,u0]
    · intro x
      by_cases e : x=y
      · simpa only [if_pos e] using vc
      simpa only [if_neg e] using uc x
    · intro i x
      simp [l0,d0]
    · intro i x
      simp only [LinearMap.add_apply,LinearMap.smulRight_apply,Rat.smul_def]
      exact (lc i x).add (continuousAt_const.mul (dc i))
    · intro z i
      simp [l1,fs i 1 (Set.mem_insert _ _)]
    · intro z x nx
      have e : x ≠ y := fun e => nx (e ▸ hy)
      simpa only [if_neg e] using out z x (fun m => nx (mem_of_mem_erase m))
    intro z i x hx
    simp only [LinearMap.add_apply,LinearMap.smulRight_apply]
    by_cases e : x=y
    · subst x
      rw [if_pos rfl]
      by_cases eq : i=c
      · subst i
        have dd : d z c = 0 := by simp [d,v]
        simp [dd,v]
      rw [fy i eq,one_smul]
      unfold d
      abel
    have q := mem_erase.mpr ⟨e,hx⟩
    have w : E i x ∈ S i := Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ q)
    rw [if_neg e,fs i _ w,zero_smul,add_zero,base z i x q]
