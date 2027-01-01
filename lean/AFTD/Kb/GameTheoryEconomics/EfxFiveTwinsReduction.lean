import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxIntegerIndependentPerturbation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxExistsOfPositivePerturbations
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_five_twins_reduction

Topic: fair_division   Node: a5bfb4d698ab

Provenance: helper lemma. OP-7, IN-3872. First duplication at k=4 in arXiv:2410.13580, Conjecture 1. Adapt arXiv:2612.45371, Proposition 6 and Appendices C.1, D.1–D.2 to three free bundles with the twins as cutters. The earlier two-helper division is in efx_three_agents_additive_exists.

If some nonnegative additive instance on five agents with a pair of equal valuations has no complete EFX allocation, there is such an instance on at least three goods with positive entries and distinct subset sums in each row, with the equal pair last and the first three agents as helpers. In a partition into five slots, three are free if two distinct helpers can receive the other two and pass every one-good deletion test. There exist free A,B,T such that their minimum common value K is positive and maximized among all free triples. T has value K. A and B each exceed K and every one-good deletion brings their common value down to at most K. At this T minimize, over all such choices of A,B, the sum over helpers and over D in A,B of the maximum of that helper’s value of T and all her deletion values of D. For the chosen triple, in every seating of two helpers, the missing helper strictly prefers some deletion of an occupied slot to each of A,B,T. Moreover any prescribed pair of helpers can be seated, with each strictly preferring her own slot to each of A,B,T. The seating may depend on the pair.
-/

open EfxThreeFree EfxTwin
namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ}

lemma sort (x y : Fin 5) (h : x ≠ y) :
    ∃ e : Equiv.Perm (Fin 5), e 3 = x ∧ e 4 = y := by
  let p := Equiv.swap (3 : Fin 5) x
  have px : p 3 = x := Equiv.swap_apply_left _ _
  have eq : p.symm y ≠ 3 := by
    intro t
    have hh : y = x := by rw [← p.apply_symm_apply y,t,px]
    exact h hh.symm
  exact ⟨(Equiv.swap 4 (p.symm y)).trans p,
    by rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) eq.symm,px],
    by rw [Equiv.trans_apply,Equiv.swap_apply_left,p.apply_symm_apply]⟩

lemma generic (v : Fin 5 → Fin m → ℝ) (h : ∀ i x, 0 < v i x)
    (t : v 3 = v 4) (bad : ¬∃ σ, is_efx_goods v σ) :
    ∃ (u : Rows m) (w : Row m), (∀ i, Pos (u i)) ∧ Pos w ∧
      (∀ i, Function.Injective (EfxTwin.V (u i))) ∧ Function.Injective (EfxTwin.V w) ∧
      ¬∃ σ, is_efx_goods (profile u w) σ := by
  obtain ⟨z,hz,ind,cmp,_⟩ := efx_integer_independent_perturbation v h 1 one_pos
  let u : Rows m := ![z 0,z 1,z 2]
  let pick : Fin 5 → Fin 5 := ![0,1,2,3,3]
  have info (i) : v i = v (pick i) ∧ profile u (z 3) i = z (pick i) := by
    fin_cases i <;> first | exact ⟨rfl,rfl⟩ | exact ⟨t.symm,rfl⟩
  refine ⟨u,z 3,?_,fun x => (hz 3 x).1,?_,distinct (ind 3),?_⟩
  · intro i x
    fin_cases i
    · exact (hz 0 x).1
    · exact (hz 1 x).1
    · exact (hz 2 x).1
  · intro i
    fin_cases i
    · exact distinct (ind 0)
    · exact distinct (ind 1)
    · exact distinct (ind 2)
  rintro ⟨σ,hσ⟩
  apply bad
  refine ⟨σ,?_⟩
  intro i j ne x hx
  have a := hσ i j ne x hx
  rw [(info i).2] at a
  rw [(info i).1]
  exact le_of_not_gt (fun e => (cmp (pick i) _ _ e).not_ge a)

lemma small (v : Fin 5 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ v i g) (hm : m < 3) :
    ∃ σ, is_efx_goods v σ := by
  let s : Fin m → Fin 5 := fun g => ⟨g.val,by omega⟩
  refine ⟨s,?_⟩
  intro i j _ g hg
  have inj : Function.Injective s := fun a b h => Fin.ext (congrArg (fun i : Fin 5 => i.val) h)
  have e : (bundle_of s j).erase g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ne,mx⟩ := mem_erase.mp hx
    exact ne (inj (((mem_filter.mp mx).2).trans ((mem_filter.mp hg).2).symm))
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (empty_subset _) (fun x _ _ => hu i x)
end EfxThreeFree

theorem efx_five_twins_reduction
    (no : ¬ (∀ (m : ℕ) (v : Fin 5 → Fin m → ℝ), (∀ i g, 0 ≤ v i g) →
      (∃ a b, a ≠ b ∧ v a = v b) → ∃ σ, is_efx_goods v σ)) :
    ∃ (m : ℕ) (u : Fin 3 → Fin m → ℝ) (w : Fin m → ℝ) (T A B : Finset (Fin m)),
      3 ≤ m ∧ (∀ i g, 0 < u i g) ∧ (∀ g, 0 < w g) ∧
      (∀ i, Function.Injective (additive_valuation (u i))) ∧ Function.Injective (additive_valuation w) ∧
      (¬∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ) ∧
      0 < EfxTwin.V w T ∧ Cap u w (EfxTwin.V w T) ∧ Minimum u w T A B ∧ Block u A B T ∧
      ∀ i j, i ≠ j → Strong u i j A B T := by
  classical
  push Not at no
  obtain ⟨m,v,hv,⟨x,y,ne,same⟩,bad⟩ := no
  have hm : 3 ≤ m := le_of_not_gt (fun lt => by
    obtain ⟨σ,ok⟩ := small v hv lt
    exact bad σ ok)
  obtain ⟨e,ex,ey⟩ := EfxThreeFree.sort x y ne
  let p := fun i => v (e i)
  have no' : ¬∃ σ, is_efx_goods p σ := by
    rintro ⟨σ,hs⟩
    have eq (i) : bundle_of (fun x => e (σ x)) (e i) = bundle_of σ i := by
      ext x; simp [bundle_of]
    apply bad (fun x => e (σ x))
    intro i j hij
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    rw [eq,eq]
    exact hs a b (fun h => hij (congrArg e h))
  have lose : ∃ r : ℝ, 0 < r ∧ ¬∃ σ, is_efx_goods (fun i g => p i g + r) σ := by
    by_contra! ha
    apply no'
    exact efx_exists_of_positive_perturbations p ha
  obtain ⟨r,hr,nos⟩ := lose
  obtain ⟨u,w,hu,hw,iu,iw,failure⟩ := EfxThreeFree.generic _ (fun i g =>
    add_pos_of_nonneg_of_pos (hv (e i) g) hr) (by funext g; simp only [ex,ey,same]) nos
  obtain ⟨T,A,B,ok⟩ := efx_twin_three_reserves hm u w hu hw iw failure
  exact ⟨m,u,w,T,A,B,hm,hu,hw,iu,iw,failure,ok⟩
