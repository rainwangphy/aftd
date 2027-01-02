import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseOutsideTest
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparisonExists
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparison
import AFTD.Kb.GameTheoryEconomics.EfxReleaseCrossedOffers
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxReleaseSingleton
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_comparison_fixed_omission

Topic: fair_division   Node: bc5735afca04

Provenance: original. Related work: OP-7, IN-4063. From the question after experiment 103955, using minimal wanted subsets twice at the initial payments. Compare the interchangeable options in efx_terminal_pair_options and the vacancy proof in arXiv:2612.45371 §3. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md. Experiments 104032 and 104042.

For every n at least three, agent e in Fin n and good g in Fin (n+n), let u be EfxUniform.u e g, with g worth three to everyone and each other good worth one to e and two to the other agents. The conclusion is the conjunction of positivity of every entry, existence of a table satisfying EfxRelease.scopeBest (val u) u e X, and the following claim about every such table X. All bundles X i have cardinality two. Some h other than e values X e at least as highly as X h. For every such h, there is a j different from e and h and a good x in X j such that e values X j after deleting x strictly above the maximum of her values for X h and X e.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
open Finset EfxTwin EfxRelease
namespace EfxUniform

noncomputable def u {n : ℕ} (e : Fin n) (g : Fin (n+n)) (i : Fin n)
    (x : Fin (n+n)) : ℝ :=
  if i = e then (if x = g then 3 else 1) else if x = g then 3 else 2

variable {n : ℕ}

lemma pos (e : Fin n) (g : Fin (n+n)) (i : Fin n) (x : Fin (n+n)) :
    0 < u e g i x := by
  unfold u
  split_ifs <;> norm_num

variable {e : Fin n} {g : Fin (n+n)} {X : Table n (n+n)}

lemma cost {i : Fin n} (ie : i ≠ e) (B : Bag (n+n)) :
    EfxRelease.val (u e g) i B = 2 * (B.card : ℝ) + if g ∈ B then 1 else 0 := by
  have eq (x : Fin (n+n)) : u e g i x = 2 + (if x = g then 1 else 0) := by
    by_cases xg : x = g <;> norm_num [u,ie,xg]
  unfold EfxRelease.val EfxTwin.V additive_valuation
  simp only [eq,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
  rw [mul_comm (B.card : ℝ) 2]

lemma pairs (hn : 3 ≤ n) (opt : scopeBest (EfxRelease.val (u e g)) (u e g) e X) (j : Fin n) :
    (X j).card = 2 := by
  have mf (i : Fin n) : Monotone (EfxRelease.val (u e g) i) :=
    fun _ _ sub => EfxRelease.monotone (pos e g) i sub
  have cl := (efx_release_comparison (f:=EfxRelease.val (u e g)) (e:=e) (pos e g) mf).1 X opt
  have cover : univ.biUnion X = univ := by
    ext x
    obtain ⟨i,xi⟩ := opt.1.1.2 x
    exact iff_of_true (mem_biUnion.mpr ⟨i,mem_univ _,xi⟩) (mem_univ _)
  have total : (∑ i, (X i).card) = (∑ _i : Fin n, 2 : ℕ) := by
    rw [← card_biUnion (fun i _ k _ ik => opt.1.1.1 i k ik),cover]
    simp [mul_two]
  have twice (i : Fin n) (ie : i ≠ e) (A B : Bag (n+n))
      (big : 2 ≤ A.card) (le : EfxRelease.val (u e g) i A ≤ EfxRelease.val (u e g) i B) :
      2 ≤ B.card := by
    by_contra! small
    have la : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast big
    have lb : (B.card : ℝ) ≤ 1 := by exact_mod_cast (show B.card ≤ 1 by omega)
    rw [cost ie A,cost ie B] at le
    split_ifs at le <;> linarith
  have upper (k : Fin n) : (X k).card ≤ 2 := by
    by_contra! large
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (X k).card by omega)
    have big : 2 ≤ ((X k).erase x).card := by
      rw [card_erase_of_mem hx]
      omega
    have reg (i : Fin n) (ie : i ≠ e) : 2 ≤ (X i).card := by
      refine twice i ie _ _ big ?_
      by_cases ke : k = e
      · subst k
        exact cl i ie x hx
      exact opt.1.2.2 i ie k ke x hx
    obtain ⟨a,ae,pay⟩ := opt.2.1
    have pile := twice a ae _ _ (reg a ae) pay
    have lt : (∑ _i : Fin n, 2 : ℕ) < ∑ i, (X i).card := by
      refine sum_lt_sum ?_ ⟨k,mem_univ _,large⟩
      intro i _
      by_cases ie : i = e
      · subst i
        exact pile
      exact reg i ie
    exact lt.ne total.symm
  refine le_antisymm (upper j) ?_
  by_contra! small
  have lt : (∑ i, (X i).card) < (∑ _i : Fin n, 2 : ℕ) :=
    sum_lt_sum (fun i _ => upper i) ⟨j,mem_univ _,small⟩
  exact lt.ne total

end EfxUniform

open Finset EfxTwin EfxRelease
namespace EfxUniform
variable {n : ℕ} {e : Fin n} {g : Fin (n+n)} {X : Table n (n+n)}

lemma outside (hn : 3 ≤ n) (opt : scopeBest (EfxRelease.val (u e g)) (u e g) e X) :
    g ∉ X e := by
  intro ge
  obtain ⟨h,he,_⟩ := opt.2.1
  have hm : h ∈ univ.erase e := mem_erase.mpr ⟨he,mem_univ _⟩
  have size : 0 < ((univ.erase e).erase h).card := by
    rw [card_erase_of_mem hm,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj⟩ := card_pos.mp size
  obtain ⟨jh,jm⟩ := mem_erase.mp hj
  have je := (mem_erase.mp jm).1
  have gh : g ∉ X h := disjoint_left.mp (opt.1.1.1 e h he.symm) ge
  have gj : g ∉ X j := disjoint_left.mp (opt.1.1.1 e j je.symm) ge
  have win : EfxRelease.val (u e g) h (X h) < EfxRelease.val (u e g) h (X e) := by
    rw [cost he (X h),cost he (X e),pairs hn opt h,pairs hn opt e,if_neg gh,if_pos ge]
    norm_num
  have cl := (efx_release_comparison (pos e g) (fun i => fun _ _ sub => EfxRelease.monotone (pos e g) i sub)).1 X opt
  obtain ⟨Y,oy,inc,_,ye,same,_⟩ := releaseTake opt.1 (pos e g) (Subset.refl _) cl he win
  refine opt.2.2 Y oy ⟨j,je,?_⟩ inc
  have equal : EfxRelease.val (u e g) j (X j) = EfxRelease.val (u e g) j (X h) := by
    rw [cost je (X j),cost je (X h),pairs hn opt j,pairs hn opt h,if_neg gj,if_neg gh]
  simpa [ye,same j je jh] using equal.le

lemma avoid (hn : 3 ≤ n) (opt : scopeBest (EfxRelease.val (u e g)) (u e g) e X)
    (h : Fin n) (he : h ≠ e) (le : EfxRelease.val (u e g) h (X h) ≤ EfxRelease.val (u e g) h (X e)) :
    g ∉ X h := by
  intro gh
  have ge := outside hn opt
  rw [cost he (X h),cost he (X e),pairs hn opt h,pairs hn opt e,if_pos gh,if_neg ge] at le
  norm_num at le

end EfxUniform

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxRelease

theorem efx_comparison_fixed_omission {n : ℕ} (hn : 3 ≤ n)
    (e : Fin n) (g : Fin (n+n)) :
    let u := EfxUniform.u e g
    (∀ i x, 0 < u i x) ∧
    (∃ X, EfxRelease.scopeBest (EfxRelease.val u) u e X) ∧
    ∀ X, EfxRelease.scopeBest (EfxRelease.val u) u e X →
      (∀ i, (X i).card = 2) ∧
      (∃ h, h ≠ e ∧ EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e)) ∧
      ∀ h, h ≠ e → EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e) →
        ∃ j, j ≠ e ∧ j ≠ h ∧ ∃ x ∈ X j,
          max (EfxRelease.val u e (X h)) (EfxRelease.val u e (X e)) < EfxRelease.val u e ((X j).erase x) := by
  intro u
  have hu : ∀ i x, 0 < u i x := EfxUniform.pos e g
  refine ⟨hu,?_,?_⟩
  · obtain ⟨X,hx,_⟩ := efx_release_comparison_exists (by omega : 2 ≤ n) (by omega) u hu e
      (EfxRelease.val u) (fun i => fun _ _ sub => EfxRelease.monotone hu i sub)
    exact ⟨X,hx⟩
  intro X opt
  have sizes := EfxUniform.pairs hn opt
  refine ⟨sizes,opt.2.1,?_⟩
  intro h he le
  have ge := EfxUniform.outside hn opt
  have gh := EfxUniform.avoid hn opt h he le
  obtain ⟨j,gj⟩ := opt.1.1.2 g
  have je : j ≠ e := fun eq => ge (eq ▸ gj)
  have jh : j ≠ h := fun eq => gh (eq ▸ gj)
  have nn : ((X j).erase g).Nonempty := by
    rw [← card_pos,card_erase_of_mem gj,sizes]
    decide
  obtain ⟨x,hx⟩ := nn
  obtain ⟨xg,xj⟩ := mem_erase.mp hx
  have cost (a : Fin n) (ga : g ∉ X a) : EfxRelease.val u e (X a) = 2 := by
    have eq (x) (xA : x ∈ X a) : u e x = 1 := by
      have ne : x ≠ g := fun h => ga (h ▸ xA)
      simp [u,EfxUniform.u,ne]
    unfold EfxRelease.val EfxTwin.V additive_valuation
    calc
      _ = ∑ _x ∈ X a, (1:ℝ) := sum_congr rfl eq
      _ = 2 := by simp [sizes]
  have sub : {g} ⊆ (X j).erase x :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨xg.symm,gj⟩)
  refine ⟨j,je,jh,x,xj,lt_of_lt_of_le ?_ (monotone hu e sub)⟩
  rw [cost h gh,cost e ge]
  norm_num [u,EfxUniform.u,EfxRelease.val,EfxTwin.V,additive_valuation]
