import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.EpistemicSlotMatching
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# epistemic_joint_bundle_owner

Topic: fair_division   Node: 3c684959bb2b

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. A single-bundle ownership theorem using the matching and residual arguments of epistemic_slot_matching and epistemic_residual_extension with the incidence relation reversed.

Fix any one bundle S in a profile of monotone real valuations of m goods by n agents. Suppose at least one agent has an EEFX certificate for S at factor one and at least one agent, possibly different, can receive S in an allocation in which each other agent values her own bundle at least as much as S with any one good deleted. Then there is an agent who satisfies both of those requirements for S. The witnessing allocations can differ.
-/

open JointCut Finset
open scoped Classical

theorem epistemic_joint_bundle_owner {n m : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i))
    (S : Finset (Fin m))
    (front : ∃ i, is_alpha_eefx_bundle (v i) n 1 S)
    (back : ∃ r, ∃ Y : Fin m → Fin n, bundle_of Y r = S ∧
      ∀ i, i ≠ r → ∀ g ∈ S, v i (S.erase g) ≤ v i (bundle_of Y i)) :
    ∃ r, is_alpha_eefx_bundle (v r) n 1 S ∧
      ∃ Y : Fin m → Fin n, bundle_of Y r = S ∧
        ∀ i, i ≠ r → ∀ g ∈ S, v i (S.erase g) ≤ v i (bundle_of Y i) := by
  obtain ⟨t,ft⟩ := front
  obtain ⟨r,Y,yr,paid⟩ := back
  let P := bundle_of Y
  have hp : Part P := by
    refine ⟨?_,fun g => ⟨Y g,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
    intro i j ne
    exact disjoint_left.mpr fun _ a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  let E (j i : Fin n) := ∀ g ∈ S, v i (S.erase g) ≤ v i (P j)
  obtain ⟨B,rb,_,p,_,_,avoid,rematch⟩ := epistemic_slot_matching univ r (mem_univ _) E
  -- Each non-root slot is adjacent to its own index.
  have into (j) (hj : j ∈ B) : p j ∈ B := by
    by_contra out
    exact avoid _ (mem_univ _) out j hj (paid _ (fun e => out (e.symm ▸ rb)))
  have stays (i) (hi : i ∈ B) : p.symm i ∈ B := by
    have e : B.image p = B := eq_of_subset_of_card_le
      (image_subset_iff.mpr into) (by rw [card_image_of_injective _ p.injective])
    obtain ⟨u,hu,eq⟩ := mem_image.mp (show i ∈ B.image p by rwa [e])
    rwa [← eq,p.symm_apply_apply]
  by_cases found : ∃ b ∈ B, is_alpha_eefx_bundle (v b) n 1 S
  · obtain ⟨b,hb,fb⟩ := found
    obtain ⟨q,fix,qr,matchB⟩ := rematch _ (stays b hb)
    obtain ⟨w,fw,ww⟩ := SlotMatching.extendOn B B (q.trans p) (Subset.refl _)
      (fun i hi => into _ (kept fix i hi)) (fun _ _ _ _ h => (q.trans p).injective h)
    have wr : w r = b := by rw [ww r rb,Equiv.trans_apply,qr,p.apply_symm_apply]
    have hx := permute hp w.symm
    obtain ⟨σ,hs⟩ := EpistemicBridge.realize _ hx.1 hx.2
    refine ⟨b,fb,σ,?_,?_⟩
    · rw [hs,Function.comp_apply,← wr,w.symm_apply_apply]
      exact yr
    intro i ne
    rw [hs, Function.comp_apply]
    obtain ⟨j,rfl⟩ := w.surjective i
    rw [w.symm_apply_apply]
    have nr : j ≠ r := fun e => ne ((congrArg w e).trans wr)
    change E j (w j)
    by_cases hj : j ∈ B
    · rw [ww j hj]
      exact matchB j hj nr
    · rw [fw j hj]
      exact paid _ nr
  -- Move S to t and redistribute t's old offer and the group's offers.
  have out : t ∉ B := fun ht => found ⟨t,ht,ft⟩
  let Z := P ∘ Equiv.swap r t
  have hZ : Part Z := permute hp _
  have zt : Z t = S := by simpa [Z,P] using yr
  have fixed (j) (hj : j ∉ B) (ne : j ≠ t) : Z j = P j := by
    rw [show Z j = P (Equiv.swap r t j) from rfl,
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem rb hj).symm ne]
  have rej : Reject v Z B := by
    intro i hi j hj acc
    by_cases e : j = t
    · subst j
      have hf := acc.1
      rw [zt] at hf
      exact found ⟨i,hi,hf⟩
    apply avoid j (mem_univ _) hj (p.symm i) (stays i hi)
    rw [p.apply_symm_apply]
    intro g hg
    have a := acc.2 t out
    rw [zt,fixed _ hj e] at a
    exact ((hv i).2 _ _ (erase_subset _ _)).trans a
  obtain ⟨X,hx,lock,pay⟩ := epistemic_residual_extension hv B Z hZ rej
  obtain ⟨σ,hs⟩ := EpistemicBridge.realize _ hx.1 hx.2
  refine ⟨t,ft,σ,(hs t).trans ((lock t out).trans zt),?_⟩
  intro i ne g hg
  rw [hs]
  by_cases h : i ∈ B
  · have a := (pay i h).2 t out
    rw [zt] at a
    exact ((hv i).2 _ _ (erase_subset _ _)).trans a
  rw [lock _ h,fixed _ h ne]
  exact paid i (ne_of_mem_of_not_mem rb h).symm _ hg
