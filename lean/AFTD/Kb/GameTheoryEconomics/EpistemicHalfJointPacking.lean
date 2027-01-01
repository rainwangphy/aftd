import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicRestrictedPacking
import AFTD.Kb.GameTheoryEconomics.EpistemicPartialMatching
import AFTD.Kb.GameTheoryEconomics.EpistemicDeletionPrepayments
import AFTD.Kb.GameTheoryEconomics.EpistemicDisjointReverseSlots
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_half_joint_packing

Topic: fair_division   Node: 4e6e93c28c78

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. A distinct-owner partial allocation for the original global tests in OP-4721. With Z empty, at least half the agents pass both tests on their disjoint bundles. Completion and the other agents remain open.

For every number m of goods, every number n of agents at least three and every profile of nonnegative monotone real valuations on the goods, fix any subset Z of agents such that the empty bundle is an EEFX bundle at factor one for each member of Z with n agents. There exist a set H of agents containing Z and a family of bundles P indexed by all n agents such that twice the cardinality of H is at least the sum of n and the cardinality of Z, P is empty on Z and the bundles indexed by H are pairwise disjoint. For every agent i in H the bundle P i is an EEFX bundle at factor one for i with n agents. For every such i and every agent r satisfying either r equals i or n is at least four there exists a complete allocation giving P i to r in which every agent j distinct from r values her assigned bundle at least as much as each one-good deletion of P i. All tests use the original agents and goods. There is no coverage condition on P.
-/

namespace PartialSeats
open JointCut SeatPacking Finset
open scoped Classical
set_option maxHeartbeats 1200000
variable {m n : ℕ} {v : ProfileM n m} {X P : PartsM n m} {A Z : Finset (Fin n)}

def Joint (v : ProfileM n m) (i : Fin n) (S : Finset (Fin m)) : Prop :=
  is_alpha_eefx_bundle (v i) n 1 S ∧ ∀ r, r = i ∨ 4 ≤ n → Reverse v r S

def Target (v : ProfileM n m) (Z : Finset (Fin n)) : Prop :=
  ∃ (H : Finset (Fin n)) (P : PartsM n m), Z ⊆ H ∧ n + Z.card ≤ 2 * H.card ∧
    (∀ i ∈ Z, P i = ∅) ∧ (∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (P i) (P j)) ∧
    ∀ i ∈ H, Joint v i (P i)

def Held (v : ProfileM n m) (A Z : Finset (Fin n)) (P : PartsM n m) : Prop :=
  (∀ i ∉ A ∪ Z, ∀ j ∉ A ∪ Z, i ≠ j → Disjoint (P i) (P j)) ∧
  ∀ i ∉ A ∪ Z, Joint v i (P i)

lemma finish (hn : 3 ≤ n) (small : 2*A.card + Z.card ≤ n)
    (free : ∀ i ∈ Z, is_alpha_eefx_bundle (v i) n 1 ∅)
    (d : Disjoint A Z) (held : Held v A Z P) : Target v Z := by
  let Y (i) := if i ∈ Z then ∅ else P i
  refine ⟨Aᶜ,Y,fun i hi => mem_compl.mpr (fun h => disjoint_left.mp d h hi),?_,
    fun i hi => if_pos hi,?_,?_⟩
  · rw [card_compl,Fintype.card_fin]
    omega
  · intro i hi j hj ne
    by_cases iz : i ∈ Z
    · simp [Y,iz]
    by_cases jz : j ∈ Z
    · simp [Y,jz]
    simp only [Y,if_neg iz,if_neg jz]
    exact held.1 _ (notMem_union.mpr ⟨mem_compl.mp hi,iz⟩) _
      (notMem_union.mpr ⟨mem_compl.mp hj,jz⟩) ne
  intro i hi
  by_cases iz : i ∈ Z
  · rw [show Y i = ∅ from if_pos iz]
    refine ⟨free i iz,?_⟩
    intro r _
    by_contra no
    simpa using nonemptyBad hn no
  rw [show Y i = P i from if_neg iz]
  exact held.2 _ (notMem_union.mpr ⟨mem_compl.mp hi,iz⟩)

lemma supply (hn : 3 ≤ n) (hv : ∀ i, is_monotone_valuation (v i))
    {A T : Finset (Fin n)} (sub : A ⊆ T) (active : A.Nonempty) (fr : Frozen v A T P) :
    ∃ (X : PartsM n m) (G : Finset (Fin n)), Fits v A T P X ∧ G ⊆ T ∧
      T.card ≤ G.card + max (if n = 3 then 1 else 2) (n - A.card) ∧
      ∀ t ∈ G, ∀ i ∈ A, ∀ r, r = i ∨ 4 ≤ n → Reverse v r (X t) := by
  by_cases h : A = univ
  · subst A
    have eq : T = univ := Subset.antisymm (subset_univ _) sub
    subst T
    obtain ⟨X,e,d,f,w⟩ := epistemic_disjoint_reverse_slots hn v hv
    refine ⟨X,univ.erase e,⟨d,by simp,?_⟩,erase_subset _ _,?_,?_⟩
    · intro j _
      obtain ⟨i,hi⟩ := f j
      exact ⟨i,mem_univ _,hi⟩
    · rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      split <;> omega
    · exact fun t ht _ _ r _ => w t (mem_erase.mp ht).1 r
  have out : (Aᶜ).Nonempty := by
    by_contra no
    apply h
    exact eq_univ_of_forall fun j => by
      by_contra nj
      exact no ⟨j,mem_compl.mpr nj⟩
  by_cases three : n = 3
  · obtain ⟨X,G,f,g,l,w⟩ := epistemic_restricted_packing hn hv sub active fr Aᶜ Subset.rfl
    rw [card_compl,Fintype.card_fin] at l
    refine ⟨X,G,f,g,by omega,?_⟩
    intro t ht i hi r hr
    have e : r = i := hr.resolve_right (by omega)
    subst r
    obtain ⟨k,hk⟩ := out
    exact w t ht _ ⟨k,mem_erase.mpr ⟨fun e => mem_compl.mp hk (e.symm ▸ hi),hk⟩⟩
  let q := max 2 (n - A.card)
  obtain ⟨L,inc,_,eq⟩ := exists_subsuperset_card_eq (subset_univ (Aᶜ))
    (show (Aᶜ).card ≤ q by rw [card_compl,Fintype.card_fin]; exact le_max_right _ _)
    (by rw [card_univ,Fintype.card_fin]; unfold q; omega)
  obtain ⟨X,G,f,g,l,w⟩ := epistemic_restricted_packing hn hv sub active fr L inc
  rw [eq] at l
  refine ⟨X,G,f,g,by rw [if_neg three]; exact l,?_⟩
  intro t ht i hi r _
  apply w t ht r
  apply card_pos.mp
  unfold q at eq
  by_cases h : r ∈ L
  · rw [card_erase_of_mem h]; omega
  rw [erase_eq_of_notMem h]; omega

lemma attain (hn : 3 ≤ n) (hv : ∀ i, is_monotone_valuation (v i))
    (free : ∀ i ∈ Z, is_alpha_eefx_bundle (v i) n 1 ∅)
    (A : Finset (Fin n)) (P : PartsM n m)
    (d : Disjoint A Z) (held : Held v A Z P)
    (fr : Frozen v A (A ∪ Z) P) : Target v Z := by
  induction A using Finset.strongInductionOn generalizing P with
  | _ A ih =>
    by_cases small : 2*A.card + Z.card ≤ n
    · exact finish hn small free d held
    have zle : Z.card ≤ n := by simpa using card_le_univ Z
    have alive : A.Nonempty := card_pos.mp (by omega)
    let T := A ∪ Z
    have count : T.card = A.card + Z.card := card_union_of_disjoint d
    have cap : T.card ≤ n := by simpa using card_le_univ T
    obtain ⟨X,G,fits,gt,bound,safe⟩ := supply hn hv
      (show A ⊆ T from subset_union_left) alive fr
    have pos : G.Nonempty := card_pos.mp (by split at bound <;> omega)
    obtain ⟨U,p,u,ua,pick,alt⟩ := epistemic_partial_matching A G
      (fun i j => is_alpha_eefx_bundle (v i) n 1 (X j)) pos (fun j hj => fits.2.2 _ (gt hj))
    let Y (i) := if i ∈ U then X (p i) else X i
    let R := A \ U
    have diff : Disjoint R Z := d.mono_left sdiff_subset
    have classify (i) (h : i ∉ R ∪ Z) (no : i ∉ U) : i ∉ T := by
      intro e
      apply h
      rcases mem_union.mp e with m|m
      · exact mem_union_left _ (mem_sdiff.mpr ⟨m,no⟩)
      exact mem_union_right _ m
    have keep (i) (h : i ∉ R ∪ Z) (no : i ∉ U) : Y i = P i :=
      (show Y i = X i from if_neg no).trans (fits.2.1 _ (classify i h no))
    have hnew : Held v R Z Y := by
      constructor
      · intro i hi j hj ne
        by_cases a : i ∈ U
        · rw [show Y i = X (p i) from if_pos a]
          by_cases b : j ∈ U
          · rw [show Y j = X (p j) from if_pos b]
            exact fits.1 _ _ (p.injective.ne ne)
          rw [show Y j = X j from if_neg b]
          exact fits.1 _ _ (fun e => classify _ hj b (e ▸ gt (pick i a).1))
        rw [show Y i = X i from if_neg a]
        by_cases b : j ∈ U
        · rw [show Y j = X (p j) from if_pos b]
          exact fits.1 _ _ (fun e => classify _ hi a (e.symm ▸ gt (pick j b).1))
        rw [show Y j = X j from if_neg b]
        exact fits.1 _ _ ne
      · intro i hi
        by_cases a : i ∈ U
        · rw [show Y i = X (p i) from if_pos a]
          exact ⟨(pick i a).2,safe _ (pick i a).1 i (ua a)⟩
        rw [keep i hi a]
        exact held.2 _ (classify i hi a)
    rcases alt with eq|reject
    · have size : R.card = A.card - U.card := card_sdiff_of_subset ua
      exact finish hn (by split at bound <;> omega) free diff hnew
    have less : R ⊂ A := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨i,m⟩ := u
      exact fun h => (mem_sdiff.mp (h (ua m))).2 m
    apply ih R less Y diff hnew
    refine ⟨hnew.1,?_⟩
    intro j hj e
    obtain ⟨i,hi,w⟩ := e
    have a := (mem_sdiff.mp hi).1
    by_cases b : j ∈ U
    · rw [show Y j = X (p j) from if_pos b] at w
      exact reject i a (mem_sdiff.mp hi).2 j b w
    rw [keep j hj b] at w
    exact fr.2 _ (classify j hj b) ⟨i,a,w⟩

end PartialSeats
open PartialSeats Finset

theorem epistemic_half_joint_packing {m n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i))
    (Z : Finset (Fin n)) (free : ∀ i ∈ Z, is_alpha_eefx_bundle (v i) n 1 ∅) :
    ∃ (H : Finset (Fin n)) (P : Fin n → Finset (Fin m)), Z ⊆ H ∧ n + Z.card ≤ 2 * H.card ∧
      (∀ i ∈ Z, P i = ∅) ∧ (∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (P i) (P j)) ∧
      ∀ i ∈ H, is_alpha_eefx_bundle (v i) n 1 (P i) ∧
        ∀ r, r = i ∨ 4 ≤ n → ∃ σ : Fin m → Fin n, bundle_of σ r = P i ∧
          ∀ j, j ≠ r → ∀ g ∈ P i, v j ((P i).erase g) ≤ v j (bundle_of σ j) := by
  apply attain hn hv free Zᶜ (fun _ => ∅) disjoint_compl_left
  · simp [Held]
  · simp [Frozen]
