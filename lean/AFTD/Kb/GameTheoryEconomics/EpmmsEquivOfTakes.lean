import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsAllocationOfAcceptance
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epmms_equiv_of_takes

Topic: fair_division   Node: cd0f1b386863

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Matching the slots of an indexed complete partition bijectively to agents who accept them gives an exact epistemic pairwise maximin share allocation.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {m n : ℕ}
def Sol (u : Fin n → Fin m → ℝ) := ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ
abbrev likes (u : Fin n → Fin m → ℝ) (x : Fin n → Goods m) (i a : Fin n) := takes u i (x a)
noncomputable abbrev vslot (u : Fin n → Fin m → ℝ) (x : Fin n → Goods m) (i a : Fin n) := worth (u i) (x a)
lemma best (u : Fin n → Fin m → ℝ) (hu : ∀ i j, 0 ≤ u i j) (x : Fin n → Goods m)
    (hx : part x) (i a) (ha : ∀ j, vslot u x i j ≤ vslot u x i a) : likes u x i a := by
  refine ⟨x,hx,a,rfl,?_⟩
  intro j
  by_cases e : a=j
  · subst j; exact own _ (hu i) _
  exact epmms_ok_of_value _ _ _ (ha j) (hx.1 _ _ e)
lemma fav (u : Fin n → Fin m → ℝ) (hu : ∀ i j, 0 ≤ u i j) (x : Fin n → Goods m)
    (hx : part x) (i : Fin n) : ∃ a, likes u x i a ∧ ∀ j, vslot u x i j ≤ vslot u x i a := by
  obtain ⟨a,_,maxa⟩ := exists_max_image univ (vslot u x i) ⟨i,mem_univ _⟩
  exact ⟨a,best u hu x hx i a (fun j => maxa _ (mem_univ _)),fun _ => maxa _ (mem_univ _)⟩
lemma divider (u : Fin n → Fin m → ℝ) (hu : ∀ i j, 0 ≤ u i j) (i : Fin n) :
    ∃ x, part x ∧ ∀ a, likes u x i a := by
  obtain ⟨x,hx⟩ := partition_init (show 1 ≤ n by have hi := i.isLt; omega) m
  obtain ⟨y,hy,_,_,sat⟩ := epmms_minimum_squares_divider _ (hu i) x hx ∅ 0
    (fun a _ => sum_nonneg fun _ _ => hu i _)
  exact ⟨y,hy,fun a => ⟨y,hy,a,rfl,fun j => sat _ (by simp) _ (by simp)⟩⟩
lemma upper (u : Fin n → Fin m → ℝ) (hu : ∀ i j, 0 ≤ u i j) (x : Fin n → Goods m)
    (hx : part x) (i : Fin n) (F : Finset (Fin n))
    (low : ∀ a ∈ F, ∀ b, b ∉ F → vslot u x i a ≤ vslot u x i b) :
    ∃ y, part y ∧ (∀ a ∈ F, y a = x a) ∧ ∀ b, b ∉ F → likes u y i b := by
  rcases F.eq_empty_or_nonempty with e|ne
  · obtain ⟨y,hy,s⟩ := divider u hu i
    exact ⟨y,hy,by simp [e],fun b _ => s b⟩
  obtain ⟨a,af,mx⟩ := exists_max_image F (vslot u x i) ne
  obtain ⟨y,hy,fy,ty,sat⟩ := epmms_minimum_squares_divider _ (hu i) x hx F _
    (low a af)
  refine ⟨y,hy,fy,fun b bf => ⟨y,hy,b,rfl,?_⟩⟩
  intro j
  by_cases jf : j ∈ F
  · apply epmms_ok_of_value _ _ _ _ (hy.1 _ _ (show b ≠ j by rintro rfl;contradiction))
    rw [fy _ jf]
    exact (mx j jf).trans (ty b bf)
  exact sat b bf j jf
end E3130

theorem epmms_equiv_of_takes {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (x : Fin n → Goods m) (hx : part x) (e : Fin n ≃ Fin n)
    (h : ∀ a, likes u x (e a) a) : Sol u := by
  have ex (g : Fin m) : ∃ j, g ∈ x j := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (show g ∈ univ.biUnion x by rw [hx.2];simp)
    exact ⟨j,hj⟩
  choose f hf using ex
  refine ⟨e ∘ f,epmms_allocation_of_acceptance _ _ ?_⟩
  intro i
  obtain ⟨a,rfl⟩ := e.surjective i
  have eq : bundle_of (e ∘ f) (e a) = x a := by
    ext g
    simp only [bundle_of,mem_filter,mem_univ,true_and,Function.comp_apply,e.injective.eq_iff]
    exact ⟨fun h => h ▸ hf g,fun hg => by
      by_contra ne
      exact disjoint_left.mp (hx.1 _ _ ne) (hf _) hg⟩
  rw [eq]
  exact h a
