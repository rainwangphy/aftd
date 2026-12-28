import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking

/-!
# balanced_cut_reserve

Topic: fair_division   Node: 02604e69f357

Provenance: helper lemma. IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275, §7. For balanced_ef_one_one_arbitrary_valuations_exists. Extends the one-free-slot exchange of balanced_binary_strict_hall to multiple thresholds per observer.

Assign r tests to n observers with a designated observer s. Each nonminimum value attained by i other than s at X has a test owned by i true at X and true only at outcomes at least that valuable to i. Suppose every balanced menu has test deficiency strictly above r−n for some family, using edges for hits obtainable by one deletion or none. There is a balanced menu with one fixed rival deletion outcome per slot. Whichever slot s reserves, every other observer can be assigned a different remaining slot where a single deletion outcome weakly beats all fixed rival outcomes.
-/

open Finset E3130 CutPack
open BDel (near balanced self_near)

namespace CutPack
variable {n m r : ℕ}

noncomputable def willing (v : Fin n → Finset (Fin m) → ℝ)
    (σ : Fin m → Fin n) (B : Fin n → Finset (Fin m)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun j => ∃ X, near (bundle_of σ j) X ∧ ∀ a, v i (B a) ≤ v i X

lemma willing_iff {v : Fin n → Finset (Fin m) → ℝ}
    {σ : Fin m → Fin n} {B : Fin n → Finset (Fin m)} {i j} :
    j ∈ willing v σ B i ↔ ∃ X, near (bundle_of σ j) X ∧ ∀ a, v i (B a) ≤ v i X := by
  classical
  simp [willing]

lemma project (s : Fin n) (v : Fin n → Finset (Fin m) → ℝ)
    (p : Fin r → Finset (Fin m) → Prop) (owner : Fin r → Fin n)
    (cover : ∀ i, i ≠ s → ∀ X, (∀ Y, v i X ≤ v i Y) ∨
      ∃ a, owner a = i ∧ p a X ∧ ∀ Y, p a Y → v i X ≤ v i Y)
    {σ : Fin m → Fin n} {B : Fin n → Finset (Fin m)}
    (strict : ∀ S : Finset (Fin r), S.Nonempty → (∀ a ∈ S, ∃ j, p a (B j)) →
        S.card < (nb (edges p σ) S).card) (W : Finset (Fin n)) (ns : s ∉ W)
    (ne : W.Nonempty) : W.card < (nb (willing v σ B) W).card := by
  classical
  by_cases wide : ∃ i ∈ W, ∀ j, j ∈ willing v σ B i
  · obtain ⟨i,hi,all⟩ := wide
    apply card_lt_card
    exact ⟨fun j _ => incl hi (all j),fun h => ns (h (incl hi (all s)))⟩
  have pick (i) (hi : i ∈ W) :
      ∃ a, owner a = i ∧ (∃ j, p a (B j)) ∧ edges p σ a ⊆ willing v σ B i := by
    obtain ⟨j,_,mx⟩ := exists_max_image univ (fun j => v i (B j)) ⟨s,mem_univ _⟩
    rcases cover i (fun e => ns (e ▸ hi)) (B j) with low|⟨a,ha,pos,bnd⟩
    · exact False.elim (wide ⟨i,hi,fun u => willing_iff.mpr
        ⟨_,self_near _,fun b => (mx b (mem_univ _)).trans (low _)⟩⟩)
    refine ⟨a,ha,⟨j,pos⟩,fun u hu => ?_⟩
    obtain ⟨Y,hy,ok⟩ := (mem_edges p).mp hu
    exact willing_iff.mpr ⟨Y,hy,fun b => (mx b (mem_univ _)).trans (bnd Y ok)⟩
  let T := univ.filter fun a => owner a ∈ W ∧ (∃ j, p a (B j)) ∧
    edges p σ a ⊆ willing v σ B (owner a)
  have sub : W ⊆ T.image owner := by
    intro i hi
    obtain ⟨a,ha,pos,ss⟩ := pick i hi
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,ha⟩
    rw [ha]; exact ⟨hi,pos,ss⟩
  have nt : T.Nonempty := by
    obtain ⟨i,hi⟩ := ne
    obtain ⟨a,ha,_⟩ := mem_image.mp (sub hi)
    exact ⟨a,ha⟩
  have lt := strict T nt fun a ha => (mem_filter.mp ha).2.2.1
  refine lt_of_le_of_lt ((card_le_card sub).trans card_image_le)
    (lt_of_lt_of_le lt (card_le_card ?_))
  intro j hj
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hj
  obtain ⟨hw,_,inc⟩ := (mem_filter.mp ha).2
  exact mem_biUnion.mpr ⟨owner a,hw,inc h⟩

lemma after_loss (s : Fin n) (v : Fin n → Finset (Fin m) → ℝ)
    {σ : Fin m → Fin n} {B : Fin n → Finset (Fin m)}
    (st : ∀ W : Finset (Fin n), s ∉ W → W.Nonempty →
      W.card < (nb (willing v σ B) W).card)
    (z : Fin n) : ∃ e : Equiv.Perm (Fin n), e s = z ∧
       ∀ i, i ≠ s → ∃ X, near (bundle_of σ (e i)) X ∧ ∀ j, v i (B j) ≤ v i X := by
  classical
  let w (i) := if i = s then univ else (willing v σ B i).erase z
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion w).card := by
    by_cases ss : s ∈ S
    · exact card_le_card (fun j _ => mem_biUnion.mpr ⟨s,ss,by simp [w]⟩)
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    have sub : (nb (willing v σ B) S).erase z ⊆ S.biUnion w := by
      intro j hj
      obtain ⟨jz,u⟩ := mem_erase.mp hj
      obtain ⟨i,hi,ij⟩ := mem_biUnion.mp u
      have ni : i ≠ s := by rintro rfl; exact ss hi
      exact mem_biUnion.mpr ⟨i,hi,by simp [w,ni,jz,ij]⟩
    have := card_le_card sub
    have ht := st S ss h
    by_cases hz : z ∈ nb (willing v σ B) S
    · rw [card_erase_of_mem hz] at this
      omega
    rw [erase_eq_of_notMem hz] at this
    omega
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective w).mp hall
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  have mem (i) (ne : i ≠ s) : e i ≠ z ∧ e i ∈ willing v σ B i := by
    have h : e i ∈ w i := hg i
    simpa only [w,if_neg ne,mem_erase] using h
  refine ⟨e,?_,fun i ne => willing_iff.mp (mem i ne).2⟩
  obtain ⟨i,hi⟩ := e.surjective z
  by_cases t : i = s
  · exact t ▸ hi
  exact ((mem _ t).1 hi).elim
end CutPack

theorem balanced_cut_reserve {n m r : ℕ} (s : Fin n) (v : Fin n → Finset (Fin m) → ℝ)
    (p : Fin r → Finset (Fin m) → Prop) (owner : Fin r → Fin n)
    (cover : ∀ i, i ≠ s → ∀ X, (∀ Y, v i X ≤ v i Y) ∨
      ∃ a, owner a = i ∧ p a X ∧ ∀ Y, p a Y → v i X ≤ v i Y)
    (scarce : ∀ σ : Fin m → Fin n, balanced σ →
      ∃ T, (r : ℤ) - n < gap (edges p σ) T) :
    ∃ (σ : Fin m → Fin n) (B : Fin n → Finset (Fin m)),
      balanced σ ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
      ∀ z : Fin n, ∃ e : Equiv.Perm (Fin n), e s = z ∧
        ∀ i, i ≠ s → ∃ X, near (bundle_of σ (e i)) X ∧ ∀ j, v i (B j) ≤ v i X := by
  obtain ⟨σ,B,bal,hB,st,_⟩ := balanced_cut_packing (Nat.zero_lt_of_lt s.isLt) p scarce
  exact ⟨σ,B,bal,hB,after_loss s v (project s v p owner cover st)⟩
