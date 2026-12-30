import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoDonorEscape

/-!
# subsidy_transfer_hits_frozen

Topic: fair_division   Node: 33b8e24beea8

Provenance: helper lemma. OP-4525, IN-2974. In a closed family of two-short failures with three pairs, each pair must be challenged somewhere. Experiments 82789 and 82797.

Let S be a finite set of finite sets of labels and K a finite set of labels. Some T in S contains K, and every T in S containing K has exactly two labels outside K. Each T in S has a designated label f(T) in T, a set X(T) of two goods, a mark p(T) in X(T) and a real rank r(T). G is a function from finite sets of labels to finite sets of goods. For every T in S and B in T, G(T minus B) consists of four goods and contains X(T), where minus B means erasing the single label B. For each T in S, every two-subset Y of G(T minus f(T)) containing p(T) occurs as X(L) for some L in S with L minus C equal to T minus f(T) for some C in L. Whenever L and T are distinct members of S, T minus f(T) is a subset of L and p(L) belongs to X(T), suppose r(L)<r(T). Then some T in S contains K and has f(T) in K.
-/

open Finset

theorem subsidy_transfer_hits_frozen {ι β : Type} [DecidableEq ι]
    (S : Finset (Finset ι)) (K : Finset ι) (G X : Finset ι → Finset β)
    (p : Finset ι → β) (r : Finset ι → ℝ) (f : Finset ι → ι)
    (hk : ∃ T ∈ S, K ⊆ T)
    (hn : ∀ T ∈ S, K ⊆ T → (T \ K).card = 2)
    (hf : ∀ T ∈ S, f T ∈ T)
    (hs : ∀ T ∈ S, (X T).card = 2 ∧ p T ∈ X T)
    (hg : ∀ T ∈ S, ∀ B ∈ T, (G (T.erase B)).card = 4 ∧ X T ⊆ G (T.erase B))
    (hm : ∀ T ∈ S, ∀ Y : Finset β, Y ⊆ G (T.erase (f T)) → Y.card = 2 → p T ∈ Y →
      ∃ L ∈ S, ∃ C ∈ L, L.erase C = T.erase (f T) ∧ X L = Y)
    (hl : ∀ T ∈ S, ∀ L ∈ S, T.erase (f T) ⊆ L → L ≠ T → p L ∈ X T → r L < r T) :
    ∃ T ∈ S, K ⊆ T ∧ f T ∈ K := by
  classical
  by_contra! avoid
  let A := S.filter (K ⊆ ·)
  let F := fun T : Finset ι => (T \ K).image T.erase
  let q := fun T : Finset ι => T.erase (f T)
  have ha : A.Nonempty := by
    obtain ⟨T,hT,hK⟩ := hk
    exact ⟨T,mem_filter.mpr ⟨hT,hK⟩⟩
  have hF : ∀ T ∈ A, (F T).card = 2 ∧ q T ∈ F T := by
    intro T hT
    obtain ⟨ht,hk'⟩ := mem_filter.mp hT
    refine ⟨?_,mem_image.mpr ⟨f T,mem_sdiff.mpr ⟨hf T ht,avoid T ht hk'⟩,rfl⟩⟩
    have inj : Set.InjOn T.erase ↑(T \ K : Finset ι) := fun _ ha' _ hb' =>
      erase_injOn T (mem_sdiff.mp ha').1 (mem_sdiff.mp hb').1
    exact (card_image_of_injOn inj).trans (hn T ht hk')
  have hG : ∀ T ∈ A, ∀ j ∈ F T, (G j).card = 4 ∧ X T ⊆ G j := by
    intro T hT j hj
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hj
    exact hg T (mem_filter.mp hT).1 B (mem_sdiff.mp hB).1
  have hL : ∀ T ∈ A, ∀ L ∈ A, q T ∈ F L → L ≠ T → p L ∈ X T → r L < r T := by
    intro T ht L hL h
    obtain ⟨B,_,eq⟩ := mem_image.mp h
    apply hl T (mem_filter.mp ht).1 L (mem_filter.mp hL).1
    change q T ⊆ L
    rw [← eq]
    exact erase_subset _ _
  obtain ⟨T,ht,Y,hy,cy,py,bad⟩ := subsidy_two_donor_escape A F G X p r q ha hF hG
    (fun L hL => hs L (mem_filter.mp hL).1) hL
  obtain ⟨ht,hkt⟩ := mem_filter.mp ht
  obtain ⟨L,hL,C,hC,eq,he⟩ := hm T ht Y hy cy py
  have sub : K ⊆ L.erase C := by
    rw [eq]
    exact fun z hz => mem_erase.mpr ⟨fun e => avoid T ht hkt (e ▸ hz),hkt hz⟩
  exact bad L (mem_filter.mpr ⟨hL,sub.trans (erase_subset _ _)⟩)
    (mem_image.mpr ⟨C,mem_sdiff.mpr ⟨hC,fun h => notMem_erase C L (sub h)⟩,eq⟩) he
