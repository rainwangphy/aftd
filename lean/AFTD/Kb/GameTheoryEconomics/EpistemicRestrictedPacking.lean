import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicDeletionPrepayments
import AFTD.Kb.GameTheoryEconomics.EpistemicDisjointReverseSlots
import AFTD.Kb.GameTheoryEconomics.EpistemicPackingExchange
import AFTD.Kb.GameTheoryEconomics.EpistemicFrozenDeletions
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_restricted_packing

Topic: fair_division   Node: ab11cf1c63b5

Provenance: helper lemma. OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Strengthen the exchange in epistemic_disjoint_reverse_slots to allow restricted forward owners and previously allocated bundles rejected by all those owners.

Let n be at least three with monotone valuations. Let A be a nonempty set of agents contained in a set T of available slot indices. Suppose the prescribed bundles P outside T are pairwise disjoint and each fails the global forward EEFX test at factor one for every member of A. Then there is a pairwise disjoint family X of n bundles keeping P outside T and passing that forward test for at least one member of A on each slot in T. For an arbitrary auxiliary set L of agents containing every agent outside A, the family can be chosen with a subset G of T omitting at most the size of L slots of T. Every slot of G can be given to any prescribed agent r, provided L has at least one member different from r, in a complete allocation where all other agents cover every one-good deletion of the prescribed slot. Witnesses can differ, and X need not cover all goods.
-/

namespace PartialSeats
set_option maxHeartbeats 1200000
open Finset JointCut EpistemicTriple SeatPacking
open scoped Classical
variable {m n : ℕ} {v : ProfileM n m} {X P : PartsM n m} {A T : Finset (Fin n)}

def EligibleFor (v : ProfileM n m) (A : Finset (Fin n)) (S : Bag m) : Prop :=
  ∃ i ∈ A, is_alpha_eefx_bundle (v i) n 1 S

def Fits (v : ProfileM n m) (A T : Finset (Fin n)) (P X : PartsM n m) : Prop :=
  (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ j, j ∉ T → X j = P j) ∧
  ∀ j ∈ T, EligibleFor v A (X j)

def Least (v : ProfileM n m) (A T : Finset (Fin n)) (P X : PartsM n m) : Prop :=
  Fits v A T P X ∧ ∀ Y, Fits v A T P Y → (∑ j, (X j).card) ≤ ∑ j, (Y j).card

def Frozen (v : ProfileM n m) (A T : Finset (Fin n)) (P : PartsM n m) : Prop :=
  (∀ i ∉ T, ∀ j ∉ T, i ≠ j → Disjoint (P i) (P j)) ∧
  ∀ j ∉ T, ¬ EligibleFor v A (P j)

lemma least_exists (hv : ∀ j, is_monotone_valuation (v j))
    (sub : A ⊆ T) (ha : A.Nonempty) (fr : Frozen v A T P) :
    ∃ X, Least v A T P X := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨Y,py,fixed⟩ := fill Tᶜ r (fun h => mem_compl.mp h (sub hr)) P
    (fun i hi j hj => fr.1 i (mem_compl.mp hi) j (mem_compl.mp hj))
  obtain ⟨Z,pz,out,fair⟩ := divide _ (hv r) T Y py
  have reject : Reject (fun _ => v r) Y T := by
    intro _ _ j hj h
    apply fr.2 j hj
    rw [← fixed j (mem_compl.mpr hj)]
    exact ⟨r,hr,h.1⟩
  have z : Fits v A T P Z := by
    refine ⟨pz.1,fun j hj => (out j hj).trans (fixed j (mem_compl.mpr hj)),?_⟩
    intro j hj
    exact ⟨r,hr,(enough (fun _ => hv r) pz out reject r (sub hr) fair j hj).1⟩
  let D := univ.filter (Fits v A T P)
  obtain ⟨X,h,best⟩ := D.exists_min_image (fun W => ∑ j, (W j).card)
    ⟨Z,mem_filter.mpr ⟨mem_univ _,z⟩⟩
  exact ⟨X,(mem_filter.mp h).2,fun W w => best W (mem_filter.mpr ⟨mem_univ _,w⟩)⟩

lemma tight_shrink (opt : Least v A T P X) (i : Fin n) (hi : i ∈ T) (g : Fin m) (h : g ∈ X i) :
    ¬ EligibleFor v A ((X i).erase g) := by
  intro e
  let Y (j : Fin n) := if j = i then (X i).erase g else X j
  have sub (j) : Y j ⊆ X j := by
    by_cases eq : j = i
    · subst j
      simpa [Y] using (erase_subset g (X i))
    · simp [Y,eq]
  have hy : Fits v A T P Y := by
    refine ⟨fun a b ab => (opt.1.1 a b ab).mono (sub _) (sub _),?_⟩
    refine ⟨?_,?_⟩
    · intro j nj
      have e : j ≠ i := fun w => nj (w.symm ▸ hi)
      simpa only [Y,if_neg e] using opt.1.2.1 j nj
    intro j hj
    unfold Y
    split
    · exact e
    · exact opt.1.2.2 j hj
  apply (opt.2 Y hy).not_gt
  apply sum_lt_sum (fun j _ => card_le_card (sub j))
  exact ⟨i,mem_univ _,by simpa [Y] using card_erase_lt_of_mem h⟩

lemma irreducible (opt : Least v A T P X) {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j) {g : Fin m} (hg : g ∈ X j) :
    ∀ H K, Disjoint H K → H ∪ K = X i ∪ (X j).erase g →
      EligibleFor v A H → ¬ EligibleFor v A K := by
  intro H K dis eq eh ek
  let Y (t : Fin n) := if t = i then H else if t = j then K else X t
  have hu (t) (ti : t ≠ i) (tj : t ≠ j) : Disjoint (H ∪ K) (X t) := by
    rw [eq,disjoint_union_left]
    exact ⟨opt.1.1 i t ti.symm,(opt.1.1 j t tj.symm).mono_left (erase_subset _ _)⟩
  have left (t) (ti : t ≠ i) (tj : t ≠ j) : Disjoint H (X t) :=
    (disjoint_union_left.mp (hu t ti tj)).1
  have right (t) (ti : t ≠ i) (tj : t ≠ j) : Disjoint K (X t) :=
    (disjoint_union_left.mp (hu t ti tj)).2
  have hy : Fits v A T P Y := by
    constructor
    · intro a b ab
      have old := opt.1.1 a b ab
      have la := fun h k => (left a h k).symm
      have ra := fun h k => (right a h k).symm
      have lb := left b
      have rb := right b
      have other := dis.symm
      unfold Y
      split_ifs <;> grind
    · refine ⟨?_,?_⟩
      · intro t nt
        have a : t ≠ i := fun e => nt (e.symm ▸ hi)
        have b : t ≠ j := fun e => nt (e.symm ▸ hj)
        simpa only [Y,if_neg a,if_neg b] using opt.1.2.1 t nt
      intro t ht
      unfold Y
      split_ifs <;> first | exact eh | exact ek | exact opt.1.2.2 t ht
  have card : H.card + K.card < (X i).card + (X j).card := by
    rw [← card_union_of_disjoint dis,eq,card_union_of_disjoint
      ((opt.1.1 _ _ ne).mono_right (erase_subset _ _))]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hg) _
  have h := opt.2 Y hy
  let R := (univ.erase i).erase j
  have diff (Z : PartsM n m) :
      (∑ t, (Z t).card) = (Z i).card + (Z j).card + ∑ t ∈ R, (Z t).card := by
    unfold R
    rw [add_assoc, add_sum_erase _ (fun t => (Z t).card) (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
      add_sum_erase _ (fun t => (Z t).card) (mem_univ i)]
  have rest : ∑ t ∈ R, (Y t).card = ∑ t ∈ R, (X t).card := by
    apply sum_congr rfl
    intro t ht
    have a := (mem_erase.mp ht).1
    have b := (mem_erase.mp (mem_erase.mp ht).2).1
    simp [Y,a,b]
  rw [diff X,diff Y,rest,show Y i = H by simp [Y],show Y j = K by simp [Y,ne.symm]] at h
  omega

lemma local_stable (opt : Least v A T P X) {s t : Fin n} (hs : s ∈ T) (ht : t ∈ T)
    (ne : s ≠ t) {g : Fin m} (hg : g ∈ X t) {l : Fin n} (hl : l ∈ A) :
    Resistant (fun _ : Fin n => v l) (X s) ((X t).erase g) := by
  have lift {S} : Eligible (fun _ : Fin n => v l) S → EligibleFor v A S := by
    rintro ⟨_,h⟩
    exact ⟨l,hl,h⟩
  exact ⟨fun e => tight_shrink opt t ht _ hg (lift e),
    fun a ha e => tight_shrink opt s hs a ha (lift e),
    fun H K d u e f => irreducible opt hs ht ne hg H K d u (lift e) (lift f)⟩

lemma from_offers (hv : ∀ j, is_monotone_valuation (v j))
    (opt : Least v A T P X) {s : Fin n} (hs : s ∈ T) {r : Fin n} {B : Finset (Fin n)} (hr : r ∈ B)
    (active : B.erase r ⊆ A)
    (out : (Bᶜ).Nonempty)
    (f : Fin n → Fin n) (g : Fin n → Fin m)
    (pay : ∀ i ∈ Bᶜ, f i ∈ T ∧ f i ≠ s ∧ g i ∈ X (f i) ∧ Safe (v i) ((X (f i)).erase (g i)) (X s))
    (inj : ∀ i ∈ Bᶜ, ∀ j ∈ Bᶜ, f i = f j → i = j) : Reverse v r (X s) := by
  let Y (i) := if i = r then X s else (X (f i)).erase (g i)
  have yr : Y r = X s := if_pos rfl
  have other (i) (hi : i ∉ B) : Y i = (X (f i)).erase (g i) :=
    if_neg (fun e : i = r => hi (e.symm ▸ hr))
  have di (j) (hj : j ∉ B) : Disjoint (Y r) (Y j) := by
    rw [yr,other j hj]
    exact (opt.1.1 _ _ (Ne.symm (pay j (mem_compl.mpr hj)).2.1)).mono_right (erase_subset _ _)
  let R := B.erase r
  have mem (i) (hi : i ∉ R) (ir : i ≠ r) : i ∉ B :=
    fun h => hi (mem_erase.mpr ⟨ir,h⟩)
  have dis : ∀ i ∈ Rᶜ, ∀ j ∈ Rᶜ, i ≠ j → Disjoint (Y i) (Y j) := by
    intro i hi j hj ne
    by_cases a : i = r
    · subst i
      exact di j (mem _ (mem_compl.mp hj) ne.symm)
    by_cases b : j = r
    · subst j
      exact (di i (mem _ (mem_compl.mp hi) ne)).symm
    have ni := mem _ (mem_compl.mp hi) a
    have nj := mem _ (mem_compl.mp hj) b
    rw [other i ni,other j nj]
    exact (opt.1.1 _ _ (fun e => ne (inj i (mem_compl.mpr ni) j (mem_compl.mpr nj) e))).mono
      (erase_subset _ _) (erase_subset _ _)
  by_cases non : R.Nonempty
  swap
  · have outside (i) : i ∈ Rᶜ := mem_compl.mpr (fun h => non ⟨i,h⟩)
    obtain ⟨k,hk⟩ := out
    have rk : r ≠ k := fun e => mem_compl.mp hk (e ▸ hr)
    obtain ⟨W,pw,keep⟩ := fill (univ.erase k) k (notMem_erase _ _) Y
      (fun i _ j _ => dis i (outside i) j (outside j))
    obtain ⟨σ,w⟩ := EpistemicBridge.realize _ pw.1 pw.2
    refine ⟨σ,(w r).trans ((keep r (mem_erase.mpr ⟨rk,mem_univ _⟩)).trans yr),?_⟩
    intro j jr a ha
    have left := outside j
    have nj := mem j (mem_compl.mp left) jr
    have sub : Y j ⊆ W j := by
      intro u hu
      by_cases jk : j = k
      swap
      · rwa [keep _ (mem_erase.mpr ⟨jk,mem_univ _⟩)]
      obtain ⟨b,hb⟩ := pw.2 u
      by_cases bj : b = j
      · exact bj ▸ hb
      rw [keep b (mem_erase.mpr ⟨by rwa [← jk],mem_univ _⟩)] at hb
      exact (disjoint_left.mp (dis b (outside b) j left bj) hb hu).elim
    rw [w]
    rw [other j nj] at sub
    exact ((pay _ (mem_compl.mpr nj)).2.2.2 a ha).trans ((hv _).2 _ _ sub)
  obtain ⟨l,hl⟩ := non
  obtain ⟨Z,pz,keep⟩ := fill _ l (fun h => mem_compl.mp h hl) Y dis
  have rz : Z r = X s := (keep r (mem_compl.mpr (notMem_erase _ _))).trans yr
  have zj (j) (hj : j ∉ B) : Z j = (X (f j)).erase (g j) :=
    (keep j (mem_compl.mpr (fun h => hj (mem_erase.mp h).2))).trans (other j hj)
  have ok : NoShortfall v Z R := by
    intro i hi j nj a ha W pw lock all x hx
    have ia := active hi
    have pair (k) (nk : k ∉ B) (jk : j = r ∨ j = k) : v i ((Z j).erase a) ≤ v i (W x) := by
      have kr : k ≠ r := fun e => nk (e.symm ▸ hr)
      have u := pay k (mem_compl.mpr nk)
      have st : Resistant (fun _ : Fin n => v i) (Z r) (Z k) := by
        rw [rz,zj k nk]
        exact local_stable opt hs u.1 (Ne.symm u.2.1) u.2.2.1 ia
      have short := protected_parts (fun _ : Fin n => hv i) pz kr.symm st
      have inc (t) (h : t ∈ R) : t ∈ univ \ ({r,k} : Finset (Fin n)) := by
        have n1 := (mem_erase.mp h).1
        have n2 : t ≠ k := fun e => nk (e ▸ (mem_erase.mp h).2)
        simp [n1,n2]
      apply short i (inc i hi) j _ a ha W pw (fun t nt => lock t (fun h => nt (inc t h))) all x (inc x hx)
      rcases jk with rfl|rfl <;> simp
    by_cases jr : j = r
    · obtain ⟨k,hk⟩ := out
      exact pair k (mem_compl.mp hk) (Or.inl jr)
    exact pair j (mem j nj jr) (Or.inr rfl)
  obtain ⟨W,pw,fixed,done⟩ := epistemic_frozen_deletions hv _ Z pz ok
  obtain ⟨σ,w⟩ := EpistemicBridge.realize _ pw.1 pw.2
  refine ⟨σ,(w r).trans ((fixed r (notMem_erase _ _)).trans rz),?_⟩
  intro j jr
  rw [w]
  by_cases ja : j ∈ B
  · have big := (done j (mem_erase.mpr ⟨jr,ja⟩)).2 r (notMem_erase _ _)
    rw [rz] at big
    exact big
  rw [fixed j (fun h => ja (mem_erase.mp h).2),zj j ja]
  exact (pay j (mem_compl.mpr ja)).2.2.2

end PartialSeats
open PartialSeats Finset JointCut SeatPacking

theorem epistemic_restricted_packing {m n : ℕ} (hn : 3 ≤ n)
    {v : ProfileM n m} (hv : ∀ i, is_monotone_valuation (v i))
    {A T : Finset (Fin n)} {P : PartsM n m}
    (sub : A ⊆ T) (active : A.Nonempty) (fr : Frozen v A T P)
    (L : Finset (Fin n)) (outside : Aᶜ ⊆ L) :
    ∃ (X : PartsM n m) (G : Finset (Fin n)), Fits v A T P X ∧ G ⊆ T ∧
      T.card ≤ G.card + L.card ∧
      ∀ t ∈ G, ∀ r, (L.erase r).Nonempty → Reverse v r (X t) := by
  classical
  obtain ⟨X,opt⟩ := least_exists hv sub active fr
  let B := T.filter fun s => ∃ i, (L.erase i).Nonempty ∧ ¬ Reverse v i (X s)
  have bad (t) (ht : t ∈ B) := (mem_filter.mp ht).2
  have small : B.card ≤ L.card := by
    by_contra! many
    have ne (t) (ht : t ∈ B) : (X t).Nonempty := by
      obtain ⟨_,_,w⟩ := bad t ht
      exact nonemptyBad hn w
    obtain ⟨s,f,g,hs,pay,inj⟩ := epistemic_deletion_prepayments v X _ _ many ne
    obtain ⟨r,hr,fail⟩ := bad s hs
    let C := (L.erase r)ᶜ
    have rc : r ∈ C := mem_compl.mpr (notMem_erase r L)
    have ac : C.erase r ⊆ A := by
      intro i hi
      by_contra ni
      exact mem_compl.mp (mem_erase.mp hi).2
        (mem_erase.mpr ⟨(mem_erase.mp hi).1,outside (mem_compl.mpr ni)⟩)
    have eq : Cᶜ = L.erase r := compl_compl _
    have inc : Cᶜ ⊆ L := by rw [eq]; exact erase_subset _ _
    exact fail (from_offers hv opt (mem_filter.mp hs).1 rc ac (by rwa [eq]) f g
      (fun i hi => ⟨(mem_filter.mp (pay i (inc hi)).1).1,(pay i (inc hi)).2⟩)
      (fun i hi j hj => inj i (inc hi) j (inc hj)))
  refine ⟨X,T \ B,opt.1,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (show B ⊆ T from filter_subset _ _)]
    omega
  · intro t ht i hi
    by_contra no
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,i,hi,no⟩)
