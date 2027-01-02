import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.EfxPriorityVacancyOrder
import AFTD.Kb.GameTheoryEconomics.EfxFullOfferStart
import AFTD.Kb.GameTheoryEconomics.EfxCharitySpareOffersIff
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_hall_pile_start

Topic: fair_division   Node: 2b85f598272b

Provenance: helper lemma. OP-7, IN-4063. Steps 91 and 93. Uses the maximum deficiency argument of epmms_extremal_hall_obstruction and balanced_binary_strict_hall. Compare arXiv:2102.10654 §4 and arXiv:2612.45371 §3. Experiment 103497.

For n at least five, m greater than n and nonnegative additive valuations, take a full partition optionally marking one seat of at least four goods. A row can take an ordinary seat in full or any subset of the marked seat omitting two items if it pays for every ordinary one-good deletion and every marked two-good deletion. If the resulting lists have no positive Hall deficiency, a depth-one start exists.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxDeficit
namespace EfxDeficit
open EfxTwin
abbrev Cut (n m : ℕ) := (Fin n → Bag m) × Option (Fin n)
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X Y : Cut n m}
def valid (X : Cut n m) : Prop :=
  is_partial_allocation X.1 ∧ (∀ g, ∃ j, g ∈ X.1 j) ∧
  ∀ j, X.2 = some j → 4 ≤ (X.1 j).card

def test (X : Cut n m) (j : Fin n) (B : Bag m) : Prop :=
  if X.2 = some j then B ⊆ X.1 j ∧ B.card + 2 = (X.1 j).card
  else ∃ g ∈ X.1 j, B = (X.1 j).erase g

def prize (X : Cut n m) (j : Fin n) (B : Bag m) : Prop :=
  if X.2 = some j then B ⊆ X.1 j ∧ B.card + 2 = (X.1 j).card
  else B = X.1 j

def pays (u : Fin n → Fin m → ℝ) (X : Cut n m) (i : Fin n) (A : Bag m) : Prop :=
  ∀ j B, test X j B → EfxTwin.V (u i) B ≤ EfxTwin.V (u i) A

noncomputable def lists (u : Fin n → Fin m → ℝ) (X : Cut n m) : Graph n := by
  classical
  exact fun i => univ.filter fun j => ∃ A, prize X j A ∧ pays u X i A

lemma edge {i j : Fin n} : j ∈ lists u X i ↔ ∃ A, prize X j A ∧ pays u X i A := by
  classical
  simp [lists]

lemma rise (hu : ∀ i g, 0 ≤ u i g) (i : Fin n) {B C : Bag m} (s : B ⊆ C) :
    EfxTwin.V (u i) B ≤ EfxTwin.V (u i) C := sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => hu _ _)

lemma attainable (v : valid X) (j : Fin n) (h : X.2 = some j) :
    ∃ A, test X j A := by
  have big := v.2.2 j h
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (s:=X.1 j) (n := (X.1 j).card - 2) (by omega)
  exact ⟨A,by rw [test,if_pos h]; exact ⟨sub,by omega⟩⟩

lemma covers (hu : ∀ i g, 0 ≤ u i g) (i j : Fin n) {A : Bag m} (p : test X j A) :
    ∃ B, prize X j B ∧ EfxTwin.V (u i) A ≤ EfxTwin.V (u i) B := by
  unfold test at p
  unfold prize
  split_ifs at * with h
  · exact ⟨A,p,le_rfl⟩
  obtain ⟨g,_,rfl⟩ := p
  exact ⟨_,rfl,rise hu i (erase_subset _ _)⟩

lemma allPay {i : Fin n} {A : Bag m} (h : pays u X i A) {j} (e : X.2 ≠ some j) :
    Pass (u i) A (X.1 j) := by
  intro g hg
  exact h _ _ (by rw [test,if_neg e];exact ⟨g,hg,rfl⟩)

lemma initial (hn : 0 < n) (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 < u i g) :
    ∃ X : Cut n m, valid X ∧ Cap (lists u X) 1 := by
  let e : Fin n := ⟨0,hn⟩
  obtain ⟨_,σ,_,pass⟩ := EfxThreshold.nonempty u e hu
  let X : Cut n m := (bundle_of σ,none)
  have law (i : Fin n) (ine : i ≠ e) : i ∈ lists u X i := by
    refine edge.mpr ⟨X.1 i,by simp [prize,X],?_⟩
    intro j B ht
    rw [test,if_neg (show X.2 ≠ some j by simp [X])] at ht
    obtain ⟨g,hg,rfl⟩ := ht
    by_cases h : i = j
    · subst j; exact rise (fun a b => (hu a b).le) _ (erase_subset _ _)
    exact pass i ine j h g hg
  refine ⟨X,⟨?_,fun g => ⟨σ g,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,by simp [X]⟩,?_⟩
  · exact fun i j ne => disjoint_left.mpr fun _ h k =>
      ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  intro S
  have sub : S.erase e ⊆ nb (lists u X) S := fun i h =>
    incl (mem_erase.mp h).2 (law i (mem_erase.mp h).1)
  have b := card_le_card sub
  unfold gap
  by_cases he : e ∈ S
  · rw [card_erase_of_mem he] at b;omega
  rw [erase_eq_of_notMem he] at b;omega
end EfxDeficit
open EfxTwin

theorem efx_hall_pile_start {n m : ℕ} (hn : 5 ≤ n) (hm : n < m)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) {X : Cut n m}
    (v : valid X) (ok : Cap (lists u X) 0) : EfxDepth.Start u 1 := by
  classical
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective (lists u X)).mp
    (fun S => by
      have h := ok S
      unfold gap nb at h
      omega)
  have onto := Finite.surjective_of_injective inj
  choose A p q using fun i => edge.mp (hf i)
  obtain ⟨hd,full,big⟩ := v
  have raw : is_partial_allocation (fun i => X.1 (f i)) :=
    fun i j ne => hd _ _ (inj.ne ne)
  have span (g) : ∃ i, g ∈ X.1 (f i) := by
    obtain ⟨j,hj⟩ := full g
    obtain ⟨i,rfl⟩ := onto j
    exact ⟨i,hj⟩
  have eq (i) (h : X.2 ≠ some (f i)) : A i = X.1 (f i) := by simpa [prize,h] using p i
  cases mm : X.2 with
  | none =>
    have fair (i j : Fin n) (_ : i ≠ j) : Pass (u i) (X.1 (f i)) (X.1 (f j)) := by
      rw [← eq i (by simp [mm])]
      exact allPay (q i) (by simp [mm])
    obtain ⟨σ,hs,_⟩ := efx_spare_offers u hu _ ∅ raw fair (by simp)
      (fun g => Or.inr (span g)) (by simp [EfxOffer.Openings])
    obtain ⟨Z,L,d,b,r,c,a,e,t,o⟩ :=
      (efx_charity_spare_offers_iff (by omega) hm u hu).mp ⟨σ,hs⟩
    exact ⟨Z,L,d,b,r,c,a,e,t,EfxDepth.restrict o 1⟩
  | some j =>
    obtain ⟨w,rfl⟩ := onto j
    have ne (i) (iw : i ≠ w) : X.2 ≠ some (f i) := by
      simp [mm,inj.eq_iff,Ne.symm iw]
    have mark : A w ⊆ X.1 (f w) ∧ (A w).card + 2 = (X.1 (f w)).card := by
      simpa [prize,mm] using p w
    let U := X.1 (f w) \ A w
    have size : U.card = 2 := by unfold U; rw [card_sdiff_of_subset mark.1];omega
    have sub (i) : A i ⊆ X.1 (f i) := by
      by_cases h : i = w
      · exact h.symm ▸ mark.1
      rw [eq i (ne i h)]
    have cap (i) (B : Bag m) (s : B ⊆ X.1 (f w)) (l : B.card = (A w).card) :
        EfxTwin.V (u i) B ≤ EfxTwin.V (u i) (A i) := by
      apply q i (f w) B
      rw [test,if_pos mm]
      exact ⟨s,by omega⟩
    have uw : A w ∪ U = X.1 (f w) := union_sdiff_of_subset mark.1
    have enough (i) (B : Bag m) (s : B ⊆ X.1 (f w)) (l : B.card ≤ (A w).card) :
        EfxTwin.V (u i) B ≤ EfxTwin.V (u i) (A i) := by
      obtain ⟨C,bc,cs,cl⟩ := exists_subsuperset_card_eq s l (by omega : (A w).card ≤ (X.1 (f w)).card)
      exact (rise hu i bc).trans (cap i _ cs cl)
    have free (i) : Disjoint U (A i) := by
      by_cases h : i = w
      · subst i;exact sdiff_disjoint
      exact (raw w i (Ne.symm h)).mono sdiff_subset (sub i)
    refine ⟨A,U,fun i j ij => (raw i j ij).mono (sub i) (sub j),?_,free,?_,?_,
      card_pos.mp (by omega),by omega,EfxDepth.singleton_iff.mpr ?_⟩
    · intro i b _
      by_cases e : b = w
      · subst b
        exact fun x _ => enough i _ ((erase_subset _ _).trans mark.1) (card_le_card (erase_subset _ _))
      rw [eq b (ne b e)]
      exact allPay (q i) (ne b e)
    · intro g
      obtain ⟨i,gi⟩ := span g
      by_cases e : i = w
      · subst i;rw [← uw] at gi
        exact (mem_union.mp gi).elim (fun z => Or.inr ⟨w,z⟩) Or.inl
      exact .inr ⟨i,by rwa [eq i (ne i e)]⟩
    · have := big _ mm
      exact fun i => enough i U sdiff_subset (by omega)
    intro g gu
    refine ⟨w,fun i _ x hx => ?_⟩
    have ng : g ∉ A w := disjoint_left.mp (free w) gu
    apply cap i
    · exact (erase_subset _ _).trans (insert_subset (mem_sdiff.mp gu).1 mark.1)
    rw [card_erase_of_mem hx,card_insert_of_notMem ng];omega
