import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.FiniteFunctionExistsPositivePeriod
import AFTD.Kb.GameTheoryEconomics.EfxRotateForDeletion

/-!
# efx_offer_subset_rotation

Topic: fair_division   Node: 4241dd6bd939

Provenance: helper lemma. IN-4034, OP-7. Step 84 and efx_rotate_for_deletion. Compare https://hexagonmath.org/pdf/2612.11073v1#page=3 on universally small goods, arXiv:2612.45371 Section 4 on payments and arXiv:2102.10654 Section 4 on charity. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103025 and 103056.

Suppose a partial EFX assignment with nonnegative additive values leaves k goods and k+1 ≤ n−3. In a nonempty set of agents each points within the set to a bundle having a deletion covering every old deletion in her row. For each pointed-from agent h in the set, put r equal to one less than her bundle size. Assume for every other row that the old payment covers every r-subset of the union of her bundle with the pool. In every row including her own, each (k+1)-subset of that union is covered by some r-subset. Then a depth-one start exists.
-/

set_option maxHeartbeats 1400000
set_option maxHeartbeats 1000000
namespace EfxOfferRotation
open Function Finset EfxTwin

lemma firstReturn {ι : Type} [Finite ι] (f : ι → ι) (C : Finset ι)
    (ne : C.Nonempty) (closed : ∀ i ∈ C, f i ∈ C)
    (good : ι → ι → Prop) (step : ∀ i ∈ C, good i (f i)) :
    ∃ (p : Equiv.Perm ι) (w : ι), p w ∈ C ∧ good w (p w) ∧
      ∀ i, i ≠ w → p i = i ∨ (i ∈ C ∧ p i = f i ∧ ¬ good i (p w)) := by
  classical
  have stays (i : ι) (hi : i ∈ C) (a : ℕ) : f^[a] i ∈ C := by
    induction a with
    | zero => exact hi
    | succ a ih => rw [iterate_succ_apply']; exact closed _ ih
  have start : ∃ k : ℕ, ∃ h ∈ C, good (f^[k] h) h := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨a,b,ab,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : ℕ => f^[r] x)
    have rep : ∃ a b : ℕ, a < b ∧ f^[b] x = f^[a] x := by
      rcases lt_or_gt_of_ne ab with h|h
      · exact ⟨a,b,h,eq.symm⟩
      exact ⟨b,a,h,eq⟩
    obtain ⟨a,b,lt,e⟩ := rep
    refine ⟨b-a-1,f^[a] x,stays _ hx a,?_⟩
    have z := step _ (stays _ (stays _ hx a) (b-a-1))
    rw [← iterate_succ_apply' f,← iterate_add_apply f (b-a-1).succ a,
      show (b-a-1).succ+a = b by omega,e] at z
    exact z
  let k := Nat.find start
  obtain ⟨h,hc,yes⟩ := Nat.find_spec start
  let q (r : ℕ) := f^[r] h
  let w := q k
  let moved (i : ι) := ∃ r < k, q r = i
  have no (i) (hi : moved i) : ¬ good i h := by
    obtain ⟨r,hr,rfl⟩ := hi
    exact fun e => Nat.find_min start hr ⟨h,hc,e⟩
  have keep : ¬ moved w := fun m => no w m yes
  let send (i : ι) := if i = w then h else if moved i then f i else i
  have atw : send w = h := if_pos rfl
  have atq (r : ℕ) (lt : r < k) : send (q r) = q (r+1) := by
    have m : moved (q r) := ⟨r,lt,rfl⟩
    have diff : q r ≠ w := fun e => keep (e ▸ m)
    simp only [send,if_neg diff,if_pos m,q,iterate_succ_apply']
  have onto : Surjective send := by
    have trace (r : ℕ) (hr : r ≤ k) : ∃ z, send z = q r := by
      cases r with
      | zero => exact ⟨w,atw⟩
      | succ r => exact ⟨q r,atq _ hr⟩
    intro i
    by_cases eq : i = w
    · subst i
      exact trace k le_rfl
    by_cases move : moved i
    · obtain ⟨r,hr,rfl⟩ := move
      exact trace _ hr.le
    exact ⟨i,by simp only [send,if_neg eq,if_neg move]⟩
  let p := Equiv.ofBijective send onto.bijective_of_finite
  have pw : p w = h := atw
  refine ⟨p,w,by rw [pw];exact hc,by rw [pw];exact yes,?_⟩
  intro i iw
  by_cases m : moved i
  · refine .inr ⟨?_,?_,by rw [pw];exact no i m⟩
    · obtain ⟨r,_,rfl⟩ := m
      exact stays _ hc _
    · change send i = f i
      simp only [send,if_neg iw,if_pos m]
  left
  change send i = i
  simp only [send,if_neg iw,if_neg m]

variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m}
  {U : Bag m} {C : Finset (Fin n)} {f : Fin n → Fin n}

def choice (X : Fin n → Bag m) (U : Bag m) (j : Fin n) (Z : Bag m) :=
  Z ⊆ X j ∪ U ∧ Z.card + 1 = (X j).card

def enough (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m)
    (U : Bag m) (j i : Fin n) (S : Bag m) :=
  (∀ a, Pass (u i) S (X a)) ∧
    ∀ T, choice X U j T → EfxTwin.V (u i) T ≤ EfxTwin.V (u i) S

lemma rotate
    (hu : ∀ i g, 0 ≤ u i g)
    (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (ne : C.Nonempty) (closed : ∀ i ∈ C, f i ∈ C)
    (best : ∀ i ∈ C, ∃ g ∈ X (f i), ∀ j, Pass (u i) ((X (f i)).erase g) (X j))
    (price : ∀ h ∈ C, ∀ i, i ≠ h → ∀ T, choice X U h T →
      EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (X i)) :
    ∃ (p : Equiv.Perm (Fin n)) (w : Fin n) (Y : Fin n → Bag m),
      p w ∈ C ∧ choice X U (p w) (Y w) ∧
      (∀ i, i ≠ w → Y i = X (p i)) ∧ ∀ i, enough u X U (p w) i (Y i) := by
  classical
  have mono (i : Fin n) {A B : Bag m} (sub : A ⊆ B) :
      EfxTwin.V (u i) A ≤ EfxTwin.V (u i) B :=
    sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => hu _ _)
  let good (i h : Fin n) := ∃ T, choice X U h T ∧ ∀ j, Pass (u i) T (X j)
  have step (i) (hi : i ∈ C) : good i (f i) := by
    obtain ⟨g,hg,pass⟩ := best i hi
    exact ⟨_,⟨(erase_subset _ _).trans subset_union_left,card_erase_add_one hg⟩,pass⟩
  obtain ⟨p,w,pc,⟨T,tk,pass⟩,moves⟩ := firstReturn f C ne closed good step
  let D := univ.filter (choice X U (p w))
  have tm : T ∈ D := mem_filter.mpr ⟨mem_univ _,tk⟩
  obtain ⟨Z,zm,maximal⟩ := D.exists_max_image (EfxTwin.V (u w)) ⟨T,tm⟩
  let Y (i) := if i = w then Z else X (p i)
  have yw : Y w = Z := if_pos rfl
  have yi (i) (iw : i ≠ w) : Y i = X (p i) := if_neg iw
  refine ⟨p,w,Y,pc,by rw [yw];exact (mem_filter.mp zm).2,yi,?_⟩
  intro i
  by_cases iw : i = w
  · subst i
    rw [yw]
    exact ⟨fun j x hx => (pass j x hx).trans (maximal T tm),
      fun S st => maximal S (mem_filter.mpr ⟨mem_univ _,st⟩)⟩
  rw [yi i iw]
  rcases moves i iw with eq|⟨ic,eq,no⟩
  · have diff : i ≠ p w := by
      intro e
      exact iw (p.injective (eq.trans e))
    rw [eq]
    refine ⟨?_,price _ pc i diff⟩
    intro j
    by_cases ij : i = j
    · subst j
      exact fun x _ => mono i (erase_subset _ _)
    exact fair i j ij
  rw [eq]
  obtain ⟨g,_,top⟩ := best i ic
  have pass' (j) : Pass (u i) (X (f i)) (X j) :=
    fun x hx => (top j x hx).trans (mono i (erase_subset _ _))
  refine ⟨pass',?_⟩
  intro S hs
  by_contra! high
  exact no ⟨S,hs,fun j x hx => (pass' j x hx).trans high.le⟩

lemma common
    (hu : ∀ i g, 0 ≤ u i g)
    (dis : is_partial_allocation X)
    (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (free : ∀ i, Disjoint U (X i))
    (cover : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (ne : C.Nonempty) (closed : ∀ i ∈ C, f i ∈ C)
    (best : ∀ i ∈ C, ∃ g ∈ X (f i), ∀ j, Pass (u i) ((X (f i)).erase g) (X j))
    (price : ∀ h ∈ C, ∀ i, i ≠ h → ∀ T : Bag m, T ⊆ X h ∪ U →
      T.card + 1 = (X h).card → EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (X i))
    (low : ∀ h ∈ C, ∀ i, ∀ S : Bag m, S ⊆ X h ∪ U → S.card = U.card + 1 →
      ∃ T : Bag m, T ⊆ X h ∪ U ∧ T.card + 1 = (X h).card ∧
        EfxTwin.V (u i) S ≤ EfxTwin.V (u i) T) :
    ∃ (Y : Fin n → Bag m) (L : Bag m) (w : Fin n), is_partial_allocation Y ∧
      (∀ i j, i ≠ j → Pass (u i) (Y i) (Y j)) ∧
      (∀ i, Disjoint L (Y i)) ∧ (∀ g, g ∈ L ∨ ∃ i, g ∈ Y i) ∧
      (∀ i, EfxTwin.V (u i) L ≤ EfxTwin.V (u i) (Y i)) ∧ L.card = U.card + 1 ∧
      ∀ g ∈ L, ∀ i, Pass (u i) (Y i) (insert g (Y w)) := by
  classical
  obtain ⟨p,w,Y,pc,⟨sub,size⟩,rest,safe⟩ :=
    rotate (U:=U) hu fair ne closed best (fun h hc i ih T ht => price h hc i ih T ht.1 ht.2)
  let L := (X (p w) ∪ U) \ Y w
  have count : L.card = U.card + 1 := by
    unfold L
    rw [card_sdiff_of_subset sub,card_union_of_disjoint (free _).symm]
    omega
  have sep (i) (iw : i ≠ w) : Disjoint (X (p w) ∪ U) (Y i) := by
    rw [rest i iw]
    exact disjoint_union_left.mpr ⟨dis _ _ (p.injective.ne iw.symm),free _⟩
  have left : Disjoint L (Y w) :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  refine ⟨Y,L,w,?_,?_,?_,?_,?_,count,?_⟩
  · intro i j ij
    by_cases iw : i = w
    · subst i
      exact (sep j ij.symm).mono_left sub
    by_cases jw : j = w
    · subst j
      exact ((sep i ij).mono_left sub).symm
    rw [rest i iw,rest j jw]
    exact dis _ _ (p.injective.ne ij)
  · intro i j _
    by_cases jw : j = w
    · subst j
      intro x _
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset x _) (fun y _ _ => hu i y)).trans
        ((safe i).2 _ ⟨sub,size⟩)
    rw [rest j jw]
    exact (safe i).1 _
  · intro i
    by_cases iw : i = w
    · exact iw.symm ▸ left
    exact (sep i iw).mono_left sdiff_subset
  · intro g
    by_cases gm : g ∈ X (p w) ∪ U
    · by_cases gy : g ∈ Y w
      · exact .inr ⟨w,gy⟩
      exact .inl (mem_sdiff.mpr ⟨gm,gy⟩)
    obtain ⟨j,gj⟩ := (cover g).resolve_left (fun gu => gm (mem_union_right _ gu))
    obtain ⟨i,rfl⟩ := p.surjective j
    have iw : i ≠ w := fun e => gm (mem_union_left _ (e ▸ gj))
    exact .inr ⟨i,by rw [rest i iw];exact gj⟩
  · intro i
    obtain ⟨T,st,sz,le⟩ := low _ pc i L sdiff_subset count
    exact le.trans ((safe i).2 _ ⟨st,sz⟩)
  · intro g gl i x hx
    have ng : g ∉ Y w := disjoint_left.mp left gl
    apply (safe i).2
    refine ⟨(erase_subset _ _).trans (insert_subset (mem_sdiff.mp gl).1 sub),?_⟩
    rw [card_erase_add_one hx,card_insert_of_notMem ng,size]

end EfxOfferRotation


open Finset EfxTwin

theorem efx_offer_subset_rotation {n m : ℕ}
    (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U : Bag m)
    {C : Finset (Fin n)} {f : Fin n → Fin n} (size : U.card + 1 ≤ n - 3)
    (hu : ∀ i g, 0 ≤ u i g)
    (dis : is_partial_allocation X)
    (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (free : ∀ i, Disjoint U (X i))
    (cover : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (ne : C.Nonempty) (closed : ∀ i ∈ C, f i ∈ C)
    (best : ∀ i ∈ C, ∃ g ∈ X (f i), ∀ j, Pass (u i) ((X (f i)).erase g) (X j))
    (price : ∀ h ∈ C, ∀ i, i ≠ h → ∀ T : Bag m, T ⊆ X h ∪ U →
      T.card + 1 = (X h).card → EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (X i))
    (low : ∀ h ∈ C, ∀ i, ∀ S : Bag m, S ⊆ X h ∪ U → S.card = U.card + 1 →
      ∃ T : Bag m, T ⊆ X h ∪ U ∧ T.card + 1 = (X h).card ∧
        EfxTwin.V (u i) S ≤ EfxTwin.V (u i) T) :
    EfxDepth.Start u 1 := by
  obtain ⟨Y,L,w,d,e,fr,c,a,sz,ok⟩ := EfxOfferRotation.common hu dis fair free cover ne closed best price low
  refine ⟨Y,L,d,e,fr,c,a,?_,sz.le.trans size,EfxDepth.singleton_iff.mpr ?_⟩
  · exact card_pos.mp (by omega)
  exact fun g gl => ⟨w,fun i _ => ok g gl i⟩
