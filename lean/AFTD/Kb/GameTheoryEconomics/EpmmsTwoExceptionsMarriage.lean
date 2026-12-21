import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsTightFamilyResidual

/-!
# epmms_two_exceptions_marriage

Topic: fair_division   Node: 88d95252c9dd

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

A finite family of candidate partitions into one bundle per agent admits a matching if each partition has at most two exceptional bundles and two redivision operations are possible. For any divider rejecting a collection of regular bundles she can keep those and accept the new remainder, and with two exceptional bundles she can also retain one of the exceptions and accept the remaining new bundles.
-/

set_option maxHeartbeats 2000000
open E3130 Finset

theorem epmms_two_exceptions_marriage {I B : Type} [DecidableEq I] [Fintype I]
    [DecidableEq B] [Fintype B] (R : Finset B) (d : B → Finset I) (C : Finset (Finset B))
    (start : C.Nonempty)
    (size : ∀ P ∈ C, P.card = Fintype.card I)
    (few : ∀ P ∈ C, (P \ R).card ≤ 2)
    (divide : ∀ P ∈ C, ∀ F ⊆ P, F ⊆ R → ∀ i, i ∉ nb d F →
      ∃ Q ∈ C, F ⊆ Q ∧ ∀ b ∈ Q, b ∉ F → i ∈ d b)
    (cut : ∀ P ∈ C, (P \ R).card = 2 → ∀ S ⊆ P, S ⊆ R → ∀ i, i ∉ nb d S →
      ∃ z ∈ P \ R, ∃ Q ∈ C, S ⊆ Q ∧ z ∈ Q ∧ ∀ b ∈ Q, b ∉ S → b ≠ z → i ∈ d b) :
    ∃ P ∈ C, halls d P := by
  classical
  let L := R.powerset.filter fun T => halls d T ∧ (nb d T).card = T.card ∧ ∃ P ∈ C, T ⊆ P
  obtain ⟨P,hP⟩ := start
  have ln : L.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,by simp [nb],P,hP,empty_subset _⟩⟩
    intro S hs
    simp [subset_empty.mp hs]
  obtain ⟨F,hF,mx⟩ := exists_max_image L Finset.card ln
  obtain ⟨fr,hf,hc,Q,hQ,fq⟩ := mem_filter.mp hF
  have hr := mem_powerset.mp fr
  let A := univ \ nb d F
  let D := univ.filter fun X : Finset B => Disjoint F X ∧ F ∪ X ∈ C ∧
    ∀ b ∈ X, (residual d F b).Nonempty
  have make (Y) (hy : Y ∈ C) (fy : F ⊆ Y)
      (a : ∀ b ∈ Y, b ∉ F → (residual d F b).Nonempty) : Y \ F ∈ D := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,disjoint_sdiff,?_,fun b hb => a b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2⟩
    rwa [union_comm,sdiff_union_of_subset fy]
  have diff (X : Finset B) : (F ∪ X) \ R = X \ R := by
    ext b
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left (fun w => h.2 (hr w)),h.2⟩,fun h => ⟨Or.inr h.1,h.2⟩⟩
  have start' : D.Nonempty := by
    by_cases e : F = Q
    · refine ⟨Q \ F,make Q hQ fq ?_⟩
      exact fun b hb hn => (hn (e.symm ▸ hb)).elim
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fq,e⟩)
    rw [size Q hQ] at lt
    obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show (nb d F).card < (univ : Finset I).card by simpa [hc] using lt)
    obtain ⟨Y,hy,fy,a⟩ := divide Q hQ F fq hr i hi.2
    exact ⟨_,make Y hy fy (fun b hb hn => ⟨i,mem_sdiff.mpr ⟨a b hb hn,hi.2⟩⟩)⟩
  have size' (X) (hx : X ∈ D) : X.card = A.card := by
    obtain ⟨dis,hy,_⟩ := (mem_filter.mp hx).2
    have eq := size _ hy
    rw [card_union_of_disjoint dis] at eq
    unfold A
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hc]
    omega
  have few' (X) (hx : X ∈ D) : (X \ R).card ≤ 2 := by
    rw [← diff X]
    exact few _ (mem_filter.mp hx).2.2.1
  have exp' (X) (hx : X ∈ D) : ∀ T ⊆ X, T ⊆ R → T.Nonempty → T.card < (nb (residual d F) T).card := by
    obtain ⟨dis,hy,a⟩ := (mem_filter.mp hx).2
    have e : (F ∪ X) \ F = X := by
      ext b
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h =>
        ⟨Or.inr h,fun k => disjoint_left.mp dis k h⟩⟩
    rw [← e]
    exact epmms_tight_family_residual d C R F hr hf hc
      (fun U ur hu eq sub => mx U (mem_filter.mpr ⟨mem_powerset.mpr ur,hu,eq,sub⟩))
      _ hy subset_union_left (by rwa [e])
  have cut' (X) (hx : X ∈ D) (h2 : (X \ R).card = 2)
      (S) (sx : S ⊆ X) (sr : S ⊆ R) (i) (hi : i ∈ A) (ni : i ∉ nb (residual d F) S) :
      ∃ z ∈ X \ R, ∃ Y ∈ D, S ⊆ Y ∧ z ∈ Y ∧
        ∀ b ∈ Y, b ∉ S → b ≠ z → i ∈ residual d F b := by
    obtain ⟨dis,hy,a⟩ := (mem_filter.mp hx).2
    have nf := (mem_sdiff.mp hi).2
    have ns : i ∉ nb d (F ∪ S) := by
      rw [nb_union]
      rw [res_nb] at ni
      exact fun h => ni (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left nf,nf⟩)
    obtain ⟨z,hz,Y,hY,fs,zy,g⟩ := cut _ hy (by rw [diff,h2]) (F ∪ S)
      (union_subset_union (Subset.refl _) sx) (union_subset hr sr) i ns
    rw [diff] at hz
    have zx := (mem_sdiff.mp hz).1
    have zs : z ∈ Y \ F := mem_sdiff.mpr ⟨zy,fun h => disjoint_left.mp dis h zx⟩
    have fY : F ⊆ Y := subset_union_left.trans fs
    have good (b) (hb : b ∈ Y \ F) (bn : b ∉ S) (ne : b ≠ z) : i ∈ residual d F b :=
      mem_sdiff.mpr ⟨g b (mem_sdiff.mp hb).1
        (fun h => bn ((mem_union.mp h).resolve_left (mem_sdiff.mp hb).2)) ne,nf⟩
    refine ⟨z,hz,Y \ F,make Y hY fY ?_,?_,zs,good⟩
    · intro b hb bn
      by_cases bs : b ∈ S
      · exact a b (sx bs)
      by_cases be : b = z
      · subst b; exact a z zx
      exact ⟨i,good b (mem_sdiff.mpr ⟨hb,bn⟩) bs be⟩
    · exact fun b hb => mem_sdiff.mpr ⟨fs (mem_union_right _ hb),
        fun w => disjoint_left.mp dis w (sx hb)⟩
  obtain ⟨X,hx,matchX⟩ := epmms_two_exceptions_strict_hall A R (residual d F) D start'
    size' (fun _ h => (mem_filter.mp h).2.2.2) few' exp' cut'
  exact ⟨_,(mem_filter.mp hx).2.2.1,append_hall hf matchX⟩
