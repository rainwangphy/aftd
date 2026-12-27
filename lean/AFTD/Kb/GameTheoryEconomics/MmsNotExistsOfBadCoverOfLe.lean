import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsHasBadCover
import AFTD.Kb.GameTheoryEconomics.MmsBadCoverNotExists
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsBadCover

/-!
# mms_not_exists_of_bad_cover_of_le

Topic: fair_division   Node: fc930c500608

Provenance: helper lemma. step towards mms_threshold_monotone_upper_asymptotic

A bad cover for n agents on m goods also defeats MMS with any larger number of goods: passing to more goods by putting the extra items anywhere keeps the obstruction.
-/

theorem mms_not_exists_of_bad_cover_of_le {n m m' : ℕ} (hn : 1 ≤ n)
    (h : mms_has_bad_cover n m) (hle : m ≤ m') : ¬ mms_exists_monotone n m' := by
  obtain ⟨P,hP⟩ := h
  let Q (i : Fin n) (x : Fin m') : Fin n :=
    if a : x.val < m then P i ⟨x.val,a⟩ else ⟨0,hn⟩
  have hQ (i : Fin n) (x : Fin m) : Q i (Fin.castLE hle x) = P i x := by
    simp [Q,x.isLt]
  refine mms_bad_cover_not_exists hn (P := Q) ⟨?_,?_⟩
  · intro i j
    obtain ⟨x,hx⟩ := hP.1 i j
    exact ⟨Fin.castLE hle x,(hQ i x).trans hx⟩
  · rintro ⟨σ,hσ⟩
    apply hP.2
    refine ⟨fun x => σ (Fin.castLE hle x),?_⟩
    intro i
    obtain ⟨k,hk⟩ := hσ i
    refine ⟨k,?_⟩
    intro x hx
    have hy : Fin.castLE hle x ∈ bundle_of (Q i) k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hQ i x).trans (Finset.mem_filter.mp hx).2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (hk hy)).2⟩
