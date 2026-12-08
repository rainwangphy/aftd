import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum

/-!
# minimal_zero_sum_split_pair_iff

Topic: elementary_number_theory   Node: cb133ce06f12

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

A split of one term a+b of an abelian group atom into a and b preserves minimality exactly when no subsum of the remaining terms equals −a.
-/

open Multiset

theorem minimal_zero_sum_split_pair_iff {G : Type*} [AddCommGroup G]
    (a b : G) (r : Multiset G) (h : multiset_is_minimal_zero_sum ((a+b) ::ₘ r)) :
    multiset_is_minimal_zero_sum (a ::ₘ b ::ₘ r) ↔ ∀ u ≤ r, a+u.sum ≠ 0 := by
  classical
  constructor
  · intro hs u hu heq
    have hlt : a ::ₘ u < a ::ₘ b ::ₘ r := Multiset.cons_lt_cons _ (hu.trans_lt (Multiset.lt_cons_self ..))
    exact hlt.ne (hs.2.2 _ hlt.le (by simp) (by simpa using heq))
  · intro hforbid
    have hsum : a+(b+r.sum)=0 := by simpa [add_assoc] using h.2.1
    have decomp (z : G) (t u : Multiset G) (ht : t ≤ z ::ₘ u) :
        t ≤ u ∨ ∃ w ≤ u, t=z ::ₘ w := by
      by_cases hz : z∈t
      · obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hz
        exact Or.inr ⟨w,(Multiset.cons_le_cons_iff _).mp ht,rfl⟩
      · exact Or.inl ((Multiset.le_cons_of_notMem hz).mp ht)
    refine ⟨by simp, by simpa using hsum, ?_⟩
    intro t ht hne hzt
    rcases decomp a t (b ::ₘ r) ht with ht'|⟨t',ht',rfl⟩
    · rcases decomp b t r ht' with htr|⟨v,hv,rfl⟩
      · have hlt := htr.trans_lt (Multiset.lt_cons_self r (a+b))
        exact False.elim (hlt.ne (h.2.2 _ hlt.le hne hzt))
      · obtain ⟨w,hw⟩ := Multiset.le_iff_exists_add.mp hv
        have hfor := hforbid w (hw ▸ Multiset.le_add_left ..)
        simp only [Multiset.sum_cons] at hzt
        rw [hw,Multiset.sum_add] at hsum
        rw [show a+(b+(v.sum+w.sum))=(a+w.sum)+(b+v.sum) by abel,hzt,add_zero] at hsum
        exact False.elim (hfor hsum)
    · rcases decomp b t' r ht' with htr|⟨v,hv,rfl⟩
      · exact False.elim (hforbid t' htr (by simpa using hzt))
      · have eq := h.2.2 ((a+b) ::ₘ v) (Multiset.cons_le_cons _ hv) (by simp)
          (by simpa [add_assoc] using hzt)
        have : v=r := (Multiset.cons_inj_right _).mp eq
        rw [this]
