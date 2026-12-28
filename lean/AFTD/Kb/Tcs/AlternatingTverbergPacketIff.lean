import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergAssignment
import AFTD.Kb.Tcs.AlternatingTverbergWeakSite
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_packet_iff

Topic: combinatorics   Node: 0e6ccc1f989b

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r ≥ 2 and n ≥ r−1, having an insertion witness of length n is equivalent to a separated nondecreasing assignment on at least d+1 homogeneous points with r−1 consecutive labels at the same point.
-/

set_option maxHeartbeats 2800000
open scoped Fin.CommRing

/-- For r ≥ 2 and n ≥ r−1, having an insertion witness of length n is equivalent to a separated nondecreasing assignment on at least d+1 homogeneous points with r−1 consecutive labels at the same point. -/
theorem alternating_tverberg_packet_iff {d r n : ℕ} (hr : 2 ≤ r) (hn : r-1 ≤ n) :
    alternating_tverberg_insertion_witness d r n ↔
      ∃ (m : ℕ) (p : Fin m → Fin d → ℝ) (g : Fin n → Fin m) (a : ℕ) (site : Fin m),
        d+1 ≤ m ∧ is_order_type_homogeneous d m p ∧ alternating_tverberg_assignment r p g ∧
        a+(r-1) ≤ n ∧ ∀ k : Fin n, a ≤ k.val → k.val < a+(r-1) → g k = site := by
  haveI : NeZero r := ⟨by omega⟩
  constructor
  · rintro ⟨m,p,f,L,b,site,c,hm,hp,he,hg,hs⟩
    classical
    let S := Finset.univ.filter (fun i : Fin n => f i < site)
    let cut := S.card
    have hcut : cut ≤ n := by
      simpa only [cut, Fintype.card_fin] using
        (Finset.card_le_univ S)
    have hbefore (i : Fin n) : i.val < cut ↔ (f i).val < site.val := by
      constructor
      · intro hi
        by_contra h
        have hsub : S ⊆ Finset.Iio i := by
          intro k hk
          apply Finset.mem_Iio.mpr
          by_contra hki
          have hm := f.monotone (le_of_not_gt hki)
          exact h (Fin.lt_def.mp (lt_of_le_of_lt hm (Finset.mem_filter.mp hk).2))
        have hh : cut ≤ i.val := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
        exact hi.not_ge hh
      · intro hi
        have hsub : Finset.Iic i ⊆ S := by
          intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_lt (f.monotone (Finset.mem_Iic.mp hk)) (Fin.lt_def.mpr hi)⟩
        have hh := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hh
        exact hh
    let gap := ((cut:Fin r)-c-1).val
    have hgap : gap < r := Fin.isLt _
    let a := min (cut-gap) (n-(r-1))
    let J (k : Fin n) := a ≤ k.val ∧ k.val < a+(r-1)
    have valid (k : Fin n) (hk : ¬ J k) :
        a+gap ≤ cut+k.val ∧ cut+k.val-(a+gap) < n := by
      unfold J a at *
      omega
    let ix (k : Fin n) (hk : ¬ J k) : Fin n := ⟨_,(valid k hk).2⟩
    let g (k : Fin n) := if h : J k then site else f (ix k h)
    have mono : Monotone g := by
      intro j k hjk
      unfold g
      split_ifs with hj hk hk
      · exact le_rfl
      · have hi : cut ≤ (ix k hk).val := by
          change cut ≤ cut+k.val-(a+gap)
          unfold J at hj hk
          omega
        exact le_of_not_gt (fun h => hi.not_gt ((hbefore _).mpr h))
      · have hi : (ix j hj).val < cut := by
          change cut+j.val-(a+gap) < cut
          unfold J at hj hk
          unfold a at *
          omega
        exact le_of_lt ((hbefore _).mp hi)
      · exact f.monotone (Nat.sub_le_sub_right (Nat.add_le_add_left hjk cut) _)
    let rot (i : Fin r) := i-(a:Fin r)+c+1
    refine ⟨m,p,g,a,site,hm,hp,⟨mono,fun i => L (rot i),fun i => b (rot i),?_,?_⟩,
      by unfold a; omega,fun k h h' => dif_pos ⟨h,h'⟩⟩
    · intro x
      obtain ⟨i,hi⟩ := he x
      refine ⟨i-1-c+(a:Fin r),?_⟩
      dsimp only
      rw [show rot (i-1-c+(a:Fin r)) = i by unfold rot; abel]
      exact hi
    · intro k i hi
      have hi' : (k.val : Fin r) = i := Fin.ext hi
      subst i
      by_cases h : J k
      · rw [show g k = site from dif_pos h]
        apply hs
        intro hbad
        obtain ⟨h₁,h₂⟩ := h
        have hv : ((k.val-a+1:ℕ):Fin r) = 0 := by
          rw [Nat.cast_add,Nat.cast_sub h₁,Nat.cast_one]
          calc
            _ = rot (k.val:Fin r)-c := by unfold rot; abel
            _ = 0 := by rw [hbad,sub_self]
        have := congrArg Fin.val hv
        rw [Fin.val_cast_of_lt (by omega),Fin.val_zero] at this
        omega
      · rw [show g k = f (ix k h) from dif_neg h]
        apply hg
        change (((ix k h).val:Fin r)).val = _
        congr 1
        change ((cut+k.val-(a+gap):ℕ):Fin r) = _
        rw [Nat.cast_sub (valid k h).1,Nat.cast_add,Nat.cast_add,
          show (gap:Fin r) = (cut:Fin r)-c-1 from Fin.cast_val_eq_self _]
        unfold rot
        abel
  · rintro ⟨m,p,g,a,site,hm,hp,⟨mono,L,b,he,hg⟩,ha,hsite⟩
    refine alternating_tverberg_weak_site hm p hp g mono L b he hg site ((a:Fin r)-1) ?_
    intro i hi
    let t := i-(a:Fin r)
    have ht : t.val < r-1 := by
      by_contra! h
      have hval : t.val+1 = r := by omega
      have hh : t+1 = 0 := by
        simpa using congrArg (fun j : ℕ => (j : Fin r)) hval
      apply hi
      calc
        i = t+1+(a:Fin r)-1 := by unfold t; abel
        _ = _ := by rw [hh,zero_add]
    let k : Fin n := ⟨a+t.val,by omega⟩
    have hk : k.val % r = i.val := by
      have h : ((a+t.val:ℕ):Fin r) = i := by
        rw [Nat.cast_add,Fin.cast_val_eq_self]
        unfold t
        abel
      exact congrArg Fin.val h
    rw [← hsite k (by dsimp [k]; omega) (by dsimp [k]; omega)]
    exact hg k i hk
