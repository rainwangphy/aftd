import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCutRound
import AFTD.Kb.Tcs.KneserOverlapCutPair
import AFTD.Kb.Tcs.KneserEndpointOrientation

/-!
# kneser_overlap_cut_coupling

Topic: combinatorics   Node: d81d5062f287

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For every positive s and enlarged tail size N a single rounding of all cut thresholds preserves order and gives the desired average minimum cost at every complementary red pivot pair outside two equal-threshold plateaus. The first exception needs 2h=N, s>1 and h>s. The second needs j=h and j>s. The inequality includes boundary ranks and uses the natural binomial multiplicities.
-/

open Finset in
theorem kneser_overlap_cut_coupling {N s : ℕ} (hs : 0 < s) :
    ∃ rev : ℕ → Bool,
      let idx (l t : ℕ) := if rev l then N-1-t else t
      let step (l r t : ℕ) := if l = r ∧ idx l t < l then l+1 else l
      (∀ l r l' r' t, r ≤ l → r' ≤ l' → l ≤ l' → r ≤ r' → step l r t ≤ step l' r' t) ∧
      ∀ j h u b v d : ℕ, j+h+s = N → j ≤ h →
        b ≤ u → u ≤ b+1 → d ≤ v → v ≤ d+1 → N ≤ u+d → N ≤ v+b →
        (u = b → v = d → u = v → u = h → 2*h = N → h ≤ s ∨ s = 1) →
        (u = b → v = d → u = v → j = h → h+u = N → j ≤ s) →
        let fee (n r z w : ℕ) := (if r < z then 1 else 0) + (if r+w < n then 1 else 0)
        let x (t : ℕ) := fee (N+1) j (step u b t) (step v d t)
        let y (t : ℕ) := fee (N+1) h (step v d t) (step u b t)
        (∑ t ∈ range N, min (N.choose j*x t) (N.choose h*y t)) ≤
          N * ((N-1).choose j * fee N j u d + (N-1).choose h * fee N h v b) := by
  obtain ⟨rev,hrev⟩ := kneser_endpoint_orientation (N+s-1) s hs
  rw [Nat.sub_add_cancel (show 1 ≤ N+s by omega)] at hrev
  refine ⟨rev,?_⟩
  intro idx step
  constructor
  · intro l r l' r' t hl hr h k
    unfold step
    by_cases e : l = l'
    · subst l'
      by_cases a : r = l
      · subst r
        by_cases w : r' = l
        · subst r'
          exact le_rfl
        split_ifs <;> omega
      split_ifs <;> omega
    split_ifs <;> omega
  intro j h u b v d bal le hu hu' hv hv' uv vu zero ones fee x y
  have up (r : ℕ) (hr : j ≤ r) : r ≤ N/2 → N.choose j ≤ N.choose r := by
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r hr ih =>
      intro hhalf
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have size : N.choose j ≤ N.choose h := by
    by_cases g : h ≤ N/2
    · exact up h le g
    · rw [← Nat.choose_symm (show h ≤ N by omega)]
      exact up _ (by omega) (by omega)
  have scale (r : ℕ) : N * (N-1).choose r = (N-r) * N.choose r := by
    have w := Nat.choose_mul_succ_eq (N-1) r
    rw [Nat.sub_add_cancel (show 1 ≤ N by omega)] at w
    rw [Nat.mul_comm N,w,Nat.mul_comm]
  have X := kneser_overlap_cut_round (N := N) (j := j) (by omega) hu hu' hv hv' rev
  have Y := kneser_overlap_cut_round (N := N) (j := h) (by omega) hv hv' hu hu' rev
  let a := fee N j u d
  let c := fee N h v b
  have ac : 2 ≤ a+c ∧ a ≤ 2 ∧ c ≤ 2 := by
    unfold a c fee
    split_ifs <;> omega
  have bound := kneser_overlap_cut_pair bal le size a c x y ac.1 ac.2.1 ac.2.2
  have xpos (t) : a ≤ x t ∧ x t ≤ 2 ∧ (a < x t →
      (j = u ∧ u = b ∧ idx u t < u) ∨ (j+v = N ∧ v = d ∧ v ≤ idx v t)) := by
    simpa only [x,a,fee,Nat.lt_succ_iff] using X.2.2.2 t
  have ypos (t) : c ≤ y t ∧ y t ≤ 2 ∧ (c < y t →
      (h = v ∧ v = d ∧ idx v t < v) ∨ (h+u = N ∧ u = b ∧ u ≤ idx u t)) := by
    simpa only [y,c,fee,Nat.lt_succ_iff] using Y.2.2.2 t
  have same (t) (ht : t < N) (ne : rev u ≠ rev v) : idx u t + idx v t + 1 = N := by
    cases e : rev u <;> cases f : rev v <;> simp [idx,e,f] at ne ⊢ <;> omega
  have ez (z : c = 0) (high : s < h) (cost : N.choose j*(N-j) < N.choose h*h) :
      ((range N).filter fun t => 0 < y t).card ≤ h := by
    have small (r : Bool) (sub : ∀ t < N, 0 < y t → (if r then N-1-t else t) < h) :
        ((range N).filter fun t => 0 < y t).card ≤ h := by
      cases r
      · rw [← card_range h]
        exact card_le_card fun t ht => mem_range.mpr
          (sub t (mem_range.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2)
      · have eq : (Ico (N-h) N).card = h := by rw [Nat.card_Ico]; omega
        apply le_trans _ eq.le
        apply card_le_card
        intro t ht
        have lt := mem_range.mp (mem_filter.mp ht).1
        have w := sub t lt (mem_filter.mp ht).2
        simp only [if_true] at w
        exact mem_Ico.mpr ⟨by omega,lt⟩
    by_cases w : h = v ∧ v = d
    · apply small (rev v)
      intro t lt pos
      change idx v t < h
      rcases (ypos t).2.2 (by omega) with e | e
      · omega
      have ne : u ≠ v := by
        intro eq
        have q := (zero e.2.1 w.2 eq (by omega) (by omega)).resolve_left high.not_ge
        have sameRank : j+1 = h := by omega
        have ch := Nat.choose_succ_right_eq N j
        rw [sameRank] at ch
        omega
      have sy := same t lt (hrev u v ne (by omega))
      omega
    · apply small (!(rev u))
      intro t lt pos
      rcases (ypos t).2.2 (by omega) with e | e
      · omega
      cases g : rev u <;> simp [idx,g] at e ⊢ <;> omega
  have apart (ea : a = 1) (ec : c = 1) (high : s < j) (t) (ht : t ∈ range N) :
      x t ≤ 1 ∨ y t ≤ 1 := by
    by_contra! bad
    have ju : j < u := by unfold a fee at ea; split_ifs at ea <;> omega
    have hvv : h < v := by unfold c fee at ec; split_ifs at ec <;> omega
    have e := ((xpos t).2.2 (by omega)).resolve_left (by omega)
    have f := ((ypos t).2.2 (by omega)).resolve_left (by omega)
    have ne : u ≠ v := fun eq => high.not_ge (ones f.2.1 e.2.1 eq (by omega) f.1)
    have sy := same t (mem_range.mp ht) (hrev u v ne (by omega))
    omega
  have out := bound (fun t _ => ⟨(xpos t).2.1,(ypos t).2.1⟩)
    (by simpa only [x,a,fee,Nat.lt_succ_iff] using X.2.1)
    (by simpa only [y,c,fee,Nat.lt_succ_iff] using Y.2.1)
    (by simpa only [x,a,fee,Nat.lt_succ_iff] using X.2.2.1)
    (by simpa only [y,c,fee,Nat.lt_succ_iff] using Y.2.2.1) ez apart
  rw [mul_add N,← mul_assoc N,← mul_assoc N,scale,scale]
  have endval : (N-j)*N.choose j*a + (N-h)*N.choose h*c =
      N.choose j*((N-j)*a) + N.choose h*((N-h)*c) := by ring
  simpa only [x,y,a,c,fee,Nat.lt_succ_iff] using out.trans_eq endval.symm
