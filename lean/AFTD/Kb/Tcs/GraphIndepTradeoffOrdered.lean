import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIndepTradeoffRadius
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# graph_indep_tradeoff_ordered

Topic: graphs   Node: 688db7c0ae76

Provenance: helper lemma. Step toward graph_indep_complement_growth_tradeoff (OP-4254), motivated by arXiv:1808.03932, §8.2 and final Problem 13.7.

Suppose a graph on Fin n and its complement have nonnegative vertex deletion families vanishing on the full set at positive parameters at most r and s respectively. Some graph and its complement have the same property with these cutoffs, and every edge jk can be shifted to ik whenever i < j and i ≠ k.
-/

namespace ComplementTrade
open Finset
variable {n : ℕ}

lemma shift_antitone {G : SimpleGraph (Fin n)} {z : ℝ} {W : Finset (Fin n) → ℝ}
    (hz : 0 < z) (hr : Rec G z W) (hw : ∀ T, 0 ≤ W T)
    {A B : Finset (Fin n)} (h : A ⊆ B) : W B ≤ W A := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases (B \ A).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · rw [Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) h]
    obtain ⟨hB,hA⟩ := mem_sdiff.mp hx
    have hstep := hr.2 _ x (notMem_erase x B)
    rw [insert_erase hB] at hstep
    rw [hstep]
    exact (sub_le_self _ (mul_nonneg hz.le (hw _))).trans
      (ih _ (erase_ssubset hB) (fun y hy => mem_erase.mpr
        ⟨by rintro rfl; contradiction, h hy⟩))

lemma shift_supermodular {G : SimpleGraph (Fin n)} {z : ℝ} {W : Finset (Fin n) → ℝ}
    (hz : 0 < z) (hr : Rec G z W) (hw : ∀ T, 0 ≤ W T)
    (A B : Finset (Fin n)) : W A + W B ≤ W (A ∩ B) + W (A ∪ B) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases (A \ B).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · have h := sdiff_eq_empty_iff_subset.mp he
      rw [inter_eq_left.mpr h,union_eq_right.mpr h]
    obtain ⟨hA,hB⟩ := mem_sdiff.mp hx
    let C := A.erase x
    have hxC : x ∉ C := notMem_erase _ _
    have hci : C ∩ B = A ∩ B := by
      ext y
      simp only [C,mem_inter,mem_erase]
      grind
    have hcu : A ∪ B = insert x (C ∪ B) := by
      rw [← insert_union,show insert x C = A from insert_erase hA]
    have hstep := hr.2 C x hxC
    rw [insert_erase hA] at hstep
    have hsub : C \ hood G x ⊆ (C ∪ B) \ hood G x := fun y hy =>
      mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
    have hmono := mul_le_mul_of_nonneg_left (shift_antitone hz hr hw hsub) hz.le
    have hprev := ih C (erase_ssubset hA)
    rw [hci] at hprev
    rw [hstep,hcu,hr.2 _ x (by simp [hxC,hB])]
    linarith only [hmono,hprev]

lemma shift_agree {G H : SimpleGraph (Fin n)} {z : ℝ} {W V : Finset (Fin n) → ℝ}
    (hr : Rec G z W) (hs : Rec H z V)
    (T : Finset (Fin n)) (ho : ∀ k ∈ T, ∀ l ∈ T, H.Adj k l ↔ G.Adj k l) : V T = W T := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · rw [he,hr.1,hs.1]
    have hrec (A : Finset (Fin n)) (hA : A ⊆ T.erase x) : V A = W A :=
      ih A (Finset.ssubset_of_subset_of_ssubset hA (erase_ssubset hx))
        (fun k hk l hl => ho k (mem_of_mem_erase (hA hk)) l (mem_of_mem_erase (hA hl)))
    have hdiff : T.erase x \ hood H x = T.erase x \ hood G x := by
      ext y
      by_cases hy : y ∈ T
      · simp [hood,ho x hx y hy]
      · simp [hy]
    have hv := hs.2 _ x (notMem_erase x T)
    have hw' := hr.2 _ x (notMem_erase x T)
    rw [insert_erase hx] at hv hw'
    rw [hv,hw',hdiff,hrec _ (Subset.refl _),hrec _ sdiff_subset]

open Classical in
lemma shift_pair {G : SimpleGraph (Fin n)} {z : ℝ} {W : Finset (Fin n) → ℝ}
    (hr : Rec G z W) (T : Finset (Fin n)) (i j : Fin n)
    (hne : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) :
    W (insert i (insert j T)) =
      W T - z * (W (T \ hood G i) + W (T \ hood G j)) +
      (if G.Adj i j then 0 else z * z * W ((T \ hood G i) ∩ (T \ hood G j))) := by
  rw [hr.2 _ i (by simp [hne,hi]),hr.2 _ j hj]
  by_cases hij : G.Adj i j
  · have he : insert j T \ hood G i = T \ hood G i := by
      have hjm : j ∈ hood G i := by simp [hood,hij]
      ext k
      simp only [mem_sdiff,mem_insert]
      grind
    rw [he,if_pos hij]
    ring
  · have he : insert j T \ hood G i = insert j (T \ hood G i) := by
      have hjm : j ∉ hood G i := by simp [hood,hne,hij]
      ext k
      simp only [mem_sdiff,mem_insert]
      grind
    have ht : (T \ hood G i) \ hood G j = (T \ hood G i) ∩ (T \ hood G j) := by
      ext k
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [he,hr.2 _ j (fun h => hj (mem_sdiff.mp h).1),ht,if_neg hij]
    ring

lemma shift_good
    (touch : ∀ (D : SimpleGraph (Fin n)) (z : ℝ), 0 < z →
      (∀ W, Rec D z W → W univ ≤ 0) → Good D z)
    {G H : SimpleGraph (Fin n)} {R : ℝ} {i j : Fin n} (hne : i ≠ j)
    (hij : H.Adj i j ↔ G.Adj i j)
    (hi : ∀ k, k ≠ i → k ≠ j → (H.Adj i k ↔ G.Adj i k ∨ G.Adj j k))
    (hj : ∀ k, k ≠ i → k ≠ j → (H.Adj j k ↔ G.Adj i k ∧ G.Adj j k))
    (ho : ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → (H.Adj k l ↔ G.Adj k l))
    (hg : Good G R) : Good H R := by
  classical
  obtain ⟨z,W,hz,hzR,hr,hw,hpos⟩ := hg
  suffices hh : Good H z by
    obtain ⟨u,U,hu,huz,hrec,hzero,hn⟩ := hh
    exact ⟨u,U,hu,huz.trans hzR,hrec,hzero,hn⟩
  apply touch H z hz
  intro V hs
  let T := (univ.erase i).erase j
  have hti : i ∉ T := by simp [T]
  have htj : j ∉ T := by simp [T]
  have hu : insert i (insert j T) = univ := by
    rw [show insert j T = univ.erase i from insert_erase (by simp [hne.symm])]
    exact insert_erase (mem_univ _)
  have ht (k : Fin n) (hk : k ∈ T) : k ≠ i ∧ k ≠ j :=
    ⟨fun e => hti (e ▸ hk),fun e => htj (e ▸ hk)⟩
  have hag (A : Finset (Fin n)) (ha : A ⊆ T) : V A = W A :=
    shift_agree hr hs A fun k hk l hl =>
      ho k l (ht k (ha hk)).1 (ht k (ha hk)).2 (ht l (ha hl)).1 (ht l (ha hl)).2
  let A := T \ hood G i
  let B := T \ hood G j
  have hA : T \ hood H i = A ∩ B := by
    ext k
    by_cases hk : k ∈ T
    · obtain ⟨hki,hkj⟩ := ht k hk
      simp [A,B,hood,hk,hki.symm,hkj.symm,hi k hki hkj,not_or]
    · simp [A,B,hk]
  have hB : T \ hood H j = A ∪ B := by
    ext k
    by_cases hk : k ∈ T
    · obtain ⟨hki,hkj⟩ := ht k hk
      simp [A,B,hood,hk,hki.symm,hkj.symm,hj k hki hkj]
      tauto
    · simp [A,B,hk]
  have hab : (A ∩ B) ∩ (A ∪ B) = A ∩ B := inter_eq_left.mpr
    (fun _ h => mem_union_left _ (mem_inter.mp h).1)
  have hsub : A ∩ B ⊆ T := inter_subset_left.trans sdiff_subset
  have hsub' : A ∪ B ⊆ T := union_subset sdiff_subset sdiff_subset
  have hv := shift_pair hs T i j hne hti htj
  have hp := shift_pair hr T i j hne hti htj
  rw [hu,hA,hB,hab,hag _ hsub,hag _ hsub',hag _ (Subset.refl _),if_congr hij rfl rfl] at hv
  rw [hu,hw] at hp
  have hmul := mul_le_mul_of_nonneg_left (shift_supermodular hz hr hpos A B) hz.le
  rw [hv]
  linarith only [hmul,hp]

lemma ordered_pair
    (shift_good : ∀ {G H : SimpleGraph (Fin n)} {R : ℝ} {i j : Fin n},
      i ≠ j → (H.Adj i j ↔ G.Adj i j) →
      (∀ k, k ≠ i → k ≠ j → (H.Adj i k ↔ G.Adj i k ∨ G.Adj j k)) →
      (∀ k, k ≠ i → k ≠ j → (H.Adj j k ↔ G.Adj i k ∧ G.Adj j k)) →
      (∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → (H.Adj k l ↔ G.Adj k l)) →
      Good G R → Good H R)
    {G : SimpleGraph (Fin n)} {R S : ℝ} (hg : Good G R) (hc : Good Gᶜ S) :
    ∃ H : SimpleGraph (Fin n), Good H R ∧ Good Hᶜ S ∧ Ordered H := by
  classical
  let entry (D : SimpleGraph (Fin n)) (x y : Fin n) := if D.Adj x y then x.val else 0
  let row (D : SimpleGraph (Fin n)) (x : Fin n) := ∑ y, entry D x y
  let C := univ.filter fun D : SimpleGraph (Fin n) => Good D R ∧ Good Dᶜ S
  obtain ⟨D,hD,hm⟩ := C.exists_min_image (fun D => ∑ x, row D x)
    ⟨G,mem_filter.mpr ⟨mem_univ _,hg,hc⟩⟩
  obtain ⟨hd,he⟩ := (mem_filter.mp hD).2
  refine ⟨D,hd,he,?_⟩
  intro i j k hlt hik hjk
  by_contra hnk
  have hn := hlt.ne
  have hkj := hjk.ne.symm
  let out (x : Fin n) := x ≠ i ∧ x ≠ j
  let H := SimpleGraph.fromRel fun x y =>
    (x = i ∧ y = j ∧ D.Adj i j) ∨
    (out y ∧ ((x = i ∧ (D.Adj i y ∨ D.Adj j y)) ∨
      (x = j ∧ D.Adj i y ∧ D.Adj j y) ∨ (out x ∧ D.Adj x y)))
  have hij : H.Adj i j ↔ D.Adj i j := by simp [H,out,hn,hn.symm]
  have hi (x) (hxi : x ≠ i) (hxj : x ≠ j) :
      H.Adj i x ↔ D.Adj i x ∨ D.Adj j x := by
    simp [H,out,hxi,hxj,hxi.symm,hn]
  have hj (x) (hxi : x ≠ i) (hxj : x ≠ j) :
      H.Adj j x ↔ D.Adj i x ∧ D.Adj j x := by
    simp [H,out,hxi,hxj,hxj.symm,hn.symm]
  have ho (x y) (hxi : x ≠ i) (hxj : x ≠ j) (hyi : y ≠ i) (hyj : y ≠ j) :
      H.Adj x y ↔ D.Adj x y := by
    by_cases hxy : x = y
    · subst y; simp
    simp [H,out,hxi,hxj,hyi,hyj,hxy,D.adj_comm y x]
  have h1 := shift_good hn hij hi hj ho hd
  have h2 : Good Hᶜ S := by
    refine shift_good (G := Dᶜ) hn.symm ?_ ?_ ?_ ?_ he
    · rw [Hᶜ.adj_comm,Dᶜ.adj_comm,SimpleGraph.compl_adj,SimpleGraph.compl_adj,hij]
    · intro x hxj hxi
      simp only [SimpleGraph.compl_adj,hj x hxi hxj]
      tauto
    · intro x hxj hxi
      simp only [SimpleGraph.compl_adj,hi x hxi hxj]
      tauto
    · intro x y hxj hxi hyj hyi
      rw [SimpleGraph.compl_adj,SimpleGraph.compl_adj,ho x y hxi hxj hyi hyj]
  have hmin : (∑ x, row D x) ≤ ∑ x, row H x :=
    hm H (mem_filter.mpr ⟨mem_univ _,h1,h2⟩)
  have hpair : row H i + row H j < row D i + row D j := by
    unfold row
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_lt_sum (fun x _ => ?_) ⟨k,mem_univ _,?_⟩
    · by_cases hxi : x = i
      · subst x; simp [entry,H.adj_comm j i,D.adj_comm j i,hij]
      by_cases hxj : x = j
      · subst x; simp [entry,hij]
      by_cases hix : D.Adj i x <;> by_cases hjx : D.Adj j x <;>
        simp [entry,hi x hxi hxj,hj x hxi hxj,hix,hjx,hlt.le]
    · simpa [entry,hi k hik.symm hkj,hj k hik.symm hkj,hnk,hjk] using
        (show i.val < j.val from hlt)
  have hjm : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨hn.symm,mem_univ j⟩
  let O := ((univ : Finset (Fin n)).erase i).erase j
  have hsum (f : Fin n → ℕ) : ∑ x, f x = f i + f j + ∑ x ∈ O, f x := by
    rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ f hjm, ← add_assoc]
  have haway : (∑ x ∈ O, row H x) = ∑ x ∈ O, row D x := by
    refine sum_congr rfl fun x hx => ?_
    have hxj : x ≠ j := (mem_erase.mp hx).1
    have hxi : x ≠ i := (mem_erase.mp (mem_erase.mp hx).2).1
    unfold row
    rw [hsum,hsum]
    congr 1
    · by_cases hix : D.Adj i x <;> by_cases hjx : D.Adj j x <;>
        simp [entry,H.adj_comm x i,H.adj_comm x j,D.adj_comm x i,D.adj_comm x j,
          hi x hxi hxj,hj x hxi hxj,hix,hjx]
    · refine sum_congr rfl fun y hy => ?_
      simp only [entry,ho x y hxi hxj (mem_erase.mp (mem_erase.mp hy).2).1 (mem_erase.mp hy).1]
  rw [hsum,hsum,haway] at hmin
  exact (not_lt_of_ge hmin) (Nat.add_lt_add_right hpair _)

end ComplementTrade

open ComplementTrade in
theorem graph_indep_tradeoff_ordered {n : ℕ} {G : SimpleGraph (Fin n)} {r s : ℝ}
    (hr : Good G r) (hs : Good Gᶜ s) :
    ∃ H : SimpleGraph (Fin n), Good H r ∧ Good Hᶜ s ∧ Ordered H := by
  exact ordered_pair (fun h => shift_good touch h) hr hs
