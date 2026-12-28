import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability
import AFTD.Kb.GameTheoryEconomics.PersuasionLymSumLe
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# anti_ramsey_partition_intersecting_gap

Topic: combinatorics   Node: f8410c25a72a

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates.

Let 2 ≤ k ≤ r/2. For an intersecting antichain of sets of size at most k, write H for its size, T for its count of k-sets, B for a full k-star size and m for r−k. Then (m+1)H+(m−k+2)(B−T) ≤ (m+1)B.
-/

namespace ARShadow
open Finset Finset.Colex
open scoped FinsetFamily
variable {r k : ℕ}

lemma normalized (e : 1 ≤ k) (_h : k ≤ r - 1) (hr : 0 < r)
    (X : Finset (Part r)) (hx : (X : Set (Part r)).Sized k)
    (hs : X.card ≤ (r-1).choose k) :
    X.card * k ≤ (∂ X).card * (r-k) := by
  let w : Fin r := ⟨r-1,by omega⟩
  have cw : (Iio w).card = r-1 := Fin.card_Iio w
  have cf : (powersetCard k (Iio w)).card = (r-1).choose k := by rw [card_powersetCard,cw]
  obtain ⟨C,sub,size,init⟩ := init_exists (init_range w k) X.card (hs.trans_eq cf.symm)
  have sh := kruskal_katona hx size.le init
  have a := incidences e sub (Subset.refl C) (fun _ b n => (n b).elim)
  rw [cw, show r-1-(k-1)=r-k by omega,Nat.sub_self,Nat.add_zero,size] at a
  exact a.trans (Nat.mul_le_mul_right _ sh)

lemma reach (_hk : 1 ≤ k) (lim : k ≤ r/2) (H : Finset (Part r))
    (hint : (H : Set (Part r)).Intersecting)
    (anti : IsAntichain (· ⊆ ·) (H : Set (Part r))) (hs : ∀ s ∈ H, s.card ≤ k) :
    ∃ Y : Finset (Part r), H.card ≤ Y.card ∧ (Y : Set (Part r)).Sized k ∧
      (Y : Set (Part r)).Intersecting ∧ ∀ t ∈ Y, ∃ s ∈ H, s ⊆ t := by
  classical
  let K := powersetCard k (univ : Part r)
  let Y := K.filter fun t => ∃ s ∈ H, s ⊆ t
  let J := K \ Y
  have ys : Y ⊆ K := filter_subset _ _
  have y {t : Part r} (ht : t ∈ K) : t.card = k := (mem_powersetCard.mp ht).2
  have into (t : Part r) (ht : t ∈ Y) : ∃ s ∈ H, s ⊆ t := (mem_filter.mp ht).2
  refine ⟨Y,?_,fun t ht => y (ys ht),?_,into⟩
  · have j {t : Part r} (ht : t ∈ J) := y (mem_sdiff.mp ht).1
    have apart {s t : Part r} (h : s ∈ H) (ht : t ∈ J) (sub : s ⊆ t) : False :=
      (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,s,h,sub⟩)
    have disj : Disjoint H J := disjoint_left.mpr fun _ h ht => apart h ht (Subset.refl _)
    have all : IsAntichain (· ⊆ ·) ((H ∪ J : Finset _) : Set (Part r)) := by
      intro s a t b ne sub
      rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
      · exact anti a b ne sub
      · exact apart a b sub
      · exact ne (eq_of_subset_of_card_le sub ((hs t b).trans (j a).ge))
      exact ne (eq_of_subset_of_card_le sub ((j b).trans (j a).symm).le)
    have le := persuasion_lym_sum_le (univ : Part r) (H ∪ J)
      (fun _ _ => subset_univ _) all (fun _ => 1) (r.choose k) (by
        intro s h
        rw [card_univ,Fintype.card_fin,one_mul]
        have b : s.card ≤ k := (mem_union.mp h).elim (hs s) (fun h' => (j h').le)
        have mono : ∀ i ≤ k, r.choose i ≤ r.choose k := by
          intro i hi
          induction hi using Nat.decreasingInduction with
          | self => exact le_rfl
          | of_succ i hi ih =>
            exact (Nat.choose_le_succ_of_lt_half_left (show i < r/2 by omega)).trans ih
        exact mono _ b)
    have count : J.card + Y.card = r.choose k := by
      have eq : J.card + Y.card = K.card := card_sdiff_add_card_eq_card ys
      simpa [K,card_powersetCard] using eq
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_union_of_disjoint disj] at le
    omega
  intro t ht u hu a
  obtain ⟨s,hs',st⟩ := into t ht
  obtain ⟨b,hb,bu⟩ := into u hu
  exact hint hs' hb (a.mono st bu)

end ARShadow

open Finset in
open scoped FinsetFamily in
theorem anti_ramsey_partition_intersecting_gap {r k : ℕ} (hk : 2 ≤ k) (lim : k ≤ r/2)
    (H : Finset (Finset (Fin r))) (hint : (H : Set (Finset (Fin r))).Intersecting)
    (anti : IsAntichain (· ⊆ ·) (H : Set (Finset (Fin r))))
    (hs : ∀ s ∈ H, s.card ≤ k) :
    (r-k+1)*H.card + (r-2*k+2)*((r-1).choose (r-k) -
      (H.filter fun S => S.card = k).card) ≤ (r-k+1)*(r-1).choose (r-k) := by
  classical
  let E := H.filter (fun S => ¬ S.card = k)
  let T := H.filter (fun S => S.card = k)
  have split : T.card + E.card = H.card := card_filter_add_card_filter_not _
  have el : E ⊆ H := filter_subset _ _
  have es : ∀ X ∈ E, X.card ≤ k-1 := by
    intro X h
    have a := hs X (el h)
    have b := (mem_filter.mp h).2
    omega
  obtain ⟨Y,ey,ys,yi,up⟩ := ARShadow.reach (show 1 ≤ k-1 by omega) (by omega)
    E (fun _ a _ b => hint (el a) (el b)) (fun _ a _ b => anti (el a) (el b)) es
  have sz : (Yᶜˢ : Set (Finset (Fin r))).Sized (r-k+1) := by
    intro S h
    have a := ys (mem_compls.mp h)
    rw [card_compl,Fintype.card_fin] at a
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  have cap := erdos_ko_rado yi ys (by omega)
  rw [Nat.choose_symm_of_eq_add (show r-1=k-1-1+(r-k+1) by omega)] at cap
  have inc := ARShadow.normalized (by omega) (by omega) (by omega) _ sz (by rw [card_compls]; exact cap)
  rw [card_compls,show r-(r-k+1)=k-1 by omega] at inc
  let Z := (∂ Yᶜˢ)ᶜˢ
  have small : E.card*(r-k+1) ≤ Z.card*(k-1) := by
    unfold Z
    rw [card_compls]
    exact (Nat.mul_le_mul_right _ ey).trans inc
  have tsub : T ⊆ H := filter_subset _ _
  have ts (S) (ht : S ∈ T) : S.card = k := (mem_filter.mp ht).2
  have lift (S) (h : S ∈ Z) : S.card = k ∧ ∃ X ∈ E, X ⊆ S := by
    have sh : Sᶜ ∈ ∂ Yᶜˢ := mem_compls.mp h
    have e := sz.shadow sh
    rw [card_compl,Fintype.card_fin] at e
    obtain ⟨P,hP,ss,_⟩ := mem_shadow_iff_exists_sdiff.mp sh
    obtain ⟨X,hX,a⟩ := up _ (mem_compls.mp hP)
    exact ⟨by omega,X,hX,a.trans (by intro x hx; by_contra he; exact mem_compl.mp hx (ss (mem_compl.mpr he)))⟩
  have meet (S) (h : S ∈ T ∪ Z) : ∃ X ∈ H, X ⊆ S := by
    rcases mem_union.mp h with h|h
    · exact ⟨S,tsub h,Subset.refl _⟩
    obtain ⟨X,hX,sub⟩ := (lift _ h).2
    exact ⟨X,el hX,sub⟩
  have all : ((T ∪ Z : Finset _) : Set (Finset (Fin r))).Intersecting := by
    intro S h A a dj
    obtain ⟨X,hX,sub⟩ := meet _ h
    obtain ⟨Y,hY,sub'⟩ := meet _ a
    exact hint hX hY (dj.mono sub sub')
  have size : ((T ∪ Z : Finset _) : Set (Finset (Fin r))).Sized k :=
    fun S h => (mem_union.mp h).elim (ts S) (fun e => (lift S e).1)
  have dis : Disjoint T Z := by
    refine disjoint_left.mpr fun S st sz => ?_
    obtain ⟨X,hX,sub⟩ := (lift _ sz).2
    exact anti (el hX) (tsub st) (fun eq => (mem_filter.mp hX).2 (eq.symm ▸ ts _ st)) sub
  have h := erdos_ko_rado all size lim
  rw [card_union_of_disjoint dis,Nat.choose_symm_of_eq_add (show r-1=k-1+(r-k) by omega)] at h
  let B := (r-1).choose (r-k)
  have e : T.card + (B-T.card) = B := Nat.add_sub_of_le (by unfold B;omega)
  have ab : E.card*(r-k+1) ≤ (B-T.card)*(k-1) :=
    small.trans (Nat.mul_le_mul_right _ (by unfold B;omega))
  change _ + _ * (B-T.card) ≤ _ * B
  have a : r-2*k+2+(k-1) = r-k+1 := by omega
  rw [← split]
  nlinarith only [ab,congrArg (fun x => x * (r-k+1)) e,congrArg (fun x => x * (B-T.card)) a]
