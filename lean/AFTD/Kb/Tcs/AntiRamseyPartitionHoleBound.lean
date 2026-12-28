import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.AntiRamseyPartitionIntersectingGap
import AFTD.Kb.GameTheoryEconomics.PersuasionLymSumLe
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# anti_ramsey_partition_hole_bound

Topic: combinatorics   Node: f6871e8451f8

Provenance: helper lemma. OP-4114, arXiv:2612.30376 Question 6.1. Helper for the complementary remainder estimate using minimum-rank representatives.

For minimum representatives with middle deficit D and full star size B, at most a D/B fraction of the j-sets can have colour rank strictly between r−k−j and k, for 1 ≤ j ≤ k.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace ARHole
open Finset ARMix
open scoped FinsetFamily
variable {r c k j : ℕ}

-- The two sizes k and r-k share the same exclusion argument, including j = k.
lemma excluded (d : Data r c k) {X Y : SetR r}
    (hx : 0 < X.card) (large : r-k-X.card < (d.R (d.f X)).card)
    (low : (d.R (d.f X)).card < k)
    (hy : Y.card ≤ r-k) (top : (d.R (d.f Y)).card = k) : ¬ X ⊆ Y := by
  intro s
  have hk := d.lower
  have hr := d.size
  have diff : d.f Y ≠ d.f X := by
    intro h
    rw [h] at top
    omega
  have lt : X.card < Y.card := card_lt_card
    (show X ⊂ Y from ⟨s, fun h => diff (congrArg d.f (Subset.antisymm h s))⟩)
  have eq := card_sdiff_of_subset s
  have ne : (Y \ X).Nonempty := card_pos.mp (by omega)
  have lim := d.lo (Y \ X) ne (ne_top (by omega))
  have e := union_sdiff_of_subset s
  have t := d.tri X (Y \ X) (card_pos.mp hx) ne disjoint_sdiff_self_right
    (by rw [e]; exact ne_top (by omega))
  rw [e] at t
  rcases t with t|t|t
  · rw [← t] at lim
    omega
  · exact diff t
  rw [← t] at lim
  omega

-- Lower shadow of the complementary sets. In even order these already have size k.
lemma blockers (hr : 2*k ≤ r ∧ r ≤ 2*k+1) (hk : 1 ≤ k)
    (H : Finset (SetR r)) (hs : (H : Set (SetR r)).Sized k)
    (hint : (H : Set (SetR r)).Intersecting) :
    ∃ G : Finset (SetR r), (G : Set (SetR r)).Sized k ∧
      H.card * (r-k) ≤ G.card * k ∧ ∀ S ∈ G, ∃ Y ∈ Hᶜˢ, S ⊆ Y := by
  have size : (Hᶜˢ : Set (SetR r)).Sized (r-k) := by
    intro Y hY
    have z := hs (mem_compls.mp hY)
    rw [card_compl,Fintype.card_fin] at z
    omega
  by_cases even : r = 2*k
  · rw [show r-k = k by omega] at size ⊢
    exact ⟨Hᶜˢ,size,by rw [card_compls],fun S hS => ⟨S,hS,Subset.refl _⟩⟩
  have bound : (Hᶜˢ).card ≤ (r-1).choose (r-k) := by
    rw [card_compls,Nat.choose_symm_of_eq_add (show r-1 = r-k+(k-1) by omega)]
    exact erdos_ko_rado hint hs (by omega)
  have inc := ARShadow.normalized (by omega) (by omega) (by omega) _ size bound
  rw [card_compls,show r-(r-k) = k by omega] at inc
  refine ⟨∂ Hᶜˢ,?_,inc,?_⟩
  · have s := size.shadow
    rw [show r-k-1 = k by omega] at s
    exact s
  intro S hS
  obtain ⟨Y,hY,sub,_⟩ := mem_shadow_iff_exists_sdiff.mp hS
  exact ⟨Y,hY,sub⟩

lemma count (hr : 2*k ≤ r ∧ r ≤ 2*k+1) (hk : 1 ≤ k) (hj : j ≤ k)
    (F P : Finset (SetR r)) (fs : (F : Set (SetR r)).Sized j)
    (ps : (P : Set (SetR r)).Sized k)
    (apart : ∀ X ∈ F, ∀ Y ∈ P, ¬ X ⊆ Y)
    (T : ℕ) (hp : r*T ≤ P.card*k) (ht : T ≤ (r-1).choose (r-k)) :
    F.card * (r-1).choose (r-k) ≤ ((r-1).choose (r-k)-T) * r.choose j := by
  let B := (r-1).choose (r-k)
  have ratio : r * B = k * r.choose k := by
    have t := Nat.add_one_mul_choose_eq (r-1) (k-1)
    rw [show r-1+1=r by omega,show k-1+1=k by omega] at t
    unfold B
    rw [Nat.choose_symm_of_eq_add (show r-1 = r-k+(k-1) by omega),t,Nat.mul_comm]
  let f := fun a : ℕ => if a = k then k*r.choose j else r*B
  have fj : f j = r*B := by
    by_cases e : j = k
    · simp only [f,e,if_true,ratio]
    simp only [f,if_neg e]
  have fk : f k = k*r.choose j := if_pos rfl
  have dj : Disjoint F P := disjoint_left.mpr fun X hX hY =>
    apart _ hX _ hY (Subset.refl X)
  have anti : IsAntichain (· ⊆ ·) ((F ∪ P : Finset _) : Set (SetR r)) := by
    intro s hs t ht ne sub
    rcases mem_union.mp hs with a|a <;> rcases mem_union.mp ht with b|b
    · exact ne (eq_of_subset_of_card_le sub (by rw [fs a,fs b]))
    · exact apart _ a _ b sub
    · exact ne (eq_of_subset_of_card_le sub (by rw [ps a,fs b]; exact hj))
    exact ne (eq_of_subset_of_card_le sub (by rw [ps a,ps b]))
  have h := persuasion_lym_sum_le (univ : SetR r) (F ∪ P)
    (fun _ _ => subset_univ _) anti f (r*B*r.choose j) (by
      intro S hS
      rw [card_univ,Fintype.card_fin]
      rcases mem_union.mp hS with h|h
      · rw [fs h,fj]
      rw [ps h,fk,ratio]
      exact le_of_eq (by ring))
  rw [sum_union dj,sum_congr (rfl : F = F)
      (show ∀ S ∈ F, f S.card = r*B from fun S h => by rw [fs h,fj]),
    sum_congr (rfl : P = P)
      (show ∀ S ∈ P, f S.card = k*r.choose j from fun S h => by rw [ps h,fk]),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  change F.card * B ≤ (B-T) * r.choose j
  have eq : B-T+T = B := Nat.sub_add_cancel ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
  nlinarith only [h, Nat.mul_le_mul_right (r.choose j) hp,
    congrArg (fun n => r*n*r.choose j) eq]

end ARHole

open Finset ARMix in
open scoped FinsetFamily in
theorem anti_ramsey_partition_hole_bound {r c k j : ℕ} (d : ARMix.Data r c k)
    (hj : 0 < j) (hj' : j ≤ k) (F : Finset (Finset (Fin r)))
    (hF : ∀ X ∈ F, X.card = j ∧ r-k-j < (d.R (d.f X)).card ∧ (d.R (d.f X)).card < k) :
    let B := (r-1).choose (r-k)
    let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
    F.card * B ≤ (B-T) * r.choose j := by
  classical
  have sp := d.size
  have hk := d.lower
  let J := (univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)
  let H := J.image d.R
  have hs : (H : Set (SetR r)).Sized k := by
    intro X hX
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    exact (mem_filter.mp hi).2
  have hint : (H : Set (SetR r)).Intersecting := by
    intro X hX Y hY dis
    obtain ⟨i,a,rfl⟩ := mem_image.mp hX
    obtain ⟨j,b,rfl⟩ := mem_image.mp hY
    by_cases e : i = j
    · subst j
      obtain ⟨x,hx⟩ := (d.rank i).1
      exact disjoint_left.mp dis hx hx
    have hi := (mem_filter.mp a).2
    have hj := (mem_filter.mp b).2
    exact (d.big i j e (by omega) (by omega)).2 dis
  have ht : H.card ≤ (r-1).choose (r-k) := by
    rw [Nat.choose_symm_of_eq_add (show r-1 = r-k+(k-1) by omega)]
    exact erdos_ko_rado hint hs (by omega)
  have top (X) (hX : X ∈ H) : (d.R (d.f X)).card = k := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    rw [(d.rank i).2.2]
    exact (mem_filter.mp hi).2
  obtain ⟨G,gs,weight,cover⟩ := ARHole.blockers sp (by omega) H hs hint
  have dis : Disjoint H G := by
    refine disjoint_left.mpr fun X hX hG => ?_
    obtain ⟨Y,hY,sub⟩ := cover X hG
    exact hint hX (mem_compls.mp hY) (disjoint_compl_right.mono_left sub)
  have cap : r*H.card ≤ (H ∪ G).card*k := by
    rw [card_union_of_disjoint dis]
    nlinarith only [weight,congrArg (fun n => H.card*n)
      (Nat.sub_add_cancel (show k ≤ r by omega))]
  have size : ((H ∪ G : Finset _) : Set (SetR r)).Sized k :=
    fun X hX => (mem_union.mp hX).elim (fun h => hs h) (fun h => gs h)
  have e : H.card = J.card := card_image_of_injective _ d.injective
  rw [e] at cap ht
  refine ARHole.count sp (by omega) hj' F (H ∪ G) (fun X hX => (hF X hX).1)
    size ?_ J.card cap ht
  intro X hX A hA sub
  obtain ⟨sz,large,low⟩ := hF X hX
  have no (Y : SetR r) := ARHole.excluded d (X := X) (Y := Y) (by omega) (by omega) low
  rcases mem_union.mp hA with h|h
  · exact no A (by rw [hs h]; omega) (top A h) sub
  obtain ⟨Y,hY,t⟩ := cover A h
  have hc := mem_compls.mp hY
  have sy := hs hc
  rw [card_compl,Fintype.card_fin] at sy
  have ty := top _ hc
  rw [d.flip] at ty
  exact no Y (by omega) ty (sub.trans t)
