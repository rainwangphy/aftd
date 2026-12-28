import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# anti_ramsey_partition_star_stability

Topic: combinatorics   Node: 785b856a5238

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates.

For an intersecting family of k-subsets on r=2k+1 points, k at least two, some point is missed by at most rk times the deficit from a full star.
-/

namespace ARShadow
open Finset Finset.Colex
open scoped FinsetFamily
variable {r k : ℕ}
abbrev Part (r : ℕ) := Finset (Fin r)

lemma init_exists {F : Finset (Part r)} (hf : IsInitSeg F k)
    (s : ℕ) (hs : s ≤ F.card) : ∃ E ⊆ F, E.card = s ∧ IsInitSeg E k := by
  induction s with
  | zero => exact ⟨∅,empty_subset _,rfl,isInitSeg_empty⟩
  | succ s ih =>
    obtain ⟨E,hE,hc,hi⟩ := ih (by omega)
    have ne : (F \ E).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hE]; omega
    obtain ⟨u,hu,lo⟩ := exists_min_image _ toColex ne
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    refine ⟨insert u E, insert_subset hu hE, by rw [card_insert_of_notMem hn,hc], ?_, ?_⟩
    · intro x hx
      exact hf.1 (insert_subset hu hE hx)
    intro x y hx hy
    refine mem_insert_of_mem ?_
    rcases mem_insert.mp hx with e|e
    · subst x
      by_contra he
      exact hy.1.not_ge (lo y (mem_sdiff.mpr ⟨hf.2 hu hy,he⟩))
    exact hi.2 e hy

lemma init_range (w : Fin r) (k : ℕ) : IsInitSeg (powersetCard k (Iio w)) k := by
  refine ⟨Set.sized_powersetCard _ _,?_⟩
  intro s t hs ht
  refine mem_powersetCard.mpr ⟨?_,ht.2⟩
  obtain ⟨a,ha,_,hb⟩ := toColex_lt_toColex_iff_exists_forall_lt.mp ht.1
  intro b eb
  by_cases e : b ∈ s
  · exact (mem_powersetCard.mp hs).1 e
  exact mem_Iio.mpr ((hb _ eb e).trans (mem_Iio.mp ((mem_powersetCard.mp hs).1 ha)))

lemma capacity {U : Part r} {F : Finset (Part r)}
    (ht : F ⊆ powersetCard k U) (S : Part r) (hs : S.card = k-1)
    (hS : S ⊆ U) (hk : 0 < k) :
    (F.bipartiteAbove (· ⊆ ·) S).card ≤ U.card - (k-1) := by
  rw [← hs, ← card_sdiff_of_subset hS]
  apply le_trans _ (card_image_le (f := fun b => insert b S))
  apply card_le_card
  intro T hT
  obtain ⟨hh,sub⟩ := mem_filter.mp hT
  obtain ⟨tu,tc⟩ := mem_powersetCard.mp (ht hh)
  have ne : (T \ S).Nonempty := by rw [← card_pos,card_sdiff_of_subset sub]; omega
  obtain ⟨b,hb⟩ := ne
  obtain ⟨bt,bs⟩ := mem_sdiff.mp hb
  refine mem_image.mpr ⟨b,mem_sdiff.mpr ⟨tu bt,bs⟩,?_⟩
  exact eq_of_subset_of_card_le (insert_subset bt sub) (by rw [card_insert_of_notMem bs]; omega)

lemma incidences {U : Part r} {F C : Finset (Part r)} (hk : 0 < k)
    (hF : F ⊆ powersetCard k U)
    (hc : C ⊆ F) (hex : ∀ S ∈ F, S ∉ C → ∃ T ∈ ∂ C, T ⊆ S) :
    C.card * k + (F.card - C.card) ≤ (∂ C).card * (U.card - (k-1)) := by
  have sz : (C : Set (Part r)).Sized k := fun S hS => (mem_powersetCard.mp (hF (hc hS))).2
  calc
    _ = (∑ _S ∈ C, k) + (∑ _S ∈ F \ C, 1) := by
      rw [sum_const,sum_const,card_sdiff_of_subset hc]; simp
    _ ≤ (∑ S ∈ C, ((∂ C).bipartiteBelow (· ⊆ ·) S).card) +
        ∑ S ∈ F \ C, ((∂ C).bipartiteBelow (· ⊆ ·) S).card := by
      apply add_le_add
      · refine sum_le_sum fun s hs => ?_
        rw [← sz hs, ← card_image_of_injOn s.erase_injOn]
        refine card_le_card ?_
        simp_rw [image_subset_iff, mem_bipartiteBelow]
        exact fun a ha => ⟨erase_mem_shadow hs ha, erase_subset _ _⟩
      refine sum_le_sum fun S h => ?_
      obtain ⟨T,ht,sub⟩ := hex S (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
      exact card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,sub⟩⟩
    _ = ∑ S ∈ ∂ C, (F.bipartiteAbove (· ⊆ ·) S).card := by
      rw [add_comm, sum_sdiff hc, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ ∑ _S ∈ ∂ C, (U.card - (k-1)) := by
      refine sum_le_sum fun S hS => capacity hF _ (sz.shadow hS) ?_ hk
      obtain ⟨s,hs,a,_,rfl⟩ := mem_shadow_iff.mp hS
      exact (erase_subset _ _).trans (mem_powersetCard.mp (hF (hc hs))).1
    _ = _ := by simp
end ARShadow

namespace ARShadow
open Finset Finset.Colex
open scoped FinsetFamily
variable {r k : ℕ}

lemma expand (hr : r = 2*k+1) (hk : 2 ≤ k)
    (X : Finset (Part r)) (hx : (X : Set (Part r)).Sized k)
    (hs : r * X.card ≤ (r-1) * (2*k-1).choose k) :
    X.card + r*k*X.card ≤ r*k*(∂ X).card := by
  let w : Fin r := ⟨2*k-1,by omega⟩
  let z : Fin r := ⟨2*k-2,by omega⟩
  let F := powersetCard k (Iio w)
  have cw : (Iio w).card = 2*k-1 := Fin.card_Iio w
  have cz : (Iio z).card = 2*k-2 := Fin.card_Iio z
  have cf : F.card = (2*k-1).choose k := by unfold F; rw [card_powersetCard,cw]
  rw [← cf] at hs
  have le : X.card ≤ F.card := Nat.le_of_mul_le_mul_left
    (hs.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (by omega)
  obtain ⟨C,sub,size,init⟩ := init_exists (init_range w k) X.card le
  have sh := kruskal_katona hx size.le init
  apply le_trans _ (Nat.mul_le_mul_left (r*k) sh)
  rw [← size] at hs ⊢
  rcases init.total (init_range z k) with low|full
  · have h := incidences (by omega : 0 < k) low (Subset.refl C) (fun S h hn => (hn h).elim)
    rw [cz,show 2*k-2-(k-1) = k-1 by omega,Nat.sub_self,Nat.add_zero] at h
    have e : C.card ≤ (∂ C).card := Nat.le_of_mul_le_mul_right
      (h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) (by omega)
    have h' : C.card * k + C.card ≤ (∂ C).card * k := by
      have he := congrArg (fun a : ℕ => (∂ C).card*a) (Nat.sub_add_cancel (show 1 ≤ k by omega))
      nlinarith
    have t := Nat.mul_le_mul_left r h'
    have q : C.card ≤ r*C.card := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith only [q,t]
  have h := incidences (by omega : 0 < k) (Subset.refl F) sub (by
    intro S hS hn
    obtain ⟨su,sc⟩ := mem_powersetCard.mp hS
    have sz : S.erase z ⊆ Iio z := by
      intro x h
      obtain ⟨ne,mem⟩ := mem_erase.mp h
      have lt := mem_Iio.mp (su mem)
      have zw : z.val+1 = w.val := by simp only [z,w]; omega
      exact mem_Iio.mpr (by omega)
    have hz : z ∈ S := by
      by_contra hh
      rw [erase_eq_of_notMem hh] at sz
      exact hn (full (mem_powersetCard.mpr ⟨sz,sc⟩))
    have small : (S.erase z).card < (Iio z).card := by
      rw [card_erase_of_mem hz,sc,cz]; omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Iio z \ S.erase z).card by
      rw [card_sdiff_of_subset sz]; omega)
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    refine ⟨S.erase z,?_,erase_subset _ _⟩
    have mem := full (mem_powersetCard.mpr ⟨insert_subset ha sz,
      show (insert a (S.erase z)).card = k by
        rw [card_insert_of_notMem hna,card_erase_of_mem hz,sc]; omega⟩)
    simpa [hna] using erase_mem_shadow mem (mem_insert_self a (S.erase z)))
  rw [cw, show 2*k-1-(k-1) = k by omega] at h
  have z1 := Nat.mul_le_mul_left r h
  have z2 := congrArg (fun a : ℕ => r*a) (Nat.sub_add_cancel (card_le_card sub))
  have z3 := Nat.sub_add_cancel (show 1 ≤ r by omega)
  have z4 := congrArg (fun a : ℕ => a*F.card) z3
  nlinarith only [hs,z1,z2,z4,card_le_card sub]
end ARShadow

namespace ARShadow
open Finset
open scoped FinsetFamily
variable {r k : ℕ}

lemma pivot (hr : r = 2*k+1) (hk : 2 ≤ k) (H : Finset (Part r))
    (hu : (H : Set (Part r)).Sized k) (hb : H.card ≤ (2*k).choose (k-1)) :
    ∃ v : Fin r, r * (H.filter (fun S => v ∉ S)).card ≤
      (r-1)*(2*k-1).choose k := by
  let out (v : Fin r) := (H.filter (fun S => v ∉ S)).card
  obtain ⟨v,_,he⟩ := exists_min_image univ out (univ_nonempty_iff.mpr
    ⟨⟨0,by omega⟩⟩)
  have one (s : Part r) (hs : s ∈ H) :
      (∑ i : Fin r, if i ∉ s then 1 else 0 : ℕ) = k+1 := by
    rw [sum_boole,Nat.cast_id,show univ.filter (fun i => i ∉ s) = sᶜ by ext; simp,
      card_compl,Fintype.card_fin,hu hs]; omega
  have e := Nat.choose_mul_succ_eq (2*k-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k),
    Nat.choose_symm_of_eq_add (show 2*k-1 = k-1+k by omega),
    show 2*k-(k-1) = k+1 by omega] at e
  refine ⟨v,?_⟩
  calc
    _ = ∑ _i : Fin r, out v := by simp [out]
    _ ≤ ∑ i : Fin r, out i := sum_le_sum he
    _ = ∑ s ∈ H, ∑ i : Fin r, if i ∉ s then 1 else 0 := by
      rw [sum_comm]; simp only [out,sum_boole,Nat.cast_id]
    _ = H.card*(k+1) := by
      rw [sum_congr rfl one,sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ (2*k).choose (k-1)*(k+1) := Nat.mul_le_mul_right _ hb
    _ = _ := by rw [← e,hr,Nat.add_sub_cancel,Nat.mul_comm]

lemma obstruct (hr : r = 2*k+1) (H : Finset (Part r))
    (hint : (H : Set (Part r)).Intersecting)
    (hu : (H : Set (Part r)).Sized k) (v : Fin r) :
    ∃ X : Finset (Part r), (X : Set (Part r)).Sized k ∧
      X.card = (H.filter (fun S => v ∉ S)).card ∧
      (∂ X).card + H.card ≤ (2*k).choose (k-1) + X.card := by
  let U := (univ : Part r).erase v
  let E := H.filter (fun S => v ∉ S)
  let I := H.filter (fun S => v ∈ S)
  let X := E.image (fun S => U \ S)
  let Y := I.image (fun S => S.erase v)
  have cu : U.card = 2*k := by simp [U,hr]
  have ins {S : Part r} (h : S ∈ E) : S ⊆ U :=
    fun a ha => mem_erase.mpr ⟨fun e => (mem_filter.mp h).2 (e ▸ ha),mem_univ _⟩
  have xe : X.card = E.card := by
    apply card_image_of_injOn
    intro S hS T hT e
    change U \ S = U \ T at e
    have s := ins hS
    have t := ins hT
    apply Subset.antisymm
    · intro a ha
      by_contra hn
      exact (mem_sdiff.mp (e.symm ▸ mem_sdiff.mpr ⟨s ha,hn⟩ : a ∈ U \ S)).2 ha
    intro a ha
    by_contra hn
    exact (mem_sdiff.mp (e ▸ mem_sdiff.mpr ⟨t ha,hn⟩ : a ∈ U \ T)).2 ha
  have yi : Y.card = I.card := by
    apply card_image_of_injOn
    intro S hS T hT e
    have a : v ∈ S := (mem_filter.mp hS).2
    have b : v ∈ T := (mem_filter.mp hT).2
    simpa [a,b] using congrArg (insert v) (show S.erase v = T.erase v from e)
  have sz : (X : Set (Part r)).Sized k := by
    intro s h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    rw [card_sdiff_of_subset (ins hS),cu,hu (mem_filter.mp hS).1]; omega
  have ub : Y ⊆ powersetCard (k-1) U := by
    intro s h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    refine mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),?_⟩
    rw [card_erase_of_mem (mem_filter.mp hS).2, hu (mem_filter.mp hS).1]
  have sh : ∀ T ∈ ∂ X, ∃ S ∈ E, T ⊆ U \ S := by
    intro T hT
    obtain ⟨R,hR,sub,_⟩ := mem_shadow_iff_exists_sdiff.mp hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hR
    exact ⟨S,hS,sub⟩
  have sub : ∂ X ⊆ powersetCard (k-1) U := by
    intro T hT
    obtain ⟨S,hS,t⟩ := sh _ hT
    exact mem_powersetCard.mpr ⟨t.trans sdiff_subset,sz.shadow hT⟩
  have dj : Disjoint (∂ X) Y := by
    refine disjoint_left.mpr fun T hT hy => ?_
    obtain ⟨S,hS,t⟩ := sh _ hT
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hy
    apply hint (mem_filter.mp hS).1 (mem_filter.mp hZ).1
    refine disjoint_left.mpr fun a ha hz => ?_
    have ne : a ≠ v := fun e => (mem_filter.mp hS).2 (e ▸ ha)
    exact (mem_sdiff.mp (t (mem_erase.mpr ⟨ne,hz⟩))).2 ha
  have h := card_le_card (union_subset sub ub)
  rw [card_union_of_disjoint dj, yi, card_powersetCard,cu] at h
  have split : I.card + E.card = H.card := card_filter_add_card_filter_not (fun S => v ∈ S)
  exact ⟨X,sz,xe,by omega⟩

end ARShadow

open scoped FinsetFamily in
open Finset in
theorem anti_ramsey_partition_star_stability {r k : ℕ} (hr : r = 2*k+1) (hk : 2 ≤ k)
    (H : Finset (Finset (Fin r))) (hint : (H : Set (Finset (Fin r))).Intersecting)
    (hu : (H : Set (Finset (Fin r))).Sized k) :
    ∃ v : Fin r, (H.filter (fun S => v ∉ S)).card ≤
      r*k*((2*k).choose (k-1)-H.card) := by
  have hb := erdos_ko_rado hint hu (by omega : k ≤ r/2)
  rw [show r-1 = 2*k by omega] at hb
  obtain ⟨v,hv⟩ := ARShadow.pivot hr hk H hu hb
  obtain ⟨X,hx,sz,sh⟩ := ARShadow.obstruct hr H hint hu v
  rw [← sz] at hv
  have low := ARShadow.expand hr hk X hx hv
  have sub : (∂ X).card ≤ ((2*k).choose (k-1)-H.card)+X.card := by omega
  refine ⟨v,?_⟩
  rw [← sz]
  have h := Nat.mul_le_mul_left (r*k) sub
  rw [Nat.mul_add] at h
  omega
