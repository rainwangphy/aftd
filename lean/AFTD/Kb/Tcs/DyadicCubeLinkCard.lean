import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteAddBoundarySubgroup
import AFTD.Kb.Tcs.DyadicCubeHighOdd

/-!
# dyadic_cube_link_card

Topic: combinatorics   Node: eddc1d9ce74d

Provenance: helper lemma. OP-1987, IN-3655. Projective three-cubes in arXiv:1810.01225, Conjecture 5.1, and arXiv:2611.23559, Proposition 2. Mixed-parity link estimate from the 1-atom bound and dyadic subgroup orders.

For a three-cube-free set A in the cyclic group of order 2^n, n positive, occupying at most two thirds of the odd layer, each t in A gives |A ∩ (A−t)| at most three eighths of the group order.
-/

namespace DyadSpace
open Finset
open scoped Pointwise Classical

theorem coset_count {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) (U : Finset G) :
    (H.carrier.toFinset + U).card =
      (U.image (QuotientAddGroup.mk' H)).card * H.carrier.toFinset.card := by
  let π := QuotientAddGroup.mk' H
  have hk (x : G) : π x = 0 ↔ x ∈ H := by
    change x ∈ (QuotientAddGroup.mk' H).ker ↔ _
    rw [QuotientAddGroup.ker_mk']
  let V := H.carrier.toFinset + U
  have hm : Set.MapsTo π (↑V) (↑(U.image π)) := by
    intro x hx
    obtain ⟨z, hz, u, hu, rfl⟩ := mem_add.mp hx
    exact mem_image.mpr ⟨u, hu, by rw [map_add, (hk z).mpr (Set.mem_toFinset.mp hz), zero_add]⟩
  change V.card = _
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_const_nat fun y hy => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
  have he : (V.filter fun x => π x = π u) = H.carrier.toFinset + {u} := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨_, h⟩
      exact mem_add.mpr ⟨x-u, Set.mem_toFinset.mpr ((hk _).mp (by rw [map_sub, h, sub_self])),
        u, mem_singleton_self _, sub_add_cancel _ _⟩
    · intro hx
      obtain ⟨z, hz, w, hw, rfl⟩ := mem_add.mp hx
      obtain rfl := mem_singleton.mp hw
      exact ⟨add_mem_add hz hu, by rw [map_add, (hk z).mpr (Set.mem_toFinset.mp hz), zero_add]⟩
  rw [he, card_add_singleton]

variable {n : ℕ}

theorem unit_gen (v : ZMod (2^n)) (hv : v.val % 2 = 1) (z : ZMod (2^n)) :
    ∃ k : ℕ, k • v = z := by
  have hc : v.val.Coprime (2^n) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hv)).pow_right _
  have hu : IsUnit v := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime v.val (2^n)).mpr hc
  obtain ⟨u, rfl⟩ := hu
  refine ⟨(z * (↑u⁻¹ : ZMod (2^n))).val, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]

theorem sub_power (H : AddSubgroup (ZMod (2^n))) :
    ∃ j : ℕ, H.carrier.toFinset.card = 2^j := by
  have hd : H.carrier.toFinset.card ∣ 2^n := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    have h := H.card_addSubgroup_dvd_card
    rw [Nat.card_eq_fintype_card (α := ZMod (2^n)), ZMod.card] at h
    exact h
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨j, hj⟩

theorem two_cosets (H : AddSubgroup (ZMod (2^n))) (U : Finset (ZMod (2^n)))
    (hp : (H.carrier.toFinset + U).card < 2^n)
    (p q : ZMod (2^n)) (hu : p ∈ U) (hw : q ∈ U) (ho : (p-q).val % 2 = 1) :
    2 ≤ (U.image (QuotientAddGroup.mk' H)).card := by
  let π := QuotientAddGroup.mk' H
  have hd : π p ≠ π q := by
    intro he
    have hall : univ ⊆ H.carrier.toFinset + U := by
      intro x _
      obtain ⟨k, hk⟩ := unit_gen _ ho (x-q)
      have hz : x-q ∈ (QuotientAddGroup.mk' H).ker := by
        change π (x-q) = 0
        rw [← hk, map_nsmul, map_sub, he, sub_self, smul_zero]
      rw [QuotientAddGroup.ker_mk'] at hz
      exact mem_add.mpr ⟨_, Set.mem_toFinset.mpr hz, q, hw, sub_add_cancel _ _⟩
    have := card_le_card hall
    rw [card_univ, ZMod.card] at this
    omega
  have hsub : ({π p, π q} : Finset _) ⊆ U.image π := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_image_of_mem _ hu, mem_image_of_mem _ hw⟩
  have hc := card_le_card hsub
  rw [show ({π p, π q} : Finset _).card = 2 by simp [hd]] at hc
  exact hc

theorem three_cosets (H : AddSubgroup (ZMod (2^n))) (U : Finset (ZMod (2^n)))
    (hp : (H.carrier.toFinset + U).card < 2^n)
    (p : ZMod (2^n)) (hu : p ∈ U) (hw : -p ∈ U) (h0 : 0 ∈ U) (ho : p.val % 2 = 1) :
    3 ≤ (U.image (QuotientAddGroup.mk' H)).card := by
  let π := QuotientAddGroup.mk' H
  have hd : π p ≠ -π p := by
    intro he
    have h2 : (2 : ℕ) • π p = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    have hall : univ ⊆ H.carrier.toFinset + U := by
      intro x _
      obtain ⟨k, hk⟩ := unit_gen _ ho x
      have hz : (k / 2 * 2) • p ∈ (QuotientAddGroup.mk' H).ker := by
        change π ((k / 2 * 2) • p) = 0
        rw [map_nsmul, mul_smul, h2, smul_zero]
      rw [QuotientAddGroup.ker_mk'] at hz
      refine mem_add.mpr ⟨_, Set.mem_toFinset.mpr hz, (k%2) • p, ?_, ?_⟩
      · rcases show k%2 = 0 ∨ k%2 = 1 by omega with h|h
        · rwa [h, zero_smul]
        · rwa [h, one_smul]
      · rw [← add_smul, show k / 2 * 2 + k % 2 = k by omega, hk]
    have := card_le_card hall
    rw [card_univ, ZMod.card] at this
    omega
  have hnz : π p ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hsub : ({π p, -π p, 0} : Finset (ZMod (2^n) ⧸ H)) ⊆ U.image π := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_image_of_mem _ hu, by simpa using mem_image_of_mem π hw,
      by simpa using mem_image_of_mem π h0⟩
  have hc := card_le_card hsub
  rw [show ({π p, -π p, 0} : Finset (ZMod (2^n) ⧸ H)).card = 3 by simp [hd, hnz]] at hc
  exact hc

end DyadSpace

namespace DyadLink
open Finset DyadLayer
open scoped Pointwise

theorem mixed (n : ℕ) (hn : 1 ≤ n) (A : Finset (ZMod (2^n)))
    (h : ∀ x y z : ZMod (2^n), x ∈ A → y ∈ A → z ∈ A →
      x + y ∈ A → x + z ∈ A → y + z ∈ A → x + y + z ∉ A)
    (hb : 3 * (A.filter fun x => x.val % 2 = 1).card ≤ 2^n)
    (t : ZMod (2^n)) (ht : t ∈ A) :
    let L := A.filter fun u => u + t ∈ A
    3 * 2^n < 8 * L.card →
      (∃ v ∈ L, v.val % 2 = 1) ∧ (∃ w ∈ L, w.val % 2 = 0) ∧
      8 * (L - L).card < 5 * 2^n := by
  intro L large
  have sf (x y : ZMod (2^n)) (hx : x ∈ L) (hy : y ∈ L) (hxy : x + y ∈ L) : False := by
    obtain ⟨hx,hxt⟩ := mem_filter.mp hx
    obtain ⟨hy,hyt⟩ := mem_filter.mp hy
    obtain ⟨hxy,hxyt⟩ := mem_filter.mp hxy
    exact h x y t hx hy ht hxy hxt hyt hxyt
  have ev : ∃ w ∈ L, w.val % 2 = 0 := by
    by_contra! none
    have sub : L ⊆ A.filter fun x => x.val % 2 = 1 := by
      intro w hw
      have ne := none w hw
      exact mem_filter.mpr ⟨(mem_filter.mp hw).1, by omega⟩
    have := card_le_card sub
    omega
  refine ⟨?_, ev, ?_⟩
  · obtain ⟨w,hw,hwe⟩ := ev
    by_contra! none
    have even (x : ZMod (2^n)) (hx : x ∈ L) : x.val % 2 = 0 := by
      have := none x hx
      omega
    have dis : Disjoint L (L.image (· + w)) := by
      refine disjoint_left.mpr ?_
      intro z hz hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact sf x w hx hw hz
    have sub : L ∪ L.image (· + w) ⊆ univ.filter fun x => x.val % 2 = 0 := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hz with hz | hz
      · exact even z hz
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact (parity_shift hn x w hwe).trans (even x hx)
    have hc := card_le_card sub
    rw [card_union_of_disjoint dis, card_image_of_injective _ (AddGroup.addRight_bijective w).injective] at hc
    have := card_even hn
    omega
  · have dis : Disjoint L (L - L) := by
      refine disjoint_left.mpr ?_
      intro x hx hd
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
      exact sf _ v hx hv (by rwa [sub_add_cancel])
    have hc := card_le_univ (L ∪ (L - L))
    rw [card_union_of_disjoint dis, ZMod.card] at hc
    omega

end DyadLink

open Finset DyadSpace
open scoped Pointwise Classical

theorem dyadic_cube_link_card (n : ℕ) (hn : 1 ≤ n) (A : Finset (ZMod (2^n)))
    (h : ∀ x y z : ZMod (2^n), x ∈ A → y ∈ A → z ∈ A →
      x + y ∈ A → x + z ∈ A → y + z ∈ A → x + y + z ∉ A)
    (hb : 3 * (A.filter fun x => x.val % 2 = 1).card ≤ 2^n)
    (t : ZMod (2^n)) (ht : t ∈ A) :
    8 * (A.filter fun u => u + t ∈ A).card ≤ 3 * 2^n := by
  by_contra! large
  let L := A.filter fun u => u + t ∈ A
  change 3 * 2^n < 8 * L.card at large
  obtain ⟨⟨p, hp, ho⟩, ⟨q, hq, he⟩, hd⟩ := DyadLink.mixed n hn A h hb t ht large
  change 8 * (L - L).card < 5 * 2^n at hd
  obtain ⟨H, hlt, bound⟩ := finite_add_boundary_subgroup L ⟨p, hp⟩ (by rw [ZMod.card]; omega)
  rw [ZMod.card] at hlt
  have hu : (p-q).val % 2 = 1 := by
    have hc := DyadLayer.parity_add hn (p-q) q
    rw [sub_add_cancel] at hc
    omega
  have hl := Nat.mul_le_mul_right H.carrier.toFinset.card (two_cosets H L hlt p q hp hq hu)
  rw [← coset_count] at hl
  have hsub : L ⊆ H.carrier.toFinset + L := by
    intro u hu
    exact mem_add.mpr ⟨0, Set.mem_toFinset.mpr H.zero_mem, u, hu, zero_add _⟩
  have hc := card_le_card hsub
  obtain ⟨j, hj⟩ := sub_power H
  by_cases hjn : j+3 ≤ n
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hjn
    rw [pow_add] at hh
    norm_num at hh
    omega
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ j+2 by omega)
    rw [pow_add] at hh
    norm_num at hh
    omega
