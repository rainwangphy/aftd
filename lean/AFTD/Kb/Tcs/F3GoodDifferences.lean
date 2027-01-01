import AFTD.Prelude
import AFTD.Kb.Tcs.F3Defect
import AFTD.Kb.Tcs.F3EscapeComp

/-!
# f3_good_differences

Topic: combinatorics   Node: 841d02d7f6b6

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

If G is a subset of S with 2|G| > |S|+12 and each point of G has defect at most three in S, an additive subgroup contains all differences of points of G and each translation by a group element sends at most six points of S outside S.
-/

theorem f3_good_differences {n : ℕ} (S G : Finset (Fin n → ZMod 3))
    (hg : G ⊆ S) (hbig : S.card + 12 < 2 * G.card)
    (hgood : ∀ x ∈ G, f3_defect S x ≤ 3) :
    ∃ H : AddSubgroup (Fin n → ZMod 3),
      (∀ x ∈ G, ∀ y ∈ G, x-y ∈ H) ∧
      ∀ z ∈ H, (S.filter (fun u => u+z ∉ S)).card ≤ 6 := by
  let D : Set (Fin n → ZMod 3) := {z | ∃ x ∈ G, ∃ y ∈ G, x-y = z}
  have hD (z) (hz : z ∈ D) : (S.filter (fun u => u+z ∉ S)).card ≤ 6 := by
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    have h := f3_escape_comp S (fun u => -(x+u)) (fun u => -(y+u))
      (by intro a b he; exact add_left_cancel (neg_injective he))
    have he (u : Fin n → ZMod 3) : -(y + -(x+u)) = u + (x-y) := by abel
    simp only [he] at h
    exact h.trans (Nat.add_le_add (hgood _ hx) (hgood _ hy))
  have hback (z) (hz : (S.filter (fun u => u+z ∉ S)).card ≤ 12) : z ∈ D := by
    by_contra h
    have hsmall : (G.filter (fun u => u+z ∈ S)).card ≤ (S \ G).card := by
      refine Finset.card_le_card_of_injOn (fun u => u + z) ?_ ?_
      · intro u hu
        obtain ⟨hu,hs⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_sdiff.mpr ⟨hs, fun hgz => h ⟨_,hgz,u,hu,add_sub_cancel_left u z⟩⟩
      · intro a _ b _ e
        exact add_right_cancel e
    have hh := Finset.card_filter_add_card_filter_not (s := G) (fun u => u+z ∈ S)
    have hout := (Finset.card_le_card (Finset.filter_subset_filter _ hg)).trans hz
    have hzero := Finset.card_sdiff_add_card_eq_card hg
    omega
  have h0 : (0 : Fin n → ZMod 3) ∈ D := hback 0 (by
    have hv : (S.filter (fun u => u+0 ∉ S)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hn => hn (by simpa using hx)
    rw [hv]; simp)
  have hadd : ∀ {x y}, x ∈ D → y ∈ D → x+y ∈ D := by
    intro x y hx hy
    apply hback
    have he := f3_escape_comp S (fun u => u+x) (fun u => u+y)
      (by intro a b e; exact add_right_cancel e)
    simp only [add_assoc] at he
    exact he.trans (Nat.add_le_add (hD _ hx) (hD _ hy))
  have hneg : ∀ {x}, x ∈ D → -x ∈ D := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨b,hb,a,ha,(neg_sub a b).symm⟩
  let H : AddSubgroup (Fin n → ZMod 3) :=
    { carrier := D, zero_mem' := h0, add_mem' := hadd, neg_mem' := hneg }
  exact ⟨H, fun x hx y hy => ⟨x,hx,y,hy,rfl⟩,hD⟩
