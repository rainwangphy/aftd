import AFTD.Prelude

/-!
# additive_plane_determinants

Topic: graphs   Node: f8a6997b2fb5

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1 and the regular action in Section 3. Auxiliary to the short row construction over nonprime fields.

Every field value is the determinant of two vectors from any additive subgroup of the plane of size greater than the order of the finite field.
-/

namespace WGDet

variable {F : Type*} [Field F]

def slope (A : AddSubgroup (F × F)) (t : F) : A →+ F where
  toFun x := x.val.2 - t * x.val.1
  map_zero' := by simp
  map_add' := by
    intro x y
    change (x.val.2 + y.val.2) - t * (x.val.1 + y.val.1) =
      x.val.2 - t * x.val.1 + (y.val.2 - t * y.val.1)
    ring

lemma first_ne {A : AddSubgroup (F × F)} {t : F} {x : A}
    (hx : x ≠ 0) (ht : slope A t x = 0) : x.val.1 ≠ 0 := by
  intro h
  have e : x.val.2 = t * x.val.1 := sub_eq_zero.mp ht
  rw [h,mul_zero] at e
  exact hx (Subtype.ext (Prod.ext h e))

-- Each nonzero vector belongs to at most one kernel. Tag the zero vectors by slope.
lemma kernel_count [Fintype F] (A : AddSubgroup (F × F)) :
    (∑ t : F, Nat.card (slope A t).ker) ≤ Nat.card F + Nat.card A := by
  classical
  let tag : (Σ t : F, ↥((slope A t).ker)) → F ⊕ A :=
    fun u => if u.2.val = 0 then Sum.inl u.1 else Sum.inr u.2.val
  have inj : Function.Injective tag := by
    rintro ⟨t,x⟩ ⟨s,y⟩ h
    change (if x.val = 0 then Sum.inl t else Sum.inr x.val : F ⊕ A) =
      (if y.val = 0 then Sum.inl s else Sum.inr y.val) at h
    by_cases hx : x.val = 0
    · by_cases hy : y.val = 0
      · rw [if_pos hx,if_pos hy] at h
        have e := Sum.inl.inj h
        subst s
        have ex : x = y := Subtype.ext (hx.trans hy.symm)
        rw [ex]
      · rw [if_pos hx,if_neg hy] at h
        contradiction
    by_cases hy : y.val = 0
    · rw [if_neg hx,if_pos hy] at h
      contradiction
    rw [if_neg hx,if_neg hy] at h
    have e : x.val = y.val := Sum.inr.inj h
    have px : slope A t x.val = 0 := x.property
    have py : slope A s x.val = 0 := by rw [e]; exact y.property
    have a : x.val.val.2 = t * x.val.val.1 := sub_eq_zero.mp px
    have b : x.val.val.2 = s * x.val.val.1 := sub_eq_zero.mp py
    have ts : t = s := mul_right_cancel₀ (first_ne hx px) (a.symm.trans b)
    subst s
    have ex : x = y := Subtype.ext e
    rw [ex]
  have count := Nat.card_le_card_of_injective tag inj
  rw [Nat.card_sigma,Nat.card_sum] at count
  exact count

lemma large_kernel {G : Type*} [AddCommGroup G] [Finite F] (f : G →+ F)
    (h : ¬ Function.Surjective f) :
    2 * Nat.card G ≤ Nat.card F * Nat.card f.ker := by
  have ne : f.range ≠ ⊤ := fun e => h (AddMonoidHom.range_eq_top.mp e)
  have idx : 2 ≤ f.range.index := AddSubgroup.one_lt_index_of_ne_top ne
  have size : Nat.card f.range * Nat.card f.ker = Nat.card G := by
    rw [← AddSubgroup.index_ker]
    exact f.ker.index_mul_card
  calc
    _ = 2 * (Nat.card f.range * Nat.card f.ker) := by rw [size]
    _ ≤ f.range.index * (Nat.card f.range * Nat.card f.ker) := Nat.mul_le_mul_right _ idx
    _ = _ := by rw [← Nat.mul_assoc,f.range.index_mul_card]

lemma onto [Finite F] (A : AddSubgroup (F × F)) (ha : Nat.card F < Nat.card A) :
    ∃ t : F, Function.Surjective (slope A t) := by
  classical
  let := Fintype.ofFinite F
  by_contra bad
  have all : ∀ t : F, 2 * Nat.card A ≤ Nat.card F * Nat.card (slope A t).ker :=
    fun t => large_kernel (slope A t) (fun h => bad ⟨t,h⟩)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ => all t)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
    ← Finset.mul_sum] at h
  have lo := Nat.le_of_mul_le_mul_left h (Nat.card_pos (α := F))
  have hi := kernel_count A
  omega

end WGDet

theorem additive_plane_determinants {F : Type*} [Field F] [Finite F]
    (A : AddSubgroup (F × F)) (ha : Nat.card F < Nat.card A) (z : F) :
    ∃ x ∈ A, ∃ y ∈ A, x.1*y.2 - x.2*y.1 = z := by
  obtain ⟨t,ht⟩ := WGDet.onto A ha
  have ex : ∃ x : A, x ≠ 0 ∧ WGDet.slope A t x = 0 := by
    by_contra h
    have inj : Function.Injective (WGDet.slope A t) := by
      intro x y e
      by_contra ne
      exact h ⟨x-y,sub_ne_zero.mpr ne,by rw [map_sub,e,sub_self]⟩
    exact ha.not_ge (Nat.card_le_card_of_injective _ inj)
  obtain ⟨x,hx,xt⟩ := ex
  have nz := WGDet.first_ne hx xt
  have e : x.val.2 = t * x.val.1 := sub_eq_zero.mp xt
  obtain ⟨y,hy⟩ := ht (z / x.val.1)
  change y.val.2 - t * y.val.1 = z / x.val.1 at hy
  refine ⟨x.val,x.property,y.val,y.property,?_⟩
  calc
    _ = x.val.1 * (y.val.2 - t * y.val.1) := by rw [e]; ring
    _ = z := by rw [hy,mul_comm,div_mul_cancel₀ _ nz]
