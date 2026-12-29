import AFTD.Prelude
import AFTD.Kb.Tcs.WengerCoarseTour
import AFTD.Kb.Tcs.AdditivePlaneDeterminants

/-!
# binomial_large_projection_fibres

Topic: graphs   Node: 4af1170fa9c5

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1 and the regular action in Section 3. Auxiliary to the short row construction over nonprime fields.

Consider words of length n+1 over a finite field of characteristic p≥3, with 1≤n<p and n+1 bounded by field size. A set containing zero and closed under the binomial group operation is a union of whole fibres of the corrected two-coordinate projection if its image has more than q elements.
-/

namespace WGCoarse

lemma leading_sum {F : Type*} [Field F] {n : ℕ} (t : F) (x : Fin (n+1) → F)
    (j : Fin (n+1)) :
    (shear n t x - x) j = ∑ k ∈ Finset.range j.val,
      x (Fin.ofNat (n+1) k) * t ^ (j.val-k) * (j.val.choose k : F) := by
  have diag : Fin.ofNat (n+1) j.val = j := by
    apply Fin.ext
    simp only [Fin.ofNat,Nat.mod_eq_of_lt j.isLt]
  change (∑ k ∈ Finset.range (j.val+1),
    x (Fin.ofNat (n+1) k) * t ^ (j.val-k) * (j.val.choose k : F)) - x j = _
  rw [Finset.sum_range_succ,diag]
  simp

lemma leading {F : Type*} [Field F] {n : ℕ} (t : F) (x : Fin (n+1) → F)
    (i : ℕ) (hi : i < n) (hx : ∀ j : Fin (n+1), j.val < i → x j=0) :
    (∀ j : Fin (n+1), j.val < i+1 → (shear n t x - x) j=0) ∧
      (shear n t x - x) ⟨i+1, by omega⟩ =
        ((i+1 : ℕ) : F) * t * x ⟨i,by omega⟩ := by
  have lower (m l : ℕ) (hl : l ≤ i) :
      (∑ k ∈ Finset.range l,
        x (Fin.ofNat (n+1) k) * t ^ (m-k) * (m.choose k : F)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have lt := lt_of_lt_of_le (Finset.mem_range.mp hk) hl
    have h : (Fin.ofNat (n+1) k).val < i := by
      simpa only [Fin.ofNat,Nat.mod_eq_of_lt (show k < n+1 by omega)] using lt
    rw [hx _ h,zero_mul,zero_mul]
  constructor
  · intro j hj
    rw [leading_sum]
    exact lower _ _ (by omega)
  · have hidx : Fin.ofNat (n+1) i = ⟨i,by omega⟩ := by
      apply Fin.ext
      simp only [Fin.ofNat,Nat.mod_eq_of_lt (show i < n+1 by omega)]
    rw [leading_sum]
    change (∑ k ∈ Finset.range (i+1),
      x (Fin.ofNat (n+1) k) * t ^ (i+1-k) * ((i+1).choose k : F)) = _
    rw [Finset.sum_range_succ,lower (i+1) i le_rfl,zero_add,hidx,
      show i+1-i=1 by omega,pow_one,Nat.choose_succ_self_right]
    ring

lemma shear_second {F : Type*} [Field F] {n : ℕ} (t : F) (x : Fin (n+1) → F)
    (hn : 2 ≤ n) :
    shear n t x ⟨2,by omega⟩ =
      x ⟨2,by omega⟩ + 2*t*x ⟨1,by omega⟩ + t^2*x 0 := by
  have hz : Fin.ofNat (n+1) 0 = 0 := by
    apply Fin.ext
    simp [Fin.ofNat]
  have ho : Fin.ofNat (n+1) 1 = ⟨1,by omega⟩ := by
    apply Fin.ext
    simp only [Fin.ofNat,Nat.mod_eq_of_lt (show 1 < n+1 by omega)]
  have he := leading_sum t x ⟨2,by omega⟩
  change shear n t x ⟨2,by omega⟩ - x ⟨2,by omega⟩ =
    ∑ k ∈ Finset.range 2,
      x (Fin.ofNat (n+1) k) * t ^ (2-k) * (Nat.choose 2 k : F) at he
  rw [Finset.sum_range_succ _ 1,Finset.sum_range_one,hz,ho] at he
  rw [sub_eq_iff_eq_add.mp he]
  norm_num [Nat.choose]
  ring

end WGCoarse

namespace WGCoarse
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

def plane (hn : 1 ≤ n) (x : Fin (n+1) → F) : F × F :=
  (x 0,2 * x ⟨1,by omega⟩ - x 0 ^ 2)

omit [Fintype F] in
lemma act_plane (hn : 1 ≤ n) (x y : Fin (n+1) → F) :
    plane hn (act x y) = plane hn x + plane hn y := by
  have e := leading (x 0) y 0 hn (by intro j h; omega)
  have h : shear n (x 0) y ⟨1,by omega⟩ - y ⟨1,by omega⟩ = x 0 * y 0 := by
    simpa using e.2
  apply Prod.ext
  · exact level x y
  · simp only [plane,level,Prod.snd_add]
    rw [act,Pi.add_apply]
    linear_combination 2 * h

variable {H : Set (Fin (n+1) → F)}
lemma right_preimage (closed : ∀ x ∈ H, ∀ y ∈ H, act x y ∈ H)
    (x : Fin (n+1) → F) (hx : x ∈ H) (y : Fin (n+1) → F) (hy : y ∈ H) :
    ∃ z ∈ H, act z y=x := by
  let g (u : H) : H := ⟨act u.val y,closed _ u.property _ hy⟩
  have inj : Function.Injective g := by
    intro u v e
    have h : act u.val y = act v.val y := congrArg Subtype.val e
    have s := congrFun h 0
    rw [level,level] at s
    rw [act,act,add_right_cancel s] at h
    exact Subtype.ext (add_right_cancel h)
  obtain ⟨z,h⟩ := Finite.injective_iff_surjective.mp inj ⟨x,hx⟩
  exact ⟨z,z.property,congrArg Subtype.val h⟩

noncomputable def imagePlane (hn : 1 ≤ n) (H : Set (Fin (n+1) → F)) (zero : 0 ∈ H)
    (closed : ∀ x ∈ H, ∀ y ∈ H, act x y ∈ H) : AddSubgroup (F × F) where
  carrier := plane hn '' H
  zero_mem' := ⟨0,zero,by simp [plane]⟩
  add_mem' := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨act x y,closed _ hx _ hy,act_plane hn x y⟩
  neg_mem' := by
    rintro a ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := right_preimage closed 0 zero x hx
    exact ⟨z,hz,eq_neg_of_add_eq_zero_left (by rw [← act_plane,he]; simp [plane])⟩

lemma swap_diff (hf : n+1 ≤ Fintype.card F) (closed : ∀ x ∈ H, ∀ y ∈ H, act x y ∈ H)
    {x y : Fin (n+1) → F} (hx : x ∈ H) (hy : y ∈ H) : act x y - act y x ∈ H := by
  obtain ⟨z,hz,e⟩ := right_preimage closed _ (closed _ hx _ hy) _ (closed _ hy _ hx)
  have s := congrFun e 0
  rw [level,level,level,add_comm (y 0)] at s
  have h0 : z 0=0 := add_right_cancel (s.trans (zero_add _).symm)
  change z + shear n (z 0) (act y x) = _ at e
  rw [h0,shear_id hf] at e
  rwa [← e,add_sub_cancel_right]

lemma second_all (hn : 1 ≤ n) (h2 : 2 ≤ n) (hf : n+1 ≤ Fintype.card F)
    (zero : 0 ∈ H) (closed : ∀ x ∈ H, ∀ y ∈ H, act x y ∈ H)
    (many : Nat.card F < Nat.card (plane hn '' H)) (c : F) :
    ∃ z ∈ H, (∀ j : Fin (n+1), j.val < 2 → z j=0) ∧ z ⟨2,by omega⟩=c := by
  obtain ⟨a,⟨x,hx,rfl⟩,b,⟨y,hy,rfl⟩,e⟩ :=
    additive_plane_determinants (imagePlane hn H zero closed) many c
  refine ⟨act x y - act y x,swap_diff hf closed hx hy,?_,?_⟩
  · intro j hj
    obtain rfl|rfl : j=0 ∨ j=⟨1,Nat.lt_succ_of_le hn⟩ := by
      rcases show j.val = 0 ∨ j.val = 1 by omega with h|h
      · exact .inl (Fin.ext h)
      · exact .inr (Fin.ext h)
    · rw [Pi.sub_apply,level,level,add_comm,sub_self]
    · have sx := (leading (x 0) y 0 hn (by intro i h; omega)).2
      have sy := (leading (y 0) x 0 hn (by intro i h; omega)).2
      simp only [Pi.sub_apply,Nat.cast_one,zero_add,one_mul] at sx sy
      change _ = x 0 * y 0 at sx
      change _ = y 0 * x 0 at sy
      simp only [act,Pi.sub_apply,Pi.add_apply]
      linear_combination sx - sy
  · rw [← e]
    simp only [plane,act,Pi.sub_apply,Pi.add_apply,shear_second _ _ h2]
    ring

end WGCoarse

open WGCoarse in
theorem binomial_large_projection_fibres {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [CharP F p] (hp : 3 ≤ p) (n : ℕ) (hn : 1 ≤ n) (hnp : n < p)
    (hf : n+1 ≤ Fintype.card F) (H : Set (Fin (n+1) → F))
    (zero : 0 ∈ H) (closed : ∀ x ∈ H, ∀ y ∈ H, act x y ∈ H)
    (many : Nat.card F < Nat.card (plane hn '' H)) :
    ∀ x ∈ H, ∀ y, plane hn y=plane hn x → y ∈ H := by
  have nz (k : ℕ) (hk : 0 < k) (lt : k < p) : (k:F) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt hk lt
  have two : (2:F) ≠ 0 := by simpa using nz 2 (by omega) (by omega)
  obtain ⟨g,hg,ng⟩ : ∃ g ∈ H, g 0 ≠ 0 := by
    by_contra! no
    obtain ⟨a,⟨x,hx,rfl⟩,b,⟨y,hy,rfl⟩,e⟩ :=
      additive_plane_determinants (imagePlane hn H zero closed) many 1
    simp [plane,no _ hx,no _ hy] at e
  have all (i : ℕ) (hi : 2 ≤ i) (lt : i ≤ n) (c : F) :
      ∃ z ∈ H, (∀ j : Fin (n+1), j.val < i → z j=0) ∧ z ⟨i,by omega⟩=c := by
    induction i,hi using Nat.le_induction generalizing c with
    | base => exact second_all hn lt hf zero closed many c
    | succ i hi ih =>
      have ne : ((i+1:ℕ):F) * g 0 ≠ 0 := mul_ne_zero (nz _ (by omega) (by omega)) ng
      obtain ⟨u,hu,lw,val⟩ := ih (by omega) (c / (((i+1:ℕ):F) * g 0))
      have h := swap_diff hf closed hg hu
      have h0 : u 0=0 := lw 0 (by simp; omega)
      rw [act,act,h0,shear_id hf,add_comm u,add_sub_add_left_eq_sub] at h
      obtain ⟨l,e⟩ := leading (g 0) u i lt lw
      exact ⟨_,h,l,by rw [e,val,mul_div_cancel₀ _ ne]⟩
  intro x hx y he
  have fit (i : ℕ) (hi : i ≤ n+1) (hi2 : 2 ≤ i) :
      ∃ z ∈ H, ∀ j : Fin (n+1), j.val < i → z j=y j := by
    induction i,hi2 using Nat.le_induction with
    | base =>
      have h0 : y 0=x 0 := congrArg Prod.fst he
      have h1 : 2*y ⟨1,by omega⟩ - y 0^2=2*x ⟨1,by omega⟩ - x 0^2 := congrArg Prod.snd he
      rw [h0] at h1
      refine ⟨x,hx,?_⟩
      intro j hj
      rcases show j.val=0 ∨ j.val=1 by omega with h|h
      · rw [show j=0 from Fin.ext h,h0]
      · rw [show j=⟨1,by omega⟩ from Fin.ext h,mul_left_cancel₀ two (sub_left_inj.mp h1)]
    | succ i li ih =>
      obtain ⟨z,hz,agree⟩ := ih (by omega)
      obtain ⟨u,hu,lw,val⟩ := all i li (by omega) (y ⟨i,by omega⟩-z ⟨i,by omega⟩)
      refine ⟨act u z,closed _ hu _ hz,?_⟩
      intro j hj
      rw [act,lw 0 (by simp; omega),shear_id hf,Pi.add_apply]
      by_cases h : j.val < i
      · rw [lw _ h,zero_add,agree j h]
      rw [show j=⟨i,by omega⟩ from Fin.ext (by simp; omega),val,sub_add_cancel]
  obtain ⟨z,hz,eq⟩ := fit (n+1) le_rfl (by omega)
  exact (show z=y by funext j; exact eq j j.isLt) ▸ hz
