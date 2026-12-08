import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.DavenportBoxPrimitiveTriangleBound
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.DavenportTrianglePrimitiveOfWeightOne
import AFTD.Kb.NumberTheory.IntegerBoxNearMaxTriangleBoundaryCorner

/-!
# primitive_signed_box_triangle_bound

Topic: elementary_number_theory   Node: 4d87dfc99ab7

Provenance: original. Related work: arXiv:2610.16562, Theorem 1 and Conjecture 1

Fix m≥2 and three integer vectors A,B,C in the square [−m,m]². If gcd(|det(B,C)|,|det(C,A)|,|det(A,B)|)=1, then the absolute value of det(B−A,C−A) is at most 4m²−q(m), where q(m) is the least prime not dividing m. No sign restriction is imposed on the minors.
-/

private def dboxSameSign (u v w : ℤ) : Prop :=
  (0 < u ∧ 0 < v ∧ 0 < w) ∨ (u < 0 ∧ v < 0 ∧ w < 0)

private theorem dboxSignPerm (u v w : ℤ) : dboxSameSign u v w ↔ dboxSameSign v w u := by
  unfold dboxSameSign
  tauto

private theorem dboxLargeCorner (M x y u v : ℤ) (hm : 2 ≤ M)
    (hx : -M ≤ x ∧ x ≤ M) (hy : -M ≤ y ∧ y ≤ M)
    (hu : -M ≤ u ∧ u ≤ M) (hv : -M ≤ v ∧ v ≤ M)
    (hxy : ¬ (M ∣ x ∧ M ∣ y)) (huv : ¬ (M ∣ u ∧ M ∣ v))
    (harea : 4*M^2-2*M < |(x+M)*(v+M)-(y+M)*(u+M)|) :
    dboxSameSign (M*x-M*y) (x*v-y*u) (M*v-M*u) := by
  have pos_case (a b c d : ℤ)
      (ha : -M ≤ a ∧ a ≤ M) (hb : -M ≤ b ∧ b ≤ M)
      (hc : -M ≤ c ∧ c ≤ M) (hd : -M ≤ d ∧ d ≤ M)
      (hab : ¬ (M ∣ a ∧ M ∣ b)) (hcd : ¬ (M ∣ c ∧ M ∣ d))
      (h : 4*M^2-2*M < (a+M)*(d+M)-(b+M)*(c+M)) :
      0 < M*a-M*b ∧ 0 < a*d-b*c ∧ 0 < M*d-M*c := by
    have hz := mul_nonneg (show 0 ≤ b+M by omega) (show 0 ≤ c+M by omega)
    have he (a d : ℤ) (ha : -M ≤ a ∧ a ≤ M) (hd : -M ≤ d ∧ d ≤ M)
        (h : 4*M^2-2*M < (a+M)*(d+M)) : a=M := by
      by_contra! e
      have h1 : a+M ≤ 2*M-1 := by omega
      have H := mul_le_mul h1 (show d+M ≤ 2*M by omega)
        (show 0 ≤ d+M by omega) (show 0 ≤ 2*M-1 by omega)
      nlinarith
    have ep : 4*M^2-2*M < (a+M)*(d+M) := by linarith
    have ea := he a d ha hd ep
    have ed := he d a hd ha (by simpa [mul_comm] using ep)
    subst a
    subst d
    have hbp : b ≠ M := fun e => hab ⟨dvd_refl _,e ▸ dvd_refl _⟩
    have hbn : b ≠ -M := fun e => hab ⟨dvd_refl _,e ▸ dvd_neg.mpr (dvd_refl _)⟩
    have hcp : c ≠ M := fun e => hcd ⟨e ▸ dvd_refl _,dvd_refl _⟩
    have hcn : c ≠ -M := fun e => hcd ⟨e ▸ dvd_neg.mpr (dvd_refl _),dvd_refl _⟩
    have hb' : |b| < M := abs_lt.mpr (by omega)
    have hc' : |c| < M := abs_lt.mpr (by omega)
    have hs : |b*c| < M*M := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb'.le (abs_nonneg _))
          (mul_lt_mul_of_pos_left hc' (by omega))
    have h1 := mul_pos (show 0 < M by omega) (show 0 < M-b by omega)
    have h2 := mul_pos (show 0 < M by omega) (show 0 < M-c by omega)
    have h3 := le_abs_self (b*c)
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  by_cases h : 0 ≤ (x+M)*(v+M)-(y+M)*(u+M)
  · rw [abs_of_nonneg h] at harea
    exact Or.inl (pos_case x y u v hx hy hu hv hxy huv harea)
  · rw [abs_of_neg (by omega : (x+M)*(v+M)-(y+M)*(u+M) < 0)] at harea
    obtain ⟨h₁,h₂,h₃⟩ := pos_case u v x y hu hv hx hy huv hxy (by nlinarith)
    exact Or.inr (by refine ⟨?_,?_,?_⟩ <;> nlinarith)

private theorem dboxCornerSign (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ × ℤ)
    (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (hcorner : |a.1|=(m:ℤ) ∧ |a.2|=(m:ℤ))
    (hprim : ∀ d : ℕ, (d:ℤ) ∣ davenport_det a b → (d:ℤ) ∣ davenport_det b c →
      (d:ℤ) ∣ davenport_det c a → d ∣ 1)
    (harea : 4*(m:ℤ)^2-2*m < |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)|) :
    dboxSameSign (davenport_det a b) (davenport_det b c) (davenport_det c a) := by
  have hd (t : ℤ) (h : |t|=(m:ℤ)) : (m:ℤ) ∣ t := by
    apply (dvd_abs _ _).mp
    rw [h]
  have hu := hd _ hcorner.1
  have hv := hd _ hcorner.2
  have left (t p : ℤ × ℤ) (h : (m:ℤ) ∣ t.1 ∧ (m:ℤ) ∣ t.2) : (m:ℤ) ∣ davenport_det t p :=
    dvd_sub (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2 _)
  have right (p t : ℤ × ℤ) (h : (m:ℤ) ∣ t.1 ∧ (m:ℤ) ∣ t.2) : (m:ℤ) ∣ davenport_det p t :=
    dvd_sub (dvd_mul_of_dvd_right h.2 _) (dvd_mul_of_dvd_right h.1 _)
  have notbc : ¬ ((m:ℤ) ∣ b.1 ∧ (m:ℤ) ∣ b.2) := by
    intro h
    have H := hprim m (left _ _ ⟨hu,hv⟩) (left _ _ h) (right _ _ ⟨hu,hv⟩)
    have := Nat.le_of_dvd (by decide : 0 < 1) H
    omega
  have notcc : ¬ ((m:ℤ) ∣ c.1 ∧ (m:ℤ) ∣ c.2) := by
    intro h
    have H := hprim m (left _ _ ⟨hu,hv⟩) (right _ _ h) (left _ _ h)
    have := Nat.le_of_dvd (by decide : 0 < 1) H
    omega
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hb hc
  have choose (t : ℤ) (h : |t|=(m:ℤ)) : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ e*t = -(m:ℤ) := by
    rcases le_or_gt 0 t with h'|h'
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonneg h'] at h; omega⟩
    · exact ⟨1,Or.inl rfl,by rw [abs_of_neg h'] at h; omega⟩
  obtain ⟨e,he,ha₁⟩ := choose _ hcorner.1
  obtain ⟨f,hf,ha₂⟩ := choose _ hcorner.2
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
    norm_num at ha₁ ha₂
  · have A1 : a.1=-(m:ℤ) := by omega
    have A2 : a.2=-(m:ℤ) := by omega
    rw [A1,A2] at harea
    have ar : 4*(m:ℤ)^2-2*m < |(b.1+(m:ℤ))*(c.2+m)-(b.2+m)*(c.1+m)| := by
      have eq : (b.1+(m:ℤ))*(c.2+m)-(b.2+m)*(c.1+m) =
          ((b.1-(-(m:ℤ)))*(c.2-(-(m:ℤ)))-(b.2-(-(m:ℤ)))*(c.1-(-(m:ℤ)))) := by ring
      simpa only [eq,abs_neg] using harea
    have H := dboxLargeCorner (m:ℤ) b.1 b.2 c.1 c.2 (by omega)
      (by constructor <;> omega) (by constructor <;> omega)
      (by constructor <;> omega) (by constructor <;> omega)
      (by simpa only [dvd_neg] using notbc) (by simpa only [dvd_neg] using notcc) ar
    dsimp [dboxSameSign,davenport_det] at H ⊢
    rw [A1,A2]
    rcases H with H|H
    · left
      obtain ⟨H1,H2,H3⟩ := H
      refine ⟨?_,?_,?_⟩ <;> nlinarith
    · right
      obtain ⟨H1,H2,H3⟩ := H
      refine ⟨?_,?_,?_⟩ <;> nlinarith
  · have A1 : a.1=-(m:ℤ) := by omega
    have A2 : a.2=(m:ℤ) := by omega
    rw [A1,A2] at harea
    have ar : 4*(m:ℤ)^2-2*m < |(b.1+(m:ℤ))*((-c.2)+m)-((-b.2)+m)*(c.1+m)| := by
      have eq : (b.1+(m:ℤ))*((-c.2)+m)-((-b.2)+m)*(c.1+m) =
          -((b.1-(-(m:ℤ)))*(c.2-((m:ℤ)))-(b.2-((m:ℤ)))*(c.1-(-(m:ℤ)))) := by ring
      simpa only [eq,abs_neg] using harea
    have H := dboxLargeCorner (m:ℤ) b.1 (-b.2) c.1 (-c.2) (by omega)
      (by constructor <;> omega) (by constructor <;> omega)
      (by constructor <;> omega) (by constructor <;> omega)
      (by simpa only [dvd_neg] using notbc) (by simpa only [dvd_neg] using notcc) ar
    dsimp [dboxSameSign,davenport_det] at H ⊢
    rw [A1,A2]
    rcases H with H|H
    · right
      obtain ⟨H1,H2,H3⟩ := H
      refine ⟨?_,?_,?_⟩ <;> nlinarith
    · left
      obtain ⟨H1,H2,H3⟩ := H
      refine ⟨?_,?_,?_⟩ <;> nlinarith
  · have A1 : a.1=(m:ℤ) := by omega
    have A2 : a.2=-(m:ℤ) := by omega
    rw [A1,A2] at harea
    have ar : 4*(m:ℤ)^2-2*m < |((-b.1)+(m:ℤ))*(c.2+m)-(b.2+m)*((-c.1)+m)| := by
      have eq : ((-b.1)+(m:ℤ))*(c.2+m)-(b.2+m)*((-c.1)+m) =
          -((b.1-((m:ℤ)))*(c.2-(-(m:ℤ)))-(b.2-(-(m:ℤ)))*(c.1-((m:ℤ)))) := by ring
      simpa only [eq,abs_neg] using harea
    have H := dboxLargeCorner (m:ℤ) (-b.1) b.2 (-c.1) c.2 (by omega)
      (by constructor <;> omega) (by constructor <;> omega)
      (by constructor <;> omega) (by constructor <;> omega)
      (by simpa only [dvd_neg] using notbc) (by simpa only [dvd_neg] using notcc) ar
    dsimp [dboxSameSign,davenport_det] at H ⊢
    rw [A1,A2]
    rcases H with H|H
    · right
      obtain ⟨H1,H2,H3⟩ := H
      refine ⟨?_,?_,?_⟩ <;> nlinarith
    · left
      obtain ⟨H1,H2,H3⟩ := H
      refine ⟨?_,?_,?_⟩ <;> nlinarith
  · have A1 : a.1=(m:ℤ) := by omega
    have A2 : a.2=(m:ℤ) := by omega
    rw [A1,A2] at harea
    have ar : 4*(m:ℤ)^2-2*m < |((-b.1)+(m:ℤ))*((-c.2)+m)-((-b.2)+m)*((-c.1)+m)| := by
      have eq : ((-b.1)+(m:ℤ))*((-c.2)+m)-((-b.2)+m)*((-c.1)+m) =
          ((b.1-((m:ℤ)))*(c.2-((m:ℤ)))-(b.2-((m:ℤ)))*(c.1-((m:ℤ)))) := by ring
      simpa only [eq,abs_neg] using harea
    have H := dboxLargeCorner (m:ℤ) (-b.1) (-b.2) (-c.1) (-c.2) (by omega)
      (by constructor <;> omega) (by constructor <;> omega)
      (by constructor <;> omega) (by constructor <;> omega)
      (by simpa only [dvd_neg] using notbc) (by simpa only [dvd_neg] using notcc) ar
    dsimp [dboxSameSign,davenport_det] at H ⊢
    rw [A1,A2]
    rcases H with H|H
    · left
      obtain ⟨H1,H2,H3⟩ := H
      refine ⟨?_,?_,?_⟩ <;> nlinarith
    · right
      obtain ⟨H1,H2,H3⟩ := H
      refine ⟨?_,?_,?_⟩ <;> nlinarith

private theorem large_primitive_box_triangle_has_strict_orientation
    (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (hprim : ∀ d : ℕ, (d:ℤ) ∣ davenport_det a b → (d:ℤ) ∣ davenport_det b c →
      (d:ℤ) ∣ davenport_det c a → d ∣ 1)
    (harea : 4*m^2-2*m < ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)).natAbs) :
    (0 < davenport_det a b ∧ 0 < davenport_det b c ∧ 0 < davenport_det c a) ∨
    (davenport_det a b < 0 ∧ davenport_det b c < 0 ∧ davenport_det c a < 0) := by
  change dboxSameSign _ _ _
  have small : 2*m ≤ 4*m^2 := by nlinarith
  have H : ((4*m^2-2*m:ℕ):ℤ) < (((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)).natAbs : ℤ) :=
    by exact_mod_cast harea
  rw [Nat.cast_sub small,Int.natCast_natAbs] at H
  push_cast at H
  obtain ⟨_,h⟩ := integer_box_near_max_triangle_boundary_corner m (by omega) a b c ha hb hc harea
  rcases h with h|h|h
  · exact dboxCornerSign m hm a b c hb hc h hprim H
  · apply (dboxSignPerm ..).mpr
    apply dboxCornerSign m hm b c a hc ha h (fun d h1 h2 h3 => hprim d h3 h1 h2)
    convert H using 2 <;> ring
  · apply (dboxSignPerm ..).mp
    apply dboxCornerSign m hm c a b ha hb h (fun d h1 h2 h3 => hprim d h2 h3 h1)
    convert H using 2 <;> ring

theorem primitive_signed_box_triangle_bound
    (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (hweight : davenport_triangle_weight a b c = 1) :
    ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)).natAbs ≤ 4*m^2-nat_least_prime_not_dvd m := by
  by_cases h : ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)).natAbs ≤ 4*m^2-2*m
  · have H := (nat_least_prime_not_dvd_spec_and_bounds m hm).2.2.1
    omega
  have s := large_primitive_box_triangle_has_strict_orientation m hm a b c ha hb hc
    (davenport_triangle_primitive_of_weight_one a b c hweight) (by omega)
  have s' : (0 < davenport_det b c ∧ 0 < davenport_det c a ∧ 0 < davenport_det a b) ∨
      (davenport_det b c < 0 ∧ davenport_det c a < 0 ∧ davenport_det a b < 0) := by tauto
  have H := davenport_box_primitive_triangle_bound m hm a b c ha hb hc s'
  change (_ / davenport_triangle_weight a b c) ≤ _ at H
  rw [hweight,Nat.div_one] at H
  have he : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) =
      davenport_det b c+davenport_det c a+davenport_det a b := by dsimp [davenport_det]; ring
  rw [he]
  exact le_trans (Int.natAbs_add_le ..) ((Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans H)
