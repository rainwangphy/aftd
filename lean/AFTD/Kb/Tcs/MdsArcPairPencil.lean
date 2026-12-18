import AFTD.Prelude

/-!
# mds_arc_pair_pencil

Topic: information   Node: 6e2433302cba

Provenance: helper lemma. arXiv:2611.30048 Conjecture 2 (OP-2246)

Let T be a subset of a finite field F with 2 nonzero in F and 2|T| at least |F|+4. If a,b,c in F satisfy c-(x+y)b+xy a nonzero at every distinct pair x,y of T, then ac=b².
-/

open Finset

theorem mds_arc_pair_pencil
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (T : Finset F) (hT : Fintype.card F + 4 ≤ 2*T.card)
    (a b c : F)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c - (x+y)*b + x*y*a ≠ 0) :
    a*c = b*b := by
  by_contra hne
  let S := T.erase (b/a)
  let f := fun x => (b*x-c)/(a*x-b)
  have hd (x : F) (hx : x ∈ S) : a*x-b ≠ 0 := by
    intro hz
    by_cases ha : a = 0
    · have hb : b = 0 := by simpa [ha] using hz
      exact hne (by simp [ha,hb])
    exact (mem_erase.mp hx).1 ((eq_div_iff ha).mpr (by rw [mul_comm]; exact sub_eq_zero.mp hz))
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have he := (div_eq_div_iff (hd x hx) (hd y hy)).mp hxy
    suffices (a*c-b*b)*(x-y) = 0 from sub_eq_zero.mp
      ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne))
    linear_combination he
  let U := T ∩ S.image f
  have hU : 2 < U.card := by
    have hc := card_union_add_card_inter T (S.image f)
    have hl := card_le_univ (T ∪ S.image f)
    rw [card_image_of_injOn hinj] at hc
    have hs : T.card ≤ S.card + 1 := by
      unfold S
      by_cases ht : b/a ∈ T
      · rw [card_erase_of_mem ht]; omega
      · rw [erase_eq_of_notMem ht]; omega
    unfold U
    omega
  have fix (y : F) (hy : y ∈ U) : c - (y+y)*b + y*y*a = 0 := by
    obtain ⟨hyT,hyi⟩ := mem_inter.mp hy
    obtain ⟨x,hx,hxy⟩ := mem_image.mp hyi
    have he : c - (x+y)*b + x*y*a = 0 := by
      have hf := (div_eq_iff (hd x hx)).mp hxy
      linear_combination -hf
    have : x = y := by
      by_contra hne'
      exact h x (mem_erase.mp hx).2 y hyT hne' he
    rwa [this] at he
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hU
  have pair (r : F) (hr : r ∈ U) (hne' : x ≠ r) : (x+r)*a = 2*b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne')
    linear_combination fix x hx - fix r hr
  have ha : a = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hyz)
    linear_combination pair y hy hxy - pair z hz hxz
  have hb : b = 0 := by
    have h0 := pair y hy hxy
    rw [ha, mul_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left h2
  exact hne (by simp [ha,hb])
