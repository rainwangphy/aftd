import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3HyperplaneMomentBound

/-!
# f3_maximal_chart

Topic: combinatorics   Node: a803c2f9d93f

Provenance: helper lemma. OP-4931, first campaign. Follow-up to arXiv:2612.49715, Section 6 and the full dimension result for OP-4857. See the technique note 2027-01-01-op-4857-2 and experiment 102595.

Select a largest intersection of a ternary set S in dimension n+1 with a hyperplane over all directions. Project that level and the two parallel ones together to dimension n. The ordered count retains the exact mixed term, the first level meets the moment inequality and every triple of parallel projected levels with indices summing to zero meets the maximality bound.
-/

set_option maxHeartbeats 1200000
open TriF Finset
namespace TriChart
variable {n : ℕ}

def proj (j : Fin (n+1)) (x : V (n+1)) : V n := fun k => x (j.succAbove k)

lemma recover {j : Fin (n+1)} {v : V (n+1)} (hj : v j ≠ 0)
    (x : V (n+1)) (hx : dot v x = 0) (he : proj j x = 0) : x = 0 := by
  have hk : ∀ k : Fin n, x (j.succAbove k) = 0 := fun k => congrFun he k
  unfold dot at hx
  rw [Fin.sum_univ_succAbove _ j] at hx
  simp only [hk, mul_zero, sum_const_zero, add_zero] at hx
  exact funext ((Fin.forall_iff_succAbove j).mpr ⟨(mul_eq_zero.mp hx).resolve_left hj,hk⟩)

lemma inj {j : Fin (n+1)} {v : V (n+1)} (hj : v j ≠ 0)
    (S : Finset (V (n+1))) (i : ZMod 3) : Set.InjOn (proj j) (fiber S v i) := by
  intro x hx y hy he
  have dx : dot v x = i := (mem_filter.mp hx).2
  have dy : dot v y = i := (mem_filter.mp hy).2
  apply sub_eq_zero.mp
  apply recover hj
  · have h : dot v (x-y) = dot v x - dot v y := by
      simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [h,dx,dy,sub_self]
  · change proj j x - proj j y = 0
    exact sub_eq_zero.mpr he

lemma triples {j : Fin (n+1)} {v : V (n+1)} (hj : v j ≠ 0)
    {i a b : ZMod 3} (h : i+a+b=0) (A B C : Finset (V (n+1))) {S : Finset (V (n+1))}
    (ha : A ⊆ fiber S v i) (hb : B ⊆ fiber S v a) (hc : C ⊆ fiber S v b) :
    tr (A.image (proj j)) (B.image (proj j)) (C.image (proj j)) = tr A B C := by
  apply tr_image ((inj hj S i).mono (coe_subset.mpr ha)) ((inj hj S a).mono (coe_subset.mpr hb))
    ((inj hj S b).mono (coe_subset.mpr hc))
  intro x hx y hy z hz
  have dx : dot v x = i := (mem_filter.mp (ha hx)).2
  have dy : dot v y = a := (mem_filter.mp (hb hy)).2
  have dz : dot v z = b := (mem_filter.mp (hc hz)).2
  change proj j (x+y+z) = 0 ↔ _
  constructor
  · exact recover hj _ (by rw [dot_add, dot_add, dx, dy, dz, h])
  · intro e
    rw [e]
    rfl

lemma wt_proj {j : Fin (n+1)} {v : V (n+1)} (hj : v j ≠ 0)
    (S : Finset (V (n+1))) (i : ZMod 3) :
    wt ((fiber S v i).image (proj j)) = wt (fiber S v i) :=
  triples hj (zz3 i) _ _ _ (S := S) (Subset.refl _) (Subset.refl _) (Subset.refl _)

lemma split (S : Finset (V n)) (v : V n) {i a b : ZMod 3}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) (all : ∀ z, z = i ∨ z = a ∨ z = b) :
    S.card = (fiber S v i).card + (fiber S v a).card + (fiber S v b).card ∧
    wt S = wt (fiber S v i) + wt (fiber S v a) + wt (fiber S v b) +
      6 * tr (fiber S v i) (fiber S v a) (fiber S v b) := by
  have hf (u) : ∀ x ∈ fiber S v u, dot v x = u := fun _ hx => (mem_filter.mp hx).2
  have h := levels (dot_add v) (hf i) (hf a) (hf b) hia hib hab
  have hu : fiber S v i ∪ fiber S v a ∪ fiber S v b = S := by
    ext x
    simp only [fiber,mem_union,mem_filter]
    specialize all (dot v x)
    tauto
  rw [hu] at h
  exact h

-- A common linear form on the projected slices lifts to an ambient form.
def tilted (j : Fin (n+1)) (u : V n) (v : V (n+1)) (r : ZMod 3) : V (n+1) :=
  fun k => j.insertNth (α := fun _ => ZMod 3) 0 u k + r * v k

lemma tilted_ne {j : Fin (n+1)} {v : V (n+1)} (hj : v j ≠ 0)
    {u : V n} (hu : u ≠ 0) (r : ZMod 3) : tilted j u v r ≠ 0 := by
  intro h
  have hr : r * v j = 0 := by
    simpa only [tilted, Fin.insertNth_apply_same, zero_add, Pi.zero_apply] using congrFun h j
  have h0 := (mul_eq_zero.mp hr).resolve_right hj
  apply hu
  funext k
  simpa only [tilted, Fin.insertNth_apply_succAbove, h0, zero_mul, add_zero, Pi.zero_apply]
    using congrFun h (j.succAbove k)

lemma tilted_dot (j : Fin (n+1)) (u : V n) (v : V (n+1)) (r : ZMod 3)
    (x : V (n+1)) : dot (tilted j u v r) x = dot u (proj j x) + r * dot v x := by
  simp only [dot, tilted, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_mul, zero_add, proj]

lemma lifted_le (S : Finset (V (n+1))) (j : Fin (n+1)) (u : V n) (v : V (n+1))
    (r : ZMod 3) (i l L : ZMod 3) (he : l + r*i = L) :
    (fiber ((fiber S v i).image (proj j)) u l).card ≤
      (fiber (fiber S (tilted j u v r) L) v i).card := by
  unfold fiber
  rw [filter_image]
  apply card_image_le.trans
  apply card_le_card
  intro x hx
  obtain ⟨hx',hl⟩ := mem_filter.mp hx
  obtain ⟨hxS,hi⟩ := mem_filter.mp hx'
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hxS,?_⟩,hi⟩
  rw [tilted_dot,hi,hl,he]

lemma align {i a b l s t : ZMod 3} (hia : i ≠ a) (hi : i+a+b=0) (hl : l+s+t=0) :
    ∃ r L : ZMod 3, l+r*i = L ∧ s+r*a = L ∧ t+r*b = L := by
  let r := (s-l)/(i-a)
  have h : r*(i-a) = s-l := div_mul_cancel₀ _ (sub_ne_zero.mpr hia)
  have hs : s+r*a = l+r*i := by linear_combination -h
  have hsum : (l+r*i)+(s+r*a)+(t+r*b) = 0 := by linear_combination hl + r*hi
  rw [hs] at hsum
  exact ⟨r,_,rfl,hs,add_left_cancel (hsum.trans (zz3 _).symm)⟩

lemma maximum (S : Finset (V (n+1))) :
    ∃ (v : V (n+1)) (i : ZMod 3), v ≠ 0 ∧
      ∀ w : V (n+1), w ≠ 0 → ∀ j, (fiber S w j).card ≤ (fiber S v i).card := by
  obtain ⟨v₀,i₀,hv₀,-⟩ := large_fiber S
  let D := (univ : Finset (V (n+1))).erase 0
  have ne : D.Nonempty := ⟨v₀,mem_erase.mpr ⟨hv₀,mem_univ _⟩⟩
  obtain ⟨⟨v,i⟩,hvi,hmax⟩ := Finset.exists_max_image
    (D ×ˢ (univ : Finset (ZMod 3))) (fun p => (fiber S p.1 p.2).card)
    (ne.product univ_nonempty)
  refine ⟨v,i,(mem_erase.mp (mem_product.mp hvi).1).1,fun w hw j => ?_⟩
  exact hmax (w,j) (mem_product.mpr ⟨mem_erase.mpr ⟨hw,mem_univ _⟩,mem_univ _⟩)

end TriChart

open TriChart

theorem f3_maximal_chart {n : ℕ} (S : Finset (V (n+1))) :
    ∃ (v : V (n+1)) (i : ZMod 3) (A B C : Finset (V n)),
      v ≠ 0 ∧ A.card = (fiber S v i).card ∧ S.card = A.card + B.card + C.card ∧
      wt S = wt A + wt B + wt C + 6*tr A B C ∧
      2 * 3^(n+1) * wt S + 3^(n+1) * S.card^2 ≤
        3 * A.card * S.card * (3^(n+1) - S.card) + 3*S.card^3 ∧
      ∀ u : V n, u ≠ 0 → ∀ l s t : ZMod 3, l + s + t = 0 →
        (fiber A u l).card + (fiber B u s).card + (fiber C u t).card ≤ A.card := by
  obtain ⟨v,i,hv,hm⟩ := TriChart.maximum S
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! H
    exact hv (funext H)
  obtain ⟨a,b,hia,hib,hab,hi,hall⟩ : ∃ a b : ZMod 3, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧
      i+a+b=0 ∧ ∀ z, z = i ∨ z = a ∨ z = b := by
    have h : ∀ i : ZMod 3, ∃ a b : ZMod 3, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧
        i+a+b=0 ∧ ∀ z, z = i ∨ z = a ∨ z = b := by decide
    exact h i
  let P := fun l => (fiber S v l).image (proj j)
  have c (l) : (P l).card = (fiber S v l).card := card_image_of_injOn (inj hj S l)
  have w (l) : wt (P l) = wt (fiber S v l) := wt_proj hj S l
  have t : tr (P i) (P a) (P b) = tr (fiber S v i) (fiber S v a) (fiber S v b) :=
    triples hj hi _ _ _ (S := S) (Subset.refl _) (Subset.refl _) (Subset.refl _)
  obtain ⟨size,weight⟩ := TriChart.split S v hia hib hab hall
  refine ⟨v,i,P i,P a,P b,hv,c i,?_,?_,?_,?_⟩
  · rw [c,c,c,size]
  · rw [w,w,w,t,weight]
  · obtain ⟨u,l,hu,mom⟩ := large_fiber S
    rw [c]
    exact mom.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (hm u hu l)))) _)
  · intro u hu l s t' h
    obtain ⟨r,L,el,es,et⟩ := align hia hi h
    have cap := hm _ (tilted_ne hj hu r) L
    have sum := (TriChart.split (fiber S (tilted j u v r) L) v hia hib hab hall).1
    rw [c]
    refine le_trans ?_ (sum.symm.le.trans cap)
    exact Nat.add_le_add (Nat.add_le_add (lifted_le S j u v r i l L el)
      (lifted_le S j u v r a s L es)) (lifted_le S j u v r b t' L et)
