import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_seventh_bid_response_of_no_three_cover

Topic: fair_division   Node: 63b91a7161bb

Provenance: helper lemma. OP-4106, IN-2833. Random complements in place of the fixed class in mms_quadratic_class_packing and the shadow argument of arXiv:2612.31277, Claims 3.1–3.2. Local bid responses for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/response.md and arXiv:2612.31277 §3.

Suppose that whenever three boards cover the universe, at least one allows a win moving second. A distribution p on boards containing no second-player winning subset misses each item with probability at most δ. Against any bounded integer rival bids of mean at most b per item there is an independent response with the same cap and per-item mean bound such that with probability at least 1−δ the items won, counting ties, contain a second-player winning subbundle.
-/

set_option maxHeartbeats 2600000
set_option maxRecDepth 2400
namespace MmsShadows
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {L k : ℕ}
abbrev Bid (α : Type) (L : ℕ) := α → Fin (L+1)

def take (x y : α → Fin (L+1)) : Finset α := Finset.univ.filter (fun e => y e ≤ x e)
def miss (W : Finset α → Prop) (x y : Bid α L) : ℝ :=
  if ∃ T ⊆ take x y, MmsPicking.play T W false then 0 else 1
def shadow (S : Finset α) (z : Fin k → Bid α L) (i : Fin k) (e : α) : Fin (L+1) :=
  if e ∈ S then 0 else (univ.erase i).sup fun j => z j e

lemma weight_swap {X : Type} [Fintype X] (Y : X → ℝ) (ty : ∑ y, Y y = 1)
    (F : (Fin k → X) → X → ℝ) (i : Fin k)
    (ignore : ∀ z a t, F (Function.update z i a) t = F z t) :
    (∑ z : Fin k → X, (∏ j, Y (z j)) * ∑ y, Y y * F z y) =
    ∑ z : Fin k → X, (∏ j, Y (z j)) * F z (z i) := by
  let e : (Fin k → X) × X → (Fin k → X) × X := fun z => (Function.update z.1 i z.2,z.1 i)
  have he : Function.Involutive e := by rintro ⟨z,a⟩; simp [e]
  have wt (z : Fin k → X) (a : X) : (∏ j, Y (Function.update z i a j)) * Y (z i) =
      (∏ j, Y (z j)) * Y a := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => Y (z j)) (mem_univ i)]
    have t : ∏ j ∈ univ.erase i, Y (Function.update z i a j) = ∏ j ∈ univ.erase i, Y (z j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [t, Function.update_self]; ring
  let f := fun p : (Fin k → X) × X => (∏ j, Y (p.1 j)) * Y p.2 * F p.1 p.2
  calc
    _ = ∑ p, f p := by rw [Fintype.sum_prod_type]; simp only [f,mul_sum,mul_assoc]
    _ = ∑ p, f (e p) := (Equiv.sum_comp he.toPerm f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      change (∑ y, (∏ j, Y (Function.update z i y j)) * Y (z i) *
        F (Function.update z i y) (z i)) = _
      simp only [ignore,wt]
      rw [← sum_mul,← mul_sum,ty,mul_one]

lemma cost (S : Finset α) (i : Fin k) (b : ℝ) (Y : Bid α L → ℝ)
    (hy : ∀ y, 0 ≤ Y y) (ty : ∑ y, Y y = 1)
    (cy : ∀ e : α, (∑ y, Y y * ((y e).val : ℝ)) ≤ b) (e : α) :
    (∑ z : Fin k → Bid α L, (∏ j, Y (z j)) * ((shadow S z i e).val : ℝ)) ≤
      if e ∈ S then 0 else ((k-1 : ℕ) : ℝ) * b := by
  by_cases mem : e ∈ S
  · simp [shadow,mem]
  rw [if_neg mem]
  have bound (z : Fin k → Bid α L) :
      ((shadow S z i e).val : ℝ) ≤ ∑ j ∈ univ.erase i, ((z j e).val:ℝ) := by
    unfold shadow
    rw [if_neg mem]
    by_cases h : (univ.erase i).Nonempty
    · obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup _ h (fun j => z j e)
      rw [eq]
      exact single_le_sum (f:=fun j => ((z j e).val:ℝ)) (fun _ _ => by positivity) hj
    rw [not_nonempty_iff_eq_empty.mp h,sup_empty,sum_empty]
    change ((0:ℕ):ℝ) ≤ 0
    norm_num
  calc
    _ ≤ ∑ z : Fin k → Bid α L, (∏ j, Y (z j)) * ∑ j ∈ univ.erase i, ((z j e).val:ℝ) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (bound z) (prod_nonneg fun _ _ => hy _)
    _ ≤ ∑ _j ∈ univ.erase i, b := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      exact MmsBids.resample (fun _ : Fin k => Y) (fun _ => hy) (fun _ => ty)
        j (fun z => ((z j e).val:ℝ)) b (fun z => by simpa only [Function.update_self] using cy e)
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma cover (S : Finset α) (z : Fin k → Bid α L) (i j : Fin k) (ne : i ≠ j) :
    ∀ e, e ∈ S ∨ e ∈ take (shadow S z i) (z i) ∨ e ∈ take (shadow S z j) (z j) := by
  intro e
  by_cases h : e ∈ S
  · exact .inl h
  rw [take,take,Finset.mem_filter,Finset.mem_filter]
  simp only [mem_univ,true_and,shadow,if_neg h]
  rcases le_total (z i e) (z j e) with u|u
  · exact .inr (.inl (u.trans (le_sup (f:=fun a => z a e)
      (mem_erase.mpr ⟨ne.symm,mem_univ _⟩))))
  exact .inr (.inr (u.trans (le_sup (f:=fun a => z a e)
    (mem_erase.mpr ⟨ne,mem_univ _⟩))))

lemma trials (W : Finset α → Prop) (S : Finset α)
    (bnd : ∀ U V : Finset α, (∀ e, e ∈ S ∨ e ∈ U ∨ e ∈ V) →
      MmsPicking.play U W false ∨ MmsPicking.play V W false)
    (Y : Bid α L → ℝ) (hy : ∀ y, 0 ≤ Y y) (ty : ∑ y, Y y = 1) :
    (∑ i : Fin k, ∑ z : Fin k → Bid α L, (∏ j, Y (z j)) *
      ∑ y, Y y * miss W (shadow S z i) y) ≤ 1 := by
  have alone (z : Fin k → Bid α L) : (∑ i, miss W (shadow S z i) (z i)) ≤ 1 := by
    let fail (i : Fin k) := ¬ ∃ T ⊆ take (shadow S z i) (z i), MmsPicking.play T W false
    have one : (univ.filter fail).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro i hi j hj
      by_contra ne
      rcases bnd _ _ (cover S z i j ne) with u|v
      · exact (mem_filter.mp hi).2 ⟨_,Subset.refl _,u⟩
      exact (mem_filter.mp hj).2 ⟨_,Subset.refl _,v⟩
    have t (i : Fin k) : miss W (shadow S z i) (z i) = if fail i then (1:ℝ) else 0 := by
      simp only [miss,fail,ite_not]
    simp_rw [t]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast one
  have eq (i : Fin k) := weight_swap Y ty (fun z y => miss W (shadow S z i) y) i (by
    intro z a y
    have s : shadow S (Function.update z i a) i = shadow S z i := by
      funext e
      unfold shadow
      congr 1
      exact sup_congr rfl (fun j h => by rw [Function.update_of_ne (ne_of_mem_erase h)])
    rw [s])
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ z : Fin k → Bid α L, (∏ j, Y (z j)) * 1 := by
      apply sum_le_sum
      intro z _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (alone z) (prod_nonneg fun _ _ => hy _)
    _ = 1 := by simp only [mul_one]; exact MmsBids.mass (fun _ : Fin k => Y) (fun _ => ty)

end
end MmsShadows

open Finset MmsShadows

open scoped Classical in
theorem mms_seventh_bid_response_of_no_three_cover {α : Type} [Fintype α] [DecidableEq α]
    (W : Finset α → Prop)
    (no3 : ∀ S U V : Finset α, (∀ e, e ∈ S ∨ e ∈ U ∨ e ∈ V) →
      MmsPicking.play S W false ∨ MmsPicking.play U W false ∨ MmsPicking.play V W false)
    (p : Finset α → ℝ) (hp : ∀ S, 0 ≤ p S) (total : ∑ S, p S = 1)
    (bad : ∀ S, p S ≠ 0 → ¬ ∃ T ⊆ S, MmsPicking.play T W false)
    (δ : ℝ) (hd : ∀ e, (∑ S : Finset α, if e ∈ S then 0 else p S) ≤ δ)
    (L : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (Y : (α → Fin (L+1)) → ℝ) (hy : ∀ y, 0 ≤ Y y) (ty : ∑ y, Y y = 1)
    (cy : ∀ e : α, (∑ y, Y y * ((y e).val : ℝ)) ≤ b) :
    ∃ (d : ℕ) (X : Fin d → α → Fin (L+1)) (u : Fin d → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧
      (∀ e : α, (∑ i, u i * ((X i e).val : ℝ)) ≤ b) ∧
      (∑ i, ∑ y : α → Fin (L+1), u i * Y y *
        (if ∃ T ⊆ Finset.univ.filter (fun e => y e ≤ X i e), MmsPicking.play T W false
          then (0 : ℝ) else 1)) ≤ δ := by
  classical
  have pos : 0 < δ := by
    obtain ⟨S,_,hs⟩ := exists_ne_zero_of_sum_ne_zero (s:=univ) (f:=p) (by rw [total]; norm_num)
    have t : ¬ univ ⊆ S := by
      intro u
      have lose : ¬ MmsPicking.play S W false := fun h => bad S hs ⟨_,Finset.Subset.refl _,h⟩
      exact (no3 S S S (fun x => .inl (u (mem_univ x)))).elim lose (fun k => k.elim lose lose)
    obtain ⟨e,_,ne⟩ := not_subset.mp t
    have le : (if e ∈ S then 0 else p S) ≤ δ :=
      (single_le_sum (s:=univ) (f:=fun T => if e ∈ T then 0 else p T)
        (fun T _ => by split <;> first | exact hp T | exact le_rfl) (mem_univ S)).trans (hd e)
    rw [if_neg ne] at le
    exact lt_of_lt_of_le (lt_of_le_of_ne (hp S) (Ne.symm hs)) le
  let k : ℕ := ⌊δ⁻¹⌋₊ + 1
  have lo : ((k-1 : ℕ):ℝ) * δ ≤ 1 := by
    rw [← le_div_iff₀ pos,one_div]
    simpa only [k,Nat.add_sub_cancel] using Nat.floor_le (inv_nonneg.mpr pos.le)
  have hi : 1 ≤ (k:ℝ)*δ := by
    rw [← div_le_iff₀ pos,one_div]
    simpa only [k,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (δ⁻¹)).le
  let D := Fin k → Bid α L
  let q (z : D) := ∏ j, Y (z j)
  have q0 (z : D) : 0 ≤ q z := prod_nonneg fun _ _ => hy _
  have q1 : ∑ z, q z = 1 := MmsBids.mass (fun _ : Fin k => Y) (fun _ => ty)
  let f (i : Fin k) (S : Finset α) :=
    ∑ z : D, q z * ∑ y, Y y * miss W (shadow S z i) y
  have sum : (∑ i, ∑ S, p S * f i S) ≤ 1 := by
    rw [sum_comm,←total]
    apply sum_le_sum
    intro S _
    rw [← mul_sum]
    by_cases t : p S = 0
    · simp [t]
    have lose : ¬ MmsPicking.play S W false := fun h => bad S t ⟨_,Finset.Subset.refl _,h⟩
    exact mul_le_of_le_one_right (hp S) (trials W S
      (fun U V h => (no3 S U V h).resolve_left lose) Y hy ty)
  have found : ∃ i, (∑ S, p S * f i S) ≤ δ := by
    by_contra! h
    have : Nonempty (Fin k) := ⟨⟨0,by unfold k; omega⟩⟩
    have t : (∑ _i : Fin k, δ) < ∑ i, ∑ S, p S * f i S :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    exact (not_lt_of_ge (sum.trans hi)) t
  obtain ⟨i,fi⟩ := found
  let H := Finset α × D
  let g := (Fintype.equivFin H).symm
  let u (a : H) := p a.1 * q a.2
  let x (a : H) := shadow a.1 a.2 i
  refine ⟨_,fun j => x (g j),fun j => u (g j),fun j => mul_nonneg (hp _) (q0 _),?_,?_,?_⟩
  · rw [Equiv.sum_comp g u,Fintype.sum_prod_type]
    simp only [u,← mul_sum,q1,mul_one,total]
  · intro e
    rw [Equiv.sum_comp g (fun a => u a * ((x a e).val:ℝ)),Fintype.sum_prod_type]
    simp only [u,x,mul_assoc,← mul_sum]
    let r := ((k-1:ℕ):ℝ)
    calc
      _ ≤ ∑ S : Finset α, (if e ∈ S then 0 else p S) * (r*b) := by
        apply sum_le_sum
        intro S _
        have c := mul_le_mul_of_nonneg_left (cost S i b Y hy ty cy e) (hp S)
        by_cases h : e ∈ S <;> simpa only [r,q,h,if_true,if_false,mul_zero,zero_mul] using c
      _ ≤ b := by
        rw [← sum_mul,← mul_assoc,mul_comm _ r]
        have t : r * (∑ S : Finset α, if e ∈ S then 0 else p S) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (hd e) (by unfold r; positivity)).trans lo
        exact mul_le_of_le_one_left hb t
  have final_bound : (∑ j, ∑ y, u (g j) * Y y * miss W (x (g j)) y) ≤ δ := by
    rw [Equiv.sum_comp g (fun a => ∑ y, u a * Y y * miss W (x a) y),Fintype.sum_prod_type]
    simpa only [u,x,f,mul_assoc,← mul_sum] using fi
  apply le_of_eq_of_le _ final_bound
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  refine congrArg (fun t : ℝ => u (g j) * Y y * t) ?_
  have eq : Finset.univ.filter (fun e => y e ≤ x (g j) e) = MmsShadows.take (x (g j)) y := by
    ext e
    unfold MmsShadows.take
    rw [Finset.mem_filter]
  unfold miss
  simp only [eq]
