import AFTD.Prelude

/-!
# half_bundle_price_sparse_transport

Topic: fair_division   Node: c5a2cdedaf58

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For a nonnegative real transport matrix on two finite sets and arbitrary real edge prices there is another nonnegative matrix with unchanged row and column sums, at least as much revenue, and acyclic support. That is, every nonempty subset of the positive entries has a member alone in its row or column within that subset.
-/

noncomputable section
namespace HalfFlow
open Finset
set_option maxHeartbeats 1600000
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

def rigid (y : I → G → ℝ) : Prop :=
  ∀ z : I → G → ℝ, (∀ i j, z i j ≠ 0 → 0 < y i j) → (∀ i, ∑ j, z i j = 0) →
    (∀ j, ∑ i, z i j = 0) → ∀ i j, z i j = 0

lemma die {y z : I → G → ℝ} (h : ∀ i j, 0 ≤ y i j)
    (hs : ∀ i j, z i j ≠ 0 → 0 < y i j) (hr : ∀ i, ∑ j, z i j = 0)
    (hz : ∃ i j, z i j ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i j, 0 ≤ y i j - t*z i j) ∧
      ∃ i j, 0 < y i j ∧ y i j - t*z i j = 0 := by
  let E := (univ : Finset (I × G)).filter fun e => 0 < z e.1 e.2
  have hn : E.Nonempty := by
    obtain ⟨i,j,hij⟩ := hz
    by_contra he
    have hneg (k) : z i k ≤ 0 := le_of_not_gt fun h' => he
      ⟨(i,k),mem_filter.mpr ⟨mem_univ _,h'⟩⟩
    have hlt : ∑ k, z i k < 0 := by
      simpa using (sum_lt_sum (s:=univ) (f:=z i) (g:=fun _ => (0:ℝ))
        (fun k _ => hneg k) ⟨j,mem_univ _,lt_of_le_of_ne (hneg j) hij⟩)
    exact hlt.ne (hr i)
  obtain ⟨⟨i,j⟩,hij,hmin⟩ := exists_min_image E (fun e => y e.1 e.2 / z e.1 e.2) hn
  have h0 : 0 < z i j := (mem_filter.mp hij).2
  have ht := div_pos (hs i j h0.ne') h0
  refine ⟨_,ht,fun k l => sub_nonneg.mpr ?_,i,j,hs i j h0.ne',?_⟩
  · rcases lt_or_ge 0 (z k l) with hp|hp
    · exact (le_div_iff₀ hp).mp (hmin (k,l) (mem_filter.mpr ⟨mem_univ _,hp⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le hp).trans (h k l)
  rw [div_mul_cancel₀ _ h0.ne',sub_self]

def value (f y : I → G → ℝ) := ∑ i, ∑ j, y i j * f i j
def support (y : I → G → ℝ) :=
  (univ : Finset (I × G)).filter fun e => 0 < y e.1 e.2

lemma reduce (f x : I → G → ℝ) (hx : ∀ i j, 0 ≤ x i j) :
    ∃ y : I → G → ℝ, (∀ i j, 0 ≤ y i j) ∧ (∀ i, ∑ j, y i j = ∑ j, x i j) ∧
      (∀ j, ∑ i, y i j = ∑ i, x i j) ∧ value f x ≤ value f y ∧ rigid y := by
  classical
  let P (k : ℕ) := ∃ y : I → G → ℝ, (∀ i j, 0 ≤ y i j) ∧
    (∀ i, ∑ j, y i j = ∑ j, x i j) ∧ (∀ j, ∑ i, y i j = ∑ i, x i j) ∧
    value f x ≤ value f y ∧ (support y).card = k
  have hP : ∃ k, P k := ⟨_,x,hx,fun _ => rfl,fun _ => rfl,le_rfl,rfl⟩
  obtain ⟨y,hy,hr,hc,hf,hs⟩ := Nat.find_spec hP
  refine ⟨y,hy,hr,hc,hf,?_⟩
  have rigid' (z : I → G → ℝ) (hz : ∀ i j, z i j ≠ 0 → 0 < y i j)
      (hzr : ∀ i, ∑ j, z i j = 0) (hzc : ∀ j, ∑ i, z i j = 0)
      (hzf : value f z ≤ 0) : ∀ i j, z i j = 0 := by
    by_contra! hn
    obtain ⟨t,ht,hw,i,j,hij,he⟩ := die hy hz hzr hn
    let w k l := y k l - t*z k l
    have hlt : support w ⊂ support y := by
      constructor
      · intro e he'
        have he' := (mem_filter.mp he').2
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_cases hh : z e.1 e.2 = 0
        · simpa [w,hh] using he'
        exact hz _ _ hh
      intro h
      have h' : 0 < y i j - t*z i j := (mem_filter.mp
        (h (show (i,j) ∈ support y from mem_filter.mpr ⟨mem_univ _,hij⟩))).2
      exact h'.ne' he
    have hgoal : P (support w).card := by
      refine ⟨w,hw,fun k => ?_,fun l => ?_,?_,rfl⟩
      · simp only [w,sum_sub_distrib,← mul_sum,hzr,mul_zero,sub_zero,hr]
      · simp only [w,sum_sub_distrib,← mul_sum,hzc,mul_zero,sub_zero,hc]
      have ht' : value f w = value f y - t * value f z := by
        simp only [value,w,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      rw [ht']
      linarith only [hf, mul_nonpos_of_nonneg_of_nonpos ht.le hzf]
    exact (card_lt_card hlt).not_ge (hs.symm ▸ Nat.find_min' hP hgoal)
  intro z hz hzr hzc
  rcases le_total (value f z) 0 with h|h
  · exact rigid' z hz hzr hzc h
  have h' := rigid' (fun i j => - z i j) (fun i j h => hz i j (by simpa using h))
    (by simp [hzr]) (by simp [hzc]) (by simpa [value] using h)
  simpa using h'

lemma twice {α β : Type} [DecidableEq β] (E : Finset α) (f : α → β)
    (h : ∀ e ∈ E, ∃ z ∈ E, f z = f e ∧ z ≠ e) :
    2*(E.image f).card ≤ E.card := by
  have h' : (∑ _ ∈ E.image f, (2:ℕ)) ≤ E.card := by
    conv_rhs => rw [card_eq_sum_card_image f E]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,heq,hne⟩ := h e he
    exact one_lt_card.mpr ⟨z,mem_filter.mpr ⟨hz,heq⟩,e,mem_filter.mpr ⟨he,rfl⟩,hne⟩
  simpa [Nat.mul_comm] using h'

lemma vec {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {L : Type} [Fintype L] (p : L → U) (q : L → V)
    (a : U) (h : Fintype.card U + Fintype.card V ≤ Fintype.card L) :
    ∃ g : L → ℝ, (∀ i, (∑ e, if p e = i then g e else 0) = 0) ∧
      (∀ j, (∑ e, if q e = j then g e else 0) = 0) ∧ ∃ e, g e ≠ 0 := by
  classical
  let v : Option L → U ⊕ V → ℝ := fun t =>
    match t with
    | none => Sum.elim (fun i => if a = i then 1 else 0) (fun _ => 0)
    | some e => Sum.elim (fun i => if p e = i then 1 else 0) (fun j => if q e = j then 1 else 0)
  have hn : ¬LinearIndependent ℝ v := by
    intro hl
    have hh := hl.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_option] at hh
    omega
  obtain ⟨g,hg,t,ht⟩ := Fintype.not_linearIndependent_iff.mp hn
  have left (i : U) : (if a = i then g none else 0) +
      (∑ e, if p e = i then g (some e) else 0) = 0 := by
    have H := congrFun hg (.inl i)
    simpa [Fintype.sum_option,Finset.sum_apply,v,smul_eq_mul,mul_ite,add_comm] using H
  have right (j : V) : (∑ e, if q e = j then g (some e) else 0) = 0 := by
    have H := congrFun hg (.inr j)
    simpa [Fintype.sum_option,Finset.sum_apply,v,smul_eq_mul,mul_ite] using H
  have h0 : g none = 0 := by
    have h1 := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => left i)
    have h2 := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => right j)
    rw [sum_add_distrib,sum_comm (s:=univ) (t:=univ) (f:=fun i e =>
      if p e = i then g (some e) else 0)] at h1
    rw [sum_comm] at h2
    simp at h1 h2
    exact by linarith
  refine ⟨fun e => g (some e),fun i => ?_,right,?_⟩
  · simpa [h0] using left i
  cases t with
  | none => exact False.elim (ht h0)
  | some e => exact ⟨e,ht⟩

lemma expand {L J : Type} [Fintype L] [DecidableEq J]
    {A : Finset J} (g : L → ℝ) (p : L → A)
    (h : ∀ i, (∑ e, if p e = i then g e else 0) = 0) (i : J) :
    (∑ e, if (p e).val = i then g e else 0) = 0 := by
  by_cases hi : i ∈ A
  · simpa only [Subtype.ext_iff] using h ⟨i,hi⟩
  apply sum_eq_zero
  intro e _
  exact if_neg (fun he : (p e).val = i => hi (he ▸ (p e).property))

lemma peel {y : I → G → ℝ} (h : rigid y) (E : Finset (I × G))
    (hn : E.Nonempty) (hy : ∀ e ∈ E, 0 < y e.1 e.2) :
    ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e) := by
  by_contra! hh
  have hl := twice E Prod.fst (fun e he => (hh e he).1)
  have hr := twice E Prod.snd (fun e he => (hh e he).2)
  let p : E → E.image Prod.fst := fun e => ⟨e.val.1,mem_image_of_mem _ e.property⟩
  let q : E → E.image Prod.snd := fun e => ⟨e.val.2,mem_image_of_mem _ e.property⟩
  obtain ⟨e,he⟩ := hn
  obtain ⟨g,hp,hq,f,hf⟩ := vec p q (p ⟨e,he⟩) (by
    simp only [Fintype.card_coe]
    omega)
  let z (i : I) (j : G) := ∑ d : E, if d.val = (i,j) then g d else 0
  have hs (i j) (hz : z i j ≠ 0) : 0 < y i j := by
    by_contra h'
    apply hz
    apply sum_eq_zero
    intro a _
    exact if_neg (fun ha : a.val = (i,j) => h' (hy (i,j) (ha ▸ a.property)))
  have h1 (i) : (∑ j, z i j) = 0 := by
    unfold z
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) (expand g p hp i)
    intro d _
    rw [sum_eq_single d.val.2]
    · simp [p,Prod.ext_iff]
    · intro j _ hj
      exact if_neg (fun he => hj (congrArg Prod.snd he).symm)
    simp
  have h2 (j) : (∑ i, z i j) = 0 := by
    unfold z
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) (expand g q hq j)
    intro d _
    rw [sum_eq_single d.val.1]
    · simp [q,Prod.ext_iff]
    · intro i _ hi
      exact if_neg (fun he => hi (congrArg Prod.fst he).symm)
    simp
  apply hf
  have hf' := h z hs h1 h2 f.val.1 f.val.2
  unfold z at hf'
  rw [sum_eq_single f] at hf'
  · simpa using hf'
  · intro d _ hd
    exact if_neg (fun he => hd (Subtype.ext he))
  simp

end HalfFlow
end

open Finset
set_option maxHeartbeats 1600000

theorem half_bundle_price_sparse_transport
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (f x : I → G → ℝ) (hx : ∀ i j, 0 ≤ x i j) :
    ∃ y : I → G → ℝ, (∀ i j, 0 ≤ y i j) ∧ (∀ i, ∑ j, y i j = ∑ j, x i j) ∧
      (∀ j, ∑ i, y i j = ∑ i, x i j) ∧ (∑ i, ∑ j, x i j * f i j) ≤
      (∑ i, ∑ j, y i j * f i j) ∧
      ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < y e.1 e.2) →
        ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e) := by
  obtain ⟨y,hy,hr,hc,hf,ht⟩ := HalfFlow.reduce f x hx
  exact ⟨y,hy,hr,hc,hf,HalfFlow.peel ht⟩
