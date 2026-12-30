import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.NecklaceFairRoundingDiscrepancy

/-!
# necklace_binary_sparse_colors_integral

Topic: fair_division   Node: 5907d39725c8

Provenance: helper lemma. OP-3243, arXiv:2612.09956 §6.2. Extending the binary supported rounding method to arbitrary recipient counts under local restrictions on the continuous support.

For any t at least two, suppose binary values admit fractional ownership with unit columns, common integer color quotas and common integer loads. If at most three recipients per color have any strictly fractional share of a bead of that color, there is a supported integral assignment preserving every quota and load.
-/

namespace NeckSmall
open Finset NecklacePivot

abbrev Mat (t n : ℕ) := (Fin t × Fin n) → ℝ

def On {t n : ℕ} (d x : Mat t n) := ∀ e, x e = 0 → d e = 0

def Integral {t n : ℕ} (d : Mat t n) := ∀ e, ∃ z : ℤ, d e = (z : ℝ)

noncomputable def Net {n t : ℕ} (v : Fin n → ℝ) (d : Mat t n) (i : Fin t) :=
  ∑ b, v b * d (i, b)

def Bal {n k t : ℕ} (color : Fin n → Fin k) (d : Mat t n) : Prop :=
  (∀ b, ∑ i : Fin t, d (i, b) = 0) ∧
  ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), d (i, b) = 0

/-- A positive coordinate gives a step to a strictly smaller support.
Choose the largest ratio so that no coordinate becomes negative. -/
private lemma one_side {n t : ℕ} {y d : Mat t n} (hy : 0 ≤ y)
    (hd : ∀ e, y e = 0 → d e = 0)
    (hmin : ∀ c : ℝ, 0 ≤ (fun e => y e + c * d e) →
      (supp y).card ≤ (supp (fun e => y e + c * d e)).card)
    (e : Fin t × Fin n) : d e ≤ 0 := by
  by_contra! he
  have pos (r : Fin t × Fin n) (hr : r ∈ supp y) : 0 < y r :=
    lt_of_le_of_ne (hy r) (mem_supp.mp hr).symm
  have he' : e ∈ supp y := mem_supp.mpr (fun h => he.ne' (hd e h))
  obtain ⟨j, hj, best⟩ := exists_max_image (supp y) (fun r => d r / y r) ⟨e, he'⟩
  let a := d j / y j
  have ha : 0 < a := (div_pos he (pos e he')).trans_le (best e he')
  let z : Mat t n := fun r => y r + (-(1 / a)) * d r
  have step (r : Fin t × Fin n) : z r = y r - d r / a := by
    unfold z
    ring
  have fixed (r : Fin t × Fin n) (hr : y r = 0) : z r = 0 := by
    simp [z, hr, hd r hr]
  have hz : 0 ≤ z := by
    intro r
    change 0 ≤ z r
    by_cases hr : y r = 0
    · exact (fixed r hr).ge
    have hs := mem_supp.mpr hr
    rw [step, sub_nonneg, div_le_iff₀ ha, mul_comm]
    exact (div_le_iff₀ (pos r hs)).mp (best r hs)
  have sub : supp z ⊆ supp y := by
    intro r hr
    exact mem_supp.mpr (fun h => (mem_supp.mp hr) (fixed r h))
  have hzero : z j = 0 := by
    rw [step, sub_eq_zero, eq_div_iff ha.ne', mul_comm]
    exact div_mul_cancel₀ _ (pos j hj).ne'
  have same : supp z = supp y :=
    eq_of_subset_of_card_le sub (hmin (-(1 / a)) hz)
  have hj' : j ∈ supp z := by rw [same]; exact hj
  exact (mem_supp.mp hj') hzero

/-- Restrict to a minimal support while keeping all column sums, color quotas
and target values. A balanced direction of zero net value on that support vanishes. -/
lemma extreme {n k t : ℕ} (color : Fin n → Fin k) (q : Fin k → ℕ)
    (v : Fin n → ℝ) (h : ℕ) (x : Fin t → Fin n → ℝ)
    (hx : ∀ i b, 0 ≤ x i b) (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ Finset.univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (he : ∀ i, ∑ b, v b * x i b = (h : ℝ)) :
    ∃ y : Mat t n, 0 ≤ y ∧ (∀ b, ∑ i : Fin t, y (i, b) = 1) ∧
      (∀ i c, ∑ b ∈ Finset.univ.filter (fun b => color b = c), y (i, b) = (q c : ℝ)) ∧
      (∀ i, Net v y i = (h : ℝ)) ∧ (∀ i b, y (i, b) ≠ 0 → 0 < x i b) ∧
      ∀ d : Mat t n, Bal color d → (∀ i, Net v d i = 0) →
        On d y → d = 0 := by
  classical
  let ok (y : Mat t n) : Prop :=
    0 ≤ y ∧ (∀ b, ∑ i : Fin t, y (i, b) = 1) ∧
    (∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), y (i, b) = (q c : ℝ)) ∧
    (∀ i, Net v y i = (h : ℝ)) ∧ (∀ i b, y (i, b) ≠ 0 → 0 < x i b)
  let P (m : ℕ) : Prop := ∃ y : Mat t n, ok y ∧ (supp y).card = m
  have init : ∃ m, P m := by
    let a : Mat t n := fun e => x e.1 e.2
    refine ⟨(supp a).card, a, ?_, rfl⟩
    exact ⟨fun e => hx e.1 e.2, hc, hq, he,
      fun i b hne => lt_of_le_of_ne (hx i b) hne.symm⟩
  obtain ⟨y, hy, hsize⟩ := Nat.find_spec init
  have minimal (z : Mat t n) (hz : ok z) : (supp y).card ≤ (supp z).card := by
    rw [hsize]
    exact Nat.find_min' init ⟨z, hz, rfl⟩
  obtain ⟨h0, hcol, hquota, hval, hsupp⟩ := hy
  refine ⟨y, h0, hcol, hquota, hval, hsupp, ?_⟩
  intro d hd hn hs
  have hm (c : ℝ) (hz : 0 ≤ (fun e => y e + c * d e)) :
      (supp y).card ≤ (supp (fun e => y e + c * d e)).card := by
    apply minimal
    refine ⟨hz, ?_, ?_, ?_, ?_⟩
    · intro b
      change (∑ i : Fin t, (y (i, b) + c * d (i, b))) = 1
      rw [sum_add_distrib, ← mul_sum, hcol b, hd.1 b, mul_zero, add_zero]
    · intro i r
      change (∑ b ∈ univ.filter (fun b => color b = r),
        (y (i, b) + c * d (i, b))) = (q r : ℝ)
      rw [sum_add_distrib, ← mul_sum, hquota i r, hd.2 i r, mul_zero, add_zero]
    · intro i
      change (∑ b, v b * (y (i, b) + c * d (i, b))) = (h : ℝ)
      have hmul (b : Fin n) : v b * (y (i, b) + c * d (i, b)) =
          v b * y (i, b) + c * (v b * d (i, b)) := by ring
      simp_rw [hmul]
      rw [sum_add_distrib, ← mul_sum]
      change Net v y i + c * Net v d i = (h : ℝ)
      rw [hval i, hn i, mul_zero, add_zero]
    · intro i b hne
      apply hsupp i b
      intro hyb
      apply hne
      simp [hyb, hs (i, b) hyb]
  have hsneg (e : Fin t × Fin n) (hy0 : y e = 0) : (-d) e = 0 := by
    simp [hs e hy0]
  have hmneg (c : ℝ) : 0 ≤ (fun e => y e + c * (-d) e) →
      (supp y).card ≤ (supp (fun e => y e + c * (-d) e)).card := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using hm (-c)
  funext e
  exact le_antisymm (one_side h0 hs hm e) (neg_nonpos.mp (one_side h0 hsneg hmneg e))

end NeckSmall

namespace NeckSmall
open Finset
noncomputable section
variable {n k t : ℕ}

def T (i j r : Fin t) : ℝ := (if i = r then 1 else 0) - (if j = r then 1 else 0)

def Reach {n k t : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ) (d : Mat t n)
    (i j : Fin t) : Prop :=
  ∃ m : Mat t n, Bal color m ∧ Integral m ∧ On m d ∧ ∀ r, Net v m r = T i j r

def arc (i j : Fin t) (b : Fin n) : Mat t n :=
  fun e => if e.2 = b then T i j e.1 else 0

lemma arc_col (i j : Fin t) (b a : Fin n) : ∑ r, arc i j b (r, a) = 0 := by
  by_cases e : a = b
  · simp [arc, e, T, sum_sub_distrib]
  · simp [arc, e]

lemma arc_row (color : Fin n → Fin k) (i j r : Fin t) (b : Fin n) (c : Fin k) :
    ∑ a ∈ univ.filter (fun a => color a = c), arc i j b (r, a) =
      if color b = c then T i j r else 0 := by
  simp [arc]

lemma arc_net (v : Fin n → ℝ) (i j r : Fin t) (b : Fin n) :
    Net v (arc i j b) r = v b * T i j r := by
  simp [Net, arc, mul_ite]

lemma arc_int (i j : Fin t) (b : Fin n) : Integral (arc i j b) := by
  rintro ⟨r, a⟩
  simp only [arc, T]
  split_ifs <;> first
    | (refine ⟨0, ?_⟩; norm_num; done)
    | (refine ⟨1, ?_⟩; norm_num; done)
    | exact ⟨-1, by norm_num⟩

lemma arc_on {d : Mat t n} {i j : Fin t} {b : Fin n}
    (a : d (i, b) ≠ 0) (b' : d (j, b) ≠ 0) : On (arc i j b) d := by
  rintro ⟨r, c⟩ h
  by_cases e : c = b
  · subst c
    have u : i ≠ r := fun h' => a (by rw [h']; exact h)
    have w : j ≠ r := fun h' => b' (by rw [h']; exact h)
    simp [arc, T, u, w]
  · simp [arc, e]

lemma net_add (v : Fin n → ℝ) (a b : Mat t n) (r : Fin t) :
    Net v (a + b) r = Net v a r + Net v b r := by
  simp only [Net, Pi.add_apply, mul_add, sum_add_distrib]

lemma make_move {color : Fin n → Fin k} {v : Fin n → ℝ} {d : Mat t n}
    {S : Finset (Fin t)} {i j l : Fin t} (ij : i ≠ j) (il : i ≠ l)
    (sj : j ∈ S) (sl : l ∈ S)
    {a b c : Fin n} (ha : color a = color b) (hc : color c = color b)
    (va : v a = 1) (vb : v b = 0) (vc : v c = 0 ∨ v c = 1)
    (u : On (arc i j a) d) (w : On (arc l i b) d) (z : On (arc j l c) d) :
    ∃ p ∈ S, i ≠ p ∧ Reach color v d i p := by
  let m := arc i j a + arc l i b + arc j l c
  have bal : Bal color m := by
    constructor
    · intro h
      simp only [m, Pi.add_apply, sum_add_distrib, arc_col, add_zero]
    · intro r h
      simp only [m, Pi.add_apply, sum_add_distrib, arc_row, ha, hc]
      by_cases e : color b = h <;> simp [e, T]
  have ints : Integral m := by
    intro e
    obtain ⟨x, hx⟩ := arc_int i j a e
    obtain ⟨y, hy⟩ := arc_int l i b e
    obtain ⟨q, hq⟩ := arc_int j l c e
    exact ⟨x + y + q, by simp [m, hx, hy, hq]⟩
  have supp : On m d := by
    intro e he
    simp [m, u e he, w e he, z e he]
  rcases vc with h | h
  · refine ⟨j, sj, ij, m, bal, ints, supp, fun r => ?_⟩
    simp [m, net_add, arc_net, va, vb, h]
  · refine ⟨l, sl, il, m, bal, ints, supp, fun r => ?_⟩
    simp [m, net_add, arc_net, va, vb, h, T]

private lemma sum_small_three {S : Finset (Fin t)} (size : S.card ≤ 3)
    {i j l : Fin t} (si : i ∈ S) (sj : j ∈ S) (sl : l ∈ S)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (f : Fin t → ℝ) (hs : ∀ r, f r ≠ 0 → r ∈ S) :
    ∑ r, f r = f i + f j + f l := by
  have sub : ({l, i, j} : Finset (Fin t)) ⊆ S := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact sl
    · exact si
    · exact sj
  have three : ({l, i, j} : Finset (Fin t)).card = 3 := by
    rw [card_insert_of_notMem (by simp [il.symm, jl.symm]),
        card_insert_of_notMem (by simp [ij]), card_singleton]
  have eq : ({l, i, j} : Finset (Fin t)) = S :=
    eq_of_subset_of_card_le sub (by rw [three]; exact size)
  calc
    _ = ∑ r ∈ S, f r := by
      symm
      refine sum_subset (subset_univ S) ?_
      intro r _ hr
      exact Classical.byContradiction fun h => hr (hs r h)
    _ = _ := by
      rw [← eq, sum_insert (by simp [il.symm, jl.symm]), sum_pair ij]
      exact add_comm _ _

/-- On a color whose active rows lie in a set of size at most three, any row
with nonzero value change admits an integral unit transfer to another such row. -/
lemma transfer {n k t : ℕ} {color : Fin n → Fin k} {v : Fin n → ℝ} {d : Mat t n}
    (hv : ∀ b, v b = 0 ∨ v b = 1) (bal : Bal color d)
    (g : Fin k) (S : Finset (Fin t)) (size : S.card ≤ 3)
    (active : ∀ i b, color b = g → d (i, b) ≠ 0 → i ∈ S)
    (i : Fin t) (hi : (∑ b ∈ Finset.univ.filter (fun b => color b = g), v b * d (i, b)) ≠ 0) :
    ∃ j ∈ S, i ≠ j ∧ Reach color v d i j := by
  have find (h : ℝ) (f : ∃ b, color b = g ∧ v b = h ∧ d (i, b) ≠ 0) :
      ∃ j b, i ≠ j ∧ color b = g ∧ v b = h ∧ d (i, b) ≠ 0 ∧ d (j, b) ≠ 0 := by
    obtain ⟨b, bg, bh, bi⟩ := f
    by_contra! no
    apply bi
    rw [← bal.1 b]
    exact (sum_eq_single i (fun j _ hji => no j b hji.symm bg bh bi)
      (fun e => (e (mem_univ i)).elim)).symm
  obtain ⟨j, a, ij, ag, va, ai, aj⟩ := find 1 (by
    by_contra! no
    apply hi
    apply sum_eq_zero
    intro b hb
    rcases hv b with h | h
    · rw [h, zero_mul]
    · rw [no b (mem_filter.mp hb).2 h, mul_zero])
  obtain ⟨l, b, il, bg, vb, bi, bl⟩ := find 0 (by
    by_contra! no
    apply hi
    rw [← bal.2 i g]
    apply sum_congr rfl
    intro b hb
    rcases hv b with h | h
    · rw [no b (mem_filter.mp hb).2 h, mul_zero]
    · rw [h, one_mul])
  have si := active i a ag ai
  have sj := active j a ag aj
  have sl := active l b bg bl
  by_cases e : j = l
  · subst l
    exact make_move ij ij sj sj (ag.trans bg.symm) (ag.trans bg.symm) va vb (hv a)
      (arc_on ai aj) (arc_on bl bi) (arc_on aj aj)
  by_cases h : ∃ c, color c = g ∧ d (j, c) ≠ 0 ∧ d (l, c) ≠ 0
  · obtain ⟨c, cg, cj, cl⟩ := h
    exact make_move ij il sj sl (ag.trans bg.symm) (cg.trans bg.symm) va vb (hv c)
      (arc_on ai aj) (arc_on bl bi) (arc_on cj cl)
  by_cases k₁ : ∃ c, color c = g ∧ v c = 1 ∧ d (i, c) ≠ 0 ∧ d (l, c) ≠ 0
  · obtain ⟨c, cg, vc, ci, cl⟩ := k₁
    exact make_move il il sl sl (cg.trans bg.symm) (cg.trans bg.symm) vc vb (hv c)
      (arc_on ci cl) (arc_on bl bi) (arc_on cl cl)
  by_cases k₀ : ∃ c, color c = g ∧ v c = 0 ∧ d (i, c) ≠ 0 ∧ d (j, c) ≠ 0
  · obtain ⟨c, cg, vc, ci, cj⟩ := k₀
    exact make_move ij ij sj sj (ag.trans cg.symm) (ag.trans cg.symm) va vc (hv a)
      (arc_on ai aj) (arc_on cj ci) (arc_on aj aj)
  exfalso
  apply hi
  have eq (c : Fin n) (cg : color c = g) : v c * d (i, c) = -d (j, c) := by
    have col := bal.1 c
    rw [sum_small_three size si sj sl ij il e (fun r => d (r, c))
      (fun r hr => active r c cg hr)] at col
    rcases hv c with vc | vc
    · rw [vc, zero_mul]
      by_cases zj : d (j, c) = 0
      · simp [zj]
      have zi : d (i, c) = 0 := Classical.byContradiction fun u => k₀ ⟨c, cg, vc, u, zj⟩
      have zl : d (l, c) = 0 := Classical.byContradiction fun u => h ⟨c, cg, zj, u⟩
      linarith
    · rw [vc, one_mul]
      by_cases zl : d (l, c) = 0
      · linarith
      have zi : d (i, c) = 0 := Classical.byContradiction fun u => k₁ ⟨c, cg, vc, u, zl⟩
      have zj : d (j, c) = 0 := Classical.byContradiction fun u => h ⟨c, cg, u, zl⟩
      linarith
  rw [sum_congr rfl (fun c hc => eq c (mem_filter.mp hc).2), sum_neg_distrib, bal.2, neg_zero]

end
end NeckSmall

namespace NeckSmall
open Finset

/-- At each color at least one side of a closed cut has at most one active
recipient. A nonzero contribution there would require a second such recipient
on the same side. The opposite side then vanishes by column balance. -/
lemma zero_cut {n k t : ℕ} {color : Fin n → Fin k} {v : Fin n → ℝ} {d : Mat t n}
    (hv : ∀ b, v b = 0 ∨ v b = 1) (bal : Bal color d)
    (small : ∀ c, ∃ S : Finset (Fin t), S.card ≤ 3 ∧
      ∀ i b, color b = c → d (i,b) ≠ 0 → i ∈ S)
    (P : Finset (Fin t))
    (closed : ∀ i j, Reach color v d i j → (i ∈ P ↔ j ∈ P)) :
    ∑ i ∈ P, Net v d i = 0 := by
  have splitNet (i : Fin t) : Net v d i =
      ∑ g : Fin k, ∑ b ∈ univ.filter (fun b => color b = g), v b * d (i,b) :=
    (sum_fiberwise univ color (fun b => v b * d (i,b))).symm
  simp_rw [splitNet]
  rw [sum_comm]
  apply sum_eq_zero
  intro g _
  obtain ⟨S,size,active⟩ := small g
  let r (i : Fin t) := ∑ b ∈ univ.filter (fun b => color b = g), v b * d (i,b)
  change ∑ i ∈ P, r i = 0
  have side (Q : Finset (Fin t))
      (stay : ∀ i j, Reach color v d i j → i ∈ Q → j ∈ Q)
      (one : (S ∩ Q).card ≤ 1) : ∑ i ∈ Q, r i = 0 := by
    apply sum_eq_zero
    intro i hi
    by_contra hn
    have hiS : i ∈ S := by
      by_contra h
      apply hn
      unfold r
      apply sum_eq_zero
      intro b hb
      have hz : d (i,b) = 0 := by
        by_contra hb'
        exact h (active i b (mem_filter.mp hb).2 hb')
      rw [hz, mul_zero]
    obtain ⟨j,js,ne,path⟩ := transfer hv bal g S size active i hn
    exact ne (card_le_one.mp one i (mem_inter.mpr ⟨hiS,hi⟩)
      j (mem_inter.mpr ⟨js,stay i j path hi⟩))
  by_cases h : (S ∩ P).card ≤ 1
  · exact side P (fun i j path => (closed i j path).mp) h
  have other : (S ∩ Pᶜ).card ≤ 1 := by
    have e : S ∩ Pᶜ = S \ P := by ext i; simp
    rw [e]
    have := card_inter_add_card_sdiff S P
    omega
  have outside : ∑ i ∈ Pᶜ, r i = 0 := by
    refine side Pᶜ ?_ other
    intro i j path hi
    exact mem_compl.mpr (fun hj => mem_compl.mp hi ((closed i j path).mpr hj))
  have total : (∑ i ∈ P, r i) + (∑ i ∈ Pᶜ, r i) = 0 := by
    rw [sum_add_sum_compl]
    unfold r
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    rw [← mul_sum, bal.1 b, mul_zero]
  rwa [outside, add_zero] at total

end NeckSmall

namespace NeckSmall
open Finset
noncomputable section
variable {n k t : ℕ} {color : Fin n → Fin k} {v : Fin n → ℝ} {d : Mat t n}

lemma loop (color : Fin n → Fin k) (v : Fin n → ℝ) (d : Mat t n) (i : Fin t) :
    Reach color v d i i := by
  refine ⟨0,by simp [Bal],fun _ => ⟨0,by simp⟩,fun _ _ => rfl,?_⟩
  simp [T,Net]

lemma flip {i j : Fin t} (p : Reach color v d i j) : Reach color v d j i := by
  obtain ⟨m,mb,mi,mo,mn⟩ := p
  refine ⟨-m,?_,?_,?_,?_⟩
  · exact ⟨fun b => by simp only [Pi.neg_apply,sum_neg_distrib,mb.1,neg_zero],
      fun r c => by simp only [Pi.neg_apply,sum_neg_distrib,mb.2,neg_zero]⟩
  · intro e
    obtain ⟨z,h⟩ := mi e
    exact ⟨-z,by simp [h]⟩
  · intro e he
    simp [mo e he]
  · intro r
    have h : Net v (-m) r = -Net v m r := by simp [Net,sum_neg_distrib]
    rw [h,mn]
    exact neg_sub _ _

lemma join_paths {i j l : Fin t} (p : Reach color v d i j) (q : Reach color v d j l) :
    Reach color v d i l := by
  obtain ⟨a,ba,ia,oa,ma⟩ := p
  obtain ⟨b,bb,ib,ob,mb⟩ := q
  refine ⟨a+b,?_,?_,?_,?_⟩
  · exact ⟨fun j => by simp only [Pi.add_apply,sum_add_distrib,ba.1,bb.1,add_zero],
      fun i c => by simp only [Pi.add_apply,sum_add_distrib,ba.2,bb.2,add_zero]⟩
  · intro e
    obtain ⟨x,h⟩ := ia e
    obtain ⟨y,k⟩ := ib e
    exact ⟨x+y,by simp [h,k]⟩
  · intro e he
    simp [oa e he,ob e he]
  · intro r
    have h : Net v (a+b) r = Net v a r + Net v b r :=
      by simp only [Net,Pi.add_apply,mul_add,sum_add_distrib]
    rw [h,ma,mb]
    unfold T
    ring

lemma representatives (color : Fin n → Fin k) (v : Fin n → ℝ) (d : Mat t n) :
    ∃ root : Fin t → Fin t, (∀ i, Reach color v d i (root i)) ∧
      ∀ i j, Reach color v d i j → root i = root j := by
  classical
  let S (i : Fin t) := univ.filter (Reach color v d i)
  have ne (i : Fin t) : (S i).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _,loop color v d i⟩⟩
  refine ⟨fun i => (S i).min' (ne i), fun i => (mem_filter.mp (min'_mem _ (ne i))).2,?_⟩
  intro i j h
  have eq : S i = S j := by
    ext l
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨fun g => join_paths (flip h) g,fun g => join_paths h g⟩
  apply le_antisymm
  · apply min'_le
    rw [eq]
    exact min'_mem _ _
  · apply min'_le
    rw [← eq]
    exact min'_mem _ _

lemma lift (hv : ∀ b, v b = 0 ∨ v b = 1)
    (bal : Bal color d) (h : ∀ r, ∃ z : ℤ, Net v d r = (z:ℝ))
    (small : ∀ c, ∃ S : Finset (Fin t), S.card ≤ 3 ∧
      ∀ i b, color b = c → d (i,b) ≠ 0 → i ∈ S) :
    ∃ m : Mat t n, Bal color m ∧ Integral m ∧ On m d ∧ ∀ r, Net v m r = Net v d r := by
  obtain ⟨root,p,hr⟩ := representatives color v d
  have f (i) : ∃ a : Mat t n, Bal color a ∧ Integral a ∧ On a d ∧
      ∀ r, Net v a r = T i (root i) r := p i
  choose a ba ia oa ma using f
  let m : Mat t n := fun e => ∑ i, Net v d i * a i e
  refine ⟨m,⟨?_,?_⟩,?_,?_,?_⟩
  · intro b
    unfold m
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum, (ba i).1,mul_zero]
  · intro r c
    unfold m
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum, (ba i).2,mul_zero]
  · intro e
    choose z hz using h
    have f' (i) := ia i e
    choose b hb using f'
    exact ⟨∑ i, z i * b i, by simp [m,hz,hb]⟩
  · intro e he
    exact sum_eq_zero (fun i _ => by rw [oa i e he,mul_zero])
  · intro r
    have eq : Net v m r = ∑ i, Net v d i * T i (root i) r := by
      change (∑ b, v b * (∑ i, Net v d i * a i (r,b))) = _
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← ma i r]
      unfold Net
      rw [mul_sum]
      exact sum_congr rfl fun b _ => mul_left_comm _ _ _
    let P := univ.filter fun i => root i = r
    have z : ∑ i ∈ P, Net v d i = 0 := by
      apply zero_cut hv bal small
      intro i j g
      simp [P,hr i j g]
    rw [eq]
    unfold P at z
    rw [sum_filter] at z
    simp only [T,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,z,sub_zero]
    simp

end
end NeckSmall

open NeckSmall Finset

theorem necklace_binary_sparse_colors_integral {n k t : ℕ} (ht : 2 ≤ t)
    (color : Fin n → Fin k) (q : Fin k → ℕ) (v : Fin n → ℝ) (hv : ∀ b, v b = 0 ∨ v b = 1)
    (h : ℕ) (x : Fin t → Fin n → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ Finset.univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (he : ∀ i, ∑ b, v b * x i b = (h:ℝ))
    (small : ∀ c, ∃ S : Finset (Fin t), S.card ≤ 3 ∧
      ∀ i b, color b = c → 0 < x i b → x i b < 1 → i ∈ S) :
    ∃ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i, ∑ b ∈ bundle_of σ i, v b = (h:ℝ) := by
  obtain ⟨y,py,cy,qy,my,sy,extreme⟩ := NeckSmall.extreme color q v h x hx hc hq he
  obtain ⟨σ,hs,qs⟩ := necklace_quota_rounding q color (fun i b => y (i,b))
    (fun i b => py _) cy qy
  let s : Mat t n := fun e => if σ e.2 = e.1 then 1 else 0
  have sy' : On s y := by
    rintro ⟨i,b⟩ e
    have ne : σ b ≠ i := fun f => (hs b).ne' (by rw [f]; exact e)
    simp [s,ne]
  have cs (b) : ∑ i, s (i,b) = 1 := by simp [s]
  have qu (i c) : ∑ b ∈ univ.filter (fun b => color b = c), s (i,b) = (q c : ℝ) := by
    simp only [s, ← sum_filter]
    rw [filter_filter]
    simp only [← filter_filter, sum_const,nsmul_eq_mul,mul_one]
    have e : ((univ.filter (fun b => color b = c)).filter (fun b => σ b = i)) =
        (bundle_of σ i).filter (fun b => color b = c) := by
      ext b
      simp [bundle_of,and_comm]
    rw [e,qs]
  have is : Integral s := by
    intro e
    unfold s
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  have ns (i) : Net v s i = ∑ b ∈ bundle_of σ i, v b := by
    simp [Net,s,bundle_of,sum_filter,mul_ite]
  let d := y - s
  have bd : Bal color d := by
    exact ⟨fun b => by simp only [d,Pi.sub_apply,sum_sub_distrib,cy,cs,sub_self],
      fun i c => by simp only [d,Pi.sub_apply,sum_sub_distrib,qy,qu,sub_self]⟩
  have sub (a b : Mat t n) (i) : Net v (a-b) i = Net v a i - Net v b i := by
    simp only [Net,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have ints (i) : ∃ z : ℤ, Net v d i = z := by
    have f : ∀ b, ∃ z : ℤ, v b = ↑z := by
      intro b
      rcases hv b with e|e
      · exact ⟨0,by simpa using e⟩
      · exact ⟨1,by simpa using e⟩
    choose u hu using f
    refine ⟨(h:ℤ) - ∑ b ∈ bundle_of σ i, u b,?_⟩
    rw [show d = y - s from rfl,sub,my,ns]
    simp [hu]
  -- A column carrying an entire original bead cannot change. A nonzero
  -- entry of the balanced difference must therefore have fractional support.
  have active : ∀ c, ∃ S : Finset (Fin t), S.card ≤ 3 ∧
      ∀ i b, color b = c → d (i,b) ≠ 0 → i ∈ S := by
    intro c
    obtain ⟨S, hS, covers⟩ := small c
    refine ⟨S, hS, ?_⟩
    intro i b hb hd
    have off (j : Fin t) (hj : y (j,b) = 0) : d (j,b) = 0 := by
      simp [d, hj, sy' (j,b) hj]
    apply covers i b hb (sy i b (fun h0 => hd (off i h0)))
    by_contra! hi
    have rest (j : Fin t) (hne : j ≠ i) : d (j,b) = 0 := by
      apply off
      by_contra hne'
      have pos := sy j b hne'
      have bound := sum_le_sum_of_subset_of_nonneg (f := fun r => x r b)
        (subset_univ ({j,i} : Finset (Fin t))) (fun r _ _ => hx r b)
      rw [sum_pair hne, hc b] at bound
      linarith only [hi, pos, bound]
    have zero := bd.1 b
    rw [sum_eq_single i (fun j _ ne => rest j ne) (by simp)] at zero
    exact hd zero
  obtain ⟨m,bm,im,om,mm⟩ := NeckSmall.lift hv bd ints active
  have eq : d - m = 0 := by
    apply extreme
    · exact ⟨fun b => by simp only [Pi.sub_apply,sum_sub_distrib,bd.1,bm.1,sub_self],
        fun i c => by simp only [Pi.sub_apply,sum_sub_distrib,bd.2,bm.2,sub_self]⟩
    · intro i
      rw [sub,mm,sub_self]
    · intro e he
      have z : d e = 0 := by simp [d,he,sy' e he]
      simp [z,om e z]
  have iy : Integral y := by
    have E : y = m+s := sub_eq_iff_eq_add.mp (show y-s = m from sub_eq_zero.mp eq)
    rw [E]
    intro e
    obtain ⟨a,ha⟩ := im e
    obtain ⟨b,hb⟩ := is e
    exact ⟨a+b,by simp only [Pi.add_apply,ha,hb,Int.cast_add]⟩
  have full (b) : 1 ≤ y (σ b,b) := by
    obtain ⟨z,hz⟩ := iy (σ b,b)
    have zp := hs b
    rw [hz] at zp ⊢
    have hzp : (0:ℤ) < z := by exact_mod_cast zp
    exact_mod_cast (show (1:ℤ) ≤ z by omega)
  have same : y = s := by
    funext e
    obtain ⟨i,b⟩ := e
    have total := cy b
    by_cases g : σ b = i
    · subst i
      have p := single_le_sum (s := univ) (f := fun j => y (j,b))
        (fun j _ => py _) (mem_univ (σ b))
      simpa [s] using le_antisymm (p.trans total.le) (full b)
    · have p := sum_le_sum_of_subset_of_nonneg (f := fun j => y (j,b))
        (subset_univ ({σ b,i} : Finset (Fin t))) (fun j _ _ => py _)
      rw [sum_pair g,total] at p
      have z : y (i,b) = 0 := le_antisymm (by linarith [full b]) (py _)
      simp [s,g,z]
  refine ⟨σ,fun b => sy _ _ (hs b).ne',qs,fun i => ?_⟩
  rw [← ns,← same,my]
