import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_finite_secant_density

Topic: combinatorics   Node: 6d812ed488b2

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/channels-3959.md and direct-3959.md, equation (3).

Draw m independent parameters and a shared tie uniformly on q points. Two candidate priority laws have nonnegative densities P,Q on finite uniform grids X,Y, each at most Mq and supported within M/q of a respective center A,B. The first priority determines the tie at fixed parameters. At each parameter and tie assume some coordinate translates the centers at that tie affinely with rates a,b per unit normalized displacement. For every replacement of that parameter and every other tie assume the two centers have a secant ratio r at the new parameter with |r|≤L and |b−ra|≥γ>0, in the precise sense of the equations in the statement. Then the mixture of the two product densities is at most m(1+2M(1+L)/γ)M² against every nonnegative test.
-/

set_option maxHeartbeats 2200000
namespace USecant
open Finset
open scoped BigOperators
noncomputable section

variable {q m : ℕ} [NeZero q] {M L γ : ℝ}
abbrev Parameters (m q : ℕ) := Fin m → Fin q

def Label (A B : Parameters m q → Fin q → ℝ) (L γ : ℝ)
    (z : Parameters m q) (u : Fin q) (j : Fin m) : Prop :=
  ∃ a b : ℝ, ∀ t : Fin q,
    let w := Function.update z j t
    let d := ((t.val:ℝ) - ((z j).val:ℝ)) / q
    A w u = A z u + a*d ∧ B w u = B z u + b*d ∧
    ∀ v : Fin q, ∃ r : ℝ, |r| ≤ L ∧ γ ≤ |b-r*a| ∧
      B w v - B w u = r*(A w v - A w u)
lemma distance {A B : Parameters m q → Fin q → ℝ} {z : Parameters m q}
    {u : Fin q} {j : Fin m} (hg : 0 < γ) (hl : 0 ≤ L) (p : Label A B L γ z u j)
    (t v : Fin q) (ha : q*|A (Function.update z j t) v - A z u| ≤ 2*M)
    (hb : q*|B (Function.update z j t) v - B z u| ≤ 2*M) :
    |(t.val:ℝ) - ((z j).val:ℝ)| ≤ 2*M*(1+L)/γ := by
  let w := Function.update z j t
  let d := (t.val:ℝ) - ((z j).val:ℝ)
  let X := A w v - A z u
  let Y := B w v - B z u
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  obtain ⟨a, b, data⟩ := p
  obtain ⟨hu, hv, sec⟩ := data t
  obtain ⟨r, hr, sep, hs⟩ := sec v
  have cancel : Y - r*X = (d/q)*(b-r*a) := by
    change A w u = A z u + a*(d/q) at hu
    change B w u = B z u + b*(d/q) at hv
    change B w v - B w u = r*(A w v - A w u) at hs
    rw [hu, hv] at hs
    unfold Y X
    linear_combination hs
  have tri : |Y - r*X| ≤ |Y| + |r*X| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le Y 0 (r*X)
  rw [le_div_iff₀ hg]
  calc
    _ ≤ |d| * |b-r*a| := mul_le_mul_of_nonneg_left sep (abs_nonneg d)
    _ = (q:ℝ) * |Y - r*X| := by
      rw [cancel, abs_mul, abs_div, abs_of_pos hq, ← mul_assoc, mul_div_cancel₀ _ hq.ne']
    _ ≤ (q:ℝ) * (|Y| + |r*X|) := mul_le_mul_of_nonneg_left tri hq.le
    _ = (q:ℝ)*|Y| + |r| *(q*|X|) := by rw [abs_mul]; ring
    _ ≤ 2*M + L*(2*M) := add_le_add hb (mul_le_mul hr ha (mul_nonneg hq.le (abs_nonneg X)) hl)
    _ = _ := by ring


lemma count {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (g : Parameters m q → ℝ)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ c) (j : Fin m)
    (sep : ∀ z t, 0 < g z → 0 < g (Function.update z j t) →
      |(t.val:ℝ) - ((z j).val:ℝ)| ≤ b) :
    (q:ℝ) * (𝔼 z, g z) ≤ (1+b)*c := by
  rw [← UFans.avupd j g, mul_expect]
  refine expect_le univ_nonempty fun z _ => ?_
  let h := fun t : Fin q => g (Function.update z j t)
  change (q : ℝ) * (𝔼 t, h t) ≤ (1 + b) * c
  have sumEq : (q : ℝ) * (𝔼 t, h t) = ∑ t, h t := by
    simpa only [Fintype.card_fin] using Fintype.card_mul_expect h
  let D : Finset (Fin q) := univ.filter fun t => 0 < h t
  have sub : (∑ t ∈ D, h t) = ∑ t, h t := by
    refine sum_subset (subset_univ D) fun t _ nt => ?_
    refine le_antisymm (le_of_not_gt ?_) (hg (Function.update z j t)).1
    exact fun hp => nt (mem_filter.mpr ⟨mem_univ _, hp⟩)
  have size : (D.card : ℝ) ≤ 1 + b := by
    by_cases hd : D.Nonempty
    · let x := D.min' hd
      let y := D.max' hd
      have hx : x ∈ D := D.min'_mem hd
      have hy : y ∈ D := D.max'_mem hd
      have px : 0 < g (Function.update z j x) := (mem_filter.mp hx).2
      have py : 0 < g (Function.update z j y) := (mem_filter.mp hy).2
      have upd : 0 < g (Function.update (Function.update z j x) j y) := by
        simpa only [Function.update_idem] using py
      have bound : |(y.val : ℝ) - (x.val : ℝ)| ≤ b := by
        simpa only [Function.update_self] using sep (Function.update z j x) y px upd
      have span : D ⊆ Icc x y := fun t ht =>
        mem_Icc.mpr ⟨D.min'_le t ht, D.le_max' t ht⟩
      have hcard := card_le_card span
      rw [Fin.card_Icc] at hcard
      have xy : x.val ≤ y.val := D.min'_le y hy
      have hn : D.card + x.val ≤ y.val + 1 := by omega
      have hr : (D.card : ℝ) + (x.val : ℝ) ≤ (y.val : ℝ) + 1 := by exact_mod_cast hn
      linarith only [hr, (abs_le.mp bound).2]
    · rw [not_nonempty_iff_eq_empty.mp hd, card_empty, Nat.cast_zero]
      exact add_nonneg zero_le_one hb
  calc
    _ = ∑ t ∈ D, h t := sumEq.trans sub.symm
    _ ≤ ∑ _t ∈ D, c := sum_le_sum fun t _ => (hg (Function.update z j t)).2
    _ = (D.card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right size hc


omit [NeZero q] in
lemma split_label (P Q : Parameters m q → Fin q → ℝ)
    (D : Parameters m q → Fin q → Fin m → Prop) [∀ z u j, Decidable (D z u j)]
    (hm : 0 < M) (hp : ∀ z u, 0 ≤ P z u ∧ P z u ≤ M*q)
    (hq : ∀ z u, 0 ≤ Q z u ∧ Q z u ≤ M*q)
    (hu : ∀ z u v, 0 < P z u → 0 < P z v → u = v)
    (hd : ∀ z u, ∃ j, D z u j) (z : Parameters m q) :
    let g := fun j => ∑ u : Fin q, if D z u j then P z u * Q z u else 0
    (∀ j, 0 ≤ g j ∧ g j ≤ (M*q)^2) ∧
    (∀ j, 0 < g j → ∃ u, D z u j ∧ 0 < P z u ∧ 0 < Q z u) ∧
    (∑ u, P z u * Q z u) ≤ ∑ j, g j := by
  let cell (j : Fin m) (u : Fin q) := if D z u j then P z u * Q z u else 0
  let g (j : Fin m) := ∑ u, cell j u
  have nn (j : Fin m) (u : Fin q) : 0 ≤ cell j u := by
    unfold cell
    split
    · exact mul_nonneg (hp z u).1 (hq z u).1
    · exact le_rfl
  have witness (j : Fin m) (hj : 0 < g j) :
      ∃ u, D z u j ∧ 0 < P z u ∧ 0 < Q z u := by
    unfold g at hj
    obtain ⟨u, _, hn⟩ := exists_ne_zero_of_sum_ne_zero hj.ne'
    unfold cell at hn
    by_cases h : D z u j
    · rw [if_pos h] at hn
      exact ⟨u, h, lt_of_le_of_ne (hp z u).1 (left_ne_zero_of_mul hn).symm,
        lt_of_le_of_ne (hq z u).1 (right_ne_zero_of_mul hn).symm⟩
    exact (hn (if_neg h)).elim
  have bound (j : Fin m) : 0 ≤ g j ∧ g j ≤ (M*q)^2 := by
    refine ⟨sum_nonneg fun u _ => nn j u, ?_⟩
    by_cases hj : 0 < g j
    · obtain ⟨u, h, hpu, _⟩ := witness j hj
      have off (v : Fin q) (_ : v ∈ univ) (ne : v ≠ u) : cell j v = 0 := by
        have hv : P z v = 0 :=
          le_antisymm (le_of_not_gt fun hpos => ne (hu z v u hpos hpu)) (hp z v).1
        simp [cell, hv]
      unfold g
      rw [sum_eq_single_of_mem u (mem_univ u) off]
      unfold cell
      rw [if_pos h, sq]
      exact mul_le_mul (hp z u).2 (hq z u).2 (hq z u).1 (mul_nonneg hm.le (Nat.cast_nonneg q))
    exact (le_of_not_gt hj).trans (sq_nonneg _)
  refine ⟨bound, witness, ?_⟩
  change (∑ u, P z u * Q z u) ≤ ∑ j, g j
  unfold g
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  obtain ⟨j, hj⟩ := hd z u
  calc
    _ = cell j u := by simp only [cell, if_pos hj]
    _ ≤ _ := single_le_sum (fun k _ => nn k u) (mem_univ j)


lemma within {x y z : ℝ} (a : q * |x-z| ≤ M) (b : q * |y-z| ≤ M) :
    q * |x-y| ≤ 2*M := by
  have h := mul_le_mul_of_nonneg_left (abs_sub_le x z y) (Nat.cast_nonneg (α:=ℝ) q)
  rw [abs_sub_comm z y,mul_add] at h
  exact h.trans ((add_le_add a b).trans (by linarith))

lemma point (A B : Parameters m q → Fin q → ℝ) (x y : ℝ)
    (P Q : Parameters m q → Fin q → ℝ)
    (hm : 0 < M) (hl : 0 ≤ L) (hg : 0 < γ)
    (hp : ∀ z u, 0 ≤ P z u ∧ P z u ≤ M*q ∧
      (0 < P z u → q*|A z u - x| ≤ M))
    (hq : ∀ z u, 0 ≤ Q z u ∧ Q z u ≤ M*q ∧
      (0 < Q z u → q*|B z u - y| ≤ M))
    (hu : ∀ z u v, 0 < P z u → 0 < P z v → u = v)
    (sep : ∀ z u, ∃ j, Label A B L γ z u j) :
    (𝔼 z, 𝔼 u, P z u * Q z u) ≤ m * (1+2*M*(1+L)/γ) * M^2 := by
  classical
  let g (z : Parameters m q) (j : Fin m) :=
    ∑ u, if Label A B L γ z u j then P z u * Q z u else 0
  have h (z) := split_label P Q (Label A B L γ) hm
    (fun z u => ⟨(hp z u).1,(hp z u).2.1⟩) (fun z u => ⟨(hq z u).1,(hq z u).2.1⟩)
    hu sep z
  have c (j : Fin m) : (q:ℝ) * (𝔼 z, g z j) ≤ (1+2*M*(1+L)/γ)*(M*q)^2 := by
    refine count (by positivity) (by positivity) _ (fun z => (h z).1 j) j ?_
    intro z t a b
    obtain ⟨u,du,pu,qu⟩ := (h z).2.1 j a
    obtain ⟨v,_,pv,qv⟩ := (h _).2.1 j b
    exact distance hg hl du t v (within ((hp _ _).2.2 pv) ((hp _ _).2.2 pu))
      (within ((hq _ _).2.2 qv) ((hq _ _).2.2 qu))
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have eq (z) : (𝔼 u, P z u * Q z u) = (∑ u, P z u * Q z u) / q := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  simp_rw [eq]
  rw [← expect_div, div_le_iff₀ qp]
  apply le_of_mul_le_mul_left _ qp
  have b : (𝔼 z, ∑ u, P z u * Q z u) ≤ ∑ j, 𝔼 z, g z j := by
    rw [← expect_sum_comm]
    exact expect_le_expect fun z _ => (h z).2.2
  refine (mul_le_mul_of_nonneg_left b qp.le).trans ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun j _ => c j)) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end USecant
open scoped BigOperators
open Finset

theorem ulam_finite_secant_density {q m : ℕ} [NeZero q]
    {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (A B : (Fin m → Fin q) → Fin q → ℝ)
    (x : X → ℝ) (y : Y → ℝ) (P : (Fin m → Fin q) → Fin q → X → ℝ)
    (Q : (Fin m → Fin q) → Fin q → Y → ℝ)
    {M L γ : ℝ} (hm : 0 < M) (hl : 0 ≤ L) (hg : 0 < γ)
    (hp : ∀ z u i, 0 ≤ P z u i ∧ P z u i ≤ M*q ∧
      (0 < P z u i → q*|A z u - x i| ≤ M))
    (hq : ∀ z u i, 0 ≤ Q z u i ∧ Q z u i ≤ M*q ∧
      (0 < Q z u i → q*|B z u - y i| ≤ M))
    (hu : ∀ z u v i, 0 < P z u i → 0 < P z v i → u = v)
    (sep : ∀ z u, ∃ j : Fin m, ∃ a b : ℝ, ∀ t : Fin q,
      let w := Function.update z j t
      let d := ((t.val:ℝ) - ((z j).val:ℝ)) / q
      A w u = A z u + a*d ∧ B w u = B z u + b*d ∧
      ∀ v : Fin q, ∃ r : ℝ, |r| ≤ L ∧ γ ≤ |b-r*a| ∧
        B w v - B w u = r*(A w v - A w u))
    (f : X → Y → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    Finset.expect Finset.univ (fun z =>
      Finset.expect Finset.univ (fun u =>
        Finset.expect Finset.univ (fun i =>
          Finset.expect Finset.univ (fun j => P z u i * Q z u j * f i j)))) ≤
      m * (1+2*M*(1+L)/γ) * M^2 *
      Finset.expect Finset.univ (fun i => Finset.expect Finset.univ (fun j => f i j)) := by
  let g (a : (Fin m → Fin q) × Fin q) (b : X × Y) :=
    P a.1 a.2 b.1 * Q a.1 a.2 b.2 * f b.1 b.2
  have eq : (𝔼 a, 𝔼 b, g a b) =
      𝔼 z, 𝔼 u, 𝔼 i, 𝔼 j, P z u i * Q z u j * f i j := by
    simp only [UFans.eprod,g]
  rw [← eq, expect_comm, UFans.eprod, mul_expect]
  refine Finset.expect_le_expect fun i _ => ?_
  rw [mul_expect]
  refine Finset.expect_le_expect fun j _ => ?_
  rw [UFans.eprod]
  simp only [g, ← expect_mul]
  exact mul_le_mul_of_nonneg_right (USecant.point A B (x i) (y j)
    (fun z u => P z u i) (fun z u => Q z u j) hm hl hg (fun z u => hp z u i)
    (fun z u => hq z u j) (fun z u v => hu z u v i) sep) (hf i j)
