import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceBias
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_triple_density_bound

Topic: combinatorics   Node: 0f811ac49172

Provenance: original. Related work: IN-3974, OP-4544. Partial upper bound for the fixed common length three in Conjecture 1 of arXiv:2403.02276, also Section 6 of arXiv:2612.40620. Theorem 1.2 there needs large n relative to the diameter. See state/campaigns/ulam_three_anticode/cube.md. The cross-incomparability step is related to arXiv:1104.3988. The tensor calculation adapts ulam_averaged_reflections and the grid tie estimate uses ulam_trace_bias.

For every integer n at least three, let F be any family of permutations of n labels such that any two permutations in F have a common subsequence of length at least three. Then eight times the cardinality of F is at most three times n factorial.
-/

open Finset
open scoped BigOperators FinsetFamily Classical

namespace UCube

private lemma incomparable_card {α : Type} [Fintype α] [DistribLattice α]
    (A B : Finset α) (h : ∀ a ∈ A, ∀ b ∈ B, ¬ a ≤ b ∧ ¬ b ≤ a) :
    2 * (A.card + (B.card : ℝ)) * Fintype.card α ≤
      (Fintype.card α : ℝ)^2 + ((A.card : ℝ) - B.card)^2 := by
  have hAB : Disjoint A B := disjoint_left.2 fun a ha hb => (h a ha a hb).1 le_rfl
  have hLU : Disjoint (A ⊼ B) (A ⊻ B) := by
    refine disjoint_left.2 fun z hz ht => ?_
    obtain ⟨a, ha, b, hb, h₁⟩ := mem_infs.mp hz
    obtain ⟨c, hc, d, hd, h₂⟩ := mem_sups.mp ht
    apply (h c hc b hb).1
    exact le_sup_left.trans ((h₂.trans h₁.symm).le.trans inf_le_right)
  have hrest : Disjoint (A ∪ B) ((A ⊼ B) ∪ (A ⊻ B)) := by
    refine disjoint_left.2 fun z hz ht => ?_
    rcases mem_union.mp ht with hl | hu
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_infs.mp hl
      rcases mem_union.mp hz with hz | hz
      · exact (h _ hz b hb).1 inf_le_right
      · exact (h a ha _ hz).2 inf_le_left
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_sups.mp hu
      rcases mem_union.mp hz with hz | hz
      · exact (h _ hz b hb).2 le_sup_right
      · exact (h a ha _ hz).1 le_sup_left
  have ht := card_le_univ ((A ∪ B) ∪ ((A ⊼ B) ∪ (A ⊻ B)))
  rw [card_union_of_disjoint hrest, card_union_of_disjoint hAB, card_union_of_disjoint hLU] at ht
  let l : ℝ := (A ⊼ B).card
  let u : ℝ := (A ⊻ B).card
  have hprod : (A.card : ℝ) * B.card ≤ l * u := by
    unfold l u
    exact_mod_cast le_card_infs_mul_card_sups A B
  have hsum : l + u ≤ (Fintype.card α : ℝ) - (A.card + (B.card : ℝ)) := by
    rw [le_sub_iff_add_le', add_comm (A.card : ℝ) (B.card : ℝ)]
    unfold l u
    exact_mod_cast (by omega : B.card + A.card + ((A ⊼ B).card + (A ⊻ B).card) ≤ Fintype.card α)
  have hs := mul_self_le_mul_self (by unfold l u; positivity) hsum
  linarith only [hprod, hs, sq_nonneg (l-u)]

lemma signed {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Fin 2) → ℝ)
    (rangef : ∀ c, f c = 0 ∨ f c = 1 ∨ f c = -1)
    (cross : ∀ c d, c ≤ d → f c * f d ≠ -1) :
    2 * (𝔼 c, (f c)^2) ≤ 1 + (𝔼 c, f c)^2 := by
  let A := univ.filter (fun c => f c = 1)
  let B := univ.filter (fun c => f c = -1)
  have h : ∀ a ∈ A, ∀ b ∈ B, ¬ a ≤ b ∧ ¬ b ≤ a := by
    intro a ha b hb
    have hfa := (mem_filter.mp ha).2
    have hfb := (mem_filter.mp hb).2
    exact ⟨fun hab => cross a b hab (by simp [hfa, hfb]),
      fun hba => cross b a hba (by simp [hfa, hfb])⟩
  have h₂ : (∑ c, (f c)^2) = (A.card : ℝ) + B.card := by
    unfold A B
    rw [natCast_card_filter, natCast_card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rcases rangef c with hc | hc | hc <;> norm_num [hc]
  have h₁ : (∑ c, f c) = (A.card : ℝ) - B.card := by
    unfold A B
    rw [natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rcases rangef c with hc | hc | hc <;> norm_num [hc]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, h₂, h₁]
  have hN : (0 : ℝ) < Fintype.card (ι → Fin 2) := by positivity
  field_simp
  linarith only [incomparable_card A B h]

end UCube

open UBound Finset
open scoped BigOperators Classical

namespace UCube
variable {n N : ℕ} [NeZero N]

def hit (F : Fam n) (x : Fin n → ZMod N) : Prop :=
  Function.Injective x ∧ ∃ w ∈ F, ∀ i j, pos w i < pos w j ↔ (x i).val < (x j).val

def back (F : Fam n) (x : Fin n → ZMod N) : Prop :=
  Function.Injective x ∧ ∃ w ∈ F, ∀ i j, pos w i < pos w j ↔ (x j).val < (x i).val

noncomputable def sg (F : Fam n) (x : Fin n → ZMod N) : ℝ :=
  UFans.mark (hit F x) - UFans.mark (back F x)

private lemma label_density (F : Fam n) (w : Word n) :
    (𝔼 σ : Word n, UFans.mark (w.trans σ ∈ F)) = F.card / (n.factorial : ℝ) := by
  let act : Word n ≃ Word n :=
    { toFun := fun σ => w.trans σ
      invFun := fun σ => w.symm.trans σ
      left_inv := fun σ => by apply Equiv.ext; intro i; simp
      right_inv := fun σ => by apply Equiv.ext; intro i; simp }
  have count : (∑ v : Word n, UFans.mark (v ∈ F)) = (F.card : ℝ) := by
    calc
      _ = ∑ v ∈ F, UFans.mark (v ∈ F) := by
        symm
        exact sum_subset (subset_univ F) fun v _ hv => by simp [UFans.mark, hv]
      _ = ∑ _v ∈ F, (1 : ℝ) := sum_congr rfl fun v hv => by simp [UFans.mark, hv]
      _ = _ := by simp
  calc
    _ = 𝔼 v : Word n, UFans.mark (v ∈ F) :=
      Fintype.expect_equiv act _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, count]
      simp only [Word, Fintype.card_perm, Fintype.card_fin]

-- With distinct scores, relabeling gives the uniform law on orders.
-- With a tie, the indicator vanishes in every labeling.
private lemma order_mass (F : Fam n) (R : ZMod N → ZMod N → Prop)
    (sort : ∀ x : Fin n → ZMod N, Function.Injective x →
      ∃ w : Word n, ∀ i j, pos w i < pos w j ↔ R (x i) (x j)) :
    (𝔼 x : Fin n → ZMod N, UFans.mark (Function.Injective x ∧
      ∃ w ∈ F, ∀ i j, pos w i < pos w j ↔ R (x i) (x j))) =
      (𝔼 x : Fin n → ZMod N, UFans.mark (Function.Injective x)) *
        (F.card / (n.factorial : ℝ)) := by
  let M (x : Fin n → ZMod N) := UFans.mark (Function.Injective x ∧
    ∃ w ∈ F, ∀ i j, pos w i < pos w j ↔ R (x i) (x j))
  let f (σ : Word n) (x : Fin n → ZMod N) := M (fun i => x (σ.symm i))
  have law (σ : Word n) : (𝔼 x, f σ x) = 𝔼 x, M x :=
    Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl (ZMod N))) _ _ fun _ => rfl
  have orbit (x : Fin n → ZMod N) :
      (𝔼 σ : Word n, f σ x) = UFans.mark (Function.Injective x) *
        (F.card / (n.factorial : ℝ)) := by
    by_cases hx : Function.Injective x
    · obtain ⟨w, hw⟩ := sort x hx
      rw [show UFans.mark (Function.Injective x) = 1 by simp [UFans.mark, hx],
        one_mul, ← label_density F w]
      refine expect_congr rfl fun σ _ => ?_
      have eq : (Function.Injective (fun i => x (σ.symm i)) ∧
          ∃ v ∈ F, ∀ i j, pos v i < pos v j ↔ R (x (σ.symm i)) (x (σ.symm j))) ↔
          w.trans σ ∈ F := by
        constructor
        · rintro ⟨_, v, hv, order⟩
          have same : w.trans σ = v := by
            refine UBound.fill _ _ ∅ ?_ (by simp)
            intro i _ j _
            exact (hw (σ.symm i) (σ.symm j)).trans (order i j).symm
          rwa [same]
        · intro h
          exact ⟨fun _ _ e => σ.symm.injective (hx e), w.trans σ, h,
            fun i j => hw (σ.symm i) (σ.symm j)⟩
      exact congrArg UFans.mark (propext eq)
    have no (σ : Word n) : ¬Function.Injective (fun i => x (σ.symm i)) := by
      intro inj
      apply hx
      intro i j eq
      exact σ.injective (inj (a₁ := σ i) (a₂ := σ j) (by simpa using eq))
    simp [f, M, no, UFans.mark, hx]
  calc
    _ = 𝔼 σ : Word n, 𝔼 x, f σ x := by simp only [law, Fintype.expect_const, M]
    _ = 𝔼 x, 𝔼 σ : Word n, f σ x := expect_comm _ _ _
    _ = _ := by simp only [orbit, ← expect_mul]

private lemma hit_mass (F : Fam n) :
    (𝔼 x : Fin n → ZMod N, UFans.mark (hit F x)) =
      (𝔼 x : Fin n → ZMod N, UFans.mark (Function.Injective x)) *
        (F.card / (n.factorial : ℝ)) := by
  refine order_mass F (fun a b : ZMod N => a.val < b.val) ?_
  intro x hx
  exact UChart.order_of_positions (fun i => (x i).val) ((ZMod.val_injective N).comp hx)

private lemma back_mass (F : Fam n) :
    (𝔼 x : Fin n → ZMod N, UFans.mark (back F x)) =
      (𝔼 x : Fin n → ZMod N, UFans.mark (Function.Injective x)) *
        (F.card / (n.factorial : ℝ)) := by
  refine order_mass F (fun a b : ZMod N => b.val < a.val) ?_
  intro x hx
  obtain ⟨w, hw⟩ :=
    UChart.order_of_positions (fun i => (x i).val) ((ZMod.val_injective N).comp hx)
  refine ⟨Fin.revPerm.trans w, fun i j => ?_⟩
  exact Fin.rev_lt_rev.trans (hw j i)

lemma zero (F : Fam n) : ∑ x : Fin n → ZMod N, sg F x = 0 := by
  rw [← Fintype.card_mul_expect (fun x : Fin n → ZMod N => sg F x)]
  simp only [sg, expect_sub_distrib, hit_mass, back_mass, sub_self, mul_zero]

lemma mass (F : Fam n) (dis : ∀ x : Fin n → ZMod N, hit F x → ¬back F x) :
    2 * (1 - (n:ℝ)^2/N) * ((F.card:ℝ)/n.factorial) ≤ 𝔼 x : Fin n → ZMod N, sg F x ^ 2 := by
  have sq (x : Fin n → ZMod N) :
      sg F x ^ 2 = UFans.mark (hit F x) + UFans.mark (back F x) := by
    by_cases h : hit F x
    · simp [sg, UFans.mark, h, dis x h]
    by_cases g : back F x <;> norm_num [sg, UFans.mark, h, g]
  have bound := UFans.iid_inj (ι := Fin n) (A := ZMod N)
  rw [Fintype.card_fin, ZMod.card] at bound
  simp only [sq, expect_add_distrib, hit_mass, back_mass]
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by norm_num))
    (by positivity)

end UCube

open Finset
open scoped BigOperators
namespace UCube
noncomputable section

variable {I X A : Type} [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
  [Fintype A] [Nonempty A] {n : ℕ}

omit [Nonempty X] in
private lemma consMean (g : (Fin (n+1) → X) → ℝ) :
    (𝔼 w, g w) = 𝔼 a, 𝔼 x, g (Fin.cons a x) := by
  let e : X × (Fin n → X) ≃ (Fin (n+1) → X) :=
    Fin.consEquiv (fun _ : Fin (n+1) => X)
  calc
    _ = 𝔼 z : X × (Fin n → X), g (Fin.cons z.1 z.2) :=
      (Fintype.expect_equiv e (fun z => g (Fin.cons z.1 z.2)) g (fun _ => rfl)).symm
    _ = _ := by simpa using expect_product univ univ (fun z : X × (Fin n → X) => g (Fin.cons z.1 z.2))

def sample (R : I → A → Fin 2 → X) (i : I) (x : Fin n → A)
    (b : Fin n → Fin 2) : Fin n → X := fun j => R i (x j) (b j)

omit [Fintype I] [Nonempty I] [Fintype X] [Nonempty X] [Fintype A] [Nonempty A] in
private lemma atHead (R : I → A → Fin 2 → X) (i : I) (x : Fin n → A)
    (b : Fin n → Fin 2) (z : A) (u : Fin 2) :
    sample R i (Fin.cons z x) (Fin.cons u b) = Fin.cons (R i z u) (sample R i x b) := by
  funext j
  cases j using Fin.cases <;> simp [sample]

def uniformLaw (R : I → A → Fin 2 → X) : Prop :=
  ∀ (i : I) (f : X → ℝ), (𝔼 z, 𝔼 u, f (R i z u)) = 𝔼 y, f y

omit [Fintype I] [Nonempty I] in
lemma uniformAll {R : I → A → Fin 2 → X} (u : uniformLaw R)
    (i : I) (f : (Fin n → X) → ℝ) :
    (𝔼 x, 𝔼 b, f (sample R i x b)) = 𝔼 y, f y := by
  induction n with
  | zero =>
    have c (y : Fin 0 → X) : f y = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    simp only [c,Fintype.expect_const]
  | succ n ih =>
    rw [consMean,consMean f]
    simp_rw [consMean (n:=n) (X:=Fin 2), atHead]
    have eq (z : A) : (𝔼 x : Fin n → A, 𝔼 t : Fin 2, 𝔼 b,
        f (Fin.cons (R i z t) (sample R i x b))) =
        𝔼 t, 𝔼 y, f (Fin.cons (R i z t) y) := by
      rw [expect_comm]
      exact expect_congr rfl (fun t _ => ih (fun y => f (Fin.cons (R i z t) y)))
    simp_rw [eq]
    exact u i (fun a => 𝔼 y, f (Fin.cons a y))

private lemma square_mean (h : A → ℝ) : (𝔼 x, h x)^2 ≤ 𝔼 x, (h x)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ h (fun _ => 1)

private lemma split_mean (B : A → ℝ) (k : ℝ) (h : (𝔼 z, B z) = k) :
    (𝔼 z, (B z)^2) = k^2 + 𝔼 z, (B z-k)^2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
    Fintype.expect_const, h]
  ring

def rate (R : I → A → Fin 2 → X) : Prop :=
  ∀ (f : X → ℝ), (𝔼 x, f x) = 0 →
    3 * (𝔼 i, 𝔼 z, (𝔼 b, f (R i z b))^2) ≤ 2 * (𝔼 y, (f y)^2)

omit [Fintype I] [Nonempty I] in
private lemma step {R : I → A → Fin 2 → X} (u : uniformLaw R) (i : I)
    (f : (Fin (n+1) → X) → ℝ) (m : (Fin n → X) → ℝ)
    (hm : ∀ y, (𝔼 t, f (Fin.cons t y)) = m y) :
    (𝔼 x, (𝔼 b, f (sample R i x b))^2) ≤
    (𝔼 x, (𝔼 b, m (sample R i x b))^2) +
      𝔼 y, 𝔼 z, (𝔼 t, (f (Fin.cons (R i z t) y) - m y))^2 := by
  let G (z : A) (y : Fin n → X) := 𝔼 t, f (Fin.cons (R i z t) y)
  have gm (y : Fin n → X) : (𝔼 z, G z y) = m y :=
    (u i (fun t => f (Fin.cons t y))).trans (hm y)
  let U (x : Fin n → A) := 𝔼 b, m (sample R i x b)
  let H (x : Fin n → A) (z : A) := 𝔼 b, G z (sample R i x b)
  have eh (x : Fin n → A) : (𝔼 z, H x z) = U x := by
    unfold H
    rw [expect_comm]
    exact expect_congr rfl fun b _ => gm _
  have e (x : Fin n → A) (z : A) :
      (𝔼 b, f (sample R i (Fin.cons z x) b)) = H x z := by
    rw [consMean]
    simp_rw [atHead]
    exact expect_comm _ _ _
  let v (y : Fin n → X) := 𝔼 z, (G z y - m y)^2
  have ev : (𝔼 y, 𝔼 z, (𝔼 t, (f (Fin.cons (R i z t) y)-m y))^2) =
      𝔼 x, 𝔼 b, v (sample R i x b) := by
    rw [uniformAll u i v]
    simp only [expect_sub_distrib,Fintype.expect_const,v,G]
  rw [consMean,expect_comm,ev,← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  simp_rw [e]
  rw [split_mean (H x) (U x) (eh x)]
  apply add_le_add le_rfl
  unfold v
  rw [expect_comm univ univ (fun b z => (G z (sample R i x b)-m (sample R i x b))^2)]
  exact expect_le_expect fun z _ => by
    simpa only [expect_sub_distrib,H,U] using
      square_mean (fun b => G z (sample R i x b) - m (sample R i x b))

omit [Nonempty I] in
lemma lift_rate {R : I → A → Fin 2 → X} (u : uniformLaw R) (r : rate R)
    (f : (Fin n → X) → ℝ) (zero : (𝔼 x, f x) = 0) :
    3 * (𝔼 i, 𝔼 x, (𝔼 b, f (sample R i x b))^2) ≤ 2 * (𝔼 y, (f y)^2) := by
  induction n with
  | zero =>
    have e (x : Fin 0 → X) : f x = 0 := by
      calc
        _ = 𝔼 _y : Fin 0 → X, f x := (Fintype.expect_const _).symm
        _ = 𝔼 y, f y := expect_congr rfl fun y _ => congrArg f (Subsingleton.elim x y)
        _ = _ := zero
    simp [e]
  | succ n ih =>
    let m (y : Fin n → X) := 𝔼 t, f (Fin.cons t y)
    have mz : (𝔼 y, m y) = 0 := by rw [consMean,expect_comm] at zero; exact zero
    have k (y : Fin n → X) := r (fun t => f (Fin.cons t y) - m y)
      (by rw [expect_sub_distrib,Fintype.expect_const]; exact sub_self _)
    have hk := expect_le_expect (s:=univ) fun y _ => k y
    rw [← mul_expect,← mul_expect,expect_comm] at hk
    have j := expect_le_expect (s:=univ) fun i _ => step u i f m (fun _ => rfl)
    rw [expect_add_distrib] at j
    have e : (𝔼 y, (f y)^2) = (𝔼 y, (m y)^2) +
        𝔼 y, 𝔼 t, (f (Fin.cons t y) - m y)^2 := by
      rw [consMean, expect_comm, ← expect_add_distrib]
      exact expect_congr rfl fun y _ => split_mean (fun t => f (Fin.cons t y)) (m y) rfl
    rw [e]
    linarith only [ih m mz,hk,j]

end
end UCube

open Finset
open scoped BigOperators Classical
namespace UCube
noncomputable section
variable {N : ℕ} [NeZero N]

-- Short steps use both lifts of each priority. Long steps pair disjoint ends.
private def first (t x : ZMod N) := x.val + t.val < N
private def rare (t x : ZMod N) := first t x ↔ N < 2 * t.val

private lemma disj (t x : ZMod N) (a : rare t x) : ¬ rare t (x-t) := by
  intro b
  have u := ZMod.val_lt x
  have v := ZMod.val_lt (x-t)
  have c := sub_add_cancel x t
  unfold rare first at a b
  by_cases h : (x-t).val + t.val < N
  · have k := ZMod.val_add_of_lt h
    rw [c] at k
    omega
  · have k := ZMod.val_add_val_of_le (le_of_not_gt h)
    rw [c] at k
    omega

private def choose (b : Fin 2) (x y : ZMod N) := if b = 0 then x else y

private def core (t : ZMod N) (z : ZMod N × Fin 2) (b : Fin 2) :=
  choose (if rare t z.1 then z.2 else b) z.1 (z.1+t)

private def ends (t x : ZMod N) (b : Fin 2) :=
  if rare t x then choose b x (x+t) else
  if rare t (x-t) then choose b (x-t) x else x

def hop (i : ZMod N × Fin 3) (z : ZMod N × Fin 2) (b : Fin 2) : ZMod N :=
  if i.2 = 0 then ends i.1 z.1 b else core i.1 z b

private lemma twoMean (f : Fin 2 → ℝ) : (𝔼 b, f b) = (f 0+f 1)/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fin.sum_univ_two,Fintype.card_fin]
  norm_num

private lemma threeMean (f : Fin 3 → ℝ) : (𝔼 b, f b) = (f 0+f 1+f 2)/3 := by
  rw [Fintype.expect_eq_sum_div_card,Fin.sum_univ_three,Fintype.card_fin]
  norm_num

private lemma pairMean {A B : Type} [Fintype A] [Fintype B] (g : A × B → ℝ) :
    (𝔼 z, g z) = 𝔼 x, 𝔼 b, g (x,b) := by
  simpa using expect_product univ univ g

private lemma moved (t : ZMod N) (f : ZMod N → ℝ) :
    (𝔼 x, f (x-t)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.subRight t) _ _ fun _ => rfl

private lemma coreLaw (t : ZMod N) (f : ZMod N → ℝ) :
    (𝔼 z, 𝔼 b, f (core t z b)) = 𝔼 x, f x := by
  have e (x : ZMod N) :
      (𝔼 u, 𝔼 b, f (core t (x,u) b)) = (f x+f (x+t))/2 := by
    by_cases h : rare t x <;> simp [twoMean,core,choose,h]
  have e' : (𝔼 x, f (x+t)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addRight t) _ _ fun _ => rfl
  rw [pairMean]
  simp_rw [e]
  simp only [div_eq_mul_inv,← expect_mul,expect_add_distrib,e']
  ring

private lemma endsLaw (t : ZMod N) (f : ZMod N → ℝ) :
    (𝔼 x, 𝔼 b, f (ends t x b)) = 𝔼 x, f x := by
  let g (x : ZMod N) := if rare t x then (f (x+t)-f x)/2 else 0
  have e (x : ZMod N) : (𝔼 b, f (ends t x b)) = f x + g x - g (x-t) := by
    rw [twoMean]
    by_cases h : rare t x
    · simp [ends,h,g,disj _ _ h,choose]; ring
    · by_cases p : rare t (x-t) <;> simp [ends,h,p,g,choose]; ring
  simp_rw [e]
  rw [expect_sub_distrib,expect_add_distrib,moved t g]
  ring

lemma hopLaw (i : ZMod N × Fin 3) (f : ZMod N → ℝ) :
    (𝔼 z, 𝔼 b, f (hop i z b)) = 𝔼 x, f x := by
  by_cases h : i.2 = 0
  · simp only [hop,if_pos h]
    rw [pairMean]
    simp only [Fintype.expect_const,endsLaw]
  · simp only [hop,if_neg h,coreLaw]

private def diff (f : ZMod N → ℝ) (k : Fin 2 → ZMod N) : ℝ :=
  (f (k 0) - f (k 1))^2

private lemma pairCost (t : ZMod N) (f : ZMod N → ℝ) :
    (𝔼 j : Fin 3, 𝔼 z, diff f (hop (t,j) z)) =
    (2/3:ℝ) * (𝔼 x, (f x - f (x+t))^2) := by
  let g (x : ZMod N) := if rare t x then (f x - f (x+t))^2 else 0
  have e (x : ZMod N) :
      diff f (ends t x) = g x + g (x-t) := by
    by_cases h : rare t x
    · simp [diff,ends,h,g,disj _ _ h,choose]
    · by_cases p : rare t (x-t) <;> simp [diff,ends,h,p,g,choose]
  have c (x : ZMod N) (u : Fin 2) :
      diff f (core t (x,u)) = (f x - f (x+t))^2 - g x := by
    by_cases h : rare t x <;> simp [diff,core,g,choose,h]
  rw [threeMean]
  have a (z : ZMod N × Fin 2) : hop (t,0) z = ends t z.1 := by funext b; simp [hop]
  have b (z : ZMod N × Fin 2) : hop (t,1) z = core t z := by funext v; simp [hop]
  have d (z : ZMod N × Fin 2) : hop (t,2) z = core t z := by funext v; simp [hop]
  simp only [pairMean (B:=Fin 2),a,b,d,e,c,Fintype.expect_const,
    expect_add_distrib,expect_sub_distrib,moved t g]
  ring

private lemma cost (f : ZMod N → ℝ) (hz : (𝔼 x, f x) = 0) :
    (𝔼 i : ZMod N × Fin 3, 𝔼 z, diff f (hop i z)) =
    (4/3:ℝ) * (𝔼 x, (f x)^2) := by
  have a (x : ZMod N) : (𝔼 t, f (x+t)) = 0 :=
    (Fintype.expect_equiv (Equiv.addLeft x) _ f fun _ => rfl).trans hz
  have b (x : ZMod N) : (𝔼 t, f (x+t)^2) = 𝔼 t, f t ^ 2 :=
    Fintype.expect_equiv (Equiv.addLeft x) _ (fun y => f y ^ 2) fun _ => rfl
  rw [pairMean]
  simp_rw [pairCost]
  rw [← mul_expect,expect_comm]
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← mul_expect,
    Fintype.expect_const,a,b,mul_zero,sub_zero]
  ring

lemma hopRate (f : ZMod N → ℝ) (hz : (𝔼 x, f x) = 0) :
    3 * (𝔼 i : ZMod N × Fin 3, 𝔼 z, (𝔼 b, f (hop i z b))^2) ≤
      2 * (𝔼 x, (f x)^2) := by
  have e (i : ZMod N × Fin 3) (z : ZMod N × Fin 2) :
      (𝔼 b, f (hop i z b))^2 = (𝔼 b, (f (hop i z b))^2) - (1/4:ℝ)*diff f (hop i z) := by
    rw [twoMean,twoMean,diff]; ring
  have l := fun i => hopLaw i (fun x => (f x)^2)
  simp only [e,expect_sub_distrib,← mul_expect,l,Fintype.expect_const,cost f hz]
  exact le_of_eq (by ring)

end
end UCube

namespace UCube
variable {n N : ℕ} [NeZero N]

-- glue start
private lemma opposite (hn : 3 ≤ n) {F : Fam n} (ha : Anti F (n-3))
    {x y : Fin n → ZMod N} (C : Fin n → Prop)
    (same : ∀ i j, (C i ↔ C j) → ((x i).val < (x j).val ↔ (y i).val < (y j).val))
    (hx : hit F x) (hy : back F y) : False := by
  obtain ⟨xi,a,af,ax⟩ := hx
  obtain ⟨_,b,bf,by'⟩ := hy
  have small : ulam_lcs n a b ≤ 2 := by
    apply Finset.sup_le
    intro S hS
    have hs : Same a b S := by
      simpa only [Same,pos,Fin.lt_def] using (mem_filter.mp hS).2
    have inj : Set.InjOn (fun i => decide (C i)) (S : Set (Fin n)) := by
      intro i hi j hj h
      have q : C i ↔ C j := by simpa using h
      have f : (y i).val < (y j).val ↔ (y j).val < (y i).val :=
        (same i j q).symm.trans ((ax i j).symm.trans ((hs i hi j hj).trans (by' i j)))
      apply xi
      apply ZMod.val_injective
      have g := same i j q
      have k := same j i q.symm
      omega
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp)
  exact (show ¬ n - (n-3) ≤ ulam_lcs n a b by omega) (ha _ af _ bf)

private lemma consistent (hn : 3 ≤ n) {F : Fam n} (ha : Anti F (n-3))
    (x : Fin n → ZMod N) (hx : hit F x) (hy : back F x) : False :=
  opposite hn ha (fun _ => True) (fun _ _ _ => Iff.rfl) hx hy

omit [NeZero N] in
private lemma values (F : Fam n) (x : Fin n → ZMod N) :
    sg F x = 0 ∨ sg F x = 1 ∨ sg F x = -1 := by
  unfold sg UFans.mark
  split_ifs <;> norm_num

end UCube

namespace UCube
open Finset UBound
open scoped Classical
variable {n N : ℕ} [NeZero N]

private def lane (i : ZMod N × Fin 3) (x : ZMod N) : Prop :=
  rare i.1 x ↔ i.2 = 0

omit [NeZero N] in
private lemma hop_pair (i : ZMod N × Fin 3) (z : ZMod N × Fin 2)
    (u v : Fin 2) (hu : u ≤ v) (h : hop i z u ≠ hop i z v) :
    hop i z v = hop i z u + i.1 ∧ lane i (hop i z u) := by
  have bits : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
  obtain ⟨rfl,rfl⟩ := bits u v hu (fun e => h (congrArg (hop i z) e))
  by_cases c : i.2 = 0
  · by_cases a : rare i.1 z.1
    · simp [hop,c,ends,a,choose,lane]
    · by_cases b : rare i.1 (z.1 - i.1)
      · simp [hop,c,ends,a,b,choose,lane]
      · simp [hop,c,ends,a,b] at h
  · by_cases a : rare i.1 z.1
    · simp [hop,c,core,a] at h
    · simp [hop,c,core,a,choose,lane]

private lemma lane_ord (i : ZMod N × Fin 3) (x y : ZMod N)
    (h : lane i x) (g : lane i y) :
    x.val < y.val ↔ (x + i.1).val < (y + i.1).val := by
  unfold lane rare first at h g
  by_cases a : x.val + i.1.val < N
  · have b : y.val + i.1.val < N := by tauto
    rw [ZMod.val_add_of_lt a, ZMod.val_add_of_lt b]
    omega
  · have b : ¬ y.val + i.1.val < N := by tauto
    have u := ZMod.val_add_val_of_le (le_of_not_gt a)
    have v := ZMod.val_add_val_of_le (le_of_not_gt b)
    omega

private lemma comparables (hn : 3 ≤ n) {F : Fam n} (ha : Anti F (n-3))
    (i : ZMod N × Fin 3) (z : Fin n → ZMod N × Fin 2)
    (c d : Fin n → Fin 2) (h : c ≤ d) :
    sg F (sample hop i z c) * sg F (sample hop i z d) ≠ -1 := by
  let x := sample hop i z c
  let y := sample hop i z d
  let C (j : Fin n) := x j ≠ y j
  have rule (j : Fin n) (a : C j) : y j = x j + i.1 ∧ lane i (x j) :=
    hop_pair i (z j) (c j) (d j) (h j) a
  have same (j k : Fin n) (q : C j ↔ C k) :
      (x j).val < (x k).val ↔ (y j).val < (y k).val := by
    by_cases a : C j
    · have b := q.mp a
      rw [(rule j a).1,(rule k b).1]
      exact lane_ord _ _ _ (rule j a).2 (rule k b).2
    · have b := mt q.mpr a
      unfold C at a b
      rw [not_ne_iff.mp a,not_ne_iff.mp b]
  have no := opposite (x:=x) (y:=y) hn ha C same
  have no' := opposite (x:=y) (y:=x) hn ha C (fun j k t => (same j k t).symm)
  change sg F x * sg F y ≠ -1
  unfold sg UFans.mark
  split_ifs <;> norm_num <;> tauto

private lemma grid_bound (hn : 3 ≤ n) {F : Fam n} (ha : Anti F (n-3)) :
    4 * (𝔼 x : (Fin n → ZMod N), (sg F x)^2) ≤ 3 := by
  have u : uniformLaw (hop (N:=N)) := hopLaw
  have r : rate (hop (N:=N)) := hopRate
  have center : (𝔼 x : (Fin n → ZMod N), sg F x) = 0 := by
    rw [Fintype.expect_eq_sum_div_card,zero,zero_div]
  have run := lift_rate u r (sg F) center
  have each (i : ZMod N × Fin 3) :
      2 * (𝔼 x : (Fin n → ZMod N), (sg F x)^2) ≤
      1 + 𝔼 z, (𝔼 c, sg F (sample hop i z c))^2 := by
    have a := expect_le_expect (s:=univ) (fun z _ =>
      signed (fun c => sg F (sample hop i z c)) (fun _ => values _ _) (comparables hn ha i z))
    rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at a
    exact (congrArg (fun w : ℝ => 2 * w) (uniformAll u i (fun x => (sg F x)^2)).symm).le.trans a
  have full := expect_le_expect (s:=univ) (fun i _ => each i)
  rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_const] at full
  linarith only [full,run]
end UCube

theorem ulam_triple_density_bound {n : ℕ} (hn : 3 ≤ n) (F : UBound.Fam n)
    (ha : UBound.Anti F (n-3)) : 8 * F.card ≤ 3 * n.factorial := by
  let N := 8 * n^2 * F.card + 1
  have Np : 0 < N := by unfold N; omega
  let _nz : NeZero N := ⟨Np.ne'⟩
  have NN : (0:ℝ) < N := by exact_mod_cast Np
  have bb : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have l := (mul_le_mul_of_nonneg_left
    (UCube.mass F (UCube.consistent (N:=N) hn ha)) (by norm_num : (0:ℝ) ≤ 4)).trans
      (UCube.grid_bound hn ha)
  field_simp at l
  by_contra bad
  have m : (3:ℝ) * n.factorial + 1 ≤ 8 * F.card := by
    exact_mod_cast (show 3 * n.factorial + 1 ≤ 8 * F.card by omega)
  have eq : (N:ℝ) = 8 * (n:ℝ)^2 * F.card + 1 := by simp [N]
  nlinarith only [l,eq,mul_le_mul_of_nonneg_right m NN.le]
