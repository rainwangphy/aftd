import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeContinuousScores
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts

/-!
# necklace_additive_shares

Topic: fair_division   Node: bcf8a69a0a7c

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Sections 1 and 6.2. Finite weighted form of the continuous necklace splitting theorem with the support property needed for rounding.

For n ordered beads, a positive number t of recipients and a positive number k of arbitrary real weight functions on these beads, there exists a nonnegative real t by n matrix y with every column summing to one. The sum over beads of a weight times the corresponding entry of a row is the same for every row, for each of the k weights. Every assignment of each bead b to a recipient i with y(i,b)>0 has at most (t−1)k transitions on the open line.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace NeckCombine
noncomputable section
open Finset
variable {n k t p : ℕ}

def split (n t k : ℕ) :=
  ∀ w : Fin k → Fin n → ℝ, ∃ y : Fin t → Fin n → ℝ,
    (∀ i b, 0 ≤ y i b) ∧ (∀ b, ∑ i, y i b = 1) ∧
    (∀ a i j, ∑ b, w a b * y i b = ∑ b, w a b * y j b) ∧
    ∀ σ : Fin n → Fin t, (∀ b, 0 < y (σ b) b) → open_necklace_cuts σ ≤ (t-1)*k

lemma prime [NeZero k] (h : p.Prime) : split n p k := by
  letI : NeZero p := ⟨h.ne_zero⟩
  letI : Fact p.Prime := ⟨h⟩
  intro w
  exact necklace_prime_continuous_scores (p := p)
    (fun a x => ∑ b, w a b * x b) (by intro a; fun_prop)

lemma constant : split n 1 k := by
  intro w
  refine ⟨fun _ _ => 1,fun _ _ => zero_le_one,by simp,fun _ _ _ => rfl,?_⟩
  intro σ _
  have e : ∀ i j, σ i = σ j := fun _ _ => Subsingleton.elim _ _
  simp [open_necklace_cuts]; intros; apply e

lemma value {α : Type} [Fintype α] (w : α → ℝ) (x : Fin t → α → ℝ)
    (hx : ∀ b, ∑ i, x i b = 1)
    (h : ∀ i j, ∑ b, w b * x i b = ∑ b, w b * x j b) (i : Fin t) :
    (t : ℝ) * (∑ b, w b * x i b) = ∑ b, w b := by
  calc
    _ = ∑ j, ∑ b, w b * x j b := by simp_rw [fun j => h j i]; simp
    _ = _ := by rw [sum_comm]; simp_rw [← mul_sum,hx,mul_one]

lemma pick {y : Fin p → Fin n → ℝ} (hy : ∀ b, ∑ i, y i b = 1) (b : Fin n) :
    ∃ i, 0 < y i b := by
  by_contra! h
  exact one_pos.not_ge ((hy b).symm.le.trans (sum_nonpos (fun i _ => h i)))

lemma project (u : Fin n → Fin t) (v : Fin t → Fin n → Fin p)
    (σ : Fin n → Fin (t*p)) (h : ∀ b, σ b = finProdFinEquiv (u b,v (u b) b)) :
    open_necklace_cuts σ ≤ open_necklace_cuts u + ∑ i, open_necklace_cuts (v i) := by
  let D := fun {r : ℕ} (z : Fin n → Fin r) => univ.filter (fun i : Fin n =>
    if h : i.val + 1 < n then z i ≠ z ⟨i.val+1,h⟩ else false)
  have sub : D σ ⊆ D u ∪ univ.biUnion (fun i => D (v i)) := by
    intro i hi
    have e := (mem_filter.mp hi).2
    split at e
    · rename_i hb
      let b : Fin n := ⟨i.val+1,hb⟩
      by_cases he : u i = u b
      · apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨u b,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        rw [dif_pos hb]
        intro h'
        apply e
        change σ i = σ b
        rw [h,h,he,h']
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by rw [dif_pos hb];exact he⟩)
    · contradiction
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

lemma compose (ht : 0 < t) (hp : 0 < p) (T : split n t k) (P : split n p k) :
    split n (t*p) k := by
  classical
  intro w
  obtain ⟨x,px,cx,ex,sx⟩ := T w
  choose y py cy ey sy using fun i => P (fun a b => w a b * x i b)
  let e : Fin (t*p) ≃ Fin t × Fin p := finProdFinEquiv.symm
  let z : Fin (t*p) → Fin n → ℝ := fun i b => x (e i).1 b * y (e i).1 (e i).2 b
  have comp (i : Fin t) (j : Fin p) (b) : z (finProdFinEquiv (i,j)) b = x i b * y i j b := by
    simp only [z,e,Equiv.symm_apply_apply]
  have mass (a : Fin k) (i : Fin (t*p)) :
      (p:ℝ) * (∑ b, w a b * z i b) = ∑ b, w a b * x (e i).1 b := by
    simp only [z, ← mul_assoc]
    exact value _ _ (cy _) (ey _ a) _
  refine ⟨z,fun i b => mul_nonneg (px _ _) (py _ _ _),?_,?_,?_⟩
  · intro b
    rw [← Equiv.sum_comp (finProdFinEquiv (m := t) (n := p)) (fun i => z i b),Fintype.sum_prod_type]
    simp_rw [comp,← mul_sum,cy,mul_one,cx]
  · intro a i j
    exact mul_left_cancel₀ (by positivity : (p:ℝ) ≠ 0)
      ((mass a i).trans ((ex _ _ _).trans (mass a j).symm))
  · intro σ hσ
    let u := fun b => (e (σ b)).1
    let r := fun b => (e (σ b)).2
    have hu (b) : 0 < x (u b) b := pos_of_mul_pos_left (hσ b) (py _ _ _)
    have hr (b) : 0 < y (u b) (r b) b := pos_of_mul_pos_right (hσ b) (px _ _)
    choose d hd using fun i b => pick (cy i) b
    let v := fun i b => if u b = i then r b else d i b
    have hv (i b) : 0 < y i (v i b) b := by
      by_cases hi : u b = i
      · subst i; simpa [v] using hr b
      · simpa [v,hi] using hd i b
    have proj (b) : σ b = finProdFinEquiv (u b, v (u b) b) := by
      simp only [v,if_true,u,r,e,Prod.mk.eta,Equiv.apply_symm_apply]
    refine (project u v σ proj).trans ((Nat.add_le_add (sx u hu)
      (sum_le_sum fun i _ => sy i (v i) (hv i))).trans ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [← Nat.mul_assoc,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have := Nat.le_mul_of_pos_right t hp
    omega

lemma all (n k : ℕ) [NeZero k] (t : ℕ) (ht : 0 < t) : split n t k := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t = 1
    · subst t; exact constant
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨q,hq⟩ := hd
    rw [Nat.mul_comm] at hq
    subst t
    have pos : 0 < q := Nat.pos_of_mul_pos_right ht
    have lt : q < q*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt pos
    exact compose pos hp.pos (ih _ lt pos) (prime hp)

end
end NeckCombine

open Finset in
theorem necklace_additive_shares {n t k : ℕ} [NeZero k] (ht : 0 < t)
    (w : Fin k → Fin n → ℝ) :
    ∃ y : Fin t → Fin n → ℝ, (∀ i b, 0 ≤ y i b) ∧ (∀ b, ∑ i, y i b = 1) ∧
      (∀ a i j, ∑ b, w a b * y i b = ∑ b, w a b * y j b) ∧
      ∀ σ : Fin n → Fin t, (∀ b, 0 < y (σ b) b) →
        open_necklace_cuts σ ≤ (t-1)*k := by
  exact NeckCombine.all n k t ht w
