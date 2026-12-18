import AFTD.Prelude

/-!
# op3440_primitive_split_lift

Topic: graphs   Node: 2711596f9323

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1. Internal inversion-graph test for op3440_positive_rank_simple_forced. See the plane count in op3440_uniform_plane_identity and experiments 67323, 67337, 67348 and 67353. No claim that the source states the binary test.

For any symmetric zero-diagonal binary matrix G of order at least three, put F(x,y) at i equal to the sum over j of G(i,j) times x(i)y(j)+y(i)x(j). A primitive vector x is nonzero with kernel of F(x,·) equal to {0,x}. Assume G and its off-diagonal complement have the same primitive vectors, all of even weight. Every primitive vector x admits an even solution b of F(x,b)=x.
-/

def op3440_primitive_split_lift_weightHom (n : ℕ) : (Fin n → ZMod 2) →+ ZMod 2 where
  toFun := fun x => ∑ i, x i
  map_zero' := by simp
  map_add' := fun x y => by simp [Finset.sum_add_distrib]

def op3440_primitive_split_lift_F_hom {n : ℕ} (G : Fin n → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →+ (Fin n → ZMod 2) where
  toFun := fun y i => ∑ j, G i j * (x i * y j + y i * x j)
  map_zero' := by
    ext i
    simp
  map_add' := fun y₁ y₂ => by
    ext i
    simp only [Pi.add_apply]
    have h : ∀ j, G i j * (x i * (y₁ j + y₂ j) + (y₁ i + y₂ i) * x j) =
        G i j * (x i * y₁ j + y₁ i * x j) + G i j * (x i * y₂ j + y₂ i * x j) := by
      intro j
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib]

theorem op3440_primitive_split_lift_card_range_mul_card_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) :
    Nat.card φ.range * Nat.card φ.ker = Nat.card G := by
  have e := QuotientAddGroup.quotientKerEquivRange φ
  rw [← Nat.card_congr e.toEquiv]
  rw [← AddSubgroup.index_eq_card]
  rw [mul_comm]
  exact φ.ker.card_mul_index

lemma op3440_primitive_split_lift_F_hom_range_le_ker {n : ℕ} (G : Fin n → Fin n → ZMod 2) (hG_symm : ∀ i j, G i j = G j i)
    (x : Fin n → ZMod 2) (y : Fin n → ZMod 2) :
    op3440_primitive_split_lift_weightHom n (op3440_primitive_split_lift_F_hom G x y) = 0 := by
  dsimp [op3440_primitive_split_lift_weightHom, op3440_primitive_split_lift_F_hom]
  have h1 : (∑ i, ∑ j, G i j * (x i * y j + y i * x j)) =
      (∑ i, ∑ j, G i j * (x i * y j)) + (∑ i, ∑ j, G i j * (y i * x j)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1]
  have h2 : (∑ i, ∑ j, G i j * (y i * x j)) = (∑ i, ∑ j, G i j * (x i * y j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hG_symm j i]
    ring
  rw [h2, CharTwo.add_self_eq_zero]

lemma op3440_primitive_split_lift_weightHom_surjective {n : ℕ} (hn : 3 ≤ n) :
    Function.Surjective (op3440_primitive_split_lift_weightHom n) := by
  intro z
  fin_cases z
  · exact ⟨0, map_zero (op3440_primitive_split_lift_weightHom n)⟩
  · have h0 : 0 < n := by omega
    let i0 : Fin n := ⟨0, h0⟩
    refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
    change (∑ i, if i = i0 then (1 : ZMod 2) else 0) = 1
    rw [Finset.sum_ite_eq']
    simp

lemma op3440_primitive_split_lift_F_hom_self_zero {n : ℕ} (G : Fin n → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    op3440_primitive_split_lift_F_hom G x x = 0 := by
  ext i
  simp only [op3440_primitive_split_lift_F_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
  have : (fun j => G i j * (x i * x j + x i * x j)) = (fun _ => 0) := by
    ext j; rw [CharTwo.add_self_eq_zero, mul_zero]
  rw [this, Finset.sum_const_zero]

open scoped Classical in
theorem op3440_primitive_split_lift :
    ∀ n : ℕ, 3 ≤ n → ∀ G : Fin n → Fin n → ZMod 2,
    (∀ i, G i i = 0) → (∀ i j, G i j = G j i) →
    let F := fun (x y : Fin n → ZMod 2) (i : Fin n) =>
      ∑ j, G i j * (x i * y j + y i * x j)
    let E := fun x : Fin n → ZMod 2 => (∑ i, x i) = 0
    let P := fun x : Fin n → ZMod 2 =>
      x ≠ 0 ∧ ∀ y, F x y = 0 → y = 0 ∨ y = x
    let Q := fun x : Fin n → ZMod 2 =>
      x ≠ 0 ∧ ∀ y : Fin n → ZMod 2,
        (∀ i, F x y i + (∑ j, x j) * y i + (∑ j, y j) * x i = 0) → y = 0 ∨ y = x
    (∀ x, P x ↔ Q x) → (∀ x, P x → E x) →
    ∀ x, P x → ∃ b, E b ∧ F x b = x := by
  intro n hn G _ hG_symm F E P Q hPQ hPE x hPx
  have hEx : E x := hPE x hPx
  have hx_ne_zero : x ≠ 0 := hPx.1
  have hker_eq : ((op3440_primitive_split_lift_F_hom G x).ker : Set (Fin n → ZMod 2)) = {0, x} := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hy
      have hy2 : op3440_primitive_split_lift_F_hom G x y = 0 := hy
      exact hPx.2 y hy2
    · intro hy
      rcases hy with rfl | hyx
      · exact map_zero (op3440_primitive_split_lift_F_hom G x)
      · rw [hyx]
        exact op3440_primitive_split_lift_F_hom_self_zero G x
  have hcard_ker : Nat.card (op3440_primitive_split_lift_F_hom G x).ker = 2 := by
    change Nat.card ((op3440_primitive_split_lift_F_hom G x).ker : Set (Fin n → ZMod 2)) = 2
    rw [hker_eq, Nat.card_coe_set_eq, Set.ncard_pair hx_ne_zero.symm]
  have hcard_weight_range : Nat.card (op3440_primitive_split_lift_weightHom n).range = 2 := by
    have h_top := AddMonoidHom.range_eq_top.mpr (op3440_primitive_split_lift_weightHom_surjective hn)
    rw [h_top, AddSubgroup.card_top]
    simp
  have hcard_F_range : Nat.card (op3440_primitive_split_lift_F_hom G x).range =
      Nat.card (op3440_primitive_split_lift_weightHom n).ker := by
    have h1 := op3440_primitive_split_lift_card_range_mul_card_ker (op3440_primitive_split_lift_F_hom G x)
    have h2 := op3440_primitive_split_lift_card_range_mul_card_ker (op3440_primitive_split_lift_weightHom n)
    rw [hcard_ker] at h1
    rw [hcard_weight_range] at h2
    rw [← h2] at h1
    omega
  have h_subset : ((op3440_primitive_split_lift_F_hom G x).range : Set (Fin n → ZMod 2)) ⊆
      ((op3440_primitive_split_lift_weightHom n).ker : Set (Fin n → ZMod 2)) := by
    rintro - ⟨y, rfl⟩
    exact op3440_primitive_split_lift_F_hom_range_le_ker G hG_symm x y
  have h_set_eq : ((op3440_primitive_split_lift_F_hom G x).range : Set (Fin n → ZMod 2)) =
      ((op3440_primitive_split_lift_weightHom n).ker : Set (Fin n → ZMod 2)) := by
    refine Set.eq_of_subset_of_card_le h_subset ?_
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact le_of_eq hcard_F_range.symm
  have hx_in_ker : x ∈ ((op3440_primitive_split_lift_weightHom n).ker : Set (Fin n → ZMod 2)) := hEx
  have hx_in_range : x ∈ ((op3440_primitive_split_lift_F_hom G x).range : Set (Fin n → ZMod 2)) := by
    rw [h_set_eq]
    exact hx_in_ker
  rcases hx_in_range with ⟨y, hy⟩
  have h_Fxy : F x y = x := hy
  refine ⟨y, ?_, h_Fxy⟩
  dsimp [E]
  by_contra h_odd
  have h_sum_y : (∑ i, y i) = 1 := by
    generalize hs : (∑ i, y i) = s at h_odd ⊢
    fin_cases s
    · contradiction
    · rfl
  have hQx := (hPQ x).mp hPx
  have hQ_cond : ∀ i, F x y i + (∑ j, x j) * y i + (∑ j, y j) * x i = 0 := by
    intro i
    have h1 : F x y i = x i := congr_fun h_Fxy i
    have h2 : (∑ j, x j) = 0 := hEx
    rw [h1, h2, h_sum_y]
    ring_nf
    rw [show (2 : ZMod 2) = 0 from CharTwo.two_eq_zero, mul_zero]
  have hy_cases := hQx.2 y hQ_cond
  rcases hy_cases with rfl | rfl
  · have : (∑ i, (0 : Fin n → ZMod 2) i) = 0 := by simp
    rw [h_sum_y] at this
    exact zero_ne_one this.symm
  · rw [hEx] at h_sum_y
    exact zero_ne_one h_sum_y
