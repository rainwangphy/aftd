import AFTD.Prelude

/-!
# max_sum_matching_slice_lift

Topic: combinatorics   Node: cfe8db1571c5

Provenance: helper lemma. Construction for the refutation of OP-4871. Adapt the all-distances check of op462_coords65_diameter_squared_le and the centred coordinates of hypermetric_two_level_log_sum. Experiments 102241, 102326 and 102418.

For n at least three, a map h from Fin n to Fin m and R at least n, there is a real normed space of dimension n−1+m and an injectively labelled family of n pairs with lengths 2R, all distances at most 2R, and distances strictly below 2R between endpoints assigned different heights by h if R exceeds n. Every point has distance at least 2n−2 to some midpoint.
-/

theorem max_sum_matching_slice_lift (n m : ℕ) (hn : 3 ≤ n) (h : Fin n → Fin m)
    (R : ℝ) (hr : (n : ℝ) ≤ R) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E), Module.finrank ℝ E = n - 1 + m ∧
      ∃ p : Fin n × Bool → E, Function.Injective p ∧
        (∀ i, ‖p (i,false) - p (i,true)‖ = 2 * R) ∧
        (∀ a b, ‖p a - p b‖ ≤ 2 * R) ∧
        (∀ a b, h a.1 ≠ h b.1 → (n : ℝ) < R → ‖p a - p b‖ < 2 * R) ∧
        (∀ z : E, ∃ i, 2 * (n : ℝ) - 2 ≤
          ‖z - (1 / 2 : ℝ) • (p (i,false) + p (i,true))‖) := by
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have rp : 0 < R := by linarith
  let s : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ j, v j
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have sur : Function.Surjective s := by
    intro r
    let i : Fin n := ⟨0,by omega⟩
    refine ⟨fun j => if j = i then r else 0, ?_⟩
    change (∑ j : Fin n, if j = i then r else 0) = r
    simp
  have dim := s.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at dim
  let E := s.ker × (Fin m → ℝ)
  refine ⟨E, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · dsimp only [E]
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  let c : Fin n → s.ker := fun i =>
    ⟨fun j => (if j = i then 2 * (n : ℝ) else 0) - 2, by
      change (∑ j : Fin n, ((if j = i then 2 * (n : ℝ) else 0) - 2)) = 0
      simp [Finset.sum_sub_distrib]
      ring⟩
  have ci : Function.Injective c := by
    intro i j e
    by_contra hij
    have eq := congrArg (fun x : s.ker => x.val i) e
    simp [c,hij] at eq
    omega
  have cd (i j : Fin n) : ‖c i - c j‖ ≤ 2 * (n : ℝ) := by
    rw [Submodule.coe_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))).mpr
    intro k
    change ‖((if k = i then 2 * (n : ℝ) else 0) - 2) -
      ((if k = j then 2 * (n : ℝ) else 0) - 2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    split_ifs <;> constructor <;> linarith
  let v : Fin n × Bool → Fin m → ℝ :=
    fun a k => if k = h a.1 then (if a.2 then R else -R) else 0
  let p : Fin n × Bool → E := fun a => (c a.1,v a)
  have vd (a b : Fin n × Bool) : ‖v a - v b‖ ≤ 2 * R := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * R)).mpr
    intro k
    simp only [Pi.sub_apply, v, Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> linarith
  have diam (a b : Fin n × Bool) : ‖p a - p b‖ ≤ 2 * R := by
    rw [Prod.norm_def]
    exact max_le ((cd a.1 b.1).trans (by linarith)) (vd a b)
  have edges (i : Fin n) : ‖p (i,false) - p (i,true)‖ = 2 * R := by
    apply le_antisymm (diam _ _)
    rw [Prod.norm_def]
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (norm_le_pi_norm (v (i,false) - v (i,true)) (h i))
    simp [v,Real.norm_eq_abs]
    linarith [neg_le_abs (-R - R)]
  refine ⟨p, ?_, edges, diam, ?_, ?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have h' : i = j := ci (congrArg Prod.fst eq)
    subst j
    have g := edges i
    cases a <;> cases b
    · rfl
    · rw [eq,sub_self,norm_zero] at g
      linarith
    · rw [eq,sub_self,norm_zero] at g
      linarith
    · rfl
  · intro a b ne lt
    rw [Prod.norm_def]
    apply max_lt ((cd a.1 b.1).trans_lt (by linarith))
    suffices ‖v a - v b‖ ≤ R by exact this.trans_lt (by linarith)
    apply (pi_norm_le_iff_of_nonneg rp.le).mpr
    intro k
    simp only [Pi.sub_apply,v,Real.norm_eq_abs,abs_le]
    by_cases e : k = h a.1
    · rw [if_pos e, if_neg (show k ≠ h b.1 by rwa [e])]
      split_ifs <;> constructor <;> linarith
    · rw [if_neg e]
      split_ifs <;> constructor <;> linarith
  · intro z
    have sm : ∑ i : Fin n, z.1.val i = 0 := z.1.property
    obtain ⟨i,hi⟩ : ∃ i : Fin n, z.1.val i ≤ 0 := by
      by_contra! pos
      have hb := Finset.sum_pos (s:=Finset.univ) (fun j _ => pos j)
        ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
      exact hb.ne' sm
    refine ⟨i, ?_⟩
    rw [Prod.norm_def]
    refine le_trans ?_ (le_max_left _ _)
    rw [Submodule.coe_norm]
    refine le_trans ?_ (norm_le_pi_norm _ i)
    change 2 * (n : ℝ) - 2 ≤ ‖z.1.val i - (1 / 2 : ℝ) * ((c i).val i + (c i).val i)‖
    simp only [c, if_true, Real.norm_eq_abs]
    exact le_trans (by linarith) (neg_le_abs _)
