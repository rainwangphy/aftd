import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedMultigraph
import AFTD.Kb.Tcs.IsDirectedWalk
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# dm_integral_flow_bound_balanced_demand

Topic: combinatorics   Node: ed055034dd44

Provenance: formalization of a published result. Source: arXiv:2612.05172, Lemma 5.1 -- Asymptotically Sharp Bounds for Zero-Cyclic Equalization of Binary Words

Let G = (V, E) be a strongly connected directed multigraph on a finite vertex set V, and let d : V → ℤ be an integer demand vector with sum zero. Defining the total demand by D = ∑_{i ∈ V, d i > 0} d i, there exists a nonnegative integral flow f : E → ℕ with demand vector d whose total flow satisfies ∑_{e ∈ E} f e ≤ D * (|V| - 1).
-/

theorem dm_integral_flow_bound_balanced_demand_walk_append {V E : Type*} {G : DirectedMultigraph V E} {u v w : V} {p1 p2 : List E}
    (h1 : IsDirectedWalk G u v p1) (h2 : IsDirectedWalk G v w p2) :
    IsDirectedWalk G u w (p1 ++ p2) := by
  induction h1 with
  | nil => exact h2
  | cons e p he_src he_tgt hp ih =>
    simp only [List.cons_append]
    exact IsDirectedWalk.cons e (p ++ p2) he_src he_tgt (ih h2)

theorem dm_integral_flow_bound_balanced_demand_walk_take_drop {V E : Type*} {G : DirectedMultigraph V E} {u v : V} {p : List E}
    (hp : IsDirectedWalk G u v p) (i : ℕ) (hi : i ≤ p.length) :
    ∃ w : V, IsDirectedWalk G u w (p.take i) ∧ IsDirectedWalk G w v (p.drop i) := by
  induction i generalizing u p with
  | zero =>
    refine ⟨u, IsDirectedWalk.nil u, ?_⟩
    simpa using hp
  | succ i ih =>
    cases hp with
    | nil =>
      simp at hi
    | cons e p he_src he_tgt hp =>
      have hi' : i ≤ p.length := by simpa using hi
      obtain ⟨w, hw1, hw2⟩ := ih hp hi'
      refine ⟨w, ?_, ?_⟩
      · rw [List.take_succ_cons]
        exact IsDirectedWalk.cons e (p.take i) he_src he_tgt hw1
      · rw [List.drop_succ_cons]
        exact hw2

lemma dm_integral_flow_bound_balanced_demand_exists_shorter_walk {V E : Type*} [Fintype V] (G : DirectedMultigraph V E)
    {u v : V} {p : List E} (hp : IsDirectedWalk G u v p) (hlen : Fintype.card V ≤ p.length) :
    ∃ p' : List E, IsDirectedWalk G u v p' ∧ p'.length < p.length := by
  classical
  let vert (i : Fin (p.length + 1)) : V :=
    Classical.choose (dm_integral_flow_bound_balanced_demand_walk_take_drop hp i.1 (Nat.le_of_lt_succ i.2))
  have h_card : Fintype.card V < Fintype.card (Fin (p.length + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, h_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt vert h_card
  dsimp [vert] at h_eq
  have hi_le : i ≤ p.length := Nat.le_of_lt_succ hi
  have hj_le : j ≤ p.length := Nat.le_of_lt_succ hj
  obtain ⟨hwi1, hwi2⟩ := Classical.choose_spec (dm_integral_flow_bound_balanced_demand_walk_take_drop hp i hi_le)
  obtain ⟨hwj1, hwj2⟩ := Classical.choose_spec (dm_integral_flow_bound_balanced_demand_walk_take_drop hp j hj_le)
  have hne : i ≠ j := by
    intro h; apply hij; ext; exact h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hwj2' : IsDirectedWalk G (Classical.choose (dm_integral_flow_bound_balanced_demand_walk_take_drop hp i hi_le)) v (p.drop j) := by
      rw [h_eq]; exact hwj2
    refine ⟨p.take i ++ p.drop j, dm_integral_flow_bound_balanced_demand_walk_append hwi1 hwj2', ?_⟩
    rw [List.length_append, List.length_take, List.length_drop]; omega
  · have hwi2' : IsDirectedWalk G (Classical.choose (dm_integral_flow_bound_balanced_demand_walk_take_drop hp j hj_le)) v (p.drop i) := by
      rw [← h_eq]; exact hwi2
    refine ⟨p.take j ++ p.drop i, dm_integral_flow_bound_balanced_demand_walk_append hwj1 hwi2', ?_⟩
    rw [List.length_append, List.length_take, List.length_drop]; omega

lemma dm_integral_flow_bound_balanced_demand_exists_walk_length_le {V E : Type*} [Fintype V] (G : DirectedMultigraph V E)
    {u v : V} {p : List E} (hp : IsDirectedWalk G u v p) :
    ∃ p' : List E, IsDirectedWalk G u v p' ∧ p'.length ≤ Fintype.card V - 1 := by
  classical
  have hex : ∃ n, ∃ p' : List E, IsDirectedWalk G u v p' ∧ p'.length = n := ⟨p.length, p, hp, rfl⟩
  let n := Nat.find hex
  have hn_spec : ∃ p' : List E, IsDirectedWalk G u v p' ∧ p'.length = n := Nat.find_spec hex
  obtain ⟨p', hp', hp'len⟩ := hn_spec
  by_cases hlen : p'.length ≤ Fintype.card V - 1
  · exact ⟨p', hp', hlen⟩
  · exfalso
    have h_le : Fintype.card V ≤ p'.length := by omega
    obtain ⟨p'', hp'', hlt⟩ := dm_integral_flow_bound_balanced_demand_exists_shorter_walk G hp' h_le
    have h_ex'' : ∃ p''' : List E, IsDirectedWalk G u v p''' ∧ p'''.length = p''.length := ⟨p'', hp'', rfl⟩
    have h_lt : p''.length < n := by rw [← hp'len]; exact hlt
    have := Nat.find_min hex h_lt
    exact this h_ex''

theorem dm_integral_flow_bound_balanced_demand_walk_flow_len {E : Type*} [Fintype E] [DecidableEq E] (p : List E) :
    ∑ e : E, p.count e = p.length := by
  induction p with
  | nil => simp
  | cons e p ih =>
    have h : ∀ e' : E, List.count e' (e :: p) = List.count e' p + if e' = e then 1 else 0 := by
      intro e'
      rw [List.count_cons]
      split_ifs with h1 h2 <;> subst_vars <;> simp_all
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih]
    simp [Finset.sum_ite_eq']

theorem dm_integral_flow_bound_balanced_demand_walk_flow_demand {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) {u v : V} {p : List E} (hp : IsDirectedWalk G u v p) :
    (∀ i : V, (∑ e : E, if G.tgt e = i then ((p.count e : ℕ) : ℤ) else 0) -
             (∑ e : E, if G.src e = i then ((p.count e : ℕ) : ℤ) else 0) =
             (if i = v then (1 : ℤ) else 0) - (if i = u then (1 : ℤ) else 0)) := by
  induction hp with
  | nil w =>
    intro i
    simp
  | cons e p he_src he_tgt hp' ih =>
    intro i
    have h : ∀ e' : E, List.count e' (e :: p) = List.count e' p + if e' = e then 1 else 0 := by
      intro e'
      rw [List.count_cons]
      split_ifs with h1 h2 <;> subst_vars <;> simp_all
    have h_tgt : (∑ e' : E, if G.tgt e' = i then (((e :: p).count e' : ℕ) : ℤ) else 0) =
        (∑ e' : E, if G.tgt e' = i then ((p.count e' : ℕ) : ℤ) else 0) +
        if i = G.tgt e then 1 else 0 := by
      simp_rw [h]
      push_cast
      have : (fun e' : E => (if G.tgt e' = i then (((p.count e' : ℤ) + if e' = e then 1 else 0)) else 0)) =
             (fun e' : E => (if G.tgt e' = i then (p.count e' : ℤ) else 0) +
                            (if e' = e then (if i = G.tgt e then 1 else 0) else 0)) := by
        ext e'
        split_ifs with h1 h2 h3 <;> subst_vars <;> simp_all
      rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have h_src : (∑ e' : E, if G.src e' = i then (((e :: p).count e' : ℕ) : ℤ) else 0) =
        (∑ e' : E, if G.src e' = i then ((p.count e' : ℕ) : ℤ) else 0) +
        if i = G.src e then 1 else 0 := by
      simp_rw [h]
      push_cast
      have : (fun e' : E => (if G.src e' = i then (((p.count e' : ℤ) + if e' = e then 1 else 0)) else 0)) =
             (fun e' : E => (if G.src e' = i then (p.count e' : ℤ) else 0) +
                            (if e' = e then (if i = G.src e then 1 else 0) else 0)) := by
        ext e'
        split_ifs with h1 h2 h3 <;> subst_vars <;> simp_all
      rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [h_tgt, h_src]
    have ih_i := ih i
    subst he_src he_tgt
    linarith

theorem dm_integral_flow_bound_balanced_demand_flow_add {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (f1 f2 : E → ℕ) :
    (∀ i : V, (∑ e : E, if G.tgt e = i then ((f1 e + f2 e : ℕ) : ℤ) else 0) -
             (∑ e : E, if G.src e = i then ((f1 e + f2 e : ℕ) : ℤ) else 0) =
             ((∑ e : E, if G.tgt e = i then (f1 e : ℤ) else 0) -
              (∑ e : E, if G.src e = i then (f1 e : ℤ) else 0)) +
             ((∑ e : E, if G.tgt e = i then (f2 e : ℤ) else 0) -
              (∑ e : E, if G.src e = i then (f2 e : ℤ) else 0))) ∧
    ∑ e : E, (f1 e + f2 e) = (∑ e : E, f1 e) + (∑ e : E, f2 e) := by
  constructor
  · intro i
    push_cast
    have h1 : (fun e : E => (if G.tgt e = i then ((f1 e : ℤ) + (f2 e : ℤ)) else 0)) =
              (fun e : E => (if G.tgt e = i then (f1 e : ℤ) else 0) + (if G.tgt e = i then (f2 e : ℤ) else 0)) := by
      ext e
      split_ifs <;> ring
    have h2 : (fun e : E => (if G.src e = i then ((f1 e : ℤ) + (f2 e : ℤ)) else 0)) =
              (fun e : E => (if G.src e = i then (f1 e : ℤ) else 0) + (if G.src e = i then (f2 e : ℤ) else 0)) := by
      ext e
      split_ifs <;> ring
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  · rw [Finset.sum_add_distrib]

lemma dm_integral_flow_bound_balanced_demand_zero_of_sum_eq_zero_of_nonpos {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℤ)
    (h_bal : ∑ i : V, d i = 0) (h_le : ∀ i, d i ≤ 0) : ∀ i, d i = 0 := by
  intro i
  by_contra hne
  have hlt : d i < 0 := lt_of_le_of_ne (h_le i) hne
  have hsum : ∑ j : V, d j < 0 := by
    have : d i + ∑ j ∈ Finset.univ.erase i, d j < 0 := by
      have : ∑ j ∈ Finset.univ.erase i, d j ≤ 0 := by
        apply Finset.sum_nonpos
        intro j _
        exact h_le j
      linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    exact this
  linarith

lemma dm_integral_flow_bound_balanced_demand_exists_pos_and_neg_of_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℤ) (h_bal : ∑ i : V, d i = 0)
    (h_pos : 0 < ∑ i : V, if 0 < d i then (d i).toNat else 0) :
    ∃ u v : V, d u < 0 ∧ 0 < d v := by
  have hv : ∃ v : V, 0 < d v := by
    by_contra h
    have hle : ∀ i : V, d i ≤ 0 := by
      intro i
      by_contra hi
      apply h
      exact ⟨i, lt_of_not_ge hi⟩
    have : (∑ i : V, if 0 < d i then (d i).toNat else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · have := hle i; linarith
      · rfl
    omega
  obtain ⟨v, hv⟩ := hv
  have hu : ∃ u : V, d u < 0 := by
    by_contra h
    have hge : ∀ i : V, 0 ≤ d i := by
      intro i
      by_contra hi
      apply h
      exact ⟨i, lt_of_not_ge hi⟩
    have hsum : 0 < ∑ i : V, d i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
      have : 0 ≤ ∑ i ∈ Finset.univ.erase v, d i := by
        apply Finset.sum_nonneg
        intro i _
        exact hge i
      linarith
    linarith
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, v, hu, hv⟩

lemma dm_integral_flow_bound_balanced_demand_demand_step {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℤ) (u v : V) (hu : d u < 0) (hv : 0 < d v) :
    let d' := fun i => d i - (if i = v then 1 else 0) + (if i = u then 1 else 0)
    (∑ i : V, d' i = ∑ i : V, d i) ∧
    (∑ i : V, if 0 < d' i then (d' i).toNat else 0) + 1 =
      ∑ i : V, if 0 < d i then (d i).toNat else 0 := by
  intro d'
  have hne : u ≠ v := by rintro rfl; linarith
  constructor
  · show (∑ i : V, (d i - (if i = v then 1 else 0) + (if i = u then 1 else 0))) = ∑ i : V, d i
    have : (fun i => d i - (if i = v then 1 else 0) + (if i = u then 1 else 0)) =
           (fun i => d i + ((if i = u then 1 else 0) - (if i = v then 1 else 0))) := by
      ext i; ring
    rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']
  · have h_term : ∀ i : V,
        (if 0 < d i then (d i).toNat else 0) =
        (if 0 < d' i then (d' i).toNat else 0) + (if i = v then 1 else 0) := by
      intro i
      dsimp [d']
      by_cases h1 : i = v <;> by_cases h2 : i = u
      · subst h1 h2; contradiction
      · subst h1; split_ifs <;> try omega
      · subst h2; split_ifs <;> try omega
      · split_ifs <;> try omega
    simp_rw [h_term, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']

/-- Lemma 5.1: Integral flow bound on strongly connected directed multigraphs with balanced demand. -/
theorem dm_integral_flow_bound_balanced_demand
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E)
    (hconn : ∀ u v : V, ∃ p : List E, IsDirectedWalk G u v p)
    (d : V → ℤ) (h_bal : ∑ i : V, d i = 0) :
    ∃ f : E → ℕ,
      (∀ i : V, (∑ e : E, if G.tgt e = i then (f e : ℤ) else 0) -
               (∑ e : E, if G.src e = i then (f e : ℤ) else 0) = d i) ∧
      ∑ e : E, f e ≤ (∑ i : V, if 0 < d i then (d i).toNat else 0) * (Fintype.card V - 1) := by
  classical
  have h_ind : ∀ (k : ℕ) (d : V → ℤ), (∑ i : V, d i = 0) → (∑ i : V, if 0 < d i then (d i).toNat else 0) = k →
      ∃ f : E → ℕ,
        (∀ i : V, (∑ e : E, if G.tgt e = i then (f e : ℤ) else 0) -
                 (∑ e : E, if G.src e = i then (f e : ℤ) else 0) = d i) ∧
        ∑ e : E, f e ≤ (∑ i : V, if 0 < d i then (d i).toNat else 0) * (Fintype.card V - 1) := by
    intro k
    induction k with
    | zero =>
      intro d h_bal h_D
      have h_le : ∀ i : V, d i ≤ 0 := by
        intro i
        by_contra hi
        have h_pos : 0 < d i := lt_of_not_ge hi
        have : 0 < (∑ j : V, if 0 < d j then (d j).toNat else 0) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have : 0 < if 0 < d i then (d i).toNat else 0 := by
            rw [if_pos h_pos]
            omega
          have : 0 ≤ ∑ j ∈ Finset.univ.erase i, if 0 < d j then (d j).toNat else 0 :=
            Finset.sum_nonneg (fun _ _ => Nat.zero_le _)
          omega
        omega
      have hd_zero : ∀ i : V, d i = 0 := dm_integral_flow_bound_balanced_demand_zero_of_sum_eq_zero_of_nonpos d h_bal h_le
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro i
        simp [hd_zero i]
      · simp
    | succ k ih =>
      intro d h_bal h_D
      have h_D_pos : 0 < ∑ i : V, if 0 < d i then (d i).toNat else 0 := by omega
      obtain ⟨u, v, hu, hv⟩ := dm_integral_flow_bound_balanced_demand_exists_pos_and_neg_of_sum_eq_zero d h_bal h_D_pos
      obtain ⟨p_init, hp_init⟩ := hconn u v
      obtain ⟨p, hp, hlen⟩ := dm_integral_flow_bound_balanced_demand_exists_walk_length_le G hp_init
      let d' := fun i => d i - (if i = v then 1 else 0) + (if i = u then 1 else 0)
      have h_step := dm_integral_flow_bound_balanced_demand_demand_step d u v hu hv
      obtain ⟨h_step_bal, h_step_D⟩ := h_step
      have h_step_D' : (∑ i : V, if 0 < d' i then (d' i).toNat else 0) + 1 =
          ∑ i : V, if 0 < d i then (d i).toNat else 0 := h_step_D
      have h_bal' : ∑ i : V, d' i = 0 := by rw [h_step_bal, h_bal]
      have h_D' : (∑ i : V, if 0 < d' i then (d' i).toNat else 0) = k := by omega
      obtain ⟨f', hf'_demand, hf'_bound⟩ := ih d' h_bal' h_D'
      let f := fun e => f' e + p.count e
      refine ⟨f, ?_, ?_⟩
      · intro i
        have h_add := (dm_integral_flow_bound_balanced_demand_flow_add G f' (fun e => p.count e)).1 i
        have h_walk := dm_integral_flow_bound_balanced_demand_walk_flow_demand G hp i
        have h_f_val : ∀ e, (f e : ℤ) = (f' e + p.count e : ℕ) := fun _ => rfl
        simp_rw [h_f_val]
        rw [h_add, hf'_demand i, h_walk]
        dsimp [d']
        omega
      · have h_add := (dm_integral_flow_bound_balanced_demand_flow_add G f' (fun e => p.count e)).2
        have h_f_val : ∀ e, f e = f' e + p.count e := fun _ => rfl
        simp_rw [h_f_val]
        rw [h_add, dm_integral_flow_bound_balanced_demand_walk_flow_len p]
        rw [h_D'] at hf'_bound
        rw [h_D]
        nlinarith
  exact h_ind (∑ i : V, if 0 < d i then (d i).toNat else 0) d h_bal rfl
