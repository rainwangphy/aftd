import AFTD.Prelude
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.Tcs.DirectedWeightedDist
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C

/-!
# op_3811_partial_elementary_upper_bound_small_delays

Topic: graphs   Node: 65da61338608

Provenance: formalization of a published result. Source: scout/2612-24508-disproving-the-vertex-weighted-graph-burning-conjecture-and.md:166

Let G be any finite connected simple graph on vertex type V, and let w : V → ℕ+ be vertex transmission delays with maximum delay w_max ∈ {2, 3, 4} (so w v ≤ w_max for all v). Then the vertex-weighted burning number satisfies bw(G) ≤ ⌈√(2n · w_max)⌉, where n = |V|.
-/

set_option maxHeartbeats 2000000

open SimpleGraph

/-- `x` lies on a geodesic from `a` to `b` in `T`. -/
def op_3811_partial_elementary_upper_bound_small_delays_between {V : Type*} (T : SimpleGraph V)
    (a x b : V) : Prop :=
  T.dist a b = T.dist a x + T.dist x b

/-- Every two vertices of `A` are joined by a `T`-path whose whole support lies in `A`. -/
def op_3811_partial_elementary_upper_bound_small_delays_conn_in {V : Type*} (T : SimpleGraph V)
    (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ w ∈ A, ∃ q : T.Walk u w, q.IsPath ∧ ∀ z ∈ q.support, z ∈ A

/-- In a tree, the length of a path equals the distance of its endpoints. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_isPath_length_eq_dist
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {q : T.Walk a b} (hq : q.IsPath) : q.length = T.dist a b := by
  obtain ⟨p, hp, hp'⟩ := hT.connected.exists_path_of_dist a b
  obtain ⟨r, hr, huniq⟩ := hT.existsUnique_path a b
  rw [← hp', huniq q hq, huniq p hp]

/-- Every vertex of a path in a tree lies on the geodesic of its endpoints. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_between_of_mem_support
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {q : T.Walk a b} (hq : q.IsPath) {x : V} (hx : x ∈ q.support) :
    op_3811_partial_elementary_upper_bound_small_delays_between T a x b := by
  classical
  have h1 : (q.takeUntil x hx).IsPath := hq.takeUntil hx
  have h2 : (q.dropUntil x hx).IsPath := hq.dropUntil hx
  have hlen1 : (q.takeUntil x hx).length = T.dist a x :=
    op_3811_partial_elementary_upper_bound_small_delays_isPath_length_eq_dist hT h1
  have hlen2 : (q.dropUntil x hx).length = T.dist x b :=
    op_3811_partial_elementary_upper_bound_small_delays_isPath_length_eq_dist hT h2
  have hl : q.length = (q.takeUntil x hx).length + (q.dropUntil x hx).length := by
    conv_lhs => rw [← Walk.take_spec q hx]
    rw [Walk.length_append]
  unfold op_3811_partial_elementary_upper_bound_small_delays_between
  rw [← op_3811_partial_elementary_upper_bound_small_delays_isPath_length_eq_dist hT hq,
    hl, hlen1, hlen2]

/-- Betweenness in a tree is transitive. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_between_trans
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {a x y b : V}
    (h1 : op_3811_partial_elementary_upper_bound_small_delays_between T a x b)
    (h2 : op_3811_partial_elementary_upper_bound_small_delays_between T a y x) :
    op_3811_partial_elementary_upper_bound_small_delays_between T a y b := by
  have tri1 : T.dist y b ≤ T.dist y x + T.dist x b :=
    hT.connected.dist_triangle (u := y) (v := x) (w := b)
  have tri2 : T.dist a b ≤ T.dist a y + T.dist y b :=
    hT.connected.dist_triangle (u := a) (v := y) (w := b)
  unfold op_3811_partial_elementary_upper_bound_small_delays_between at *
  omega

/-- In a tree, the distance from the start of a path to its `j`-th vertex is `j`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_dist_getVert_of_isPath
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) {j : ℕ} (hj : j ≤ p.length) :
    T.dist u (p.getVert j) = j := by
  have hle : T.dist u (p.getVert j) ≤ j := by
    have h1 : T.dist u (p.getVert j) ≤ (p.take j).length := SimpleGraph.dist_le (p.take j)
    rw [SimpleGraph.Walk.take_length, min_eq_left hj] at h1
    exact h1
  obtain ⟨q, hqpath, hqlen⟩ := hT.connected.exists_path_of_dist u (p.getVert j)
  have hq : q = p.take j := by
    obtain ⟨r, hr, huniq⟩ := hT.existsUnique_path u (p.getVert j)
    exact (huniq q hqpath).trans (huniq (p.take j) (hp.take j)).symm
  rw [← hqlen, hq, SimpleGraph.Walk.take_length, min_eq_left hj]

/-- In a tree, the distance between the `i`-th and `j`-th vertices of a path is `j - i`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_dist_getVert_pair
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 := op_3811_partial_elementary_upper_bound_small_delays_dist_getVert_of_isPath hT
    (hp.drop i) (j := j - i) (by rw [Walk.drop_length]; omega)
  simpa [Walk.drop_getVert, Nat.add_sub_cancel' hij] using h1

/-- A path in a tree between two vertices of a `ConnIn` set stays inside the set. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_support_subset_of_connIn
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {A : Finset V}
    (hA : op_3811_partial_elementary_upper_bound_small_delays_conn_in T A)
    {u w : V} (hu : u ∈ A) (hw : w ∈ A) {q : T.Walk u w} (hq : q.IsPath) :
    ∀ z ∈ q.support, z ∈ A := by
  intro z hz
  obtain ⟨q0, hq0, hq0sub⟩ := hA u hu w hw
  obtain ⟨r, hr, huniq⟩ := hT.existsUnique_path u w
  have hqq0 : q = q0 := (huniq q hq).trans (huniq q0 hq0).symm
  rw [hqq0] at hz
  exact hq0sub z hz

/-- Radius-cover criterion for a tree: a `ConnIn` vertex set of size at most `∑ (r i + 1)`,
with nonincreasing radii `r`, is covered by balls of radii `r i`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_cover_aux
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∀ (m : ℕ) (A : Finset V), A.card = m → ∀ (K : ℕ) (r : Fin K → ℕ),
      (∀ i j : Fin K, i ≤ j → r j ≤ r i) → A.card ≤ ∑ i : Fin K, (r i + 1) →
      op_3811_partial_elementary_upper_bound_small_delays_conn_in T A →
      ∃ x : Fin K → V, ∀ v ∈ A, ∃ i : Fin K, T.dist (x i) v ≤ r i := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hcard K r hmono hcap hconn
    rcases K with _ | K'
    · have hA0 : A.card ≤ 0 := by simpa using hcap
      refine ⟨fun i => i.elim0, ?_⟩
      intro v hv
      have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA0)
      rw [hAe] at hv
      simp at hv
    · by_cases hAne : A.Nonempty
      · have hAne' : A.Nonempty := hAne
        obtain ⟨c, hcA⟩ := hAne
        obtain ⟨ℓ, hℓA, hℓmax⟩ := Finset.exists_max_image A (fun u => T.dist c u) hAne'
        by_cases hdle : T.dist c ℓ ≤ r 0
        · refine ⟨fun _ => c, ?_⟩
          intro v hv
          exact ⟨0, le_trans (hℓmax v hv) hdle⟩
        · have hdl : r 0 < T.dist c ℓ := not_le.mp hdle
          obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist c ℓ
          set r0 := r 0 with hr0
          set v0 := p.getVert (T.dist c ℓ - r0) with hv0def
          have hsubA : ∀ z ∈ p.support, z ∈ A :=
            op_3811_partial_elementary_upper_bound_small_delays_support_subset_of_connIn
              hT hconn hcA hℓA hp
          have hv0A : v0 ∈ A := hsubA _ (p.getVert_mem_support _)
          have hdv0 : T.dist c v0 = T.dist c ℓ - r0 := by
            rw [hv0def, op_3811_partial_elementary_upper_bound_small_delays_dist_getVert_of_isPath
              hT hp (j := T.dist c ℓ - r0) (by rw [hplen]; omega)]
          set S : Finset V := A.filter
            (fun u => op_3811_partial_elementary_upper_bound_small_delays_between T c v0 u)
            with hSdef
          set A' : Finset V := A \ S with hA'def
          have hball : ∀ u ∈ S, T.dist v0 u ≤ r0 := by
            intro u hu
            rw [hSdef, Finset.mem_filter] at hu
            obtain ⟨huA, hbet⟩ := hu
            unfold op_3811_partial_elementary_upper_bound_small_delays_between at hbet
            have hmax : T.dist c u ≤ T.dist c ℓ := hℓmax u huA
            omega
          have hScard : r0 + 1 ≤ S.card := by
            have hmaps : Set.MapsTo (fun i : Fin (r0 + 1) => p.getVert (T.dist c ℓ - r0 + i.val))
                (Finset.univ : Finset (Fin (r0 + 1))) (S : Set V) := by
              intro i hi
              change p.getVert (T.dist c ℓ - r0 + i.val) ∈ S
              rw [hSdef, Finset.mem_filter]
              refine ⟨hsubA _ (p.getVert_mem_support _), ?_⟩
              unfold op_3811_partial_elementary_upper_bound_small_delays_between
              have hj : T.dist c ℓ - r0 + i.val ≤ p.length := by rw [hplen]; omega
              have h1 : T.dist c (p.getVert (T.dist c ℓ - r0 + i.val)) = T.dist c ℓ - r0 + i.val :=
                op_3811_partial_elementary_upper_bound_small_delays_dist_getVert_of_isPath hT hp hj
              have h2 : T.dist v0 (p.getVert (T.dist c ℓ - r0 + i.val)) = i.val := by
                rw [hv0def, op_3811_partial_elementary_upper_bound_small_delays_dist_getVert_pair
                  hT hp (i := T.dist c ℓ - r0) (j := T.dist c ℓ - r0 + i.val) (by omega) hj]
                omega
              rw [h1, h2, hdv0]
            have hinj : Set.InjOn (fun i : Fin (r0 + 1) => p.getVert (T.dist c ℓ - r0 + i.val))
                (Finset.univ : Finset (Fin (r0 + 1))) := by
              intro i _ j _ hij
              have hi : T.dist c ℓ - r0 + i.val ≤ p.length := by rw [hplen]; omega
              have hj : T.dist c ℓ - r0 + j.val ≤ p.length := by rw [hplen]; omega
              have := hp.getVert_injOn hi hj hij
              exact Fin.ext (by omega)
            have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (r0 + 1))))
              (t := S) _ hmaps hinj
            simpa using this
          have hA'card : A'.card ≤ A.card - (r0 + 1) := by
            have h1 : A'.card = A.card - S.card := by
              rw [hA'def, Finset.card_sdiff]
              have hsub : S ⊆ A := by
                intro x hx; rw [hSdef] at hx; exact (Finset.mem_filter.mp hx).1
              have h2 : S ∩ A = S := Finset.inter_eq_left.mpr hsub
              rw [h2]
            omega
          have hpathA' : ∀ u ∈ A', ∃ q : T.Walk u c, q.IsPath ∧ ∀ z ∈ q.support, z ∈ A' := by
            intro u hu
            have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
            have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
            obtain ⟨q, hq, hqsub⟩ := hconn u huA c hcA
            refine ⟨q, hq, ?_⟩
            intro z hz
            rw [Finset.mem_sdiff]
            refine ⟨hqsub z hz, ?_⟩
            intro hzS
            apply huS
            rw [hSdef, Finset.mem_filter]
            refine ⟨huA, ?_⟩
            have hbet1 : op_3811_partial_elementary_upper_bound_small_delays_between T c v0 z :=
              (Finset.mem_filter.mp hzS).2
            have hzrev : z ∈ q.reverse.support := by
              rw [Walk.support_reverse]; exact List.mem_reverse.mpr hz
            have hbet2 : op_3811_partial_elementary_upper_bound_small_delays_between T c z u :=
              op_3811_partial_elementary_upper_bound_small_delays_between_of_mem_support
                hT hq.reverse hzrev
            exact op_3811_partial_elementary_upper_bound_small_delays_between_trans hT hbet2 hbet1
          have hconn' : op_3811_partial_elementary_upper_bound_small_delays_conn_in T A' := by
            intro u hu w hw
            obtain ⟨q1, hq1, hq1sub⟩ := hpathA' u hu
            obtain ⟨q2, hq2, hq2sub⟩ := hpathA' w hw
            refine ⟨(q1.append q2.reverse).toPath, Path.isPath _, ?_⟩
            intro z hz
            have hz' : z ∈ (q1.append q2.reverse).support :=
              Walk.support_toPath_subset_support _ hz
            rw [Walk.support_append] at hz'
            rcases List.mem_append.mp hz' with h | h
            · exact hq1sub z h
            · have h' : z ∈ q2.reverse.support := List.mem_of_mem_tail h
              rw [Walk.support_reverse] at h'
              exact hq2sub z (List.mem_reverse.mp h')
          have hA'lt : A'.card < m := by
            have hpos : 1 ≤ A.card := Finset.card_pos.mpr hAne'
            omega
          have hmono' : ∀ i j : Fin K', i ≤ j → r j.succ ≤ r i.succ :=
            fun i j hij => hmono i.succ j.succ (by simpa using hij)
          have hcap' : A'.card ≤ ∑ i : Fin K', (r i.succ + 1) := by
            have hsum : ∑ i : Fin (K' + 1), (r i + 1) = (r 0 + 1) + ∑ i : Fin K', (r i.succ + 1) :=
              Fin.sum_univ_succ _
            omega
          obtain ⟨x', hx'⟩ := ih A'.card hA'lt A' rfl K' (fun i => r i.succ) hmono' hcap' hconn'
          refine ⟨fun i => Fin.cases v0 x' i, ?_⟩
          intro v hv
          by_cases hvS : v ∈ S
          · exact ⟨0, by simpa using hball v hvS⟩
          · have hvA' : v ∈ A' := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
            obtain ⟨j, hj⟩ := hx' v hvA'
            exact ⟨j.succ, by simpa using hj⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        refine ⟨fun _ => hT.connected.nonempty.some, ?_⟩
        intro v hv
        rw [hAne] at hv
        simp at hv

/-- Reflection of a finite sum over `range B`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_sum_reflect_range (B : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range B, g (B - 1 - i) = ∑ j ∈ Finset.range B, g j := by
  refine Finset.sum_nbij' (fun i => B - 1 - i) (fun j => B - 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro i hi; simp only [Finset.mem_range] at hi; omega
  · intro j hj; simp only [Finset.mem_range] at hj; omega
  · intro i _; rfl

/-- `j + 1 ≤ W * (j / W + 1)` for `W ≥ 1`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_one_le_mul_div_add
    (W j : ℕ) (hW : 1 ≤ W) : j + 1 ≤ W * (j / W + 1) := by
  have h1 : j = W * (j / W) + j % W := (Nat.div_add_mod j W).symm
  have h2 : j % W < W := Nat.mod_lt j (by omega)
  nlinarith

/-- `2 * ∑_{j<B} (j+1) = B (B+1)`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_sum_range_succ_mul_two (B : ℕ) :
    (∑ j ∈ Finset.range B, (j + 1)) * 2 = B * (B + 1) := by
  have h := Finset.sum_range_id_mul_two B
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB; simp
  · have hB1 : 1 ≤ B := hB
    calc (∑ j ∈ Finset.range B, (j + 1)) * 2
        = ((∑ j ∈ Finset.range B, j) + B) * 2 := by
          rw [Finset.sum_add_distrib]; simp
      _ = (∑ j ∈ Finset.range B, j) * 2 + B * 2 := by ring
      _ = B * (B - 1) + B * 2 := by rw [h]
      _ = B * ((B - 1) + 2) := by ring
      _ = B * (B + 1) := by congr 1; omega

/-- Counting bound: if `2 n W ≤ B²` then `n ≤ ∑_{i<B} ((B-1-i)/W + 1)`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_capacity
    {B W n : ℕ} (hW : 1 ≤ W) (h : 2 * n * W ≤ B * B) :
    n ≤ ∑ i : Fin B, ((B - 1 - i.val) / W + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun x => ((B - 1 - x) / W + 1)) B]
  rw [op_3811_partial_elementary_upper_bound_small_delays_sum_reflect_range B
    (fun x => (x / W + 1))]
  set C := ∑ j ∈ Finset.range B, (j / W + 1) with hC
  have hstep : ∑ j ∈ Finset.range B, (j + 1) ≤ W * C := by
    rw [hC, Finset.mul_sum]
    exact Finset.sum_le_sum
      (fun j _ => op_3811_partial_elementary_upper_bound_small_delays_one_le_mul_div_add W j hW)
  have h2 : (∑ j ∈ Finset.range B, (j + 1)) * 2 = B * (B + 1) :=
    op_3811_partial_elementary_upper_bound_small_delays_sum_range_succ_mul_two B
  have h3 : 2 * (n * W) ≤ 2 * (C * W) := by
    have : (∑ j ∈ Finset.range B, (j + 1)) * 2 ≤ (W * C) * 2 := Nat.mul_le_mul_right 2 hstep
    rw [h2] at this
    nlinarith [h, this]
  have h4 : 2 * W * n ≤ 2 * W * C := by linarith
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- Weighted directed distance is at most `W` times the unweighted distance. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_dw_le
    {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ+) (W : ℕ)
    (hw : ∀ x, (w x : ℕ) ≤ W) (u v : V) :
    directed_weighted_dist G w u v ≤ ((W * G.dist u v : ℕ) : ℕ∞) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  refine le_trans (iInf_le (fun p : G.Walk u v =>
    (((p.support.dropLast.map (fun x => (w x : ℕ))).sum : ℕ) : ℕ∞)) p) ?_
  simp only [Nat.cast_le]
  set l := p.support.dropLast.map (fun x => (w x : ℕ)) with hl
  have hlen : l.length = p.length := by
    rw [hl, List.length_map, List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have h1 : l.sum ≤ l.length • W :=
    List.sum_le_card_nsmul l W (fun x hx => by
      rw [hl] at hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact hw y)
  rw [nsmul_eq_mul] at h1
  calc l.sum ≤ l.length * W := h1
    _ = W * G.dist u v := by rw [hlen, hp]; ring

/-- Casting the radius `B - 1 - i` to `ℕ∞`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_cast_fin_eq (B : ℕ) (i : Fin B) :
    ((B - 1 - i.val : ℕ) : ℕ∞) = (B : ℕ∞) - 1 - (i.val : ℕ∞) := by
  conv_rhs => rw [← ENat.natCast_one, ← ENat.natCast_sub B 1, ← ENat.natCast_sub (B - 1) i.val]

/-- `N ≤ ⌈√N⌉²`. -/
lemma op_3811_partial_elementary_upper_bound_small_delays_ceil_sqrt_le_sq (N : ℕ) :
    N ≤ Nat.ceil (Real.sqrt N) * Nat.ceil (Real.sqrt N) := by
  set B := Nat.ceil (Real.sqrt (N:ℝ)) with hB
  have hN : Real.sqrt (N:ℝ) ≤ (B : ℝ) := by
    have h := Nat.le_ceil (Real.sqrt (N:ℝ))
    simpa [hB] using h
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hsq : (N:ℝ) = (Real.sqrt (N:ℝ)) * (Real.sqrt (N:ℝ)) := by
    rw [← pow_two]; exact (Real.sq_sqrt h0).symm
  have h1 : (N:ℝ) ≤ (B:ℝ) * (B:ℝ) := by
    rw [hsq]
    have := Real.sqrt_nonneg (N:ℝ)
    nlinarith
  have h2 : ((N : ℕ) : ℝ) ≤ ((B * B : ℕ) : ℝ) := by push_cast; exact h1
  exact_mod_cast h2

/-- Elementary upper bound for small delays (arXiv:2612.24508, Theorem 1.4(a)): for any finite connected graph with delays bounded by w_max in {2, 3, 4}, the vertex-weighted burning number is at most ceil(sqrt(2 * n * w_max)). -/
theorem op_3811_partial_elementary_upper_bound_small_delays
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (w_max : ℕ+) (hw_max : w_max ∈ ({2, 3, 4} : Set ℕ+))
    (w : V → ℕ+) (hw : ∀ v, w v ≤ w_max) :
    vertex_weighted_burning_number G w ≤ Nat.ceil (Real.sqrt (2 * Fintype.card V * (w_max : ℕ))) := by
  classical
  set W : ℕ := (w_max : ℕ) with hW
  set n : ℕ := Fintype.card V with hn
  set B : ℕ := Nat.ceil (Real.sqrt ((2 * n * W : ℕ) : ℝ)) with hB
  have hBeq : B = Nat.ceil (Real.sqrt (2 * n * W)) := by
    rw [hB]; congr 1; push_cast; ring_nf
  have hW1 : 1 ≤ W := by have := w_max.pos; omega
  have hsq : 2 * n * W ≤ B * B :=
    op_3811_partial_elementary_upper_bound_small_delays_ceil_sqrt_le_sq (2 * n * W)
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hcover : ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B,
      T.dist (x i) v ≤ (B - 1 - i.val) / W := by
    obtain ⟨x, hx⟩ := op_3811_partial_elementary_upper_bound_small_delays_cover_aux
      (V := V) hT n (Finset.univ) (by simp [hn])
      B (fun i : Fin B => (B - 1 - i.val) / W)
      (by
        intro i j hij
        have hij' : i.val ≤ j.val := hij
        exact Nat.div_le_div_right (by omega))
      (by
        have hc := op_3811_partial_elementary_upper_bound_small_delays_capacity
          (B := B) (W := W) (n := n) hW1 hsq
        have hcard : (Finset.univ : Finset V).card = n := by simp [hn]
        rw [hcard]; exact hc)
      (by
        intro u _ v _
        obtain ⟨q⟩ := hT.connected u v
        refine ⟨q.toPath, (q.toPath).isPath, ?_⟩
        intro z _
        exact Finset.mem_univ z)
    exact ⟨x, fun v => hx v (Finset.mem_univ v)⟩
  obtain ⟨x, hx⟩ := hcover
  rw [← hBeq] at *
  refine Nat.sInf_le ?_
  refine ⟨x, ?_⟩
  intro v
  obtain ⟨i, hi⟩ := hx v
  refine ⟨i, ?_⟩
  have hdw : directed_weighted_dist G w (x i) v ≤ ((W * G.dist (x i) v : ℕ) : ℕ∞) :=
    op_3811_partial_elementary_upper_bound_small_delays_dw_le G hG w W
      (fun u => by have := hw u; exact_mod_cast this) (x i) v
  have hTGd : G.dist (x i) v ≤ T.dist (x i) v := (hT.connected (x i) v).dist_anti hTG
  have hmul : W * G.dist (x i) v ≤ B - 1 - i.val := by
    have h1 : W * G.dist (x i) v ≤ W * (T.dist (x i) v) := Nat.mul_le_mul_left W hTGd
    have h2 : W * (T.dist (x i) v) ≤ W * ((B - 1 - i.val) / W) := Nat.mul_le_mul_left W hi
    have h3 : W * ((B - 1 - i.val) / W) ≤ B - 1 - i.val := Nat.mul_div_le (B - 1 - i.val) W
    omega
  calc directed_weighted_dist G w (x i) v ≤ ((W * G.dist (x i) v : ℕ) : ℕ∞) := hdw
    _ ≤ ((B - 1 - i.val : ℕ) : ℕ∞) := by exact_mod_cast hmul
    _ = (B : ℕ∞) - 1 - (i.val : ℕ∞) :=
      op_3811_partial_elementary_upper_bound_small_delays_cast_fin_eq B i
