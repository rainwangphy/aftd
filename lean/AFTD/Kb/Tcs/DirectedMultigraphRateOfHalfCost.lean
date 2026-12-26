import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedKArcConnectedRhoLeRhoOne
import AFTD.Kb.Tcs.DirectedMultigraphLpOpt
import AFTD.Kb.Tcs.DirectedMultigraphOptVal
import AFTD.Kb.Tcs.DirectedKArcConnectedRho
import AFTD.Kb.Tcs.DirectedMultigraphInstance
import AFTD.Kb.Tcs.DeltaPlus

/-!
# directed_multigraph_rate_of_half_cost

Topic: approximation   Node: f8f5d9dfa5df

Provenance: helper lemma. Helper for OP-4469 on the directed multigraph cut LP. Compare the undirected question in arXiv:1004.1917 and rounding result in arXiv:2311.09941. The argument here is an elementary reduction.

Fix a natural D. Suppose in every instance, whenever an integral arc multiplicity has all directed cuts at least 2k+D for k positive, some integral multiplicity has cuts at least k and costs at most half as much. Then the supremal directed integrality gap at k is at most 1+D/k. No upper capacity or containment in the initial multiplicity is required.
-/

open Finset
namespace ArcHalving

def Covers (I : DirectedMultigraphInstance) (k : ℕ) (w : Fin I.n × Fin I.n → ℕ) : Prop :=
  ∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
    k ≤ ∑ a ∈ delta_plus I.arcs S, w a

noncomputable def price (I : DirectedMultigraphInstance) (w : Fin I.n × Fin I.n → ℕ) : ℝ :=
  ∑ a ∈ I.arcs, I.cost a * (w a : ℝ)

theorem cost_bound {I : DirectedMultigraphInstance} {k : ℕ}
    {w : Fin I.n × Fin I.n → ℕ} (hw : Covers I k w) :
    directed_multigraph_opt_val I k ≤ price I w := by
  unfold directed_multigraph_opt_val
  refine csInf_le ?_ ⟨w,hw,rfl⟩
  refine ⟨0, ?_⟩
  rintro r ⟨z, -, rfl⟩
  exact sum_nonneg fun a ha => mul_nonneg (I.cost_nonneg a ha) (by positivity)

theorem constant (I : DirectedMultigraphInstance) (k : ℕ) : Covers I k (fun _ => k) := by
  intro S hs hn
  obtain ⟨a,ha,hb,hc⟩ := I.strongly_connected S hs hn
  have hm : a ∈ delta_plus I.arcs S := by simp [delta_plus,ha,hb,hc]
  exact single_le_sum (f := fun _ => k) (fun _ _ => Nat.zero_le _) hm

theorem ceil_bound (I : DirectedMultigraphInstance) (k : ℕ) (z : Fin I.n × Fin I.n → ℝ)
    (hz : ∀ a ∈ I.arcs, 0 ≤ z a)
    (hf : ∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
        (1:ℝ) ≤ ∑ a ∈ delta_plus I.arcs S, z a) :
    directed_multigraph_opt_val I k ≤
      k * (∑ a ∈ I.arcs, I.cost a * z a) + ∑ a ∈ I.arcs, I.cost a := by
  let w := fun a => ⌈(k:ℝ) * z a⌉₊
  have hw : Covers I k w := by
    intro S hs hn
    have hh := mul_le_mul_of_nonneg_left (hf S hs hn) (Nat.cast_nonneg (α := ℝ) k)
    rw [mul_one,Finset.mul_sum] at hh
    have hh' := hh.trans (sum_le_sum fun a _ => Nat.le_ceil ((k:ℝ) * z a))
    exact_mod_cast hh'
  apply (cost_bound hw).trans
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have h := (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg k) (hz a ha))).le
  exact (mul_le_mul_of_nonneg_left h (I.cost_nonneg a ha)).trans_eq (by ring)

def HalfCost (D : ℕ) : Prop :=
  ∀ (I : DirectedMultigraphInstance) (k : ℕ), 1 ≤ k →
    ∀ w, Covers I (2*k+D) w → ∃ v, Covers I k v ∧ 2 * price I v ≤ price I w

theorem step {D : ℕ} (H : HalfCost D) (I : DirectedMultigraphInstance) (k : ℕ) (hk : 1 ≤ k) :
    2 * directed_multigraph_opt_val I k ≤ directed_multigraph_opt_val I (2*k+D) := by
  apply le_csInf
  · exact ⟨_,fun _ => 2*k+D,constant I _,rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v,hv,hc⟩ := H I k hk w hw
  exact (mul_le_mul_of_nonneg_left (cost_bound hv) (by norm_num : (0:ℝ) ≤ 2)).trans hc

theorem amplification (f : ℕ → ℝ) (u : ℝ) (bd : ∀ k, 1 ≤ k → f k ≤ u)
    (next : ∀ k, 1 ≤ k → ∃ j, 1 ≤ j ∧ 2 * f k ≤ f j) (k : ℕ) (hk : 1 ≤ k) :
    f k ≤ 0 := by
  by_contra! pos
  obtain ⟨n,hn⟩ := exists_nat_gt (u / f k)
  have grow : ∀ m : ℕ, ∃ j, 1 ≤ j ∧ ((m:ℝ)+1) * f k ≤ f j := by
    intro m
    induction m with
    | zero => exact ⟨k,hk,by simp⟩
    | succ m ih =>
      obtain ⟨i,hi,h⟩ := ih
      obtain ⟨j,hj,h'⟩ := next i hi
      refine ⟨j,hj,?_⟩
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) pos.le]
  obtain ⟨j,hj,h⟩ := grow n
  linarith [(div_lt_iff₀ pos).mp hn,bd j hj]

theorem from_half {D : ℕ} (H : HalfCost D) (I : DirectedMultigraphInstance)
    (k : ℕ) (hk : 1 ≤ k) :
    directed_multigraph_opt_val I k ≤ ((k:ℝ)+D)*directed_multigraph_lp_opt I 1 := by
  have hkd : 0 < (k:ℝ)+D := by exact_mod_cast (show 0 < k+D by omega)
  rw [mul_comm,← div_le_iff₀ hkd]
  apply le_csInf
  · refine ⟨_,fun _ => 1,fun _ _ => zero_le_one,?_,rfl⟩
    intro S hs hn
    have hs1 := constant I 1 S hs hn
    simp only [sum_const, mul_one, Nat.cast_one, nsmul_eq_mul] at hs1 ⊢
    exact_mod_cast hs1
  rintro _ ⟨z,hz,hf,rfl⟩
  norm_num at hf
  let c := ∑ a ∈ I.arcs, I.cost a * z a
  have hc : 0 ≤ c := sum_nonneg fun a ha => mul_nonneg (I.cost_nonneg a ha) (hz a ha)
  let f := fun j : ℕ => directed_multigraph_opt_val I j - ((j:ℝ)+D)*c
  have B : ∀ j, 1 ≤ j → f j ≤ ∑ a ∈ I.arcs, I.cost a := by
    intro j _
    have h : directed_multigraph_opt_val I j ≤ j * c + ∑ a ∈ I.arcs, I.cost a :=
      ceil_bound I j z hz hf
    dsimp [f]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hc]
  have G : ∀ j, 1 ≤ j → ∃ l, 1 ≤ l ∧ 2 * f j ≤ f l := by
    intro j hj
    refine ⟨2*j+D, by omega, ?_⟩
    dsimp only [f]
    push_cast
    linarith [step H I j hj]
  rw [div_le_iff₀ hkd,mul_comm]
  exact sub_nonpos.mp (amplification f _ B G k hk)

theorem from_partitions (D : ℕ)
    (H : ∀ (I : DirectedMultigraphInstance) (k : ℕ), 1 ≤ k →
      ∀ w, Covers I (2*k+D) w → ∃ v u, Covers I k v ∧ Covers I k u ∧
        ∀ a ∈ I.arcs, v a + u a = w a) : HalfCost D := by
  intro I k hk w hw
  obtain ⟨v,u,hv,hu,h⟩ := H I k hk w hw
  have eq : price I v + price I u = price I w := by
    unfold price
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a ha => by rw [← mul_add,← Nat.cast_add,h a ha]
  rcases le_total (price I v) (price I u) with hl | hl
  · exact ⟨v,hv,by linarith⟩
  · exact ⟨u,hu,by linarith⟩

theorem reverse_half (D : ℕ) (H : ∀ (I : DirectedMultigraphInstance) (k : ℕ), 1 ≤ k →
    directed_multigraph_opt_val I k ≤ ((k:ℝ)+D)*directed_multigraph_lp_opt I 1) :
    HalfCost (2*D+1) := by
  intro I k hk w hw
  by_cases hz : price I w ≤ 0
  · refine ⟨w,?_,by linarith⟩
    intro S hn ho
    exact le_trans (by omega : k ≤ 2*k+(2*D+1)) (hw S hn ho)
  let j := 2*k+(2*D+1)
  have hlow : directed_multigraph_lp_opt I j ≤ price I w := by
    unfold directed_multigraph_lp_opt
    refine csInf_le ?_ ⟨fun a => (w a:ℝ),fun a _ => Nat.cast_nonneg _,?_,rfl⟩
    · refine ⟨0, ?_⟩
      rintro _ ⟨z,hz',-,rfl⟩
      exact sum_nonneg fun a ha => mul_nonneg (I.cost_nonneg a ha) (hz' a ha)
    · intro S hn ho
      have h : j ≤ ∑ a ∈ delta_plus I.arcs S, w a := hw S hn ho
      change (j:ℝ) ≤ ∑ a ∈ delta_plus I.arcs S, (w a:ℝ)
      rw [← Nat.cast_sum]
      exact_mod_cast h
  rw [directed_k_arc_connected_rho_le_rho_one_lp_opt_eq_mul I (by unfold j; omega)] at hlow
  have hh : directed_multigraph_opt_val I k < price I w / 2 := by
    apply lt_of_le_of_lt (H I k hk)
    rcases lt_or_ge 0 (directed_multigraph_lp_opt I 1) with hp|hp
    · dsimp [j] at hlow
      push_cast at hlow
      linarith
    · have hn := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ (k:ℝ)+D by positivity) hp
      linarith
  by_contra! hbad
  apply (not_le.mpr hh)
  apply le_csInf
  · exact ⟨_,fun _ => k,constant I k,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  change price I w / 2 ≤ price I v
  linarith [hbad v hv]

end ArcHalving

theorem directed_multigraph_rate_of_half_cost (D : ℕ) (H : ArcHalving.HalfCost D) :
    ∀ k : ℕ, 1 ≤ k → directed_k_arc_connected_rho k ≤ 1 + (D:ℝ) / k := by
  intro k hk
  apply csSup_le
  · let I := directed_k_arc_connected_rho_le_rho_one_witness_instance
    exact ⟨_,I,directed_k_arc_connected_rho_le_rho_one_witness_lp_pos k hk,rfl⟩
  rintro _ ⟨I,hp,rfl⟩
  rw [div_le_iff₀ hp,directed_k_arc_connected_rho_le_rho_one_lp_opt_eq_mul I hk]
  apply (ArcHalving.from_half H I k hk).trans_eq
  have k0 : 0 < (k:ℝ) := by exact_mod_cast hk
  field_simp
