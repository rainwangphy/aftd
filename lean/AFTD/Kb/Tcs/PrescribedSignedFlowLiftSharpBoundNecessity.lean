import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut
import AFTD.Kb.Tcs.BidirectedOrientedNegativeSum
import AFTD.Kb.Tcs.BidirectedModularFlowHasBoundedLift
import AFTD.Kb.Tcs.BidirectedCongruentLiftPosOfLtModSubOne
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowSumVertices
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# prescribed_signed_flow_lift_sharp_bound_necessity

Topic: graphs   Node: 0ca3d0662cc7

Provenance: helper lemma. step towards prescribed_signed_flow_lift_sharp_bound_at_connectivity

For any integers q ≥ 3 and t ≥ 1 and B ≥ 0, if every t-edge-connected bidirected multigraph on Fin n with edges Fin m and compatible modular flow admits an integer lift bounded by B, then B ≥ q - 1 and q - 1 ≤ t * max 1 (B + 1 - q).
-/

theorem slift_label_edges {q t B : ℕ} (hall : ∀ (n m : ℕ) (src tgt : Fin m → Fin n) (srcOut tgtOut : Fin m → Bool) (f : Fin m → ℤ),
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → t ≤ (bidirected_multigraph_edge_cut src tgt S).card) →
      (∀ e, 1 ≤ f e ∧ f e < (q : ℤ)) →
      (∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) →
      (q : ℤ) ∣ bidirected_oriented_negative_sum srcOut tgtOut f →
      bidirected_modular_flow_has_bounded_lift src tgt srcOut tgtOut q B f)
    {n : ℕ} {E : Type} [Fintype E]
    (src tgt : E → Fin n) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      t ≤ (bidirected_multigraph_edge_cut src tgt S).card)
    (hf : ∀ e, 1 ≤ f e ∧ f e < (q : ℤ))
    (hd : ∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hb : (q : ℤ) ∣ bidirected_oriented_negative_sum srcOut tgtOut f) :
    bidirected_modular_flow_has_bounded_lift src tgt srcOut tgtOut q B f := by
  let u := (Fintype.equivFin E).symm
  have hnet : ∀ (g : E → ℤ) v,
      bidirected_multigraph_net_flow (src ∘ u) (tgt ∘ u) (srcOut ∘ u) (tgtOut ∘ u) (g ∘ u) v =
        bidirected_multigraph_net_flow src tgt srcOut tgtOut g v := by
    intro g v
    unfold bidirected_multigraph_net_flow
    exact u.sum_comp (fun e => ((if src e = v then (if srcOut e then g e else -g e) else 0)
      + (if tgt e = v then (if tgtOut e then g e else -g e) else 0)))
  have h := hall n (Fintype.card E) (src ∘ u) (tgt ∘ u) (srcOut ∘ u) (tgtOut ∘ u) (f ∘ u)
  have hconn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      t ≤ (bidirected_multigraph_edge_cut (src ∘ u) (tgt ∘ u) S).card := by
    intro S hn hu
    refine (hcut S hn hu).trans (le_of_eq ?_)
    unfold bidirected_multigraph_edge_cut
    rw [Finset.card_filter, Finset.card_filter]
    exact (u.sum_comp (fun e => if ¬ (src e ∈ S ↔ tgt e ∈ S) then (1 : ℕ) else 0)).symm
  have hb' : bidirected_oriented_negative_sum (srcOut ∘ u) (tgtOut ∘ u) (f ∘ u) =
      bidirected_oriented_negative_sum srcOut tgtOut f :=
    u.sum_comp (fun e => if srcOut e = tgtOut e then (if srcOut e then f e else -f e) else 0)
  obtain ⟨g,hg,hg'⟩ := h hconn (fun i => hf (u i)) (fun v => by rw [hnet]; exact hd v)
    (by rw [hb']; exact hb)
  refine ⟨g ∘ u.symm, ?_, ?_⟩
  · intro v
    rw [← hnet]
    simpa [Function.comp_def] using hg v
  · intro e
    simpa using hg' (u.symm e)

theorem slift_separates {d : ℕ} (S : Finset (Fin (d + 1)))
    (hn : S.Nonempty) (hu : S ≠ Finset.univ) :
    ∃ i : Fin d, ¬ (i.succ ∈ S ↔ 0 ∈ S) := by
  by_contra! ha
  have he : ∀ v, v ∈ S ↔ 0 ∈ S := Fin.cases Iff.rfl ha
  obtain ⟨v,hv⟩ := hn
  exact hu (Finset.eq_univ_of_forall fun w => (he w).mpr ((he v).mp hv))

theorem slift_star_residues (q t B : ℕ) (ht : 1 ≤ t)
    (hc : t * max 1 (B + 1 - q) < q - 1) :
    ∃ r : Fin t → ℤ, (∀ j, 1 ≤ r j ∧ r j < (q : ℤ) ∧ (B : ℤ) < r j + q) ∧
      (∑ j, r j) = (q : ℤ) - 2 := by
  let a := max 1 (B + 1 - q)
  let b := q - 2 - t * a
  let i : Fin t := ⟨0, ht⟩
  change t * a < q - 1 at hc
  have ha : 1 ≤ a ∧ B + 1 - q ≤ a := by unfold a; omega
  have hta : a ≤ t * a := by simpa using Nat.mul_le_mul_right a ht
  have hb : b + t * a = q - 2 := by unfold b; omega
  refine ⟨fun j => (a : ℤ) + if j = i then (b : ℤ) else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> omega
  · rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Nat.cast_mul]
    omega

theorem slift_loop_star (q t B : ℕ) (hq : 3 ≤ q) (ht : 1 ≤ t) (hall : ∀ (n m : ℕ) (src tgt : Fin m → Fin n) (srcOut tgtOut : Fin m → Bool) (f : Fin m → ℤ),
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → t ≤ (bidirected_multigraph_edge_cut src tgt S).card) →
      (∀ e, 1 ≤ f e ∧ f e < (q : ℤ)) →
      (∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) →
      (q : ℤ) ∣ bidirected_oriented_negative_sum srcOut tgtOut f →
      bidirected_modular_flow_has_bounded_lift src tgt srcOut tgtOut q B f) :
    q - 1 ≤ t * max 1 (B + 1 - q) := by
  classical
  by_contra! hc
  obtain ⟨r,hr,hsum⟩ := slift_star_residues q t B ht hc
  let src : (Fin q × Fin t) ⊕ Fin q → Fin (q+1) := Sum.elim (fun p => p.1.succ) Fin.succ
  let tgt : (Fin q × Fin t) ⊕ Fin q → Fin (q+1) := Sum.elim (fun _ => 0) Fin.succ
  let so : (Fin q × Fin t) ⊕ Fin q → Bool := fun _ => true
  let to' : (Fin q × Fin t) ⊕ Fin q → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let f : (Fin q × Fin t) ⊕ Fin q → ℤ := Sum.elim (fun p => r p.2) (fun _ => 1)
  have hcut : ∀ S : Finset (Fin (q+1)), S.Nonempty → S ≠ Finset.univ →
      t ≤ (bidirected_multigraph_edge_cut src tgt S).card := by
    intro S hn hu
    obtain ⟨i,hi⟩ := slift_separates S hn hu
    conv_lhs => rw [← Fintype.card_fin t, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun j : Fin t => Sum.inl (i,j))
    · intro j _
      simpa [bidirected_multigraph_edge_cut, src, tgt] using hi
    · intro j _ k _ he
      simpa using he
  have hleaf : ∀ (g : (Fin q × Fin t) ⊕ Fin q → ℤ) (i : Fin q),
      bidirected_multigraph_net_flow src tgt so to' g i.succ =
      (∑ j, g (.inl (i,j))) + (g (.inr i) + g (.inr i)) := by
    intro g i
    unfold bidirected_multigraph_net_flow
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · rw [Finset.sum_comm]
      simp [src, tgt, so, Ne.symm (Fin.succ_ne_zero i)]
    · rw [Finset.sum_add_distrib]
      simp [src, tgt, so, to']
  have hf : ∀ e, 1 ≤ f e ∧ f e < (q : ℤ) := by
    rintro (⟨i,j⟩|i)
    · exact ⟨(hr j).1, (hr j).2.1⟩
    · change 1 ≤ (1 : ℤ) ∧ (1 : ℤ) < q
      omega
  have hflow : ∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow src tgt so to' f v := by
    intro v
    cases v using Fin.cases with
    | zero =>
      simp [bidirected_multigraph_net_flow, Fintype.sum_sum_type, Fintype.sum_prod_type,
        src,tgt,so,to',f, hsum]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    | succ i =>
      rw [hleaf]
      change (q : ℤ) ∣ (∑ j, r j) + (1 + 1)
      rw [hsum, show (q : ℤ) - 2 + (1 + 1) = q by ring]
  have hbal : (q : ℤ) ∣ bidirected_oriented_negative_sum so to' f := by
    simp [bidirected_oriented_negative_sum, Fintype.sum_sum_type, so,to',f]
  obtain ⟨g,hg,hb⟩ := slift_label_edges hall src tgt so to' f hcut hf hflow hbal
  have hpos : ∀ i : Fin q, 0 < g (.inr i) := by
    intro i
    have hle : (∑ j, g (.inl (i,j))) ≤ (q : ℤ) - 2 := by
      rw [← hsum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_contra! hn
      have hd : (q : ℤ) ∣ g (.inl (i,j)) - r j := (hb (.inl (i,j))).2.2
      have := Int.le_of_dvd (sub_pos.mpr hn) hd
      have := (hr j).2.2
      have := (abs_le.mp (hb (.inl (i,j))).2.1).2
      omega
    have ha := hg i.succ
    rw [hleaf] at ha
    have hd : (q : ℤ) ∣ 1 - g (.inr i) := dvd_sub_comm.mpr (hb (.inr i)).2.2
    by_contra! hn
    have := Int.le_of_dvd (by omega : 0 < 1 - g (.inr i)) hd
    omega
  have htot := bidirected_multigraph_net_flow_sum_vertices src tgt so to' g
  simp [hg, Fintype.sum_sum_type, so, to'] at htot
  have hp : 0 < ∑ i : Fin q, (g (.inr i) + g (.inr i)) := by
    apply Finset.sum_pos
    · intro i _
      exact add_pos (hpos i) (hpos i)
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  linarith

/-- Necessity direction: if every t-edge-connected bidirected multigraph with a compatible mod-q flow admits a congruent lift bounded by B, then B ≥ q - 1 and q - 1 ≤ t * max 1 (B + 1 - q). -/
theorem prescribed_signed_flow_lift_sharp_bound_necessity (q t B : ℕ) (hq : 3 ≤ q) (ht : 1 ≤ t) :
    (∀ (n m : ℕ) (src tgt : Fin m → Fin n) (srcOut tgtOut : Fin m → Bool) (f : Fin m → ℤ),
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → t ≤ (bidirected_multigraph_edge_cut src tgt S).card) →
      (∀ e, 1 ≤ f e ∧ f e < (q : ℤ)) →
      (∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) →
      (q : ℤ) ∣ bidirected_oriented_negative_sum srcOut tgtOut f →
      bidirected_modular_flow_has_bounded_lift src tgt srcOut tgtOut q B f) →
    q - 1 ≤ B ∧ q - 1 ≤ t * max 1 (B + 1 - q) := by
  intro hall
  refine ⟨?_, slift_loop_star q t B hq ht hall⟩
  by_contra! hB
  let src : Fin (q*t) → Fin 2 := fun _ => 0
  let tgt : Fin (q*t) → Fin 2 := fun _ => 1
  let so : Fin (q*t) → Bool := fun _ => true
  let to' : Fin (q*t) → Bool := fun _ => false
  let f : Fin (q*t) → ℤ := fun _ => 1
  have hcut : ∀ S : Finset (Fin 2), S.Nonempty → S ≠ Finset.univ →
      t ≤ (bidirected_multigraph_edge_cut src tgt S).card := by
    intro S hn hu
    obtain ⟨i,hi⟩ := slift_separates (d := 1) S hn hu
    fin_cases i
    have he : ¬ ((0 : Fin 2) ∈ S ↔ 1 ∈ S) := fun h => hi h.symm
    simpa [bidirected_multigraph_edge_cut, src, tgt, he] using
      (Nat.mul_le_mul_right t (show 1 ≤ q by omega))
  have hflow : ∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow src tgt so to' f v := by
    intro v
    fin_cases v <;> simp [bidirected_multigraph_net_flow, src,tgt,so,to',f]
  obtain ⟨g,hg,hb⟩ := hall 2 (q*t) src tgt so to' f hcut
    (fun e => by unfold f; omega) hflow (by simp [bidirected_oriented_negative_sum,so,to'])
  have hs := hg 0
  simp [bidirected_multigraph_net_flow,src,tgt,so] at hs
  have hp : 0 < ∑ e, g e := by
    apply Finset.sum_pos
    · intro e _
      exact bidirected_congruent_lift_pos_of_lt_mod_sub_one q B (g e) hB
        (hb e).2.2 (hb e).2.1
    · exact ⟨⟨0, Nat.mul_pos (by omega) ht⟩, Finset.mem_univ _⟩
  omega
