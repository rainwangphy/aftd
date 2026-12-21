import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionIncidentInverseRow
import AFTD.Kb.Tcs.MarkedSubdivisionInverseTwoClasses
import AFTD.Kb.Tcs.MarkedSubdivisionPairedEdgeInduction
import AFTD.Kb.Tcs.MarkedSubdivisionMixedCoefficient

/-!
# marked_subdivision_mixed_column_span

Topic: graphs   Node: d30b0ee6173c

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Let C be another such solution with the same off-diagonal entries and subdivision diagonal zero set, and write D=C⁻¹. For every index t and old k, the pointwise product of column t of B and column k of D on the old vertices lies in the span of the three pointwise products of matching columns at t,u,v.
-/

theorem marked_subdivision_mixed_column_span
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (C : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (cs : C.transpose = C)
    (cp : ∀ i j, i ≠ j → (C i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ca : IsUnit C) (cz : ∀ i, C⁻¹ i i = 0)
    (hd : ∀ i : V, 3 ≤ H.degree i)
    (hag : ∀ i j, i ≠ j → A i j = C i j)
    (hzero : ∀ e : H.edgeSet, A (.inr e) (.inr e) = 0 ↔ C (.inr e) (.inr e) = 0)
    (k : V) (t : V ⊕ H.edgeSet) :
    ∃ a b c : ℝ, ∀ i : V,
      A⁻¹ (.inl i) t * C⁻¹ (.inl i) (.inl k) =
      a * (A⁻¹ (.inl i) t * C⁻¹ (.inl i) t) +
      b * (A⁻¹ (.inl i) (.inl u) * C⁻¹ (.inl i) (.inl u)) +
      c * (A⁻¹ (.inl i) (.inl v) * C⁻¹ (.inl i) (.inl v)) := by
  let B := fun i : V => A⁻¹ (.inl i)
  let D := fun i : V => C⁻¹ (.inl i)
  let F := fun (i : V) p => B i p * D i p
  let K : V ⊕ H.edgeSet := .inl k
  obtain ⟨a,ha'⟩ := marked_subdivision_mixed_coefficient H u v huv A hs hp ha hz
    C cs cp ca cz hd hag hzero k t
  let b := (B v t * D v K - a * F v t) / F v (.inl u)
  let c := (B u t * D u K - a * F u t) / F u (.inl v)
  have av := marked_subdivision_inverse_two_classes H u v huv A hs hp ha hz hd
  have cv := marked_subdivision_inverse_two_classes H u v huv C cs cp ca cz hd
  have nz : F u (.inl v) ≠ 0 := mul_ne_zero av.1 cv.1
  have nz' : F v (.inl u) ≠ 0 :=
    mul_ne_zero (fun h => (av.2.1 v).mp h (hz _)) (fun h => (cv.2.1 v).mp h (cz _))
  have z (i) : F i (.inl i) = 0 := by simp [F,B,hz]
  refine ⟨a,b,c,?_⟩
  change ∀ i, B i t * D i K = a * F i t + b * F i (.inl u) + c * F i (.inl v)
  apply marked_subdivision_paired_edge_induction H u v huv A hs hp ha hz C cs cp ca cz hd hag hzero
  · constructor
    · unfold c
      rw [z,mul_zero,add_zero,div_mul_cancel₀ _ nz,add_sub_cancel]
    · unfold b
      rw [z,mul_zero,add_zero,div_mul_cancel₀ _ nz',add_sub_cancel]
  intro i j h e he hn hi
  let s : V ⊕ H.edgeSet := .inr e
  let x := A s (.inl i)
  let y := A s (.inl j)
  have ny : y ≠ 0 := (hp _ _ (by simp [s])).mpr (by
    change j ∈ s(i,j)
    simp)
  have ra (p) : y * B j p = (if s=p then 1 else 0) - x * B i p := by
    have r := (marked_subdivision_incident_inverse_row H u v huv A hs hp ha hz i j h).1 p
    change A (.inr e) (.inr e) * A⁻¹ s p + x * B i p + y * B j p =
      if s=p then 1 else 0 at r
    rw [he,zero_mul,zero_add] at r
    exact eq_sub_of_add_eq' r
  have rc (p) : y * D j p = (if s=p then 1 else 0) - x * D i p := by
    have r := (marked_subdivision_incident_inverse_row H u v huv C cs cp ca cz i j h).1 p
    change C (.inr e) (.inr e) * C⁻¹ s p + C s (.inl i) * D i p + C s (.inl j) * D j p =
      if s=p then 1 else 0 at r
    rw [(hzero e).mp he,zero_mul,zero_add,← hag s (.inl i) (by simp [s]),
      ← hag s (.inl j) (by simp [s])] at r
    exact eq_sub_of_add_eq' r
  let d : ℝ := if s=t then 1 else 0
  have key : d * (x * D i K - a * (x * (B i t + D i t) - d)) = 0 := by
    by_cases st : s=t
    · have r := ha' e st.symm (by rw [← st]; exact he) i (by change i ∈ s(i,j); simp)
      rw [← st] at r
      have e1 : d = 1 := if_pos st
      rw [e1,← st,sub_eq_zero.mpr (show x * D i K = a * (x * (B i s + D i s) - 1) from r hn),mul_zero]
    · rw [show d = 0 from if_neg st,zero_mul]
  have prod (p q) : y^2 * (B j p * D j q) =
      ((if s=p then 1 else 0) - x * B i p) * ((if s=q then 1 else 0) - x * D i q) := by
    rw [← ra,← rc]
    ring
  have vert (l) : y^2 * F j (.inl l) = x^2 * F i (.inl l) := by
    unfold F
    rw [prod,if_neg (show s ≠ .inl l by simp [s])]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 ny)
  rw [mul_add,mul_add,mul_left_comm (y^2) a,mul_left_comm (y^2) b,
    mul_left_comm (y^2) c,vert,vert,prod,if_neg (show s ≠ K by simp [s,K])]
  unfold F at hi ⊢
  rw [prod]
  unfold d at key
  linear_combination x^2 * hi - key
