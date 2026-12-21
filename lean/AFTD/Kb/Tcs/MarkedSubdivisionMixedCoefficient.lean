import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionIncidentInverseRow

/-!
# marked_subdivision_mixed_coefficient

Topic: graphs   Node: d1ffa4b15128

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Let C be another such solution with the same off-diagonal entries and subdivision diagonal zero set, and write D=C⁻¹. Fix an old vertex k and any index t. There is a scalar a such that if t is a zero subdivision e and i is an endpoint with A[e,i](B[i,e]+D[i,e]) ≠ 1, then A[e,i]D[i,k] = a(A[e,i](B[i,e]+D[i,e])−1). Assume also minimum degree of H at least three.
-/

theorem marked_subdivision_mixed_coefficient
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
    (_hd : ∀ i : V, 3 ≤ H.degree i)
    (hag : ∀ i j, i ≠ j → A i j = C i j)
    (hzero : ∀ e : H.edgeSet, A (.inr e) (.inr e) = 0 ↔ C (.inr e) (.inr e) = 0)
    (k : V) (t : V ⊕ H.edgeSet) :
    ∃ a : ℝ, ∀ e : H.edgeSet, t = .inr e → A t t = 0 →
      ∀ i ∈ (e : Sym2 V), A t (.inl i) * (A⁻¹ (.inl i) t + C⁻¹ (.inl i) t) ≠ 1 →
        A t (.inl i) * C⁻¹ (.inl i) (.inl k) =
        a * (A t (.inl i) * (A⁻¹ (.inl i) t + C⁻¹ (.inl i) t) - 1) := by
  cases t with
  | inl t => exact ⟨0, fun _ h => by cases h⟩
  | inr t =>
    by_cases he0 : A (.inr t) (.inr t) = 0
    swap
    · exact ⟨0,fun _ _ h => (he0 h).elim⟩
    obtain ⟨e,he⟩ := t
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij := H.mem_edgeSet.mp he
      let e : H.edgeSet := ⟨s(i,j),he⟩
      let s : V ⊕ H.edgeSet := Sum.inr e
      let F := fun z : V => A s (.inl z) * (A⁻¹ (.inl z) s + C⁻¹ (.inl z) s) - 1
      let Y := fun z : V => A s (.inl z) * C⁻¹ (.inl z) (.inl k)
      have ai := hag s (.inl i) (by simp [s])
      have aj := hag s (.inl j) (by simp [s])
      have a := (marked_subdivision_incident_inverse_row H u v huv A hs hp ha hz i j hij).1 s
      have row := (marked_subdivision_incident_inverse_row H u v huv C cs cp ca cz i j hij).1
      have c := row s
      have w := row (.inl k)
      have ce0 := (hzero e).mp he0
      change C s s = 0 at ce0
      change A s s * A⁻¹ s s + A s (.inl i) * A⁻¹ (.inl i) s +
        A s (.inl j) * A⁻¹ (.inl j) s = if s=s then 1 else 0 at a
      change C s s * C⁻¹ s s + C s (.inl i) * C⁻¹ (.inl i) s +
        C s (.inl j) * C⁻¹ (.inl j) s = if s=s then 1 else 0 at c
      change C s s * C⁻¹ s (.inl k) + C s (.inl i) * C⁻¹ (.inl i) (.inl k) +
        C s (.inl j) * C⁻¹ (.inl j) (.inl k) = if s=.inl k then 1 else 0 at w
      rw [hz,mul_zero,zero_add,if_pos rfl] at a
      rw [cz,mul_zero,zero_add,if_pos rfl,← ai,← aj] at c
      rw [ce0,zero_mul,zero_add,if_neg (show s ≠ .inl k by simp [s]),← ai,← aj] at w
      have f : F j = -F i := by unfold F; linarith
      have y : Y j = -Y i := by unfold Y; linarith
      refine ⟨Y i / F i,?_⟩
      intro t eq _ z hZ hn
      have te : t=e := (Sum.inr.inj eq).symm
      subst t
      change Y z = Y i / F i * F z
      have nz : F z ≠ 0 := sub_ne_zero.mpr hn
      change z ∈ s(i,j) at hZ
      rcases Sym2.mem_iff.mp hZ with rfl|rfl
      · exact (div_mul_cancel₀ _ nz).symm
      · rw [f] at nz
        rw [y,f,mul_neg,div_mul_cancel₀ _ (neg_ne_zero.mp nz)]
