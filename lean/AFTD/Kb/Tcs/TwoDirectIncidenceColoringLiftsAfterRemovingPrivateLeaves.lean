import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# two_direct_incidence_coloring_lifts_after_removing_private_leaves

Topic: graphs   Node: a3e1afa3c80f

Provenance: helper lemma.

Removing leaves that occur in only one center row cannot create a spurious incidence coloring: color each removed leaf the same as its unique center when lifting the coloring.
-/

theorem two_direct_incidence_coloring_lifts_after_removing_private_leaves {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (col : ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C, ImmuneOne2092.errors (fun j => (N j).filter (fun l => 2 ≤ (C.filter (fun k => l ∈ N k)).card)) R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2) : ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C, ImmuneOne2092.errors N R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  classical
  rcases col with ⟨R, B, hR1, hR2, hbound⟩
  let P : L → Prop := fun l => (C.filter (fun k => l ∈ N k)).card = 1
  let Q : L → Prop := fun l => ∃ i ∈ C, i ∈ R ∧ l ∈ N i
  let B' : Set L := {l | if P l then Q l else l ∈ B}
  refine ⟨R, B', hR1, hR2, ?_⟩
  intro i hi
  have herr : ImmuneOne2092.errors N R B' i =
      ImmuneOne2092.errors (fun j => (N j).filter (fun l => 2 ≤ (C.filter (fun k => l ∈ N k)).card)) R B i := by
    unfold ImmuneOne2092.errors
    apply Finset.card_bijective (e := id) Function.bijective_id
    intro l
    simp only [Finset.mem_filter, id_eq]
    by_cases hli : l ∈ N i
    · by_cases hP : P l
      · have hB' : l ∈ B' ↔ Q l := by
          simp [B', hP]
        have hQiff : Q l ↔ i ∈ R := by
          constructor
          · rintro ⟨j, hjC, hjR, hjl⟩
            have hi_mem : i ∈ C.filter (fun k => l ∈ N k) := Finset.mem_filter.mpr ⟨hi, hli⟩
            have hj_mem : j ∈ C.filter (fun k => l ∈ N k) := Finset.mem_filter.mpr ⟨hjC, hjl⟩
            have hle : (C.filter (fun k => l ∈ N k)).card ≤ 1 := by
              exact le_of_eq hP
            have heq : i = j := Finset.card_le_one.mp hle i hi_mem j hj_mem
            simpa [heq] using hjR
          · intro hiR
            exact ⟨i, hi, hiR, hli⟩
        have hcount : ¬ (2 ≤ (C.filter (fun k => l ∈ N k)).card) := by
          rw [hP]
          norm_num
        simp [hli, hB', hQiff, hcount]
      · have hcount : 2 ≤ (C.filter (fun k => l ∈ N k)).card := by
          have hmem : i ∈ C.filter (fun k => l ∈ N k) := Finset.mem_filter.mpr ⟨hi, hli⟩
          have hpos : 0 < (C.filter (fun k => l ∈ N k)).card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        have hB' : (l ∈ B' ↔ l ∈ B) := by
          simp [B', hP]
        simp [hli, hB', hcount]
    · simp [hli]
  rw [herr]
  exact hbound i hi
