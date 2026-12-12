import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices

/-!
# two_direct_incidence_coloring_gives_two_cut

Topic: graphs   Node: 93ba9656eb57

Provenance: helper lemma.

A nontrivial incidence coloring with mismatch budget two lifts to a two-cut when every edge between the noncubic centers is one of two specified edges and the remaining vertices have independent neighborhoods and degree at most three.
-/

open scoped Classical in
private lemma two_direct_incidence_coloring_gives_two_cut_between_neighbor
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : Finset V) (i : V) (hi : i ∈ Pᶜ) :
    (G.between (P : Set V) ((Pᶜ : Finset V) : Set V)).neighborFinset i = G.neighborFinset i ∩ P := by
  ext j
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.between_adj, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_coe]
  constructor
  · rintro ⟨hadj, hm | hm⟩
    · exact absurd hm.1 (by simpa using hi)
    · exact ⟨hadj, hm.2⟩
  · rintro ⟨hadj, hjP⟩
    exact ⟨hadj, Or.inr ⟨by simpa using hi, hjP⟩⟩

open scoped Classical in
private lemma two_direct_incidence_coloring_gives_two_cut_sym2_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i a b : V) (R : Set V) (S : Finset V)
    (hadj : ∀ j ∈ S, G.Adj i j)
    (hmis : ∀ j ∈ S, ¬(j ∈ R ↔ i ∈ R))
    (hdiag : ∀ j ∈ S, s(i,j) = s(a,b)) :
    S.card ≤ ImmuneOne2092.penalty R a b i := by
  by_cases hC : (i = a ∨ i = b) ∧ ¬(a ∈ R ↔ b ∈ R)
  · rw [ImmuneOne2092.penalty, if_pos hC]
    rw [Finset.card_le_one]
    intro x hx y hy
    have hxx : s(i,x) = s(a,b) := hdiag x hx
    have hyy : s(i,y) = s(a,b) := hdiag y hy
    have hxy : s(i,x) = s(i,y) := hxx.trans hyy.symm
    rcases Sym2.eq_iff.mp hxy with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact absurd h2.symm (G.ne_of_adj (hadj x hx))
  · rw [ImmuneOne2092.penalty, if_neg hC]
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hji : s(i,j) = s(a,b) := hdiag j hj
    rcases Sym2.eq_iff.mp hji with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hC ⟨Or.inl h1, fun hab => (hmis j hj) (by rw [h1, h2]; exact hab.symm)⟩
    · exact hC ⟨Or.inr h1, fun hab => (hmis j hj) (by rw [h1, h2]; exact hab)⟩

open scoped Classical in
private lemma two_direct_incidence_coloring_gives_two_cut_s2_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (a b c d : V) (R : Set V) (i : V) (hi : i ∈ Pᶜ)
    (only : (G.between ((Pᶜ : Finset V) : Set V) ((Pᶜ : Finset V) : Set V)).edgeFinset ⊆ {s(a,b), s(c,d)})
    (S2 : Finset V)
    (hadj : ∀ j ∈ S2, G.Adj i j)
    (hS2P : ∀ j ∈ S2, j ∉ (P : Set V))
    (hmis : ∀ j ∈ S2, ¬(j ∈ R ↔ i ∈ R)) :
    S2.card ≤ ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i := by
  have hiPc : i ∈ ((Pᶜ : Finset V) : Set V) := by simpa only [Finset.mem_coe] using hi
  set Tab := S2.filter (fun j => s(i,j) = s(a,b)) with hTab
  set Tcd := S2.filter (fun j => s(i,j) = s(c,d)) with hTcd
  have hTabcard : Tab.card ≤ ImmuneOne2092.penalty R a b i := by
    apply two_direct_incidence_coloring_gives_two_cut_sym2_bound G i a b R Tab
    · intro j hj; exact hadj j (Finset.mem_filter.mp hj).1
    · intro j hj; exact hmis j (Finset.mem_filter.mp hj).1
    · intro j hj; exact (Finset.mem_filter.mp hj).2
  have hTcdcard : Tcd.card ≤ ImmuneOne2092.penalty R c d i := by
    apply two_direct_incidence_coloring_gives_two_cut_sym2_bound G i c d R Tcd
    · intro j hj; exact hadj j (Finset.mem_filter.mp hj).1
    · intro j hj; exact hmis j (Finset.mem_filter.mp hj).1
    · intro j hj; exact (Finset.mem_filter.mp hj).2
  have hsub : S2 ⊆ Tab ∪ Tcd := by
    intro j hj
    have hjPc : j ∈ ((Pᶜ : Finset V) : Set V) := by
      have := hS2P j hj
      simpa only [Finset.mem_compl, Finset.mem_coe] using this
    have hmem : s(i,j) ∈ (G.between ((Pᶜ : Finset V) : Set V) ((Pᶜ : Finset V) : Set V)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hadj j hj, Or.inl ⟨hiPc, hjPc⟩⟩
    have := only hmem
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩)
  calc S2.card ≤ (Tab ∪ Tcd).card := Finset.card_le_card hsub
    _ ≤ Tab.card + Tcd.card := Finset.card_union_le _ _
    _ ≤ ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i :=
        Nat.add_le_add hTabcard hTcdcard

open scoped Classical in
theorem two_direct_incidence_coloring_gives_two_cut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : Finset V) (low : ∀ i ∈ P, G.neighborFinset i ⊆ Pᶜ) (cub : ∀ i ∈ P, G.degree i ≤ 3) (a b c d : V) (only : (G.between ((Pᶜ : Finset V) : Set V) ((Pᶜ : Finset V) : Set V)).edgeFinset ⊆ {s(a,b), s(c,d)}) (col : ∃ (R B : Set V), (∃ i ∈ Pᶜ, i ∈ R) ∧ (∃ i ∈ Pᶜ, i ∉ R) ∧ ∀ i ∈ Pᶜ, ImmuneOne2092.errors (fun j => (G.between (P : Set V) ((Pᶜ : Finset V) : Set V)).neighborFinset j) R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2) : graph_has_d_cut G 2 := by
  obtain ⟨R, B, h1, h2, h3⟩ := col
  set Rnew : Set V := fun v => if v ∈ (P : Set V) then v ∈ B else v ∈ R with hRnewdef
  have hRnewP : ∀ v, v ∈ (P : Set V) → (v ∈ Rnew ↔ v ∈ B) := by
    intro v hv
    simp only [hRnewdef]
    change (if v ∈ (P : Set V) then v ∈ B else v ∈ R) ↔ v ∈ B
    rw [if_pos hv]
  have hRnewPc : ∀ v, v ∉ (P : Set V) → (v ∈ Rnew ↔ v ∈ R) := by
    intro v hv
    simp only [hRnewdef]
    change (if v ∈ (P : Set V) then v ∈ B else v ∈ R) ↔ v ∈ R
    rw [if_neg hv]
  refine ImmuneMixed2092.repaired_cut G P low cub Rnew ?_ ?_ ?_
  · obtain ⟨i, hi, hRi⟩ := h1
    have hiP : i ∉ (P : Set V) := by
      have h := hi; simp only [Finset.mem_compl] at h; exact h
    exact ⟨i, hi, (hRnewPc i hiP).mpr hRi⟩
  · obtain ⟨i, hi, hRi⟩ := h2
    have hiP : i ∉ (P : Set V) := by
      have h := hi; simp only [Finset.mem_compl] at h; exact h
    exact ⟨i, hi, fun h => hRi ((hRnewPc i hiP).mp h)⟩
  · intro i hi
    have hiP : i ∉ (P : Set V) := by
      have h := hi; simp only [Finset.mem_compl] at h; exact h
    have hRi : i ∈ Rnew ↔ i ∈ R := hRnewPc i hiP
    have hcap := h3 i hi
    have hE1 : ((G.neighborFinset i).filter (fun j => j ∈ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))).card
        = ImmuneOne2092.errors (fun j => (G.between (P : Set V) ((Pᶜ : Finset V) : Set V)).neighborFinset j) R B i := by
      have step1 : (G.neighborFinset i).filter (fun j => j ∈ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))
          = (G.neighborFinset i).filter (fun j => j ∈ (P : Set V) ∧ ¬(j ∈ B ↔ i ∈ R)) := by
        apply Finset.filter_congr
        intro j hj
        by_cases hjP : j ∈ (P : Set V)
        · have hQiff : (j ∈ Rnew ↔ i ∈ Rnew) ↔ (j ∈ B ↔ i ∈ R) := by
            simp only [hRnewP j hjP, hRi]
          simp only [hjP, hQiff]
        · simp only [hjP, false_and]
      have step2 : (G.neighborFinset i).filter (fun j => j ∈ (P : Set V) ∧ ¬(j ∈ B ↔ i ∈ R))
          = (G.neighborFinset i ∩ P).filter (fun j => ¬(j ∈ B ↔ i ∈ R)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_coe]
        tauto
      rw [step1, step2]
      have hnb := two_direct_incidence_coloring_gives_two_cut_between_neighbor G P i hi
      simp only [ImmuneOne2092.errors]
      rw [hnb]
    have hE2 : ((G.neighborFinset i).filter (fun j => j ∉ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))).card
        ≤ ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i := by
      have heq : (G.neighborFinset i).filter (fun j => j ∉ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))
          = (G.neighborFinset i).filter (fun j => j ∉ (P : Set V) ∧ ¬(j ∈ R ↔ i ∈ R)) := by
        apply Finset.filter_congr
        intro j hj
        by_cases hjP : j ∈ (P : Set V)
        · simp [hjP]
        · have hQiff : (j ∈ Rnew ↔ i ∈ Rnew) ↔ (j ∈ R ↔ i ∈ R) := by
            simp only [hRnewPc j hjP, hRi]
          simp only [hQiff]
      rw [heq]
      exact two_direct_incidence_coloring_gives_two_cut_s2_bound G P a b c d R i hi only _
        (fun j hj => (SimpleGraph.mem_neighborFinset G i j).mp (Finset.mem_filter.mp hj).1)
        (fun j hj => (Finset.mem_filter.mp hj).2.1)
        (fun j hj => (Finset.mem_filter.mp hj).2.2)
    have hsplit : ImmuneMixed2092.opp (G.neighborFinset i) Rnew i
        = (G.neighborFinset i).filter (fun j => j ∈ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))
          ∪ (G.neighborFinset i).filter (fun j => j ∉ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew)) := by
      have e1 : ImmuneMixed2092.opp (G.neighborFinset i) Rnew i
          = (G.neighborFinset i).filter (fun j => (j ∈ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew)) ∨ (j ∉ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))) := by
        simp only [ImmuneMixed2092.opp]
        apply Finset.filter_congr
        intro j hj
        tauto
      rw [e1, Finset.filter_or]
    rw [hsplit]
    calc ((G.neighborFinset i).filter (fun j => j ∈ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))
            ∪ (G.neighborFinset i).filter (fun j => j ∉ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))).card
        ≤ ((G.neighborFinset i).filter (fun j => j ∈ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))).card
          + ((G.neighborFinset i).filter (fun j => j ∉ (P : Set V) ∧ ¬(j ∈ Rnew ↔ i ∈ Rnew))).card :=
            Finset.card_union_le _ _
      _ ≤ ImmuneOne2092.errors (fun j => (G.between (P : Set V) ((Pᶜ : Finset V) : Set V)).neighborFinset j) R B i
            + (ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i) :=
            Nat.add_le_add hE1.le hE2
      _ ≤ 2 := by rw [Nat.add_assoc] at hcap; exact hcap
