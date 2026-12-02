import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneEdgeCountWithTwoUnitsOfDirectEdgeSurplus
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# cubic_neighbor_multiplicity_bounds_certify_cuts_with_prescribed_loads

Topic: graphs   Node: 29bde06303fb

Provenance: helper lemma. Original proof toward Question 1 of arXiv:2611.26556 (OP-2092).

Take an independent set of vertices of degree at most three, grouped into classes by identical neighborhoods. Fix a nonconstant coloring of the remaining vertices. For each class with a mixed neighborhood suppose the number of its vertices is bounded by its two color capacities together. If at each fixed vertex the direct crossings plus the opposite capacities of incident mixed classes fit its budget of at most two, the coloring extends to a two-cut respecting each fixed vertex budget.
-/

open Finset
open scoped Classical
noncomputable section
namespace GroupedCut2092
open ImmuneMixed2092
variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

theorem repair_budget (G : SimpleGraph V) (P : Finset V) (low : ∀ i ∈ P, G.neighborFinset i ⊆ Pᶜ)
    (deg : ∀ i ∈ P, G.degree i ≤ 3) (R : Set V)
    (yes : ∃ i ∈ Pᶜ, i ∈ R) (no : ∃ i ∈ Pᶜ, i ∉ R) (budget : V→ℕ)
    (limit : ∀i∈Pᶜ,budget i≤2)
    (hi : ∀ i ∈ Pᶜ, (opp (G.neighborFinset i) R i).card ≤ budget i) :
    ∃ T : Finset V,(∀i∈Pᶜ,i∈T ↔ i∈R) ∧
      (∀i∈Pᶜ,(opp (G.neighborFinset i) (T:Set V) i).card≤budget i) ∧ graph_is_d_cut G 2 T := by
  classical
  let N := fun i => G.neighborFinset i
  let flip := fun i => i ∈ P ∧ 3 ≤ (opp (N i) R i).card
  let S := Finset.univ.filter (fun i => if flip i then i ∉ R else i ∈ R)
  have fixed {i : V} (h : i ∈ Pᶜ) : i ∈ S ↔ i ∈ R := by simp [S,flip,Finset.mem_compl.mp h]
  have all {i : V} (h : flip i) : ∀ j ∈ N i, ¬(j ∈ R ↔ i ∈ R) := by
    have u : (N i).card ≤ 3 := (G.card_neighborFinset_eq_degree i).le.trans (deg i h.1)
    have sub : opp (N i) R i ⊆ N i := Finset.filter_subset _ _
    have low' := h.2
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    intro j hj
    exact (Finset.mem_filter.mp (eq.symm ▸ hj : j ∈ opp (N i) R i)).2
  have bound (i : V) : (opp (N i) (S : Set V) i).card ≤ (if i∈P then 2 else budget i) := by
    by_cases f : flip i
    · have z : opp (N i) (S : Set V) i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro j hj
        obtain ⟨jn,os⟩ := (mem_opp _ _ _ _).mp hj
        have jj := fixed (low i f.1 jn)
        have r := all f j jn
        have ii : i ∈ S ↔ i ∉ R := by simp [S,f]
        apply os; change j ∈ S ↔ i ∈ S; rw [jj,ii]; tauto
      simp [z]
    · have ii : i ∈ S ↔ i ∈ R := by simp [S,f]
      have sub : opp (N i) (S : Set V) i ⊆ opp (N i) R i := by
        intro j hj; obtain ⟨jn,os⟩ := (mem_opp _ _ _ _).mp hj
        apply Finset.mem_filter.mpr; refine ⟨jn,?_⟩
        by_cases fj : flip j
        · have adj := (G.mem_neighborFinset _ _).mp jn
          exact fun e => all fj i ((G.mem_neighborFinset _ _).mpr adj.symm) e.symm
        · have jj : j ∈ S ↔ j ∈ R := by simp [S,fj]
          exact fun e => os (jj.trans (e.trans ii.symm))
      have cap : (opp (N i) R i).card ≤ (if i∈P then 2 else budget i) := by
        by_cases ip : i ∈ P
        · rw [if_pos ip]; have nf : ¬3 ≤ (opp (N i) R i).card := fun h => f ⟨ip,h⟩; omega
        · rw [if_neg ip]; exact hi i (Finset.mem_compl.mpr ip)
      exact (Finset.card_le_card sub).trans cap
  obtain ⟨a,ah,ar⟩ := yes; obtain ⟨b,bh,br⟩ := no
  refine ⟨S,fun i h => fixed h,fun i h => by simpa only [if_neg (Finset.mem_compl.mp h)] using bound i,?_⟩
  have cap2 (i : V) : (opp (N i) (S : Set V) i).card≤2 := by
    have h := bound i; by_cases ip : i∈P
    · simpa [ip] using h
    · rw [if_neg ip] at h; exact h.trans (limit i (Finset.mem_compl.mpr ip))
  refine ⟨⟨a,(fixed ah).mpr ar⟩,⟨b,Finset.mem_compl.mpr (fun h => br ((fixed bh).mp h))⟩,?_,?_⟩
  · intro i ih
    have e : opp (N i) (S : Set V) i = N i \ S := by ext j; simp [opp,ih]
    exact e ▸ cap2 i
  · intro i ih
    have n := Finset.mem_compl.mp ih
    have e : opp (N i) (S : Set V) i = N i ∩ S := by ext j; simp [opp,n]
    exact e ▸ cap2 i

def mixed (N C : Finset V) := (N ∩ C).Nonempty ∧ (N \ C).Nonempty
def slot (P : Finset V) (kind : V→L) (l : L) := P.filter (fun u => kind u=l)
def price (N : L→Finset V) (C : Finset V) (hiRed hiBlue : L→ℕ) (i : V) (l : L) :=
  if i∈N l ∧ mixed (N l) C then (if i∈C then hiBlue l else hiRed l) else 0

theorem grouped_cubic_box (G : SimpleGraph V) (P C : Finset V) (kind : V→L) (N : L→Finset V)
    (closed : ∀ u∈P,G.neighborFinset u ⊆ Pᶜ) (cubic : ∀u∈P,G.degree u≤3)
    (rows : ∀u∈P,G.neighborFinset u=N (kind u))
    (yes : ∃ i∈Pᶜ,i∈C) (no : ∃ i∈Pᶜ,i∉C)
    (hiRed hiBlue : L→ℕ) (cover : ∀ l,mixed (N l) C → (slot P kind l).card≤hiRed l+hiBlue l)
    (budget : V→ℕ) (limit : ∀i∈Pᶜ,budget i≤2)
    (fit : ∀ i∈Pᶜ,(opp (G.neighborFinset i ∩ Pᶜ) (C:Set V) i).card+
        (∑ l : L,price N C hiRed hiBlue i l)≤budget i) :
    ∃ T : Finset V, (∀i∈Pᶜ,i∈T ↔ i∈C) ∧
      (∀i∈Pᶜ,(opp (G.neighborFinset i) (T:Set V) i).card≤budget i) ∧ graph_is_d_cut G 2 T := by
  classical
  let F := slot P kind
  have choose' (l : L) := Finset.exists_subset_card_eq (s := F l) (min_le_right (hiRed l) (F l).card)
  let A (l : L) := (choose' l).choose
  have contained (l : L) : A l⊆F l := (choose' l).choose_spec.1
  have size (l : L) : (A l).card=min (hiRed l) (F l).card := (choose' l).choose_spec.2
  let R : Set V := {v | if v∈P then
    (if mixed (N (kind v)) C then v∈A (kind v) else (N (kind v) ∩ C).Nonempty)
    else v∈C}
  have fixed {i : V} (ih : i∈Pᶜ) : i∈R ↔ i∈C := by simp [R,Finset.mem_compl.mp ih]
  have leaf {u : V} (up : u∈P) {i : V} (ui : G.Adj u i) (nm : ¬mixed (N (kind u)) C) : u∈R ↔ i∈C := by
    have ni : i∈N (kind u) := rows u up ▸ (G.mem_neighborFinset _ _).mpr ui
    simp only [R,Set.mem_setOf_eq,if_pos up,if_neg nm]
    constructor
    · intro h; by_contra ic
      exact nm ⟨h,i,Finset.mem_sdiff.mpr ⟨ni,ic⟩⟩
    · exact fun h => ⟨i,Finset.mem_inter.mpr ⟨ni,h⟩⟩
  have bound (i : V) (ih : i∈Pᶜ) : (opp (G.neighborFinset i) R i).card≤budget i := by
    let E := opp (G.neighborFinset i) R i
    let B := E ∩ P
    have e : E \ P=opp (G.neighborFinset i ∩ Pᶜ) (C:Set V) i := by
      ext j; simp only [E,Finset.mem_sdiff,mem_opp,Finset.mem_inter,Finset.mem_compl,Finset.mem_coe]
      constructor
      · rintro ⟨⟨a,h⟩,jp⟩
        exact ⟨⟨a,jp⟩,fun e => h ((fixed (Finset.mem_compl.mpr jp)).trans (e.trans (fixed ih).symm))⟩
      · rintro ⟨⟨a,jp⟩,h⟩
        exact ⟨⟨a,fun e => h ((fixed (Finset.mem_compl.mpr jp)).symm.trans (e.trans (fixed ih)))⟩,jp⟩
    have cap (l : L) : (B.filter (fun u => kind u=l)).card ≤ price N C hiRed hiBlue i l := by
      let K := B.filter (fun u => kind u=l)
      have data {u : V} (uk : u∈K) : u∈P ∧ u∈F l ∧ u∈G.neighborFinset i ∧ ¬(u∈R ↔ i∈R) ∧ kind u=l := by
        obtain ⟨ur,eq⟩ := Finset.mem_filter.mp uk
        obtain ⟨eu,up⟩ := Finset.mem_inter.mp ur
        obtain ⟨un,opp⟩ := (mem_opp _ _ _ _).mp eu
        exact ⟨up,Finset.mem_filter.mpr ⟨up,eq⟩,un,opp,eq⟩
      by_cases ck : i∈N l ∧ mixed (N l) C
      · have side {u : V} (uk : u∈K) : u∈R ↔ u∈A l := by
          obtain ⟨up,_,_,_,eq⟩ := data uk
          simp [R,up,eq,ck.2]
        unfold price; rw [if_pos ck]
        by_cases ic : i∈C
        · rw [if_pos ic]
          have sub : K⊆F l \ A l := by
            intro u uk; obtain ⟨up,uf,_,op,_⟩ := data uk
            exact Finset.mem_sdiff.mpr ⟨uf,fun a => op (iff_of_true ((side uk).mpr a) ((fixed ih).mpr ic))⟩
          have d := Finset.card_sdiff_add_card_eq_card (contained l)
          have hit := cover l ck.2
          change (F l).card≤_ at hit
          have s := size l; have a := Finset.card_le_card sub; change K.card≤_; omega
        · rw [if_neg ic]
          have sub : K⊆A l := by
            intro u uk; apply (side uk).mp; by_contra ur
            exact (data uk).2.2.2.1 (iff_of_false ur (fun ir => ic ((fixed ih).mp ir)))
          exact (Finset.card_le_card sub).trans ((size l).le.trans (min_le_left _ _))
      · have emp : K=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr; intro u uk
          obtain ⟨up,uf,un,op,eq⟩ := data uk
          have adj := ((G.mem_neighborFinset _ _).mp un).symm
          have ni : i∈N l := by rw [← eq,← rows u up]; exact (G.mem_neighborFinset _ _).mpr adj
          have nm : ¬mixed (N (kind u)) C := by rw [eq]; exact fun m => ck ⟨ni,m⟩
          exact op ((leaf up adj nm).trans (fixed ih).symm)
        change K.card≤_; rw [emp,Finset.card_empty]; omega
    have fibers : B.card=∑ l : L,(B.filter (fun u => kind u=l)).card := Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have c := Finset.sum_le_sum (s := Finset.univ) (fun l _ => cap l)
    have total := Finset.card_sdiff_add_card_inter E P; rw [e] at total
    have p := fit i ih
    change _+B.card=E.card at total; change E.card≤_; omega
  obtain ⟨T,agree,load,cut⟩ := repair_budget G P closed cubic R
    (by obtain ⟨i,ih,m⟩ := yes; exact ⟨i,ih,(fixed ih).mpr m⟩)
    (by obtain ⟨i,ih,m⟩ := no; exact ⟨i,ih,fun h => m ((fixed ih).mp h)⟩) budget limit bound
  exact ⟨T,fun i ih => (agree i ih).trans (fixed ih),load,cut⟩

end GroupedCut2092
end

open scoped Classical in
open GroupedCut2092 in
open ImmuneMixed2092 in
theorem cubic_neighbor_multiplicity_bounds_certify_cuts_with_prescribed_loads {V : Type*} [Fintype V] [DecidableEq V] {L : Type*} [Fintype L] [DecidableEq L] (G : SimpleGraph V) (P C : Finset V) (kind : V→L) (N : L→Finset V)
    (closed : ∀ u∈P,G.neighborFinset u ⊆ Pᶜ) (cubic : ∀u∈P,G.degree u≤3)
    (rows : ∀u∈P,G.neighborFinset u=N (kind u))
    (yes : ∃ i∈Pᶜ,i∈C) (no : ∃ i∈Pᶜ,i∉C)
    (hiRed hiBlue : L→ℕ) (cover : ∀ l,mixed (N l) C → (slot P kind l).card≤hiRed l+hiBlue l)
    (budget : V→ℕ) (limit : ∀i∈Pᶜ,budget i≤2)
    (fit : ∀ i∈Pᶜ,(opp (G.neighborFinset i ∩ Pᶜ) (C:Set V) i).card+
        (∑ l : L,price N C hiRed hiBlue i l)≤budget i) :
    ∃ T : Finset V, (∀i∈Pᶜ,i∈T ↔ i∈C) ∧
      (∀i∈Pᶜ,(opp (G.neighborFinset i) (T:Set V) i).card≤budget i) ∧ graph_is_d_cut G 2 T := by
  exact GroupedCut2092.grouped_cubic_box G P C kind N closed cubic rows yes no hiRed hiBlue cover budget limit fit
