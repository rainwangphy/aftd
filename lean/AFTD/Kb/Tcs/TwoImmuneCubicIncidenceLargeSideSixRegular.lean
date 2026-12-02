import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneFourVertexHasAtMostOneCubicNeighborOfIndependentNeighbors
import AFTD.Kb.Tcs.TwoImmuneFiveCubicNeighborsForceLargePartnerOrCompleteBlock
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# two_immune_cubic_incidence_large_side_six_regular

Topic: graphs   Node: ca5223b04f2f

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384.

In a finite 2-immune bipartite graph on at least five vertices, if one side is cubic and the other side has at least four vertices of degrees at most six, every vertex of that other side has degree six.
-/

open Finset
open scoped Classical
namespace ImmuneCover2092
variable {I L : Type*} [DecidableEq I] [DecidableEq L]

theorem meet_of_sum {A B C : Finset L} (ha : A ⊆ C) (hb : B ⊆ C)
    (h : C.card < A.card + B.card) : (A ∩ B).Nonempty := by
  have e := Finset.card_union_add_card_inter A B
  have l := Finset.card_le_card (Finset.union_subset ha hb)
  apply Finset.card_pos.mp
  omega

omit [DecidableEq I] [DecidableEq L] in
theorem mass_lb (S : Finset I) (F : I → Finset L) (low : ∀ i ∈ S, 3 ≤ (F i).card) :
    3*S.card + (S.filter (fun i => 4 ≤ (F i).card)).card ≤ ∑ i ∈ S, (F i).card := by
  have l := Finset.sum_le_sum (s := S) (f := fun i => 3 + (if 4 ≤ (F i).card then 1 else 0 : ℕ))
    (g := fun i => (F i).card) (by
      intro i hi
      have := low i hi
      split <;> omega)
  simpa [Finset.sum_add_distrib, Nat.mul_comm] using l

theorem six_cover (A : Finset L) (S : Finset I) (F : I → Finset L) (six : A.card = 6)
    (sub : ∀ i ∈ S, F i ⊆ A) (low : ∀ i ∈ S, 3 ≤ (F i).card)
    (cap : ∀ i ∈ S, (F i).card ≤ 4) (mass : (∑ i ∈ S, (F i).card) ≤ 12)
    (cover : ∀ D ⊆ A, D.card = 2 → ∃ i ∈ S, 3 ≤ (F i \ D).card) :
    S.card = 3 ∧ 11 ≤ ∑ i ∈ S, (F i).card ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (F i ∩ F j).Nonempty := by
  classical
  let X := S.filter (fun i => 4 ≤ (F i).card)
  have bound : 3*S.card + X.card ≤ ∑ i ∈ S, (F i).card := mass_lb S F low
  have four : 2 ≤ X.card := by
    by_contra! few
    by_cases emp : X = ∅
    · have all3 (i : I) (hi : i ∈ S) : (F i).card = 3 := by
        have ne : i ∉ X := by simp [emp]
        have : ¬4 ≤ (F i).card := fun h => ne (Finset.mem_filter.mpr ⟨hi,h⟩)
        have := low i hi
        omega
      have coveredPairs : A.powersetCard 2 ⊆ S.biUnion (fun i => (A \ F i).powersetCard 2) := by
        intro D hD
        obtain ⟨da,dc⟩ := Finset.mem_powersetCard.mp hD
        obtain ⟨i,hi,hd⟩ := cover D da dc
        have e := Finset.card_sdiff_add_card_inter (F i) D
        have zz : (F i ∩ D).card = 0 := by have := all3 i hi; omega
        refine Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_powersetCard.mpr ⟨?_,dc⟩⟩
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨da hx,fun h => ?_⟩
        have pos := Finset.card_pos.mpr (show (F i ∩ D).Nonempty from ⟨x,Finset.mem_inter.mpr ⟨h,hx⟩⟩)
        omega
      have l := (Finset.card_le_card coveredPairs).trans (Finset.card_biUnion_le (t := fun i => (A \ F i).powersetCard 2))
      have q (i : I) (hi : i ∈ S) : ((A \ F i).powersetCard 2).card = 3 := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (sub i hi),six,all3 i hi]
        decide
      rw [Finset.sum_congr rfl q,Finset.card_powersetCard,six] at l
      norm_num [Nat.choose] at l
      omega
    · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr emp
      have ha' := Finset.mem_filter.mp ha
      have ac : (F a).card = 4 := le_antisymm (cap _ ha'.1) ha'.2
      let R := S.erase a
      have sr : R.card+1 = S.card := Finset.card_erase_add_one ha'.1
      have xp := Finset.card_pos.mpr (show X.Nonempty from ⟨a,ha⟩)
      have rcap : R.card ≤ 2 := by omega
      have h3 (i : I) (hi : i ∈ R) : (F i).card = 3 := by
        have is := Finset.mem_of_mem_erase hi
        have ne := Finset.ne_of_mem_erase hi
        by_contra! hh
        have xi : i ∈ X := Finset.mem_filter.mpr ⟨is,by have := low i is; omega⟩
        have two := Finset.one_lt_card.mpr ⟨i,xi,a,ha,ne⟩
        omega
      have meet (i : R) : (F a ∩ F (i : I)).Nonempty :=
        meet_of_sum (sub a ha'.1) (sub _ (Finset.mem_of_mem_erase i.property)) (by rw [six,ac,h3 _ i.property]; decide)
      let p (i : R) := (meet i).choose
      have hp (i : R) : p i ∈ F a ∧ p i ∈ F (i : I) := Finset.mem_inter.mp (meet i).choose_spec
      let K := R.attach.image p
      have ks : K ⊆ F a := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact (hp i).1
      have kc : K.card ≤ 2 := (Finset.card_image_le.trans (by simpa using rcap))
      obtain ⟨D,kd,da,dc⟩ := Finset.exists_subsuperset_card_eq ks kc (by omega : 2 ≤ (F a).card)
      obtain ⟨i,is,hi⟩ := cover D (da.trans (sub a ha'.1)) dc
      by_cases eq : i = a
      · subst i; rw [Finset.card_sdiff_of_subset da,ac,dc] at hi; omega
      · have ir : i ∈ R := Finset.mem_erase.mpr ⟨eq,is⟩
        let t : R := ⟨i,ir⟩
        have pk : p t ∈ K := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
        have pos := Finset.card_pos.mpr (show (F i ∩ D).Nonempty from ⟨p t,Finset.mem_inter.mpr ⟨(hp t).2,kd pk⟩⟩)
        have e := Finset.card_sdiff_add_card_inter (F i) D
        have := h3 i ir
        omega
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp four
  have is := (Finset.mem_filter.mp hi).1
  have js := (Finset.mem_filter.mp hj).1
  have ic := (Finset.mem_filter.mp hi).2
  have jc := (Finset.mem_filter.mp hj).2
  have sc : 3 ≤ S.card := by
    by_contra! few
    have sub2 : ({i,j}:Finset I) ⊆ S := Finset.insert_subset is (Finset.singleton_subset_iff.mpr js)
    have eq : ({i,j}:Finset I) = S := Finset.eq_of_subset_of_card_le sub2 (by simp [ij]; omega)
    have e := Finset.card_union_add_card_inter (F i) (F j)
    have l := Finset.card_le_card (Finset.union_subset (sub i is) (sub j js))
    obtain ⟨D,ds,dc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (F i ∩ F j).card)
    obtain ⟨t,ht,htd⟩ := cover D (ds.trans (Finset.inter_subset_left.trans (sub i is))) dc
    rw [← eq] at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with ht|ht <;> subst t
    · rw [Finset.card_sdiff_of_subset (ds.trans Finset.inter_subset_left),dc] at htd
      have := cap i is; omega
    · rw [Finset.card_sdiff_of_subset (ds.trans Finset.inter_subset_right),dc] at htd
      have := cap j js; omega
  have eq3 : S.card = 3 := by omega
  refine ⟨eq3,by omega,?_⟩
  intro u hu v hv uv
  apply meet_of_sum (sub u hu) (sub v hv)
  by_contra! few
  have lu := low u hu
  have lv := low v hv
  have u0 : u ∉ X := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have v0 : v ∉ X := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have inc : insert u (insert v X) ⊆ S := Finset.insert_subset hu (Finset.insert_subset hv (Finset.filter_subset _ _))
  have l := Finset.card_le_card inc
  rw [Finset.card_insert_of_notMem (by simp [uv,u0]),Finset.card_insert_of_notMem v0] at l
  omega
end ImmuneCover2092

open Finset
open scoped Classical
noncomputable section
namespace ImmuneIncidence2092
structure Frame (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph V
  L : Finset V
  bip : G.IsBipartiteWith (L : Set V) ((Lᶜ : Finset V) : Set V)
  imm : graph_is_d_immune G 2
  hn : 5 ≤ Fintype.card V
  cubic : ∀ u ∈ L, G.degree u = 3
  cap : ∀ v ∈ Lᶜ, G.degree v ≤ 6

namespace Frame
variable {V : Type*} [Fintype V] [DecidableEq V] (p : Frame V)
abbrev H := p.Lᶜ
abbrev N (x : V) := p.G.neighborFinset x
abbrev common (v w : V) := p.N v ∩ p.N w
abbrev code (v w : V) := (p.common v w).card
theorem sym (u v : V) : u ∈ p.N v ↔ v ∈ p.N u :=
  (p.G.mem_neighborFinset _ _).trans ((p.G.adj_comm _ _).trans (p.G.mem_neighborFinset _ _).symm)
theorem lowAdj {u : V} (h : u ∈ p.L) : p.N u ⊆ p.H := by
  intro v hv; exact p.bip.mem_of_mem_adj h ((p.G.mem_neighborFinset _ _).mp hv)
theorem highAdj {u : V} (h : u ∈ p.H) : p.N u ⊆ p.L := by
  intro v hv; exact p.bip.mem_of_mem_adj' h ((p.G.mem_neighborFinset _ _).mp hv).symm
theorem tri {v : V} (h : v ∈ p.H) : ∀ x y, p.G.Adj v x → p.G.Adj v y → ¬p.G.Adj x y := by
  intro x y ax ay e
  have xl := p.highAdj h ((p.G.mem_neighborFinset _ _).mpr ax)
  have yl := p.highAdj h ((p.G.mem_neighborFinset _ _).mpr ay)
  exact (Finset.mem_compl.mp (p.lowAdj xl ((p.G.mem_neighborFinset _ _).mpr e))) yl
theorem high5 {v : V} (hv : v ∈ p.H) : 5 ≤ p.G.degree v := by
  have d := two_immune_min_degree_ge_three p.G p.imm (by have := p.hn; omega) v
  have c : (p.N v).card = p.G.degree v := p.G.card_neighborFinset_eq_degree v
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < (p.N v).card)
  have e := two_immune_edge_high_degree_endpoint p.G p.imm ((p.G.mem_neighborFinset _ _).mp hw)
  have cw := p.cubic w (p.highAdj hv hw)
  by_contra! low
  have eq4 : p.G.degree v = 4 := by omega
  have l := two_immune_four_vertex_has_at_most_one_cubic_neighbor_of_independent_neighbors
    p.G p.imm (by have := p.hn; omega) v eq4 (p.tri hv)
  have eq : (p.N v).filter (fun w => p.G.degree w = 3) = p.N v :=
    Finset.filter_true_of_mem (fun w h => p.cubic w (p.highAdj hv h))
  change ((p.N v).filter _).card ≤ 1 at l
  rw [eq] at l; omega

theorem no_shore {C B : Finset V} (ch : C ⊆ p.H) (bl : B ⊆ p.L)
    (cn : C.Nonempty) (cp : C.card < p.H.card)
    (inside : ∀ u ∈ C, (p.N u \ B).card ≤ 2)
    (outside : ∀ u ∈ p.H, u ∉ C → (p.N u ∩ B).card ≤ 2)
    (touch : ∀ j ∈ B, (p.N j ∩ C).Nonempty)
    (full : ∀ j ∈ p.L, p.N j ⊆ C → j ∈ B) : False := by
  classical
  apply p.imm
  obtain ⟨w,wh,wc⟩ : ∃ w ∈ p.H, w ∉ C := by
    by_contra! h; have := Finset.card_le_card h; omega
  have fresh : w ∉ C ∪ B := by
    intro t; rcases Finset.mem_union.mp t with c|b
    · exact wc c
    · exact (Finset.mem_compl.mp wh) (bl b)
  refine ⟨C ∪ B, ImmuneShore2092.small_side p.G (cn.mono Finset.subset_union_left) ?_ ?_ ?_⟩
  · have lt : C ∪ B ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun e => fresh (e ▸ Finset.mem_univ w)⟩
    simpa using Finset.card_lt_card lt
  · intro u hu
    change p.G.degree u ≤ (p.N u ∩ (C ∪ B)).card + 2
    rcases Finset.mem_union.mp hu with hc|hb
    · have d := inside u hc
      have e := Finset.card_sdiff_add_card_inter (p.N u) B
      have sub : p.N u ∩ B ⊆ p.N u ∩ (C ∪ B) := Finset.inter_subset_inter_left Finset.subset_union_right
      have := Finset.card_le_card sub; rw [p.G.card_neighborFinset_eq_degree] at e; omega
    · obtain ⟨z,hz⟩ := touch u hb
      have e := Finset.mem_inter.mp hz
      have pos := Finset.card_pos.mpr (show (p.N u ∩ (C ∪ B)).Nonempty from
        ⟨z,Finset.mem_inter.mpr ⟨e.1,Finset.mem_union_left _ e.2⟩⟩)
      have := p.cubic u (bl hb); omega
  · intro u hu
    change (p.N u ∩ (C ∪ B)).card ≤ 2
    by_cases h : u ∈ p.H
    · have sub : p.N u ∩ (C ∪ B) ⊆ p.N u ∩ B := by
        intro x hx
        obtain ⟨xn,xb⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp xb with xc|xb
        · exact False.elim ((Finset.mem_compl.mp (ch xc)) (p.highAdj h xn))
        · exact Finset.mem_inter.mpr ⟨xn,xb⟩
      exact (Finset.card_le_card sub).trans (outside u h (fun e => hu (Finset.mem_union_left _ e)))
    · have ul : u ∈ p.L := by simpa using h
      have nsub : ¬ p.N u ⊆ C := fun hh => hu (Finset.mem_union_right _ (full u ul hh))
      obtain ⟨x,xn,xc⟩ := Finset.not_subset.mp nsub
      have xb : x ∉ B := fun t => (Finset.mem_compl.mp (p.lowAdj ul xn)) (bl t)
      have ssub : p.N u ∩ (C ∪ B) ⊂ p.N u := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left,fun eq => by
          have y := (Finset.mem_inter.mp (eq.symm ▸ xn : x ∈ p.N u ∩ (C ∪ B))).2
          exact (Finset.notMem_union.mpr ⟨xc,xb⟩) y⟩
      have lt := Finset.card_lt_card ssub
      have d : (p.N u).card = 3 := (p.G.card_neighborFinset_eq_degree u).trans (p.cubic u ul)
      omega

theorem small_full {C B : Finset V} (cs : C.card ≤ 2) (j : V) (jl : j ∈ p.L)
    (sub : p.N j ⊆ C) : j ∈ B := by
  have l := Finset.card_le_card sub
  have d : (p.N j).card = 3 := (p.G.card_neighborFinset_eq_degree j).trans (p.cubic j jl)
  omega
abbrev internal (C : Finset V) := p.L.filter (fun j => p.N j ⊆ C)

theorem closed_shore {C : Finset V} (hc : C ⊆ p.H) (cn : C.Nonempty) (cp : C.card < p.H.card)
    (inside : ∀ u ∈ C, (p.N u \ p.internal C).card ≤ 2) : False := by
  apply p.no_shore hc (Finset.filter_subset _ _) cn cp inside
  · intro u _ hu
    have eq : p.N u ∩ p.internal C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨jn,jin⟩ := Finset.mem_inter.mp hj
      exact hu ((Finset.mem_filter.mp jin).2 ((p.sym j u).mp jn))
    simp [eq]
  · intro j hj
    have h := Finset.mem_filter.mp hj
    have d : (p.N j).card = 3 := (p.G.card_neighborFinset_eq_degree j).trans (p.cubic j h.1)
    rw [Finset.inter_eq_left.mpr h.2]
    exact Finset.card_pos.mp (by omega)
  · intro j jl sub; exact Finset.mem_filter.mpr ⟨jl,sub⟩

theorem common_mass {v : V} (vH : v ∈ p.H) :
    ∑ w ∈ p.H.erase v, p.code v w = 2 * (p.N v).card := by
  classical
  have entry (w : V) : p.code v w = ∑ j ∈ p.N v, (if w ∈ p.N j then 1 else 0 : ℕ) := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_inter,Finset.mem_filter]
    rw [p.sym j w]
  have column (j : V) (hj : j ∈ p.N v) :
      (∑ w ∈ p.H.erase v, (if w ∈ p.N j then 1 else 0 : ℕ)) = 2 := by
    rw [Finset.sum_boole]
    have jl := p.highAdj vH hj
    have eq : (p.H.erase v).filter (fun w => w ∈ p.N j) = (p.N j).erase v := by
      ext w; simp only [Finset.mem_filter,Finset.mem_erase]; grind [p.lowAdj jl]
    rw [eq,Finset.card_erase_of_mem ((p.sym _ _).mp hj),p.G.card_neighborFinset_eq_degree,p.cubic j jl]
    norm_num
  simp_rw [entry]
  rw [Finset.sum_comm,Finset.sum_congr rfl column]
  simp [Nat.mul_comm]
end Frame
end ImmuneIncidence2092
end

open Finset
open scoped Classical
noncomputable section
namespace ImmuneIncidence2092.Frame
variable {V : Type*} [Fintype V] [DecidableEq V] (p : Frame V)

theorem no_five_common (many : 4 ≤ p.H.card) {a b : V} (ah : a ∈ p.H) (bh : b ∈ p.H)
    (ab : a ≠ b) : p.code a b ≤ 4 := by
  classical
  by_contra! h
  change 4 < (p.common a b).card at h
  obtain ⟨T,ts,tc⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (p.common a b).card)
  let C : Finset V := {a,b}
  have cc : C.card = 2 := by simp [C,ab]
  have ch : C ⊆ p.H := Finset.insert_subset ah (Finset.singleton_subset_iff.mpr bh)
  have aC : a ∈ C := by simp [C]
  have bC : b ∈ C := by simp [C]
  have tsN (u : V) (hu : u ∈ C) : T ⊆ p.N u := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ts.trans Finset.inter_subset_left
    · exact ts.trans Finset.inter_subset_right
  have tl : T ⊆ p.L := (tsN a aC).trans (p.highAdj ah)
  have same (j : V) (jt : j ∈ T) (x : V) (xc : x ∉ C) (jx : j ∈ p.N x) :
      p.N j = insert x C := by
    have sub : insert x C ⊆ p.N j := Finset.insert_subset ((p.sym j x).mp jx)
      (fun u hu => (p.sym j u).mp (tsN u hu jt))
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le sub
    rw [p.G.card_neighborFinset_eq_degree,p.cubic j (tl jt),Finset.card_insert_of_notMem xc,cc]
  have atmost3 (x : V) (xh : x ∈ p.H) (xc : x ∉ C) : (T ∩ p.N x).card ≤ 3 := by
    by_contra! rich
    let K := insert x C
    have kh : K ⊆ p.H := Finset.insert_subset xh ch
    have kc : K.card = 3 := by simp [K,xc,cc]
    apply p.closed_shore kh (Finset.insert_nonempty _ _) (by omega)
    intro u hu
    have si : T ∩ p.N x ⊆ p.N u ∩ p.internal K := by
      intro j hj
      obtain ⟨jt,jx⟩ := Finset.mem_inter.mp hj
      have eq := same j jt x xc jx
      exact Finset.mem_inter.mpr ⟨(p.sym j u).mpr (eq.symm ▸ hu),
        Finset.mem_filter.mpr ⟨tl jt,eq.subset⟩⟩
    have l := Finset.card_le_card si
    have d := p.cap u (kh hu)
    have e := Finset.card_sdiff_add_card_inter (p.N u) (p.internal K)
    rw [p.G.card_neighborFinset_eq_degree] at e; omega
  have overload (B : Finset V) (bt : B ⊆ T) (bc : B.card = 4) :
      ∃ x ∈ p.H, x ∉ C ∧ 3 ≤ (B ∩ p.N x).card := by
    by_contra! h
    apply p.no_shore ch (bt.trans tl) ⟨a,aC⟩ (by omega)
    · intro u hu
      rw [Finset.card_sdiff_of_subset (bt.trans (tsN u hu)),bc,p.G.card_neighborFinset_eq_degree]
      have := p.cap u (ch hu); omega
    · intro u uh uc; rw [Finset.inter_comm]; have := h u uh uc; omega
    · intro j jb
      exact ⟨a,Finset.mem_inter.mpr ⟨(p.sym j a).mp (tsN a aC (bt jb)),aC⟩⟩
    · exact p.small_full (by omega)
  obtain ⟨B,bt,bc⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ T.card)
  obtain ⟨x,xh,xc,xr⟩ := overload B bt bc
  have x3 : (T ∩ p.N x).card = 3 := by
    have l := Finset.card_le_card (Finset.inter_subset_inter_right (u := p.N x) bt)
    have := atmost3 x xh xc; omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (T ∩ p.N x).card)
  obtain ⟨jt,jx⟩ := Finset.mem_inter.mp hj
  have four : (T.erase j).card = 4 := by rw [Finset.card_erase_of_mem jt,tc]
  obtain ⟨y,yh,yc,yr⟩ := overload (T.erase j) (Finset.erase_subset _ _) four
  have yx : y ≠ x := by
    rintro rfl
    have ss : T.erase j ∩ p.N y ⊂ T ∩ p.N y := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_inter_right (Finset.erase_subset _ _),fun eq => by
        have he := (Finset.mem_inter.mp (eq.symm ▸ hj : j ∈ T.erase j ∩ p.N y)).1
        exact Finset.notMem_erase j T he⟩
    have := Finset.card_lt_card ss; omega
  have y3 : 3 ≤ (T ∩ p.N y).card := yr.trans (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _)))
  obtain ⟨k,hk⟩ := ImmuneCover2092.meet_of_sum (C := T)
    (Finset.inter_subset_left (s₁ := T) (s₂ := p.N x))
    (Finset.inter_subset_left (s₁ := T) (s₂ := p.N y)) (by omega)
  obtain ⟨hxt,hyt⟩ := Finset.mem_inter.mp hk
  have eq := same k (Finset.mem_inter.mp hxt).1 x xc (Finset.mem_inter.mp hxt).2
  have yin : y ∈ insert x C := eq ▸ (p.sym k y).mp (Finset.mem_inter.mp hyt).2
  exact yc ((Finset.mem_insert.mp yin).resolve_left yx)

theorem high6 (many : 4 ≤ p.H.card) {v : V} (vh : v ∈ p.H) : p.G.degree v = 6 := by
  have five := p.high5 vh
  have six := p.cap v vh
  by_contra! fail
  have eq : p.G.degree v = 5 := by omega
  obtain ⟨w,wv,share,_⟩ := two_immune_five_cubic_neighbors_force_large_partner_or_complete_block
    p.G p.imm v eq (fun j e => p.cubic j (p.highAdj vh ((p.G.mem_neighborFinset _ _).mpr e))) (p.tri vh)
  have sub : p.N v ⊆ p.N w := fun j hj => (p.G.mem_neighborFinset _ _).mpr (share j ((p.G.mem_neighborFinset _ _).mp hj))
  have card : (p.N v).card = p.G.degree v := p.G.card_neighborFinset_eq_degree v
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (p.N v).card)
  have wh := p.lowAdj (p.highAdj vh hj) ((p.sym j w).mp (sub hj))
  have l := p.no_five_common many vh wh wv.symm
  change (p.N v ∩ p.N w).card ≤ 4 at l
  rw [Finset.inter_eq_left.mpr sub] at l; omega
end ImmuneIncidence2092.Frame
end

open scoped Classical in
theorem two_immune_cubic_incidence_large_side_six_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (immune : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (P : Finset V) (bip : G.IsBipartiteWith (P : Set V) ((Pᶜ : Finset V) : Set V))
    (cubic : ∀ u ∈ P, G.degree u = 3) (cap : ∀ v ∈ Pᶜ, G.degree v ≤ 6) (many : 4 ≤ Pᶜ.card) :
    ∀ v ∈ Pᶜ, G.degree v = 6 := by
  classical
  let p : ImmuneIncidence2092.Frame V := ⟨G,P,bip,immune,hn,cubic,cap⟩
  intro v hv
  exact p.high6 many hv
