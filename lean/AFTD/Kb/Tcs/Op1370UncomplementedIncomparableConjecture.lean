import AFTD.Prelude
import AFTD.Kb.Tcs.IsUncomplemented
import AFTD.Kb.Tcs.StronglyIncomparable
import AFTD.Kb.Tcs.Op1370ColoredDownsetStrictDefect
import AFTD.Kb.Tcs.F

/-!
# op_1370_uncomplemented_incomparable_conjecture

Topic: combinatorics   Node: e485cee308f9

Provenance: formalization of a published result. Source: Conjecture 4.3 of arXiv:2611.12199, proved in arXiv:2611.37859, Theorem 1.2. The stored statement specializes the latter theorem to 3 ≤ t ≤ n with all t families nonempty.

Conjecture 4.3 of arXiv:2611.12199 (OP-1370): for all integers `n ≥ 3` and `3 ≤ t ≤ n`, if `𝒜 : Fin t → Finset (Finset (Fin n))` is a family such that each `𝒜 i` is non-empty and uncomplemented, and `𝒜` is strongly incomparable, then `∑ i : Fin t, (𝒜 i).card ≤ 2 ^ (n - 1) - 1`.
-/

open Finset IncomparableSlice
namespace IncomparableSlice
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]
theorem orbitBound (A B : F α) (D I : Pred α) (c : Finset α→ℕ)
    (ab : ∀ a∈A,¬D a ∧ ¬I aᶜ) (unc : ∀ a∈A,aᶜ∉A)
    (sub : B⊆region univ D I)
    (col : ∀ a∈B,aᶜ∈B → c a≠c aᶜ)
    (strict : 0<energy univ D I c) :
    2*(A.card+B.card)<2^Fintype.card α := by
  classical
  let C := region univ D I
  let P := pool univ D I
  let K := crossed univ C c
  let T := P∩compls P
  have cp (a : Finset α) : a∈C ↔ D a ∧ I aᶜ := by simp [C,region,reg,compl_eq_univ_sdiff]
  have pp (a : Finset α) : a∈P ↔ D a ∧ I a := by simp [P,pool]
  have kdef (a : Finset α) : a∈K ↔ a∈C ∧ aᶜ∈C ∧ c a≠c aᶜ := by
    simp only [K,crossed,mem_filter,compl_eq_univ_sdiff]
  have tdef (a : Finset α) : a∈T ↔ a∈C ∧ aᶜ∈C := by
    change a∈P∩compls P ↔ _
    simp only [mem_inter,mem_compls,pp,cp,compl_compl]
    tauto
  have kt : K⊆T := fun a h => (tdef a).mpr ⟨((kdef a).mp h).1,((kdef a).mp h).2.1⟩
  have tm : T\K⊆(C\B)∪compls (C\B) := by
    intro a ha
    obtain ⟨ht,nk⟩ := mem_sdiff.mp ha
    obtain ⟨ac,bc⟩ := (tdef a).mp ht
    by_cases ha : a∈B
    · apply mem_union_right
      apply mem_compls.mpr
      exact mem_sdiff.mpr ⟨bc,fun hb => nk ((kdef _).mpr ⟨ac,bc,col _ ha hb⟩)⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ac,ha⟩)
  have cnt := (card_le_card tm).trans (card_union_le _ _)
  rw [card_compls] at cnt
  have sub' : B⊆C := sub
  have tk := card_sdiff_add_card_eq_card kt
  have cb := card_sdiff_add_card_eq_card sub'
  have ad : Disjoint A (compls A) := disjoint_left.mpr (fun a ha hb => unc a ha (mem_compls.mp hb))
  have avoid (a : Finset α) (ha : a∈A) : a∉P ∧ aᶜ∉P :=
    ⟨fun h => (ab a ha).1 ((pp _).mp h).1,fun h => (ab a ha).2 ((pp _).mp h).2⟩
  have pd : Disjoint (A∪compls A) (P∪compls P) := by
    apply disjoint_left.mpr
    intro a ha hp
    rcases mem_union.mp ha with h | h
    · rcases mem_union.mp hp with h' | h'
      · exact (avoid a h).1 h'
      · exact (avoid a h).2 (mem_compls.mp h')
    · have u := mem_compls.mp h
      have v := avoid _ u
      rw [compl_compl] at v
      rcases mem_union.mp hp with h' | h'
      · exact v.2 h'
      · exact v.1 (mem_compls.mp h')
  have size := card_le_card (subset_univ ((A∪compls A)∪(P∪compls P)))
  rw [card_union_of_disjoint pd,card_union_of_disjoint ad,card_compls] at size
  have ps := card_union_add_card_inter P (compls P)
  rw [card_compls] at ps
  change _ + T.card=P.card+P.card at ps
  have allSize : (univ : F α).card=2^Fintype.card α := by simp
  rw [allSize] at size
  rw [energyCount] at strict
  change 0<2*(P.card:ℤ)-2*(C.card:ℤ)-(K.card:ℤ) at strict
  omega
end
end IncomparableSlice
open Finset IncomparableSlice

/-- Conjecture 4.3 of arXiv:2611.12199 (OP-1370): maximum total size of t non-empty strongly incomparable uncomplemented families of subsets of [n] is 2^(n-1) - 1. -/
theorem op_1370_uncomplemented_incomparable_conjecture (n t : ℕ) (hn : 3 ≤ n) (ht : 3 ≤ t) (htn : t ≤ n) (𝒜 : Fin t → Finset (Finset (Fin n))) (hne : ∀ i, (𝒜 i).Nonempty) (hunc : ∀ i, is_uncomplemented (𝒜 i)) (hinc : strongly_incomparable 𝒜) : ∑ i, (𝒜 i).card ≤ 2 ^ (n - 1) - 1 := by
  classical
  let V := (univ : Finset (Fin n))
  let o : Fin t := ⟨0,by omega⟩
  let J := (univ : Finset (Fin t)).erase o
  let B := J.biUnion 𝒜
  let above (a : Finset (Fin n)) (i : Fin t) := i∈J ∧ ∃ x∈𝒜 i,x⊆a
  let D : Pred (Fin n) := fun a => ∃ i∈J,∃ x∈𝒜 i,a⊆x
  let I : Pred (Fin n) := fun a => ∃ i,above aᶜ i
  let color (a : Finset (Fin n)) := if h : ∃ i,above a i then h.choose else o
  let c (a : Finset (Fin n)) := (color a).val
  have ds : lower V D := by
    intro a b _ ab hb
    obtain ⟨i,ij,x,xi,bx⟩ := hb
    exact ⟨i,ij,x,xi,ab.trans bx⟩
  have is' : lower V I := by
    intro a b _ ab hb
    obtain ⟨i,ij,x,xi,xb⟩ := hb
    exact ⟨i,ij,x,xi,xb.trans (Finset.compl_subset_compl.mpr ab)⟩
  have choose (a : Finset (Fin n)) (ha : ∃ i,above a i) : above a (color a) := by
    simpa only [color,dif_pos ha] using ha.choose_spec
  have lo (a : Finset (Fin n)) (ha : reg V D I a) : above a (color a) := by
    apply choose
    have ex := ha.2
    change ∃ i,above (univ\a)ᶜ i at ex
    simpa only [←compl_eq_univ_sdiff,compl_compl] using ex
  have matchc {a : Finset (Fin n)} {i j : Fin t} (low : above a i)
      {y : Finset (Fin n)} (yj : y∈𝒜 j) (ay : a⊆y) : i=j := by
    obtain ⟨_,x,xi,xa⟩ := low
    by_contra ne
    exact hinc i j ne _ xi _ yj (xa.trans ay)
  have comp : compatible V D I c := by
    intro a _ b _ ra rb ab
    obtain ⟨j,_,y,yj,by'⟩ := rb.1
    have ca := matchc (lo a ra) yj (ab.trans by')
    have cb := matchc (lo b rb) yj by'
    exact congrArg Fin.val (ca.trans cb.symm)
  have regOf {i : Fin t} (ij : i∈J) {a} (ai : a∈𝒜 i) : reg V D I a := by
    refine ⟨⟨i,ij,a,ai,Subset.rfl⟩,?_⟩
    change ∃ j,above (univ\a)ᶜ j
    rw [←compl_eq_univ_sdiff,compl_compl]
    exact ⟨i,ij,a,ai,Subset.rfl⟩
  have assigned {i : Fin t} (ij : i∈J) {a} (ai : a∈𝒜 i) : color a=i :=
    matchc (lo a (regOf ij ai)) ai Subset.rfl
  have missing (a) (ao : a∈𝒜 o) : ¬D a ∧ ¬I aᶜ := by
    constructor
    · rintro ⟨j,jj,b,bj,ab⟩
      exact hinc o j (mem_erase.mp jj).1.symm _ ao _ bj ab
    · intro h
      change ∃ i,above aᶜᶜ i at h
      rw [compl_compl] at h
      obtain ⟨j,jj,b,bj,ba⟩ := h
      exact hinc j o (mem_erase.mp jj).1 _ bj _ ao ba
  have rich : diverse V D I c := by
    let i : Fin t := ⟨1,by omega⟩
    let j : Fin t := ⟨2,by omega⟩
    have ij : i∈J := mem_erase.mpr ⟨fun e => by have h := congrArg Fin.val e; change 1=0 at h; omega,mem_univ _⟩
    have jj : j∈J := mem_erase.mpr ⟨fun e => by have h := congrArg Fin.val e; change 2=0 at h; omega,mem_univ _⟩
    obtain ⟨a,ai⟩ := hne i
    obtain ⟨b,bj⟩ := hne j
    refine ⟨a,subset_univ _,b,subset_univ _,regOf ij ai,regOf jj bj,?_⟩
    change (color a).val≠(color b).val
    rw [assigned ij ai,assigned jj bj]
    change (1:ℕ)≠2
    decide
  obtain ⟨w,wo⟩ := hne o
  have iw : ¬I (V\w) := (missing w wo).2
  have pos := op1370_colored_downset_strict_defect V w D I c (subset_univ _) ds is' comp
    (missing w wo).1 iw rich
  have rb : B⊆region V D I := by
    intro a ha
    obtain ⟨i,ij,ai⟩ := mem_biUnion.mp ha
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),regOf ij ai⟩
  have diff (a) (ha : a∈B) (hb : aᶜ∈B) : c a≠c aᶜ := by
    obtain ⟨i,ij,ai⟩ := mem_biUnion.mp ha
    obtain ⟨j,jj,bj⟩ := mem_biUnion.mp hb
    intro eq
    have e : color a=color aᶜ := Fin.ext eq
    rw [assigned ij ai,assigned jj bj] at e
    subst j
    exact hunc i a ai bj
  have bound := orbitBound (𝒜 o) B D I c missing (hunc o) rb diff pos
  rw [Fintype.card_fin] at bound
  have dis : (J : Set (Fin t)).PairwiseDisjoint 𝒜 := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun a ai aj => hinc i j ne a ai a aj Subset.rfl
  have bc : B.card=∑ i∈J,(𝒜 i).card := card_biUnion dis
  have all := sum_erase_add (univ : Finset (Fin t)) (fun i => (𝒜 i).card) (mem_univ o)
  change (∑ i∈J,(𝒜 i).card)+(𝒜 o).card=∑ i,(𝒜 i).card at all
  rw [←bc] at all
  have pw : 2^n=2^(n-1)*2 := by
    conv_lhs => rw [show n=n-1+1 by omega]
    rw [pow_succ]
  omega
