import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionSignatureSum
import AFTD.Kb.Tcs.MatchingRetentionMarkedColors

/-!
# matching_retention_one_extra_color

Topic: combinatorics   Node: a180a96971d9

Provenance: original. Related work: IN-3305, OP-4566. Partial bound toward arXiv:1801.05471 Conjecture 3. Compare arXiv:1905.02883 Theorem 1 applied to the p+1 color classes. Uses the cut records of matching_retention_marked_colors with new nested color tests. Experiment 90000.

Let H be a finite hypergraph with nonempty edges, and W a finite set of vertices in which no p+1 disjoint edges of H fit. Suppose each edge of H is assigned a color from a set of p+1 colors, with disjoint edges assigned different colors. The number of subsets of W containing p disjoint edges, multiplied by 2^(p+2) minus 2, is at most (p+2) times 2^|W|.
-/

namespace Retain.Nested
open Finset Retain.Cuts
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {H M : Finset (Finset V)} {W X : Finset V} {p j : ℕ}
  {Q L S T : Finset C} {c : Finset V → C}

def tests (Q : Finset C) (j : ℕ) :=
  (Q.powersetCard j ×ˢ Q.powersetCard (j+1)).filter fun u => u.1 ⊆ u.2

def accept (j : ℕ) (L : Finset C) (u : Finset C × Finset C) : Prop :=
  if L.card = j then L ⊆ u.2 else L.card = j+1 ∧ u.1 ⊆ L

lemma extend_count (Q : Finset C) (j : ℕ) (F : Finset (Finset C))
    (h : ∀ S ∈ F, S ⊆ Q ∧ S.card = j) :
    ((F ×ˢ Q.powersetCard (j+1)).filter fun u => u.1 ⊆ u.2).card =
      F.card * (Q.card - j) := by
  rw [card_filter,sum_product]
  calc
    _ = ∑ _S ∈ F, (Q.card - j) := by
      apply sum_congr rfl
      intro S hs
      obtain ⟨sq,sc⟩ := h _ hs
      change (∑ T ∈ Q.powersetCard (j+1), if S ⊆ T then 1 else 0) = Q.card - j
      rw [← card_filter,card_filter_powersetCard_subset S Q (j+1) sq (by omega),sc]
      simp
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma count : (tests Q j).card = Q.card.choose j * (Q.card - j) := by
  rw [tests, extend_count Q j _ (fun _ u => mem_powersetCard.mp u), card_powersetCard]

lemma load (l : L ⊆ Q) [DecidablePred (accept j L)] :
    ((tests Q j).filter (accept j L)).card ≤ (j+1)*(Q.card - j) := by
  by_cases size : L.card = j
  · let F := (Q.powersetCard (j+1)).filter fun T => L ⊆ T
    have sub : (tests Q j).filter (accept j L) ⊆
        (Q.powersetCard j ×ˢ F).filter fun u => u.1 ⊆ u.2 := by
      intro u hu
      obtain ⟨h,h'⟩ := mem_filter.mp hu
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨a,b⟩ := mem_product.mp h1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a,mem_filter.mpr
        ⟨b,by simpa [accept,size] using h'⟩⟩,h2⟩
    refine (card_le_card sub).trans ?_
    rw [card_filter,sum_product_right]
    have fc : F.card = Q.card - j := by
      unfold F
      rw [card_filter_powersetCard_subset L Q (j+1) l (by omega),size]
      simp
    calc
      _ ≤ ∑ _T ∈ F, (j+1) := by
        refine sum_le_sum fun T ht => ?_
        obtain ⟨_,e⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
        change (∑ S ∈ Q.powersetCard j, if S ⊆ T then 1 else 0) ≤ _
        rw [← card_filter,← Nat.choose_succ_self_right j,← e,← card_powersetCard]
        exact card_le_card fun S hs => mem_powersetCard.mpr
          ⟨(mem_filter.mp hs).2,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩
      _ = _ := by rw [sum_const,smul_eq_mul,fc,mul_comm]
  · by_cases a : L.card = j+1
    · have sub : (tests Q j).filter (accept j L) ⊆
          (L.powersetCard j ×ˢ Q.powersetCard (j+1)).filter fun u => u.1 ⊆ u.2 := by
        intro u hu
        obtain ⟨h,h'⟩ := mem_filter.mp hu
        obtain ⟨h1,h2⟩ := mem_filter.mp h
        obtain ⟨b,d⟩ := mem_product.mp h1
        have e : u.1 ⊆ L := by simpa [accept,size,a] using h'
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr
          ⟨e,(mem_powersetCard.mp b).2⟩,d⟩,h2⟩
      refine (card_le_card sub).trans ?_
      rw [extend_count Q j _ (fun _ u => ⟨(mem_powersetCard.mp u).1.trans l,
        (mem_powersetCard.mp u).2⟩),card_powersetCard,a,Nat.choose_succ_self_right]
    · have h : (tests Q j).filter (accept j L) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro u hu
        have k := (mem_filter.mp hu).2
        simp [accept,size,a] at k
      rw [h,card_empty]
      exact Nat.zero_le _

def seen (H : Finset (Finset V)) (c : Finset V → C) (Y : Finset V) :=
  (H.filter fun a => a ⊆ Y).image c

abbrev level (H : Finset (Finset V)) (Y : Finset V) :=
  hypergraph_matching_number (H.filter fun a => a ⊆ Y)

omit [DecidableEq V] in
lemma singletons (c : Finset V → C) (M : Finset (Finset V)) :
    M.biUnion (fun e => {c e}) = M.image c := by
  ext
  simp [eq_comm]

lemma select {U : Finset C} (u : U ⊆ Q) (d : Q.card = U.card+1)
    (st : (S,T) ∈ tests Q j) :
    ∃ D ⊆ U, D.card = j ∧
      ∀ L ⊆ Q, U ∩ L = D → accept j L (S,T) := by
  obtain ⟨a,b⟩ := mem_filter.mp st
  obtain ⟨s,t⟩ := mem_product.mp a
  obtain ⟨sq,sc⟩ := mem_powersetCard.mp s
  obtain ⟨tq,tc⟩ := mem_powersetCard.mp t
  change S ⊆ Q at sq
  change T ⊆ Q at tq
  change S ⊆ T at b
  change S.card = j at sc
  change T.card = j+1 at tc
  have lim (L : Finset C) (l : L ⊆ Q) : L.card ≤ (U ∩ L).card + 1 := by
    have m := card_le_card (union_subset u l)
    have e := card_union_add_card_inter U L
    omega
  obtain ⟨D,sd,dt,ed⟩ := exists_subsuperset_card_eq (inter_subset_inter (Subset.refl U) b)
    ((card_le_card inter_subset_right).trans sc.le) (by have := lim T tq; omega)
  refine ⟨D,dt.trans inter_subset_left,ed,?_⟩
  intro L l e
  have dl : D ⊆ L := e ▸ inter_subset_right
  rw [accept]
  split_ifs with h
  · have eq := eq_of_subset_of_card_le dl (by omega)
    exact eq ▸ (dt.trans inter_subset_right : D ⊆ T)
  have m := lim L l
  have k := card_le_card dl
  rw [e] at m
  have lc : L.card = j+1 := by omega
  have ul : Q ⊆ U ∪ L := by
    have i := card_union_add_card_inter U L
    rw [e] at i
    exact (eq_of_subset_of_card_le (union_subset u l) (by omega)).symm.subset
  refine ⟨lc,?_⟩
  intro x hx
  rcases mem_union.mp (ul (sq hx)) with xu|xl
  · exact dl (sd (mem_inter.mpr ⟨xu,hx⟩))
  exact xl

lemma seen_sub (cq : ∀ e ∈ H, c e ∈ Q) (Y : Finset V) : seen H c Y ⊆ Q :=
  image_subset_iff.mpr fun e he => cq e (mem_filter.mp he).1

lemma face (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hc : ∀ e ∈ H, ∀ f ∈ H, Disjoint e f → c e ≠ c f)
    (cq : ∀ e ∈ H, c e ∈ Q) (q : Q.card = p+1) (st : (S,T) ∈ tests Q j)
    (x : X ⊆ W) (h : Pack H X p) :
    ∃ A ⊆ X, ∀ Y ⊆ W, Y ∩ X = A →
      level H Y = j ∧ accept j (seen H c Y) (S,T) := by
  obtain ⟨N,le,n⟩ := pack_iff.mp h
  obtain ⟨M,s,d⟩ := exists_subset_card_eq le
  have f : fits H X M := part (M := N) n s fun e he => (n.1 e (s he)).2
  have inj : Set.InjOn c ↑M := by
    intro e he a ha eq
    by_contra no
    exact hc e (f.1 e he).1 a (f.1 a ha).1 (f.2 e he a ha no) eq
  have u : M.image c ⊆ Q := image_subset_iff.mpr fun e he => cq e (f.1 e he).1
  have m : (M.image c).card = p := (card_image_of_injOn inj).trans d
  obtain ⟨D,du,dc,hD⟩ := select u (by omega) st
  let B := M.filter fun e => c e ∈ D
  have bm : B ⊆ M := filter_subset _ _
  have bd : B.image c = D := by
    refine Subset.antisymm (image_subset_iff.mpr (fun e he => (mem_filter.mp he).2)) ?_
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp (du hi)
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hi⟩,rfl⟩
  have bc : B.card = j := by
    rw [← card_image_of_injOn (inj.mono (show (↑B : Set (Finset V)) ⊆ ↑M from bm)),bd,dc]
  let a : Finset V → Finset C := fun e => {c e}
  have v : Retain.Palette.valid H a := by
    intro e he g hg z
    simpa [a] using hc e he g hg z
  have l : (j,D) ∈ Retain.Palette.labels a (M.image c) M := by
    refine mem_image.mpr ⟨B,mem_powerset.mpr bm,?_⟩
    change (B.card, M.image c ∩ B.biUnion (fun e => {c e})) = _
    rw [bc,singletons,bd,inter_eq_right.mpr du]
  obtain ⟨A,ax,w⟩ := Retain.Palette.record hne hp v x f d (singletons c M).symm.subset (j,D) l
  refine ⟨A,ax,?_⟩
  intro Y y t
  have r := (w Y y t).2
  refine ⟨congrArg Prod.fst r,hD _ (seen_sub cq Y) ?_⟩
  have k := congrArg Prod.snd r
  simpa only [Retain.Palette.readCut,a,singletons,seen] using k

lemma by_level (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hc : ∀ e ∈ H, ∀ f ∈ H, Disjoint e f → c e ≠ c f)
    (cq : ∀ e ∈ H, c e ∈ Q) (q : Q.card = p+1) (hj : j ≤ p) :
    (p+2).choose (j+1) * total H W p ≤
      (p+2) * (W.powerset.filter fun Y => level H Y = j).card := by
  classical
  let R := W.powerset.filter fun Y => level H Y = j
  let K := fun u : Finset C × Finset C => R.filter fun Y => accept j (seen H c Y) u
  have one : ∀ u ∈ tests Q j, total H W p ≤ (K u).card := by
    rintro ⟨S,T⟩ st
    let F := W.powerset.filter fun X => Pack H X p
    have g := matching_retention_label_count W F (K (S,T)) (fun _ => ({0} : Finset ℕ))
      (fun i _ => i = 0) (filter_subset _ _) (fun _ _ _ _ a b => a.trans b.symm)
    have h : ∀ X ∈ F, ∀ i ∈ ({0} : Finset ℕ), ∃ A ⊆ X,
        ∀ Y ⊆ W, Y ∩ X = A → Y ∈ K (S,T) ∧ i = 0 := by
      intro X y i hi
      obtain ⟨x,u⟩ := mem_filter.mp y
      obtain ⟨A,ax,t⟩ := face hne hp hc cq q st (mem_powerset.mp x) u
      refine ⟨A,ax,?_⟩
      intro Y yw eq
      obtain ⟨a,b⟩ := t Y yw eq
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr yw,a⟩,b⟩,mem_singleton.mp hi⟩
    have out := g h
    rw [sum_const,card_singleton,smul_eq_mul,mul_one] at out
    exact out
  have cap : (tests Q j).card * total H W p ≤ R.card * ((j+1)*(Q.card - j)) := by
    calc
      _ = ∑ _u ∈ tests Q j, total H W p := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ u ∈ tests Q j, (K u).card := sum_le_sum one
      _ = ∑ Y ∈ R, ((tests Q j).filter (accept j (seen H c Y))).card := by
        simp only [K,card_filter]
        rw [sum_comm]
      _ ≤ ∑ _Y ∈ R, (j+1)*(Q.card - j) := sum_le_sum fun Y _ => load (seen_sub cq Y)
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [count,q] at cap
  have small : (p+1).choose j * total H W p ≤ R.card * (j+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < p+1-j by omega)
    rw [mul_right_comm _ (total H W p),mul_assoc R.card]
    exact cap
  apply le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
  rw [mul_right_comm _ (total H W p),← Nat.add_one_mul_choose_eq, mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left (p+2) small

end Retain.Nested

open Finset Retain in
theorem matching_retention_one_extra_color {V C : Type} [DecidableEq V] [DecidableEq C]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (Q : Finset C) (c : Finset V → C)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hc : ∀ e ∈ H, ∀ f ∈ H, Disjoint e f → c e ≠ c f)
    (cq : ∀ e ∈ H, c e ∈ Q) (q : Q.card = p+1) :
    (2^(p+2) - 2) * total H W p ≤ (p+2) * 2^W.card := by
  have levels : (↑W.powerset : Set (Finset V)).MapsTo (Retain.Nested.level H)
      ↑(range (p+1)) := by
    intro X hx
    apply mem_range.mpr
    exact lt_of_not_ge fun h => hp (grow h (mem_powerset.mp hx))
  have e : ∑ j ∈ range (p+1), (p+2).choose (j+1) = 2^(p+2) - 2 := by
    have h := Nat.sum_range_choose (p+2)
    rw [sum_range_succ, sum_range_succ', Nat.choose_zero_right,Nat.choose_self] at h
    omega
  rw [← e,sum_mul,← card_powerset,card_eq_sum_card_fiberwise levels,mul_sum]
  exact sum_le_sum fun j hj => Retain.Nested.by_level hne hp hc cq q
    (Nat.le_of_lt_succ (mem_range.mp hj))
