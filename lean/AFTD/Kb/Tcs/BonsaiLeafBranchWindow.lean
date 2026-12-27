import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookQuietIntervals
import AFTD.Kb.Tcs.BonsaiLeafDepthWindow
import AFTD.Kb.Tcs.BonsaiSingleStretchRecognition
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BonsaiLeafChainWindow
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bonsai_leaf_branch_window

Topic: combinatorics   Node: 1db7b99370ea

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. A location and size bound for branching vertices, using the same sparse hook intervals as the depth count theorem.

For every natural L there is a natural C≥3 with the following property. Let A,B be rooted ancestor orders on Fin n and suppose A has at most L leaves. Suppose their hook moments agree at all positive orders between m and n inclusive. Let x have inclusive depth d>L² in A, with s≥m+C descendants counting x, and assume its strict descendant forest has no least vertex. Then B has a vertex y whose strict descendant forest has no least vertex, of inclusive depth e with e≤d≤e+L² and subtree size t≥m+3 counting y with s≤t+C.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiBranch
open Finset BonsaiLeaf
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {n d i : ℕ} {A : Fin n → Fin n → Prop} {U V : Finset (Fin n)} {r : Fin n}

def event (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (i d : ℕ) : Prop :=
  (d=0 ∧ i ≤ U.card+1 ∧ ¬ rooted A U) ∨
    ∃ x ∈ U, (U.filter fun y => A y x).card = d ∧ i ≤ (U.filter (A x)).card ∧
      ¬ rooted A ((U.filter (A x)).erase x)


lemma cap_event (ha : is_bonsai_ancestor_order A) (hr : r ∈ U) (f : ∀ x ∈ U, A r x) :
    event A U i d ↔ ∃ b, d=b+1 ∧ event A (U.erase r) i b := by
  have up (x : Fin n) (hx : x ∈ U) :
      (U.filter fun y => A y x).card = ((U.erase r).filter fun y => A y x).card + 1 := by
    have e : (U.erase r).filter (fun y => A y x) =
        (U.filter fun y => A y x).erase r := by
      ext y
      simp only [mem_filter,mem_erase,and_assoc]
    have z : r ∈ U.filter (fun y => A y x) := mem_filter.mpr ⟨hr,f _ hx⟩
    rw [e,card_erase_add_one z]
  have down (x : Fin n) (hx : x ∈ U.erase r) :
      U.filter (A x) = (U.erase r).filter (A x) := by
    ext y
    simp only [mem_filter,mem_erase]
    refine ⟨fun h => ⟨⟨?_,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    intro eq
    exact (mem_erase.mp hx).1 (ha.2.1 _ _ (eq ▸ h.2) (f x (mem_erase.mp hx).2))
  have top : (U.filter fun y => A y r) = {r} := by
    ext y
    rw [mem_filter,mem_singleton]
    refine ⟨fun h => ha.2.1 _ _ h.2 (f _ h.1),?_⟩
    rintro rfl
    exact ⟨hr,ha.1 _⟩
  have all : U.filter (A r) = U := filter_true_of_mem f
  have card : U.card = (U.erase r).card + 1 := (card_erase_add_one hr).symm
  constructor
  · rintro (⟨_,_,bad⟩|⟨x,hx,dep,sz,br⟩)
    · exact (bad ⟨r,hr,f⟩).elim
    by_cases h : x=r
    · subst x
      rw [top,card_singleton] at dep
      rw [all] at sz br
      exact ⟨0,dep.symm,Or.inl ⟨rfl,by omega,br⟩⟩
    have mem := mem_erase.mpr ⟨h,hx⟩
    rw [up x hx] at dep
    rw [down x mem] at sz br
    exact ⟨_,dep.symm,Or.inr ⟨x,mem,rfl,sz,br⟩⟩
  rintro ⟨b,db,⟨z,sz,br⟩|⟨x,hx,dep,sz,br⟩⟩
  · right
    refine ⟨r,hr,?_,?_,?_⟩
    · rw [top,card_singleton]; omega
    · rw [all]; omega
    · rwa [all]
  · right
    refine ⟨x,(mem_erase.mp hx).2,?_,?_,?_⟩
    · rw [up _ (mem_erase.mp hx).2,dep,db]
    · rwa [down x hx]
    · rwa [down x hx]

lemma split_event (ha : is_bonsai_ancestor_order A) (h : part A U V)
    (hv : (U \ V).Nonempty) :
    event A U i d ↔ (d=0 ∧ i ≤ U.card+1) ∨ event A V i d ∨ event A (U \ V) i d := by
  have no : ¬ rooted A U := by
    obtain ⟨x,hx,_⟩ := h.2.1
    obtain ⟨y,hy⟩ := hv
    rintro ⟨u,hu,f⟩
    by_cases e : u ∈ V
    · exact (h.2.2 u e y hy).1 (f y (mem_sdiff.mp hy).1)
    exact (h.2.2 x hx u (mem_sdiff.mpr ⟨hu,e⟩)).2 (f x (h.1 hx))
  have same (W : Finset (Fin n)) (sub : W ⊆ U) (x : Fin n)
      (inside : ∀ y ∈ U, A y x ∨ A x y → y ∈ W) :
      (U.filter fun y => A y x) = (W.filter fun y => A y x) ∧
      U.filter (A x) = W.filter (A x) := by
    constructor
    · ext y
      simp only [mem_filter]
      exact ⟨fun z => ⟨inside y z.1 (.inl z.2),z.2⟩,fun z => ⟨sub z.1,z.2⟩⟩
    · ext y
      simp only [mem_filter]
      exact ⟨fun z => ⟨inside y z.1 (.inr z.2),z.2⟩,fun z => ⟨sub z.1,z.2⟩⟩
  have leftSide (x : Fin n) (hx : x ∈ V) :
      (U.filter fun y => A y x) = (V.filter fun y => A y x) ∧
      U.filter (A x) = V.filter (A x) := by
    refine same V h.1 x ?_
    intro y hy e
    by_contra bad
    have z := h.2.2 x hx y (mem_sdiff.mpr ⟨hy,bad⟩)
    exact e.elim z.2 z.1
  have rightSide (x : Fin n) (hx : x ∈ U \ V) :
      (U.filter fun y => A y x) = ((U \ V).filter fun y => A y x) ∧
      U.filter (A x) = (U \ V).filter (A x) := by
    refine same _ sdiff_subset x ?_
    intro y hy e
    refine mem_sdiff.mpr ⟨hy,fun bad => ?_⟩
    have z := h.2.2 y bad x hx
    exact e.elim z.1 z.2
  constructor
  · rintro (⟨z,s,_⟩|⟨x,hx,dep,sz,br⟩)
    · exact .inl ⟨z,s⟩
    by_cases v : x ∈ V
    · obtain ⟨up,down⟩ := leftSide x v
      rw [up] at dep
      rw [down] at sz br
      exact .inr (.inl (Or.inr ⟨x,v,dep,sz,br⟩))
    have m := mem_sdiff.mpr ⟨hx,v⟩
    obtain ⟨up,down⟩ := rightSide x m
    rw [up] at dep
    rw [down] at sz br
    exact .inr (.inr (Or.inr ⟨x,m,dep,sz,br⟩))
  rintro (⟨z,s⟩|e|e)
  · exact Or.inl ⟨z,s,no⟩
  · rcases e with ⟨_,_,bad⟩|⟨x,hx,dep,sz,br⟩
    · exact (bad h.2.1).elim
    obtain ⟨up,down⟩ := leftSide x hx
    right
    refine ⟨x,h.1 hx,?_,?_,?_⟩
    · rwa [up]
    · rwa [down]
    · rwa [down]
  · rcases e with ⟨z,s,_⟩|⟨x,hx,dep,sz,br⟩
    · have := card_le_card (show U \ V ⊆ U from sdiff_subset)
      exact Or.inl ⟨z,by omega,no⟩
    obtain ⟨up,down⟩ := rightSide x hx
    right
    refine ⟨x,(mem_sdiff.mp hx).1,?_,?_,?_⟩
    · rwa [up]
    · rwa [down]
    · rwa [down]

lemma event.bound (e : event A U i d) (ha : is_bonsai_ancestor_order A) :
    i+d ≤ U.card+1 := by
  rcases e with ⟨z,s,_⟩|⟨x,hx,dep,sz,_⟩
  · omega
  let P := U.filter fun y => A y x
  let Q := U.filter (A x)
  have px : x ∈ P := mem_filter.mpr ⟨hx,ha.1 x⟩
  have dj : Disjoint (P.erase x) Q := by
    refine disjoint_left.mpr ?_
    intro y u v
    obtain ⟨ne,p⟩ := mem_erase.mp u
    exact ne (ha.2.1 _ _ (mem_filter.mp p).2 (mem_filter.mp v).2)
  have sub : P.erase x ∪ Q ⊆ U :=
    union_subset ((erase_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
  have h := card_le_card sub
  rw [card_union_of_disjoint dj] at h
  have c := card_erase_add_one px
  change P.card = d at dep
  change i ≤ Q.card at sz
  omega

lemma cover (ha : is_bonsai_ancestor_order A) (hi : 3 ≤ i) (hu : U.Nonempty) :
    ∃ S : Finset ℕ, S.card+1 ≤ (tips A U).card ∧ ∀ d, event A U i d → d ∈ S := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨W,w⟩ := peel ha hu
    obtain ⟨r,hr,f⟩ := w.2.1
    by_cases e : W=U
    · subst W
      rcases (U.erase r).eq_empty_or_nonempty with v|v
      · refine ⟨∅,?_,?_⟩
        · rw [card_empty]
          exact (shape ha U hu).1
        intro d ev
        have z := ev.bound ha
        have c := card_erase_add_one hr
        rw [v,card_empty] at c
        omega
      obtain ⟨S,s,a⟩ := ih _ (erase_ssubset hr) v
      refine ⟨S.image (fun b => b+1),?_,?_⟩
      · rw [tipStep ha hr f v]
        exact (Nat.add_le_add_right card_image_le 1).trans s
      intro d ev
      obtain ⟨b,e,hb⟩ := (cap_event ha hr f).mp ev
      exact mem_image.mpr ⟨b,a b hb,e.symm⟩
    have l : W ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨w.1,e⟩
    have g : U \ W ⊂ U := ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (w.1 hr))).2 hr⟩
    have v : (U \ W).Nonempty := by
      have := card_lt_card l
      rw [←card_pos,card_sdiff_of_subset w.1]
      omega
    obtain ⟨S,s,a⟩ := ih _ l ⟨r,hr⟩
    obtain ⟨T,t,b⟩ := ih _ g v
    refine ⟨insert 0 (S ∪ T),?_,?_⟩
    · rw [tipPart w]
      have h := card_insert_le 0 (S ∪ T)
      have h' := card_union_le S T
      omega
    intro d ev
    rcases (split_event ha w v).mp ev with ⟨z,_⟩ | z | z
    · exact mem_insert.mpr (.inl z)
    · exact mem_insert.mpr (.inr (mem_union_left _ (a d z)))
    · exact mem_insert.mpr (.inr (mem_union_right _ (b d z)))

end
end BonsaiBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiPeak
open Finset Polynomial BonsaiLeaf BonsaiIdeals
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n i j : ℕ} {A : Fin n → Fin n → Prop} {U V : Finset (Fin n)}

private lemma product_pos {p q : Polynomial ℤ} {a b k : ℕ}
    (hp : ∀ l, 0 ≤ p.coeff l) (hq : ∀ l, 0 ≤ q.coeff l)
    (pa : 0 < p.coeff a) (qb : 0 < q.coeff b) (ab : a+b=k) :
    0 < (p*q).coeff k := by
  rw [coeff_mul]
  refine Finset.sum_pos' ?_ ⟨(a,b),mem_antidiagonal.mpr ab,mul_pos pa qb⟩
  intro z _
  exact mul_nonneg (hp z.1) (hq z.2)

private lemma ideals_nonneg (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (k : ℕ) :
    0 ≤ (ideals A U).coeff k := by
  rw [ideals,finsetSum_coeff]
  refine sum_nonneg fun T _ => ?_
  rw [coeff_X_pow]
  split <;> norm_num

/-- Every size from zero to the size of the forest occurs among its ideals. -/
lemma ideals_pos (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    ∀ k : ℕ, k ≤ U.card → 0 < (ideals A U).coeff k := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro k hk
    rcases U.eq_empty_or_nonempty with z | h
    · subst U
      have e : k = 0 := by simpa using hk
      rw [e,← recover ha,BonsaiLeaf.empty]
      simp
    obtain ⟨W,hW⟩ := peel ha h
    obtain ⟨r,hr,hroot⟩ := hW.2.1
    by_cases hw : W=U
    · subst W
      rw [tree_ideals ha hr hroot]
      cases k with
      | zero => simp
      | succ k =>
        rw [coeff_add,coeff_X_mul,coeff_one,if_neg (Nat.succ_ne_zero k),add_zero]
        have c := card_erase_add_one hr
        exact ih _ (erase_ssubset hr) k (by omega)
    have f := ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hW.1,hw⟩)
    have g := ih (U \ W) ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (hW.1 hr))).2 hr⟩
    have c := card_sdiff_add_card_eq_card hW.1
    rw [part_ideals ha hW]
    exact product_pos (ideals_nonneg A W) (ideals_nonneg A (U \ W))
      (f (min k W.card) (by omega)) (g (k - min k W.card) (by omega)) (by omega)

private lemma proper_nonneg (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (k : ℕ) :
    0 ≤ (ideals A U - 1).coeff k := by
  rw [coeff_sub,coeff_one]
  split
  · subst k
    have h := ideals_pos ha U 0 (Nat.zero_le _)
    omega
  · simpa only [sub_zero] using ideals_nonneg A U k

private lemma proper_pos (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (k : ℕ)
    (l : 1 ≤ k) (h : k ≤ U.card) : 0 < (ideals A U - 1).coeff k := by
  rw [coeff_sub,coeff_one,if_neg (show k ≠ 0 by omega),sub_zero]
  exact ideals_pos ha U k h

private lemma top_factor (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (stretch (form A U - blank U.card)).coeff U.card = ideals A U - 1 := by
  rw [map_sub,coeff_sub,recover ha,blank,stretchC,Polynomial.map_pow,
    Polynomial.map_X,coeff_X_pow_self]

private lemma factor_degree (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (stretch (form A U - blank U.card)).natDegree ≤ U.card := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  by_contra ne
  exact hd.not_ge (BonsaiPieces.forest_layer ha U d ne).2

/-- The highest total degree of a join sees a nonempty ideal on each side. -/
lemma join_peak (ha : is_bonsai_ancestor_order A) (u : U.Nonempty) (v : V.Nonempty)
    (hi : 3 ≤ i) (hs : i ≤ U.card+V.card+1) :
    0 < ((X * ((form A U - blank U.card)*(form A V - blank V.card))).coeff i).coeff
      (U.card+V.card+1-i) := by
  rw [← entry_add,Nat.add_sub_of_le hs,map_mul,map_mul,stretchX,mul_assoc,
    coeff_C_mul,coeff_X_mul,
    coeff_mul_add_eq_of_natDegree_le (factor_degree ha U) (factor_degree ha V),
    top_factor ha U,top_factor ha V]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [coeff_X_mul]
  have hu := card_pos.mpr u
  have hv := card_pos.mpr v
  let a := min (k-1) U.card
  exact product_pos (proper_nonneg ha U) (proper_nonneg ha V)
    (proper_pos ha U a (by omega) (by omega))
    (proper_pos ha V (k-a) (by omega) (by omega)) (by omega)

lemma join_upper (ha : is_bonsai_ancestor_order A)
    (ne : ((X * ((form A U - blank U.card)*(form A V - blank V.card))).coeff i).coeff j ≠ 0) :
    U.card+V.card+1 ≤ i+j+(tips A U).card+(tips A V).card ∧ i+j ≤ U.card+V.card+1 := by
  have h := BonsaiPieces.X_layer.mul
    ((BonsaiPieces.forest_layer ha U).mul (BonsaiPieces.forest_layer ha V))
  have b := h.cell i j ne
  omega

end
end BonsaiPeak

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiBranch
open Polynomial Finset BonsaiLeaf
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {n i j d L N : ℕ} {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)}

/-- On a diagonal not met by any earlier event the sign is fixed. -/
def earlier (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (i j L : ℕ) :=
  ∃ e, event A U i e ∧ i+j+e < U.card+1 ∧ U.card+1 ≤ i+j+e+L

def hits (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (i j : ℕ) :=
  ∃ e, event A U i e ∧ i+j+e = U.card+1

lemma linear (hi : 3 ≤ i) (s : ℕ) : ((X-1)*blank s).coeff i = 0 := by
  rw [blank,coeff_mul_C,coeff_sub,coeff_X,coeff_one]
  simp [show 1 ≠ i by omega,show i ≠ 0 by omega]

lemma shifted (ha : is_bonsai_ancestor_order A) (s : ℕ) (sz : U.card+s = N)
    (h : ∀ k, ¬ earlier A U i k L →
      ((J A U).coeff i).coeff k ≤ 0 ∧
      (((J A U).coeff i).coeff k < 0 ↔ hits A U i k))
    (ok : ¬∃ e, event A U i e ∧ i+j+e < N+1 ∧ N+1 ≤ i+j+e+L) :
    ((blank s * J A U).coeff i).coeff j ≤ 0 ∧
    (((blank s * J A U).coeff i).coeff j < 0 ↔ ∃ e, event A U i e ∧ i+j+e=N+1) := by
  rw [blank,coeff_C_mul,coeff_X_pow_mul']
  by_cases a : s ≤ j
  · rw [if_pos a]
    have t : ¬ earlier A U i (j-s) L := by
      rintro ⟨e,e₁,e₂,e₃⟩
      exact ok ⟨e,e₁,by omega,by omega⟩
    refine ⟨(h _ t).1,(h _ t).2.trans ?_⟩
    exact exists_congr fun e => and_congr_right fun _ => by omega
  rw [if_neg a]
  refine ⟨le_rfl,iff_of_false (lt_irrefl _) ?_⟩
  rintro ⟨e,g,s⟩
  have := g.bound ha
  omega

lemma row_sign (ha : is_bonsai_ancestor_order A) (hi : 3 ≤ i) (U : Finset (Fin n))
    (hl : (tips A U).card ≤ L) :
    ∀ j, ¬ earlier A U i j L →
      ((J A U).coeff i).coeff j ≤ 0 ∧
      (((J A U).coeff i).coeff j < 0 ↔ hits A U i j) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro j ok
    rcases U.eq_empty_or_nonempty with z|hu
    · subst U
      rw [show J A ∅ = 0 by simp [J,H,BonsaiLeaf.empty,blank],coeff_zero,coeff_zero]
      refine ⟨le_rfl,iff_of_false (lt_irrefl _) ?_⟩
      rintro ⟨e,_,g⟩
      rw [card_empty] at g
      omega
    obtain ⟨V,h⟩ := peel ha hu
    obtain ⟨r,hr,f⟩ := h.2.1
    by_cases he : V=U
    · subst V
      have sz := card_erase_add_one hr
      have lim : (tips A (U.erase r)).card ≤ L := by
        rcases (U.erase r).eq_empty_or_nonempty with z|z
        · simp [z,tips]
        rwa [←tipStep ha hr f z]
      have eq : hits A U i j ↔ hits A (U.erase r) i j := by
        constructor
        · rintro ⟨e,ev,ee⟩
          obtain ⟨b,rfl,g⟩ := (cap_event ha hr f).mp ev
          exact ⟨b,g,by omega⟩
        rintro ⟨e,ev,ee⟩
        exact ⟨e+1,(cap_event ha hr f).mpr ⟨e,rfl,ev⟩,by omega⟩
      rw [Jroot ha hr f,coeff_sub,linear hi,sub_zero,eq]
      apply ih _ (erase_ssubset hr) lim
      rintro ⟨e,ev,a,b⟩
      exact ok ⟨e+1,(cap_event ha hr f).mpr ⟨e,rfl,ev⟩,by omega,by omega⟩
    have hv : V ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨h.1,he⟩
    have hu' : U \ V ⊂ U := ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (h.1 hr))).2 hr⟩
    have wn : (U \ V).Nonempty := by
      have := card_lt_card hv
      rw [←card_pos,card_sdiff_of_subset h.1]
      omega
    have sz : V.card + (U \ V).card = U.card := by
      have := card_le_card h.1
      rw [card_sdiff_of_subset h.1]; omega
    have tip := tipPart h
    have ev := fun d => split_event (i:=i) (d:=d) ha h wn
    have l := shifted (i:=i) (j:=j) ha (U \ V).card sz (ih _ hv (by omega)) (by
      rintro ⟨e,g,a,b⟩
      exact ok ⟨e,(ev e).mpr (.inr (.inl g)),a,b⟩)
    have r' := shifted (i:=i) (j:=j) ha V.card ((Nat.add_comm _ _).trans sz)
      (ih _ hu' (by omega)) (by
        rintro ⟨e,g,a,b⟩
        exact ok ⟨e,(ev e).mpr (.inr (.inr g)),a,b⟩)
    let p := X*((form A V - blank V.card)*(form A (U \ V) - blank (U \ V).card))
    have peak : 0 ≤ (p.coeff i).coeff j ∧ (0 < (p.coeff i).coeff j ↔ i+j=U.card+1) := by
      by_cases e : i+j=U.card+1
      · have v := BonsaiPeak.join_peak ha ⟨r,hr⟩ wn hi (by omega)
        rw [show V.card+(U \ V).card+1-i=j by omega] at v
        exact ⟨v.le,iff_of_true v e⟩
      have z : (p.coeff i).coeff j = 0 := by
        by_contra neg
        obtain ⟨a,b⟩ := BonsaiPeak.join_upper (A:=A) (U:=V) (V:=U \ V) ha neg
        exact ok ⟨0,(ev 0).mpr (.inl ⟨rfl,by omega⟩),by omega,by omega⟩
      rw [z]
      exact ⟨le_rfl,iff_of_false (lt_irrefl _) e⟩
    have hit : hits A U i j ↔ (i+j=U.card+1) ∨
        (∃ e, event A V i e ∧ i+j+e=U.card+1) ∨
        (∃ e, event A (U \ V) i e ∧ i+j+e=U.card+1) := by
      constructor
      · rintro ⟨d',g,a⟩
        rcases (ev _).mp g with ⟨u,_⟩|b|b
        · exact .inl (by omega)
        · exact .inr (.inl ⟨_,b,a⟩)
        · exact .inr (.inr ⟨_,b,a⟩)
      rintro (a|⟨e,g,a⟩|⟨e,g,a⟩)
      · exact ⟨0,(ev 0).mpr (.inl ⟨rfl,by omega⟩),by omega⟩
      · exact ⟨_,(ev _).mpr (.inr (.inl g)),a⟩
      · exact ⟨_,(ev _).mpr (.inr (.inr g)),a⟩
    have dj : Disjoint V (U \ V) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have z := Jsum h.2.2 dj
    rw [union_sdiff_of_subset h.1] at z
    rw [z,coeff_sub,coeff_sub,coeff_add,coeff_add,hit,←peak.2,←l.2,←r'.2]
    change _ - (p.coeff i).coeff j ≤ 0 ∧ (_ - (p.coeff i).coeff j < 0 ↔ _)
    omega


lemma anchor (S : Finset ℕ) (e : event A U i d)
    (c : ∀ b, b ≤ d → event A U i b → b ∈ S) (L : ℕ) :
    ∃ b, b ≤ d ∧ d ≤ b+S.card*L ∧ event A U i b ∧
      ∀ a, a < b → b ≤ a+L → ¬ event A U i a := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    by_cases h : ∀ a, a < d → d ≤ a+L → ¬ event A U i a
    · exact ⟨d,le_rfl,by omega,e,h⟩
    push Not at h
    obtain ⟨a,ad,da,x⟩ := h
    have m := c d le_rfl e
    obtain ⟨b,z,p,g,f⟩ := ih _ (erase_ssubset m) x
      (fun k ka u => mem_erase.mpr ⟨by omega,c k (by omega) u⟩)
    have q : (S.erase d).card*L+L = S.card*L := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,card_erase_add_one m]
    exact ⟨b,by omega,by omega,g,f⟩

lemma compare (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : (tips A univ).card ≤ L) (hr : (tips B univ).card ≤ L)
    (hi : 3 ≤ i) (e : event A univ i d)
    (blankrow : ∀ j, ((BonsaiWindow.formDiff A B).coeff i).coeff j = 0) :
    d ≤ L*L ∨ ∃ b, b ≤ d ∧ d ≤ b+L*L ∧ event B univ i b := by
  obtain ⟨x,_⟩ := ha.2.2.2.1
  obtain ⟨S,k,c⟩ := cover (U:=univ) ha hi ⟨x,mem_univ _⟩
  obtain ⟨a,ad,da,u,f⟩ := anchor S e (fun b _ => c b) L
  have z : S.card*L+L ≤ L*L := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases al : a ≤ L
  · exact .inl (by omega)
  right
  have s := u.bound ha
  rw [card_univ,Fintype.card_fin] at s
  let j := n+1-i-a
  have ij : i+j+a=n+1 := by unfold j; omega
  have af : ¬earlier A univ i j L := by
    rintro ⟨b,g,v,w⟩
    rw [card_univ,Fintype.card_fin] at v w
    exact f b (by omega) (by omega) g
  have lt := (row_sign ha hi _ hl _ af).2.mpr
    ⟨a,u,by rw [card_univ,Fintype.card_fin,ij]⟩

  by_cases bt : earlier B univ i j L
  · obtain ⟨b,g,v,w⟩ := bt
    rw [card_univ,Fintype.card_fin] at v w
    exact ⟨b,by omega,by omega,g⟩
  have eq : J A univ - J B univ = BonsaiWindow.formDiff A B -
      X*(form A univ - form B univ) := by
    unfold J BonsaiWindow.formDiff
    ring
  have out : ((X*(form A univ - form B univ)).coeff i).coeff j = 0 := by
    by_contra h
    have := BonsaiTails.band ha hb hl hr h
    omega
  have p := congrArg (fun w : Plane => (w.coeff i).coeff j) eq
  simp only [coeff_sub, blankrow j,out, sub_zero] at p
  obtain ⟨b,g,v⟩ := (row_sign hb hi _ hr _ bt).2.mp (by omega)
  rw [card_univ,Fintype.card_fin] at v
  exact ⟨b,by omega,by omega,g⟩

end
end BonsaiBranch

open BonsaiLeaf in
theorem bonsai_leaf_branch_window :
    ∀ L : ℕ, ∃ C : ℕ, 3 ≤ C ∧ ∀ {n : ℕ} {A B : Fin n → Fin n → Prop},
    is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
    {x | ∀ y, A x y → x=y}.ncard ≤ L →
    ∀ m : ℕ, (∀ k : ℕ, m ≤ k → 1 ≤ k → k ≤ n →
      bonsai_hook_moment A k = bonsai_hook_moment B k) →
    ∀ x : Fin n, ¬ rooted A ((bonsai_descendants A x).erase x) →
    m+C ≤ (bonsai_descendants A x).card → L*L < {v | A v x}.ncard →
    ∃ y : Fin n, ¬ rooted B ((bonsai_descendants B y).erase y) ∧
      {v | B v y}.ncard ≤ {v | A v x}.ncard ∧
      {v | A v x}.ncard ≤ {v | B v y}.ncard+L*L ∧
      m+3 ≤ (bonsai_descendants B y).card ∧
      (bonsai_descendants A x).card ≤ (bonsai_descendants B y).card+C := by
  classical
  intro L
  obtain ⟨D,hD,z⟩ := bonsai_hook_quiet_intervals L 2 (by omega)
  refine ⟨D,by omega,?_⟩
  intro n A B ha hb a m eq x branch big deep
  have sz : (bonsai_descendants A x).card ≤ n := by
    simpa using Finset.card_le_univ (bonsai_descendants A x)
  have b := (BonsaiRecognize.leafEq ha hb (by omega)
    (eq (n-1) (by omega) (by omega) (by omega))).symm.le.trans a
  have t (F : Fin n → Fin n → Prop) :
      {x | ∀ y, F x y → x=y}.ncard = (tips F Finset.univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp [tips]
  rw [t] at a b
  obtain ⟨u,lu,uu,du,blankrow⟩ := (z ha hb a b eq _ big (by omega)).2
  have read (F : Fin n → Fin n → Prop) (x : Fin n) :
      {v | F v x}.ncard = (Finset.univ.filter fun y => F y x).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp
  have ev : BonsaiBranch.event A Finset.univ (u+1) {v | A v x}.ncard :=
    .inr ⟨x,Finset.mem_univ _,(read A x).symm,
      show u+1 ≤ (bonsai_descendants A x).card by omega,branch⟩
  have s := BonsaiBranch.compare ha hb a b (i:=u+1) (by omega)
    ev (blankrow (u+1) (by omega) (by omega))
  obtain ⟨d,le,ge,ed⟩ := s.resolve_left (by omega)
  rcases ed with ⟨e,_⟩|⟨y,_,h,ys,bn⟩
  · omega
  change u+1 ≤ (bonsai_descendants B y).card at ys
  rw [←read B y] at h
  exact ⟨y,bn,by omega,by omega,by omega,by omega⟩
