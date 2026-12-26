import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_terminal_rank_one_ideals

Topic: combinatorics   Node: 291fe112c5a2

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536, experiments 79969 and 79972. Necessary condition for vanishing two by two minors of a terminal quotient.

For two induced forests of equal order, suppose the difference of their unweighted sample forms is (Y−X)W. If the coefficient matrix of W has rank at most one, the forests have identical generating polynomials for ancestor-closed subsets by size.
-/

namespace BonsaiIdeals
open Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

abbrev R := Polynomial ℤ
abbrev S := Polynomial R
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)}
variable {W : S} {L : ℕ}

/-- Replace the inner variable by t, the outer one by zt, and collect by powers of t. -/
def stretch : S →+* S := eval₂RingHom (mapRingHom C) (C X * X)

lemma stretchC (p : R) : stretch (C p) = p.map C := by simp [stretch]

lemma stretchX : stretch X = C X * X := by simp [stretch]

lemma stretch_delta : stretch BonsaiLeaf.delta = C (X-1) * X := by
  rw [BonsaiLeaf.delta,map_sub,stretchX,stretchC,map_X,map_sub,map_one,sub_mul,one_mul]

lemma entry (p : S) (d i : ℕ) :
    ((stretch p).coeff d).coeff i =
      if i ≤ d then (p.coeff i).coeff (d-i) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,coeff_add,coeff_add,hp,hq,coeff_add,coeff_add]
    split <;> simp
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,stretchC,map_pow,stretchX,mul_pow,
      ← mul_assoc,coeff_mul_X_pow',← map_pow,coeff_mul_C,coeff_map,coeff_C_mul_X_pow]
    by_cases h : i = k
    · subst i; split <;> simp
    by_cases hd : k ≤ d <;> simp [h,hd]

lemma entry_add (p : S) (i j : ℕ) :
    ((stretch p).coeff (i+j)).coeff i = (p.coeff i).coeff j := by
  simp [entry]

lemma row_band {p : S} {a k m d : ℕ} (h : BonsaiLeaf.Sparse a k m p)
    (ne : (stretch p).coeff d ≠ 0) : m ≤ d+k ∧ d ≤ m := by
  obtain ⟨i,hi⟩ := Polynomial.support_nonempty.mpr ne
  replace hi := mem_support_iff.mp hi
  rw [entry] at hi
  split at hi
  · rename_i hle
    have u := (h.entry i (d-i)).2 hi
    rwa [Nat.add_sub_of_le hle] at u
  · exact (hi rfl).elim

lemma forest_band (ha : is_bonsai_ancestor_order A) (hl : (BonsaiLeaf.tips A U).card ≤ L)
    {d : ℕ} (ne : (stretch (BonsaiLeaf.form A U)).coeff d ≠ 0) :
    U.card ≤ d+L ∧ d ≤ U.card := by
  have nz : (stretch (BonsaiLeaf.delta^L * BonsaiLeaf.form A U)).coeff (d+L) ≠ 0 := by
    rw [map_mul,map_pow,stretch_delta,mul_pow,← map_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul]
    exact mul_ne_zero (pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:ℤ))) ne
  have := row_band (BonsaiLeaf.code ha U hl) nz
  omega

lemma split_row (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (d : ℕ) :
    (stretch (BonsaiLeaf.form A U)).coeff (d+1) - (stretch (BonsaiLeaf.form B V)).coeff (d+1) =
      (X-1)*(stretch W).coeff d := by
  change BonsaiLeaf.delta * W = _ at fac
  rw [← coeff_sub,← map_sub,← fac,map_mul,stretch_delta,mul_assoc,coeff_C_mul,coeff_X_mul]

/-- Every nonzero coefficient of the quotient lies in a band of total degrees. -/
lemma band (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card) (hl : (BonsaiLeaf.tips A U).card ≤ L)
    (hr : (BonsaiLeaf.tips B V).card ≤ L)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    {i j : ℕ} (ne : (W.coeff i).coeff j ≠ 0) :
    U.card ≤ i+j+1+L ∧ i+j+1 ≤ U.card := by
  have h : (stretch W).coeff (i+j) ≠ 0 := by
    intro h
    rw [← entry_add,h,coeff_zero] at ne
    exact ne rfl
  have h' := mul_ne_zero (show (X-1 : R) ≠ 0 by simpa using X_sub_C_ne_zero (1:ℤ)) h
  rw [← split_row fac] at h'
  by_cases e : (stretch (BonsaiLeaf.form A U)).coeff (i+j+1) = 0
  · rw [e,zero_sub] at h'
    rw [size]
    exact forest_band hb hr (neg_ne_zero.mp h')
  exact forest_band ha hl e

lemma forest_degree (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (stretch (BonsaiLeaf.form A U)).natDegree ≤ U.card := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  by_contra ne
  exact hd.not_ge (forest_band ha le_rfl ne).2

/-- A subset is an ideal if all its ancestors in the induced forest are selected. -/
def closed (A : Fin n → Fin n → Prop) (U T : Finset (Fin n)) :=
  ∀ y ∈ T, ∀ x ∈ U, A x y → x ∈ T

def ideals (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : R :=
  ∑ T ∈ U.powerset.filter (closed A U), X^T.card

lemma missed (ha : is_bonsai_ancestor_order A) {T : Finset (Fin n)} (ht : T ⊆ U) :
    T.card + (BonsaiLeaf.miss A U T).card ≤ U.card ∧
      (T.card + (BonsaiLeaf.miss A U T).card = U.card ↔ closed A U T) := by
  have h : BonsaiLeaf.miss A U T ⊆ U \ T := by
    intro x hx
    obtain ⟨hx,all⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun e => all x e (ha.1 x)⟩
  have hcard : (U \ T).card + T.card = U.card := card_sdiff_add_card_eq_card ht
  have e := card_le_card h
  refine ⟨by omega,?_,?_⟩
  · intro he y hy x hx a
    by_contra bad
    have eq := eq_of_subset_of_card_le h (by omega)
    have q : x ∈ BonsaiLeaf.miss A U T := eq.symm ▸ mem_sdiff.mpr ⟨hx,bad⟩
    exact (mem_filter.mp q).2 y hy a
  intro hc
  have eq : BonsaiLeaf.miss A U T = U \ T := by
    refine Subset.antisymm h ?_
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨a,fun y hy r => b (hc y hy x a r)⟩
  rw [eq]; omega

lemma sample (ha : is_bonsai_ancestor_order A) {T : Finset (Fin n)} (ht : T ⊆ U) :
    (stretch (BonsaiLeaf.term A U T)).coeff U.card =
      if closed A U T then X^T.card else 0 := by
  let y : S := C X * X - 1
  have hy : y.natDegree ≤ 1 := by unfold y; compute_degree!
  have hy1 : y.coeff 1 = X := by simp [y,coeff_one]
  have hpow : (y^T.card).natDegree ≤ T.card := by
    simpa using natDegree_pow_le_of_le T.card hy
  rw [BonsaiLeaf.term,map_mul,map_pow,map_sub,stretchX,map_one,stretchC,
      Polynomial.map_pow,Polynomial.map_X]
  change (y^T.card*X^(BonsaiLeaf.miss A U T).card).coeff U.card = _
  obtain ⟨hle,he⟩ := missed ha ht
  by_cases c : closed A U T
  · rw [if_pos c,← he.mpr c,coeff_mul_X_pow]
    simpa [hy1] using (coeff_pow_of_natDegree_le (m := T.card) hy)
  rw [if_neg c,coeff_eq_zero_of_natDegree_lt]
  exact lt_of_le_of_lt (natDegree_mul_le_of_le hpow (natDegree_X_pow _).le)
    (lt_of_le_of_ne hle (fun e => c (he.mp e)))

lemma recover (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (stretch (BonsaiLeaf.form A U)).coeff U.card = ideals A U := by
  rw [BonsaiLeaf.form,map_sum,finsetSum_coeff,ideals,sum_filter]
  exact sum_congr rfl fun _ h => sample ha (mem_powerset.mp h)

lemma tree_ideals (ha : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (hroot : ∀ x ∈ U, A r x) :
    ideals A U = X * ideals A (U.erase r) + 1 := by
  rw [← recover ha,← recover ha,BonsaiLeaf.tree_form ha hr hroot,← card_erase_add_one hr,
    map_add,map_mul,stretchX,stretchC,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,
    coeff_add,mul_assoc,coeff_C_mul,coeff_X_mul]
  rw [add_comm (U.erase r).card 1,coeff_mul_X_pow]
  simp [coeff_one]

lemma part_ideals (ha : is_bonsai_ancestor_order A) (hW : BonsaiLeaf.part A U V) :
    ideals A U = ideals A V * ideals A (U \ V) := by
  have dj : Disjoint V (U \ V) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have c := card_union_of_disjoint dj
  rw [union_sdiff_of_subset hW.1] at c
  rw [← recover ha,← recover ha,← recover ha,BonsaiLeaf.part_form hW,c,map_mul,
    coeff_mul_add_eq_of_natDegree_le (forest_degree ha V) (forest_degree ha (U \ V))]

lemma value (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (ideals A U).eval (-1) = 0 ∨ (ideals A U).eval (-1) = 1 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with z | h
    · subst U; rw [← recover ha,BonsaiLeaf.empty]; simp
    obtain ⟨W,hW⟩ := BonsaiLeaf.peel ha h
    obtain ⟨r,hr,hroot⟩ := hW.2.1
    by_cases hw : W=U
    · subst W
      have child := ih _ (erase_ssubset hr)
      rw [tree_ideals ha hr hroot,eval_add,eval_mul,eval_X,eval_one]
      rcases child with c|c <;> simp [c]
    have f := ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hW.1,hw⟩)
    have g := ih (U \ W) ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (hW.1 hr))).2 hr⟩
    rw [part_ideals ha hW,eval_mul]
    rcases f with f|f <;> rcases g with g|g <;> simp [f,g]

/-- Vanishing two by two minors leave at most one monomial in the boundary layer. -/
lemma top_monomial (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (hminor : ∀ i j k l : ℕ, (W.coeff i).coeff j * (W.coeff k).coeff l =
      (W.coeff i).coeff l * (W.coeff k).coeff j)
    {d : ℕ} (hd : U.card = d+1) :
    ∃ i : ℕ, ∃ c : ℤ, (stretch W).coeff d = C c * X^i := by
  let p := (stretch W).coeff d
  have below (i k : ℕ) (hi : p.coeff i ≠ 0) (hk : p.coeff k ≠ 0) : k ≤ i := by
    unfold p at hi hk
    rw [entry] at hi hk
    split at hi
    · rename_i il
      split at hk
      · have h := mul_ne_zero hi hk
        rw [hminor] at h
        have hL := Nat.le_max_left (BonsaiLeaf.tips A U).card (BonsaiLeaf.tips B V).card
        have hR := Nat.le_max_right (BonsaiLeaf.tips A U).card (BonsaiLeaf.tips B V).card
        have s := (band ha hb size hL hR fac (right_ne_zero_of_mul h)).2
        omega
      · exact (hk rfl).elim
    · exact (hi rfl).elim
  by_cases hz : p = 0
  · refine ⟨0,0,?_⟩
    change p = _
    simp [hz]
  obtain ⟨i,hi⟩ := Polynomial.support_nonempty.mpr hz
  replace hi := mem_support_iff.mp hi
  refine ⟨i,p.coeff i,?_⟩
  change p = _
  ext k
  rw [coeff_C_mul_X_pow]
  split
  · rename_i e; rw [e]
  · rename_i e
    by_contra h
    exact e (le_antisymm (below i k hi h) (below k i h hi))

end
end BonsaiIdeals

open Polynomial BonsaiIdeals in
theorem bonsai_terminal_rank_one_ideals
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (W : Polynomial (Polynomial ℤ))
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (hminor : ∀ i j k l : ℕ, (W.coeff i).coeff j * (W.coeff k).coeff l =
      (W.coeff i).coeff l * (W.coeff k).coeff j) :
    ideals A U = ideals B V := by
  cases h : U.card with
  | zero =>
    have hz := Finset.card_eq_zero.mp (size.symm.trans h)
    rw [← recover ha,← recover hb,Finset.card_eq_zero.mp h,hz]
    simp [BonsaiLeaf.empty]
  | succ d =>
    obtain ⟨i,c,eq⟩ := top_monomial ha hb size fac hminor h
    have eval : ideals A U - ideals B V = (X-1)*(C c*X^i) := by
      rw [← recover ha,← recover hb,← size,h,split_row fac,eq]
    have e := congrArg (Polynomial.eval (-1:ℤ)) eval
    rw [eval_sub,eval_mul,eval_sub,eval_X,eval_one,eval_mul,eval_C,eval_pow,eval_X] at e
    have a := value ha U
    have b := value hb V
    have z : c * (-1:ℤ)^i = 0 := by omega
    have z' := (mul_eq_zero.mp z).resolve_right (pow_ne_zero i (by norm_num))
    rw [z',map_zero,zero_mul,mul_zero] at eval
    exact sub_eq_zero.mp eval
