import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiGapHull
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiMarkedOmissionRay
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# bonsai_spine_hook_read

Topic: combinatorics   Node: 1bfcb00c09ca

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Extending uniform reconstruction to a bounded chain of ancestors above the central vertex. Experiments 66948 and 66956.

For D≤k and n>k+D take a vertex v with at most D nondescendants. Each proper descendant has fewer than n−k inclusive descendants and has either at most D or more than k. For the induced forest U of descendants of v of inclusive size at most D, there is a natural q summing with the exterior size, the order of U and one to n. Up through deficit k the hooks are the coefficients of one plus the omission variable times the omission integral at n of the exterior weight multiplied by the marked forest polynomial with q marks.
-/

namespace BonsaiCrown
open Polynomial Finset BonsaiSlice BonsaiMark
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℚ
local notation "P" => Polynomial (Polynomial ℚ)
variable {n k D : ℕ} {A : Fin n → Fin n → Prop} {v : Fin n}
local notation "Vt" => Finset (Fin n)

lemma byWeight (ha : is_bonsai_ancestor_order A) (v : Fin n) (V : Vt)
    (l : V.card < n) (kn : k < n)
    (common : ∀ x, ¬ A x v → {y | A x y}.ncard < n-k)
    (closed : ∀ x ∈ V, ∀ y, A x y → y ∈ V)
    (big : ∀ x, x ∉ V → k < {y | A x y}.ncard) (j : ℕ) (hj : j ≤ k) :
    (bonsai_omission_integral n (body A univ V (count A v))).coeff j =
      bonsai_hook_moment A (n-j) := by
  rw [evalSum _ _ _ _ l,finsetSum_coeff,bonsai_hook_moment,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun T ht => ?_
  rw [coeff_C_mul_X_pow,card_univ,Fintype.card_fin]
  have lt : T.card ≤ n := by simpa using T.card_le_univ
  by_cases t : T.card = n-j
  · rw [if_pos t,if_pos (by omega)]
    have a : {x : Fin n | ∀ y ∈ T, A x y} =
        (↑((upper A v).filter fun x => ∀ y ∈ T, A x y) : Set (Fin n)) := by
      ext x
      simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,up]
      refine ⟨fun b => ⟨?_,b⟩,And.right⟩
      by_contra g
      have r : (↑T : Set (Fin n)) ⊆ {y | A x y} := fun y hy => b y hy
      have c := (Set.ncard_le_ncard r).trans_lt (common _ g)
      rw [Set.ncard_coe_finset] at c
      omega
    have f : {x : Fin n | ∃ y ∈ T, A x y} =
        (↑(BonsaiBoundedRoot.hull A univ T) : Set (Fin n)) := by
      ext; simp [BonsaiBoundedRoot.hull]
    have e : BonsaiBoundedRoot.hull A V (T ∩ V) = BonsaiBoundedRoot.hull A V T := by
      ext x
      simp only [BonsaiBoundedRoot.hull,mem_filter,mem_inter]
      exact ⟨fun ⟨b,y,hy,g⟩ => ⟨b,y,hy.1,g⟩,
        fun ⟨b,y,hy,g⟩ => ⟨b,y,⟨hy,closed x b y g⟩,g⟩⟩
    have u : (BonsaiBoundedRoot.hull A V T).card ≤ V.card := card_filter_le _ _
    rw [a,f,Set.ncard_coe_finset,Set.ncard_coe_finset,bonsai_gap_hull ha V T k closed big (by omega),e,
      Nat.cast_add,Nat.cast_sub l.le,Nat.cast_sub u,count]
    congr 1
    ring
  rw [if_neg t,if_neg (by omega)]

lemma split (ha : is_bonsai_ancestor_order A) (v : Fin n)
    (U : Vt) (sub : U ⊆ lower A v) (closed : ∀ x ∈ U, ∀ y, A x y → y ∈ U) :
    body A univ (side A v ∪ U) (count A v) =
      G A v * addMarked ((lower A v).card-U.card) (bonsai_forest_omissions A U) := by
  have part : body A (lower A v) U (fun _ => 1) =
      addMarked ((lower A v).card-U.card) (bonsai_forest_omissions A U) := by
    have t := product A (lower A v \ U) U ∅ U (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (disjoint_left.mpr (fun _ h b => (mem_sdiff.mp h).2 b)) (empty_subset _) (Subset.refl _)
      (by simp) (fun x hx y hy g => (mem_sdiff.mp hy).2 (closed x hx y g)) (by simp)
    rw [sdiff_union_of_subset sub,empty_union,vacant,pure,card_sdiff_of_subset sub] at t
    exact t
  have d : Disjoint (outside A v) (lower A v) := disjoint_compl_left
  have h := product A (outside A v) (lower A v) (side A v) U (count A v) (count A v)
    (fun _ => 1) d sdiff_subset sub (fun _ hx _ hy => noncross ha hx (lo.mp hy))
    (fun x hx y hy g => out.mp hy (ha.2.2.1 _ _ _ (lo.mp (sub hx)) g))
    (fun S _ T ht => (ignore ha S T ht).trans (mul_one _).symm)
  rw [show outside A v ∪ lower A v = univ by ext; simp [outside]; tauto,part] at h
  exact h

def low (A : Fin n → Fin n → Prop) (v : Fin n) (D : ℕ) : Vt :=
  (lower A v).filter fun x => {y | A x y}.ncard ≤ D
@[simp] lemma lowEq {x : Fin n} :
    x ∈ low A v D ↔ A v x ∧ {y | A x y}.ncard ≤ D := by simp [low]
lemma nlow (A : Fin n → Fin n → Prop) (v : Fin n) : {y | A v y}.ncard = (lower A v).card := by
  rw [←Set.ncard_coe_finset]; congr 1; ext; simp

lemma span (A : Fin n → Fin n → Prop) (v : Fin n) :
    (outside A v).card + (lower A v).card = n := by
  have h : (lower A v).card ≤ n := by simpa using (lower A v).card_le_univ
  rw [outside,card_compl,Fintype.card_fin,Nat.sub_add_cancel h]

lemma thick (_ha : is_bonsai_ancestor_order A) (_dk : D ≤ k) (hn : k+D < n)
    (ext : (outside A v).card ≤ D) : k < {y | A v y}.ncard := by
  rw [nlow]; have := span A v; omega

lemma lowSmall (A : Fin n → Fin n → Prop) (v : Fin n) (D : ℕ) :
    ∀ x ∈ low A v D, {y | y ∈ low A v D ∧ A x y}.ncard ≤ D :=
  fun x hx => (Set.ncard_le_ncard fun _ h => h.2).trans (lowEq.mp hx).2

lemma assemble (ha : is_bonsai_ancestor_order A) (dk : D ≤ k) (hn : k+D < n)
    (ext : (outside A v).card ≤ D)
    (small : ∀ x, A v x → x≠v → {y | A x y}.ncard < n-k)
    (gap : ∀ x, A v x → x≠v → {y | A x y}.ncard ≤ D ∨ k < {y | A x y}.ncard) :
    ∃ q : ℕ, (outside A v).card + (q+(low A v D).card) + 1=n ∧
      ∀ j ≤ k, ((1+X)*bonsai_omission_integral n
        (G A v * addMarked q (bonsai_forest_omissions A (low A v D)))).coeff j =
          bonsai_hook_moment A (n-j) := by
  let U := low A v D
  let V := side A v ∪ U
  have large := thick ha dk hn ext
  have vu : v ∉ U := fun h => (dk.trans_lt large).not_ge (lowEq.mp h).2
  have vv : v ∉ V := by simp [V,ha.1 v,vu]
  have lt : V.card<n := by
    have t := (insert v V).card_le_univ
    rw [Fintype.card_fin,card_insert_of_notMem vv] at t
    exact t
  have su : U ⊆ lower A v := filter_subset _ _
  have closed : ∀ x ∈ U, ∀ y, A x y → y ∈ U := by
    intro x hx y h
    obtain ⟨a,b⟩ := lowEq.mp hx
    exact lowEq.mpr ⟨ha.2.2.1 _ _ _ a h,(Set.ncard_le_ncard fun z hz => ha.2.2.1 _ _ _ h hz).trans b⟩
  have cl : ∀ x ∈ V, ∀ y, A x y → y ∈ V := by
    intro x hx y h
    rcases mem_union.mp hx with s|u
    · exact mem_union.mpr (.inl (sd.mpr ⟨fun l => noncross ha s l h,
        fun l => (sd.mp s).2 (ha.2.2.1 _ _ _ h l)⟩))
    exact mem_union.mpr (.inr (closed _ u _ h))
  have common : ∀ x, ¬ A x v → {y | A x y}.ncard < n-k := by
    intro x hx
    by_cases l : A v x
    · exact small x l (by rintro rfl; exact hx (ha.1 _))
    have sub : lower A x ⊆ outside A v := fun y hy =>
      out.mpr (fun h => noncross ha (sd.mpr ⟨l,hx⟩) h (lo.mp hy))
    rw [nlow]; exact ((card_le_card sub).trans ext).trans_lt (by omega)
  have big : ∀ x, x ∉ V → k < {y | A x y}.ncard := by
    intro x hx
    by_cases a : A x v
    · exact large.trans_le (Set.ncard_le_ncard fun y hy => ha.2.2.1 _ _ _ a hy)
    have l : A v x := by
      by_contra d; exact hx (mem_union.mpr (.inl (sd.mpr ⟨d,a⟩)))
    exact (gap x l (by rintro rfl; exact a (ha.1 _))).resolve_left
      (fun u => hx (mem_union.mpr (.inr (lowEq.mpr ⟨l,u⟩))))
  have lu : U.card < (lower A v).card := card_lt_card
    ⟨su,fun t => vu (t (lo.mpr (ha.1 _)))⟩
  let q := (lower A v).card-U.card-1
  have qs : (lower A v).card-U.card = q+1 := by unfold q; omega
  refine ⟨q,?_,?_⟩
  · have := span A v
    change (outside A v).card + (q+U.card)+1=n; omega
  intro j hj
  have m (p : R) (f : P) : bonsai_omission_integral n (C p * f) =
      p * bonsai_omission_integral n f := by
    rw [bonsai_omission_integral,bonsai_omission_integral,mul_sum]
    simp only [coeff_C_mul,mul_assoc]
  rw [←byWeight ha v V lt (by omega) common cl big j hj,show V = side A v ∪ U from rfl,split ha v U su closed,
    qs,←m]
  have e : G A v * addMarked (q+1) (bonsai_forest_omissions A U) =
      C (1+X) * (G A v * addMarked q (bonsai_forest_omissions A U)) := by
    simp only [addMarked,pow_succ,map_mul]; ring
  rw [e]
end
end BonsaiCrown

theorem bonsai_spine_hook_read {n k D : ℕ} {A : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (v : Fin n) (dk : D ≤ k) (hn : k+D < n)
    (ext : (BonsaiCrown.outside A v).card ≤ D)
    (small : ∀ x, A v x → x≠v → {y | A x y}.ncard < n-k)
    (gap : ∀ x, A v x → x≠v → {y | A x y}.ncard ≤ D ∨ k < {y | A x y}.ncard) :
    let U : Finset (Fin n) := by classical exact (BonsaiCrown.lower A v).filter fun x => {y | A x y}.ncard ≤ D
    ∃ q : ℕ, (BonsaiCrown.outside A v).card + (q+U.card) + 1=n ∧
      ∀ j ≤ k, ((1+Polynomial.X)*bonsai_omission_integral n
        (BonsaiCrown.G A v * BonsaiMark.addMarked q (bonsai_forest_omissions A U))).coeff j =
          bonsai_hook_moment A (n-j) := by
  exact BonsaiCrown.assemble ha dk hn ext small gap
