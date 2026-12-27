import AFTD.Prelude
import AFTD.Kb.Tcs.RipsMaskedThresholdPairing
import AFTD.Kb.Tcs.RipsSquareZeroGrowth
import AFTD.Kb.Tcs.RipsProjectionSkewComparison
import AFTD.Kb.Tcs.RipsSignedCutDetection
import AFTD.Kb.Tcs.RipsFacewiseSkewComparison
import AFTD.Kb.Tcs.SimplicialBoundary

/-!
# rips_double_link_first_split

Topic: combinatorics   Node: b72a74e02ac8

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/specialization.md.

Fix r ≥ 3 and an r-set A containing d. Assign each vertex of a finite ordered set U a mask within Hamming distance r of both the empty mask and A. Form X by the distance-r threshold and Y by making each d-bit side a clique. Over any field a chain on (2^r−1)-vertex faces of Y with boundary on X has an X-filling with the same boundary.
-/

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module
variable {F I J : Type*} [Field F] [DecidableEq I]

def dropRow (F : Type*) [Field F] (c : I) : Module.End F (V F I) where
  toFun x S := if c ∈ S then 0 else x S
  map_add' x y := by ext S; by_cases h : c ∈ S <;> simp [h]
  map_smul' a x := by ext S; by_cases h : c ∈ S <;> simp [h]

lemma drop_apply (c : I) (x : V F I) (S : Finset I) :
    dropRow F c x S = if c ∈ S then 0 else x S := rfl

lemma shift_drop (c : I) (x : V F I) : shift F c (dropRow F c x) = shift F c x := by
  ext S
  simp [shift_apply, drop_apply]

lemma drop_shift (c : I) (x : V F I) : dropRow F c (shift F c x) = 0 := by
  ext S
  by_cases h : c ∈ S <;> simp [shift_apply, drop_apply,h]

lemma drop_other {c i : I} (h : i ≠ c) (x : V F I) :
    dropRow F c (shift F i x) = shift F i (dropRow F c x) := by
  ext S
  by_cases ha : i ∈ S <;> by_cases hb : c ∈ S <;>
    simp [shift_apply, drop_apply,ha,hb,h.symm]

lemma shift_delta (i : I) (S : Finset I) :
    shift F i (delta F S) = if i ∈ S then 0 else delta F (insert i S) := by
  ext T
  by_cases hi : i ∈ S
  · have ht : T.erase i ≠ S := fun he => notMem_erase _ _ (he.symm ▸ hi)
    simp [shift_apply, delta,ht,hi]
  by_cases hj : i ∈ T
  · have he : T.erase i = S ↔ T = insert i S := by
      constructor
      · intro h
        rw [← h,insert_erase hj]
      · intro h
        rw [h,Finset.erase_insert hi]
    simp [shift_apply, delta,hi,hj,he]
  · have ht : T ≠ insert i S := fun he => hj (he.symm ▸ mem_insert_self _ _)
    simp [shift_apply,delta,hi,hj,ht]

variable [Fintype I] [DecidableEq J]

def derivative (F : Type*) [Field F] (c : I) : LinearMap.BilinForm F (V F I) :=
  LinearMap.comp (pair F I) (shift F c)

lemma derivative_apply (c : I) (x y : V F I) :
    derivative F c x y = pair F I (shift F c x) y := rfl

lemma derivative_proj (c : I) (x y : V F I) :
    derivative F c (dropRow F c x) (dropRow F c y) = pair F I (shift F c x) y := by
  rw [derivative_apply,shift_drop,pair_shift,shift_drop,pair_shift]

lemma shift_prod (a : J → I → F) (W : Finset J) (i : I) (x : V F I) :
    shift F i (prodOp a W x) = prodOp a W (shift F i x) := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert j W hj ih =>
    have h : Commute (shift F i) (factor (a j)) := by
      unfold factor
      exact (Commute.one_right _).add_right
        (Commute.sum_right _ _ _ fun k _ => (shift_comm F i k).smul_right _)
    rw [prodOp_insert a hj, Module.End.mul_apply, ← Module.End.mul_apply, h.eq,
      Module.End.mul_apply, ih, Module.End.mul_apply]

lemma prod_delta (a : J → I → F) (W : Finset J) (c : I) :
    dropRow F c (prodOp a W (delta F (univ.erase c))) = delta F (univ.erase c) := by
  induction W using Finset.induction_on with
  | empty =>
    ext S
    by_cases h : c ∈ S
    · have hn : S ≠ univ.erase c := fun e => notMem_erase _ _ (e ▸ h)
      simp [drop_apply,delta,hn,h]
    · simp [drop_apply,h]
  | @insert j W hj ih =>
    rw [prodOp_insert a hj, Module.End.mul_apply]
    simp only [factor, LinearMap.add_apply, Module.End.one_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_add, map_sum, map_smul, ih]
    rw [add_eq_left]
    apply sum_eq_zero
    intro i _
    by_cases h : i = c
    · subst i; rw [drop_shift,smul_zero]
    · rw [drop_other h,ih,shift_delta,if_pos (mem_erase.mpr ⟨h,mem_univ _⟩),smul_zero]

lemma orbit [CharP F 2] (a : J → I → F) (W : Finset J) (c : I)
    (M H : Submodule F (V F I)) (hle : M ≤ H)
    (h0 : dropRow F c (word a W) ∈ M) (ht : delta F (univ.erase c) ∉ M)
    (hstep : ∀ i, i ≠ c → ∀ w ∈ M, shift F i w ∈ H)
    {b : ℕ} (hd : finrank F H ≤ finrank F M + b)
    (hb : b ≤ 1 ∨ b ≤ 2 ∧ 4 ≤ Fintype.card I) :
    ∀ x, dropRow F c x ∈ H := by
  let D := ↥((univ : Finset I).erase c)
  let f : D ↪ I := Function.Embedding.subtype _
  have hf (i : D) : f i ≠ c := (mem_erase.mp i.prop).1
  have htop : univ.map f = univ.erase c := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact i.prop
    · intro h
      exact mem_map.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩
  let v := fun S : Finset D => dropRow F c (prodOp a W (delta F (S.map f)))
  have hspan : ∀ S, v S ∈ H := by
    apply RipsGrowth.growth M H (fun i => shift F (f i)) v _ _ _ hle
      (fun i => hstep (f i) (hf i)) hd
    · have he : Fintype.card D = Fintype.card I - 1 := by
        rw [Fintype.card_coe, card_erase_of_mem (mem_univ c),card_univ]
      omega
    · simpa only [v,map_empty,word] using h0
    · simpa only [v,htop, prod_delta] using ht
    · intro i S
      unfold v
      rw [← drop_other (hf i),shift_prod,shift_delta]
      by_cases h : i ∈ S <;> simp [h, map_insert]
  have hg (S : Finset I) : dropRow F c (prodOp a W (delta F S)) ∈ H := by
    by_cases hc : c ∈ S
    · have he : delta F S = shift F c (delta F (S.erase c)) := by
        rw [shift_delta, if_neg (notMem_erase c S),insert_erase hc]
      rw [he,← shift_prod,drop_shift]
      exact H.zero_mem
    let T := univ.filter fun i : D => f i ∈ S
    have ht' : T.map f = S := by
      ext x
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hi).2
      · intro h
        have he : x ∈ univ.erase c :=
          mem_erase.mpr ⟨fun he => hc (he ▸ h),mem_univ _⟩
        exact mem_map.mpr ⟨⟨x,he⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    rw [← ht']
    exact hspan T
  intro x
  let y := prodOp a W x
  have he : (∑ S : Finset I, y S • delta F S) = y := by
    ext T
    rw [Finset.sum_apply, sum_eq_single T]
    · simp [delta]
    · intro S _ h
      simp [delta, Ne.symm h]
    · simp
  have hx : x = prodOp a W y := by
    unfold y
    rw [← Module.End.mul_apply, prodOp_xor, symmDiff_self]
    rfl
  rw [hx,← he,map_sum,map_sum]
  exact H.sum_mem fun S _ => by rw [map_smul,map_smul]; exact H.smul_mem _ (hg S)

end RipsThreshold
end
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

def allow (c : I) (d : J) (D : Finset J) (j : J) (i : I) : Prop :=
  if j = d then i = c else i ≠ c ∨ j ∈ D

def localRel (r : ℕ) (d : J) (D x y : Finset J) : Prop :=
  (x ∆ y).card ≤ r ∨ ∀ j ∈ x ∆ y, j ≠ d ∧ j ∉ D

lemma low_card {A : J → I → Prop} {W : Finset J} {S : Finset I}
    (hm : matching A W S) : S.card ≤ W.card := by
  obtain ⟨f,_⟩ := hm
  simpa using Fintype.card_le_of_embedding f

lemma low_complete {c : I} {d : J} {D W : Finset J} {S : Finset I}
    (hc : c ∉ S) (hd : d ∉ W) (h : S.card ≤ W.card) :
    matching (allow c d D) W S := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥S) (β := ↥W) (by simpa using h)
  refine ⟨f, fun i => ?_⟩
  have h1 : (f i).val ≠ d := fun e => hd (e ▸ (f i).property)
  have h2 : i.val ≠ c := fun e => hc (e ▸ i.property)
  simp [allow,h1,h2]

lemma full_all {c : I} {d : J} {D W : Finset J} :
    matching (allow c d D) W univ ↔ Fintype.card I ≤ W.card ∧
      ∃ j ∈ W, j = d ∨ j ∈ D := by
  constructor
  · intro h
    refine ⟨by simpa using low_card h,?_⟩
    obtain ⟨f,hf⟩ := h
    let u : ↥(univ : Finset I) := ⟨c,mem_univ _⟩
    refine ⟨_,(f u).property,?_⟩
    by_cases he : (f u).val = d
    · exact .inl he
    · have hh := hf u
      exact .inr (by simpa only [allow, if_neg he, show u.val = c from rfl,
        ne_eq, not_true_eq_false,false_or] using hh)
  · rintro ⟨hcard,j,hj,h⟩
    have hex : ∃ k ∈ W, (k = d ∨ k ∈ D) ∧ d ∉ W.erase k := by
      by_cases hd : d ∈ W
      · exact ⟨d,hd,.inl rfl, notMem_erase _ _⟩
      · exact ⟨j,hj,h,fun h => hd (mem_of_mem_erase h)⟩
    obtain ⟨k,hk,hh,hd⟩ := hex
    have ha : allow c d D k c := by
      rcases hh with h|h <;> simp [allow,h]
    rw [← insert_erase hk,matching_insert _ (notMem_erase k W)]
    refine .inr ⟨c,mem_univ _,ha, low_complete (notMem_erase c univ) hd ?_⟩
    rw [card_erase_of_mem (mem_univ _),card_univ,card_erase_of_mem hk]
    omega

abbrev P (c : I) (d : J) (D x : Finset J) :=
  word (coeff (allow c d D)) x

lemma mask_pair (c : I) {r : ℕ} (hI : Fintype.card I = r+1) (d : J) (D x y : Finset J) :
    localRel r d D x y ↔ pair (Fr J I) I (P c d D x) (P c d D y) = 0 := by
  unfold localRel P
  rw [pair_word]
  apply not_iff_not.mp
  rw [← ne_eq,word_ne_iff,full_all,hI,not_or, Nat.not_le]
  simp only [not_forall,exists_prop,not_and_or,ne_eq,not_not]
  rfl

lemma derivative_word {F : Type*} [Field F] [CharP F 2]
    (a : J → I → F) (x y : Finset J) (c : I) :
    derivative F c (dropRow F c (word a x)) (dropRow F c (word a y)) =
      word a (x ∆ y) (univ.erase c) := by
  rw [derivative_proj]
  unfold word
  rw [pair_shift, pair_prodOp, ← shift_prod, ← Module.End.mul_apply (prodOp a x) (prodOp a y), prodOp_xor, pair_delta, compl_empty,shift_apply,if_pos (mem_univ c)]

lemma erased {x y : Finset J} {j : J} (hx : j ∉ x) (hy : j ∈ y) :
    x ∆ y.erase j = (x ∆ y).erase j := by
  ext k
  by_cases h : k = j
  · subst k; simp [mem_symmDiff,hx]
  · simp [mem_symmDiff,h]

lemma edge_step (c : I) {r : ℕ} (hI : Fintype.card I = r+1)
    (d : J) (D : Finset J) {x y : Finset J} {j : J}
    (hx : j ∉ x) (hy : j ∈ y) (h : localRel r d D x y) :
    localRel r d (insert j D) x y ↔ derivative (Fr J I) c
        (dropRow (Fr J I) c (P c d D x)) (dropRow (Fr J I) c (P c d D (y.erase j))) = 0 := by
  have hj : j ∈ x ∆ y := by simp [mem_symmDiff,hx,hy]
  unfold P
  rw [derivative_word,erased hx hy]
  apply not_iff_not.mp
  rw [← ne_eq,word_ne_iff]
  have hc := card_erase_of_mem hj
  have hu : ((univ : Finset I).erase c).card = r := by
    rw [card_erase_of_mem (mem_univ _),card_univ,hI]; omega
  constructor
  · intro hn
    have hg : ¬ (x ∆ y).card ≤ r := fun hh => hn (.inl hh)
    have hd : d ∉ (x ∆ y).erase j := fun he =>
      ((h.resolve_left hg d (mem_of_mem_erase he)).1 rfl)
    exact low_complete (notMem_erase c univ) hd (by omega)
  · intro hm hn
    have := low_card hm
    rcases hn with h|h
    · have hpos := card_pos.mpr (show (x ∆ y).Nonempty from ⟨j,hj⟩)
      omega
    · exact (h j hj).2 (mem_insert_self _ _)

end RipsThreshold
end
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

lemma on_active {r : ℕ} (c : I) (hI : Fintype.card I = r+1)
    (d : J) (D : Finset J) {x y A : Finset J} (ha : A.card = r) (hd : d ∈ A)
    (hx : x ⊆ A) (hy : y ⊆ A) :
    derivative (Fr J I) c (dropRow (Fr J I) c (P c d D x)) (dropRow (Fr J I) c (P c d D y)) = 0 := by
  unfold P
  rw [derivative_word]
  by_contra hn
  obtain ⟨f,hf⟩ := (word_ne_iff _ _ _).mp hn
  let E := (univ : Finset I).erase c
  have hl (i : E) : (f i).val ∈ A.erase d := by
    have hn' : (f i).val ≠ d := by
      intro h
      have h' := hf i
      exact (mem_erase.mp i.prop).1 (by simpa only [allow,if_pos h] using h')
    refine mem_erase.mpr ⟨hn',?_⟩
    rcases mem_symmDiff.mp (f i).prop with h|h
    · exact hx h.1
    · exact hy h.1
  let g : E ↪ ↥(A.erase d) := ⟨fun i => ⟨_,hl i⟩,
    fun i k h => f.injective (Subtype.ext (congrArg (fun z : ↥(A.erase d) => z.val) h))⟩
  have h := Fintype.card_le_of_embedding g
  rw [Fintype.card_coe, Fintype.card_coe, card_erase_of_mem hd,ha] at h
  unfold E at h
  rw [card_erase_of_mem (mem_univ _),card_univ,hI] at h
  have := card_pos.mpr (show A.Nonempty from ⟨d,hd⟩)
  omega

lemma before_active {r : ℕ} (c : I) (hI : Fintype.card I = r+1)
    (d : J) (D : Finset J) {x y : Finset J} {j : J} (hx : j ∉ x) (hy : j ∈ y)
    (h : (x ∆ y).card ≤ r) :
    derivative (Fr J I) c (dropRow (Fr J I) c (P c d D x))
      (dropRow (Fr J I) c (P c d D (y.erase j))) = 0 :=
  (edge_step c hI d D hx hy (.inl h)).mp (.inl h)

lemma pair_top {F : Type*} [Field F] (c : I) (x : V F I) :
    derivative F c x (delta F (univ.erase c)) = x ∅ := by
  rw [derivative_apply, pair_shift, shift_delta, if_neg (notMem_erase c univ),
    insert_erase (mem_univ _), pair_symm, pair_delta, compl_univ]

lemma anchor_witness {r : ℕ} (hr : 3 ≤ r) (c : I) (hI : Fintype.card I = r+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = r) (hd : d ∈ A) :
    ∃ z, derivative (Fr J I) c (dropRow (Fr J I) c (P c d D ∅))
        (dropRow (Fr J I) c z) = 0 ∧
      derivative (Fr J I) c (dropRow (Fr J I) c (P c d D A))
        (dropRow (Fr J I) c z) ≠ 0 := by
  obtain ⟨b,_,hb⟩ := exists_mem_ne (s := (univ : Finset I)) (by rw [card_univ,hI]; omega) c
  let S : Finset I := ({c,b} : Finset I)ᶜ
  have hs : S.card = r-1 := by
    unfold S
    rw [card_compl,hI,card_pair hb.symm]
    omega
  have hne : S ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
  have hmc : c ∉ S := by simp [S]
  have hmatch : matching (allow c d D) A S := by
    rw [← insert_erase hd, matching_insert _ (notMem_erase d A)]
    exact .inl (low_complete hmc (notMem_erase d A) (by rw [hs,card_erase_of_mem hd,ha]))
  refine ⟨delta (Fr J I) {b},?_,?_⟩
  · rw [derivative_proj,pair_shift, shift_delta, if_neg (by simp [hb.symm]), pair_symm,pair_delta]
    exact (show delta (Fr J I) ∅ S = 0 by simp [delta,hne])
  · rw [derivative_proj,pair_shift,shift_delta,if_neg (by simp [hb.symm]),pair_symm,pair_delta]
    exact (word_ne_iff _ _ _).mpr hmatch

variable {F : Type*} [Field F]
lemma rank_pair {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (u v : E) (f : Module.Dual F E) (hf : f u = 1) (hg : f v = 1) (hne : u ≠ v) :
    finrank F (Submodule.span F {u,v}) = 2 := by
  have h : v ≠ 0 := by intro e; simp [e] at hg
  have ha : u ∉ Submodule.span F {v} := by
    intro hu
    obtain ⟨a,he⟩ := Submodule.mem_span_singleton.mp hu
    have h' := congrArg f he
    rw [map_smul,hg,hf,smul_eq_mul,mul_one] at h'
    exact hne (by simpa [h'] using he.symm)
  rw [Submodule.span_insert, sup_comm, Submodule.finrank_sup_span_singleton ha,
    finrank_span_singleton h]

lemma anchor_rank {r : ℕ} (hr : 3 ≤ r) (c : I) (hI : Fintype.card I = r+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = r) (hd : d ∈ A) :
    let L := Submodule.span (Fr J I) {P c d D ∅, P c d D A}
    finrank (Fr J I) L = 2 ∧ finrank (Fr J I) (L.map (dropRow (Fr J I) c)) = 2 := by
  intro L
  obtain ⟨z,hz,hz'⟩ := anchor_witness hr c hI d D ha hd
  let π := dropRow (Fr J I) c
  have hne : π (P c d D ∅) ≠ π (P c d D A) := by
    intro e
    rw [← e] at hz'
    exact hz' hz
  let f := LinearMap.proj (R := Fr J I) (φ := fun _ : Finset I => Fr J I) (∅ : Finset I)
  constructor
  · exact rank_pair _ _ f (by simp [f,delta,P]) (by simp [f,P]) (fun he => hne (congrArg π he))
  · unfold L
    rw [Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
    exact rank_pair _ _ f (by simp [f,delta,P,drop_apply]) (by simp [f,P,drop_apply]) hne

end RipsThreshold
end
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

lemma translate_span (S : Set (V (Fr J I) I)) (j : J) (i : I)
    (hs : ∀ x ∈ S, ∀ t, trans j i (x t) = x t) :
    ∀ x ∈ Submodule.span (Fr J I) S, (fun t => trans j i (x t)) ∈ Submodule.span (Fr J I) S := by
  intro x hx
  let L := Submodule.span (Fr J I) S
  induction hx using Submodule.span_induction with
  | mem x h =>
    rw [show (fun t => trans j i (x t)) = x from funext (hs x h)]
    exact Submodule.subset_span h
  | zero => simp; exact L.zero_mem
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, map_add]
    exact L.add_mem hx hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact L.smul_mem (trans j i a) hx

theorem extract (A : J → I → Prop) (j : J) (c : I) (hA : ∀ i, A j i ↔ i ≠ c)
    (S : Set (V (Fr J I) I))
    (hs : ∀ x ∈ S, ∀ i t, trans j i (x t) = x t)
    (W : Finset J) (hj : j ∈ W)
    (hw : word (coeff A) W ∈ Submodule.span (Fr J I) S) :
    word (coeff A) (W.erase j) ∈ Submodule.span (Fr J I) S ∧
      ∀ i, i ≠ c → shift (Fr J I) i (word (coeff A) (W.erase j)) ∈
        Submodule.span (Fr J I) S := by
  let L := Submodule.span (Fr J I) S
  have h (i : I) (hi : i ≠ c) :
      shift (Fr J I) i (word (coeff A) (W.erase j)) ∈ L := by
    have he := translate_span S j i (fun x hx => hs x hx i) _ hw
    have hh : (fun t => trans j i (word (coeff A) W t)) =
        word (coeff A) W + shift (Fr J I) i (word (coeff A) (W.erase j)) :=
      funext (trans_word A ((hA i).mpr hi) hj)
    rw [hh] at he
    exact (L.add_mem_iff_right hw).mp he
  refine ⟨?_,h⟩
  have he := word_insert (coeff A) (notMem_erase j W)
  rw [insert_erase hj] at he
  rw [he] at hw
  refine (L.add_mem_iff_left ?_).mp hw
  apply L.sum_mem
  intro i _
  by_cases hi : i = c
  · have hf : ¬ A j i := fun ha => (hA i).mp ha hi
    simp [coeff,hf]
  · exact L.smul_mem _ (h i hi)

variable {F : Type*} [Field F]
theorem lift_shift (c : I) (T : Submodule F (V F I)) (S : Set (V F I))
    (hinj : Set.InjOn (dropRow F c) ↑T)
    (hs : ∀ x ∈ S, x ∈ T ∧ ∀ i, i ≠ c → shift F i x ∈ T) :
    let M := Submodule.span F (dropRow F c '' S)
    M ≤ T.map (dropRow F c) ∧
    (∀ x ∈ T, dropRow F c x ∈ M → ∀ i, i ≠ c → shift F i x ∈ T) ∧
    (∀ i, i ≠ c → ∀ w ∈ M, shift F i w ∈ T.map (dropRow F c)) := by
  intro M
  have hl : ∀ w ∈ M, ∃ x ∈ T, dropRow F c x = w ∧ ∀ i, i ≠ c → shift F i x ∈ T := by
    intro w hw
    unfold M at hw
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x,hx,rfl⟩ := ha
      exact ⟨x,(hs x hx).1,rfl,(hs x hx).2⟩
    | zero => exact ⟨0,T.zero_mem,map_zero _,fun i _ => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,hx,rfl,ha⟩ := ha
      obtain ⟨y,hy,rfl,hb⟩ := hb
      exact ⟨x+y, T.add_mem hx hy,map_add _ _ _, fun i hi => by
        rw [map_add]; exact T.add_mem (ha i hi) (hb i hi)⟩
    | smul a b _ hb =>
      obtain ⟨x,hx,rfl,hb⟩ := hb
      exact ⟨a • x, T.smul_mem _ hx,map_smul _ _ _, fun i hi => by
        rw [map_smul]; exact T.smul_mem _ (hb i hi)⟩
  refine ⟨?_,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,e,_⟩ := hl w hw
    exact ⟨x,hx,e⟩
  · intro x hx hm
    obtain ⟨y,hy,he,hs⟩ := hl _ hm
    rwa [← hinj hy hx he]
  · intro i hi w hw
    obtain ⟨x,hx,rfl,hs⟩ := hl w hw
    exact ⟨shift F i x,hs i hi,drop_other hi x⟩

theorem codimTwo {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M H : Submodule F E) (f g : Module.Dual F E)
    (h : M ≤ H) (hd : finrank F H ≤ finrank F M + 2)
    (hf : ∀ x ∈ M, f x = 0) (hg : ∀ x ∈ M, g x = 0)
    (h1 : ∃ x ∈ H, f x ≠ 0) (h2 : ∃ y ∈ H, f y = 0 ∧ g y ≠ 0) :
    ∀ x ∈ H, f x = 0 → g x = 0 → x ∈ M := by
  let L := H ⊓ LinearMap.ker f
  let R := L ⊓ LinearMap.ker g
  have hl : L < H := by
    obtain ⟨x,hx,hn⟩ := h1
    exact lt_of_le_not_ge inf_le_left (fun ha => hn ((ha hx).2))
  have hr : R < L := by
    obtain ⟨y,hy,he,hn⟩ := h2
    exact lt_of_le_not_ge inf_le_left (fun ha => hn ((ha (show y ∈ L from ⟨hy,he⟩)).2))
  have hm : M ≤ R := fun x hx => ⟨⟨h hx,hf x hx⟩,hg x hx⟩
  have he : M = R := Submodule.eq_of_le_of_finrank_le hm (by
    have := Submodule.finrank_lt_finrank_of_lt hl
    have := Submodule.finrank_lt_finrank_of_lt hr
    omega)
  intro x hx ha hb
  rw [he]
  exact ⟨⟨hx,ha⟩,hb⟩

end RipsThreshold
end

namespace RipsThreshold
open Finset Module
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

theorem rigid (A : J → I → Prop) (j : J) (c : I) (hA : ∀ i, A j i ↔ i ≠ c)
    (hr : 4 ≤ Fintype.card I)
    (S : Set (V (Fr J I) I))
    (hs : ∀ x ∈ S, ∀ i t, trans j i (x t) = x t)
    (W : Set (Finset J)) (hne : W.Nonempty) (hj : ∀ w ∈ W, j ∈ w)
    (f g : Module.Dual (Fr J I) (V (Fr J I) I))
    (hf : f (delta (Fr J I) (univ.erase c)) ≠ 0)
    (hg : ∃ z, f (dropRow (Fr J I) c z) = 0 ∧ g (dropRow (Fr J I) c z) ≠ 0)
    (hf0 : ∀ w ∈ W, f (dropRow (Fr J I) c (word (coeff A) (w.erase j))) = 0)
    (hg0 : ∀ w ∈ W, g (dropRow (Fr J I) c (word (coeff A) (w.erase j))) = 0)
    (ht : ∀ w ∈ W, word (coeff A) w ∈ Submodule.span (Fr J I) S)
    (hinj : Set.InjOn (dropRow (Fr J I) c) ↑(Submodule.span (Fr J I) S))
    (hd : finrank (Fr J I) (Submodule.span (Fr J I) S) ≤ 2 +
      finrank (Fr J I) (Submodule.span (Fr J I) ((fun w : Finset J =>
        dropRow (Fr J I) c (word (coeff A) (w.erase j))) '' W))) :
    ∀ x ∈ Submodule.span (Fr J I) S, f (dropRow (Fr J I) c x) = 0 →
      g (dropRow (Fr J I) c x) = 0 → ∀ i, i ≠ c → shift (Fr J I) i x ∈ Submodule.span (Fr J I) S := by
  let T := Submodule.span (Fr J I) S
  let π := dropRow (Fr J I) c
  let Q := fun w : Finset J => word (coeff A) (w.erase j)
  let M := Submodule.span (Fr J I) (π '' (Q '' W))
  let H := T.map π
  have hdim : finrank (Fr J I) H ≤ finrank (Fr J I) M + 2 := by
    apply (Submodule.finrank_map_le π T).trans
    rw [add_comm]
    unfold M
    rw [Set.image_image]
    exact hd
  have he : ∀ x ∈ Q '' W, x ∈ T ∧ ∀ i, i ≠ c → shift (Fr J I) i x ∈ T := by
    rintro _ ⟨w,hw,rfl⟩
    exact extract A j c hA S hs w (hj w hw) (ht w hw)
  obtain ⟨hsub,hlift,hstep⟩ := lift_shift c T _ hinj he
  have hfM : M ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact hf0 w hw
  have hgM : M ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact hg0 w hw
  obtain ⟨w,hw⟩ := hne
  have horb : ∀ z, π z ∈ H :=
    orbit (coeff A) (w.erase j) c M H hsub
      (Submodule.subset_span ⟨Q w,⟨w,hw,rfl⟩,rfl⟩)
      (fun e => hf (hfM e)) hstep hdim (.inr ⟨le_rfl,hr⟩)
  have hh : delta (Fr J I) (univ.erase c) ∈ H := by
    rw [← prod_delta (coeff A) w c]
    exact horb _
  obtain ⟨z,hz,hg'⟩ := hg
  intro x hx hfx hgx i hi
  apply hlift x hx _ i hi
  exact codimTwo M H f g hsub hdim (fun _ h => hfM h) (fun _ h => hgM h)
    ⟨_,hh,hf⟩ ⟨_,horb z,hz,hg'⟩ _ (horb x) hfx hgx

end RipsThreshold
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module RipsBudget
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

theorem collision {r : ℕ} (c : I) (hI : Fintype.card I = r+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = r) (hd : d ∈ A)
    (hD : ∀ j ∈ A, j ∉ D)
    (T : Submodule (Fr J I) (V (Fr J I) I))
    (h0 : P c d D ∅ ∈ T) (h1 : P c d D A ∈ T)
    (hinj : Set.InjOn (dropRow (Fr J I) c) ↑T)
    (hstep : ∀ x ∈ T, derivative (Fr J I) c (dropRow (Fr J I) c (P c d D ∅))
        (dropRow (Fr J I) c x) = 0 →
      derivative (Fr J I) c (dropRow (Fr J I) c (P c d D A))
        (dropRow (Fr J I) c x) = 0 → ∀ i, i ≠ c → shift (Fr J I) i x ∈ T) : False := by
  have hall (W : Finset J) (hw : W ⊆ A.erase d) : P c d D W ∈ T := by
    induction W using Finset.induction_on with
    | empty => exact h0
    | @insert k W hk ih =>
      have hm := mem_erase.mp (hw (mem_insert_self ..))
      have hsub := (subset_insert k W).trans hw
      have ht := ih hsub
      have hs := hsub.trans (erase_subset _ _)
      have hl := hstep _ ht (on_active c hI d D ha hd (empty_subset _) hs)
        (on_active c hI d D ha hd (Subset.refl _) hs)
      unfold P
      rw [word_insert _ hk]
      refine T.add_mem ht (T.sum_mem fun i _ => ?_)
      by_cases h : i = c
      · have hf : ¬ allow c d D k i := by simp [allow,hm.1,h,hD k hm.2]
        simp [coeff,hf]
      · exact T.smul_mem _ (hl i h)
  have ht := hall (A.erase d) (Subset.refl _)
  have he : P c d D A = P c d D (A.erase d) +
      tag d c • shift (Fr J I) c (P c d D (A.erase d)) := by
    have h := word_insert (coeff (allow c d D)) (notMem_erase d A)
    rw [insert_erase hd, sum_eq_single c] at h
    · simpa only [P,coeff,allow,if_true] using h
    · intro i _ hi
      simp [coeff,allow,hi]
    · simp
  have hp : dropRow (Fr J I) c (P c d D A) = dropRow (Fr J I) c (P c d D (A.erase d)) := by
    rw [he,map_add,map_smul,drop_shift,smul_zero,add_zero]
  have hq := hinj h1 ht hp
  have hh := congrFun (he.symm.trans hq) {c}
  have hne := tag_ne_zero d c
  apply hne
  simpa [P,shift_apply] using hh

theorem no_equality {r : ℕ} (hr : 3 ≤ r) (c : I) (hI : Fintype.card I = r+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = r) (hd : d ∈ A)
    (hD : ∀ j ∈ A, j ∉ D) (j : J) (hj : j ∉ A) (hjd : j ∉ D)
    (W : Set (Finset J)) (hw : ∀ x ∈ W, x.card ≤ r ∧ (A ∆ x).card ≤ r)
    (hne : ∃ x ∈ W, j ∈ x) :
    let p := P c d D
    let B := Submodule.span (Fr J I) {p ∅, p A}
    let T := space B p W
    let L := space B p {x ∈ W | j ∉ x}
    let M := Submodule.span (Fr J I) ((fun x : Finset J =>
      dropRow (Fr J I) c (p (x.erase j))) '' {x ∈ W | j ∈ x})
    L = T → Set.InjOn (dropRow (Fr J I) c) ↑T →
    finrank (Fr J I) T ≤ finrank (Fr J I) B + finrank (Fr J I) M → False := by
  intro p B T L M he hi hdim
  let S := ({p ∅,p A} : Set (V (Fr J I) I)) ∪ p '' {x ∈ W | j ∉ x}
  let π := dropRow (Fr J I) c
  let f := derivative (Fr J I) c (π (p ∅))
  let g := derivative (Fr J I) c (π (p A))
  have heq : Submodule.span (Fr J I) S = T := by
    rw [← he]
    unfold S L space B
    rw [Submodule.span_union]
  have hs : ∀ x ∈ S, ∀ i t, trans j i (x t) = x t := by
    rintro _ ((rfl|h)|⟨w,hw,rfl⟩) i t
    · exact trans_word_off _ _ (notMem_empty _) _
    · rw [Set.mem_singleton_iff.mp h]
      exact trans_word_off _ _ hj _
    · exact trans_word_off _ _ hw.2 _
  have hdj : j ≠ d := fun e => hj (e.symm ▸ hd)
  have hallow : ∀ i, allow c d D j i ↔ i ≠ c := by simp [allow,hdj,hjd]
  obtain ⟨u,hu,huj⟩ := hne
  let Z := {x ∈ W | j ∈ x}
  have h0 : ∀ w ∈ Z, f (π (p (w.erase j))) = 0 := by
    intro w hw'
    exact before_active c hI d D (notMem_empty _) hw'.2
      (by simpa [Finset.symmDiff_def] using (hw w hw'.1).1)
  have h1 : ∀ w ∈ Z, g (π (p (w.erase j))) = 0 :=
    fun w hw' => before_active c hI d D hj hw'.2 (hw w hw'.1).2
  have htop : f (delta (Fr J I) (univ.erase c)) ≠ 0 := by
    unfold f
    rw [pair_top]
    simp [π,drop_apply,p,delta]
  have hrank : finrank (Fr J I) B = 2 := (anchor_rank hr c hI d D ha hd).1
  rw [hrank] at hdim
  have hstep := rigid _ j c hallow (by omega) S hs Z ⟨u,hu,huj⟩ (fun w hw' => hw'.2)
    f g htop (anchor_witness hr c hI d D ha hd) h0 h1
    (fun w hw' => by rw [heq]; exact in_space B p hw'.1)
    (by rw [heq]; exact hi)
    (by rw [heq]; exact hdim)
  rw [heq] at hstep
  have hb : B ≤ T := le_sup_left
  exact collision c hI d D ha hd hD T
    (hb (Submodule.subset_span (Set.mem_insert _ _)))
    (hb (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hi hstep

end RipsThreshold
end
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module RipsBudget RipsCompare
variable {I G J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype G] [LinearOrder G]

lemma local_sym {r : ℕ} {d : J} {D : Finset J} {x y : Finset J} :
    localRel r d D x y → localRel r d D y x := by
  unfold localRel
  rw [symmDiff_comm]
  exact id

lemma local_refl {r : ℕ} {d : J} {D : Finset J} (x : Finset J) :
    localRel r d D x x := .inl (by simp)

lemma same_bit {r : ℕ} {d j : J} {D : Finset J} {x y : Finset J}
    (h : localRel r d D x y) (he : j ∈ x ↔ j ∈ y) : localRel r d (insert j D) x y := by
  rcases h with h|h
  · exact .inl h
  right
  intro k hk
  refine ⟨(h _ hk).1,fun hm => ?_⟩
  rcases mem_insert.mp hm with rfl|hm
  · simp [mem_symmDiff,he] at hk
  · exact (h _ hk).2 hm

lemma span_pair_vanish {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (f : Module.Dual F E) {a b : E} (ha : f a = 0) (hb : f b = 0) :
    ∀ x ∈ Submodule.span F {a,b}, f x = 0 := by
  have h : Submodule.span F {a,b} ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|h)
    · exact ha
    · exact (Set.mem_singleton_iff.mp h).symm ▸ (show b ∈ LinearMap.ker f from hb)
  exact fun _ hx => h hx

abbrev rel (r : ℕ) (d : J) (D : Finset J) (m : G → Finset J) :=
  fun x y => localRel r d D (m x) (m y)

theorem first_comp {r : ℕ} (hr : 3 ≤ r) (c : I) (hI : Fintype.card I = r+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = r) (hd : d ∈ A)
    (hD : ∀ j ∈ A, j ∉ D) (j : J) (hj : j ∉ A) (hjd : j ∉ D)
    (m : G → Finset J) (U : Finset G)
    (hu : ∀ x ∈ U, (m x).card ≤ r ∧ (A ∆ m x).card ≤ r) :
    let X := rel r d (insert j D) m
    let Y := rel r d D m
    ∀ W ⊆ U, face Y W → ¬ face X W →
      ∃ a b : ℕ, a + b < 2^r-2 ∧ cap X W a ∧
        cap Y ((U \ W).filter (fun x => ∀ y ∈ W, Y x y)) b := by
  intro X Y
  let p := P c d D
  let B := pair (Fr J I) I
  let C := derivative (Fr J I) c
  let L := Submodule.span (Fr J I) {p ∅,p A}
  let π := dropRow (Fr J I) c
  let q := fun w : Finset J => π (p (w.erase j))
  let bit := fun i : G => decide (j ∈ m i)
  obtain ⟨hL,hπ⟩ := anchor_rank hr c hI d D ha hd
  have close (x : Finset J) (h1 : x.card ≤ r) (h2 : (A ∆ x).card ≤ r) :
      p x ∈ B.orthogonal L := by
    intro a h
    exact span_pair_vanish (B.flip (p x))
      ((mask_pair c hI d D ∅ x).mp (.inl (by simpa [Finset.symmDiff_def] using h1)))
      ((mask_pair c hI d D A x).mp (.inl h2)) a h
  have haa : L ≤ B.orthogonal L := by
    apply Submodule.span_le.mpr
    rintro x hx
    rcases Set.mem_insert_iff.mp hx with h|h
    · rw [h]
      exact close ∅ (by simp) (by simp [ha,Finset.symmDiff_def])
    · rw [Set.mem_singleton_iff.mp h]
      exact close A ha.le (by simp)
  apply comparison (2^r-2) X Y (fun _ _ => local_sym) (fun _ _ => local_sym)
    B (pair_nondegenerate _ _) L (p ∘ m) haa _ U
    (fun i hi => close _ (hu i hi).1 (hu i hi).2)
    (fun i hi z hz => (pair_symm _ _).trans (close _ (hu i hi).1 (hu i hi).2 z hz))
    (fun i _ k _ => mask_pair c hI d D _ _) bit _ π C (q ∘ m) (hπ.trans hL.symm)
  · intro i hi hbit z hz
    have hji : j ∈ m i := of_decide_eq_true hbit
    exact span_pair_vanish ((C.flip (q (m i))).comp π)
      (before_active c hI d D (notMem_empty _) hji (by simpa [Finset.symmDiff_def] using (hu i hi).1))
      (before_active c hI d D hj hji (hu i hi).2) z hz
  · intro i _ hi k _ hk h
    exact edge_step c hI d D (of_decide_eq_false hi) (of_decide_eq_true hk) h
  · intro W hs hw hn T L' M he hi hdim
    let Z := m '' (↑W : Set G)
    have hz : ∀ x ∈ Z, x.card ≤ r ∧ (A ∆ x).card ≤ r := by
      rintro _ ⟨y,hy,rfl⟩
      exact hu y (hs hy)
    have hne : ∃ x ∈ Z, j ∈ x := by
      by_contra h
      have hn' (i) (h' : i ∈ W) : j ∉ m i := fun e => h ⟨_,⟨i,h',rfl⟩,e⟩
      exact hn (fun i h' k hk => same_bit (hw i h' k hk) (by simp [hn' i h',hn' k hk]))
    have him (b : Bool) : m '' {x ∈ (↑W : Set G) | bit x = b} =
        {x ∈ Z | decide (j ∈ x) = b} := by
      ext z
      constructor
      · rintro ⟨i,⟨h1,h2⟩,rfl⟩
        exact ⟨⟨_,h1,rfl⟩,h2⟩
      · rintro ⟨⟨i,h1,rfl⟩,h2⟩
        exact ⟨_,⟨h1,h2⟩,rfl⟩
    have hfalse : m '' {x ∈ (↑W : Set G) | bit x = false} = {x ∈ Z | j ∉ x} := by
      rw [him]; simp
    have htrue : m '' {x ∈ (↑W : Set G) | bit x = true} = {x ∈ Z | j ∈ x} := by
      rw [him]; simp
    have hT : space L p Z = T := by unfold Z T space; rw [Set.image_image]; rfl
    have hL' : space L p {x ∈ Z | j ∉ x} = L' := by
      rw [← hfalse]; unfold L' space; rw [Set.image_image]; rfl
    have hM : Submodule.span (Fr J I) (q '' {x ∈ Z | j ∈ x}) = M := by
      rw [← htrue, Set.image_image]; rfl
    apply no_equality hr c hI d D ha hd hD j hj hjd Z hz hne
    · exact hL'.trans (he.trans hT.symm)
    · rw [hT]; exact hi
    · rw [hT,hM]; exact hdim
  · unfold V
    have hL' : finrank (Fr J I) L = 2 := hL
    simp only [Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_finset,hI,pow_succ,hL']
    have h : 2 ≤ 2^r := le_trans (by decide : 2 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide) hr)
    omega
  · intro i _ k _ h e
    exact same_bit h (by simpa [bit] using e)

end RipsThreshold
end
end

section
open scoped Classical symmDiff
namespace RipsThreshold
open Finset RipsCompare
variable {G J : Type*} [Fintype G] [LinearOrder G] [DecidableEq J]

lemma local_mono {r : ℕ} {d j : J} {D x y : Finset J} :
    localRel r d (insert j D) x y → localRel r d D x y := by
  rintro (h|h)
  · exact .inl h
  · exact .inr fun k hk => ⟨(h _ hk).1,fun hm => (h _ hk).2 (mem_insert_of_mem hm)⟩

theorem rows {r : ℕ} (hr : 3 ≤ r)
    (d : J) (A : Finset J) (ha : A.card = r) (hd : d ∈ A)
    (m : G → Finset J) (U : Finset G)
    (hu : ∀ x ∈ U, (m x).card ≤ r ∧ (A ∆ m x).card ≤ r)
    {K : Type*} [Field K] (z : Finset G → K)
    (hz : su (indFlag (rel r d ∅ m) U) (2^r-2+1) z)
    (hb : ∀ s, simplicial_boundary z s ≠ 0 →
      face (fun x y => (m x ∆ m y).card ≤ r) s)
    (D : Finset J) (hD : ∀ j ∈ A, j ∉ D) :
    ∃ g, su (indFlag (rel r d D m) U) (2^r-2+1) g ∧ simplicial_boundary g = simplicial_boundary z := by
  induction D using Finset.induction_on with
  | empty => exact ⟨z,hz,rfl⟩
  | @insert j D hj ih =>
    have hD' : ∀ k ∈ A, k ∉ D := fun k hk h => hD k hk (mem_insert_of_mem h)
    have hja : j ∉ A := fun h => hD j h (mem_insert_self ..)
    obtain ⟨g,hg,he⟩ := ih hD'
    have hN : 1 ≤ 2^r-2 := by
      have : 8 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr
      omega
    have hh : ∀ s, simplicial_boundary g s ≠ 0 → face (rel r d (insert j D) m) s := by
      rw [he]
      exact fun s h x hx y hy => .inl (hb s h _ hx _ hy)
    have hc := first_comp hr (0 : Fin (r+1)) (Fintype.card_fin _) d D ha hd hD' j hja hj m U hu
    obtain ⟨b,h1,h2⟩ := induced_compare (U := U) (X := rel r d (insert j D) m)
      (Y := rel r d D m) hN (fun _ => local_refl _) (fun _ _ => local_sym)
      (fun _ _ => local_sym) (fun _ _ _ _ => local_mono) (fun _ => local_refl _) hc g hg hh
    exact ⟨b,h1,h2.trans he⟩

end RipsThreshold
end

open RipsThreshold RipsCompare in
open scoped Classical symmDiff in
theorem rips_double_link_first_split {G J : Type*} [Fintype G] [LinearOrder G] [Fintype J]
    [DecidableEq J] (r : ℕ) (hr : 3 ≤ r) (A : Finset J) (ha : A.card = r)
    (d : J) (hd : d ∈ A) (m : G → Finset J) (U : Finset G)
    (hu : ∀ x ∈ U, (m x).card ≤ r ∧ (A ∆ m x).card ≤ r)
    (K : Type*) [Field K] (z : Finset G → K) :
    let X := fun x y => (m x ∆ m y).card ≤ r
    let Y := fun x y => X x y ∨ (d ∈ m x ↔ d ∈ m y)
    (∀ s, z s ≠ 0 → (s ⊆ U ∧ (∀ x ∈ s, ∀ y ∈ s, Y x y)) ∧ s.card = 2^r-2+1) →
    (∀ s, simplicial_boundary z s ≠ 0 → ∀ x ∈ s, ∀ y ∈ s, X x y) →
    ∃ g : Finset G → K,
      (∀ s, g s ≠ 0 → (s ⊆ U ∧ (∀ x ∈ s, ∀ y ∈ s, X x y)) ∧ s.card = 2^r-2+1) ∧
      simplicial_boundary g = simplicial_boundary z := by
  intro X Y hz hb
  have h0 : su (indFlag (rel r d ∅ m) U) (2^r-2+1) z := by
    intro s h
    obtain ⟨⟨hs,hy⟩,hc⟩ := hz s h
    refine ⟨⟨hs,?_⟩,hc⟩
    intro x hx y hy'
    rcases hy x hx y hy' with h|h
    · exact .inl h
    · right
      intro k hk
      refine ⟨?_,Finset.notMem_empty _⟩
      rintro rfl
      simp [Finset.mem_symmDiff,h] at hk
  obtain ⟨g,hg,he⟩ := rows hr d A ha hd m U hu z h0 hb Aᶜ (fun j hj => by simpa)
  refine ⟨g,?_,he⟩
  intro s h
  obtain ⟨⟨hs,hf⟩,hc⟩ := hg s h
  refine ⟨⟨hs,?_⟩,hc⟩
  intro x hx y hy
  rcases hf x hx y hy with h|h
  · exact h
  · have ht : m x ∆ m y ⊆ A := fun k hk => by simpa using (h k hk).2
    exact (Finset.card_le_card ht).trans ha.le
