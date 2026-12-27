import AFTD.Prelude
import AFTD.Kb.Tcs.RipsDoubleLinkFirstSplit
import AFTD.Kb.Tcs.RipsSignedCutDetection
import AFTD.Kb.Tcs.RipsProjectionSkewComparison
import AFTD.Kb.Tcs.RipsSquareZeroGrowth
import AFTD.Kb.Tcs.RipsMaskedThresholdPairing
import AFTD.Kb.Tcs.RipsFacewiseSkewComparison
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary

/-!
# rips_two_sided_comparison

Topic: combinatorics   Node: 8c6985fbefd9

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/specialization.md.

For the graph on two cliques coupled by the masked Hamming threshold, removing one outside coordinate constraint gives the facewise strict skew bound. The two cases have either two anchor vectors or an opposite mask obstruction for each value of the current bit.
-/

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

private theorem root_side {k : ℕ} (c : I) (hI : Fintype.card I = k+1)
    (d : J) (D : Finset J) (j : J) (hallow : ∀ i, allow c d D j i ↔ i ≠ c)
    (U : Finset J) (hj : j ∉ U)
    (S : Set (V (Fr J I) I)) (hs : ∀ x ∈ S, ∀ i t, trans j i (x t) = x t)
    (W : Set (Finset J)) (hw : ∀ w ∈ W, j ∈ w ∧ (U ∆ w).card ≤ k) :
    let p := P c d D
    let π := dropRow (Fr J I) c
    let T := Submodule.span (Fr J I) S
    let M := Submodule.span (Fr J I) ((fun w : Finset J => π (p (w.erase j))) '' W)
    (∀ w ∈ W, p w ∈ T) → Set.InjOn π ↑T → 2 ≤ finrank (Fr J I) T →
    finrank (Fr J I) M < finrank (Fr J I) T ∧
      (finrank (Fr J I) T ≤ finrank (Fr J I) M + 1 →
        ∀ x ∈ T, derivative (Fr J I) c (π (p U)) (π x) = 0 →
          ∀ i, i ≠ c → shift (Fr J I) i x ∈ T) := by
  intro p π T M ht hinj hdim
  by_cases hd : finrank (Fr J I) T ≤ finrank (Fr J I) M + 1
  case neg => exact ⟨by omega, fun h => (hd h).elim⟩
  have hne : W.Nonempty := by
    by_contra hn
    have hw0 : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hm0 : M = ⊥ := by simp [M,hw0]
    rw [hm0,finrank_bot] at hd
    omega
  let Q := fun w : Finset J => p (w.erase j)
  let H := T.map π
  let f := derivative (Fr J I) c (π (p U))
  have htop : f (delta (Fr J I) (univ.erase c)) ≠ 0 := by
    unfold f
    rw [pair_top]
    simp [π,drop_apply,p]
  have he : ∀ x ∈ Q '' W, x ∈ T ∧ ∀ i, i ≠ c → shift (Fr J I) i x ∈ T := by
    rintro _ ⟨w,hw',rfl⟩
    exact extract _ j c hallow S hs w (hw w hw').1 (ht w hw')
  have hM : Submodule.span (Fr J I) (π '' (Q '' W)) = M := by
    simp only [M,Q,Set.image_image]
  have hsh := lift_shift c T _ hinj he
  change Submodule.span (Fr J I) (π '' (Q '' W)) ≤ H ∧
      (∀ x ∈ T, π x ∈ Submodule.span (Fr J I) (π '' (Q '' W)) →
        ∀ i, i ≠ c → shift (Fr J I) i x ∈ T) ∧
      (∀ i, i ≠ c → ∀ w ∈ Submodule.span (Fr J I) (π '' (Q '' W)), shift (Fr J I) i w ∈ H)
    at hsh
  rw [hM] at hsh
  obtain ⟨hsub,hlift,hstep⟩ := hsh
  have hfM : M ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw',rfl⟩
    exact before_active c hI d D hj (hw w hw').1 (hw w hw').2
  have hle : finrank (Fr J I) H ≤ finrank (Fr J I) T := Submodule.finrank_map_le π T
  obtain ⟨w,hw'⟩ := hne
  have horb : ∀ z, π z ∈ H :=
    orbit (coeff (allow c d D)) (w.erase j) c M H hsub
      (Submodule.subset_span ⟨w,hw',rfl⟩)
      (fun e => htop (hfM e)) hstep (hle.trans hd) (.inl le_rfl)
  have hh : delta (Fr J I) (univ.erase c) ∈ H := by
    rw [← prod_delta (coeff (allow c d D)) w c]
    exact horb _
  let L := H ⊓ LinearMap.ker f
  have hl : L < H := lt_of_le_not_ge inf_le_left (fun h => htop ((h hh).2))
  have hm : M ≤ L := le_inf hsub hfM
  have hlt := Submodule.finrank_lt_finrank_of_lt hl
  have heq : M = L := Submodule.eq_of_le_of_finrank_le hm (by omega)
  refine ⟨(Submodule.finrank_mono hm).trans_lt (hlt.trans_le hle), ?_⟩
  intro _ x hx hfx i hi
  apply hlift x hx _ i hi
  rw [heq]
  exact ⟨horb x,hfx⟩

theorem two_root {k : ℕ} (c : I) (hI : Fintype.card I = k+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = k) (hd : d ∈ A)
    (j : J) (hj : j ∉ A) (hjd : j ∉ D)
    (S0 S1 : Set (V (Fr J I) I))
    (hs0 : ∀ x ∈ S0, ∀ i t, trans j i (x t) = x t)
    (hs1 : ∀ x ∈ S1, ∀ i t, trans j i (x t) = x t)
    (W0 W1 : Set (Finset J))
    (hw0 : ∀ w ∈ W0, j ∈ w ∧ (A ∆ w).card ≤ k)
    (hw1 : ∀ w ∈ W1, j ∈ w ∧ w.card ≤ k) :
    let p := P c d D
    let π := dropRow (Fr J I) c
    let T0 := Submodule.span (Fr J I) S0
    let T1 := Submodule.span (Fr J I) S1
    let M0 := Submodule.span (Fr J I) ((fun w : Finset J => π (p (w.erase j))) '' W0)
    let M1 := Submodule.span (Fr J I) ((fun w : Finset J => π (p (w.erase j))) '' W1)
    (∀ w ∈ W0, p w ∈ T0) → (∀ w ∈ W1, p w ∈ T1) →
    Set.InjOn π ↑T0 → Set.InjOn π ↑T1 →
    2 ≤ finrank (Fr J I) T0 → 2 ≤ finrank (Fr J I) T1 →
    finrank (Fr J I) T0 + finrank (Fr J I) T1 ≤
      2 + finrank (Fr J I) M0 + finrank (Fr J I) M1 →
    p ∅ ∈ T0 → p A ∈ T1 →
    (∀ x ∈ T0, ∀ y ∈ T1, pair (Fr J I) I x y = 0) → False := by
  intro p π T0 T1 M0 M1 ht0 ht1 hi0 hi1 hdim0 hdim1 hdim h0 h1 horth
  have hdj : j ≠ d := fun e => hj (e.symm ▸ hd)
  have hallow : ∀ i, allow c d D j i ↔ i ≠ c := by simp [allow,hdj,hjd]
  have hm1 : finrank (Fr J I) M1 < finrank (Fr J I) T1 :=
    (root_side c hI d D j hallow ∅ (notMem_empty _) S1 hs1 W1
      (fun w hw => ⟨(hw1 w hw).1,by simpa [Finset.symmDiff_def] using (hw1 w hw).2⟩)
      ht1 hi1 hdim1).1
  have hd0 : finrank (Fr J I) T0 ≤ finrank (Fr J I) M0 + 1 := by omega
  have hshift := (root_side c hI d D j hallow A hj S0 hs0 W0 hw0 ht0 hi0 hdim0).2
    hd0 _ h0 (on_active c hI d D ha hd (Subset.refl _) (empty_subset _))
  have hk : 0 < k := ha ▸ card_pos.mpr (show A.Nonempty from ⟨d,hd⟩)
  obtain ⟨i,_,hi⟩ := exists_mem_ne (s := (univ : Finset I)) (by rw [card_univ,hI]; omega) c
  have hc : c ∈ ({i} : Finset I)ᶜ := by simp [hi.symm]
  have hmatch : matching (allow c d D) A ({i} : Finset I)ᶜ := by
    rw [← insert_erase hd, matching_insert _ (notMem_erase d A)]
    refine .inr ⟨c,hc,by simp [allow],low_complete (notMem_erase c _) (notMem_erase d A) ?_⟩
    rw [card_erase_of_mem hc,card_compl,card_singleton,hI,card_erase_of_mem hd,ha] <;> omega
  have he := horth _ (hshift i hi) _ h1
  change pair (Fr J I) I (shift (Fr J I) i (P c d D ∅)) (P c d D A) = 0 at he
  unfold P at he
  rw [word_empty,shift_delta,if_neg (notMem_empty _),pair_delta] at he
  exact (word_ne_iff _ _ _).mpr hmatch he

end RipsThreshold
end
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module
variable {F I J : Type*} [Field F] [Fintype I] [DecidableEq I] [DecidableEq J]

lemma orbit_shift_mem (a : J → I → F) (W : Finset J) (c : I)
    (T : Submodule F (V F I))
    (ht : word a W ∈ T)
    (hstep : ∀ i, i ≠ c → ∀ w ∈ T, shift F i w ∈ T)
    (S : Finset I) (hc : c ∉ S) : prodOp a W (delta F S) ∈ T := by
  induction S using Finset.induction_on with
  | empty => exact ht
  | @insert i S hi ih =>
    have hic : i ≠ c := fun e => hc (mem_insert.mpr (.inl e.symm))
    have hs : c ∉ S := fun h => hc (mem_insert_of_mem h)
    have hz := hstep i hic _ (ih hs)
    rwa [shift_prod,shift_delta,if_neg hi] at hz

lemma orbit_saturated [CharP F 2] (a : J → I → F) (W : Finset J) (c : I)
    (T : Submodule F (V F I))
    (ht : word a W ∈ T)
    (hstep : ∀ i, i ≠ c → ∀ w ∈ T, shift F i w ∈ T) :
    ∀ x, dropRow F c x ∈ T.map (dropRow F c) := by
  let H := T.map (dropRow F c)
  have hg (S : Finset I) : dropRow F c (prodOp a W (delta F S)) ∈ H := by
    by_cases hc : c ∈ S
    · have he : delta F S = shift F c (delta F (S.erase c)) := by
        rw [shift_delta, if_neg (notMem_erase c S),insert_erase hc]
      rw [he,← shift_prod,drop_shift]
      exact H.zero_mem
    exact ⟨_,orbit_shift_mem a W c T ht hstep S hc,rfl⟩
  intro x
  let y := prodOp a W x
  have he : (∑ S : Finset I, y S • delta F S) = y := by
    ext U
    rw [Finset.sum_apply, sum_eq_single U]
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

lemma shift_forces_bit (c : I) (d : J) (D : Finset J)
    (T L : Submodule (Fr J I) (V (Fr J I) I))
    (hstep : ∀ i, i ≠ c → ∀ w ∈ T, shift (Fr J I) i w ∈ T)
    (horth : ∀ x ∈ T, ∀ y ∈ L, pair (Fr J I) I x y = 0)
    (x y : Finset J) (hx : P c d D x ∈ T) (hy : P c d D y ∈ L) :
    d ∈ x ↔ d ∈ y := by
  let A := allow c d D
  let a := coeff A
  have h0 := orbit_shift_mem a x c T hx hstep (univ.erase c) (notMem_erase c univ)
  have hz := horth _ h0 _ hy
  change pair (Fr J I) I (prodOp a x (delta (Fr J I) (univ.erase c)))
    (prodOp a y (delta (Fr J I) ∅)) = 0 at hz
  rw [pair_prodOp, ← Module.End.mul_apply, prodOp_xor, pair_delta, compl_erase,
    compl_univ] at hz
  have hd : d ∉ x ∆ y := by
    intro h
    refine ((word_ne_iff A (x ∆ y) {c}).mpr ?_) hz
    rw [← insert_erase h,matching_insert A (notMem_erase d (x ∆ y))]
    refine .inr ⟨c, mem_singleton_self _, by simp [A,allow],?_⟩
    rw [Finset.erase_singleton, ← word_ne_iff]
    simp
  constructor
  · intro h
    by_contra hn
    exact hd (mem_symmDiff.mpr (.inl ⟨h,hn⟩))
  · intro h
    by_contra hn
    exact hd (mem_symmDiff.mpr (.inr ⟨h,hn⟩))

lemma free_side (c : I) (d j : J) (D : Finset J) (hjd : j ≠ d) (hjD : j ∉ D)
    (S : Set (V (Fr J I) I)) (W : Set (Finset J))
    (hs : ∀ x ∈ S, ∀ i t, trans j i (x t) = x t)
    (hw : ∀ w ∈ W, j ∈ w) :
    let T := Submodule.span (Fr J I) S
    let π := dropRow (Fr J I) c
    let q := fun w : Finset J => π (P c d D (w.erase j))
    let M := Submodule.span (Fr J I) (q '' W)
    (∀ w ∈ W, P c d D w ∈ T) → Set.InjOn π ↑T → T ≠ ⊥ →
    finrank (Fr J I) M ≤ finrank (Fr J I) T ∧
    (finrank (Fr J I) T ≤ finrank (Fr J I) M →
      M = T.map π ∧ (∀ z, π z ∈ M) ∧
      ∀ i, i ≠ c → ∀ w ∈ T, shift (Fr J I) i w ∈ T) := by
  intro T π q M ht hinj hT
  let A := allow c d D
  let Q := fun w : Finset J => P c d D (w.erase j)
  have hA (i) : A j i ↔ i ≠ c := by simp [A,allow,hjd,hjD]
  have he : ∀ x ∈ Q '' W, x ∈ T ∧ ∀ i, i ≠ c → shift (Fr J I) i x ∈ T := by
    rintro _ ⟨w,h,rfl⟩
    exact extract A j c hA S hs w (hw w h) (ht w h)
  obtain ⟨hsub,hlift,_⟩ := lift_shift c T _ hinj he
  have hmdef : Submodule.span (Fr J I) (π '' (Q '' W)) = M := by
    rw [Set.image_image]
  have hle : M ≤ T.map π := by rw [← hmdef]; exact hsub
  have hm := Submodule.finrank_mono hle
  have hi := Submodule.finrank_map_le π T
  refine ⟨hm.trans hi,fun hdim => ?_⟩
  have heq : M = T.map π := Submodule.eq_of_le_of_finrank_le hle (hi.trans hdim)
  have hstep (i : I) (hne : i ≠ c) (w) (h : w ∈ T) : shift (Fr J I) i w ∈ T := by
    refine hlift w h ?_ i hne
    change π w ∈ Submodule.span (Fr J I) (π '' (Q '' W))
    rw [hmdef,heq]
    exact ⟨w,h,rfl⟩
  have hne : W.Nonempty := by
    by_contra hn
    have hem : M = ⊥ := by simp [M, Set.not_nonempty_iff_eq_empty.mp hn]
    rw [hem] at hdim
    exact hT (Submodule.eq_of_le_of_finrank_le (show ⊥ ≤ T from bot_le) hdim).symm
  obtain ⟨w,h⟩ := hne
  refine ⟨heq,?_,hstep⟩
  rw [heq]
  exact orbit_saturated (coeff A) w c T (ht w h) hstep

theorem two_free (c : I) (d j : J) (D : Finset J) (hjd : j ≠ d) (hjD : j ∉ D)
    (S R : Set (V (Fr J I) I)) (W U : Set (Finset J))
    (hs : ∀ x ∈ S, ∀ i t, trans j i (x t) = x t)
    (hr : ∀ x ∈ R, ∀ i t, trans j i (x t) = x t)
    (hw : ∀ w ∈ W, j ∈ w) (hu : ∀ u ∈ U, j ∈ u) :
    let T := Submodule.span (Fr J I) S
    let L := Submodule.span (Fr J I) R
    let π := dropRow (Fr J I) c
    let q := fun w : Finset J => π (P c d D (w.erase j))
    let M := Submodule.span (Fr J I) (q '' W)
    let N := Submodule.span (Fr J I) (q '' U)
    (∀ w ∈ W, P c d D w ∈ T) → (∀ u ∈ U, P c d D u ∈ L) →
    Set.InjOn π ↑T → Set.InjOn π ↑L → T ≠ ⊥ → L ≠ ⊥ →
    finrank (Fr J I) T + finrank (Fr J I) L ≤ finrank (Fr J I) M + finrank (Fr J I) N →
    (∀ x ∈ T, ∀ y ∈ L, pair (Fr J I) I x y = 0) →
    (∀ z, π z ∈ M ∧ π z ∈ N) ∧ M = T.map π ∧ N = L.map π ∧
      ∀ x y, P c d D x ∈ T → P c d D y ∈ L → (d ∈ x ↔ d ∈ y) := by
  intro T L π q M N ht hl hit hil hT hL hdim horth
  obtain ⟨hmt,h1⟩ := free_side c d j D hjd hjD S W hs hw ht hit hT
  obtain ⟨hnl,h2⟩ := free_side c d j D hjd hjD R U hr hu hl hil hL
  have hm : finrank (Fr J I) M ≤ finrank (Fr J I) T := hmt
  have hn : finrank (Fr J I) N ≤ finrank (Fr J I) L := hnl
  obtain ⟨hMe,hM,hstep⟩ := h1 (show finrank (Fr J I) T ≤ finrank (Fr J I) M by omega)
  obtain ⟨hNe,hN,_⟩ := h2 (show finrank (Fr J I) L ≤ finrank (Fr J I) N by omega)
  exact ⟨fun z => ⟨hM z,hN z⟩,hMe,hNe,shift_forces_bit c d D T L hstep horth⟩

end RipsThreshold
end
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

lemma word_inj (c : I) (hI : 2 ≤ Fintype.card I) (d : J) (D : Finset J) :
    Function.Injective (P c d D) := by
  intro x y he
  let A := allow c d D
  let a := coeff A
  have hx : word a (x ∆ y) = delta (Fr J I) ∅ := by
    have hh := congrArg (prodOp a x) he
    change prodOp a x (prodOp a x (delta (Fr J I) ∅)) =
      prodOp a x (prodOp a y (delta (Fr J I) ∅)) at hh
    rw [← Module.End.mul_apply, ← Module.End.mul_apply (prodOp a x) (prodOp a y),
      prodOp_xor, prodOp_xor, symmDiff_self] at hh
    exact hh.symm
  by_contra hne
  obtain ⟨j,hj⟩ := Finset.symmDiff_nonempty.mpr hne
  have hex : ∃ i, A j i := by
    by_cases h : j = d
    · exact ⟨c,by simp [A,allow,h]⟩
    obtain ⟨i,_,hi⟩ := exists_mem_ne (s := (univ : Finset I)) (by rw [card_univ]; omega) c
    exact ⟨i,by simp [A,allow,h,hi]⟩
  obtain ⟨i,hi⟩ := hex
  have hm : matching A (x ∆ y) {i} := by
    rw [← insert_erase hj,matching_insert A (notMem_erase j (x ∆ y))]
    refine .inr ⟨i,mem_singleton_self _,hi,?_⟩
    rw [erase_singleton, ← word_ne_iff]
    simp
  exact ((word_ne_iff A (x ∆ y) {i}).mpr hm)
    (show word a (x ∆ y) {i} = 0 by rw [hx]; simp [delta])

lemma peer_orth {k : ℕ} (hk : 1 ≤ k) (c : I) (hI : Fintype.card I = k+1)
    (d j : J) (D : Finset J) (hjd : j ≠ d) (x y : Finset J)
    (hdist : ((x ∆ y).erase d).card ≤ k) (hj : j ∈ x ∆ y) :
    derivative (Fr J I) c (dropRow (Fr J I) c (P c d D (y.erase j)))
      (dropRow (Fr J I) c (P c d D (x.erase j))) = 0 := by
  unfold P
  rw [derivative_word]
  by_contra hn
  obtain ⟨f,hf⟩ := (word_ne_iff _ _ _).mp hn
  let E := (univ : Finset I).erase c
  let B := ((x ∆ y).erase d).erase j
  have hl (i : E) : (f i).val ∈ B := by
    have hnd : (f i).val ≠ d := by
      intro e
      have h' := hf i
      exact (mem_erase.mp i.prop).1 (by simpa only [allow,if_pos e] using h')
    have h' := (f i).property
    rcases mem_symmDiff.mp h' with h|h
    · have hne := (mem_erase.mp h.1).1
      have hn' : (f i).val ∉ x := fun hx => h.2 (mem_erase.mpr ⟨hne,hx⟩)
      exact mem_erase.mpr ⟨hne,mem_erase.mpr ⟨hnd,
        mem_symmDiff.mpr (.inr ⟨mem_of_mem_erase h.1,hn'⟩)⟩⟩
    · have hne := (mem_erase.mp h.1).1
      have hn' : (f i).val ∉ y := fun hy => h.2 (mem_erase.mpr ⟨hne,hy⟩)
      exact mem_erase.mpr ⟨hne,mem_erase.mpr ⟨hnd,
        mem_symmDiff.mpr (.inl ⟨mem_of_mem_erase h.1,hn'⟩)⟩⟩
  let g : E ↪ B := ⟨fun i => ⟨_,hl i⟩,
    fun i l h => f.injective (Subtype.ext (congrArg (fun z : ↥B => z.val) h))⟩
  have h := Fintype.card_le_of_embedding g
  have hmem : j ∈ (x ∆ y).erase d := mem_erase.mpr ⟨hjd,hj⟩
  rw [Fintype.card_coe,Fintype.card_coe] at h
  unfold E B at h
  rw [card_erase_of_mem (mem_univ _),card_univ,hI,card_erase_of_mem hmem] at h
  omega

theorem peer_block {k : ℕ} (hk : 1 ≤ k) (c : I) (hI : Fintype.card I = k+1)
    (d j : J) (D : Finset J) (hjd : j ≠ d)
    (X : Set (Finset J)) (y : Finset J)
    (hdist : ∀ x ∈ X, ((x ∆ y).erase d).card ≤ k) :
    let p := P c d D
    let π := dropRow (Fr J I) c
    let T := Submodule.span (Fr J I) (p '' {x ∈ X | j ∉ x})
    let M := Submodule.span (Fr J I)
      ((fun x : Finset J => π (p (x.erase j))) '' {x ∈ X | j ∈ x})
    (∀ z, π z ∈ M) → M = T.map π → False := by
  intro p π T M hfull heq
  let f := derivative (Fr J I) c (π (p (y.erase j)))
  have ho (x : Finset J) (hx : x ∈ X) (hj : j ∈ x ∆ y) : f (π (p (x.erase j))) = 0 :=
    peer_orth hk c hI d j D hjd x y (hdist x hx) hj
  have hker : M ≤ LinearMap.ker f := by
    by_cases hy : j ∈ y
    · rw [heq]
      unfold T
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨x,⟨hx,hj⟩,rfl⟩,rfl⟩
      have h := ho x hx (mem_symmDiff.mpr (.inr ⟨hy,hj⟩))
      rw [erase_eq_of_notMem hj] at h
      exact h
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,⟨hx,hj⟩,rfl⟩
      exact ho x hx (mem_symmDiff.mpr (.inl ⟨hj,hy⟩))
  have ht : delta (Fr J I) (univ.erase c) ∈ M := by
    rw [← prod_delta (coeff (allow c d D)) y c]
    exact hfull _
  have hz : f (delta (Fr J I) (univ.erase c)) = 0 := hker ht
  unfold f at hz
  rw [pair_top] at hz
  simpa [π,p,P,drop_apply] using hz

end RipsThreshold
end
end

section
noncomputable section
namespace RipsDouble
open Module
variable {F E G : Type*} [Field F] [AddCommGroup E] [Module F E]

def cross (B : LinearMap.BilinForm F E) : LinearMap.BilinForm F (E × E) :=
  LinearMap.BilinForm.comp B (LinearMap.fst F E E) (LinearMap.snd F E E) +
    LinearMap.BilinForm.comp B (LinearMap.snd F E E) (LinearMap.fst F E E)

lemma cross_apply (B : LinearMap.BilinForm F E) (u v : E × E) :
    cross B u v = B u.1 v.2 + B u.2 v.1 := rfl

lemma cross_nd {B : LinearMap.BilinForm F E} (hB : B.Nondegenerate) :
    (cross B).Nondegenerate := by
  constructor
  · intro x hx
    apply Prod.ext
    · apply hB.1 x.1
      intro y
      simpa [cross_apply] using hx (0,y)
    · apply hB.1 x.2
      intro y
      simpa [cross_apply] using hx (y,0)
  · intro x hx
    apply Prod.ext
    · apply hB.2 x.1
      intro y
      simpa [cross_apply] using hx (0,y)
    · apply hB.2 x.2
      intro y
      simpa [cross_apply] using hx (y,0)

def put (s : Bool) (x : E) : E × E := if s then (0,x) else (x,0)

lemma cross_put (B : LinearMap.BilinForm F E) (a b : Bool) (u v : E) :
    cross B (put a u) (put b v) = if a = b then 0 else B u v := by
  cases a <;> cases b <;> simp [put,cross_apply]

lemma put_mem (S T : Submodule F E) (b : Bool) (x : E) :
    put b x ∈ S.prod T ↔ x ∈ (if b then T else S) := by
  cases b <;> simp [put]

lemma prodMap_put (π : E →ₗ[F] E) (b : Bool) (x : E) :
    π.prodMap π (put b x) = put b (π x) := by
  cases b <;> simp [put, LinearMap.prodMap_apply]

lemma inj_prod (π : E →ₗ[F] E) (S T : Submodule F E)
    (h : Set.InjOn (π.prodMap π) ↑(S.prod T)) :
    Set.InjOn π ↑S ∧ Set.InjOn π ↑T := by
  constructor
  · intro x hx y hy he
    have hxy : (x,(0 : E)) = (y,0) :=
      h ⟨hx,T.zero_mem⟩ ⟨hy,T.zero_mem⟩ (Prod.ext he rfl)
    exact congrArg Prod.fst hxy
  · intro x hx y hy he
    have hxy : ((0 : E),x) = (0,y) :=
      h ⟨S.zero_mem,hx⟩ ⟨S.zero_mem,hy⟩ (Prod.ext rfl he)
    exact congrArg Prod.snd hxy

lemma rank_prod [FiniteDimensional F E] (S T : Submodule F E) :
    finrank F (S.prod T) = finrank F S + finrank F T := by
  let e : ↥(S.prod T) ≃ₗ[F] (↥S × ↥T) :=
    { toFun := fun x => (⟨x.val.1,x.prop.1⟩,⟨x.val.2,x.prop.2⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),x.1.prop,x.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

def slice (s : G → Bool) (W : Set G) (b : Bool) : Set G := {x ∈ W | s x = b}

variable (F)

lemma span_put (s : G → Bool) (p : G → E) (W : Set G) :
    Submodule.span F ((fun x => put (s x) (p x)) '' W) =
      (Submodule.span F (p '' slice s W false)).prod (Submodule.span F (p '' slice s W true)) := by
  rw [← LinearMap.span_inl_union_inr]
  apply congrArg (Submodule.span F)
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hh : s x = false ∨ s x = true := by cases s x <;> simp
    rcases hh with he|he
    · exact Or.inl ⟨p x,⟨x,⟨hx,he⟩,rfl⟩,by simp [put,he]⟩
    · exact Or.inr ⟨p x,⟨x,⟨hx,he⟩,rfl⟩,by simp [put,he]⟩
  · rintro (⟨_,⟨x,hx,rfl⟩,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · exact ⟨x,hx.1,by simp [put,hx.2]⟩
    · exact ⟨x,hx.1,by simp [put,hx.2]⟩

lemma space_put (S T : Set E) (s : G → Bool) (p : G → E) (W : Set G) :
    RipsBudget.space ((Submodule.span F S).prod (Submodule.span F T))
        (fun x => put (s x) (p x)) W =
      (Submodule.span F (S ∪ p '' slice s W false)).prod
        (Submodule.span F (T ∪ p '' slice s W true)) := by
  unfold RipsBudget.space
  rw [span_put,Submodule.prod_sup_prod,Submodule.span_union,Submodule.span_union]

end RipsDouble
end
end

section
open scoped Classical
namespace RipsCompare
noncomputable section
open Finset RipsGate
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {V : Type*} [Fintype V] [LinearOrder V] {K : Type*} [Field K]
variable {E X Y : V → V → Prop} {U A S₀ S₁ : Finset V} {N : ℕ}

def hcompOn (X Y : V → V → Prop) (U : Finset V) (N : ℕ) : Prop :=
  ∀ W ⊆ U, face Y W → ¬ face X W →
    ∃ a b : ℕ, a + b < N ∧ cap X W a ∧
      cap Y ((U \ W).filter (fun x => ∀ y ∈ W, Y x y)) b

lemma nb_inter (E : V → V → Prop) (U : Finset V) (a b : V) :
    nb E (nb E U a) b = nb E U a ∩ nb E U b := by
  ext x
  simp only [nb_mem,mem_inter]
  tauto

lemma nb_mono_rel (h : ∀ u ∈ U, ∀ v ∈ U, E u v → X u v) {a : V} (ha : a ∈ U) :
    nb E U a ⊆ nb X U a := by
  intro x hx
  obtain ⟨⟨hne,hu⟩,he⟩ := nb_mem.mp hx
  exact nb_mem.mpr ⟨⟨hne,hu⟩,h x hu a ha he⟩

lemma su_mono_rel (h : ∀ u ∈ U, ∀ v ∈ U, E u v → X u v)
    {c : Finset V → K} (hc : su (indFlag E U) N c) : su (indFlag X U) N c := by
  intro s hn
  obtain ⟨⟨hs,hf⟩,hm⟩ := hc s hn
  exact ⟨⟨hs,fun u hu v hv => h u (hs hu) v (hs hv) (hf u hu v hv)⟩,hm⟩

/-- A direct comparison when the local estimate applies throughout the graph. -/
theorem direct_inject (hN : 1 ≤ N)
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hy : ∀ v, Y v v) (hys : ∀ u v, Y u v → Y v u)
    (hxy : ∀ u ∈ U, ∀ v ∈ U, X u v → Y u v) (hcomp : hcompOn X Y U N)
    (c : Finset V → K) (hc : su (indFlag X U) N c)
    (hfill : ∃ f, su (indFlag Y U) (N+1) f ∧ simplicial_boundary f = c) :
    ∃ g, su (indFlag X U) (N+1) g ∧ simplicial_boundary g = c := by
  obtain ⟨f,hf,hef⟩ := hfill
  obtain ⟨g,hg,heg⟩ := induced_compare hN hx hxs hys hxy hy hcomp f hf
    (by rw [hef]; exact fun s hn => (hc s hn).1.2)
  exact ⟨g,hg,heg.trans hef⟩

/-- Trim a larger filling to the vertex set with the local comparison estimate.
After the comparison the resulting smaller filling is valid in the whole graph. -/
theorem restricted_inject (hN : 1 ≤ N)
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hy : ∀ v, Y v v) (hys : ∀ u v, Y u v → Y v u)
    (hxy : ∀ u ∈ U, ∀ v ∈ U, X u v → Y u v) (ha : A ⊆ U)
    (hl : ∀ v ∈ U, v ∉ A → cap Y (nb Y U v) (N-1))
    (hcomp : hcompOn X Y A N) (c : Finset V → K) (hc : su (indFlag X A) N c)
    (hfill : ∃ f, su (indFlag Y U) (N+1) f ∧ simplicial_boundary f = c) :
    ∃ g, su (indFlag X U) (N+1) g ∧ simplicial_boundary g = c := by
  obtain ⟨f,hf,hef⟩ := hfill
  obtain ⟨d,hd,hed⟩ := induced_trim hy hys hN hl f hf
    (by rw [hef]; exact fun s hn => (hc s hn).1.1)
  obtain ⟨g,hg,heg⟩ := direct_inject hN hx hxs hy hys
    (fun u hu v hv => hxy u (ha hu) v (ha hv)) hcomp c hc ⟨d,hd,hed.trans hef⟩
  exact ⟨g,su_flag_mono ha hg,heg⟩

/-- Detect a top cycle by cuts in two previously split factors. Each double cut
still lies in the original common link, where the comparison estimate holds. -/
theorem peer_inject (hN : 4 ≤ N)
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hy : ∀ v, Y v v) (hys : ∀ u v, Y u v → Y v u)
    (hex : ∀ u ∈ U, ∀ v ∈ U, E u v → X u v)
    (hxy : ∀ u ∈ U, ∀ v ∈ U, X u v → Y u v)
    (hs₀ : S₀ ⊆ U)
    (hcap₀ : ∀ a ∈ S₀, ∀ a' ∈ S₀, a ≠ a' → cap X (nb X (nb X U a) a') (N-2))
    (hac₀ : ac K (N-1) (indFlag X (U \ S₀)))
    (hs₁ : ∀ a ∈ S₀, S₁ ⊆ nb X U a)
    (hcap₁ : ∀ a ∈ S₀, ∀ b ∈ S₁, ∀ b' ∈ S₁, b ≠ b' →
      cap X (nb X (nb X (nb X U a) b) b') (N-3))
    (hac₁ : ∀ a ∈ S₀, ac K (N-2) (indFlag X (nb X U a \ S₁)))
    (he₀ : ∀ a ∈ S₀, nb X U a = nb Y U a)
    (he₁ : ∀ b ∈ S₁, nb X U b = nb Y U b)
    (hl : ∀ a ∈ S₀, ∀ b ∈ S₁, ∀ v ∈ nb X (nb X U a) b,
      v ∉ nb E (nb E U a) b → cap Y (nb Y (nb X (nb X U a) b) v) (N-3))
    (hcomp : ∀ a ∈ S₀, ∀ b ∈ S₁, hcompOn X Y (nb E (nb E U a) b) (N-2))
    (c : Finset V → K) (hc : su (indFlag E U) N c) (hz : simplicial_boundary c = 0)
    (hfill : ∃ f, su (indFlag Y U) (N+1) f ∧ simplicial_boundary f = c) :
    ∃ g, su (indFlag X U) (N+1) g ∧ simplicial_boundary g = c := by
  have hcX := su_mono_rel hex hc
  obtain ⟨f,hf,hef⟩ := hfill
  refine signed_cut_detection hx hxs (by omega) hs₀ hcap₀ hac₀ c hcX hz ?_
  intro a ha
  obtain ⟨fa,hfa,hefa⟩ := cut_filling a hf hef
  have hca : su (indFlag X (nb X U a)) (N-1) (cut a c) :=
    su_cut_flag a (N := N-1) (E := X) (U := U) (c := c)
      (by rw [show N-1+1 = N by omega]; exact hcX)
  have hcaE : su (indFlag E (nb E U a)) (N-1) (cut a c) :=
    su_cut_flag a (N := N-1) (E := E) (U := U) (c := c)
      (by rw [show N-1+1 = N by omega]; exact hc)
  rw [show N = N-1+1 by omega]
  refine signed_cut_detection hx hxs (N := N-1) (by omega) (hs₁ a ha)
    (by rw [show N-1-2 = N-3 by omega]; exact hcap₁ a ha)
    (by rw [show N-1-1 = N-2 by omega]; exact hac₁ a ha)
    (cut a c) hca (cut_cycle a hz) ?_
  intro b hb
  let Z := nb X (nb X U a) b
  let A := nb E (nb E U a) b
  have hab : Z ⊆ U := fun _ h => (nb_mem.mp (nb_mem.mp h).1.2).1.2
  have hbu := (nb_mem.mp (hs₁ a ha hb)).1.2
  have haz : A ⊆ Z := by
    unfold A Z
    rw [nb_inter, nb_inter X]
    intro v hv
    obtain ⟨hva,hvb⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨nb_mono_rel hex (hs₀ ha) hva,nb_mono_rel hex hbu hvb⟩
  have hzy : nb Y (nb Y U a) b = Z := by
    unfold Z
    rw [nb_inter,nb_inter X,he₀ a ha,he₁ b hb]
  have hcabE : su (indFlag E A) (N-2) (cut b (cut a c)) := by
    apply su_cut_flag b (N := N-2) (E := E) (U := nb E U a)
    rw [show N-2+1 = N-1 by omega]
    exact hcaE
  have hcabX : su (indFlag X A) (N-2) (cut b (cut a c)) :=
    su_mono_rel (fun u hu v hv => hex u (hab (haz hu)) v (hab (haz hv))) hcabE
  have hfa' : su (indFlag Y (nb Y U a)) (N-1+1) fa := by
    rw [show N-1+1 = N by omega]
    exact hfa
  obtain ⟨fab,hfab,hefab⟩ := cut_filling b hfa' hefa
  rw [hzy] at hfab
  have hfab' : su (indFlag Y Z) (N-2+1) fab := by
    rw [show N-2+1 = N-1 by omega]
    exact hfab
  rw [show N-1 = N-2+1 by omega]
  exact restricted_inject (U := Z) (A := A) (N := N-2) (by omega) hx hxs hy hys
    (fun u hu v hv => hxy u (hab hu) v (hab hv)) haz
    (by rw [show N-2-1 = N-3 by omega]; exact hl a ha b hb)
    (hcomp a ha b hb) _ hcabX ⟨fab,hfab',hefab⟩

end
end RipsCompare
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module RipsBudget RipsCompare RipsDouble
variable {I G J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype G] [LinearOrder G]

abbrev sideRel (k : ℕ) (d : J) (D : Finset J) (m : G → Finset J) (s : G → Bool) :=
  fun x y => s x = s y ∨ localRel k d D (m x) (m y)

lemma side_sym {k : ℕ} {d : J} {D : Finset J} {m : G → Finset J} {s : G → Bool}
    {x y : G} : sideRel k d D m s x y → sideRel k d D m s y x :=
  Or.imp Eq.symm local_sym

def sideSeed {E : Type*} (root : Bool) (x : E) : Set E := if root then {x} else ∅

abbrev sideSpace (c : I) (d : J) (D A : Finset J) (root : Bool) :=
  (Submodule.span (Fr J I) (sideSeed root (P c d D ∅))).prod
    (Submodule.span (Fr J I) (sideSeed root (P c d D A)))

lemma seed_test {E F : Type*} [Field F] [AddCommGroup E] [Module F E]
    (root : Bool) (x y : E) (f : Module.Dual F (E × E))
    (hx : root = true → f (put false x) = 0)
    (hy : root = true → f (put true y) = 0) :
    ∀ z ∈ (Submodule.span F (sideSeed root x)).prod (Submodule.span F (sideSeed root y)),
      f z = 0 := by
  rw [← LinearMap.span_inl_union_inr]
  suffices h : Submodule.span F (LinearMap.inl F E E '' sideSeed root x ∪
        LinearMap.inr F E E '' sideSeed root y) ≤ LinearMap.ker f from fun _ hz => h hz
  apply Submodule.span_le.mpr
  rintro _ (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
  · cases root with
    | false => simp [sideSeed] at ha
    | true =>
      have he : a = x := by simpa [sideSeed] using ha
      subst a
      exact hx rfl
  · cases root with
    | false => simp [sideSeed] at ha
    | true =>
      have he : a = y := by simpa [sideSeed] using ha
      subst a
      exact hy rfl

lemma side_rank (c : I) (d : J) (D A : Finset J) (root : Bool) :
    let B := sideSpace c d D A root
    let π := dropRow (Fr J I) c
    finrank (Fr J I) (B.map (π.prodMap π)) = finrank (Fr J I) B ∧
    finrank (Fr J I) B = if root then 2 else 0 := by
  intro B π
  have hp (x : Finset J) : P c d D x ≠ 0 := by
    intro h
    have := congrFun h ∅
    simp [P] at this
  have hq (x : Finset J) : π (P c d D x) ≠ 0 := by
    intro h
    have := congrFun h ∅
    simp [π,drop_apply,P] at this
  have dim1 (x : V (Fr J I) I) (hx : x ≠ 0) :
      finrank (Fr J I) (Submodule.span (Fr J I) (sideSeed root x)) =
        if root then 1 else 0 := by
    cases root
    · change finrank (Fr J I) (Submodule.span (Fr J I) (∅ : Set (V (Fr J I) I))) = 0
      rw [Submodule.span_empty,finrank_bot]
    · exact finrank_span_singleton hx
  have mapSeed (x : V (Fr J I) I) : π '' sideSeed root x = sideSeed root (π x) := by
    cases root
    · exact Set.image_empty _
    · exact Set.image_singleton
  unfold B sideSpace
  rw [LinearMap.prodMap_map_prod,RipsDouble.rank_prod,RipsDouble.rank_prod,
    Submodule.map_span,Submodule.map_span,mapSeed,mapSeed,dim1 _ (hp ∅),dim1 _ (hp A),
    dim1 _ (hq ∅),dim1 _ (hq A)]
  cases root <;> decide

set_option maxHeartbeats 1400000 in
theorem two_repr {k : ℕ} (c : I) (hI : Fintype.card I = k+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = k)
    (m : G → Finset J) (s : G → Bool) (U : Finset G) (root : Bool)
    (hu : root = true → ∀ i ∈ U, (s i = false → (A ∆ m i).card ≤ k) ∧
      (s i = true → (m i).card ≤ k)) :
    let B := sideSpace c d D A root
    let v := fun i => put (s i) (P c d D (m i))
    let C := cross (pair (Fr J I) I)
    let π := dropRow (Fr J I) c
    B ≤ C.orthogonal B ∧
    finrank (Fr J I) (V (Fr J I) I × V (Fr J I) I) =
      2 * (2^(k+1) - (if root then 2 else 0) + finrank (Fr J I) B) ∧
    (∀ i ∈ U, v i ∈ C.orthogonal B) ∧
    (∀ i ∈ U, ∀ z ∈ B, C (v i) z = 0) ∧
    (∀ i ∈ U, ∀ l ∈ U, sideRel k d D m s i l ↔ C (v i) (v l) = 0) ∧
    finrank (Fr J I) (B.map (π.prodMap π)) = finrank (Fr J I) B ∧
    finrank (Fr J I) B = if root then 2 else 0 := by
  intro B v C π
  let p := P c d D
  have close (a : Bool) (x : Finset J)
      (h : root = true → (a = false → (A ∆ x).card ≤ k) ∧ (a = true → x.card ≤ k)) :
      put a (p x) ∈ C.orthogonal B := by
    intro z hz
    refine seed_test root (p ∅) (p A) (C.flip (put a (p x))) ?_ ?_ z hz
    · intro hr
      change cross (pair (Fr J I) I) (put false (p ∅)) (put a (p x)) = 0
      rw [cross_put]
      cases a with
      | false => simp
      | true =>
        rw [if_neg (by decide)]
        exact (mask_pair c hI d D ∅ x).mp (.inl (by
          simpa [Finset.symmDiff_def] using (h hr).2 rfl))
    · intro hr
      change cross (pair (Fr J I) I) (put true (p A)) (put a (p x)) = 0
      rw [cross_put]
      cases a with
      | false =>
        rw [if_neg (by decide)]
        exact (mask_pair c hI d D A x).mp (.inl ((h hr).1 rfl))
      | true => simp
  have hap : ∀ i ∈ U, v i ∈ C.orthogonal B := fun i hi =>
    close _ _ (fun hr => hu hr i hi)
  obtain ⟨hπ,hrank⟩ := side_rank c d D A root
  refine ⟨?_,?_,hap,?_,?_,hπ,hrank⟩
  · intro y hy x hx
    exact seed_test root (p ∅) (p A) (C x)
      (fun _ => close false ∅ (by simp [Finset.symmDiff_def,ha]) x hx)
      (fun _ => close true A (by simp [ha]) x hx) y hy
  · have hcard : finrank (Fr J I) (V (Fr J I) I) = 2^(k+1) := by
      unfold V
      simp only [Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_univ,
        smul_eq_mul,mul_one,Fintype.card_finset,hI]
    have hlo : 2 ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 1 ≤ k+1 by omega)
    change finrank (Fr J I) B = _ at hrank
    rw [Module.finrank_prod,hcard,hrank]
    split <;> omega
  · intro i hi z hz
    have hh := hap i hi z hz
    unfold C
    rw [RipsDouble.cross_apply,pair_symm,pair_symm (v i).2,add_comm]
    exact hh
  · intro i _ l _
    change (s i = s l ∨ localRel k d D (m i) (m l)) ↔
      cross (pair (Fr J I) I) (put (s i) (p (m i))) (put (s l) (p (m l))) = 0
    rw [cross_put,mask_pair c hI d D]
    by_cases he : s i = s l <;> simp [he,p]

set_option maxHeartbeats 1400000 in
theorem two_comp {k : ℕ} (hk : 1 ≤ k) (c : I) (hI : Fintype.card I = k+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = k) (hd : d ∈ A)
    (j : J) (hj : j ∉ A) (hjd : j ∉ D)
    (m : G → Finset J) (s : G → Bool) (U : Finset G) (root : Bool)
    (hu : root = true → ∀ i ∈ U, (s i = false → (A ∆ m i).card ≤ k) ∧
      (s i = true → (m i).card ≤ k)) :
    let X := sideRel k d (insert j D) m s
    let Y := sideRel k d D m s
    let p := P c d D
    let π := dropRow (Fr J I) c
    let q := fun x : Finset J => π (p (x.erase j))
    let B := sideSpace c d D A root
    let v := fun i => put (s i) (p (m i))
    let w := fun i => put (s i) (q (m i))
    let bit := fun i : G => decide (j ∈ m i)
    (∀ W ⊆ U, face Y W → ¬ face X W →
      let T := space B v ↑W
      let L := space B v {x ∈ (↑W : Set G) | bit x = false}
      let M := Submodule.span (Fr J I) (w '' {x ∈ (↑W : Set G) | bit x = true})
      L = T → Set.InjOn (π.prodMap π) ↑T →
        finrank (Fr J I) T ≤ finrank (Fr J I) B + finrank (Fr J I) M → False) →
    hcompOn X Y U (2^(k+1) - (if root then 2 else 0)) := by
  intro X Y p π q B v w bit hrigid
  obtain ⟨haa,hdim,hap,hpa,hy,hπ,_⟩ := two_repr c hI d D ha m s U root hu
  let C := cross (derivative (Fr J I) c)
  refine comparison (2^(k+1) - (if root then 2 else 0)) X Y (fun _ _ => side_sym) (fun _ _ => side_sym)
    (cross (pair (Fr J I) I)) (cross_nd (pair_nondegenerate _ _)) B v haa hdim.le
    U hap hpa hy bit ?_ (π.prodMap π) C w hπ ?_ ?_ hrigid
  · intro i _ l _ h he
    rcases h with h|h
    · exact .inl h
    · exact .inr (same_bit h (by simpa [bit] using he))
  · intro y hy' hb z hz
    have hjy : j ∈ m y := of_decide_eq_true hb
    refine seed_test root (p ∅) (p A) ((C.flip (w y)).comp (π.prodMap π)) ?_ ?_ z hz
    · intro hr
      change cross (derivative (Fr J I) c) (π.prodMap π (put false (p ∅)))
        (put (s y) (q (m y))) = 0
      rw [prodMap_put,cross_put]
      cases he : s y with
      | false => simp
      | true =>
        rw [if_neg (by decide)]
        exact before_active c hI d D (notMem_empty _) hjy
          (by simpa [Finset.symmDiff_def] using (hu hr y hy').2 he)
    · intro hr
      change cross (derivative (Fr J I) c) (π.prodMap π (put true (p A)))
        (put (s y) (q (m y))) = 0
      rw [prodMap_put,cross_put]
      cases he : s y with
      | false =>
        rw [if_neg (by decide)]
        exact before_active c hI d D hj hjy ((hu hr y hy').1 he)
      | true => simp
  · intro x _ hx y _ hy' h
    change (s x = s y ∨ localRel k d (insert j D) (m x) (m y)) ↔
      cross (derivative (Fr J I) c) (π.prodMap π (put (s x) (p (m x))))
        (put (s y) (q (m y))) = 0
    rw [prodMap_put,cross_put]
    by_cases he : s x = s y
    · simp [he]
    · rw [if_neg he,or_iff_right he]
      exact edge_step c hI d D (of_decide_eq_false hx) (of_decide_eq_true hy')
        (Or.resolve_left h he)

end RipsThreshold
end
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module RipsDouble
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

lemma side_rank_two (c : I) (hI : 2 ≤ Fintype.card I) (d : J) (D : Finset J)
    {x y : Finset J} (hne : x ≠ y)
    {T : Submodule (Fr J I) (V (Fr J I) I)}
    (hx : P c d D x ∈ T) (hy : P c d D y ∈ T) :
    2 ≤ finrank (Fr J I) T := by
  let f := LinearMap.proj (R := Fr J I) (φ := fun _ : Finset I => Fr J I) (∅ : Finset I)
  have hsub : Submodule.span (Fr J I) {P c d D x, P c d D y} ≤ T := by
    apply Submodule.span_le.mpr
    rintro z hz
    rcases Set.mem_insert_iff.mp hz with he|he
    · rw [he]; exact hx
    · rw [Set.mem_singleton_iff.mp he]; exact hy
  have hr := rank_pair (P c d D x) (P c d D y) f
    (by simp [f,P]) (by simp [f,P]) ((word_inj c hI d D).ne hne)
  exact hr.ge.trans (Submodule.finrank_mono hsub)

lemma side_ne_bot (c : I) (d : J) (D : Finset J)
    {x : Finset J} {T : Submodule (Fr J I) (V (Fr J I) I)}
    (hx : P c d D x ∈ T) : T ≠ ⊥ := by
  intro h
  rw [h, Submodule.mem_bot] at hx
  have he := congrFun hx ∅
  simp [P] at he

lemma side_translation (c : I) (d : J) (D : Finset J)
    (j : J) (root : Bool) (X : Set (Finset J)) (a : Finset J) (ha : j ∉ a) :
    ∀ x ∈ sideSeed root (P c d D a) ∪ P c d D '' {z ∈ X | j ∉ z},
      ∀ i t, trans j i (x t) = x t := by
  rintro x (hx|⟨z,hz,rfl⟩)
  · have he : x = P c d D a := by
      cases root <;> simp [sideSeed] at hx
      exact hx
    rw [he]
    exact fun i => trans_word_off _ i ha
  · exact fun i => trans_word_off _ i hz.2

theorem two_rigid {k : ℕ} (hk : 1 ≤ k) (c : I) (hI : Fintype.card I = k+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = k) (hd : d ∈ A)
    (j : J) (hj : j ∉ A) (hjd : j ∉ D) (root : Bool) (X Y : Set (Finset J))
    (hneX : X.Nonempty) (hneY : Y.Nonempty)
    (hroot : root = true → (∀ x ∈ X, x ≠ ∅ ∧ (A ∆ x).card ≤ k) ∧
      (∀ y ∈ Y, y ≠ A ∧ y.card ≤ k))
    (hfree : root = false → ∀ e : Bool, ∃ y : Finset J,
      (∀ x ∈ X, decide (d ∈ x) = e → ((x ∆ y).erase d).card ≤ k) ∨
      (∀ x ∈ Y, decide (d ∈ x) = e → ((x ∆ y).erase d).card ≤ k)) :
    let p := P c d D
    let π := dropRow (Fr J I) c
    let q := fun w : Finset J => π (p (w.erase j))
    let S := sideSeed root (p ∅) ∪ p '' {x ∈ X | j ∉ x}
    let R := sideSeed root (p A) ∪ p '' {y ∈ Y | j ∉ y}
    let T := Submodule.span (Fr J I) S
    let L := Submodule.span (Fr J I) R
    let M := Submodule.span (Fr J I) (q '' {x ∈ X | j ∈ x})
    let N := Submodule.span (Fr J I) (q '' {y ∈ Y | j ∈ y})
    (∀ x ∈ X, p x ∈ T) → (∀ y ∈ Y, p y ∈ L) →
    Set.InjOn π ↑T → Set.InjOn π ↑L →
    finrank (Fr J I) T + finrank (Fr J I) L ≤
      (if root then 2 else 0) + (finrank (Fr J I) M + finrank (Fr J I) N) →
    (∀ x ∈ T, ∀ y ∈ L, pair (Fr J I) I x y = 0) → False := by
  intro p π q S R T L M N ht hl hit hil hdim horth
  obtain ⟨x,hx⟩ := hneX
  obtain ⟨y,hy⟩ := hneY
  have hs := side_translation c d D j root X ∅ (notMem_empty _)
  have hr := side_translation c d D j root Y A hj
  let W : Set (Finset J) := {w ∈ X | j ∈ w}
  let U : Set (Finset J) := {u ∈ Y | j ∈ u}
  have hw : ∀ w ∈ W, p w ∈ T := fun w h => ht w h.1
  have hu : ∀ u ∈ U, p u ∈ L := fun u h => hl u h.1
  by_cases h : root = true
  · obtain ⟨hX,hY⟩ := hroot h
    have ha0 : p ∅ ∈ T := by
      apply Submodule.subset_span
      exact Or.inl (by simp [sideSeed,h])
    have ha1 : p A ∈ L := by
      apply Submodule.subset_span
      exact Or.inl (by simp [sideSeed,h])
    have hc : 2 ≤ Fintype.card I := by omega
    have hT := side_rank_two c hc d D (hX x hx).1 (ht x hx) ha0
    have hL := side_rank_two c hc d D (hY y hy).1 (hl y hy) ha1
    rw [if_pos h, ← add_assoc] at hdim
    exact two_root c hI d D ha hd j hj hjd S R hs hr W U
      (fun w h => ⟨h.2,(hX w h.1).2⟩) (fun u h => ⟨h.2,(hY u h.1).2⟩)
      hw hu hit hil hT hL hdim ha0 ha1 horth
  · have hf : root = false := Bool.eq_false_iff.mpr h
    have hne : j ≠ d := fun he => hj (he.symm ▸ hd)
    have hT := side_ne_bot c d D (ht x hx)
    have hL := side_ne_bot c d D (hl y hy)
    rw [if_neg h,zero_add] at hdim
    obtain ⟨hz,hM,hN,heq⟩ := two_free c d j D hne hjd S R W U hs hr
      (fun _ hm => hm.2) (fun _ hm => hm.2) hw hu hit hil hT hL hdim horth
    obtain ⟨v,hv|hv⟩ := hfree hf (decide (d ∈ x))
    · have hdist (z : Finset J) (hZ : z ∈ X) : ((z ∆ v).erase d).card ≤ k :=
        hv z hZ (decide_eq_decide.mpr ((heq z y (ht z hZ) (hl y hy)).trans
          (heq x y (ht x hx) (hl y hy)).symm))
      refine peer_block hk c hI d j D hne X v hdist (fun z => (hz z).1) ?_
      have he : M = T.map π := hM
      simpa only [T,S,sideSeed,if_neg h,Set.empty_union] using he
    · have hdist (z : Finset J) (hZ : z ∈ Y) : ((z ∆ v).erase d).card ≤ k :=
        hv z hZ (decide_eq_decide.mpr (heq x z (ht x hx) (hl z hZ)).symm)
      refine peer_block hk c hI d j D hne Y v hdist (fun z => (hz z).2) ?_
      have he : N = L.map π := hN
      simpa only [L,R,sideSeed,if_neg h,Set.empty_union] using he

end RipsThreshold
end
end

section
open scoped Classical
noncomputable section
namespace RipsThreshold
open Finset Module
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

lemma side_rank_one (c : I) (d : J) (D : Finset J) {x : Finset J}
    {T : Submodule (Fr J I) (V (Fr J I) I)}
    (hx : P c d D x ∈ T) :
    1 ≤ finrank (Fr J I) T := by
  have h : ⊥ < T := bot_lt_iff_ne_bot.mpr (side_ne_bot c d D hx)
  have ht := Submodule.finrank_lt_finrank_of_lt h
  rw [finrank_bot] at ht
  exact ht

lemma active_entry (c : I) (d : J) (x : Finset J) :
    P c d ∅ x {c} = if d ∈ x then tag d c else 0 := by
  unfold P
  rw [word_singleton]
  by_cases hd : d ∈ x
  · rw [if_pos hd, sum_eq_single_of_mem d hd]
    · simp [coeff,allow]
    · intro j _ hj
      simp [coeff,allow,hj]
  · rw [if_neg hd]
    apply sum_eq_zero
    intro j hj
    have hne : j ≠ d := fun e => hd (e ▸ hj)
    simp [coeff,allow,hne]

theorem side_rank_three (c : I) (hI : 2 ≤ Fintype.card I) (d : J)
    {x y z : Finset J} (hx : d ∉ x) (hy : d ∈ y) (hz : d ∈ z) (hne : y ≠ z)
    {T : Submodule (Fr J I) (V (Fr J I) I)}
    (hxt : P c d ∅ x ∈ T) (hyt : P c d ∅ y ∈ T) (hzt : P c d ∅ z ∈ T) :
    3 ≤ finrank (Fr J I) T := by
  let a := LinearMap.proj (R := Fr J I) (φ := fun _ : Finset I => Fr J I) ({c} : Finset I)
  let b := LinearMap.proj (R := Fr J I) (φ := fun _ : Finset I => Fr J I) (∅ : Finset I)
  let f := a - tag d c • b
  have he (w : Finset J) : f (P c d ∅ w) =
      (if d ∈ w then tag d c else 0) - tag d c := by
    change P c d ∅ w {c} - tag d c * P c d ∅ w ∅ = _
    rw [active_entry, show P c d ∅ w ∅ = 1 from word_const _ _, mul_one]
  let U := T ⊓ LinearMap.ker f
  have hne0 : f (P c d ∅ x) ≠ 0 := by
    rw [he,if_neg hx,zero_sub]
    exact neg_ne_zero.mpr (tag_ne_zero d c)
  have hu : U < T := lt_of_le_not_ge inf_le_left (fun h => hne0 ((h hxt).2))
  have hyu : P c d ∅ y ∈ U := ⟨hyt,LinearMap.mem_ker.mpr (by rw [he,if_pos hy,sub_self])⟩
  have hzu : P c d ∅ z ∈ U := ⟨hzt,LinearMap.mem_ker.mpr (by rw [he,if_pos hz,sub_self])⟩
  have h2 := side_rank_two c hI d ∅ hne hyu hzu
  have h3 := Submodule.finrank_lt_finrank_of_lt hu
  omega

end RipsThreshold
end
end

section
open scoped Classical
noncomputable section
namespace RipsThreshold
open Finset Module RipsDouble RipsCompare RipsBudget
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]

def costs (k : ℕ) (d : J) (D : Finset J) (L : Set (Finset J)) (b : ℕ) : Prop :=
  ∀ (c : Fin (k+1)), b ≤ finrank (Fr J (Fin (k+1)))
    (Submodule.span (Fr J (Fin (k+1))) (P c d D '' L))

lemma cost_zero (k : ℕ) (d : J) (D : Finset J) : costs k d D ∅ 0 :=
  fun _ => Nat.zero_le _

lemma cost_one (k : ℕ) (d : J) (D x : Finset J) : costs k d D {x} 1 := by
  intro c
  apply side_rank_one c d D (x := x)
  exact Submodule.subset_span ⟨x,by simp,rfl⟩

lemma cost_two {k : ℕ} (hk : 1 ≤ k) (d : J) (D : Finset J) {x y : Finset J}
    (hne : x ≠ y) : costs k d D {x,y} 2 := by
  intro c
  refine side_rank_two c (by rw [Fintype.card_fin]; omega) d D hne ?_ ?_
  · exact Submodule.subset_span ⟨x,by simp,rfl⟩
  · exact Submodule.subset_span ⟨y,by simp,rfl⟩

lemma cost_three {k : ℕ} (hk : 1 ≤ k) {d : J} {x y z : Finset J}
    (hx : d ∉ x) (hy : d ∈ y) (hz : d ∈ z) (hne : y ≠ z) :
    costs k d ∅ {x,y,z} 3 := by
  intro c
  refine side_rank_three c (by rw [Fintype.card_fin]; omega) d hx hy hz hne ?_ ?_ ?_
  · exact Submodule.subset_span ⟨x,by simp,rfl⟩
  · exact Submodule.subset_span ⟨y,by simp,rfl⟩
  · exact Submodule.subset_span ⟨z,by simp,rfl⟩

private lemma cost_test {E F : Type*} [Field F] [AddCommGroup E] [Module F E]
    (L R : Set (Finset J)) (p : Finset J → E) (f : Module.Dual F (E × E))
    (hl : ∀ x ∈ L, f (put false (p x)) = 0) (hr : ∀ y ∈ R, f (put true (p y)) = 0) :
    ∀ z ∈ (Submodule.span F (p '' L)).prod (Submodule.span F (p '' R)), f z = 0 := by
  rw [← LinearMap.span_inl_union_inr]
  suffices h : Submodule.span F (LinearMap.inl F E E '' (p '' L) ∪
      LinearMap.inr F E E '' (p '' R)) ≤ LinearMap.ker f from fun _ hz => h hz
  apply Submodule.span_le.mpr
  rintro _ (⟨_,⟨x,hx,rfl⟩,rfl⟩|⟨_,⟨y,hy,rfl⟩,rfl⟩)
  · exact hl x hx
  · exact hr y hy

set_option maxHeartbeats 1400000 in
theorem side_cap {k : ℕ} {d : J} {D : Finset J} {m : G → Finset J} {s : G → Bool}
    {U : Finset G} {L R : Set (Finset J)} {a b : ℕ}
    (hl : costs k d D L a) (hr : costs k d D R b)
    (hlr : ∀ x ∈ L, ∀ y ∈ R, localRel k d D x y)
    (hu : ∀ i ∈ U, (s i = false → ∀ y ∈ R, localRel k d D (m i) y) ∧
      (s i = true → ∀ x ∈ L, localRel k d D x (m i))) :
    cap (sideRel k d D m s) U (2^(k+1)-(a+b)) := by
  let c : Fin (k+1) := 0
  let p := P c d D
  let B := (Submodule.span (Fr J (Fin (k+1))) (p '' L)).prod
    (Submodule.span (Fr J (Fin (k+1))) (p '' R))
  let C := cross (pair (Fr J (Fin (k+1))) (Fin (k+1)))
  let v := fun i => put (s i) (p (m i))
  have close (t : Bool) (u : Finset J)
      (h : (t = false → ∀ y ∈ R, localRel k d D u y) ∧
        (t = true → ∀ x ∈ L, localRel k d D x u)) : put t (p u) ∈ C.orthogonal B := by
    intro z hz
    refine cost_test L R p (C.flip (put t (p u))) ?_ ?_ z hz
    · intro x hx
      change cross (pair (Fr J (Fin (k+1))) (Fin (k+1))) (put false (p x)) (put t (p u)) = 0
      rw [cross_put]
      cases t with
      | false => simp
      | true =>
        rw [if_neg (by decide)]
        exact (mask_pair c (Fintype.card_fin _) d D x u).mp (h.2 rfl x hx)
    · intro y hy
      change cross (pair (Fr J (Fin (k+1))) (Fin (k+1))) (put true (p y)) (put t (p u)) = 0
      rw [cross_put]
      cases t with
      | false =>
        rw [if_neg (by decide)]
        exact (mask_pair c (Fintype.card_fin _) d D y u).mp (local_sym (h.1 rfl y hy))
      | true => simp
  have haa : B ≤ C.orthogonal B := by
    intro y hy x hx
    refine cost_test L R p (C x) ?_ ?_ y hy
    · intro l h
      exact close false l ⟨fun _ => hlr l h,by simp⟩ x hx
    · intro r h
      exact close true r ⟨by simp,fun _ z hz => hlr z hz r h⟩ x hx
  have hap : ∀ i ∈ U, v i ∈ C.orthogonal B := fun i hi => close _ _ (hu i hi)
  have hpa : ∀ i ∈ U, ∀ z ∈ B, C (v i) z = 0 := by
    intro i hi z hz
    unfold C
    rw [RipsDouble.cross_apply,pair_symm,pair_symm (v i).2]
    exact (add_comm _ _).trans (hap i hi z hz)
  have hy : ∀ i ∈ U, ∀ l ∈ U, sideRel k d D m s i l ↔ C (v i) (v l) = 0 := by
    intro i _ l _
    unfold sideRel C v
    rw [cross_put,mask_pair c (Fintype.card_fin _) d D]
    by_cases he : s i = s l <;> simp [he,p]
  obtain ⟨n,hn,hcap⟩ := budget (sideRel k d D m s) (fun _ _ => side_sym)
    C (cross_nd (pair_nondegenerate _ _)) B v haa U hap hpa hy ∅ (empty_subset _)
    (fun i hi => (notMem_empty i hi).elim)
  have hc : cap (sideRel k d D m s) U n := by simpa using hcap
  have hB : a+b ≤ finrank (Fr J (Fin (k+1))) B := by
    unfold B
    rw [RipsDouble.rank_prod]
    exact Nat.add_le_add (hl c) (hr c)
  have hle := Submodule.finrank_mono
    (show B ≤ space B v (↑(∅ : Finset G) : Set G) from le_sup_left)
  have hcard : finrank (Fr J (Fin (k+1))) (V (Fr J (Fin (k+1))) (Fin (k+1))) = 2^(k+1) := by
    unfold V
    simp only [Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_univ,
      smul_eq_mul,mul_one,Fintype.card_finset,Fintype.card_fin]
  rw [Module.finrank_prod,hcard] at hn
  have hbound : n ≤ 2^(k+1)-(a+b) := by omega
  intro t x y hm hp hd hcross
  exact (hc t x y hm hp hd hcross).trans hbound

end RipsThreshold
end
end

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset Module RipsBudget RipsCompare RipsDouble
variable {I G J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype G] [LinearOrder G]

def rooted (k : ℕ) (A : Finset J) (m : G → Finset J) (s : G → Bool) (U : Finset G) :=
  ∀ i ∈ U, (s i = false → m i ≠ ∅ ∧ (A ∆ m i).card ≤ k) ∧
    (s i = true → m i ≠ A ∧ (m i).card ≤ k)

def blocked (k : ℕ) (d : J) (m : G → Finset J) (s : G → Bool) (U : Finset G) :=
  ∀ e : Bool, ∃ b : Bool, ∃ y : Finset J, ∀ i ∈ U, s i = b → decide (d ∈ m i) = e →
    ((m i ∆ y).erase d).card ≤ k

lemma slice_image (m : G → Finset J) (s : G → Bool) (W : Set G) (a : Bool)
    (P : Finset J → Prop) :
    m '' slice s {x ∈ W | P (m x)} a = {x ∈ m '' slice s W a | P x} := by
  ext x
  constructor
  · rintro ⟨i,⟨⟨hi,hp⟩,he⟩,rfl⟩
    exact ⟨⟨i,⟨hi,he⟩,rfl⟩,hp⟩
  · rintro ⟨⟨i,⟨hi,he⟩,rfl⟩,hp⟩
    exact ⟨i,⟨⟨hi,hp⟩,he⟩,rfl⟩

lemma both_sides {k : ℕ} {d j : J} {D : Finset J} {m : G → Finset J} {s : G → Bool}
    {W : Finset G} (hn : ¬ face (sideRel k d (insert j D) m s) W) (b : Bool) :
    (m '' slice s (↑W : Set G) b).Nonempty := by
  by_contra he
  have h (x : G) (hx : x ∈ W) : s x ≠ b := fun e => he ⟨_,x,⟨hx,e⟩,rfl⟩
  apply hn
  intro x hx y hy
  left
  have hx' := h x hx
  have hy' := h y hy
  cases b <;> simp_all only [Bool.not_eq_true, Bool.not_eq_false]

set_option maxHeartbeats 1600000 in
theorem two_compare {k : ℕ} (hk : 1 ≤ k) (c : I) (hI : Fintype.card I = k+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = k) (hd : d ∈ A)
    (j : J) (hj : j ∉ A) (hjd : j ∉ D)
    (m : G → Finset J) (s : G → Bool) (U : Finset G) (root : Bool)
    (hu : root = true → rooted k A m s U) (hf : root = false → blocked k d m s U) :
    hcompOn (sideRel k d (insert j D) m s) (sideRel k d D m s) U
      (2^(k+1) - (if root then 2 else 0)) := by
  have hu' : root = true → ∀ i ∈ U, (s i = false → (A ∆ m i).card ≤ k) ∧
      (s i = true → (m i).card ≤ k) :=
    fun h i hi => ⟨fun e => ((hu h i hi).1 e).2,fun e => ((hu h i hi).2 e).2⟩
  refine two_comp hk c hI d D ha hd j hj hjd m s U root hu' ?_
  let p := P c d D
  let π := dropRow (Fr J I) c
  let q := fun x : Finset J => π (p (x.erase j))
  let B := sideSpace c d D A root
  let v := fun i => put (s i) (p (m i))
  let w := fun i => put (s i) (q (m i))
  let bit := fun i : G => decide (j ∈ m i)
  intro W hs hw hn
  let T := space B v (↑W : Set G)
  let L := space B v {x ∈ (↑W : Set G) | bit x = false}
  let M := Submodule.span (Fr J I) (w '' {x ∈ (↑W : Set G) | bit x = true})
  change L = T → Set.InjOn (π.prodMap π) ↑T →
    finrank (Fr J I) T ≤ finrank (Fr J I) B + finrank (Fr J I) M → False
  intro he hi hdim
  let Z := fun b => m '' slice s (↑W : Set G) b
  let S := fun b a => sideSeed root (p a) ∪ p '' {x ∈ Z b | j ∉ x}
  let H := fun b a => Submodule.span (Fr J I) (S b a)
  let N := fun b => Submodule.span (Fr J I) (q '' {x ∈ Z b | j ∈ x})
  have hL : T = (H false ∅).prod (H true A) := by
    rw [← he]
    have hf' : {x ∈ (↑W : Set G) | bit x = false} = {x ∈ (↑W : Set G) | j ∉ m x} := by
      ext x; simp [bit]
    unfold L B sideSpace v
    rw [hf',space_put]
    have h (a : Bool) : (fun x => p (m x)) '' slice s {x ∈ (↑W : Set G) | j ∉ m x} a =
        p '' {x ∈ Z a | j ∉ x} := by
      unfold Z
      rw [← slice_image m s ↑W a (fun x => j ∉ x), Set.image_image]
    rw [h,h]
  have hM : M = (N false).prod (N true) := by
    have ht' : {x ∈ (↑W : Set G) | bit x = true} = {x ∈ (↑W : Set G) | j ∈ m x} := by
      ext x; simp [bit]
    unfold M w
    rw [ht',span_put]
    have h (a : Bool) : (fun x => q (m x)) '' slice s {x ∈ (↑W : Set G) | j ∈ m x} a =
        q '' {x ∈ Z a | j ∈ x} := by
      unfold Z
      rw [← slice_image m s ↑W a (fun x => j ∈ x), Set.image_image]
    rw [h,h]
  have hc (b : Bool) (x : Finset J) (hx : x ∈ Z b) :
      p x ∈ (if b then H true A else H false ∅) := by
    obtain ⟨i,⟨hi,he⟩,rfl⟩ := hx
    rw [← put_mem,← hL,← he]
    exact in_space B v hi
  obtain ⟨haa,_,hap,hpa,hy,_,hr⟩ := two_repr c hI d D ha m s U root hu'
  have hiso : T ≤ (cross (pair (Fr J I) I)).orthogonal T :=
    isotropic _ B v ↑W haa (fun i h => hap i (hs h)) (fun i h => hpa i (hs h))
      (fun i h l hl => (hy i (hs h) l (hs hl)).mp (hw i h l hl))
  rw [hL] at hi hiso
  rw [hL,hM,hr,RipsDouble.rank_prod,RipsDouble.rank_prod] at hdim
  obtain ⟨hi0,hi1⟩ := inj_prod π _ _ hi
  apply two_rigid hk c hI d D ha hd j hj hjd root (Z false) (Z true)
    (both_sides hn false) (both_sides hn true) _ _ (hc false) (hc true) hi0 hi1 hdim
  · intro x hx y hy'
    have h := hiso (show (0,y) ∈ (H false ∅).prod (H true A) from ⟨Submodule.zero_mem _,hy'⟩)
      (x,0) ⟨hx,Submodule.zero_mem _⟩
    simpa [RipsDouble.cross_apply] using h
  · intro h
    constructor
    · rintro _ ⟨i,⟨hi,he⟩,rfl⟩
      exact (hu h i (hs hi)).1 he
    · rintro _ ⟨i,⟨hi,he⟩,rfl⟩
      exact (hu h i (hs hi)).2 he
  · intro h e
    obtain ⟨b,y,hy'⟩ := hf h e
    refine ⟨y,?_⟩
    cases b
    · left
      rintro _ ⟨i,⟨hi,he⟩,rfl⟩
      exact hy' i (hs hi) he
    · right
      rintro _ ⟨i,⟨hi,he⟩,rfl⟩
      exact hy' i (hs hi) he

end RipsThreshold
end
end

open RipsThreshold RipsCompare in
open scoped Classical in
theorem rips_two_sided_comparison {I G J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    [Fintype G] [LinearOrder G]
    {k : ℕ} (hk : 1 ≤ k) (c : I) (hI : Fintype.card I = k+1)
    (d : J) (D : Finset J) {A : Finset J} (ha : A.card = k) (hd : d ∈ A)
    (j : J) (hj : j ∉ A) (hjd : j ∉ D)
    (m : G → Finset J) (s : G → Bool) (U : Finset G) (root : Bool)
    (hu : root = true → rooted k A m s U) (hf : root = false → blocked k d m s U) :
    hcompOn (sideRel k d (insert j D) m s) (sideRel k d D m s) U
      (2^(k+1) - (if root then 2 else 0)) := by
  exact RipsThreshold.two_compare hk c hI d D ha hd j hj hjd m s U root hu hf
