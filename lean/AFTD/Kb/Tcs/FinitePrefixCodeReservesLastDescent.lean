import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# finite_prefix_code_reserves_last_descent

Topic: combinatorics   Node: fd491d052207

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

A prefix-free code decoding every selected target from an earlier marked position, while leaving a second mark before the target, injects the targets into marked positions and reserves their last mark.
-/

namespace RecamanGapCode

def piece {α : Type*} (letter : ℕ → α) (d t : ℕ) : List α :=
  (List.range (t+1-d)).map (fun i => letter (d+i))

theorem piece_prefix {α : Type*} (letter : ℕ → α) (d s t : ℕ) (st : s≤ t) :
    piece letter d s <+: piece letter d t := by
  have len : (t+1-d)=(s+1-d)+((t+1-d)-(s+1-d)) := by omega
  unfold piece
  conv_rhs => rw [len,List.range_add,List.map_append]
  exact List.prefix_append _ _

theorem decoding {N : ℕ} {α : Type*} (letter : ℕ → α) (C : Set (List α))
    (prefixFree : ∀ x∈C, ∀ y∈C, x <+: y → x=y) (a b d : Fin N)
    (da : d< a) (db : d< b) (ca : piece letter d.val a.val∈C) (cb : piece letter d.val b.val∈C) : a=b := by
  have eq : piece letter d.val a.val = piece letter d.val b.val := by
    rcases le_total a b with ab|ba
    · exact prefixFree _ ca _ cb (piece_prefix _ _ _ _ ab)
    · exact (prefixFree _ cb _ ca (piece_prefix _ _ _ _ ba)).symm
  have lengths := congrArg List.length eq
  simp only [piece,List.length_map,List.length_range] at lengths
  change d.val< a.val at da
  change d.val< b.val at db
  exact Fin.ext (by omega)

end RecamanGapCode

theorem finite_prefix_code_reserves_last_descent {N : ℕ} {α : Type*} (letter : ℕ → α)
    (C : Set (List α)) (T F : Finset (Fin N))
    (prefixFree : ∀ x∈C, ∀ y∈C, x <+: y → x=y)
    (cover : ∀ t∈T, ∃ d∈F, ∃ e∈F, d< e ∧ e< t ∧ RecamanGapCode.piece letter d.val t.val∈C) :
    T.card ≤ F.card ∧ (T.Nonempty → T.card < F.card) := by
  classical
  choose pick h using fun t : {t // t∈T} => cover t.val t.property
  let f : Fin N → Fin N := fun t => if ht : t∈T then pick ⟨t,ht⟩ else t
  have spec (t : Fin N) (ht : t∈T) :
      f t∈F ∧ ∃ e∈F, f t< e ∧ e< t ∧ RecamanGapCode.piece letter (f t).val t.val∈C := by
    simpa only [f,dif_pos ht] using h ⟨t,ht⟩
  have inj : Set.InjOn f (T : Set (Fin N)) := by
    intro a ha b hb eq
    obtain ⟨_,e,_,ae,ea,ca⟩ := spec a ha
    obtain ⟨_,g,_,bg,gb,cb⟩ := spec b hb
    rw [←eq] at bg cb
    exact RecamanGapCode.decoding letter C prefixFree a b (f a) (ae.trans ea) (bg.trans gb) ca cb
  let I := T.image f
  have sub : I⊆F := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
    exact (spec t ht).1
  have size : I.card=T.card := Finset.card_image_of_injOn inj
  refine ⟨size ▸ Finset.card_le_card sub,?_⟩
  intro ne
  obtain ⟨t,ht⟩ := ne
  have non : F.Nonempty := ⟨_,(spec t ht).1⟩
  have missing : F.max' non ∉ I := by
    intro hm
    obtain ⟨a,ha,ai⟩ := Finset.mem_image.mp hm
    obtain ⟨_,e,he,ae,_,_⟩ := spec a ha
    rw [ai] at ae
    exact (not_lt_of_ge (Finset.le_max' F e he)) ae
  have proper : I⊂F := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => missing (eq ▸ Finset.max'_mem F non)⟩
  rw [←size]
  exact Finset.card_lt_card proper
