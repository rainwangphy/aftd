import AFTD.Prelude
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.IsUnconditionalLattice

/-!
# unconditional_chain_parity

Topic: combinatorics   Node: a1607f5228f5

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Central symmetry as used after Question 7.2, with the full section also giving a bound on the ambient grading.

In every finite unconditional lattice, the number of k-element chains strictly between bottom and top is even for every positive integer k.
-/

open scoped Classical
open Finset
namespace CmCentral
variable {d : ℕ} {L : Type*} [Fintype L] [Lattice L] [BoundedOrder L] {s : Fin d → L ≃o L}

theorem trivial_section (h : is_unconditional_lattice s) :
    (⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x → x < ⊤ → ¬ ∀ i, s i x = x := by
  obtain ⟨r,hb,ht,hr⟩ := h.2.2.2 ∅
  simp only [card_empty, zero_add] at ht
  have b : lattice_involution_support s ⊥ ⊆ ∅ := by simp [Finset.subset_iff, lattice_involution_support_mem]
  have t : lattice_involution_support s ⊤ ⊆ ∅ := by simp [Finset.subset_iff, lattice_involution_support_mem]
  constructor
  · apply lt_of_le_of_ne bot_le
    intro eq
    rw [eq] at hb
    omega
  intro x hx hy fixed
  have e : lattice_involution_support s x ⊆ ∅ := by
    simp [Finset.subset_iff, lattice_involution_support_mem, fixed]
  have p := (hr _ _ b e hx).1
  have q := (hr _ _ e t hy).1
  omega

theorem gap [GradeOrder ℕ L] (h : is_unconditional_lattice s) :
    grade ℕ (⊥ : L) + d < grade ℕ (⊤ : L) := by
  obtain ⟨r,hb,ht,hr⟩ := h.2.2.2 univ
  rw [card_univ,Fintype.card_fin] at ht
  have aux (n : ℕ) (x : L) (bound : r x ≤ n) : grade ℕ (⊥ : L) + r x ≤ grade ℕ x := by
    induction n generalizing x with
    | zero =>
      rw [Nat.eq_zero_of_le_zero bound, add_zero]
      exact grade_mono bot_le
    | succ n ih =>
      rcases eq_or_ne x ⊥ with rfl | hx
      · simp [hb]
      have bx : ⊥ < x := bot_lt_iff_ne_bot.mpr hx
      obtain ⟨w,hw,maxw⟩ := exists_max_image (univ.filter fun a => a < x) r
        ⟨⊥,mem_filter.mpr ⟨mem_univ _,bx⟩⟩
      have wx := (mem_filter.mp hw).2
      obtain ⟨rw',mid⟩ := hr _ _ (subset_univ _) (subset_univ _) wx
      have step : r x ≤ r w + 1 := by
        by_contra! gap
        obtain ⟨v,_,wv,vx⟩ := mid gap
        exact (maxw v (mem_filter.mpr ⟨mem_univ _,vx⟩)).not_gt
          (hr _ _ (subset_univ _) (subset_univ _) wv).1
      have := ih w (by omega)
      have lt' : grade ℕ w < grade ℕ x := grade_strictMono wx
      omega
  have := aux (r ⊤) ⊤ le_rfl
  omega

theorem even_of_involution {α : Type*} [Fintype α] (f : α → α)
    (inv : Function.Involutive f) (free : ∀ x, f x ≠ x) : Even (Fintype.card α) := by
  have hz : ∑ _ : α, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => f a) (fun _ _ => by decide)
      (fun a _ _ => free a) (fun a _ => mem_univ _) (fun a _ => inv a)
  simpa [ZMod.natCast_eq_zero_iff_even] using hz

end CmCentral

theorem unconditional_chain_parity {d : ℕ} {L : Type*} [Fintype L] [Lattice L] [BoundedOrder L]
    {s : Fin d → L ≃o L} (h : is_unconditional_lattice s) (k : ℕ) (pos : 0 < k) :
    Even (Fintype.card {S : Finset L // S.card = k ∧
      (∀ z ∈ S, ⊥ < z ∧ z < ⊤) ∧ IsChain (· ≤ ·) (S : Set L)}) := by
  let act (l : List (Fin d)) (x : L) := l.foldr (fun i y => s i y) x
  have comm (l : List (Fin d)) (j : Fin d) (x : L) : act l (s j x) = s j (act l x) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change s i (act l (s j x)) = s j (s i (act l x))
      rw [ih,h.2.1]
  have inv (l : List (Fin d)) : Function.Involutive (act l) := by
    induction l with
    | nil => intro x; rfl
    | cons i l ih =>
      intro x
      change s i (act l (s i (act l x))) = x
      rw [comm, h.1 i, ih x]
  have inc (l : List (Fin d)) : StrictMono (act l) := by
    induction l with
    | nil => exact strictMono_id
    | cons i l ih => exact (s i).strictMono.comp ih
  let l := (univ : Finset (Fin d)).toList
  let f := act l
  have fix (x : L) (bx : ⊥ < x) (xt : x < ⊤) : f x ≠ x := by
    intro eq
    have hf := (h.2.2.1 l (nodup_toList _) x).mp eq
    exact (CmCentral.trivial_section h).2 x bx xt fun j => hf j (by simp [l])
  let A := {S : Finset L // S.card = k ∧
    (∀ z ∈ S, ⊥ < z ∧ z < ⊤) ∧ IsChain (· ≤ ·) (S : Set L)}
  let F : A → A := fun S => ⟨S.val.image f, by
    refine ⟨(card_image_of_injective _ (inv l).injective).trans S.property.1,?_,?_⟩
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      have ap := S.property.2.1 _ ha
      exact ⟨bot_le.trans_lt (inc l ap.1),(inc l ap.2).trans_le le_top⟩
    · intro a ha b hb _
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      exact (S.property.2.2.total hu hv).imp (fun e => (inc l).monotone e) (fun e => (inc l).monotone e)⟩
  apply CmCentral.even_of_involution F
  · intro S
    apply Subtype.ext
    change (S.val.image f).image f = S.val
    rw [image_image, show f ∘ f = id from funext (inv l), image_id]
  · intro S eq
    obtain ⟨a,ha⟩ := card_pos.mp (S.property.1.symm ▸ pos : 0 < S.val.card)
    have ef : S.val.image f = S.val := congrArg Subtype.val eq
    have hav : f a ∈ S.val := ef ▸ mem_image_of_mem f ha
    apply fix a (S.property.2.1 a ha).1 (S.property.2.1 a ha).2
    have mono : Monotone f := (inc l).monotone
    have iff : f (f a) = a := inv l a
    rcases S.property.2.2.total ha hav with le | ge
    · exact le_antisymm ((mono le).trans_eq iff) le
    · exact le_antisymm ge (iff.symm.trans_le (mono ge))
