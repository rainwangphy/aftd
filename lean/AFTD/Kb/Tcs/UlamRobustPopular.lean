import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_robust_popular

Topic: combinatorics   Node: b4afb67b1b91

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Local sharpness via small supports, adapting the incidence selection in ulam_rare_position_charge to a dense relation on repeated rows. The projection stage of the informal argument in state/campaigns/ulam_anticode_conjecture/gapiter.md.

Let F be a nonempty finite index set of permutations on n labels. Repetitions are allowed. Suppose each row has Ulam distance greater than d from at most a 128th of the indices, with d positive. There is a nonempty subfamily with the rare-position decomposition of the polynomial bound, in which for any two indices and any set of at most 4d labels, at least one quarter of the original mass remains in common neighbors passing both displacement tests, whose light sets avoid those labels.
-/

namespace ULocal
open UBound Finset
variable {n : ℕ} {ι : Type} [DecidableEq ι]
def Dense (u : ι → Word n) (F : Finset ι) (d : ℕ) : Prop :=
  ∀ i ∈ F, 128*(F.filter fun j => d < UBound.dist (u i) (u j) univ).card ≤ F.card
def Cap (u : ι → Word n) (F : Finset ι) (M : ℕ) : Prop :=
  ∀ S ⊆ F, S.card ≤ M * (S.image u).card

private lemma dense_incidence {α β : Type*} (F : Finset α) (T : Finset β)
    (p : α → β → Prop) [∀ x y, Decidable (p x y)] (a b N : ℕ)
    (hf : F.Nonempty)
    (hup : ∀ x ∈ F, a * (T.filter fun y => p x y).card ≤ b)
    (hlo : ∀ y ∈ T, F.card ≤ N * (F.filter fun x => p x y).card) :
    a*T.card ≤ N*b := by
  have inc :
      (∑ y ∈ T, (F.filter fun x => p x y).card) =
      ∑ x ∈ F, (T.filter fun y => p x y).card := by
    simp only [card_filter]
    exact sum_comm
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hf)
  calc
    a*T.card*F.card = a * ∑ _y ∈ T, F.card := by simp [mul_assoc]
    _ ≤ a * ∑ y ∈ T, N * (F.filter fun x => p x y).card :=
      Nat.mul_le_mul_left _ (sum_le_sum hlo)
    _ = N * ∑ x ∈ F, a * (T.filter fun y => p x y).card := by
      rw [← mul_sum, ← mul_sum, inc, mul_left_comm]
    _ ≤ N * ∑ _x ∈ F, b := Nat.mul_le_mul_left _ (sum_le_sum hup)
    _ = N*b*F.card := by simp only [sum_const, smul_eq_mul]; ring

private lemma dense_union {α β : Type*} [DecidableEq β] (X : Finset α)
    (U : α → Finset β) (N M : ℕ) (hu : ∀ x ∈ X, N * (U x).card ≤ M) :
    N * (X.biUnion U).card ≤ X.card * M := by
  calc
    _ ≤ N * ∑ x ∈ X, (U x).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ x ∈ X, N * (U x).card := mul_sum _ _ _
    _ ≤ ∑ _x ∈ X, M := sum_le_sum hu
    _ = _ := by simp

private lemma dense_scale {a b m N t : ℕ} (hm : 0 < m)
    (h : N * a ≤ m * b) (ht : t * m ≤ N) : t * a ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m * (t * a) = t * m * a := by ring
    _ ≤ N * a := Nat.mul_le_mul_right a ht
    _ ≤ m * b := h

private lemma dense_prune {α : Type*} [DecidableEq α] (F : Finset α) (E : α → Finset α)
    (hf : F.Nonempty) (he : ∀ a ∈ F, 64 * (E a).card ≤ F.card) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ G.card + F.card / 8 ∧
      ∀ a ∈ G, 8 * (F.filter fun b => a ∈ E b).card ≤ F.card := by
  let B := F.filter fun a => F.card < 8 * (F.filter fun b => a ∈ E b).card
  have c : 64 * B.card ≤ 8 * F.card := by
    apply dense_incidence F B (fun b a => a ∈ E b) 64 F.card 8 hf
    · intro b hb
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (he b hb)
      intro x hx
      exact (mem_filter.mp hx).2
    intro a ha
    exact (mem_filter.mp ha).2.le
  have hc := card_sdiff_add_card_eq_card (show B ⊆ F from filter_subset _ _)
  have hp := card_pos.mpr hf
  refine ⟨F \ B, sdiff_subset, card_pos.mp (by omega), by omega, ?_⟩
  intro a ha
  obtain ⟨haF, hab⟩ := mem_sdiff.mp ha
  exact le_of_not_gt fun h => hab (mem_filter.mpr ⟨haF,h⟩)

private lemma dense_avoid {α : Type*} [DecidableEq α]
    (F G A B C D E : Finset α) (hg : F.card ≤ G.card + F.card / 8)
    (hA : 8*A.card ≤ F.card) (hB : 8*B.card ≤ F.card)
    (hC : 8*C.card ≤ F.card) (hD : 8*D.card ≤ F.card) (hE : 8*E.card ≤ F.card) :
    ∃ L ⊆ G, F.card ≤ 4*L.card ∧
      ∀ x ∈ L, x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ D ∧ x ∉ E := by
  refine ⟨G \ (A ∪ B ∪ C ∪ D ∪ E), sdiff_subset, ?_, ?_⟩
  · have h₀ := le_card_sdiff (A ∪ B ∪ C ∪ D ∪ E) G
    have h₁ := card_union_le A B
    have h₂ := card_union_le (A ∪ B) C
    have h₃ := card_union_le (A ∪ B ∪ C) D
    have h₄ := card_union_le (A ∪ B ∪ C ∪ D) E
    omega
  intro x hx
  simpa only [mem_union, not_or, and_assoc] using (mem_sdiff.mp hx).2


variable (u : ι → Word n)
private def notice (F : Finset ι) (d : ℕ) (a : Word n) (x : Fin n) : Finset ι :=
  F.filter fun b => Nat.dist (pos a x) (pos (u b) x) ≤ d

private def unusual (F : Finset ι) (d : ℕ) (a : Word n) : Pool n :=
  univ.filter fun x => 1024*d * (notice u F d a x).card < F.card

omit [DecidableEq ι] in
private lemma dense_bands {d : ℕ} (F : Finset ι) (hf : F.Nonempty) (hd : 0 < d) :
    ∃ options : Fin n → Finset ℕ,
      (∀ x, (options x).card ≤ 4096*d^2) ∧
      ∀ a : Word n, ∀ x ∉ unusual u F d a, pos a x ∈ options x := by
  let N := 1024*d
  let choices (x : Fin n) := (range n).filter fun i =>
    F.card ≤ N * (F.filter fun a => Nat.dist i (pos (u a) x) ≤ d).card
  refine ⟨choices, ?_, ?_⟩
  · intro x
    have h : 1 * (choices x).card ≤ N*(2*d+1) := by
      apply dense_incidence F (choices x) (fun a i => Nat.dist i (pos (u a) x) ≤ d) 1 (2*d+1) N hf
      · intro a _
        rw [one_mul]
        refine (card_le_card (t := Icc (pos (u a) x - d) (pos (u a) x + d)) ?_).trans ?_
        · intro i hi
          have hh := (mem_filter.mp hi).2
          change Nat.dist i (pos (u a) x) ≤ d at hh
          unfold Nat.dist at hh
          exact mem_Icc.mpr (by omega)
        rw [Nat.card_Icc]
        omega
      intro i hi
      exact (mem_filter.mp hi).2
    rw [one_mul] at h
    calc
      _ ≤ N*(2*d+1) := h
      _ ≤ N*(4*d) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by dsimp [N]; ring
  intro a x hx
  refine mem_filter.mpr ⟨mem_range.mpr (a.symm x).isLt, ?_⟩
  exact le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)

private lemma dense_coeff {d : ℕ} (hd : 0 < d) :
    64*d ≤ 1024*d ∧ 8*(2*d + d + d) ≤ 1024*d := by
  omega

private lemma dense_few {d : ℕ} (F : Finset ι) (hd : 0 < d) (hf : F.Nonempty)
    (anti : Dense u F d) (a : ι) (ha : a ∈ F) : (unusual u F d (u a)).card ≤ d := by
  classical
  by_contra! h
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq (show d+1 ≤ (unusual u F d (u a)).card from h)
  have hl : 1024*d * (X.biUnion (notice u F d (u a))).card ≤ X.card * F.card :=
    dense_union X _ _ _ (fun x hx => (mem_filter.mp (hX hx)).2.le)
  let bad := F.filter fun b => d < UBound.dist (u a) (u b) univ
  have low : 128*bad.card ≤ F.card := anti a ha
  have vr : 1024 * (X.biUnion (notice u F d (u a))).card ≤ 2*F.card := by
    refine dense_scale hd (N := 1024*d) (hl.trans ?_) le_rfl
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : ¬ F ⊆ X.biUnion (notice u F d (u a)) ∪ bad := by
    intro sub
    have bd := (card_le_card sub).trans (card_union_le _ _)
    have := card_pos.mpr hf
    omega
  obtain ⟨b,hb,miss⟩ := not_subset.mp he
  have close : UBound.dist (u a) (u b) univ ≤ d :=
    le_of_not_gt fun h => miss (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
  obtain ⟨U,_,hu,hs⟩ := deletion (u a) (u b) univ
  have hU : U.card ≤ d := hu.le.trans close
  have hV : (univ \ (univ \ U)).card ≤ d := by simpa using hU
  have sub : X ⊆ U := by
    intro x hx
    by_contra hn
    have ht := forced hs hV (mem_sdiff.mpr ⟨mem_univ x,hn⟩)
    exact miss (mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hb,ht⟩⟩))
  have := card_le_card sub
  omega

private lemma dense_select {d : ℕ} (F : Finset ι) (hd : 0 < d) (hf : F.Nonempty)
    (anti : Dense u F d) (Q H : Word n → Pool n)
    (hR : ∀ a, Q a ∪ H a = unusual u F d a)
    (hr : ∀ a ∈ F, (unusual u F d (u a)).card ≤ d)
    (ht : ∀ x, 1024*d * (F.filter fun a => x ∈ H (u a)).card ≤ F.card) :
    ∃ G ⊆ F, G.Nonempty ∧
      (∀ a ∈ G, ∀ b ∈ G, ∀ W : Pool n, W.card ≤ 4*d →
        ∃ L ⊆ G, F.card ≤ 4*L.card ∧
          ∀ c ∈ L, Disjoint (H (u c)) W ∧ Compatible Q H d (u a) (u c) ∧
            Compatible Q H d (u b) (u c) ∧ UBound.dist (u a) (u c) univ ≤ d ∧
            UBound.dist (u b) (u c) univ ≤ d) := by
  classical
  let E (a : ι) := (unusual u F d (u a)).biUnion (notice u F d (u a))
  let D (a : ι) := F.filter fun b => a ∈ E b
  let N (a : ι) := E a ∪ (F.filter fun c => d < UBound.dist (u a) (u c) univ)
  have he : ∀ a ∈ F, 64 * (E a).card ≤ F.card := by
    intro a ha
    refine dense_scale hd ?_ (dense_coeff hd).1
    refine le_trans ?_ (Nat.mul_le_mul_right F.card (hr a ha))
    exact dense_union _ _ _ _ fun x hx => (mem_filter.mp hx).2.le
  obtain ⟨G,sub,hg,hsize,hin⟩ := dense_prune F E hf he
  refine ⟨G,sub,hg,?_⟩
  intro a ha b hb W hw
  let X := W ∪ H (u a) ∪ H (u b)
  let V := X.biUnion fun x => F.filter fun c => x ∈ H (u c)
  have hc (z : ι) (hz : z ∈ G) : (H (u z)).card ≤ d := by
    refine (card_le_card (subset_union_right (s₁ := Q (u z)) (s₂ := H (u z)))).trans ?_
    rw [hR]
    exact hr z (sub hz)
  have hx : X.card ≤ 4*d + d + d := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (hc b hb))
    exact (card_union_le _ _).trans (Nat.add_le_add hw (hc a ha))
  have hv : 8 * V.card ≤ F.card := by
    refine dense_scale (show 0 < 4*d + d + d by omega) ?_ (show 8*(4*d + d + d) ≤ 1024*d by omega)
    refine le_trans ?_ (Nat.mul_le_mul_right F.card hx)
    exact dense_union X _ _ _ fun x _ => ht x
  have hE (z : ι) (hz : z ∈ G) : 8 * (N z).card ≤ F.card := by
    have eff := he z (sub hz)
    have h := anti z (sub hz)
    unfold N
    have := card_union_le (E z) (F.filter fun c => d < UBound.dist (u z) (u c) univ)
    omega
  obtain ⟨L,hL,hfL,avoid⟩ := dense_avoid F G (N a) (N b) (D a) (D b) V
    hsize (hE a ha) (hE b hb) (hin a ha) (hin b hb) hv
  refine ⟨L,hL,hfL,?_⟩
  intro c hcl
  have hcf := sub (hL hcl)
  obtain ⟨ha₁,hb₁,ha₂,hb₂,hcv⟩ := avoid c hcl
  have no (x : Fin n) (hx : x ∈ H (u c)) (hxx : x ∈ X) : False :=
    hcv (mem_biUnion.mpr ⟨x,hxx,mem_filter.mpr ⟨hcf,hx⟩⟩)
  have comp (z : ι) (hz : z ∈ F) (hs : H (u z) ⊆ X)
      (h₁ : c ∉ N z) (h₂ : c ∉ D z) : Compatible Q H d (u z) (u c) := by
    refine ⟨disjoint_left.mpr (fun {x} hx hh => no x hh (hs hx)), ?_⟩
    rw [hR, hR]
    intro x hxc
    apply lt_of_not_ge
    intro near
    rcases mem_union.mp hxc with hx|hx
    · exact h₁ (mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hcf,near⟩⟩))
    have near' : Nat.dist (pos (u c) x) (pos (u z) x) ≤ d := by rw [Nat.dist_comm]; exact near
    exact h₂ (mem_filter.mpr ⟨hcf,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hz,near'⟩⟩⟩)
  have near (z : ι) (miss : c ∉ N z) : UBound.dist (u z) (u c) univ ≤ d :=
    le_of_not_gt fun h => miss (mem_union_right _ (mem_filter.mpr ⟨hcf,h⟩))
  refine ⟨disjoint_left.mpr (fun {x} hx hh => no x hx ?_), comp a (sub ha) ?_ ha₁ ha₂,
    comp b (sub hb) ?_ hb₁ hb₂, near a ha₁, near b hb₁⟩
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hh)))
  · intro x hx
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hx)))
  intro x hx
  exact mem_union.mpr (Or.inr hx)


end ULocal
open ULocal UBound Finset

theorem ulam_robust_popular {n d : ℕ} {ι : Type} [DecidableEq ι] (u : ι → Word n)
    (F : Finset ι) (hd : 0 < d) (hf : F.Nonempty) (anti : Dense u F d) :
    ∃ Q H : Word n → Pool n, ∃ P : Pool n, ∃ options : Fin n → Finset ℕ, ∃ G : Finset ι,
      P.card ≤ 1024*d^2 ∧
      (∀ a ∈ G, Q (u a) ⊆ P ∧ Disjoint (H (u a)) P ∧ (Q (u a) ∪ H (u a)).card ≤ d) ∧
      (∀ x, (options x).card ≤ 4096*d^2) ∧
      (∀ a ∈ G, ∀ x ∉ (Q (u a) ∪ H (u a)), pos (u a) x ∈ options x) ∧
      G ⊆ F ∧ G.Nonempty ∧
      (∀ a ∈ G, ∀ b ∈ G, ∀ W : Pool n, W.card ≤ 4*d →
        ∃ L ⊆ G, F.card ≤ 4*L.card ∧
          ∀ c ∈ L, Disjoint (H (u c)) W ∧ Compatible Q H d (u a) (u c) ∧
            Compatible Q H d (u b) (u c) ∧ UBound.dist (u a) (u c) univ ≤ d ∧
            UBound.dist (u b) (u c) univ ≤ d) := by
  let N := 1024*d
  let R := unusual u F d
  let P : Pool n := univ.filter fun x => F.card ≤ N * (F.filter fun a => x ∈ R (u a)).card
  let Q := fun a => R a ∩ P
  let H := fun a => R a \ P
  have hr : ∀ a ∈ F, (R (u a)).card ≤ d := dense_few u F hd hf anti
  have hp : P.card ≤ 1024*d^2 := by
    have hc : 1 * P.card ≤ N*d := by
      apply dense_incidence F P (fun a x => x ∈ R (u a)) 1 d N hf
      · intro a ha
        rw [one_mul]
        exact (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (hr a ha)
      intro x hx
      exact (mem_filter.mp hx).2
    rw [one_mul, show N*d = 1024*d^2 by dsimp [N]; ring] at hc
    exact hc
  have hu (a : Word n) : Q a ∪ H a = R a := by
    ext x
    simp only [Q,H,mem_union,mem_inter,mem_sdiff]
    tauto
  have ht (x : Fin n) : N * (F.filter fun a => x ∈ H (u a)).card ≤ F.card := by
    by_cases hx : x ∈ P
    · have hem : (F.filter fun a => x ∈ H (u a)) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro a ha
        exact (mem_sdiff.mp (mem_filter.mp ha).2).2 hx
      rw [hem, card_empty, mul_zero]
      exact Nat.zero_le _
    have hlt : N * (F.filter fun a => x ∈ R (u a)).card < F.card :=
      lt_of_not_ge fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hlt.le
    intro a ha
    obtain ⟨haF,hxa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haF,(mem_sdiff.mp hxa).1⟩
  obtain ⟨G,hg,hg₀,hh⟩ := dense_select u F hd hf anti Q H hu hr ht
  obtain ⟨options,hopt,hpos⟩ := dense_bands u F hf hd
  refine ⟨Q,H,P,options,G,hp,?_,hopt,?_,hg,hg₀,hh⟩
  · intro a ha
    rw [hu]
    refine ⟨inter_subset_right, disjoint_left.mpr ?_, hr a (hg ha)⟩
    intro x hx hp'
    exact (mem_sdiff.mp hx).2 hp'
  intro a _ x hx
  rw [hu] at hx
  exact hpos (u a) x hx
