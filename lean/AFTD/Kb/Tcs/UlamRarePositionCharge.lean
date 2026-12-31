import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_rare_position_charge

Topic: combinatorics   Node: c88e6a00ee74

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 in arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to lower it. Helper for ulam_polynomial_anticode. The auxiliary selection lemma counts close positions at frequency 1/(1024d). This adapts the projection accounting of OP2807.Log.all_drops to charges for rare insertion positions.

For permutations a,b,c and arbitrary sets Q and H attached to each permutation, write R=Q∪H, Jᵢⱼ for the complement of Rᵢ∪Rⱼ, and Cᵢⱼ for |Hᵢ|+|Hⱼ|+|Qᵢ∪Qⱼ| plus the restricted distance on Jᵢⱼ. If W⊆Jₐᵦ realizes the restricted distance of a,b, they agree on Jₐᵦ outside W, and Hc misses W, then Cₐᵦ+|Qc|+2|Hc| plus twice the distance of a,c on Jₐᵦ outside W∪Rc is at most Cₐ𝚌+Cᵦ𝚌.
-/

namespace UBound
open Finset
variable {n : ℕ}

def Compatible (Q H : Word n → Pool n) (d : ℕ) (a b : Word n) : Prop :=
  Disjoint (H a) (H b) ∧
    ∀ x ∈ (Q a ∪ H a) ∪ (Q b ∪ H b), d < Nat.dist (pos a x) (pos b x)

private lemma pop_incidence {α β : Type*} (F : Finset α) (T : Finset β)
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

private lemma pop_union {α β : Type*} [DecidableEq β] (X : Finset α)
    (U : α → Finset β) (N M : ℕ) (hu : ∀ x ∈ X, N * (U x).card ≤ M) :
    N * (X.biUnion U).card ≤ X.card * M := by
  calc
    _ ≤ N * ∑ x ∈ X, (U x).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ x ∈ X, N * (U x).card := mul_sum _ _ _
    _ ≤ ∑ _x ∈ X, M := sum_le_sum hu
    _ = _ := by simp

private lemma pop_scale {a b m N t : ℕ} (hm : 0 < m)
    (h : N * a ≤ m * b) (ht : t * m ≤ N) : t * a ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m * (t * a) = t * m * a := by ring
    _ ≤ N * a := Nat.mul_le_mul_right a ht
    _ ≤ m * b := h

private lemma pop_prune {α : Type*} [DecidableEq α] (F : Finset α) (E : α → Finset α)
    (hf : F.Nonempty) (he : ∀ a ∈ F, 64 * (E a).card ≤ F.card) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ G.card + F.card / 8 ∧
      ∀ a ∈ G, 8 * (F.filter fun b => a ∈ E b).card ≤ F.card := by
  let B := F.filter fun a => F.card < 8 * (F.filter fun b => a ∈ E b).card
  have c : 64 * B.card ≤ 8 * F.card := by
    apply pop_incidence F B (fun b a => a ∈ E b) 64 F.card 8 hf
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

private lemma pop_avoid {α : Type*} [DecidableEq α]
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

private def popNear (F : Fam n) (d : ℕ) (a : Word n) (x : Fin n) : Fam n :=
  F.filter fun b => Nat.dist (pos a x) (pos b x) ≤ d

private def popRare (F : Fam n) (d : ℕ) (a : Word n) : Pool n :=
  univ.filter fun x => 1024*d * (popNear F d a x).card < F.card

private lemma pop_bands {d : ℕ} (F : Fam n) (hf : F.Nonempty) (hd : 0 < d) :
    ∃ options : Fin n → Finset ℕ,
      (∀ x, (options x).card ≤ 4096*d^2) ∧
      ∀ a : Word n, ∀ x ∉ popRare F d a, pos a x ∈ options x := by
  let N := 1024*d
  let choices (x : Fin n) := (range n).filter fun i =>
    F.card ≤ N * (F.filter fun a => Nat.dist i (pos a x) ≤ d).card
  refine ⟨choices, ?_, ?_⟩
  · intro x
    have h : 1 * (choices x).card ≤ N*(2*d+1) := by
      apply pop_incidence F (choices x) (fun a i => Nat.dist i (pos a x) ≤ d) 1 (2*d+1) N hf
      · intro a _
        rw [one_mul]
        refine (card_le_card (t := Icc (pos a x - d) (pos a x + d)) ?_).trans ?_
        · intro i hi
          have hh := (mem_filter.mp hi).2
          change Nat.dist i (pos a x) ≤ d at hh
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

private lemma pop_coeff {d : ℕ} (hd : 0 < d) :
    64*d ≤ 1024*d ∧ 8*(2*d + d + d) ≤ 1024*d := by
  omega

private lemma pop_few {d : ℕ} (F : Fam n) (hd : 0 < d) (hf : F.Nonempty)
    (anti : Anti F d) (a : Word n) (ha : a ∈ F) : (popRare F d a).card ≤ d := by
  classical
  by_contra! h
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq (show d+1 ≤ (popRare F d a).card from h)
  have hl : 1024*d * (X.biUnion (popNear F d a)).card ≤ X.card * F.card :=
    pop_union X _ _ _ (fun x hx => (mem_filter.mp (hX hx)).2.le)
  have hm := (pop_coeff hd).1
  have he : ¬ F ⊆ X.biUnion (popNear F d a) := by
    intro sub
    have h₁ := Nat.mul_le_mul_left (1024*d) (card_le_card sub)
    have h₂ := Nat.le_of_mul_le_mul_right (h₁.trans hl) (card_pos.mpr hf)
    omega
  obtain ⟨b,hb,miss⟩ := not_subset.mp he
  obtain ⟨U,_,hu,hs⟩ := deletion a b univ
  have hU : U.card ≤ d := hu.le.trans (dist_of_lcs (anti a ha b hb))
  have hV : (univ \ (univ \ U)).card ≤ d := by simpa using hU
  have sub : X ⊆ U := by
    intro x hx
    by_contra hn
    have ht := forced hs hV (mem_sdiff.mpr ⟨mem_univ x,hn⟩)
    exact miss (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hb,ht⟩⟩)
  have := card_le_card sub
  omega

private lemma pop_select {d : ℕ} (F : Fam n) (hd : 0 < d) (hf : F.Nonempty)
    (Q H : Word n → Pool n)
    (hR : ∀ a, Q a ∪ H a = popRare F d a)
    (hr : ∀ a ∈ F, (popRare F d a).card ≤ d)
    (ht : ∀ x, 1024*d * (F.filter fun a => x ∈ H a).card ≤ F.card) :
    ∃ G ⊆ F, G.Nonempty ∧
      (∀ a ∈ G, ∀ b ∈ G, ∀ W : Pool n, W.card ≤ 2*d →
        ∃ L ⊆ G, F.card ≤ 4*L.card ∧
          ∀ c ∈ L, Disjoint (H c) W ∧ Compatible Q H d a c ∧ Compatible Q H d b c) := by
  classical
  let E (a : Word n) := (popRare F d a).biUnion (popNear F d a)
  let D (a : Word n) := F.filter fun b => a ∈ E b
  have he : ∀ a ∈ F, 64 * (E a).card ≤ F.card := by
    intro a ha
    refine pop_scale hd ?_ (pop_coeff hd).1
    refine le_trans ?_ (Nat.mul_le_mul_right F.card (hr a ha))
    exact pop_union _ _ _ _ fun x hx => (mem_filter.mp hx).2.le
  obtain ⟨G,sub,hg,hsize,hin⟩ := pop_prune F E hf he
  refine ⟨G,sub,hg,?_⟩
  intro a ha b hb W hw
  let X := W ∪ H a ∪ H b
  let V := X.biUnion fun x => F.filter fun c => x ∈ H c
  have hc (z : Word n) (hz : z ∈ G) : (H z).card ≤ d := by
    refine (card_le_card (subset_union_right (s₁ := Q z) (s₂ := H z))).trans ?_
    rw [hR]
    exact hr z (sub hz)
  have hx : X.card ≤ 2*d + d + d := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (hc b hb))
    exact (card_union_le _ _).trans (Nat.add_le_add hw (hc a ha))
  have hv : 8 * V.card ≤ F.card := by
    refine pop_scale (show 0 < 2*d + d + d by omega) ?_ (pop_coeff hd).2
    refine le_trans ?_ (Nat.mul_le_mul_right F.card hx)
    exact pop_union X _ _ _ fun x _ => ht x
  have hE (z : Word n) (hz : z ∈ G) : 8 * (E z).card ≤ F.card := by
    have := he z (sub hz)
    omega
  obtain ⟨L,hL,hfL,avoid⟩ := pop_avoid F G (E a) (E b) (D a) (D b) V
    hsize (hE a ha) (hE b hb) (hin a ha) (hin b hb) hv
  refine ⟨L,hL,hfL,?_⟩
  intro c hcl
  have hcf := sub (hL hcl)
  obtain ⟨ha₁,hb₁,ha₂,hb₂,hcv⟩ := avoid c hcl
  have no (x : Fin n) (hx : x ∈ H c) (hxx : x ∈ X) : False :=
    hcv (mem_biUnion.mpr ⟨x,hxx,mem_filter.mpr ⟨hcf,hx⟩⟩)
  have comp (z : Word n) (hz : z ∈ F) (hs : H z ⊆ X)
      (h₁ : c ∉ E z) (h₂ : c ∉ D z) : Compatible Q H d z c := by
    refine ⟨disjoint_left.mpr (fun {x} hx hh => no x hh (hs hx)), ?_⟩
    rw [hR, hR]
    intro x hxc
    apply lt_of_not_ge
    intro near
    rcases mem_union.mp hxc with hx|hx
    · exact h₁ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hcf,near⟩⟩)
    have near' : Nat.dist (pos c x) (pos z x) ≤ d := by rw [Nat.dist_comm]; exact near
    exact h₂ (mem_filter.mpr ⟨hcf,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hz,near'⟩⟩⟩)
  refine ⟨disjoint_left.mpr (fun {x} hx hh => no x hx ?_), comp a (sub ha) ?_ ha₁ ha₂,
    comp b (sub hb) ?_ hb₁ hb₂⟩
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hh)))
  · intro x hx
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hx)))
  intro x hx
  exact mem_union.mpr (Or.inr hx)

lemma popular_thin {n d : ℕ} (F : Fam n) (hd : 0 < d) (hf : F.Nonempty) (anti : Anti F d) :
    ∃ Q H : Word n → Pool n, ∃ P : Pool n, ∃ options : Fin n → Finset ℕ, ∃ G : Fam n,
      P.card ≤ 1024*d^2 ∧
      (∀ a ∈ G, Q a ⊆ P ∧ Disjoint (H a) P ∧ (Q a ∪ H a).card ≤ d) ∧
      (∀ x, (options x).card ≤ 4096*d^2) ∧
      (∀ a ∈ G, ∀ x ∉ (Q a ∪ H a), pos a x ∈ options x) ∧
      G ⊆ F ∧ G.Nonempty ∧
      (∀ x, 1024*d * (F.filter fun a => x ∈ H a).card ≤ F.card) ∧
      (∀ a ∈ G, ∀ b ∈ G, ∀ W : Pool n, W.card ≤ 2*d →
        ∃ L ⊆ G, F.card ≤ 4*L.card ∧
          ∀ c ∈ L, Disjoint (H c) W ∧ Compatible Q H d a c ∧ Compatible Q H d b c) := by
  let N := 1024*d
  let R := popRare F d
  let P : Pool n := univ.filter fun x => F.card ≤ N * (F.filter fun a => x ∈ R a).card
  let Q := fun a => R a ∩ P
  let H := fun a => R a \ P
  have hr : ∀ a ∈ F, (R a).card ≤ d := pop_few F hd hf anti
  have hp : P.card ≤ 1024*d^2 := by
    have hc : 1 * P.card ≤ N*d := by
      apply pop_incidence F P (fun a x => x ∈ R a) 1 d N hf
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
  have ht (x : Fin n) : N * (F.filter fun a => x ∈ H a).card ≤ F.card := by
    by_cases hx : x ∈ P
    · have hem : (F.filter fun a => x ∈ H a) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro a ha
        exact (mem_sdiff.mp (mem_filter.mp ha).2).2 hx
      rw [hem, card_empty, mul_zero]
      exact Nat.zero_le _
    have hlt : N * (F.filter fun a => x ∈ R a).card < F.card :=
      lt_of_not_ge fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hlt.le
    intro a ha
    obtain ⟨haF,hxa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haF,(mem_sdiff.mp hxa).1⟩
  obtain ⟨G,hg,hg₀,hh⟩ := pop_select F hd hf Q H hu hr ht
  obtain ⟨options,hopt,hpos⟩ := pop_bands F hf hd
  refine ⟨Q,H,P,options,G,hp,?_,hopt,?_,hg,hg₀,ht,hh⟩
  · intro a ha
    rw [hu]
    refine ⟨inter_subset_right, disjoint_left.mpr ?_, hr a (hg ha)⟩
    intro x hx hp'
    exact (mem_sdiff.mp hx).2 hp'
  intro a _ x hx
  rw [hu] at hx
  exact hpos a x hx

lemma popular2 {n d : ℕ} (F : Fam n) (hd : 0 < d) (hf : F.Nonempty) (anti : Anti F d) :
    ∃ Q H : Word n → Pool n, ∃ P : Pool n, ∃ options : Fin n → Finset ℕ, ∃ G : Fam n,
      P.card ≤ 1024*d^2 ∧
      (∀ a ∈ G, Q a ⊆ P ∧ Disjoint (H a) P ∧ (Q a ∪ H a).card ≤ d) ∧
      (∀ x, (options x).card ≤ 4096*d^2) ∧
      (∀ a ∈ G, ∀ x ∉ (Q a ∪ H a), pos a x ∈ options x) ∧
      G ⊆ F ∧ G.Nonempty ∧
      (∀ a ∈ G, ∀ b ∈ G, ∀ W : Pool n, W.card ≤ 2*d →
        ∃ L ⊆ G, F.card ≤ 4*L.card ∧
          ∀ c ∈ L, Disjoint (H c) W ∧ Compatible Q H d a c ∧ Compatible Q H d b c) := by
  obtain ⟨Q,H,P,opts,G,h₁,h₂,h₃,h₄,h₅,h₆,_,h₇⟩ := popular_thin F hd hf anti
  exact ⟨Q,H,P,opts,G,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end UBound

namespace UBound
open Finset
variable {n d : ℕ} {a b c : Word n} {Q H : Word n → Pool n} {P : Pool n}

def valid (Q H : Word n → Pool n) (P : Pool n) (d : ℕ) (a : Word n) : Prop :=
  Q a ⊆ P ∧ Disjoint (H a) P ∧ (Q a ∪ H a).card ≤ d

def rareSet (Q H : Word n → Pool n) (a : Word n) := Q a ∪ H a
def joint (Q H : Word n → Pool n) (a b : Word n) :=
  univ \ (rareSet Q H a ∪ rareSet Q H b)
noncomputable def cost (Q H : Word n → Pool n) (a b : Word n) :=
  (H a).card + (H b).card + (Q a ∪ Q b).card + dist a b (joint Q H a b)

lemma off_bound {R : Pool n} (h : dist a b univ ≤ d)
    (far : ∀ x ∈ R, d < Nat.dist (pos a x) (pos b x)) :
    R.card + dist a b (univ \ R) ≤ d := by
  obtain ⟨U,_,hu,he⟩ := deletion a b univ
  have small : (univ \ (univ \ U)).card ≤ d :=
    (card_le_card (by intro x hx; simp at hx; exact hx : univ \ (univ \ U) ⊆ U)).trans
      (hu.le.trans h)
  have sub : R ⊆ U := by
    intro x hx
    by_contra e
    exact (far x hx).not_ge (forced he small (mem_sdiff.mpr ⟨mem_univ _, e⟩))
  have le : dist a b (univ \ R) ≤ (U \ R).card :=
    dist_le (he.mono (by intro x hx; simp at hx ⊢; tauto))
  rw [card_sdiff_of_subset sub] at le
  have := card_le_card sub
  omega

lemma cost_le (ha : valid Q H P d a) (hb : valid Q H P d b)
    (h : dist a b univ ≤ d) (g : Compatible Q H d a b) : cost Q H a b ≤ d := by
  have e : (Q a ∪ H a) ∪ (Q b ∪ H b) = (H a ∪ H b) ∪ (Q a ∪ Q b) := by
    ac_rfl
  have f := off_bound h g.2
  have dis : Disjoint (H a ∪ H b) (Q a ∪ Q b) :=
    (disjoint_union_left.mpr ⟨ha.2.1,hb.2.1⟩).mono_right (union_subset ha.1 hb.1)
  unfold cost joint rareSet
  rw [e] at f ⊢
  rwa [card_union_of_disjoint dis,card_union_of_disjoint g.1] at f

lemma dist_trim (a b : Word n) (W R : Pool n) :
    dist a b W ≤ (W ∩ R).card + dist a b (W \ R) := by
  obtain ⟨U,_,hu,he⟩ := deletion a b (W \ R)
  rw [← hu]
  refine le_trans (dist_le (U := (W ∩ R) ∪ U) ?_) (card_union_le _ _)
  exact he.mono (by intro x hx; simp at hx ⊢; tauto)

private lemma add_parts (Q H : Word n → Pool n) (a b c : Word n) (W : Pool n)
    (sub : W ⊆ joint Q H a b) :
    dist a c ((joint Q H a b \ W) \ rareSet Q H c) + dist a c (W \ rareSet Q H c) ≤
      dist a c (joint Q H a c) := by
  have e : Disjoint ((joint Q H a b \ W) \ rareSet Q H c) (W \ rareSet Q H c) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp hy).1
  refine (dist_add a c e).trans (dist_mono _ _ (union_subset ?_ ?_))
  · intro x hx
    simp [joint] at hx ⊢
    tauto
  · intro x hx
    have ht := sub (mem_sdiff.mp hx).1
    simp [joint] at ht hx ⊢
    tauto

end UBound

namespace UBound
open Finset
variable {n : ℕ} {a b c : Word n} {Q H : Word n → Pool n} {P : Pool n}

private lemma extras (A B C I : Pool n) (h : I ⊆ C \ (A ∪ B)) :
    (A ∪ B).card + C.card + I.card ≤ (A ∪ C).card + (B ∪ C).card := by
  have e := card_union_add_card_inter (A ∪ C) (B ∪ C)
  have ec : C ⊆ (A ∪ C) ∩ (B ∪ C) :=
    subset_inter subset_union_right subset_union_right
  have ef : (A ∪ B) ∪ I ⊆ (A ∪ C) ∪ (B ∪ C) := by
    intro x hx
    have hh : x ∈ I → x ∈ C := fun h' => (mem_sdiff.mp (h h')).1
    simp at hx ⊢
    tauto
  have dis : Disjoint (A ∪ B) I := disjoint_left.mpr fun _ hx hi => (mem_sdiff.mp (h hi)).2 hx
  have hi := card_le_card ef
  rw [card_union_of_disjoint dis] at hi
  have := card_le_card ec
  omega

lemma dist_zero (h : Same a b P) : dist a b P = 0 := by
  have f : Same a b (P \ ∅) := by simpa using h
  exact Nat.eq_zero_of_le_zero (dist_le f)

lemma same_zero (h : dist a b P = 0) : Same a b P := by
  obtain ⟨U,_,hu,he⟩ := deletion a b P
  have e := card_eq_zero.mp (hu.trans h)
  simpa [e] using he

end UBound

open Finset UBound

theorem ulam_rare_position_charge {n : ℕ} {a b c : Word n} {Q H : Word n → Pool n}
    {W : Pool n} (sub : W ⊆ joint Q H a b)
    (realize : UBound.dist a b W = UBound.dist a b (joint Q H a b)) (matchAB : Same a b (joint Q H a b \ W))
    (miss : Disjoint (H c) W) :
    cost Q H a b + ((Q c).card + 2*(H c).card) +
      2*UBound.dist a c ((joint Q H a b \ W) \ rareSet Q H c) ≤ cost Q H a c + cost Q H b c := by
  have he : W ∩ rareSet Q H c ⊆ Q c \ (Q a ∪ Q b) := by
    intro x hx
    obtain ⟨hw,hr⟩ := mem_inter.mp hx
    have ht := sub hw
    have nh := disjoint_left.mp miss.symm hw
    simp [joint,rareSet] at hr ht ⊢
    tauto
  have e := extras _ _ _ _ he
  have ea := add_parts Q H a b c W sub
  have eb := add_parts Q H b a c W (by simpa [joint,union_comm] using sub)
  have jb : joint Q H b a = joint Q H a b := by unfold joint; rw [union_comm]
  rw [jb] at eb
  have trim := dist_trim a b W (rareSet Q H c)
  have tri := dist_triangle a c b (W \ rareSet Q H c)
  rw [dist_symm c b] at tri
  have side := dist_triangle a b c ((joint Q H a b \ W) \ rareSet Q H c)
  rw [dist_zero (matchAB.mono sdiff_subset)] at side
  unfold cost
  omega
