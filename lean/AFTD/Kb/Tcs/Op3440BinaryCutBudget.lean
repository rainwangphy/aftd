import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.Support

/-!
# op3440_binary_cut_budget

Topic: graphs   Node: bb4b1ff4d347

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Count cycle edges in a connected region outside a longest path by averaging cuts of a spanning forest.

Let P be a simple path longest for its ends. Let c bound all cycle lengths and be at most one plus the length of P. Give each of at least two marked vertices Y on P two binary words f and g with coordinates in a finite set E. In each coordinate both values occur somewhere among the words. For any ordered pair of distinct marks x,y and any choice of one of their two words at each, assume there is a simple path from x to y meeting P only at the ends of length at least two plus the number of coordinates in which the words differ. Then |E|+2|Y| ≤ c.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Fans.Strong.Paired
variable {V ι : Type*} [DecidableEq V] {G : SimpleGraph V} {u v x y : V}
  {P : G.Walk u v} {Y : Finset V} {c n : ℕ} {j : V → V}

def bit (a b : Bool) : ℕ := if a = b then 0 else 1

def cross (f g : ι → V → Bool) (E : Finset ι) (a b : V) :=
  ∑ e ∈ E, bit (f e a) (g e b)

lemma bit_count (hY : ∀ x ∈ Y, x ∈ P.support)
    (hj : ∀ x ∈ Y, j x ∈ Y ∧ ∀ y ∈ Y, span P x (j x) ≤ span P x y)
    (hne : ∀ x ∈ Y, x ≠ j x) (hin : Set.InjOn j ↑Y)
    (f g : V → Bool) (h : ∀ b, ∃ x ∈ Y, f x = b ∨ g x = b) :
    4 ≤ ∑ x ∈ Y, (bit (f x) (f (j x)) + bit (f x) (g (j x)) +
      bit (g x) (f (j x)) + bit (g x) (g (j x))) := by
  classical
  let L x := bit (f x) (f (j x)) + bit (f x) (g (j x)) +
    bit (g x) (f (j x)) + bit (g x) (g (j x))
  change 4 ≤ ∑ x ∈ Y, L x
  have he : Y.image j = Y := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun x hx => (hj x hx).1)) (card_image_of_injOn hin).ge
  by_cases hm : ∃ z ∈ Y, f z ≠ g z
  · obtain ⟨z,hz,hfg⟩ := hm
    obtain ⟨w,hw,hwz⟩ := mem_image.mp (show z ∈ Y.image j from by rw [he]; exact hz)
    subst z
    have four : ∀ a b c d : Bool, a ≠ b ∨ c ≠ d →
        bit a c + bit a d + bit b c + bit b d = 2 := by unfold bit; decide
    have eq1 : L w = 2 := four _ _ _ _ (.inr hfg)
    have eq2 : L (j w) = 2 := four _ _ _ _ (.inl hfg)
    have hsub : ({w,j w} : Finset V) ⊆ Y := by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact hw
      exact (mem_singleton.mp h).symm ▸ hz
    have hh := sum_le_sum_of_subset_of_nonneg (f := L) hsub (by intros; omega)
    rw [sum_pair (hne w hw),eq1,eq2] at hh
    exact hh
  push Not at hm
  let X := Y.filter fun z => f z = true
  have pick (b : Bool) : ∃ x ∈ Y, f x = b := by
    obtain ⟨x,hx,he'⟩ := h b
    exact ⟨x,hx,he'.elim id (fun h => (hm _ hx).trans h)⟩
  obtain ⟨x,hx,hfx⟩ := pick true
  obtain ⟨y,hy,hfy⟩ := pick false
  have hs : (X.image (fun _ => y)).card ≤ (switches Y X (fun _ => y) j).card :=
    switch_count hY (fun _ => y) j (filter_subset _ _) hj (fun _ _ => ⟨y,hy,.inl (by simp [X,hy,hfy])⟩)
  have hx' : X.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hfx⟩⟩
  obtain ⟨z,hz⟩ := card_pos.mp ((card_pos.mpr (hx'.image (fun _ => y))).trans_le hs)
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨hz,hfz⟩ := mem_filter.mp hz
  have hw : f (j z) ≠ true := by
    intro h
    exact hz'.resolve_right (fun h => h rfl) (mem_filter.mpr ⟨(hj _ hz).1,h⟩)
  apply le_trans _ (single_le_sum (f := L) (fun _ _ => Nat.zero_le _) hz)
  simp [L,← hm _ hz,← hm _ (hj z hz).1,hfz,bit,hw]

lemma wrap_bound (r : Long P)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ c)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (he : pos P x < pos P y)
    (h : Jump P x y n) : pos P y + n + 2 ≤ pos P x + c := by
  obtain ⟨p,hp,hl,hh⟩ := h
  obtain ⟨l,q,t,ht⟩ := ordered r.1 hx hy he.le
  have h1 := r.1
  rw [ht] at h1 hh he ⊢
  have hq := h1.of_append_left.of_append_right
  have hd : q.support.tail.Disjoint p.reverse.support.tail := by
    intro v hv hw
    have h5 := List.mem_of_mem_tail hv
    have h6 := List.mem_of_mem_tail hw
    rw [support_reverse,List.mem_reverse] at h6
    rcases hh v h6 (support_subset_support_append_left _ _
      (support_subset_support_append_right _ _ h5)) with rfl|rfl
    · exact no_tail hq hv
    · exact no_tail hp.reverse hw
  have hc := hm _ _ (hq.isCycle_append hp.reverse hd (.inr (by rw [length_reverse]; omega)))
  rw [length_append,length_reverse] at hc
  have := pos_middle h1
  omega

lemma bill (r : Long P) (hcap : c ≤ P.length + 1)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ c)
    (hY : ∀ x ∈ Y, x ∈ P.support) (hcard : 2 ≤ Y.card)
    (hj : ∀ x ∈ Y, j x ∈ Y ∧ ∀ y ∈ Y, span P x (j x) ≤ span P x y)
    (hne : ∀ x ∈ Y, x ≠ j x) (f : V → V → ℕ)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Jump P x y (f x y)) :
    (∑ x ∈ Y, f x (j x)) + 2 * Y.card ≤ c := by
  obtain ⟨z,hz,hz'⟩ := exists_max_image Y (pos P) (card_pos.mp (by omega))
  have hle (x) (hx : x ∈ Y) :
      f x (j x) + 2 + (if x = z then P.length+1-c else 0) ≤ span P x (j x) := by
    have hy := (hj x hx).1
    have hJ := h x hx (j x) hy (hne x hx)
    split
    next he =>
      subst x
      have hlt : pos P (j z) < pos P z := (hz' _ hy).lt_of_ne (fun e => hne z hz (idx (hY _ hz) (hY _ hy) e.symm))
      have h1 := wrap_bound r hm (hY _ hy) (hY _ hz) hlt hJ.rev
      unfold span
      rw [if_neg hlt.not_gt]
      omega
    next =>
      rw [add_zero]
      exact span_jump r (fun x D h => (hm x D h).trans hcap)
        (hY x hx) (hY _ hy) (hne _ hx) hJ
  have s := (sum_le_sum hle).trans (span_count hY _ (fun x hx => (hj x hx).2))
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hz] at s
  rw [Nat.mul_comm 2]
  omega
end OP3440.Forest

open Finset OP3440.Forest OP3440.Fans in
theorem op3440_binary_cut_budget {V ι : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (P : G.Walk u v) (hp : P.IsPath)
    (hmax : ∀ Q : G.Walk u v, Q.IsPath → Q.length ≤ P.length)
    (c : ℕ) (hcap : c ≤ P.length + 1)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ c)
    (Y : Finset V) (hY : ∀ x ∈ Y, x ∈ P.support) (hcard : 2 ≤ Y.card)
    (E : Finset ι) (f g : ι → V → Bool)
    (h : ∀ e ∈ E, ∀ b, ∃ x ∈ Y, f e x = b ∨ g e x = b)
    (hJ : ∀ a, a = f ∨ a = g → ∀ b, b = f ∨ b = g →
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Jump P x y (OP3440.Forest.cross a b E x y)) :
    E.card + 2 * Y.card ≤ c := by
  classical
  obtain ⟨j,hj,hn,hi⟩ := OP3440.Fans.Strong.Paired.next_map hY hcard
  have bb (a) (ha : a = f ∨ a = g) (b) (hb : b = f ∨ b = g) :=
    bill ⟨hp,hmax⟩ hcap hm hY hcard hj hn (OP3440.Forest.cross a b E) (hJ a ha b hb)
  have h1 := bb f (.inl rfl) f (.inl rfl)
  have h2 := bb f (.inl rfl) g (.inr rfl)
  have h3 := bb g (.inr rfl) f (.inl rfl)
  have h4 := bb g (.inr rfl) g (.inr rfl)
  have hs := sum_le_sum (s := E) (fun e he => bit_count hY hj hn hi (f e) (g e) (h e he))
  rw [sum_const,smul_eq_mul,sum_comm] at hs
  simp only [sum_add_distrib] at hs
  unfold OP3440.Forest.cross at h1 h2 h3 h4
  omega
