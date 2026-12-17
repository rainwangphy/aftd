import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.G

/-!
# op3440_component_signature_obstruction

Topic: graphs   Node: a4faa96cc649

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1. Campaign session 7, localizing the positive-rank component problem. Using the pinned layout to recover the circuit from a constant color on K.

Consider two cyclic orders on a finite set and a nonempty set K of their tracks. If K lies on no simple circuit, then either two tracks of K have different colors in every complementary Hamiltonian pair, or there are three tracks in K such that each one can be colored differently from the other two by a complementary Hamiltonian pair. Different pairs may witness the three separations.
-/

namespace OP3440.Sig
open Finset Cord Trace
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
def valid (s : Bool → V → V) (A : Bool × V → Bool) : Prop :=
  ∃ r q, (∀ d, q d ∈ stars s r) ∧ OP3440.Shade.pair (stars s) r q A
def split (D : (E → Bool) → Prop) (x y z : E) :=
  ∃ A, D A ∧ A x ≠ A y ∧ A y = A z

lemma two_or_three (D : (E → Bool) → Prop) (ne : ∃ A, D A) (K : Set E) (nk : K.Nonempty)
    (bad : ¬ ∃ A, D A ∧ ∀ x ∈ K, ∀ y ∈ K, A x = A y) :
    (∃ x∈K, ∃ y∈K, ∀ A, D A → A x ≠ A y) ∨
    ∃ x∈K, ∃ y∈K, ∃ z∈K, split D x y z ∧ split D y z x ∧ split D z x y := by
  classical
  let B (x y : E) := univ.filter fun A : E → Bool => D A ∧ A x = A y
  have mem (x y : E) (A : E → Bool) : A ∈ B x y ↔ D A ∧ A x=A y := by simp [B]
  let S := K.toFinset ×ˢ K.toFinset
  have inS (x y : E) : (x,y)∈S ↔ x∈K ∧ y∈K := by simp [S]
  obtain ⟨e,he⟩ := nk
  obtain ⟨⟨x,y⟩,m,h⟩ := exists_min_image S (fun t => (B t.1 t.2).card)
    ⟨(e,e),(inS e e).mpr ⟨he,he⟩⟩
  obtain ⟨hx,hy⟩ := (inS _ _).mp m
  have minimal (i : E) (hi : i∈K) (j : E) (hj : j∈K) : (B x y).card≤(B i j).card :=
    h (i,j) ((inS _ _).mpr ⟨hi,hj⟩)
  by_cases t : ∃ A, D A ∧ A x=A y
  swap
  · exact Or.inl ⟨x,hx,y,hy,fun A da eq => t ⟨A,da,eq⟩⟩
  obtain ⟨A,d,q⟩ := t
  have z : ∃ z∈K, A z ≠ A x := by
    by_contra! tt
    exact bad ⟨A,d,fun u hu v hv => (tt u hu).trans (tt v hv).symm⟩
  obtain ⟨z,hz,az⟩ := z
  have force (i : E) (hi : i∈K) (j : E) (hj : j∈K) (neq : A i ≠ A j) :
      ∃ R, D R ∧ R i = R j ∧ R x ≠ R y := by
    by_contra! g
    have sub : B i j ⊆ B x y := by
      intro R r
      obtain ⟨dr,ri⟩ := (mem _ _ _).mp r
      exact (mem _ _ _).mpr ⟨dr,g R dr ri⟩
    have hit : A∈B x y := (mem _ _ _).mpr ⟨d,q⟩
    rw [←eq_of_subset_of_card_le sub (minimal i hi j hj)] at hit
    exact neq ((mem _ _ _).mp hit).2
  obtain ⟨U,u,uy,ux⟩ := force y hy z hz (by rw [←q];exact az.symm)
  obtain ⟨T,r,tz,tx⟩ := force z hz x hx az
  exact Or.inr ⟨x,hx,y,hy,z,hz,⟨U,u,ux,uy⟩,⟨T,r,by rw [tz];exact tx.symm,tz⟩,⟨A,d,az,q⟩⟩

end OP3440.Sig

open OP3440.Cord OP3440.Trace OP3440.Sig in

theorem op3440_component_signature_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (h : Orders s) (K : Set (Bool × V)) (nk : K.Nonempty)
    (bad : ¬inside (stars s) K) :
    (∃ x∈K, ∃ y∈K, ∀ A, valid s A → A x ≠ A y) ∨
    ∃ x∈K, ∃ y∈K, ∃ z∈K, OP3440.Sig.split (valid s) x y z ∧
      OP3440.Sig.split (valid s) y z x ∧ OP3440.Sig.split (valid s) z x y := by
  classical
  obtain ⟨a,ha⟩ := nk
  have non : ∃ A, valid s A := ⟨Prod.fst,a.2,pin a.2,fun d => first s a.2 d,original h _⟩
  apply OP3440.Sig.two_or_three (valid s) non K ⟨a,ha⟩
  rintro ⟨A,⟨r,q,hq,t⟩,same⟩
  obtain ⟨n,x,f,c⟩ := op3440_pinned_tour_layout _ (twice h) r q hq A t (A a)
  exact bad ⟨n,x,f,c.distinct,c.each,c.ne,c.start,c.last,fun e he => c.covers e (same e he a ha)⟩
