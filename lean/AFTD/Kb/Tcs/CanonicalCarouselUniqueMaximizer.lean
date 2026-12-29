import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.CanonicalCarouselTournament
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.Op3412BinomialSupportCount
import AFTD.Kb.Tcs.CarouselOddRigidity
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.Tcs.CarouselCanonicalOddCount
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.Tcs.CarouselPoolStandard

/-!
# canonical_carousel_unique_maximizer

Topic: combinatorics   Node: f37df3f49834

Provenance: formalization of a published result. Source: Burke, Lidický, Pfender and Phillips, Inducibility of four-vertex tournaments, arXiv:2103.07047, Section 2, Conjecture 3.

For all natural m and n with 5 ≤ m ≤ n and every tournament T on Fin n, the number of m-vertex subsets inducing the canonical carousel C_m in T is at most that number in C_n. Equality holds if and only if T contains an induced copy of C_n, equivalently T is isomorphic to C_n since both have n vertices. For even orders the canonical carousel is the one obtained by deleting a vertex from the next odd carousel.
-/

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S T : V → V → ℤ} {m : ℕ}

theorem odd_main (hs : Skew S) (ht : Skew T) (st : Std T univ) (ho : Odd m) (hb : 5 ≤ m)
    (hn : m ≤ Fintype.card V) :
    (copies S m univ).card ≤ (copies T m univ).card ∧
      ((copies S m univ).card = (copies T m univ).card ↔ Std S univ) := by
  have b : 3 ≤ m := by omega
  rw [st.exact_count ht ho b,card_univ]
  exact ⟨by simpa only [card_univ] using copies_le hs m ho b univ,
    carousel_odd_rigidity hs ho hb hn⟩

theorem even_main (hs : Skew S) (ht : Skew T) (st : Std T univ) (ho : Odd m) (hb : 5 ≤ m)
    (hn : m+1 ≤ Fintype.card V) :
    (copies S (m+1) univ).card ≤ (copies T (m+1) univ).card ∧
      ((copies S (m+1) univ).card = (copies T (m+1) univ).card ↔ Std S univ) := by
  have b : 3 ≤ m := by omega
  obtain ⟨le,iff⟩ := odd_main hs ht st ho hb (by omega)
  have l := even_le S hs ho b univ
  have e := st.even_eq ht ho b
  have r := Nat.mul_le_mul_left ((univ : Finset V).card - m) le
  constructor
  · omega
  constructor
  · intro eq
    apply iff.mp
    have rev : ((univ : Finset V).card - m) * (copies T m univ).card ≤
        ((univ : Finset V).card - m) * (copies S m univ).card := by
      rw [← e,← eq]
      exact l
    exact le_antisymm le (Nat.le_of_mul_le_mul_left rev (by rw [card_univ]; omega))
  intro std
  have e' := std.even_eq hs ho b
  rw [iff.mpr std] at e'
  omega

end Cr

theorem canonical_carousel_unique_maximizer {m n : ℕ} (hm : 5 ≤ m) (hn : m ≤ n)
    (T : Digraph (Fin n)) (ht : digraph_is_tournament T) :
    digraph_induced_copy_count (canonical_carousel_tournament m) T ≤
      digraph_induced_copy_count (canonical_carousel_tournament m) (canonical_carousel_tournament n) ∧
    (digraph_induced_copy_count (canonical_carousel_tournament m) T =
      digraph_induced_copy_count (canonical_carousel_tournament m) (canonical_carousel_tournament n) ↔
        digraph_has_induced_copy (canonical_carousel_tournament n) T) := by
  have hc := Cr.tourn n
  have st := (Cr.std_whole hc).mpr ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl⟩
  rw [carousel_standard_count ht,carousel_standard_count hc,← Cr.std_whole ht]
  rcases Nat.even_or_odd m with he|ho
  · cases m with
    | zero => omega
    | succ k =>
      rw [Nat.even_add_one,Nat.not_even_iff_odd] at he
      exact Cr.even_main (Cr.signT_skew ht) (Cr.signT_skew hc) st he
        (by rw [Nat.odd_iff] at he; omega) (by rw [Fintype.card_fin]; exact hn)
  exact Cr.odd_main (Cr.signT_skew ht) (Cr.signT_skew hc) st ho hm
    (by rw [Fintype.card_fin]; exact hn)
