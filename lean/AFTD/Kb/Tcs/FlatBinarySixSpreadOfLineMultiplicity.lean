import AFTD.Prelude
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.Tcs.FlatBinarySixClique
import AFTD.Kb.Tcs.FlatTransverseSixOfNoStar
import AFTD.Kb.Tcs.FlatBinaryFourMeeting
import AFTD.Kb.Tcs.FlatBinarySliceIncompatibility
import AFTD.Kb.Tcs.FlatBinarySixLineCompletion
import AFTD.Kb.Tcs.FlatTransverseSignedSixOfLineMultiplicity

/-!
# flat_binary_six_spread_of_line_multiplicity

Topic: quantum   Node: 64b675231429

Provenance: helper lemma. OP-4076. Structural step in the six-qubit case for signed flat probes. Uses the binary negative-norm congruence and the previously established compression criterion for the energy gap.

Let G be a finite abelian group with a nondegenerate alternating sign pairing, and let f have Fourier transform −64f, value −7 at zero and values zero or one elsewhere. Assume that for every selected commuting line there are at least two selected points in one nonzero coset of its span inside the orthogonal complement. For each a with f(a)=1 there is a totally isotropic subgroup of order eight consisting exactly of zero, a, and the b with f(b)=f(b+a)=1. Every nonzero member has the same closed neighborhood of selected translates as a.
-/

open ProbeSpace Finset in
open scoped Classical in
theorem flat_binary_six_spread_of_line_multiplicity {G : Type} [AddCommGroup G] [Polar G] [Fintype G]
    {f : G → ℤ} (h : Net 64 7 f) (lt : Thin f) (rich : GoodLines f) (a : G) (ha : f a=1) :
    ∃ S : AddSubgroup G, Fintype.card S = 8 ∧
      (∀ x y : S, χ (x:G) (y:G)=1) ∧
      (∀ x : G, x∈S ↔ x=0 ∨ (f x=1 ∧ (x=a ∨ f (x+a)=1))) ∧
      ∀ b : G, b∈S → b≠0 → hood f b=hood f a := by
  have no := no_projected_star flat_six_qubit_no_star h lt
  have he {b : G} (p : b∈hood f a) : f b=1 ∧ hood f b=hood f a := by
    obtain ⟨u,v⟩ := (mem_filter.mp p).2
    exact ⟨u,((clique h lt no rich ha u).mpr v).symm⟩
  have hd {x y : G} (hx : x∈hood f a) (hy : y∈hood f a) (ne : x≠y) :
      f (y+x)=1 := ((clique h lt no rich (he hx).1 (he hy).1).mp
        ((he hx).2.trans (he hy).2.symm)).resolve_left ne
  let S : AddSubgroup G := {
    carrier := {x | x=0 ∨ x∈hood f a}
    zero_mem' := Or.inl rfl
    neg_mem' := by intro x hx; rwa [ProbeSpace.neg]
    add_mem' := by
      rintro x y (rfl|hx) (rfl|hy)
      · exact Or.inl (by simp)
      · exact Or.inr (by rwa [zero_add])
      · exact Or.inr (by rwa [add_zero])
      by_cases e : x=y
      · exact Or.inl (addz.mpr e)
      apply Or.inr
      rw [← (he hx).2]
      exact mem_filter.mpr ⟨mem_univ _,hd hy hx (Ne.symm e),Or.inr (by
        rw [add_comm x y,dup'];exact (he hy).1)⟩ }
  refine ⟨S,?_,?_,?_,?_⟩
  · have z : (0:G)∉hood f a := by simp [hood,h.2.1]
    have e : (univ.filter (fun x => x∈S))=insert 0 (hood f a) := by
      ext x
      simp [S]
    rw [← card_univ]
    have c : Fintype.card S = (univ.filter (fun x => x∈S)).card :=
      Fintype.card_subtype _
    rw [card_univ,c,e,card_insert_of_notMem z,hood_count h lt ha]
  · rintro ⟨x,rfl|hx⟩ ⟨y,rfl|hy⟩
    · exact zc _
    · exact zc _
    · exact cz _
    change χ x y=1
    by_cases e : x=y
    · rw [e,ProbeSpace.diag]
    exact (coverage h lt no rich (he hx).1 (he hy).1 (hd hx hy e)).1
  · intro x
    change x=0 ∨ x∈hood f a ↔ _
    simp [hood,eq_comm (a:=a)]
  · intro b p n
    exact (he (Or.resolve_left p n)).2
