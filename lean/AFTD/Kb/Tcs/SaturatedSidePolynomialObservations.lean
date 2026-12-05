import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreAllNestedTerminalTests
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.Code

/-!
# saturated_side_polynomial_observations

Topic: graphs   Node: cc746bcfb6b6

Provenance: helper lemma. Terminal mass flags of the original fixed-core law, arXiv:2612.02091v1 Corollary 4.6, in the reconstruction question of Conjecture 4.4.

Assume that two terminal-covering attachments on a finite fixed core have identical complete original record laws. For any decidable predicate on terminal-set size and unweighted hull size, the sum over qualifying nonempty terminal sets of their nonempty prefix polynomials agrees for both attachments, as does the sum of the nonempty continuation polynomials of their proper supersets. The exponent records M times the vertex count plus the attachment count, with differences used for continuations.
-/

open Polynomial Finset SimpleGraph RecognizedSeed TerminalNestedLaw CutObservable

namespace SaturatedSide

abbrev Code := (ℚ[X])[X]
noncomputable def lengthOf (M : ℕ) (c : ℕ × ℕ) : ℕ := M*c.1+c.2
noncomputable def term (k w : ℕ) : Code :=
    (Polynomial.X-1)^k * Polynomial.C ((Polynomial.X : ℚ[X])^w)

theorem term_add (k l u v : ℕ) : term (k+l) (u+v)=term k u * term l v := by
  simp only [term,pow_add,Polynomial.C_mul]
  ring

def subs {q : ℕ} (T : Finset (Fin q)) := T.powerset.erase ∅
def supers {q : ℕ} (S : Finset (Fin q)) := univ.filter (fun T : Finset (Fin q) => S ⊆ T ∧ S≠T)

theorem mem_subs {q : ℕ} {S T : Finset (Fin q)} : S∈subs T ↔ S.Nonempty ∧ S⊆T := by
  simp only [subs,mem_erase,←nonempty_iff_ne_empty,mem_powerset]
theorem mem_supers {q : ℕ} {S T : Finset (Fin q)} : T∈supers S ↔ S⊆T ∧ S≠T := by simp [supers]

noncomputable def pre {q : ℕ} (M : ℕ) (O : Finset (Fin q) → ℕ × ℕ) (S : Finset (Fin q)) : Code :=
  ∑ T ∈ subs S,term T.card (lengthOf M (O T))

noncomputable def post {q : ℕ} (M : ℕ) (O : Finset (Fin q) → ℕ × ℕ) (S : Finset (Fin q)) : Code :=
  ∑ T ∈ supers S,term (T.card-S.card) (lengthOf M (O T)-lengthOf M (O S))

def families {q : ℕ} (O : Finset (Fin q) → ℕ × ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] := univ.filter (fun S : Finset (Fin q) => S.Nonempty ∧ P S.card (O S).1)

private theorem pre_observe {q : ℕ} (M : ℕ) (O : Finset (Fin q) → ℕ × ℕ)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ w ∈ chains q,if P w.2.card (O w.2).1 then term w.1.card (lengthOf M (O w.1)) else 0) =
      ∑ S ∈ families O P, pre M O S := by
  classical
  simp only [chains,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  unfold families
  rw [sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases hp : S.Nonempty ∧ P S.card (O S).1
  · rw [if_pos hp]
    unfold pre
    have he : subs S = univ.filter (fun T : Finset (Fin q) => T.Nonempty ∧ T⊆S) := by
      ext T; simp only [mem_subs,mem_filter,mem_univ,true_and]
    rw [he,sum_filter]
    simp [hp.2]
  · rw [if_neg hp]
    apply sum_eq_zero
    intro T _
    split
    · rename_i h
      exact if_neg fun hP => hp ⟨h.1.mono h.2,hP⟩
    · rfl

private theorem post_observe {q : ℕ} (M : ℕ) (O : Finset (Fin q) → ℕ × ℕ)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ w ∈ chains q,if P w.1.card (O w.1).1 ∧ w.1.card<w.2.card then
      term (w.2.card-w.1.card) (lengthOf M (O w.2)-lengthOf M (O w.1)) else 0) =
      ∑ S ∈ families O P, post M O S := by
  classical
  simp only [chains,sum_filter,Fintype.sum_prod_type,families]
  apply sum_congr rfl
  intro S _
  by_cases hp : S.Nonempty ∧ P S.card (O S).1
  · rw [if_pos hp]
    simp only [post,supers,sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases hs : S⊆T
    · have hne : S≠T ↔ S.card<T.card := by
        constructor
        · exact fun h => card_lt_card (ssubset_of_subset_of_ne hs h)
        · exact fun h he => (by simp [he] at h)
      simp [hp.1,hp.2,hs,hne]
    · simp [hs]
  · rw [if_neg hp]
    apply sum_eq_zero
    intro T _
    split
    · rename_i h
      exact if_neg fun hP => hp ⟨h.1,hP.1⟩
    · rfl

theorem observable {q : ℕ} (M : ℕ) (A B : Finset (Fin q) → ℕ × ℕ)
    (E : Equiv.Perm (Equiv.Perm (Fin q)))
    (hE : ∀ p j, 1 ≤ j → j ≤ q → B (seen (E p) j)=A (seen p j))
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ S ∈ families A P, pre M A S) = (∑ S ∈ families B P, pre M B S) ∧
    (∑ S ∈ families A P, post M A S) = (∑ S ∈ families B P, post M B S) := by
  refine ⟨(pre_observe M A P).symm.trans (Eq.trans ?_ (pre_observe M B P)),
    (post_observe M A P).symm.trans (Eq.trans ?_ (post_observe M B P))⟩
  · exact all_tests _ _ E hE (fun r y => if P r.2 y.2.1 then term r.1 (lengthOf M y.1) else 0)
  · exact all_tests _ _ E hE (fun r y => if P r.1 y.1.1 ∧ r.1<r.2 then
      term (r.2-r.1) (lengthOf M y.2-lengthOf M y.1) else 0)

end SaturatedSide

open Polynomial Finset SimpleGraph RecognizedSeed TerminalNestedLaw CutObservable SaturatedSide in
theorem saturated_side_polynomial_observations {v m q : ℕ} (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w, fixed_core_record_count G a w=fixed_core_record_count G b w)
    (M : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    let A := obs G t a
    let B := obs G t b
    (∑ S ∈ families A P, pre M A S) = (∑ S ∈ families B P, pre M B S) ∧
    (∑ S ∈ families A P, post M A S) = (∑ S ∈ families B P, post M B S) := by
  obtain ⟨E,hE⟩ := flag_coupling G t a b (fixed_core_terminal_mass_flag_law hv G ht t henum a b ha hb hlaw)
  exact observable M _ _ E hE P
