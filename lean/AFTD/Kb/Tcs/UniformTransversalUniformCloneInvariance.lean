import AFTD.Prelude
import AFTD.Kb.Tcs.SupportMinimalCoverWeightSum
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Tau

/-!
# uniform_transversal_uniform_clone_invariance

Topic: combinatorics   Node: 4c6a173afb77

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Replacing every color by n distinct copies in every row and scaling s by n leaves the minimal-transversal weight unchanged. For nonempty rows it also preserves the transversal number.
-/

open Finset
namespace TransversalClone
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
def row (n : ℕ) (E : Finset V) : Finset (V × Fin n) := E ×ˢ univ
theorem inj (n : ℕ) (hn : 0 < n) : Function.Injective (row (V:=V) n) := by
  intro E R eq; ext x
  simpa [row] using Finset.ext_iff.mp eq (x,(⟨0,hn⟩ : Fin n))
theorem weight (n s : ℕ) (hn : 0 < n) (F : Finset (Finset V)) :
    uniform_minimal_transversal_weight (n*s) (F.image (row n)) = uniform_minimal_transversal_weight s F := by
  classical
  let u (c : V) := F.filter (fun R => c∈R)
  let valid (_ : V) : Finset (Fin n) := univ
  have cover (T : Finset V) : (∀ R∈F,(T∩R).Nonempty) ↔ ts1521_index_cover F u T := by
    unfold ts1521_index_cover
    constructor
    · intro ht R hr; obtain ⟨x,h⟩ := ht R hr; obtain ⟨xt,xr⟩ := mem_inter.mp h
      exact ⟨x,xt,mem_filter.mpr ⟨hr,xr⟩⟩
    · intro ht R hr; obtain ⟨x,xt,xr⟩ := ht R hr
      exact ⟨x,mem_inter.mpr ⟨xt,(mem_filter.mp xr).2⟩⟩
  have color (T : Finset (V × Fin n)) : (∀ R∈F.image (row n),(T∩R).Nonempty) ↔ ts1521_color_cover F u valid T := by
    unfold ts1521_color_cover
    constructor
    · intro ht R hr; obtain ⟨x,h⟩ := ht _ (mem_image_of_mem _ hr)
      obtain ⟨xt,xr⟩ := mem_inter.mp h
      exact ⟨x,xt,mem_univ _,mem_filter.mpr ⟨hr,(mem_product.mp xr).1⟩⟩
    · intro ht L hl; obtain ⟨R,hr,rfl⟩ := mem_image.mp hl
      obtain ⟨x,xt,_,xr⟩ := ht R hr
      exact ⟨x,mem_inter.mpr ⟨xt,mem_product.mpr ⟨(mem_filter.mp xr).2,mem_univ _⟩⟩⟩
  unfold uniform_minimal_transversal_weight
  dsimp only
  simp_rw [cover,color]
  rw [support_minimal_cover_weight_sum]
  apply sum_congr rfl; intro T _
  have rat : (n:ℝ)*(1/(n*s:ℕ))=1/(s:ℝ) := by push_cast; field_simp
  simp only [valid,card_univ,Fintype.card_fin,rat,prod_const]
theorem hit_card {W : Type*} [Fintype W] [DecidableEq W] (F : Finset (Finset W))
    (ne : ∀ R∈F,R.Nonempty) : ∃ T : Finset W,(∀ R∈F,(T∩R).Nonempty) ∧ T.card=finset_transversal_number F := by
  apply Nat.sInf_mem (s:={k : ℕ | ∃ T : Finset W,(∀ R∈F,(T∩R).Nonempty) ∧ T.card=k})
  exact ⟨(univ : Finset W).card,univ,by simpa using ne,rfl⟩
theorem tau (n : ℕ) (hn : 0 < n) (F : Finset (Finset V)) (ne : ∀ R∈F,R.Nonempty) :
    finset_transversal_number (F.image (row n)) = finset_transversal_number F := by
  classical
  let j : Fin n := ⟨0,hn⟩
  have cn : ∀ E∈F.image (row n),E.Nonempty := by
    intro E e; obtain ⟨R,hr,rfl⟩ := mem_image.mp e
    obtain ⟨x,xr⟩ := ne R hr
    exact ⟨(x,j),mem_product.mpr ⟨xr,mem_univ _⟩⟩
  obtain ⟨T,ht,cardT⟩ := hit_card F ne
  obtain ⟨Z,hz,cardZ⟩ := hit_card _ cn
  apply le_antisymm
  · have hh : ∀ E∈F.image (row n),((T.image (fun x => (x,j)))∩E).Nonempty := by
      intro E e; obtain ⟨R,hr,rfl⟩ := mem_image.mp e
      obtain ⟨x,xx⟩ := ht R hr; obtain ⟨xt,xr⟩ := mem_inter.mp xx
      exact ⟨(x,j),mem_inter.mpr ⟨mem_image_of_mem _ xt,mem_product.mpr ⟨xr,mem_univ _⟩⟩⟩
    exact (Nat.sInf_le (s:={k | ∃ X : Finset (V × Fin n),(∀ E∈F.image (row n),(X∩E).Nonempty) ∧ X.card=k}) ⟨_,hh,rfl⟩).trans (card_image_le.trans_eq cardT)
  · have hh : ∀ E∈F,((Z.image Prod.fst)∩E).Nonempty := by
      intro R hr; obtain ⟨x,xx⟩ := hz _ (mem_image_of_mem _ hr); obtain ⟨xz,xr⟩ := mem_inter.mp xx
      exact ⟨x.1,mem_inter.mpr ⟨mem_image_of_mem _ xz,(mem_product.mp xr).1⟩⟩
    exact (Nat.sInf_le (s:={k | ∃ X : Finset V,(∀ E∈F,(X∩E).Nonempty) ∧ X.card=k}) ⟨_,hh,rfl⟩).trans (card_image_le.trans_eq cardZ)
end TransversalClone

open TransversalClone Finset in
open scoped Classical in
theorem uniform_transversal_uniform_clone_invariance {V : Type*} [Fintype V] [DecidableEq V] (n s : ℕ) (hn : 0 < n) (F : Finset (Finset V)) :
    uniform_minimal_transversal_weight (n*s) (F.image (row n)) = uniform_minimal_transversal_weight s F := by
  exact TransversalClone.weight n s hn F
