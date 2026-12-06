import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalFixedDeficitRationalInterval
import AFTD.Kb.Tcs.UniformTransversalDistinguishedRowCoverageBound
import AFTD.Kb.Tcs.UniformTransversalUniformCloneInvariance
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.TransversalDisjointPrivatePaddingDeficit

/-!
# uniform_transversal_exact_deficit_indexed_witness

Topic: combinatorics   Node: 8d10de1950ff

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Every fixed-budget uniform family is approximated from above within 7/n by a nonempty indexed family of exact deficit k, with polynomial bounds on row count, palette and uniformity.
-/

open Finset
namespace TransversalSampling
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem repeat_to_budget (F : Finset (Finset V)) (hn : F.Nonempty) (k : ℕ)
    (hk : F.card-finset_transversal_number F ≤ k) :
    ∃ (m : ℕ) (A : Fin m → Finset V),0 < m ∧ m ≤ F.card+k ∧ univ.image A=F ∧ m-finset_transversal_number F=k := by
  classical
  have fpos := card_pos.mpr hn
  obtain ⟨U,u⟩ := hn
  let m := F.card+(k-(F.card-finset_transversal_number F))
  have cap : F.card ≤ m := Nat.le_add_right .. 
  let en := Fintype.equivFinOfCardEq (show Fintype.card ↥F=F.card from Fintype.card_coe F)
  let A (i : Fin m) : Finset V := if h : i.val<F.card then (en.symm ⟨i.val,h⟩).val else U
  have hf : univ.image A=F := by
    ext E; constructor
    · intro h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; dsimp only [A]; split
      · exact Subtype.property _
      · exact u
    · intro e
      let v := en ⟨E,e⟩
      let i : Fin m := v.castLE cap
      apply mem_image.mpr; refine ⟨i,mem_univ _,?_⟩
      have hi : i.val<F.card := v.isLt
      dsimp only [A]; rw [dif_pos hi]
      exact congrArg Subtype.val (en.symm_apply_apply ⟨E,e⟩)
  have atmost : finset_transversal_number F ≤ F.card := by
    by_cases nz : ∀ R∈F,R.Nonempty
    · choose rep hrep using nz
      let S := F.attach.image (fun R => rep R.val R.property)
      have hit (R) (e : R∈F) : (S∩R).Nonempty := ⟨rep R e,mem_inter.mpr ⟨mem_image_of_mem _ (mem_attach _ ⟨R,e⟩),hrep R e⟩⟩
      exact (TransversalPad.tau_le hit).trans (card_image_le.trans_eq (by simp [S]))
    · push_neg at nz; obtain ⟨R,e,z⟩ := nz
      have imp : {j : ℕ | ∃ T : Finset V,(∀ E∈F,(T∩E).Nonempty) ∧ T.card=j}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro j ⟨T,hit,_⟩
        have hR : R.Nonempty := (hit R e).mono inter_subset_right
        simpa [z] using hR
      simp [finset_transversal_number,imp]
  exact ⟨m,A,fpos.trans_le cap,by dsimp [m]; omega,hf,by dsimp [m]; omega⟩
theorem indexed_limit (k n s : ℕ) (hn : 3 ≤ n) (hs : 0 < s) (A : Finset (Finset V))
    (hu : ∀ E∈A,E.card=s) (hk : A.card-finset_transversal_number A ≤ k) :
    ∃ (N r m : ℕ) (B : Fin m → Finset (Fin N)),N ≤ ground_limit k n+1 ∧ 0 < r ∧
      r ≤ width_limit k n ∧ 0 < m ∧ m ≤ row_limit k n+k+1 ∧ (∀ i,(B i).card=r) ∧
      m-finset_transversal_number (univ.image B)=k ∧
      uniform_minimal_transversal_weight r (univ.image B) ≤ uniform_minimal_transversal_weight s A+7/(n:ℝ) := by
  classical
  obtain ⟨r,F,hr,wr,sz,fc,df,pay⟩ := finite_approx k n s hn hs A hu hk
  by_cases hf : F.Nonempty
  · obtain ⟨m,B,mp,mc,eq,d⟩ := repeat_to_budget F hf k df
    refine ⟨_,r,m,B,by omega,hr,wr,mp,by omega,fun i => sz (B i) (eq ▸ mem_image_of_mem B (mem_univ i)),by rwa [eq],by rwa [eq]⟩
  · have fe := not_nonempty_iff_eq_empty.mp hf
    rw [fe,TransversalBernoulli.empty_weight] at pay
    let U : Finset (Fin 1) := {0}
    let B : Fin (k+1) → Finset (Fin 1) := fun _ => U
    have eq : univ.image B={U} := by ext R; simp [B,eq_comm]
    have usz : U.card=1 := card_singleton _
    have uτ : finset_transversal_number {U}=1 := by
      obtain ⟨T,h,t⟩ := TransversalClone.hit_card {U} (by simp [U])
      have p := card_pos.mpr ((h U (mem_singleton_self _)).mono inter_subset_left)
      have le_ := TransversalPad.tau_le (T:=U) (F:={U}) (by simp [U])
      rw [usz] at le_; omega
    exact ⟨1,1,k+1,B,by omega,by decide,by omega,by omega,by omega,fun _ => usz,
      by rw [eq,uτ]; omega,by rw [eq,TransversalBernoulli.full_row_weight 1 (by decide) U usz]; exact pay⟩
end TransversalSampling

open TransversalBernoulli TransversalSampling Finset in
open scoped Classical in
theorem uniform_transversal_exact_deficit_indexed_witness {V : Type*} [Fintype V] [DecidableEq V] (k n s : ℕ) (hn : 3 ≤ n) (hs : 0 < s) (A : Finset (Finset V))
    (hu : ∀ E∈A,E.card=s) (hk : A.card-finset_transversal_number A ≤ k) :
    ∃ (N r m : ℕ) (B : Fin m → Finset (Fin N)),N ≤ ground_limit k n+1 ∧ 0 < r ∧
      r ≤ width_limit k n ∧ 0 < m ∧ m ≤ row_limit k n+k+1 ∧ (∀ i,(B i).card=r) ∧
      m-finset_transversal_number (univ.image B)=k ∧
      uniform_minimal_transversal_weight r (univ.image B) ≤ uniform_minimal_transversal_weight s A+7/(n:ℝ) := by
  exact TransversalSampling.indexed_limit k n s hn hs A hu hk
