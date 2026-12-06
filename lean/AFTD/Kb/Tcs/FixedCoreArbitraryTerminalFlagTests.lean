import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreAllNestedTerminalTests
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount

/-!
# fixed_core_arbitrary_terminal_flag_tests

Topic: graphs   Node: 8fe94141eb79

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

At any finite list of positive terminal draw ranks within the known terminal count, the full original law determines the sum of every additive test over distinct realizable terminal subset flags, counting each flag exactly once. An observation consists of hull cardinality and attachment mass at every prescribed rank.
-/

open Finset SimpleGraph RecognizedSeed
namespace TerminalFlagImage
variable {d q : ℕ}

noncomputable def flag (r : Fin d → ℕ) (p : Equiv.Perm (Fin q)) : Fin d → Finset (Fin q) :=
  fun i => seen p (r i)
noncomputable def flags (q : ℕ) {d : ℕ} (r : Fin d → ℕ) : Finset (Fin d → Finset (Fin q)) :=
  univ.image (flag r)
private theorem inside (r : Fin d → ℕ) (p : Equiv.Perm (Fin q)) : flag r p∈flags q r :=
  mem_image_of_mem _ (mem_univ _)
private def right (e : Equiv.Perm (Fin q)) : Equiv.Perm (Equiv.Perm (Fin q)) where
  toFun p := p.trans e
  invFun p := p.trans e.symm
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

private theorem mapped (p e : Equiv.Perm (Fin q)) (k : ℕ) :
    seen (p.trans e) k=(seen p k).map e.toEmbedding := by simp only [seen,Finset.map_map]; rfl

private theorem fiber (r : Fin d → ℕ) (u v : Fin d → Finset (Fin q))
    (hu : u∈flags q r) (hv : v∈flags q r) :
    (univ.filter (fun p => flag r p=u)).card=(univ.filter (fun p => flag r p=v)).card := by
  classical
  obtain ⟨a,_,rfl⟩:=mem_image.mp hu
  obtain ⟨b,_,rfl⟩:=mem_image.mp hv
  let e:=a.symm.trans b
  have ab : a.trans e=b := by ext x; simp [e]
  apply terminal_filter_card_relabel _ _ _ _ (right e)
  intro p
  change flag r (p.trans e)=flag r b ↔ flag r p=flag r a
  rw [←ab]
  simp only [funext_iff,flag,mapped,Finset.map_inj]

private theorem unweight (r : Fin d → ℕ) (P : (Fin d → Finset (Fin q)) → Prop) [DecidablePred P] :
    (univ.filter (fun p => P (flag r p))).card =
    ((flags q r).filter P).card *
      (univ.filter (fun p => flag r p=flag r (Equiv.refl (Fin q)))).card := by
  classical
  have h:=sum_card_fiberwise_eq_card_filter (univ : Finset (Equiv.Perm (Fin q))) ((flags q r).filter P) (flag r)
  simp only [mem_filter,inside,true_and] at h
  rw [←h,sum_congr rfl (fun w hw => fiber r w _ (mem_filter.mp hw).1 (inside r (Equiv.refl _))),sum_const,nsmul_eq_mul]
  rfl

theorem hist (r : Fin d → ℕ) (A B : Finset (Fin q) → ℕ × ℕ)
    (E : Equiv.Perm (Equiv.Perm (Fin q)))
    (couple : ∀ p j,1≤j → j≤q → B (seen (E p) j)=A (seen p j))
    (valid : ∀ i,1≤r i ∧ r i≤q) (z : Fin d → ℕ × ℕ) :
    ((flags q r).filter (fun w => (fun i => A (w i))=z)).card =
    ((flags q r).filter (fun w => (fun i => B (w i))=z)).card := by
  classical
  let P (O : Finset (Fin q) → ℕ × ℕ) (w : Fin d → Finset (Fin q)) := (fun i => O (w i))=z
  have h := terminal_filter_card_relabel
    (fun p => P A (flag r p)) (fun p => P B (flag r p))
    (fun p => inferInstance) (fun p => inferInstance) E
    (fun p => by
      have eq : (fun i => B (flag r (E p) i))=(fun i => A (flag r p i)) :=
        funext (fun i => couple p (r i) (valid i).1 (valid i).2)
      simp only [P,eq])
  have hu:=(unweight r (P A)).symm.trans (h.trans (unweight r (P B)))
  change (((flags q r).filter (P A)).card) = (((flags q r).filter (P B)).card)
  apply Nat.eq_of_mul_eq_mul_right _ hu
  exact card_pos.mpr ⟨Equiv.refl (Fin q),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem test (r : Fin d → ℕ) (A B : Finset (Fin q) → ℕ × ℕ)
    (E : Equiv.Perm (Equiv.Perm (Fin q)))
    (couple : ∀ p j,1≤j → j≤q → B (seen (E p) j)=A (seen p j))
    (valid : ∀ i,1≤r i ∧ r i≤q) {R : Type*} [AddCommMonoid R] (F : (Fin d → ℕ × ℕ) → R) :
    (∑ w∈flags q r,F (fun i => A (w i)))=∑ w∈flags q r,F (fun i => B (w i)) := by
  classical
  let D:=flags q r
  let ev (O : Finset (Fin q) → ℕ × ℕ) (w : Fin d → Finset (Fin q)) := fun i => O (w i)
  let W:=D.image (ev A)∪D.image (ev B)
  have reg (O : Finset (Fin q) → ℕ × ℕ) (ho : ∀ w∈D,ev O w∈W) :
      (∑ w∈D,F (ev O w))=∑ z∈W,((D.filter (fun w => ev O w=z)).card) • F z := by
    have h:=sum_fiberwise_eq_sum_filter' D W (ev O) F
    rw [filter_eq_self.mpr ho] at h
    simpa only [sum_const] using h.symm
  change (∑ w∈D,F (ev A w))=∑ w∈D,F (ev B w)
  rw [reg A (fun w hw => mem_union_left _ (mem_image_of_mem _ hw)),
      reg B (fun w hw => mem_union_right _ (mem_image_of_mem _ hw))]
  exact sum_congr rfl (fun z _ => congrArg (fun k : ℕ => k • F z) (hist r A B E couple valid z))
end TerminalFlagImage

open Finset SimpleGraph RecognizedSeed TerminalFlagImage in
theorem fixed_core_arbitrary_terminal_flag_tests {v m q d : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (r : Fin d → ℕ) (valid : ∀ i,1≤r i ∧ r i≤q)
    {R : Type*} [AddCommMonoid R] (F : (Fin d → ℕ × ℕ) → R) :
    (∑ w∈flags q r,F (fun i => obs G t a (w i)))=∑ w∈flags q r,F (fun i => obs G t b (w i)) := by
  obtain ⟨E,join_⟩:=flag_coupling G t a b (fixed_core_terminal_mass_flag_law hv G ht t hd a b ha hb law)
  exact test r _ _ E join_ valid F
