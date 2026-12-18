import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSpineOmissionWindow
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiSpineRecovery
import AFTD.Kb.Tcs.BonsaiSpineHookRead
import AFTD.Kb.Tcs.BonsaiMarkedOmissionRay
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiSpinePowerRigidity
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.V

/-!
# bonsai_spine_gap_window

Topic: combinatorics   Node: 9e19f46d2611

Provenance: original. Related work: OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Extending uniform reconstruction to a bounded chain of ancestors above the central vertex. Experiments 66948 and 66956.

For every natural D there is a natural k≥D such that whenever n>k+D, two inclusive rooted ancestor orders A,B on Fin n with specified vertices p,q each having at most D nondescendants satisfy the following. Assume every proper descendant of p or q respectively has fewer than n−k inclusive descendants and their number is either at most D or greater than k. If the hook moments at orders n−j agree for all j≤k, remove from each order the proper descendants of the specified vertex with more than D inclusive descendants. The remaining sets have a bijection sending p to q and preserving and reflecting ancestry.
-/

namespace BonsaiPeel
open Finset BonsaiCrown BonsaiGraft
noncomputable section
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
variable {n k D : ℕ} {A B : Fin n → Fin n → Prop} {p q : Fin n}

def kept (A : Fin n → Fin n → Prop) (v : Fin n) (D : ℕ) :=
  outside A v ∪ insert v (low A v D)
lemma mem {x : Fin n} :
    x ∈ kept A p D ↔ (A p x → x≠p → {y | A x y}.ncard ≤ D) := by
  rw [kept,mem_union,mem_insert,out,lowEq]
  constructor
  · rintro (g|e|⟨_,h⟩) a b
    · exact (g a).elim
    · exact (b e).elim
    exact h
  intro t
  by_cases a : A p x
  · exact .inr (or_iff_not_imp_left.mpr (fun e => ⟨a,t a e⟩))
  exact .inl a
lemma inside (A : Fin n → Fin n → Prop) (p : Fin n) (D : ℕ) :
    (↑(kept A p D) : Set (Fin n)) = {x | A p x → x≠p → {y | A x y}.ncard ≤ D} := by
  ext; exact mem

lemma window (D : ℕ) : ∃ k : ℕ, D ≤ k ∧ ∀ {n : ℕ}, k+D < n → ∀ A B : Fin n → Fin n → Prop,
    is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
    ∀ p q : Fin n, (outside A p).card ≤ D → (outside B q).card ≤ D →
    (∀ x, A p x → x≠p → {y | A x y}.ncard < n-k) →
    (∀ x, B q x → x≠q → {y | B x y}.ncard < n-k) →
    (∀ x, A p x → x≠p → {y | A x y}.ncard ≤ D ∨ k < {y | A x y}.ncard) →
    (∀ x, B q x → x≠q → {y | B x y}.ncard ≤ D ∨ k < {y | B x y}.ncard) →
    (∀ j ≤ k, bonsai_hook_moment A (n-j) = bonsai_hook_moment B (n-j)) →
    ∃ f : Fin n → Fin n, iso A B (kept A p D) (kept B q D) f ∧ f p = q := by
  obtain ⟨l,win⟩ := bonsai_spine_omission_window D
  let k := max D l
  have dk : D ≤ k := le_max_left _ _
  have lk : l ≤ k := le_max_right _ _
  refine ⟨k,dk,?_⟩
  intro n hn A B ha hb p q pu qv sa sb ga gb h
  obtain ⟨L,a⟩ := listed ha p
  obtain ⟨M,b⟩ := listed hb q
  obtain ⟨ra,_,rg⟩ := a.info ha
  obtain ⟨rb,_,rh⟩ := b.info hb
  obtain ⟨s,cs,ea⟩ := assemble ha dk hn pu sa ga
  obtain ⟨t,ct,eb⟩ := assemble hb dk hn qv sb gb
  let U := low A p D
  let V := low B q D
  have pol := BonsaiBoundedRoot.unpack
    (bonsai_omission_integral n (G A p * BonsaiMark.addMarked s (bonsai_forest_omissions A U)))
    (bonsai_omission_integral n (G B q * BonsaiMark.addMarked t (bonsai_forest_omissions B V)))
    k (fun j hj => ((ea j hj).trans (h j hj)).trans (eb j hj).symm)
  have pg : ((outside A p).card,G A p) ∈ palette D := ⟨n,A,ha,p,pu,rfl⟩
  have ph : ((outside B q).card,G B q) ∈ palette D := ⟨n,B,hb,q,qv,rfl⟩
  have e := Nat.add_right_cancel (cs.trans ct.symm)
  have z : l ≤ (outside A p).card + (s+U.card) := by unfold U; omega
  obtain ⟨_,lm,f,bij,isoF⟩ := win ha hb U V _ _ _ _ _ _ _ _ pg ph ra rb rg rh e z
    (lowSmall _ _ _) (lowSmall _ _ _) (by
      change (outside A p).card + (s+U.card)+1=n at cs
      rw [cs]
      exact fun j hj => pol j (hj.trans lk))
  have a' : p ∉ U := fun t => (dk.trans_lt (thick ha dk hn pu)).not_ge (lowEq.mp t).2
  have b' : q ∉ V := fun t => (dk.trans_lt (thick hb dk hn qv)).not_ge (lowEq.mp t).2
  obtain ⟨r,ir,pr,_⟩ := link ha hb p q (recover ha hb a b lm)
    (show U ⊆ lower A p from filter_subset _ _) (show V ⊆ lower B q from filter_subset _ _)
    a' b' ⟨f,bij,isoF⟩
  exact ⟨r,ir,pr⟩

lemma exterior (A : Fin n → Fin n → Prop) (p : Fin n) :
    {x | ¬ A p x}.ncard = (outside A p).card := by
  rw [←Set.ncard_coe_finset]; congr 1; ext; simp
end
end BonsaiPeel

theorem bonsai_spine_gap_window (D : ℕ) :
    ∃ k : ℕ, D ≤ k ∧ ∀ {n : ℕ}, k+D < n → ∀ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      ∀ p q : Fin n, {x | ¬ A p x}.ncard ≤ D → {x | ¬ B q x}.ncard ≤ D →
      (∀ x, A p x → x≠p → {y | A x y}.ncard < n-k) →
      (∀ x, B q x → x≠q → {y | B x y}.ncard < n-k) →
      (∀ x, A p x → x≠p → {y | A x y}.ncard ≤ D ∨ k < {y | A x y}.ncard) →
      (∀ x, B q x → x≠q → {y | B x y}.ncard ≤ D ∨ k < {y | B x y}.ncard) →
      (∀ j ≤ k, bonsai_hook_moment A (n-j) = bonsai_hook_moment B (n-j)) →
      let U : Set (Fin n) := {x | A p x → x≠p → {y | A x y}.ncard ≤ D}
      let V : Set (Fin n) := {x | B q x → x≠q → {y | B x y}.ncard ≤ D}
      ∃ f : Fin n → Fin n, f p = q ∧ Set.BijOn f U V ∧
        ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  obtain ⟨k,d,win⟩ := BonsaiPeel.window D
  refine ⟨k,d,?_⟩
  intro n hn A B ha hb p q pu qv sa sb ga gb h
  rw [BonsaiPeel.exterior] at pu qv
  obtain ⟨f,⟨t,u⟩,e⟩ := win hn A B ha hb p q pu qv sa sb ga gb h
  dsimp only
  rw [←BonsaiPeel.inside,←BonsaiPeel.inside]
  exact ⟨f,e,t,u⟩
