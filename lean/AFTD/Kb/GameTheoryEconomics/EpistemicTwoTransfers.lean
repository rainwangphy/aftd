import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epistemic_two_transfers

Topic: fair_division   Node: aa1cbe89562c

Provenance: helper lemma. IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For k positive take k+2 agents and 3k+2 goods. Split the goods in order into Q,T,L of sizes k+1,k+1,k. The first assignment gives Q to index zero and one token of T to each other agent, with an extra good of L to each index from two onwards. The second assignment leaves Q in place, gives T to index one and the single extras to the remaining agents.
-/

namespace EpistemicLock
open Finset
set_option maxHeartbeats 800000
variable {k : ℕ}
abbrev Kid (k : ℕ) := Fin (k+2)
abbrev Good (k : ℕ) := Fin (3*k+2)
def target (k : ℕ) : Kid k := ⟨0, by omega⟩
def first (k : ℕ) : Kid k := ⟨1, by omega⟩
def qend (k : ℕ) : Good k := ⟨k+1,by omega⟩
def tend (k : ℕ) (hk : 0 < k) : Good k := ⟨2*k+2,by omega⟩
def Q (k : ℕ) := Iio (qend k)
def T (k : ℕ) := univ.filter fun x : Good k => k+1 ≤ x.val ∧ x.val < 2*k+2
def L (k : ℕ) := univ.filter fun x : Good k => 2*k+2 ≤ x.val
lemma inQ (x : Good k) : x ∈ Q k ↔ x.val < k+1 := mem_Iio
lemma inT (x : Good k) : x ∈ T k ↔ k+1 ≤ x.val ∧ x.val < 2*k+2 := by simp [T]
lemma inL (x : Good k) : x ∈ L k ↔ 2*k+2 ≤ x.val := by simp [L]
lemma sizeQ (k : ℕ) : (Q k).card = k+1 := Fin.card_Iio _
lemma sizeT (hk : 0 < k) : (T k).card = k+1 := by
  have eq : T k = Ico (qend k) (tend k hk) := by
    ext g
    rw [mem_Ico,inT]
    rfl
  rw [eq,Fin.card_Ico]
  simp [tend,qend]
  omega
lemma sizeL (hk : 0 < k) : (L k).card = k := by
  have eq : L k = Ici (tend k hk) := by
    ext g
    rw [mem_Ici,inL]
    rfl
  rw [eq,Fin.card_Ici]
  simp [tend]
  omega

def tok (i : Kid k) : Good k := ⟨k+i.val,by omega⟩
def spare (_hk : 0 < k) (i : Kid k) : Good k := ⟨2*k+i.val,by omega⟩
def give (flag : Bool) (x : Good k) : Kid k :=
  if h : x.val < k+1 then target k else
  if j : x.val < 2*k+2 then (if flag then first k else ⟨x.val-k,by omega⟩)
  else ⟨x.val-2*k,by omega⟩
lemma gr (flag : Bool) : bundle_of (give (k:=k) flag) (target k) = Q k := by
  ext x
  simp only [bundle_of,mem_filter,mem_univ,true_and,inQ,give,Fin.ext_iff,target,first]
  split_ifs <;> simp <;> omega
lemma gpaid : bundle_of (give (k:=k) true) (first k) = T k := by
  ext x
  simp only [bundle_of,mem_filter,mem_univ,true_and,inT,give,Fin.ext_iff,target,first]
  split_ifs <;> simp <;> omega
lemma ga : bundle_of (give (k:=k) false) (first k) = {tok (first k)} := by
  ext x
  simp only [bundle_of,mem_filter,mem_univ,true_and,mem_singleton,give,Fin.ext_iff,target,first,tok]
  split_ifs <;> (try contradiction) <;> simp <;> omega
lemma gb (hk : 0 < k) (i : Kid k) (hi : 2 ≤ i.val) :
    bundle_of (give false) i = {tok i,spare hk i} := by
  ext x
  simp only [bundle_of,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,give,
    Fin.ext_iff,target,first,tok,spare]
  split_ifs <;> (try contradiction) <;> simp <;> omega
lemma gbpaid (hk : 0 < k) (i : Kid k) (hi : 2 ≤ i.val) :
    bundle_of (give true) i = {spare hk i} := by
  ext x
  simp only [bundle_of,mem_filter,mem_univ,true_and,mem_singleton,give,Fin.ext_iff,target,first,spare]
  split_ifs <;> simp <;> omega
end EpistemicLock
open EpistemicLock Finset

theorem epistemic_two_transfers {k : ℕ} (hk : 0 < k) :
    bundle_of (give false) (target k) = Q k ∧ bundle_of (give true) (target k) = Q k ∧
    bundle_of (give false) (first k) = {tok (first k)} ∧
    bundle_of (give true) (first k) = T k ∧
    ∀ i : Kid k, 2 ≤ i.val → bundle_of (give false) i = {tok i,spare hk i} ∧
      bundle_of (give true) i = {spare hk i} := by
  exact ⟨gr _,gr _,ga,gpaid,fun i hi => ⟨gb hk i hi,gbpaid hk i hi⟩⟩
