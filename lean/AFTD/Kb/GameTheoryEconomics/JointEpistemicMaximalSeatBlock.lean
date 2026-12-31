import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfClosedMenu
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# joint_epistemic_maximal_seat_block

Topic: fair_division   Node: 5cd4a2bc9fb5

Provenance: original. Related work: OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Experiments 95813, 95814, 95818 and 95819. Counterexample to retaining all inclusion-maximal valid seats in the menu route.

For the explicit three-agent seven-good valuation profile MenuBlock.v all four claims hold. Every row is monotone and has value zero on the empty set. Some assignment σ of the seven goods has EpistemicMenu.Valid MenuBlock.v 0 σ and bundle_of σ 0 equal to {0,1}. For every σ satisfying that same validity predicate, if {0,1} is contained in bundle_of σ 0, equality holds. Finally for every finite set C of assignments with EpistemicMenu.Closed MenuBlock.v 0 C, no σ in C has {0,1} contained in bundle_of σ 0. Here Valid requires both known agents' forward certificates, a reverse witness for zero, and reverse witnesses between the known agents keeping zero's bundle fixed. Closed requires a nonempty set of valid entries such that each rival bundle after any one deletion is contained in the bundle of zero in some entry.
-/

namespace MenuBlock
open Finset EpistemicMenu
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
abbrev Goods := Finset (Fin 7)
abbrev Assignment := Fin 7 → Fin 3

def a (S : Goods) : ℕ :=
  if (1 ∈ S ∧ (3 ∈ S ∨ 6 ∈ S)) ∨ (0 ∈ S ∧ 5 ∈ S) then 4
  else if 2 ∈ S ∧ 6 ∈ S then 3
  else if 3 ∈ S ∧ 4 ∈ S then 2
  else if 5 ∈ S then 1 else 0

def b (S : Goods) : ℕ :=
  if (1 ∈ S ∧ 2 ∈ S) ∨ (0 ∈ S ∧ 4 ∈ S) then 4
  else if 3 ∈ S ∧ 6 ∈ S then 3
  else if 2 ∈ S ∧ 5 ∈ S then 2
  else if 4 ∈ S then 1 else 0

def sc : Fin 3 → Goods → ℕ := ![fun _ => 0,a,b]
noncomputable def v (i : Fin 3) (S : Goods) : ℝ := sc i S

lemma le {i S T} : v i S ≤ v i T ↔ sc i S ≤ sc i T := Nat.cast_le
lemma zero (i : Fin 3) : v i ∅ = 0 := by
  have z : ∀ j, sc j ∅ = 0 := by decide
  simp [v,z i]

lemma mono (i : Fin 3) : is_monotone_valuation (v i) := by
  refine ⟨(zero i).ge,fun S T h => le.mpr ?_⟩
  have m (x : Fin 7) : x ∈ S → x ∈ T := @h x
  have h0 := m 0
  have h1 := m 1
  have h2 := m 2
  have h3 := m 3
  have h4 := m 4
  have h5 := m 5
  have h6 := m 6
  fin_cases i
  · exact Nat.le_refl 0
  · change a S ≤ a T
    unfold a
    split_ifs <;> grind
  · change b S ≤ b T
    unfold b
    split_ifs <;> grind

def base : Assignment := ![0,0,1,2,1,1,2]

lemma valid : Valid v 0 base := by
  have r : ∀ i : Fin 3, i ≠ 0 → ∀ j : Fin 3, i ≠ j →
      ∀ g ∈ bundle_of base j, sc i ((bundle_of base j).erase g) ≤ sc i (bundle_of base i) := by
    decide +kernel
  have actual (i : Fin 3) (hi : i ≠ 0) (j : Fin 3) (ne : i ≠ j) (g) (hg : g ∈ bundle_of base j) :
      v i ((bundle_of base j).erase g) ≤ v i (bundle_of base i) :=
    le.mpr (r i hi j ne g hg)
  exact ⟨fun i hi => EpistemicBridge.forward v base i (actual i hi),
    ⟨base,rfl,fun j hj => actual j hj 0 hj⟩,fun i _ => ⟨base,rfl,rfl,fun j hj ne => actual j hj i ne⟩⟩

lemma other {Y : Assignment} {x : Fin 7} {i : Fin 3} (hx : x ∈ bundle_of Y 0) (hi : i ≠ 0) :
    x ∉ bundle_of Y i := fun h => hi ((mem_filter.mp h).2.symm.trans (mem_filter.mp hx).2)

lemma maximal {σ : Assignment} (ok : Valid v 0 σ) (h : ({0,1} : Goods) ⊆ bundle_of σ 0) :
    bundle_of σ 0 = ({0,1} : Goods) := by
  obtain ⟨Y,eq,safe⟩ := ok.2.1
  have h0 : (0 : Fin 7) ∈ bundle_of σ 0 := h (by simp)
  have h1 : (1 : Fin 7) ∈ bundle_of σ 0 := h (by simp)
  have low (i : Fin 3) (hi : i ≠ 0) : sc i (bundle_of Y i) < 4 := by
    have n0 : (0 : Fin 7) ∉ bundle_of Y i := other (eq.symm ▸ h0) hi
    have n1 : (1 : Fin 7) ∉ bundle_of Y i := other (eq.symm ▸ h1) hi
    fin_cases i
    · exact (hi rfl).elim
    · change a _ < 4
      simp only [a,n0,n1,false_and,or_self,if_false]
      split_ifs <;> decide
    · change b _ < 4
      simp only [b,n0,n1,false_and,or_self,if_false]
      split_ifs <;> decide
  have forbid : ∀ x : Fin 7, x ≠ 0 → x ≠ 1 →
      ∃ i : Fin 3, i ≠ 0 ∧ ∃ g ∈ ({0,1} : Goods), sc i (({0,1,x} : Goods).erase g) = 4 := by
    decide +kernel
  refine Subset.antisymm ?_ h
  intro x hx
  by_contra he
  obtain ⟨i,hi,g,hg,p⟩ := forbid x (by grind) (by grind)
  have sub : ({0,1,x} : Goods) ⊆ bundle_of σ 0 := by simp [insert_subset_iff,h0,h1,hx]
  have q := le.mp (((mono i).2 _ _ (erase_subset_erase g sub)).trans (safe i hi g (h hg)))
  exact (low i hi).not_ge (p ▸ q)

lemma impossible {σ : Assignment} (ok : Valid v 0 σ) :
    ¬({4,5} : Goods) ⊆ bundle_of σ 0 := by
  intro h
  obtain ⟨Y,eq,safe⟩ := ok.2.1
  have h4 : (4 : Fin 7) ∈ bundle_of σ 0 := h (by simp)
  have h5 : (5 : Fin 7) ∈ bundle_of σ 0 := h (by simp)
  have pa : 1 ≤ a (bundle_of Y 1) := by
    have sub : ({5} : Goods) ⊆ (bundle_of σ 0).erase 4 :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨by decide,h5⟩)
    exact (show 1 ≤ sc 1 {5} by decide).trans
      (le.mp (((mono 1).2 _ _ sub).trans (safe 1 (by decide) 4 h4)))
  have pb : 1 ≤ b (bundle_of Y 2) := by
    have sub : ({4} : Goods) ⊆ (bundle_of σ 0).erase 5 :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨by decide,h4⟩)
    exact (show 1 ≤ sc 2 {4} by decide).trans
      (le.mp (((mono 2).2 _ _ sub).trans (safe 2 (by decide) 5 h5)))
  have n4 : Y 4 = 0 := (mem_filter.mp (show (4 : Fin 7) ∈ bundle_of Y 0 by rwa [eq])).2
  have n5 : Y 5 = 0 := (mem_filter.mp (show (5 : Fin 7) ∈ bundle_of Y 0 by rwa [eq])).2
  simp [a,b,bundle_of,n4,n5] at pa pb
  grind

lemma locked {σ Y : Assignment} {i j : Fin 3} (ne : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0)
    (p : bundle_of Y i = bundle_of σ i) (q : bundle_of Y 0 = bundle_of σ 0) :
    bundle_of Y j = bundle_of σ j := by
  have tr : ∀ i j k : Fin 3, i ≠ j → i ≠ 0 → j ≠ 0 → (k = j ↔ k ≠ 0 ∧ k ≠ i) := by decide
  ext x
  have h := Finset.ext_iff.mp p x
  have k := Finset.ext_iff.mp q x
  simp only [bundle_of,mem_filter,mem_univ,true_and] at h k ⊢
  rw [tr i j _ ne hi hj,tr i j (σ x) ne hi hj]; simp only [ne_eq,h,k]

def cut (c d e f g : Bool) : Goods :=
  univ.filter fun x => (![false,false,c,d,e,f,g] : Fin 7 → Bool) x

lemma forced {σ : Assignment} (ok : Valid v 0 σ) (h : bundle_of σ 0 = ({0,1} : Goods)) :
    ∃ i : Fin 3, i ≠ 0 ∧ ∃ x ∈ bundle_of σ i, ({4,5} : Goods) ⊆ (bundle_of σ i).erase x := by
  have check : ∀ c d e f g : Bool, let X := cut c d e f g
      let Y := cut (!c) (!d) (!e) (!f) (!g)
      (∀ x ∈ X, b (X.erase x) ≤ b Y) → (∀ x ∈ Y, a (Y.erase x) ≤ a X) →
        ((4 : Fin 7) ∈ X ∧ (5 : Fin 7) ∈ X ∧ (2 : Fin 7) ∈ X) ∨
        ((4 : Fin 7) ∈ Y ∧ (5 : Fin 7) ∈ Y ∧ (3 : Fin 7) ∈ Y) := by decide +kernel
  let p (x : Fin 7) := decide (σ x = 1)
  have xs (x) : σ x = 0 ↔ x = 0 ∨ x = 1 := by
    simpa [bundle_of] using (Finset.ext_iff.mp h x)
  have X : bundle_of σ 1 = cut (p 2) (p 3) (p 4) (p 5) (p 6) := by
    ext x
    have z := xs x
    fin_cases x <;> simp [bundle_of,cut,p] <;> norm_num at z <;> grind
  have Y : bundle_of σ 2 = cut (!(p 2)) (!(p 3)) (!(p 4)) (!(p 5)) (!(p 6)) := by
    ext x
    have z := xs x
    have z' : ∀ j : Fin 3, j ≠ 0 → (j = 2 ↔ j ≠ 1) := by decide
    fin_cases x <;> simp [bundle_of,cut,p] <;> norm_num at z <;> grind
  have pay (i j : Fin 3) (ne : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (x) (hx : x ∈ bundle_of σ i) :
      sc j ((bundle_of σ i).erase x) ≤ sc j (bundle_of σ j) := by
    obtain ⟨Z,zr,zo,ok'⟩ := ok.2.2 i hi
    have z := ok' j hj ne.symm x hx
    rw [locked ne hi hj zr zo] at z
    exact le.mp z
  have a1 := pay 1 2 (by decide) (by decide) (by decide)
  have b1 := pay 2 1 (by decide) (by decide) (by decide)
  have h' := check (p 2) (p 3) (p 4) (p 5) (p 6)
  dsimp only at h'
  rw [← X,← Y] at h'
  rcases h' a1 b1 with ⟨u,w,t⟩|⟨u,w,t⟩
  · exact ⟨1,by decide,2,t,by simp [insert_subset_iff,u,w]⟩
  · exact ⟨2,by decide,3,t,by simp [insert_subset_iff,u,w]⟩

end MenuBlock
open MenuBlock EpistemicMenu

theorem joint_epistemic_maximal_seat_block :
    (∀ i, is_monotone_valuation (MenuBlock.v i) ∧ MenuBlock.v i ∅ = 0) ∧
    (∃ σ, EpistemicMenu.Valid MenuBlock.v 0 σ ∧ bundle_of σ 0 = ({0,1} : Goods)) ∧
    (∀ σ, EpistemicMenu.Valid MenuBlock.v 0 σ → ({0,1} : Goods) ⊆ bundle_of σ 0 →
      bundle_of σ 0 = ({0,1} : Goods)) ∧
    ∀ C, EpistemicMenu.Closed MenuBlock.v 0 C → ∀ σ ∈ C, ¬({0,1} : Goods) ⊆ bundle_of σ 0 := by
  refine ⟨fun i => ⟨MenuBlock.mono i,MenuBlock.zero i⟩,⟨base,valid,by decide +kernel⟩,(fun _ => MenuBlock.maximal),?_⟩
  intro C hc σ hs sub
  have ok := hc.2.1 σ hs
  obtain ⟨i,ne,g,hg,inc⟩ := forced ok (MenuBlock.maximal ok sub)
  obtain ⟨τ,ht,cover⟩ := hc.2.2 σ hs i ne g hg
  exact impossible (hc.2.1 τ ht) (inc.trans cover)
