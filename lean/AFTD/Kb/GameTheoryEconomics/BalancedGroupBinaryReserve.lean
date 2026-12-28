import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedCutReserve
import AFTD.Kb.GameTheoryEconomics.BalancedRestrictedCutPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction

/-!
# balanced_group_binary_reserve

Topic: fair_division   Node: 96eee572d4d8

Provenance: helper lemma. OP-3985, arXiv:2612.29275 (Balanced Fair Division), Theorems 2-3, Section 7 and Appendix B. IN-3145, continuing the restriction to transversals of item groups as a way to omit some value levels. See experiment 86917. The paper gives heterogeneous existence for prime-power populations and identical existence for arbitrary populations.

Let the items be indexed by k+1 groups of n items. All n agents except s each use at most two real values on the k-element sets with at most one item from each group. There is a partition with one item per group in each slot and a fixed remainder of size k per slot such that for any slot z there is a permutation assigning s to z and giving each other agent a slot from which they can retain k items valued at least as highly as every fixed remainder.
-/

set_option maxHeartbeats 1400000
open Finset CutSpace
open BDel (near bmem self_near)
namespace GroupSlots
variable {n m k : ℕ}
abbrev Grid (n m k : ℕ) := (Fin (k+1) × Fin n) ≃ Fin m
abbrev Pattern (n k : ℕ) := Fin (k+1) → Equiv.Perm (Fin n)

variable (e : Grid n m k)
def part (u : Fin (k+1) → Fin n) : Finset (Fin m) :=
  univ.image fun i => e (i,u i)

lemma part_card (u : Fin (k+1) → Fin n) : (part e u).card = k+1 := by
  have inj : Function.Injective (fun i => e (i,u i)) := fun _ _ h =>
    congrArg Prod.fst (e.injective h)
  simp [part,card_image_of_injective _ inj]

def menu (A : Pattern n k) (x : Fin m) : Fin n :=
  (A (e.symm x).1).symm (e.symm x).2

lemma part_eq (A : Pattern n k) (a : Fin n) :
    bundle_of (menu e A) a = part e (fun i => A i a) := by
  ext x
  rw [bmem]
  constructor
  · intro eq
    refine mem_image.mpr ⟨(e.symm x).1,mem_univ _,?_⟩
    rw [← eq]
    simp [menu]
  intro h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp [menu]

def Layout (σ : Fin m → Fin n) := ∃ A : Pattern n k, σ = menu e A
lemma initial : ∃ σ, Layout e σ := ⟨_,fun _ => Equiv.refl _,rfl⟩

lemma fixed {σ : Fin m → Fin n} (ok : Layout e σ) (a : Fin n) : (bundle_of σ a).card = k+1 := by
  obtain ⟨A,rfl⟩ := ok
  rw [part_eq,part_card]

lemma overlap (u w : Fin (k+1) → Fin n) (c : Fin (k+1))
    (same : ∀ i, i ≠ c → u i = w i) :
    ∃ X, near (part e u) X ∧ near (part e w) X := by
  let small (z : Fin (k+1) → Fin n) := (univ.erase c).image fun i => e (i,z i)
  have close (z) : near (part e z) (small z) := by
    refine ⟨image_subset_image (erase_subset _ _),?_⟩
    apply le_trans (card_le_card (show part e z \ small z ⊆ {e (c,z c)} from ?_)) (by simp)
    intro x hx
    obtain ⟨h,nx⟩ := mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    by_cases eq : i = c
    · simp [eq]
    exact (nx (mem_image.mpr ⟨i,mem_erase.mpr ⟨eq,mem_univ _⟩,rfl⟩)).elim
  have eq : small u = small w :=
    image_congr fun i hi => congrArg (fun t => e (i,t)) (same i (mem_erase.mp hi).1)
  exact ⟨small u,close u,by rw [eq]; exact close w⟩


lemma can_mix : Mixes (Layout e) := by
  classical
  intro σ ok a f _ Q hi lo
  obtain ⟨A,rfl⟩ := ok
  let alt (S : Finset (Fin (k+1))) : Pattern n k :=
    fun i => (if i ∈ S then Equiv.swap a f else Equiv.refl _).trans (A i)
  have off (S) (j) (ja : j ≠ a) (jf : j ≠ f) :
      bundle_of (menu e (alt S)) j = bundle_of (menu e A) j := by
    rw [part_eq,part_eq]
    congr 1
    funext i
    by_cases h : i ∈ S <;> simp [alt,h,Equiv.swap_apply_of_ne_of_ne ja jf]
  by_contra miss
  have carry (S : Finset (Fin (k+1))) :
      ∀ X, near (bundle_of (menu e (alt S)) a) X → Q X := by
    induction S using Finset.induction_on with
    | empty =>
      have eq : alt ∅ = A := by ext; simp [alt]
      rwa [eq]
    | @insert c S _ ih =>
      have same (i) (h : i ≠ c) : alt S i a = alt (insert c S) i a := by simp [alt,h]
      obtain ⟨Y,hY,gY⟩ := overlap e (fun i => alt S i a) (fun i => alt (insert c S) i a) c same
      rw [← part_eq] at hY gY
      intro X hX
      by_contra no
      exact miss ⟨_,⟨alt (insert c S),rfl⟩,off _,⟨Y,gY,ih Y hY⟩,X,hX,no⟩
  have all := carry univ
  rw [part_eq] at all
  have eq : (fun i => alt univ i a) = fun i => A i f := by funext i; simp [alt]
  rw [eq,← part_eq] at all
  exact lo _ (self_near _) (all _ (self_near _))

def allowed (X : Finset (Fin m)) := ∃ u, X ⊆ part e u ∧ X.card = k


variable (s : Fin n)
lemma subpart {X : Finset (Fin m)} {u} (hx : near (part e u) X) :
    ∃ Y, allowed e Y ∧ Y ⊆ X := by
  have bound := card_sdiff_add_card_eq_card hx.1
  rw [part_card] at bound
  have le := hx.2
  obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show k ≤ X.card by omega)
  exact ⟨Y,⟨u,sub.trans hx.1,sz⟩,sub⟩

include s in
lemma trimmer : ∃ r : Finset (Fin m) → Finset (Fin m), (∀ X, allowed e (r X)) ∧
    ∀ σ, Layout e σ → ∀ a X, near (bundle_of σ a) X → near (bundle_of σ a) (r X) := by
  classical
  obtain ⟨Y,hy,_⟩ := subpart e (self_near (part e fun _ => s))
  have pick (X : Finset (Fin m)) :
      ∃ Z, allowed e Z ∧ ((∃ W, allowed e W ∧ W ⊆ X) → Z ⊆ X) := by
    by_cases ok : ∃ W, allowed e W ∧ W ⊆ X
    · obtain ⟨W,hw,sub⟩ := ok
      exact ⟨W,hw,fun _ => sub⟩
    exact ⟨Y,hy,fun h => (ok h).elim⟩
  choose r valid sub using pick
  refine ⟨r,valid,?_⟩
  rintro σ ⟨A,rfl⟩ a X hx
  rw [part_eq] at hx ⊢
  have ss := (sub X (subpart e hx)).trans hx.1
  have le := card_sdiff_add_card_eq_card ss
  obtain ⟨u,_,sz⟩ := valid X
  rw [part_card,sz] at le
  exact ⟨ss,by omega⟩


end GroupSlots
open GroupSlots CutPack E3130

theorem balanced_group_binary_reserve {n m k : ℕ} (e : Grid n m k)
    (s : Fin n) (v : Fin n → Finset (Fin m) → ℝ)
    (two : ∀ i, i ≠ s → ∃ l u : ℝ, l ≤ u ∧
      ∀ X, allowed e X → v i X = l ∨ v i X = u) :
    ∃ (σ : Fin m → Fin n) (B : Fin n → Finset (Fin m)),
      Layout e σ ∧ (∀ j, near (bundle_of σ j) (B j) ∧ (B j).card = k) ∧
      ∀ z : Fin n, ∃ π : Equiv.Perm (Fin n), π s = z ∧
        ∀ i, i ≠ s → ∃ X, near (bundle_of σ (π i)) X ∧ X.card = k ∧
          ∀ j, v i (B j) ≤ v i X := by
  classical
  obtain ⟨r,ok,restr⟩ := trimmer e s
  have pl (i) : ∃ l u : ℝ, l ≤ u ∧
      (i ≠ s → ∀ X, v i (r X) = l ∨ v i (r X) = u) := by
    by_cases h : i = s
    · exact ⟨0,0,le_rfl,fun n => (n h).elim⟩
    obtain ⟨l,u,le,hi⟩ := two i h
    exact ⟨l,u,le,fun _ X => hi _ (ok X)⟩
  choose l u le vals using pl
  let w := fun i X => v i (r X)
  let p := fun i X => i ≠ s ∧ w i X = u i
  have cover (i) (ne : i ≠ s) (X) : (∀ Y, w i X ≤ w i Y) ∨
      ∃ a, id a = i ∧ p a X ∧ ∀ Y, p a Y → w i X ≤ w i Y := by
    rcases vals i ne X with left|right
    · left
      intro Y
      change v i (r X) ≤ v i (r Y)
      rw [left]
      rcases vals i ne Y with h|h
      · exact h.ge
      exact (le i).trans h.ge
    exact Or.inr ⟨i,rfl,⟨ne,right⟩,fun Y hy => right.le.trans hy.2.ge⟩

  have sc (σ : Fin m → Fin n) (_ : Layout e σ) :
      ∃ T, (n : ℤ) - n < gap (edges p σ) T := by
    refine ⟨{s},?_⟩
    have ee : nb (edges p σ) {s} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨C,_,i,hi,ne,_⟩ := (accept p).mp hj
      exact ne (mem_singleton.mp hi)
    simp [gap,ee]
  obtain ⟨σ,B,layout,bnear,st,_⟩ :=
    balanced_restricted_cut_packing _ (initial e) (can_mix e) p sc
  have sz (X) : (r X).card = k := by obtain ⟨_,_,h⟩ := ok X; exact h
  refine ⟨σ,fun j => r (B j),layout,fun j => ⟨restr σ layout j _ (bnear j),sz _⟩,fun z => ?_⟩
  obtain ⟨π,eq,hπ⟩ := after_loss s w (project s w p id cover st) z
  refine ⟨π,eq,fun i ne => ?_⟩
  obtain ⟨X,hx,all⟩ := hπ i ne
  exact ⟨r X,restr σ layout _ X hx,sz X,all⟩
