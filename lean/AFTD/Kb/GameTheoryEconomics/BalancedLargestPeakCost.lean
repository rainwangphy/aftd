import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_largest_peak_cost

Topic: fair_division   Node: 5cd8e6b3770b

Provenance: helper lemma. IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275 Theorems 2–3, §7. Compare Fair Division with a Secretive Agent, arXiv:1811.10859 §5.1. For balanced_ef_one_one_arbitrary_valuations_exists.

For every k there are 2k+1 monotone binary predicates on 4k+2 items, one always false. A balanced allocation gives all the other agents a high outcome simultaneously. Yet on any allocation where every slot admits a deletion of at most one item low for all members of a largest maximum-deficiency set, at most k agents can see a high outcome anywhere even allowing one deletion.
-/

set_option maxHeartbeats 1300000
open Finset BDel E3130
namespace PeakCost
variable {k n : ℕ}

lemma absorb (d : Fin n → Finset (Fin n)) (D : Finset (Fin n))
    (pk : Peak d D) (big : ∀ T, Peak d T → T ⊆ D)
    (a b u v : Fin n) (ne : a ≠ b) (one : u ∈ d a) (two : u ∈ d b)
    (lim : d a ⊆ {u,v}) (less : d b ⊆ {u,v}) : a ∈ D := by
  let T : Finset (Fin n) := {a,b}
  have size : T.card = 2 := by simp [T,ne]
  have cap : nb d T ⊆ {u,v} := by
    intro x hx
    obtain ⟨i,hi,ix⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hi with rfl | e
    · exact lim ix
    · rw [mem_singleton.mp e] at ix
      exact less ix
  have small := (card_le_card cap).trans (card_le_two)
  have hh : ∀ S ⊆ T, gap d S ≤ gap d T := by
    intro S sub
    by_cases eq : S = T
    · exact le_of_eq (congrArg _ eq)
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    by_cases e : S.Nonempty
    · obtain ⟨i,hi⟩ := e
      have hu : u ∈ d i := by
        rcases mem_insert.mp (sub hi) with rfl|h
        · exact one
        · exact mem_singleton.mp h ▸ two
      have pos := card_pos.mpr (show (nb d S).Nonempty from ⟨u,incl hi hu⟩)
      unfold gap
      omega
    have := not_nonempty_iff_eq_empty.mp e
    subst S
    unfold gap
    simp only [card_empty]
    omega
  have up : Peak d (D ∪ T) := by
    intro S
    have := pk S
    have := hh (D ∩ T) inter_subset_right
    have := supergap d D T
    omega
  exact big _ up (mem_union_right _ (show a ∈ T by simp [T]))

abbrev Slot (k : ℕ) := Fin (2*k+1)
abbrev Good (k : ℕ) := Fin (4*k+2)
def a (i : Fin k) : Slot k := ⟨2*i.val,by omega⟩
def b (i : Fin k) : Slot k := ⟨2*i.val+1,by omega⟩
def x (j : Slot k) : Good k := ⟨2*j.val,by omega⟩
def y (j : Slot k) : Good k := ⟨2*j.val+1,by omega⟩
def owner (g : Good k) : Slot k := ⟨g.val/2,by omega⟩

def pred (j : Slot k) (S : Finset (Good k)) :=
  ∃ i : Fin k, (j = a i ∧ (x (b i) ∈ S ∨ y (b i) ∈ S ∨ x (a i) ∈ S)) ∨
    (j = b i ∧ x (b i) ∈ S ∧ y (b i) ∈ S)

lemma mono_p (j : Slot k) {S T : Finset (Good k)} (sub : S ⊆ T) (h : pred j S) :
    pred j T := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rcases hi with ⟨ja,hx|hy|hz⟩|⟨jb,hx,hy⟩
  · exact .inl ⟨ja,.inl (sub hx)⟩
  · exact .inl ⟨ja,.inr (.inl (sub hy))⟩
  · exact .inl ⟨ja,.inr (.inr (sub hz))⟩
  · exact .inr ⟨jb,sub hx,sub hy⟩

lemma slots (j : Slot k) : bundle_of owner j = {x j,y j} := by
  ext g
  simp only [bmem,mem_insert,mem_singleton,owner,x,y,Fin.ext_iff]
  omega

lemma pairEq {i j : Fin k} : a i = b j → False := by
  simp only [a,b,Fin.ext_iff]
  omega

lemma edge {σ : Good k → Slot k} {j t : Slot k} (h : t ∈ edges pred σ j) :
    pred j (bundle_of σ t) := by
  obtain ⟨S,sub,hs⟩ := (mem_edges pred).mp h
  exact mono_p j sub.1 hs

lemma joined (σ : Good k → Slot k) (D : Finset (Slot k)) (pk : Peak (edges pred σ) D)
    (big : ∀ T, Peak (edges pred σ) T → T ⊆ D)
    (empty : hot pred σ D = ∅) (i : Fin k) :
    σ (x (b i)) ≠ σ (y (b i)) := by
  intro collide
  let u := σ (x (b i))
  let v := σ (x (a i))
  have ux : x (b i) ∈ bundle_of σ u := bmem.mpr rfl
  have uy : y (b i) ∈ bundle_of σ u := bmem.mpr collide.symm
  have ha : u ∈ edges pred σ (a i) :=
    (mem_edges pred).mpr ⟨_,self_near _,i,.inl ⟨rfl,.inl ux⟩⟩
  have hb : u ∈ edges pred σ (b i) :=
    (mem_edges pred).mpr ⟨_,self_near _,i,.inr ⟨rfl,ux,uy⟩⟩
  have da : a i ∈ D := by
    apply absorb _ D pk big (a i) (b i) u v pairEq ha hb
    · intro t ht
      obtain ⟨l,⟨eq,h⟩|⟨eq,_⟩⟩ := edge ht
      · have e : i = l := by simp only [a,Fin.ext_iff] at eq ⊢; omega
        subst l
        simp only [bmem] at h
        simp only [mem_insert, mem_singleton,u,v]
        grind
      · exact (pairEq eq).elim
    · intro t ht
      obtain ⟨l,⟨eq,_⟩|⟨eq,h,_⟩⟩ := edge ht
      · exact (pairEq eq.symm).elim
      have e : i = l := by simp only [b,Fin.ext_iff] at eq ⊢; omega
      subst l
      exact mem_insert.mpr (.inl (bmem.mp h).symm)
  have forced : u ∈ hot pred σ D := by
    apply (mem_hot pred).mpr
    intro S hs
    refine ⟨a i,da,i,.inl ⟨rfl,?_⟩⟩
    by_cases e : x (b i) ∈ S
    · exact .inl e
    refine .inr (.inl ?_)
    by_contra g
    have eq := card_le_one_iff.mp hs.2 (mem_sdiff.mpr ⟨ux,e⟩) (mem_sdiff.mpr ⟨uy,g⟩)
    simp only [x,y,Fin.ext_iff] at eq
    omega
  rw [empty] at forced
  exact notMem_empty _ forced
end PeakCost

open PeakCost

open scoped Classical

theorem balanced_largest_peak_cost (k : ℕ) :
    ∃ (p : Fin (2*k+1) → Finset (Fin (4*k+2)) → Prop) (s : Fin (2*k+1))
      (σ : Fin (4*k+2) → Fin (2*k+1)),
    (∀ j X Y, X ⊆ Y → p j X → p j Y) ∧ (∀ X, ¬ p s X) ∧
    (∀ j, (bundle_of σ j).card = 2) ∧ (∀ j, j ≠ s → p j (bundle_of σ j)) ∧
    ∀ (τ : Fin (4*k+2) → Fin (2*k+1)) (D : Finset (Fin (2*k+1))),
      Peak (edges p τ) D → (∀ T, Peak (edges p τ) T → T ⊆ D) →
      hot p τ D = ∅ →
      (Finset.univ.filter fun i => (edges p τ i).Nonempty).card ≤ k := by
  let s : Slot k := ⟨2*k,by omega⟩
  refine ⟨pred,s,owner,fun j _ _ => mono_p j,?_,?_,?_,?_⟩
  · rintro X ⟨i,⟨h,_⟩|⟨h,_⟩⟩ <;> simp only [a,b,s,Fin.ext_iff] at h <;> omega
  · intro j
    rw [slots]
    have h : x j ≠ y j := by simp only [x,y,Ne,Fin.ext_iff]; omega
    simp [h]
  · intro j ne
    have lim : j.val < 2*k := by simp only [s,Ne,Fin.ext_iff] at ne; omega
    let i : Fin k := ⟨j.val/2,by omega⟩
    have eq : j = a i ∨ j = b i := by simp only [a,b,i,Fin.ext_iff]; omega
    rw [slots]
    refine ⟨i,?_⟩
    clear_value i
    rcases eq with rfl|rfl
    · exact .inl ⟨rfl,.inr (.inr (by simp))⟩
    · exact .inr ⟨rfl,by simp,by simp⟩
  · intro τ D pk big empty
    have sub : (univ.filter fun i => (edges pred τ i).Nonempty) ⊆ univ.image (@a k) := by
      intro j hj
      obtain ⟨t,ht⟩ := (mem_filter.mp hj).2
      obtain ⟨i,⟨h,_⟩ | ⟨_,hx,hy⟩⟩ := edge ht
      · exact mem_image.mpr ⟨i,mem_univ _,h.symm⟩
      exact (joined τ D pk big empty i ((bmem.mp hx).trans (bmem.mp hy).symm)).elim
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
