import AFTD.Prelude
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp

/-!
# ample_tight_cube

Topic: learning   Node: 06d0543bcf10

Provenance: helper lemma. OP-4774, IN-3779. Unlabeled compression in arXiv:2612.41877 Question 5.2. Projection extension after the OP-4584 obstruction. The source question has no prescribed projection. The tight-projection count is motivated by the same projection-bijection method as AmpleBlock.fiber_exact.

For a finite class C of Boolean words on a type X with decidable equality, let f be a decoder that covers each realized query by a subset of it of size at most d. Suppose on a query Y of size d+1 every pattern differing from p somewhere on Y is realized. Then for every message S contained in Y of size at most d, some position of Y outside S has f(S) different from p.
-/

namespace AmpleTight
open AmpleBlock Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]
def Tr (Y : Finset X) (v : X → Bool) : Finset X := Y.filter fun i => v i = true

lemma tr_eq {Y : Finset X} {u v : X → Bool} :
    Tr Y u = Tr Y v ↔ matchAt Y u v := by
  constructor
  · intro e i hi
    have eq : u i = true ↔ v i = true := by
      simpa [Tr,hi] using (show i ∈ Tr Y u ↔ i ∈ Tr Y v by rw [e])
    cases a : u i <;> cases b : v i <;> simp_all only [Bool.false_eq_true,iff_true,
      true_iff]
  · intro h
    ext i
    by_cases hi : i ∈ Y
    · simp [Tr,hi,h _ hi]
    simp [Tr,hi]

def Good (C : Finset (X → Bool)) (d : ℕ) (f : Finset X → X → Bool) : Prop :=
  ∀ v ∈ C, ∀ Y : Finset X, ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ d ∧ matchAt Y (f S) v

def Tight (C : Finset (X → Bool)) (Y : Finset X) (p : X → Bool) : Prop :=
  ∀ T ⊆ Y, T ≠ Tr Y p → ∃ v ∈ C, Tr Y v = T

variable {C : Finset (X → Bool)} {d : ℕ} {f : Finset X → X → Bool}
variable {Y : Finset X} {p : X → Bool}

lemma count (hc : Good C d f) (hy : Y.card = d+1) (ht : Tight C Y p) :
    let U := Y.powerset.erase Y
    (∀ S ∈ U, Tr Y (f S) ≠ Tr Y p) ∧ Set.InjOn (fun S => Tr Y (f S)) ↑U := by
  let U := Y.powerset.erase Y
  let V := Y.powerset.erase (Tr Y p)
  let r := fun S => Tr Y (f S)
  have sub : V ⊆ U.image r := by
    intro T hT
    obtain ⟨ne,hm⟩ := mem_erase.mp hT
    obtain ⟨v,hv,eq⟩ := ht T (mem_powerset.mp hm) ne
    obtain ⟨S,sub,bd,h⟩ := hc v hv Y
    have sn : S ≠ Y := by rintro rfl; omega
    exact mem_image.mpr ⟨S,mem_erase.mpr ⟨sn,mem_powerset.mpr sub⟩,(tr_eq.mpr h).trans eq⟩
  have same : U.card = V.card := by
    have a : Y ∈ Y.powerset := mem_powerset.mpr (Subset.refl _)
    have b : Tr Y p ∈ Y.powerset := mem_powerset.mpr (filter_subset _ _)
    exact (card_erase_of_mem a).trans (card_erase_of_mem b).symm
  have eq : V = U.image r := eq_of_subset_of_card_le sub (card_image_le.trans same.le)
  constructor
  · intro S hs
    have h : r S ∈ V := eq.symm ▸ mem_image_of_mem r hs
    exact (mem_erase.mp h).1
  · exact card_image_iff.mp (show (U.image r).card = U.card from (congrArg Finset.card eq).symm.trans same.symm)

end
end AmpleTight

namespace AmpleTight
open Finset AmpleBlock
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]
variable {C : Finset (X → Bool)} {d : ℕ} {f : Finset X → X → Bool}
variable {Y : Finset X} {p : X → Bool}

lemma full_query (hc : Good C d f) (_hy : Y.card = d+1) (ht : Tight C Y p)
    {Q : Finset X} (hq : Q ⊆ Y) (ne : ∃ i ∈ Y, i ∉ Q) :
    Function.Bijective (fun s : ↥Q.powerset => (fun i : Q => f s.val i.val)) := by
  have eq : Fintype.card ↥Q.powerset = Fintype.card (Q → Bool) := by simp
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,eq⟩
  intro w
  obtain ⟨i,hi,iq⟩ := ne
  let u : X → Bool := fun j => if h : j ∈ Q then w ⟨j,h⟩ else !(p j)
  have hu : Tr Y u ≠ Tr Y p := by
    intro e
    have he := tr_eq.mp e i hi
    simp [u,iq] at he
  obtain ⟨v,hv,e⟩ := ht (Tr Y u) (filter_subset _ _) hu
  obtain ⟨S,sub,_,sv⟩ := hc v hv Q
  refine ⟨⟨S,mem_powerset.mpr sub⟩,?_⟩
  funext j
  exact (sv _ j.property).trans ((tr_eq.mp e j (hq j.property)).trans (by simp [u]))

lemma no_hole (hc : Good C d f) (hy : Y.card = d+1) (ht : Tight C Y p)
    {S : Finset X} (sy : S ⊆ Y) (sd : S.card ≤ d) :
    ∃ i ∈ Y, i ∉ S ∧ f S i ≠ p i := by
  by_contra! wrong
  let H := (Y.powerset.erase Y).filter fun T => matchAt (Y \ S) (f T) p
  have sn : S ≠ Y := by rintro rfl; omega
  have sh : S ∈ H := mem_filter.mpr ⟨mem_erase.mpr ⟨sn,mem_powerset.mpr sy⟩,
    fun i hi => wrong i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2⟩
  have hsub : ∀ T ∈ H, T ⊆ Y := fun _ h =>
    mem_powerset.mp (mem_erase.mp (mem_filter.mp h).1).2
  obtain ⟨miss,inj⟩ := count hc hy ht
  have upper : H.card ≤ (S.powerset.erase (Tr S p)).card := by
    apply card_le_card_of_injOn (fun T => Tr S (f T))
    · intro T h
      obtain ⟨tm,te⟩ := mem_filter.mp h
      refine mem_erase.mpr ⟨?_,mem_powerset.mpr (filter_subset _ _)⟩
      intro e
      apply miss T tm
      apply tr_eq.mpr
      intro i hi
      by_cases si : i ∈ S
      · exact tr_eq.mp e i si
      exact te i (mem_sdiff.mpr ⟨hi,si⟩)
    · intro T h U k e
      obtain ⟨tm,te⟩ := mem_filter.mp h
      obtain ⟨um,ue⟩ := mem_filter.mp k
      apply inj tm um
      apply tr_eq.mpr
      intro i hi
      by_cases si : i ∈ S
      · exact tr_eq.mp e i si
      have qi := mem_sdiff.mpr ⟨hi,si⟩
      exact (te i qi).trans (ue i qi).symm
  have sizes : ∀ R : Finset X, R ⊂ S →
      (H.filter fun T => T ∩ S ⊆ R).card = R.powerset.card := by
    intro R rs
    let Q := (Y \ S) ∪ R
    have ry := rs.1.trans sy
    have qy : Q ⊆ Y := union_subset sdiff_subset ry
    have ne : ∃ i ∈ Y, i ∉ Q := by
      obtain ⟨i,hi,ni⟩ := not_subset.mp rs.2
      exact ⟨i,sy hi,fun h => (mem_union.mp h).elim (fun t => (mem_sdiff.mp t).2 hi) ni⟩
    have bij := full_query hc hy ht qy ne
    have sub : ∀ T ∈ H.filter (fun T => T ∩ S ⊆ R), T ⊆ Q := by
      intro T h i hi
      obtain ⟨th,tr⟩ := mem_filter.mp h
      by_cases si : i ∈ S
      · exact mem_union_right _ (tr (mem_inter.mpr ⟨hi,si⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨hsub _ th hi,si⟩)
    refine card_bij (fun T _ => Tr R (f T)) (fun _ _ => mem_powerset.mpr (filter_subset _ _)) ?_ ?_
    · intro T h U k e
      have st := mem_powerset.mpr (sub _ h)
      have su := mem_powerset.mpr (sub _ k)
      suffices (⟨T,st⟩ : ↥Q.powerset) = ⟨U,su⟩ from congrArg Subtype.val this
      apply bij.1
      funext i
      rcases mem_union.mp i.property with t|t
      · exact ((mem_filter.mp (mem_filter.mp h).1).2 i t).trans
          ((mem_filter.mp (mem_filter.mp k).1).2 i t).symm
      exact tr_eq.mp e i t
    · intro W hw
      let v : Q → Bool := fun i => if i.val ∈ R then decide (i.val ∈ W) else p i.val
      obtain ⟨⟨T,tq⟩,eq⟩ := bij.2 v
      have ty := (mem_powerset.mp tq).trans qy
      have tn : T ≠ Y := by
        obtain ⟨i,hiy,ni⟩ := ne
        intro e
        exact ni (mem_powerset.mp tq (e.symm ▸ hiy))
      have tv : ∀ i, ∀ hi : i ∈ Q, f T i = v ⟨i,hi⟩ :=
        fun i hi => congrFun eq ⟨i,hi⟩
      refine ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨tn,mem_powerset.mpr ty⟩,?_⟩,?_⟩,?_⟩
      · intro i hi
        have nr : i ∉ R := fun h => (mem_sdiff.mp hi).2 (rs.1 h)
        simpa [v,nr] using tv i (mem_union_left _ hi)
      · intro i hi
        obtain ⟨it,ism⟩ := mem_inter.mp hi
        exact (mem_union.mp (mem_powerset.mp tq it)).resolve_left (fun h => (mem_sdiff.mp h).2 ism)
      · ext i
        by_cases ir : i ∈ R
        · have e : f T i = decide (i ∈ W) := by simpa [v,ir] using tv i (mem_union_right _ ir)
          simp [Tr,ir,e]
        have iw : i ∉ W := fun hi => ir (mem_powerset.mp hw hi)
        simp [Tr,ir,iw]
  let n := fun R : Finset X => (H.filter fun T => T ∩ S = R).card
  have fibers : ∀ R : Finset X, R ⊂ S → n R = 1 := by
    intro R
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      intro rs
      have hsum : ∑ U ∈ R.powerset, n U = R.powerset.card := by
        unfold n
        rw [Finset.sum_card_fiberwise_eq_card_filter, ← sizes R rs]
        congr 1
        ext T
        simp only [mem_filter,mem_powerset]
      have hproper : ∑ U ∈ R.powerset.erase R, n U = (R.powerset.erase R).card := by
        have h : ∀ U ∈ R.powerset.erase R, n U = 1 := by
          intro U hu
          obtain ⟨h1,h2⟩ := mem_erase.mp hu
          have ur := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h2,h1⟩
          exact ih U ur (lt_trans ur rs)
        simpa only [Nat.mul_one] using sum_const_nat h
      have self : R ∈ R.powerset := mem_powerset.mpr Subset.rfl
      rw [← sum_erase_add R.powerset n self,hproper] at hsum
      exact Nat.add_left_cancel (hsum.trans (card_erase_add_one self).symm)
  have hpos : 1 ≤ n S := card_pos.mpr ⟨S,mem_filter.mpr ⟨sh,inter_self _⟩⟩
  have tot : ∑ T ∈ S.powerset, n T = H.card := by
    unfold n
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (filter_true_of_mem fun _ _ => mem_powerset.mpr inter_subset_right)
  have ss : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
  have hv : Tr S p ∈ S.powerset := mem_powerset.mpr (filter_subset _ _)
  have ones : ∑ U ∈ S.powerset.erase S, n U = (S.powerset.erase S).card := by
    have fn : ∀ U ∈ S.powerset.erase S, n U = 1 := by
      intro U hu
      obtain ⟨h1,h2⟩ := mem_erase.mp hu
      exact fibers U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h2,h1⟩)
    simpa only [Nat.mul_one] using sum_const_nat fn
  rw [← sum_erase_add S.powerset n ss,ones,card_erase_of_mem ss] at tot
  rw [card_erase_of_mem hv] at upper
  omega
end
end AmpleTight

theorem ample_tight_cube {X : Type*} [DecidableEq X]
    (C : Finset (X → Bool)) (d : ℕ) (f : Finset X → X → Bool)
    (hc : ∀ v ∈ C, ∀ Y : Finset X, ∃ S : Finset X,
      S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, f S i = v i)
    (Y : Finset X) (hy : Y.card = d+1) (p : X → Bool)
    (ht : ∀ w : X → Bool, (∃ i ∈ Y, w i ≠ p i) → ∃ v ∈ C, ∀ i ∈ Y, v i = w i)
    (S : Finset X) (sy : S ⊆ Y) (sd : S.card ≤ d) :
    ∃ j ∈ Y, j ∉ S ∧ f S j ≠ p j := by
  classical
  apply AmpleTight.no_hole (C := C) hc hy _ sy sd
  intro T ty ne
  let w : X → Bool := fun i => decide (i ∈ T)
  have eq : AmpleTight.Tr Y w = T := by
    ext i
    simp [AmpleTight.Tr,w, and_iff_right_of_imp (show i ∈ T → i ∈ Y from fun h => ty h)]
  have diff : ∃ i ∈ Y, w i ≠ p i := by
    by_contra! h
    exact ne (eq.symm.trans (AmpleTight.tr_eq.mpr h))
  obtain ⟨v,hv,e⟩ := ht w diff
  exact ⟨v,hv,(AmpleTight.tr_eq.mpr e).trans eq⟩
