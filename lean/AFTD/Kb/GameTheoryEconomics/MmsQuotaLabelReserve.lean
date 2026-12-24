import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuotaObstructionBound

/-!
# mms_quota_label_reserve

Topic: fair_division   Node: 9a37209c6e56

Provenance: original. Related work: OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/reserve.md. Compare arXiv:2612.31277 §4 on the open problem and arXiv:2502.05141 §4.1 on three-agent mixed benchmarks.

Let ι and E be finite types with decidable equality, E nonempty, and |ι|≤|E|. Let α be any type of goods with decidable equality. Each row i in ι has one finite class C i j of goods for each label j in E, with the classes pairwise disjoint within the row. Each class has a positive natural quota r i j and size at least 2(r i j)−1. There exists a label choice p from ι to E such that for every sequence D of |ι|+1 pairwise disjoint finite sets of goods indexed by Fin (|ι|+1), there are an index j of D and pairwise disjoint sets A i, each contained in C i (p i), of size exactly r i (p i) and disjoint from D j. The chosen labels are fixed before D is given.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsReserve
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {C : ι → E → Finset α} {r : ι → E → ℕ} {L I : Finset ι}

def fits (C : ι → E → Finset α) (r : ι → E → ℕ) (L : Finset ι) (p : ι → E) (D : Finset α) :=
  ∀ X ⊆ L, (∑ i ∈ X, r i (p i)) ≤ (X.biUnion (fun i => C i (p i)) \ D).card

structure Ready (C : ι → E → Finset α) (r : ι → E → ℕ) (I L : Finset ι) (p : ι → E) : Prop where
  sub : L ⊆ I
  safe : stable L (fun i => C i (p i)) (fun i => r i (p i))
  order : ∀ i ∈ I \ L, ∀ j, fits C r L p (C i j) → ∀ l ∈ L, r l (p l) ≤ r i j

lemma join {p : ι → E} (h : Ready C r I L p) {i : ι} (a : i ∈ I \ L) (j : E)
    (size : 2*r i j ≤ (C i j).card+1) (b : fits C r L p (C i j))
    (low : ∀ u ∈ I \ L, ∀ v, fits C r L p (C u v) → r i j ≤ r u v) :
    Ready C r I (insert i L) (Function.update p i j) := by
  let q := Function.update p i j
  have e : q i = j := Function.update_self .. 
  have f (x) (m : x ∈ L) : q x = p x :=
    Function.update_of_ne (show x ≠ i from fun d => (mem_sdiff.mp a).2 (d ▸ m)) _ _
  have same (X) (s : X ⊆ L) :
      (∑ l ∈ X, r l (q l)) = (∑ l ∈ X, r l (p l)) ∧
      X.biUnion (fun l => C l (q l)) = X.biUnion (fun l => C l (p l)) := by
    refine ⟨sum_congr rfl (fun l m => by rw [f _ (s m)]),?_⟩
    ext y
    simp only [mem_biUnion]
    exact exists_congr fun l => and_congr_right fun m => by rw [f _ (s m)]
  change Ready C r I _ q
  refine ⟨insert_subset (mem_sdiff.mp a).1 h.sub,?_,?_⟩
  · intro X s l ml
    by_cases m : i ∈ X
    · let Z := X.erase i
      have z : Z ⊆ L := by
        intro x u
        obtain ⟨d,w⟩ := mem_erase.mp u
        exact (mem_insert.mp (s w)).resolve_left d
      have close : r l (q l) ≤ r i j := by
        rcases mem_insert.mp (s ml) with d|d
        · rw [d,e]
        rw [f l d]
        exact h.order _ a _ b l d
      have erase : X = insert i Z := (insert_erase m).symm
      have large := b Z z
      have ni : i ∉ Z := notMem_erase _ _
      simp only [erase,sum_insert ni,biUnion_insert,e,(same Z z).1,(same Z z).2]
      rw [union_comm,←card_sdiff_add_card]
      omega
    have g : X ⊆ L := by
      intro x u
      exact (mem_insert.mp (s u)).resolve_left (by rintro rfl; contradiction)
    simp only [(same X g).1,(same X g).2,f _ (g ml)]
    exact h.safe X g l ml
  intro u m v g l w
  have old : u ∈ I \ L := mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,
    fun s => (mem_sdiff.mp m).2 (mem_insert_of_mem s)⟩
  have t : fits C r L p (C u v) := by
    intro X z
    have y := g X (z.trans (subset_insert _ _))
    rw [(same X z).1,(same X z).2] at y
    exact y
  rcases mem_insert.mp w with d|d
  · rw [d,e]
    exact low _ old _ t
  rw [f _ d]
  exact h.order u old v t l d
end
end MmsReserve

namespace MmsReserve
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {C : ι → E → Finset α} {r : ι → E → ℕ} {I : Finset ι}

lemma grow [Fintype E] {L : Finset ι} (hcard : I.card ≤ Fintype.card E)
    (pos : ∀ i ∈ I, ∀ j, 0 < r i j)
    (size : ∀ i ∈ I, ∀ j, 2*r i j ≤ (C i j).card+1)
    (dis : ∀ i ∈ I, Pairwise fun j k => Disjoint (C i j) (C i k))
    (p : ι → E) (h : Ready C r I L p) :
    ∃ q : ι → E, stable I (fun i => C i (q i)) (fun i => r i (q i)) := by
  by_cases e : I ⊆ L
  · obtain rfl := Subset.antisymm e h.sub
    exact ⟨p,h.safe⟩
  obtain ⟨a,ha,n⟩ := not_subset.mp e
  have lt := (card_lt_card (show L ⊂ I from ⟨h.sub,e⟩)).trans_le hcard
  obtain ⟨b,_,ok⟩ := miss h.safe (fun i s => pos _ (h.sub s) _) univ (C a)
    (fun _ _ _ _ m => dis _ ha m) (by simpa)
  let B := ((I \ L) ×ˢ (univ : Finset E)).filter fun u => fits C r L p (C u.1 u.2)
  obtain ⟨⟨i,j⟩,x,low⟩ := exists_min_image B (fun u => r u.1 u.2)
    ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨ha,n⟩,mem_univ _⟩,ok⟩⟩
  obtain ⟨g,m⟩ := mem_filter.mp x
  have a' : i ∈ I \ L := (mem_product.mp g).1
  have best (u) (z : u ∈ I \ L) (v) (f : fits C r L p (C u v)) : r i j ≤ r u v :=
    low (u,v) (mem_filter.mpr ⟨mem_product.mpr ⟨z,mem_univ _⟩,f⟩)
  exact grow hcard pos size dis _ (join h a' j (size i (mem_sdiff.mp a').1 j) m best)
termination_by I.card - L.card
decreasing_by
  have : i ∉ L := (mem_sdiff.mp a').2
  have s := card_lt_card (show L ⊂ I from ⟨h.sub,e⟩)
  rw [card_insert_of_notMem this]
  omega

lemma start [Fintype E] [Nonempty E] (hcard : I.card ≤ Fintype.card E)
    (pos : ∀ i ∈ I, ∀ j, 0 < r i j)
    (size : ∀ i ∈ I, ∀ j, 2*r i j ≤ (C i j).card+1)
    (dis : ∀ i ∈ I, Pairwise fun j k => Disjoint (C i j) (C i k)) :
    ∃ q : ι → E, stable I (fun i => C i (q i)) (fun i => r i (q i)) := by
  refine grow (L:=∅) hcard pos size dis (fun _ => Classical.arbitrary _) ?_
  refine ⟨empty_subset _,?_,fun _ _ _ _ _ w => (notMem_empty _ w).elim⟩
  exact fun _ s _ m => (notMem_empty _ (s m)).elim

end
end MmsReserve

namespace MmsReserve
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
lemma allocate [Fintype ι] (C : ι → Finset α) (r : ι → ℕ) (D : Finset α)
    (h : ∀ X ⊆ univ, (∑ i ∈ X, r i) ≤ (X.biUnion C \ D).card) :
    ∃ A : ι → Finset α, (∀ i, A i ⊆ C i ∧ (A i).card = r i ∧ Disjoint (A i) D) ∧
      Pairwise fun i j => Disjoint (A i) (A j) := by
  let B (x : Σ i, Fin (r i)) := C x.1 \ D
  have hall (s : Finset (Σ i, Fin (r i))) : s.card ≤ (s.biUnion B).card := by
    let X := s.image Sigma.fst
    have cap : s ⊆ X.sigma (fun i => (univ : Finset (Fin (r i)))) := by
      intro x m
      exact mem_sigma.mpr ⟨mem_image_of_mem _ m,mem_univ _⟩
    have v := card_le_card cap
    rw [card_sigma] at v
    simp only [card_univ,Fintype.card_fin] at v
    refine (v.trans (h X (subset_univ _))).trans (card_le_card ?_)
    intro a m
    obtain ⟨e,d⟩ := mem_sdiff.mp m
    obtain ⟨i,mi,k⟩ := mem_biUnion.mp e
    obtain ⟨x,mx,rfl⟩ := mem_image.mp mi
    exact mem_biUnion.mpr ⟨x,mx,mem_sdiff.mpr ⟨k,d⟩⟩
  obtain ⟨f,inj,g⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  let A (i : ι) := univ.image fun l : Fin (r i) => f ⟨i,l⟩
  refine ⟨A,?_,?_⟩
  · intro i
    have sub : A i ⊆ C i \ D := by
      intro a m
      obtain ⟨l,_,rfl⟩ := mem_image.mp m
      exact g ⟨i,l⟩
    have u : Function.Injective (fun l : Fin (r i) => f ⟨i,l⟩) :=
      fun a b e => eq_of_heq (Sigma.mk.inj (inj e)).2
    exact ⟨sub.trans sdiff_subset,by unfold A; rw [card_image_of_injective _ u,card_univ,Fintype.card_fin],
      Disjoint.mono_left sub sdiff_disjoint⟩
  intro i j n
  apply disjoint_left.mpr
  intro a u v
  obtain ⟨b,_,rfl⟩ := mem_image.mp u
  obtain ⟨c,_,w⟩ := mem_image.mp v
  exact n (congrArg Sigma.fst (inj w.symm))
end
end MmsReserve

theorem mms_quota_label_reserve {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
    [Fintype ι] [Fintype E] [Nonempty E]
    (C : ι → E → Finset α) (r : ι → E → ℕ) :
    Fintype.card ι ≤ Fintype.card E →
    (∀ i j, 0 < r i j) →
    (∀ i j, 2*r i j ≤ (C i j).card+1) →
    (∀ i, Pairwise fun j k => Disjoint (C i j) (C i k)) →
    ∃ p : ι → E, ∀ D : Fin (Fintype.card ι+1) → Finset α,
      (Pairwise fun j k => Disjoint (D j) (D k)) →
      ∃ (j : Fin (Fintype.card ι+1)) (A : ι → Finset α),
        (∀ i, A i ⊆ C i (p i) ∧ (A i).card = r i (p i) ∧ Disjoint (A i) (D j)) ∧
        Pairwise fun i l => Disjoint (A i) (A l) := by
  intro many pos size dis
  obtain ⟨p,h⟩ := MmsReserve.start (I:=Finset.univ)
    (C:=C) (r:=r) (by simpa) (fun i _ => pos i) (fun i _ => size i) (fun i _ => dis i)
  refine ⟨p,?_⟩
  intro D g
  obtain ⟨j,_,m⟩ := MmsReserve.miss h (fun i _ => pos i (p i)) Finset.univ D
    (fun _ _ _ _ n => g n) (by simp)
  exact ⟨j,MmsReserve.allocate _ _ (D j) m⟩
