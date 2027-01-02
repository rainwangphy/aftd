import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBloomTwo
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_bloom_count

Topic: combinatorics   Node: 907f29b7c392

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

Let S,X be two label sets. If in each row of G the letters of X have at most two different sets of predecessors in S, the number of orders of S union X used by G is at most the number of its X orders times 2^(|S|²) times 2^|S| times 2^|S| times (|X|+1).
-/

set_option maxHeartbeats 1300000
open UBound Finset UPoint
namespace UBloom
variable {n : ℕ}

private lemma count_mono (a : Word n) (S : Pool n) {x y : Fin n}
    (xy : pos a x ≤ pos a y) : profile a S x ⊆ profile a S y := by
  intro i hi
  obtain ⟨is, ix⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨is, ix.trans_le xy⟩

private lemma count_ends (a : Word n) (S X : Pool n)
    (small : (X.image (profile a S)).card ≤ 2) :
    ∃ A B : Pool n, A ⊆ S ∧ B ⊆ S ∧ ∀ x ∈ X, A ⊆ profile a S x ∧
      (profile a S x = A ∨ profile a S x = B) := by
  by_cases hX : X.Nonempty
  · obtain ⟨u,hu,low⟩ := X.exists_min_image (pos a) hX
    obtain ⟨v,hv,high⟩ := X.exists_max_image (pos a) hX
    refine ⟨profile a S u, profile a S v, filter_subset _ _, filter_subset _ _, ?_⟩
    intro x hx
    have ux := count_mono a S (low x hx)
    have xv := count_mono a S (high x hx)
    refine ⟨ux, ?_⟩
    by_contra! bad
    have uv : profile a S u ≠ profile a S v := by
      intro e
      rw [← e] at xv
      exact bad.1 (Subset.antisymm xv ux)
    have sub : ({profile a S x, profile a S u, profile a S v} : Finset (Pool n)) ⊆
        X.image (profile a S) := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_image_of_mem _ hx
      · exact mem_image_of_mem _ hu
      · exact mem_image_of_mem _ hv
    have contra := (card_le_card sub).trans small
    simp [bad.1,bad.2,uv] at contra
  exact ⟨∅,∅,empty_subset _,empty_subset _,fun x hx => (hX ⟨x,hx⟩).elim⟩

private lemma count_value (a : Word n) (S X A B : Pool n)
    (ends : ∀ x ∈ X, A ⊆ profile a S x ∧ (profile a S x = A ∨ profile a S x = B))
    (x : Fin n) (hx : x ∈ X) :
    profile a S x = if rk a X x < (X.filter fun y => profile a S y = A).card
      then A else B := by
  let L := X.filter fun y => profile a S y = A
  let P := X.filter fun y => pos a y < pos a x
  have first : profile a S x = A ↔ P.card < L.card := by
    constructor
    · intro h
      have sub : P ⊆ L := by
        intro y hy
        obtain ⟨hyX,lt⟩ := mem_filter.mp hy
        have s := count_mono a S lt.le
        rw [h] at s
        exact mem_filter.mpr ⟨hyX,Subset.antisymm s (ends y hyX).1⟩
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨x,mem_filter.mpr ⟨hx,h⟩,fun e => (lt_irrefl _) (mem_filter.mp e).2⟩)
    · intro lt
      by_contra ne
      apply lt.not_ge
      apply card_le_card
      intro y hy
      obtain ⟨hyX,e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hyX,lt_of_not_ge fun le => ?_⟩
      have s := count_mono a S le
      rw [e] at s
      exact ne (Subset.antisymm s (ends x hx).1)
  change profile a S x = if P.card < L.card then A else B
  split
  next h => exact first.mpr h
  next h => exact (ends x hx).2.resolve_left (mt first.mp h)

private lemma count_joint (a b : Word n) (S X : Pool n)
    (hs : Same a b S) (hx : Same a b X)
    (eq : ∀ x ∈ X, profile a S x = profile b S x) :
    Same a b (S ∪ X) := by
  have mixed (x : Fin n) (xs : x ∈ S) (y : Fin n) (yx : y ∈ X) :
      pos a x < pos a y ↔ pos b x < pos b y := by
    have h : x ∈ profile a S y ↔ x ∈ profile b S y := by rw [eq y yx]
    simpa only [profile,mem_filter,xs,true_and] using h
  intro x xx y yy
  rcases mem_union.mp xx with xs|xX <;> rcases mem_union.mp yy with ys|yX
  · exact hs x xs y ys
  · exact mixed x xs y yX
  · by_cases h : x = y
    · simp [h]
    have ax : pos a x ≠ pos a y := fun e => h (pos_inj a e)
    have bx : pos b x ≠ pos b y := fun e => h (pos_inj b e)
    have rev := mixed y ys x xX
    omega
  · exact hx x xX y yX

end UBloom
open UBloom

theorem ulam_bloom_count {n : ℕ} (S X : Pool n) (G : Fam n)
    (small : ∀ a ∈ G, (X.image (profile a S)).card ≤ 2) :
    (G.image (fun a => UPoint.read a (S ∪ X))).card ≤
      (G.image (fun a => UPoint.read a X)).card *
        (2^(S.card*S.card) * 2^S.card * 2^S.card * (X.card+1)) := by
  classical
  let L := G.image (fun a => UPoint.read a (S ∪ X))
  have reps : ∀ v : ↥L, ∃ a ∈ G, UPoint.read a (S ∪ X) = v.val :=
    fun v => mem_image.mp v.property
  choose a ha ea using reps
  choose A B ends using fun v : ↥L => count_ends (a v) S X (small _ (ha v))
  let R (w : Word n) := (S ×ˢ S).filter fun p => pos w p.1 < pos w p.2
  let k (v : ↥L) := (X.filter fun y => profile (a v) S y = A v).card
  let code (v : ↥L) := (UPoint.read (a v) X, (((R (a v),A v),B v),k v))
  let D := (G.image (fun w => UPoint.read w X)) ×ˢ
    ((((S ×ˢ S).powerset ×ˢ S.powerset) ×ˢ S.powerset) ×ˢ range (X.card+1))
  have bound : L.attach.card ≤ D.card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro v _
      have hk : k v ≤ X.card := card_le_card (filter_subset _ _)
      exact mem_product.mpr ⟨mem_image_of_mem (fun w => UPoint.read w X) (ha v),
        mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
          ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (ends v).1⟩,
          mem_powerset.mpr (ends v).2.1⟩,mem_range.mpr (Nat.lt_succ_of_le hk)⟩⟩
    intro u _ v _ eq
    simp only [code,Prod.mk.injEq] at eq
    obtain ⟨ex,⟨⟨er,eA⟩,eB⟩,ek⟩ := eq
    have sx : Same (a u) (a v) X := same_read ex
    have ss : Same (a u) (a v) S := by
      intro i hi j hj
      have h : (i,j) ∈ R (a u) ↔ (i,j) ∈ R (a v) := by rw [er]
      simpa only [R,mem_filter,mem_product,hi,hj,true_and] using h
    apply Subtype.ext
    rw [← ea u,← ea v]
    apply read_same
    refine count_joint _ _ S X ss sx ?_
    intro x hx
    have r : rk (a u) X x = rk (a v) X x := by
      unfold rk
      exact congrArg Finset.card (filter_congr fun y hy => sx y hy x hx)
    have value (w : ↥L) : profile (a w) S x =
        if rk (a w) X x < k w then A w else B w :=
      count_value (a w) S X (A w) (B w) (ends w).2.2 x hx
    rw [value u,value v,r,ek,eA,eB]
  simpa only [L,D,card_attach,card_product,card_powerset,card_range] using bound
