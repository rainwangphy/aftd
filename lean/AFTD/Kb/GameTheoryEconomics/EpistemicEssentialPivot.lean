import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ReefxWithOnePossibleEnvy
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epistemic_essential_pivot

Topic: fair_division   Node: 6c87960129bf

Provenance: helper lemma. OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Rank a set by the best refined score of an inclusion-minimal subset attaining its value. Use the blocked-pair optimum for this monotone rank. Positive disjoint supports have distinct scores, so every deletion from the high side destroys the best support. Rebalance the complement for b.

For three monotone valuations a,b,c on m goods, suppose no ordinary EFX allocation exists. There are two partitions Q,H,K and Q,P,C. In the first c accepts Q, b accepts both H and K, and a weakly prefers H to K. In the second a accepts both P and Q, b accepts C, and a weakly prefers Q to P. Every single deletion from Q strictly lowers its a-value, yet some such deletion beats H for a. Whenever the exterior of Q is divided into U,V with b accepting V, the a-value of U is at most that of P. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace EpistemicSupport
open EpistemicTriple Finset
open scoped Classical
variable {m : ℕ} {a b c : Row m} {S T U V : Bag m}

def Core (a : Row m) (S : Bag m) : Prop :=
  ∀ g ∈ S, a (S.erase g) < a S

lemma attain (ha : is_monotone_valuation a) (S : Bag m) :
    ∃ U ⊆ S, Core a U ∧ a U = a S := by
  let L := S.powerset.filter (fun T => a T = a S)
  obtain ⟨U,h,lo⟩ := exists_min_image L card ⟨S,by simp [L]⟩
  obtain ⟨u,e⟩ := mem_filter.mp h
  have sub := mem_powerset.mp u
  refine ⟨U,sub,?_,e⟩
  intro g hg
  apply lt_of_le_of_ne (ha.2 _ _ (erase_subset _ _))
  intro eq
  exact (card_erase_lt_of_mem hg).not_ge (lo _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),eq.trans e⟩))

noncomputable def pool (a : Row m) (S : Bag m) : Finset (Bag m) :=
  S.powerset.filter (Core a)

lemma best (ha : is_monotone_valuation a) (S : Bag m) :
    ∃ U ⊆ S, Core a U ∧ a U = a S ∧ ∀ V ⊆ S, Core a V → score a V ≤ score a U := by
  obtain ⟨V,v,hv,ve⟩ := attain ha S
  obtain ⟨U,h,hi⟩ := exists_max_image (pool a S) (score a)
    ⟨V,mem_filter.mpr ⟨mem_powerset.mpr v,hv⟩⟩
  obtain ⟨s,u⟩ := mem_filter.mp h
  have sub := mem_powerset.mp s
  have bound (T) (t : T ⊆ S) (g : Core a T) := hi T (mem_filter.mpr ⟨mem_powerset.mpr t,g⟩)
  exact ⟨U,sub,u,le_antisymm (ha.2 _ _ sub) (ve ▸ value (bound V v hv)),bound⟩

noncomputable def lower (a : Row m) (U : Bag m) :=
  univ.filter fun T => score a T ≤ score a U
noncomputable def rank (a : Row m) (S : Bag m) : ℝ :=
  ((pool a S).biUnion (lower a)).card

lemma rank_eq (sub : U ⊆ S) (e : Core a U)
    (h : ∀ T ⊆ S, Core a T → score a T ≤ score a U) :
    rank a S = ((lower a U).card : ℝ) := by
  have eq : (pool a S).biUnion (lower a) = lower a U := by
    ext X
    constructor
    · intro hx
      obtain ⟨T,ht,tx⟩ := mem_biUnion.mp hx
      obtain ⟨t,u⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp tx).2.trans (h _ (mem_powerset.mp t) u)⟩
    · intro hx
      exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨mem_powerset.mpr sub,e⟩,hx⟩
  unfold rank
  rw [eq]

lemma ordered (le : score a U < score a V) : (lower a U).card < (lower a V).card := by
  apply card_lt_card
  refine ⟨fun X h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.trans le.le⟩,?_⟩
  intro sub
  exact le.not_ge (mem_filter.mp (sub (show V ∈ lower a V from
    mem_filter.mpr ⟨mem_univ _,le_rfl⟩))).2

lemma monorank (a : Row m) : is_monotone_valuation (rank a) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  intro S T h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro X hx
  obtain ⟨U,hu,ux⟩ := mem_biUnion.mp hx
  obtain ⟨u,e⟩ := mem_filter.mp hu
  exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp u).trans h),e⟩,ux⟩

lemma respect (ha : is_monotone_valuation a) (h : rank a S ≤ rank a T) : a S ≤ a T := by
  obtain ⟨U,u,eu,ue,hu⟩ := best ha S
  obtain ⟨V,v,ev,ve,hv⟩ := best ha T
  rw [rank_eq u eu hu,rank_eq v ev hv] at h
  rw [← ue,← ve]
  exact value (le_of_not_gt fun g => (ordered g).not_ge (Nat.cast_le.mp h))

lemma trim (ha : is_monotone_valuation a)
    (ds : Disjoint S T) (ge : rank a S ≤ rank a T)
    (pos : a ∅ < a T)
    (small : ∀ g ∈ T, score (rank a) (T.erase g) < score (rank a) S) :
    Core a T := by
  obtain ⟨U,u,eu,ue,hu⟩ := best ha S
  obtain ⟨V,v,ev,ve,hv⟩ := best ha T
  rw [rank_eq u eu hu,rank_eq v ev hv] at ge
  have lt : score a U < score a V := by
    refine lt_of_le_of_ne (le_of_not_gt fun l => (ordered l).not_ge (Nat.cast_le.mp ge)) ?_
    intro eq
    have uv := same eq
    have em : V = ∅ := eq_empty_of_forall_notMem (fun x hx =>
      disjoint_left.mp ds (u (uv.symm ▸ hx)) (v hx))
    exact pos.ne (em ▸ ve)
  by_cases e : T ⊆ V
  · rwa [Subset.antisymm e v]
  obtain ⟨g,hg,ng⟩ := not_subset.mp e
  have sub : V ⊆ T.erase g :=
    fun x hx => mem_erase.mpr ⟨fun ex => ng (ex ▸ hx),v hx⟩
  have hi : ∀ W ⊆ T.erase g, Core a W → score a W ≤ score a V :=
    fun W w => hv _ (w.trans (erase_subset _ _))
  have low := value (small g hg).le
  rw [rank_eq sub ev hi,rank_eq u eu hu] at low
  exact False.elim ((ordered lt).not_ge (Nat.cast_le.mp low))

lemma active (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c) :
    ∃ P Q C, Split P Q C ∧ Seat b C P Q ∧ a ∅ < a P ∧ a ∅ < a Q := by
  obtain ⟨P,Q,C,s,p,_,w,_,le,⟨H,K,d,h,k⟩,bestQ⟩ := epistemic_blocked_pair a b c ha hb hc no
  have t := switch ha hc no le bestQ d h k
  have pos : a ∅ < a P := by
    by_contra! bad
    have safe (X : Bag m) : Safe a X Q :=
      fun g hg => (p.1 g hg).trans (bad.trans (ha.2 _ _ (empty_subset _)))
    rcases le_total (a H) (a K) with ge|ge
    · exact no ⟨K,H,Q,d.swap,⟨Safe.of_ge ha ge,safe _⟩,h,t.flip⟩
    · exact no ⟨H,K,Q,d,⟨Safe.of_ge ha ge,safe _⟩,k,t⟩
  exact ⟨P,Q,C,s,w,pos,pos.trans_le le⟩

lemma optimal (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c) :
    ∃ P Q C, Split P Q C ∧ Seat a P Q C ∧ Seat a Q P C ∧ Seat b C P Q ∧
      a P ≤ a Q ∧ Core a Q ∧
      (∃ H K, Split H K Q ∧ Seat b H K Q ∧ Seat b K H Q) ∧
      (∀ H K, Split H K Q → Seat b K H Q → a H ≤ a P) := by
  obtain ⟨P,Q,C,s,w,le,hi,small⟩ := optimum (rank a) b hb
  have plus : a ∅ < a P := by
    obtain ⟨I,J,L,d,t,i,j⟩ := active ha hb hc no
    rcases min_le_iff.mp (hi _ _ _ d t) with h|h
    · exact i.trans_le (respect ha (value h))
    · exact j.trans_le (respect ha (value h))
  have pq : a P ≤ a Q := respect ha (value le)
  have ne : score (rank a) P < score (rank a) Q := by
    apply lt_of_le_of_ne le
    intro eq
    have e := same eq
    have em : P = ∅ := eq_empty_of_forall_notMem fun x hx => (s x).2.1 hx (e ▸ hx)
    exact plus.ne (by rw [em])
  have lo (g) (hg : g ∈ Q) : score (rank a) (Q.erase g) < score (rank a) P := by
    by_contra! bad
    have d := s.last.swap.shift hg
    have z : Seat b (insert g C) P (Q.erase g) := by
      have inc := hb.2 _ _ (subset_insert g C)
      exact ⟨fun x hx => (w.1 x hx).trans inc,
        fun x hx => (Safe.smaller hb w.2 (erase_subset g Q) x hx).trans inc⟩
    exact (Nat.add_lt_add_left (card_erase_lt_of_mem hg) _).not_ge
      (small _ _ _ d.swap.last z (le_min le_rfl bad))
  have core := trim ha (disjoint_left.mpr (fun x hx => (s x).2.1 hx))
    (value le) (plus.trans_le pq) lo
  have pc : Safe a P C := by
    intro g hg
    apply respect ha
    by_contra! gt
    obtain ⟨U,V,W,d,z,t⟩ := any_favorite (rank a) b hb (s.shift hg)
      (strict (monorank a) (ssubset_insert (s.free hg))) ne (higher gt)
    exact (hi _ _ _ d z).not_gt t
  have p : Seat a P Q C := ⟨fun g h => respect ha (value (lo g h).le),pc⟩
  have q : Seat a Q P C := ⟨Safe.of_ge ha pq,fun g hg => (pc g hg).trans pq⟩
  have dom := (block hb hc no s p q (Or.inl w)).1
  refine ⟨P,Q,C,s,p,q,w,pq,core,high_rest (monorank a) hb s ne dom hi,?_⟩
  intro H K d z
  exact respect ha (value ((min_le_iff.mp (hi _ _ _ d.last z)).resolve_right ne.not_ge))

end EpistemicSupport
open EpistemicTriple EpistemicSupport Finset

theorem epistemic_essential_pivot {m : ℕ} (a b c : Row m)
    (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c) :
    ∃ Q H K P C, Split Q H K ∧ Seat c Q H K ∧ Seat b K Q H ∧ Seat b H Q K ∧
      a K ≤ a H ∧ Split Q P C ∧ Seat a P Q C ∧ Seat a Q P C ∧ Seat b C P Q ∧
      a P ≤ a Q ∧ (∀ g ∈ Q, a (Q.erase g) < a Q) ∧
      (∃ g ∈ Q, a H < a (Q.erase g)) ∧
      (∀ U V, Split U V Q → Seat b V U Q → a U ≤ a P) := by
  obtain ⟨P,Q,C,s,p,q,w,le,core,⟨H,K,d,h,k⟩,bestQ⟩ := optimal ha hb hc no
  have t := switch ha hc no le bestQ d h k
  have low (X Y) (r : Split X Y Q) (y : Seat b Y X Q) (z : Seat c Q X Y)
      (l : a Y ≤ a X) : ∃ g ∈ Q, a X < a (Q.erase g) := by
    by_contra! bad
    exact no ⟨X,Y,Q,r,⟨Safe.of_ge ha l,bad⟩,y,z⟩
  rcases le_total (a K) (a H) with u|u
  · exact ⟨Q,H,K,P,C,d.last.swap,t,k.flip,h.flip,u,s.swap,p,q,w,le,core,
      low H K d k t u,bestQ⟩
  · exact ⟨Q,K,H,P,C,d.last.swap.last,t.flip,h.flip,k.flip,u,s.swap,p,q,w,le,core,
      low K H d.swap h t.flip u,bestQ⟩
