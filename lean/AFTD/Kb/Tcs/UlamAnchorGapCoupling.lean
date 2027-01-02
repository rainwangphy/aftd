import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamInsertionCardBound

/-!
# ulam_anchor_gap_coupling

Topic: combinatorics   Node: 5b8f86494f9c

Provenance: helper lemma. IN-3898, OP-4544. Helper toward ulam_three_regular_slices, see state/campaigns/ulam_anticode_conjecture/slices.md and finite-priorities.md. Adapt the rank argument and reuse the chain and cut bounds of ulam_insertion_card_bound, based on the opposite-order partition of arXiv:2612.40620 Lemma 2.1. Main question arXiv:2403.02276 Conjecture 1.

Suppose the common subsequence length of two anchor orders is at most d, with d at least two. There is an integer coupling with the same positive sum at each gap on each side, supported positively on exactly the gap pairs where inserting a new label cannot extend a common d-set in the same way. Moreover, partition the anchors into d classes in opposite orders. There is also a colored coupling positive exactly for a color with complementary prefix counts. For such a color each of its anchors lies before just one of the gaps. Any nonempty rectangle I by J missing all colored edges satisfies |I|+|J|+d ≤ n+2.
-/

set_option maxHeartbeats 1200000
namespace UGap
open UBound Finset
open scoped Classical
noncomputable section
variable {n d : ℕ}
abbrev Gap (n : ℕ) := Fin (n+1)
def seg (a : Word n) (i : Gap n) : Pool n :=
  univ.filter fun x => pos a x < i.val
def fiber (r : Fin n → ℕ) (c : ℕ) : Pool n :=
  univ.filter fun x => r x = c
def edge (a b : Word n) (r : Fin n → ℕ) (i j : Gap n) (c : ℕ) : Prop :=
  (seg a i ∩ fiber r c).card + (seg b j ∩ fiber r c).card = (fiber r c).card
def Ranked (a b : Word n) (d : ℕ) (r : Fin n → ℕ) : Prop :=
  (∀ x, r x < d) ∧ ∀ x y, r x = r y → pos a x < pos a y → pos b y < pos b x


lemma ranks (a b : Word n) (h : ulam_lcs n a b ≤ d) :
    ∃ r : Fin n → ℕ, Ranked a b d r := by
  let P (x : Fin n) : Pool n :=
    univ.filter fun z => pos a z < pos a x ∧ pos b z < pos b x
  let r (x : Fin n) := (P x).card - UBound.dist a b (P x)
  have chain_bound {S T : Pool n} (sub : S ⊆ T) (ch : Same a b S) :
      S.card ≤ T.card - UBound.dist a b T := by
    have agree : Same a b (T \ (T \ S)) := by
      refine ch.mono ?_
      intro z hz
      obtain ⟨zt, hn⟩ := mem_sdiff.mp hz
      by_contra zn
      exact hn (mem_sdiff.mpr ⟨zt, zn⟩)
    have hd := dist_le agree
    rw [card_sdiff_of_subset sub] at hd
    have := card_le_card sub
    omega
  have extend (x : Fin n) (T : Pool n) (hx : x ∈ T) (hs : P x ⊆ T) :
      r x < T.card - UBound.dist a b T := by
    obtain ⟨D, sub, ed, hchain⟩ := deletion a b (P x)
    have lt (y : Fin n) (hy : y ∈ P x \ D) :
        pos a y < pos a x ∧ pos b y < pos b x :=
      (mem_filter.mp (mem_sdiff.mp hy).1).2
    have hn : x ∉ P x \ D := fun hh => lt_irrefl _ (lt x hh).1
    have ch : Same a b (insert x (P x \ D)) := by
      intro i hi j hj
      rcases mem_insert.mp hi with hi | hi
      · subst i
        rcases mem_insert.mp hj with hj | hj
        · subst j
          simp
        exact iff_of_false (lt j hj).1.asymm (lt j hj).2.asymm
      rcases mem_insert.mp hj with hj | hj
      · subst j
        exact iff_of_true (lt i hi).1 (lt i hi).2
      exact hchain i hi j hj
    have top := chain_bound (insert_subset hx (sdiff_subset.trans hs)) ch
    rw [card_insert_of_notMem hn, card_sdiff_of_subset sub, ed] at top
    exact top
  refine ⟨r, ?_, ?_⟩
  · intro x
    have top := extend x univ (mem_univ _) (subset_univ _)
    rw [card_univ, Fintype.card_fin, dist_univ] at top
    omega
  intro x y eq ax
  rcases lt_trichotomy (pos b x) (pos b y) with bx | bx | bx
  · have lt : r x < r y := by
      refine extend x (P y) (mem_filter.mpr ⟨mem_univ _, ax, bx⟩) ?_
      intro z hz
      obtain ⟨zu, za, zb⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨zu, za.trans ax, zb.trans bx⟩
    exact (lt.ne eq).elim
  · have xy : x = y := b.symm.injective (Fin.ext bx)
    exact (ax.ne (congrArg (pos a) xy)).elim
  exact bx

lemma edge_flip {a b : Word n} {r : Fin n → ℕ} (hr : Ranked a b d r)
    {i j : Gap n} {c : ℕ} (he : edge a b r i j c) (x : Fin n) (hx : r x = c) :
    x ∈ seg a i ↔ x ∉ seg b j := by
  let T := fiber r c
  let A := seg a i ∩ T
  let B := seg b j ∩ T
  change A.card + B.card = T.card at he
  have sub : A ∪ B ⊆ T := union_subset inter_subset_right inter_subset_right
  have eq := card_union_add_card_inter A B
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro y ya yb
    obtain ⟨yi, yt⟩ := mem_inter.mp ya
    have ay : pos a y < i.val := (mem_filter.mp yi).2
    have byj : pos b y < j.val := (mem_filter.mp (mem_inter.mp yb).1).2
    have cover : T ⊆ A ∪ B := by
      intro z zt
      by_cases az : pos a z < i.val
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, az⟩, zt⟩)
      have ry : r y = c := (mem_filter.mp yt).2
      have rz : r z = c := (mem_filter.mp zt).2
      have bz := hr.2 y z (ry.trans rz.symm) (ay.trans_le (le_of_not_gt az))
      exact mem_union_right _ (mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, bz.trans byj⟩, zt⟩)
    have le := card_le_card cover
    have posi := card_pos.mpr (show (A ∩ B).Nonempty from ⟨y, mem_inter.mpr ⟨ya, yb⟩⟩)
    omega
  have full : A ∪ B = T :=
    eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis, he])
  have xt : x ∈ T := mem_filter.mpr ⟨mem_univ _, hx⟩
  constructor
  · intro ha hb
    exact disjoint_left.mp dis (mem_inter.mpr ⟨ha, xt⟩) (mem_inter.mpr ⟨hb, xt⟩)
  intro hb
  have hxu : x ∈ A ∪ B := full.symm ▸ xt
  rcases mem_union.mp hxu with ha | hxb
  · exact (mem_inter.mp ha).1
  exact (hb (mem_inter.mp hxb).1).elim


def Allowed (a b : Word n) (d : ℕ) (i j : Gap n) : Prop :=
  ∀ S : Pool n, S.card = d → Same a b S →
    ∃ x ∈ S, ¬ (x ∈ seg a i ↔ x ∈ seg b j)

lemma edge_allowed {a b : Word n} {r : Fin n → ℕ} (hr : Ranked a b d r)
    {i j : Gap n} {c : ℕ} (hc : c < d) (he : edge a b r i j c) :
    Allowed a b d i j := by
  intro S hs agree
  have inj : Set.InjOn r (S : Set (Fin n)) := by
    intro x hx y hy eq
    rcases lt_trichotomy (pos a x) (pos a y) with lt | hxy | gt
    · exact ((hr.2 x y eq lt).asymm ((agree x hx y hy).mp lt)).elim
    · exact a.symm.injective (Fin.ext hxy)
    exact ((hr.2 y x eq.symm gt).asymm ((agree y hy x hx).mp gt)).elim
  have full : S.image r = range d := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x _ => mem_range.mpr (hr.1 x)
    rw [card_image_of_injOn inj, card_range, hs]
  have cin : c ∈ S.image r := by rw [full]; exact mem_range.mpr hc
  obtain ⟨x, hx, rx⟩ := mem_image.mp cin
  refine ⟨x, hx, ?_⟩
  intro same
  have opp := edge_flip hr he x rx
  by_cases xa : x ∈ seg a i
  · exact opp.mp xa (same.mp xa)
  exact xa (opp.mpr (mt same.mpr xa))


private lemma pack_seg_inj (a : Word n) : Function.Injective (seg a) := by
  have sep (i j : Gap n) (h : i.val < j.val) : seg a i ≠ seg a j := by
    let k : Fin n := ⟨i.val, by have := j.isLt; omega⟩
    have hk : pos a (a k) = i.val := by simp [pos, k]
    have hj : a k ∈ seg a j := mem_filter.mpr ⟨mem_univ _, by rwa [hk]⟩
    intro eq
    rw [← eq] at hj
    have hh : pos a (a k) < i.val := (mem_filter.mp hj).2
    rw [hk] at hh
    exact lt_irrefl _ hh
  intro i j eq
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (sep i j h eq).elim
  · exact Fin.ext h
  · exact (sep j i h eq.symm).elim

private lemma pack_chain (a : Word n) (r : Fin n → ℕ) (I : Finset (Gap n))
    (hi : I.Nonempty) (val : ∀ x ∈ (univ : Pool n), r x ∈ range d) :
    I.card + d ≤ 1 + ∑ c ∈ range d,
      ((I.image (seg a)).image (fun A => (A ∩ fiber r c).card)).card := by
  have mono (i j : Gap n) (h : i.val ≤ j.val) : seg a i ⊆ seg a j := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2).trans_le h⟩
  have ch : ∀ A ∈ I.image (seg a), ∀ B ∈ I.image (seg a), A ⊆ B ∨ B ⊆ A := by
    intro A ha B hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact (le_total i.val j.val).imp (mono i j) (mono j i)
  have h := chain_image r (range d) (I.image (seg a)) univ
    (hi.image _) val (fun A _ => subset_univ A) ch
  rw [card_image_of_injective _ (pack_seg_inj a), card_range] at h
  exact h

lemma pack {a b : Word n} {r : Fin n → ℕ} (hr : Ranked a b d r)
    (I J : Finset (Gap n)) (hi : I.Nonempty) (hj : J.Nonempty)
    (none : ∀ i ∈ I, ∀ j ∈ J, ∀ c < d, ¬edge a b r i j c) :
    I.card + J.card + d ≤ n+2 := by
  have val (x : Fin n) (_ : x ∈ (univ : Pool n)) : r x ∈ range d :=
    mem_range.mpr (hr.1 x)
  have left := pack_chain a r I hi val
  have right := pack_chain b r J hj val
  have bound (c : ℕ) (hc : c ∈ range d) :
      ((I.image (seg a)).image (fun A => (A ∩ fiber r c).card)).card +
      ((J.image (seg b)).image (fun A => (A ∩ fiber r c).card)).card ≤
      (fiber r c).card + 1 := by
    apply cut_packing
    intro A ha B hb
    obtain ⟨i, hI, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hJ, rfl⟩ := mem_image.mp hb
    exact none i hI j hJ c (mem_range.mp hc)
  have total : ∑ c ∈ range d, (fiber r c).card = n := by
    have h := (sum_card_fiberwise_eq_card_filter (univ : Pool n) (range d) r).trans
      (congrArg card (filter_true_of_mem val))
    rw [card_univ, Fintype.card_fin] at h
    exact h
  have h := sum_le_sum bound
  rw [sum_add_distrib, sum_add_distrib, total, sum_const, Nat.nsmul_eq_mul,
    mul_one, card_range] at h
  omega

lemma match_through {α : Type} [Fintype α] [DecidableEq α] (R : α → α → Prop)
    (h : ∀ I J : Finset α, I.Nonempty → J.Nonempty →
      (∀ i ∈ I, ∀ j ∈ J, ¬ R i j) → I.card + J.card < Fintype.card α)
    (i j : α) (e : R i j) : ∃ p : Equiv.Perm α, p i = j ∧ ∀ k, R k (p k) := by
  let N : α → Finset α := fun a => univ.filter fun b => R a b ∧ (a = i → b = j)
  have hall (I : Finset α) : I.card ≤ (I.biUnion N).card := by
    by_contra! bad
    have ci := I.card_le_univ
    have cj := card_add_card_compl (I.biUnion N)
    have hj : ((I.biUnion N)ᶜ).Nonempty := card_pos.mp (by omega)
    have hi : (I.erase i).Nonempty := by
      rw [← card_pos]
      by_cases hm : i ∈ I
      · have hp : 0 < (I.biUnion N).card :=
          card_pos.mpr ⟨j, mem_biUnion.mpr ⟨i, hm,
            mem_filter.mpr ⟨mem_univ _, e, fun _ => rfl⟩⟩⟩
        rw [card_erase_of_mem hm]
        omega
      rw [erase_eq_of_notMem hm]
      omega
    have lt := h _ _ hi hj (by
      intro a ha b hb hab
      obtain ⟨hne, hm⟩ := mem_erase.mp ha
      exact (mem_compl.mp hb) (mem_biUnion.mpr ⟨a, hm,
        mem_filter.mpr ⟨mem_univ _, hab, fun eq => (hne eq).elim⟩⟩))
    rw [card_erase_eq_ite] at lt
    split at lt <;> omega
  obtain ⟨f, hf, sel⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    (mem_filter.mp (sel i)).2.2 rfl, fun k => (mem_filter.mp (sel k)).2.1⟩

abbrev Choice (n d : ℕ) := Equiv.Perm (Gap n) × (Gap n → Fin d)

def good (E : Gap n → Gap n → ℕ → Prop) (d : ℕ) : Finset (Choice n d) :=
  univ.filter fun q => ∀ i, E i (q.1 i) (q.2 i).val

def unitMass (q : Choice n d) (i j : Gap n) (c : ℕ) : ℕ :=
  if q.1 i = j ∧ (q.2 i).val = c then 1 else 0

def mass (G : Finset (Choice n d)) (i j : Gap n) (c : ℕ) : ℕ :=
  ∑ q ∈ G, unitMass q i j c

lemma unit_sum (q : Choice n d) (i j : Gap n) :
    ∑ c ∈ range d, unitMass q i j c = if q.1 i = j then 1 else 0 := by
  by_cases h : q.1 i = j
  · simp [unitMass, h, (q.2 i).isLt]
  · simp [unitMass, h]

lemma marginals (G : Finset (Choice n d)) :
    (∀ i, ∑ j, ∑ c ∈ range d, mass G i j c = G.card) ∧
    (∀ j, ∑ i, ∑ c ∈ range d, mass G i j c = G.card) := by
  have split (i j : Gap n) :
      ∑ c ∈ range d, mass G i j c = ∑ q ∈ G, if q.1 i = j then 1 else 0 := by
    unfold mass
    rw [sum_comm]
    exact sum_congr rfl fun q _ => unit_sum q i j
  constructor
  · intro i
    simp_rw [split]
    rw [sum_comm]
    simp
  · intro j
    simp_rw [split]
    rw [sum_comm]
    simp [← Equiv.eq_symm_apply]

lemma support {a b : Word n} {r : Fin n → ℕ} (hd : 2 ≤ d) (hr : Ranked a b d r)
    (E : Gap n → Gap n → ℕ → Prop)
    (incl : ∀ i j c, c < d → edge a b r i j c → E i j c)
    (i j : Gap n) (c : ℕ) :
    0 < mass (good E d) i j c ↔ c < d ∧ E i j c := by
  constructor
  · intro hp
    unfold mass at hp
    obtain ⟨q, hq, h⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    have w := (mem_filter.mp hq).2 i
    have he : q.1 i = j ∧ (q.2 i).val = c := by
      by_contra hn
      simp [unitMass, hn] at h
    rw [← he.1, ← he.2]
    exact ⟨(q.2 i).isLt, w⟩
  · rintro ⟨hc, he⟩
    let R (s t : Gap n) := ∃ l : Fin d, E s t l.val
    have hall : ∀ I J : Finset (Gap n), I.Nonempty → J.Nonempty →
        (∀ s ∈ I, ∀ t ∈ J, ¬ R s t) → I.card + J.card < Fintype.card (Gap n) := by
      intro I J hi hj h
      have hp := pack hr I J hi hj (fun s hs t ht l hl w => h s hs t ht ⟨⟨l, hl⟩, incl s t l hl w⟩)
      rw [show Fintype.card (Gap n) = n+1 from Fintype.card_fin _]
      omega
    obtain ⟨p, hpi, hh⟩ := match_through R hall i j ⟨⟨c,hc⟩, he⟩
    unfold R at hh
    choose l hl using hh
    let q : Choice n d := (p, fun s => if s = i then ⟨c,hc⟩ else l s)
    have hq : q ∈ good E d := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro s
      by_cases hs : s = i
      · subst s
        simpa [q, hpi] using he
      · simpa [q, hs] using hl s
    have hm : 0 < unitMass q i j c := by simp [unitMass, q, hpi]
    exact lt_of_lt_of_le hm (single_le_sum (f := fun z => unitMass z i j c)
      (fun _ _ => Nat.zero_le _) hq)

end
end UGap

open UGap UBound Finset

theorem ulam_anchor_gap_coupling {n d : ℕ} (hd : 2 ≤ d) (a b : Word n)
    (short : ulam_lcs n a b ≤ d) :
    ∃ (r : Fin n → ℕ) (K : ℕ) (P : Gap n → Gap n → ℕ → ℕ),
      Ranked a b d r ∧ 0 < K ∧
      (∀ i, ∑ j, ∑ c ∈ range d, P i j c = K) ∧
      (∀ j, ∑ i, ∑ c ∈ range d, P i j c = K) ∧
      (∀ i j c, 0 < P i j c ↔ c < d ∧ edge a b r i j c) ∧
      (∀ i j c, 0 < P i j c → ∀ x, r x = c → (x ∈ seg a i ↔ x ∉ seg b j)) ∧
      (∀ I J : Finset (Gap n), I.Nonempty → J.Nonempty →
        (∀ i ∈ I, ∀ j ∈ J, ∀ c < d, ¬ edge a b r i j c) →
        I.card + J.card + d ≤ n+2) ∧
      (∃ (L : ℕ) (Q : Gap n → Gap n → ℕ),
        0 < L ∧ (∀ i, ∑ j, Q i j = L) ∧ (∀ j, ∑ i, Q i j = L) ∧
        (∀ i j, 0 < Q i j ↔ Allowed a b d i j)) := by
  classical
  obtain ⟨r, hr⟩ := ranks a b short
  let G := good (edge a b r) d
  have hs := UGap.support hd hr (edge a b r) (fun _ _ _ _ h => h)
  have he : edge a b r 0 (Fin.last n) 0 := by
    have e0 : seg a 0 = ∅ := by ext x; simp [seg]
    have e1 : seg b (Fin.last n) = univ := by
      ext x
      simp [seg, pos]
    simp [edge, e0, e1]
  refine ⟨r, G.card, mass G, hr, ?_, (marginals G).1, (marginals G).2,
    hs, fun i j c hp => edge_flip hr ((hs i j c).mp hp).2, pack hr, ?_⟩
  · have hp := (hs 0 (Fin.last n) 0).mpr ⟨by omega, he⟩
    unfold UGap.mass at hp
    obtain ⟨q, hq, _⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact card_pos.mpr ⟨q,hq⟩
  let E (i j : Gap n) (_ : ℕ) := Allowed a b d i j
  have hu := UGap.support hd hr E (fun _ _ _ hc e => edge_allowed hr hc e)
  let H := good E d
  refine ⟨H.card, fun i j => ∑ c ∈ range d, mass H i j c, ?_,
    (marginals H).1, (marginals H).2, ?_⟩
  · have hp := (hu 0 (Fin.last n) 0).mpr ⟨by omega, edge_allowed hr (by omega : 0 < d) he⟩
    unfold UGap.mass at hp
    obtain ⟨q, hq, _⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact card_pos.mpr ⟨q,hq⟩
  intro i j
  constructor
  · intro hp
    obtain ⟨c, _, h⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ((hu i j c).mp (Nat.pos_of_ne_zero h)).2
  intro ok
  have hp := (hu i j 0).mpr ⟨by omega, ok⟩
  exact lt_of_lt_of_le hp (single_le_sum (f := fun c => mass H i j c)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < d)))
