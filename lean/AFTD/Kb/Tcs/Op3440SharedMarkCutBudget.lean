import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoColorOrientation
import AFTD.Kb.Tcs.Op3440MulticomponentCutBudget
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440CrossingCycleCost
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Bit

/-!
# op3440_shared_mark_cut_budget

Topic: graphs   Node: 0f14fe92f9be

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Two exterior components may both meet the same vertex of the longest path. This step serves op3440_mixed_intersection_two_cycle_regions.

Take a simple path P longest for its ends, with all cycles of length at most c and c at most the path length plus one. Give each of at least three marks Y on P two Boolean colors A and B. They differ at a positive even number of marks. Give each mark two binary words f,g indexed by E. Each coordinate e has a Boolean color. Its two bits can differ only at a mark with both colors equal to that of e. An odd number of entries of color matching e are true in that coordinate, counting f with A and g with B. For any two distinct marks carrying color d, any choice of one word at each admits a simple path joining them, of length at least two plus their Hamming distance on the coordinates of color d, with all interior vertices off P in a region set aside for d. The two regions are disjoint. Then the size of E plus twice the number of marks is at most c.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Ports
open Finset
variable {V : Type*} [DecidableEq V] {Y : Finset V} {R L : V → Bool} {j : V → V}

def entry (k c b : Bool) : ℕ := if c = k ∧ b = true then 1 else 0

lemma inconsistent (hj : ∀ x ∈ Y, j x ∈ Y) (hi : Set.InjOn j ↑Y)
    (hev : (count Y R L true + count Y R L false) % 2 = 0)
    (hgood : (∀ a, count Y R (L ∘ j) a % 2 = 0) ∨
      (∀ a, count Y R L a < count Y R (L ∘ j) a))
    (k : Bool) (F : V → Bool)
    (hodd : (∑ x ∈ Y, (entry k (R x) (F x) + entry k (L x) (F x))) % 2 = 1)
    (hmono : ∀ x ∈ Y, R x = L (j x) →
      entry k (R x) (F x) = entry k (L (j x)) (F (j x)))
    (hout : ∀ x ∈ Y, ∀ y ∈ Y, hit k (R x) (L (j x)) = 1 →
      hit k (R y) (L (j y)) = 1 → F x = F y)
    (hin : ∀ x ∈ Y, ∀ y ∈ Y, hit (!k) (R x) (L (j x)) = 1 →
      hit (!k) (R y) (L (j y)) = 1 → F (j x) = F (j y)) : False := by
  have uniform (a : Bool) (f : V → Bool) (h : ∀ x ∈ Y, ∀ y ∈ Y,
      hit a (R x) (L (j x)) = 1 → hit a (R y) (L (j y)) = 1 → f x = f y) :
      ∃ b, ∀ x ∈ Y, hit a (R x) (L (j x)) = 1 → f x = b := by
    by_cases he : ∃ y ∈ Y, hit a (R y) (L (j y)) = 1
    · obtain ⟨y,hy,he⟩ := he
      exact ⟨f y,fun x hx e => h x hx y hy e he⟩
    exact ⟨true,fun x hx e => (he ⟨x,hx,e⟩).elim⟩
  obtain ⟨a,ha⟩ := uniform k F hout
  obtain ⟨b,hb⟩ := uniform (!k) (F ∘ j) hin
  let D x := entry k (R x) (F x)
  let I x := entry k (L x) (F x)
  have balance : (∑ x ∈ Y, D x) + count Y R (L ∘ j) (!k) * b.toNat =
      (∑ x ∈ Y, I x) + count Y R (L ∘ j) k * a.toNat := by
    rw [← Forest.sameSum hi hj I]
    unfold count
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have pt : ∀ k r l f g a b : Bool,
        (r = l → entry k r f = entry k l g) →
        (hit k r l = 1 → f = a) → (hit (!k) r l = 1 → g = b) →
        entry k r f + hit (!k) r l * b.toNat = entry k l g + hit k r l * a.toNat := by decide
    exact pt _ _ _ _ _ _ _ (hmono x hx) (ha x hx) (hb x hx)
  have pt : ∀ k r l f : Bool,
      entry k r f ≤ entry k l f + hit k r l ∧
      entry k l f ≤ entry k r f + hit (!k) r l := by decide
  have h1 := sum_le_sum (s := Y) (fun x _ => (pt k (R x) (L x) (F x)).1)
  have h2 := sum_le_sum (s := Y) (fun x _ => (pt k (R x) (L x) (F x)).2)
  rw [sum_add_distrib] at h1 h2 hodd
  change (∑ x ∈ Y, D x) ≤ (∑ x ∈ Y, I x) + count Y R L k at h1
  change (∑ x ∈ Y, I x) ≤ (∑ x ∈ Y, D x) + count Y R L (!k) at h2
  change ((∑ x ∈ Y, D x) + ∑ x ∈ Y, I x) % 2 = 1 at hodd
  have h3 := cntPair hj hi R L k
  have h4 : (count Y R L k + count Y R L (!k)) % 2 = 0 := by
    cases k <;> simp only [Bool.not_false,Bool.not_true] <;> omega
  rcases hgood with h|h
  · have := h k
    have := h (!k)
    cases a <;> cases b <;> simp at balance <;> omega
  · have := h k
    have := h (!k)
    cases a <;> cases b <;> simp at balance <;> omega

end OP3440.Ports

namespace OP3440.Ports
open Finset Forest SimpleGraph Rect Fans Fans.Strong Fans.Strong.Paired
variable {V : Type*} [DecidableEq V] {Y : Finset V} {j σ : V → V}
  {R L : V → Bool} {G : SimpleGraph V} {a b : V} {P : G.Walk a b}

structure Match (Y : Finset V) (j : V → V) (R L : V → Bool) (σ : V → V) : Prop where
  into : ∀ x ∈ Y, σ x ∈ Y
  inj : Set.InjOn σ ↑Y
  fst : ∀ x ∈ Y, R (σ x) = R x
  snd : ∀ x ∈ Y, L (j (σ x)) = L (j x)
  fix : ∀ x ∈ Y, σ x = x ↔ R x = L (j x)
  const : ∀ f : V → Bool, (∀ x ∈ Y, f x = f (σ x)) →
    ∀ d x, x ∈ Y → ∀ y ∈ Y, hit d (R x) (L (j x)) = 1 →
      hit d (R y) (L (j y)) = 1 → f x = f y

lemma rotateSteps (hY : ∀ x ∈ Y, x ∈ P.support)
    (h : ∀ d, count Y R (L ∘ j) d ≠ 1) : ∃ σ, Match Y j R L σ := by
  classical
  let T (d : Bool) := Y.filter fun x => hit d (R x) (L (j x)) = 1
  have hT (d x) : x ∈ T d ↔ x ∈ Y ∧ R x = d ∧ L (j x) ≠ d := by simp [T,hit]
  have hc (d) : (T d).card = count Y R (L ∘ j) d := by
    simp [T,count,hit,sum_boole]
  have get (d) : ∃ s : V → V, (∀ x ∈ T d, s x ∈ T d ∧ x ≠ s x) ∧
      Set.InjOn s ↑(T d) ∧ ∀ f : V → Bool, (∀ x ∈ T d, f x = f (s x)) →
        ∀ x ∈ T d, ∀ y ∈ T d, f x = f y := by
    by_cases hh : (T d).Nonempty
    swap
    · refine ⟨id,?_⟩; simp [not_nonempty_iff_eq_empty.mp hh]
    have ht (x) (hx : x ∈ T d) := hY x ((hT d x).mp hx).1
    obtain ⟨s,hs,hn,hi⟩ := next_map ht
      (show 2 ≤ (T d).card by have := card_pos.mpr hh; have := h d; have := hc d; omega)
    refine ⟨s,fun x hx => ⟨(hs x hx).1,hn x hx⟩,hi,?_⟩
    intro f hf x hx y hy
    by_contra he
    let W := (T d).filter fun z => f z = f x
    have hw : W.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have hy' : y ∉ W := fun e => he (mem_filter.mp e).2.symm
    have z := switch_count ht (fun _ => y) s (show W ⊆ T d from filter_subset _ _)
      hs (fun _ _ => ⟨y,hy,.inl hy'⟩)
    obtain ⟨w,hw⟩ := card_pos.mp ((card_pos.mpr (hw.image (fun _ => y))).trans_le z)
    obtain ⟨hw,hout⟩ := mem_filter.mp hw
    obtain ⟨hw,hv⟩ := mem_filter.mp hw
    exact hout.resolve_right (fun h => h rfl)
      (mem_filter.mpr ⟨(hs w hw).1,(hf w hw).symm.trans hv⟩)
  choose s hs hi hu using get
  let σ x := if R x = L (j x) then x else s (R x) x
  have atT (d) (x) (hx : x ∈ T d) : σ x = s d x := by
    obtain ⟨-,hr,hl⟩ := (hT d x).mp hx
    simp [σ,hr,Ne.symm hl]
  have facts (x) (hx : x ∈ Y) :
      σ x ∈ Y ∧ R (σ x) = R x ∧ L (j (σ x)) = L (j x) ∧ (σ x = x ↔ R x = L (j x)) := by
    by_cases hh : R x = L (j x)
    · simp [σ,hh,hx]
    have ht := (hT (R x) x).mpr ⟨hx,rfl,Ne.symm hh⟩
    rw [atT _ _ ht]
    obtain ⟨ht',hn⟩ := hs _ _ ht
    obtain ⟨hz,hr,hl⟩ := (hT _ _).mp ht'
    exact ⟨hz,hr,(show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _ hl hh,
      iff_of_false hn.symm hh⟩
  refine ⟨σ,fun x hx => (facts x hx).1,?_,fun x hx => (facts x hx).2.1,
    fun x hx => (facts x hx).2.2.1,fun x hx => (facts x hx).2.2.2,?_⟩
  · intro x hx y hy eq
    obtain ⟨-,hr,hl,hf⟩ := facts x hx
    obtain ⟨-,hr',hl',hf'⟩ := facts y hy
    rw [eq,hr'] at hr
    rw [eq,hl'] at hl
    by_cases he : R x = L (j x)
    · exact (hf.mpr he).symm.trans (eq.trans (hf'.mpr (hr.trans (he.trans hl.symm))))
    have ht := (hT (R x) x).mpr ⟨hx,rfl,Ne.symm he⟩
    have ht' := (hT (R x) y).mpr ⟨hy,hr,by rw [hl]; exact Ne.symm he⟩
    rw [atT _ _ ht,atT _ _ ht'] at eq
    exact hi _ ht ht' eq
  · intro f hf d x hx y hy hx' hy'
    refine hu d f ?_ _ (mem_filter.mpr ⟨hx,hx'⟩) _ (mem_filter.mpr ⟨hy,hy'⟩)
    intro z hz
    rw [← atT d z hz]
    exact hf _ ((hT _ _).mp hz).1
end OP3440.Ports

namespace OP3440.Ports
open Finset Forest
variable {V : Type*} [DecidableEq V] {Y : Finset V} {j σ : V → V}
  {R L : V → Bool}

def cost (k c : Bool) (f g : V → Bool) (x y : V) :=
  if k = c then Forest.bit (f x) (f y) + Forest.bit (f x) (g y) +
     Forest.bit (g x) (f y) + Forest.bit (g x) (g y) else 0

def fee (R L : V → Bool) (j σ : V → V) (D : Bool → V → V → ℕ) (x : V) :=
  if R x = L (j x) then 2 * D (R x) x (j x) else
    D (R x) x (σ x) + D (L (j x)) (j x) (j (σ x))

lemma static (hi : Set.InjOn σ ↑Y) (hs : ∀ x ∈ Y, σ x ∈ Y)
    (f : V → Bool) (h : ∑ x ∈ Y, Forest.bit (f x) (f (σ x)) < 2) :
    ∀ x ∈ Y, f x = f (σ x) := by
  have pt : ∀ a b : Bool, Forest.bit a b + a.toNat = b.toNat + 2*hit true a b := by decide
  have hh := sum_congr (s₁ := Y) rfl (fun x _ => pt (f x) (f (σ x)))
  rw [sum_add_distrib,sum_add_distrib,sameSum hi hs (fun x => (f x).toNat),← mul_sum] at hh
  intro x hx
  have h1 := single_le_sum (s := Y) (f := fun x => Forest.bit (f x) (f (σ x)))
    (fun _ _ => Nat.zero_le _) hx
  by_contra hn
  rw [Forest.bit,if_neg hn] at h1
  omega

lemma pay (hj : ∀ x ∈ Y, j x ∈ Y) (hi : Set.InjOn j ↑Y) (hn : ∀ x ∈ Y, x ≠ j x)
    (s : Match Y j R L σ)
    (hev : (count Y R L true + count Y R L false) % 2 = 0)
    (hgood : (∀ a, count Y R (L ∘ j) a % 2 = 0) ∨
      (∀ a, count Y R L a < count Y R (L ∘ j) a))
    (k : Bool) (f g : V → Bool)
    (hsplit : ∀ x ∈ Y, f x ≠ g x → R x = k ∧ L x = k)
    (hodd : (∑ x ∈ Y, (entry k (R x) (f x) + entry k (L x) (g x))) % 2 = 1) :
    8 ≤ ∑ x ∈ Y, fee R L j σ (cost k · f g) x := by
  classical
  by_cases hm : ∃ z ∈ Y, f z ≠ g z
  · obtain ⟨z,hz,hm⟩ := hm
    let I (x : V) := if x = z then 2 else 0
    have cst (x y : V) (c : Bool) (hx : x = z → c = k) (hy : y = z → c = k)
        (hn : x ≠ y) : I x + I y ≤ cost k c f g x y := by
      have two : ∀ a b c d : Bool, a ≠ b ∨ c ≠ d →
          Forest.bit a c + Forest.bit a d + Forest.bit b c + Forest.bit b d = 2 := by decide
      by_cases h : x = z
      · subst x
        simp [I,cost,hx rfl,hn.symm,two _ _ _ _ (.inl hm)]
      by_cases h' : y = z
      · subst y
        simp [I,cost,hy rfl,h,two _ _ _ _ (.inr hm)]
      simp [I,h,h']
    obtain ⟨hr,hl⟩ := hsplit _ hz hm
    have low (x) (hx : x ∈ Y) :
        I x + I (j x) + (I (σ x) + I (j (σ x))) ≤ fee R L j σ (cost k · f g) x := by
      simp only [fee]
      split
      next he =>
        rw [(s.fix _ hx).mpr he]
        have h := cst x (j x) (R x) (fun e => by rw [e,hr])
          (fun e => he.trans (by rw [e,hl])) (hn _ hx)
        omega
      next he =>
        have hne : x ≠ σ x := fun e => he ((s.fix _ hx).mp e.symm)
        have h1 := cst _ _ (R x) (fun e => by rw [e,hr])
          (fun e => (s.fst _ hx).symm.trans (by rw [e,hr])) hne
        have h2 := cst (j x) (j (σ x)) (L (j x)) (fun e => by rw [e,hl])
          (fun e => (s.snd _ hx).symm.trans (by rw [e,hl])) (fun e => hne (hi hx (s.into _ hx) e))
        omega
    have h := sum_le_sum low
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sameSum s.inj s.into I,
      sameSum s.inj s.into (fun x => I (j x)),sameSum hi hj I] at h
    rw [show ∑ x ∈ Y, I x = 2 by simp [I,hz]] at h
    exact h
  push Not at hm
  have odd : (∑ x ∈ Y, (entry k (R x) (f x) + entry k (L x) (f x))) % 2 = 1 := by
    rw [← hodd]
    congr 1
    exact sum_congr rfl (fun x hx => by rw [hm x hx])
  let D x := decide (R x = k ∧ f x = true)
  let I x := decide (L (j x) = k ∧ f (j x) = true)
  have val (c x y) (hx : x ∈ Y) (hy : y ∈ Y) :
      cost k c f g x y = 4 * Forest.bit (decide (c = k ∧ f x = true))
        (decide (c = k ∧ f y = true)) := by
    unfold cost
    rw [← hm x hx,← hm y hy]
    cases f x <;> cases f y <;> cases c <;> cases k <;> decide
  by_contra! h
  have same (x) (hx : x ∈ Y) (he : R x = L (j x)) :
      entry k (R x) (f x) = entry k (L (j x)) (f (j x)) := by
    have h1 := lt_of_le_of_lt (single_le_sum (f := fee R L j σ (cost k · f g)) (fun _ _ => Nat.zero_le _) hx) h
    rw [fee,if_pos he,val _ _ _ hx (hj _ hx),he] at h1
    rw [he]
    revert h1
    cases f x <;> cases f (j x) <;> cases L (j x) <;> cases k <;> decide
  have low (x) (hx : x ∈ Y) :
      4 * (Forest.bit (D x) (D (σ x)) + Forest.bit (I x) (I (σ x))) ≤
        fee R L j σ (cost k · f g) x := by
    simp only [fee]
    split
    next he => simp [(s.fix _ hx).mpr he,Forest.bit]
    next he =>
      rw [val _ _ _ hx (s.into _ hx),val _ _ _ (hj _ hx) (hj _ (s.into _ hx))]
      unfold D I
      rw [s.fst _ hx,s.snd _ hx,Nat.mul_add]
  have hsmall := lt_of_le_of_lt (sum_le_sum low) h
  rw [← mul_sum,sum_add_distrib] at hsmall
  have hD := s.const D (static s.inj s.into D (by omega))
  have hI := s.const I (static s.inj s.into I (by omega))
  apply inconsistent hj hi hev hgood k f odd same
  · intro x hx y hy hx' hy'
    have hh := hD k x hx y hy hx' hy'
    simp [hit] at hx' hy'
    simpa [D,hx'.1,hy'.1] using hh
  · intro x hx y hy hx' hy'
    have hh := hI (!k) x hx y hy hx' hy'
    simp [hit] at hx' hy'
    simpa [I,hx'.2,hy'.2] using hh
end OP3440.Ports

set_option maxHeartbeats 3000000
namespace OP3440.Ports
open SimpleGraph SimpleGraph.Walk Finset Rect Forest Fans Fans.Strong
variable {V κ : Type*} [DecidableEq V] {G : SimpleGraph V} {a b x y z w : V}
    {P : G.Walk a b} {Y : Finset V} {j : V → V} {c : ℕ}

lemma adjacent (r : Long P) (hcap : c ≤ P.length+1)
    (hm : ∀ i, ∀ D : G.Walk i i, D.IsCycle → D.length ≤ c)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hz : z ∈ P.support)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hs : span P x y ≤ span P x z)
    {L : G.Walk x y} {M : G.Walk y z}
    (hL : Shortcut P L) (hM : Shortcut P M)
    (hd : ∀ v ∈ L.support, v ∈ M.support → v ∈ P.support) :
    L.length + M.length + tax P c x y + tax P c y z ≤ span P x y + span P y z := by
  have hj := join hL.1 hM.1 (fun v h1 h2 => by
    have hh := hd v h1 h2
    rcases hL.2 _ h1 hh with rfl|e
    · exact (hM.2 _ h2 hh).resolve_right hxz
    exact e)
  have hp (v) (h : v ∈ (L.append M).support) (h' : v ∈ P.support) :
      v = x ∨ v = y ∨ v = z := by
    rcases (mem_support_append_iff _ _).mp h with h|h
    · exact (hL.2 _ h h').imp_right Or.inl
    exact .inr (hM.2 _ h h')
  have ha : pos P x ≠ pos P y := fun e => hxy (idx hx hy e)
  have hb : pos P y ≠ pos P z := fun e => hyz (idx hy hz e)
  have hc : pos P x ≠ pos P z := fun e => hxz (idx hx hz e)
  have hx' := pos_lt _ hx
  have hy' := pos_lt _ hy
  have hz' := pos_lt _ hz
  unfold span at hs
  unfold span tax
  rcases hc.lt_or_gt with he|he
  · have hy1 : pos P x < pos P y ∧ pos P y < pos P z := by split_ifs at hs <;> omega
    obtain ⟨l,hl,hl1,hl2⟩ := slice r.1 P.start_mem_support hx (by rw [pos_first]; omega)
    obtain ⟨q,hq,hq1,hq2⟩ := slice r.1 hz P.end_mem_support (by rw [pos_last r.1]; omega)
    have h1 : (l.append (L.append M)).IsPath := by
      apply join hl hj
      intro v h1 h2
      obtain ⟨h0,-,hle⟩ := hl2 v h1
      rcases hp v h2 h0 with e|rfl|rfl
      · exact e
      all_goals omega
    have h2 : ((l.append (L.append M)).append q).IsPath := by
      apply join h1 hq
      intro v h1 h2
      obtain ⟨h0,hge,-⟩ := hq2 v h2
      rcases (mem_support_append_iff _ _).mp h1 with h|h
      · have := (hl2 _ h).2.2
        omega
      rcases hp v h h0 with rfl|rfl|e
      · omega
      · omega
      exact e
    have hu := r.2 _ h2
    simp only [length_append] at hu
    rw [pos_first] at hl1
    rw [pos_last r.1] at hq1
    rw [if_pos hy1.1,if_pos hy1.2,if_pos hy1.1,if_pos hy1.2]
    omega
  · have hy1 : pos P x < pos P y ∨ pos P y < pos P z := by split_ifs at hs <;> omega
    obtain ⟨q,hq,hq1,hq2⟩ := slice r.1 hz hx he.le
    have h3 : (L.append M).support.tail.Disjoint q.support.tail := by
      intro v h1 h2
      obtain ⟨h0,hge,hle⟩ := hq2 _ (List.mem_of_mem_tail h2)
      rcases hp v (List.mem_of_mem_tail h1) h0 with e|rfl|e
      · exact no_tail hj (e ▸ h1)
      · omega
      exact no_tail hq (e ▸ h2)
    have h4 : 0 < L.length := Nat.pos_of_ne_zero (fun e => hxy (eq_of_length_eq_zero e))
    have h5 : 0 < M.length := Nat.pos_of_ne_zero (fun e => hyz (eq_of_length_eq_zero e))
    have hu := hm _ _ (hj.isCycle_append hq h3 (.inl (by rw [length_append]; omega)))
    simp only [length_append] at hu
    split_ifs <;> omega

end OP3440.Ports

namespace OP3440.Ports
open SimpleGraph SimpleGraph.Walk Finset Rect Forest Fans Fans.Strong
variable {V κ : Type*} [DecidableEq V] {G : SimpleGraph V} {a b x y z w : V}
    {P : G.Walk a b} {Y : Finset V} {j : V → V} {c : ℕ}

lemma both (r : Long P) (hcap : c ≤ P.length+1)
    (hm : ∀ i, ∀ D : G.Walk i i, D.IsCycle → D.length ≤ c)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hz : z ∈ P.support) (hw : w ∈ P.support)
    (hxy : x ≠ y) (hzw : z ≠ w) (hxz : x ≠ z) (hyw : y ≠ w)
    (hn : y = z → x ≠ w)
    (hs : span P x y ≤ span P x z) (ht : span P z w ≤ span P z x)
    (hu : span P x y ≤ span P x w) (hv : span P z w ≤ span P z y)
    {L : G.Walk x z} {M : G.Walk y w}
    (hL : Shortcut P L) (hM : Shortcut P M)
    (hd : ∀ v ∈ L.support, v ∈ M.support → v ∈ P.support) :
    L.length + M.length + tax P c x y + tax P c z w ≤ span P x y + span P z w := by
  by_cases he : y = z
  · subst z
    exact adjacent r hcap hm hx hy hw hxy hzw (hn rfl) hu hL hM hd
  by_cases hh : x = w
  · subst w
    have h := adjacent r hcap hm hz hx hy hzw hxy (Ne.symm he) hv hL.rev hM.rev
      (fun v h1 h2 => hd v (by simpa using h1) (by simpa using h2))
    rw [length_reverse,length_reverse] at h
    omega
  have dis : L.support.Disjoint M.support := by
    intro v hv hw
    have h := hd _ hv hw
    rcases hL.2 v hv h with rfl|rfl
    · exact (hM.2 v hw h).elim hxy hh
    · exact (hM.2 v hw h).elim (Ne.symm he) hzw
  have neq : pos P x ≠ pos P z := fun e => hxz (idx hx hz e)
  rcases neq.lt_or_gt with h|h
  · exact turnTax r hcap hm hx hy hz hw hs ht h hL hM dis
  have ht' := turnTax r hcap hm hz hw hx hy ht hs h hL.rev hM.rev (by simpa using dis)
  rw [length_reverse,length_reverse] at ht'
  omega

def useAt (R L : V → Bool) (d : Bool) (x : V) := R x = d ∨ L x = d

lemma collect (r : Long P) (hcap : c ≤ P.length+1)
    (hm : ∀ i, ∀ D : G.Walk i i, D.IsCycle → D.length ≤ c)
    (hY : ∀ x ∈ Y, x ∈ P.support) (hy : Y.Nonempty)
    (hj : ∀ x ∈ Y, j x ∈ Y ∧ ∀ y ∈ Y, span P x (j x) ≤ span P x y)
    (hi : Set.InjOn j ↑Y) (hn : ∀ x ∈ Y, x ≠ j x) (hn2 : ∀ x ∈ Y, x ≠ j (j x))
    {R L : V → Bool} {σ : V → V} (s : Match Y j R L σ)
    (U : Bool → Set V) (hU : ∀ k l, k ≠ l → Disjoint (U k) (U l))
    (D : Bool → V → V → ℕ)
    (hD : ∀ d, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → useAt R L d x → useAt R L d y →
      ∃ Q : G.Walk x y, Shortcut P Q ∧ (∀ z ∈ Q.support, z ∉ P.support → z ∈ U d) ∧
        D d x y + 2 ≤ Q.length) :
    (∑ x ∈ Y, fee R L j σ D x) + 4*Y.card ≤ 2*c := by
  let T x := tax P c x (j x)
  let S x := span P x (j x)
  have hx (x) (h : x ∈ Y) :
      fee R L j σ D x + 4 + T x + T (σ x) ≤ S x + S (σ x) := by
    have hs := s.into x h
    have ht := (hj _ h).1
    have hu := (hj _ hs).1
    unfold fee T S
    split
    next he =>
      rw [(s.fix _ h).mpr he]
      obtain ⟨p,hp,-,hp'⟩ := hD (R x) _ h _ ht (hn _ h) (.inl rfl) (.inr he.symm)
      have h4 := oneTax r hcap hm (hY _ h) (hY _ ht) (hn _ h)
        (show Jump P x (j x) (D (R x) x (j x)) from ⟨p,hp.1,hp',hp.2⟩)
      omega
    next he =>
      have hne : x ≠ σ x := fun e => he ((s.fix _ h).mp e.symm)
      have hne' : j x ≠ j (σ x) := fun e => hne (hi h hs e)
      obtain ⟨p,hp,hl,hp'⟩ := hD (R x) _ h _ hs hne (.inl rfl) (.inl (s.fst x h))
      obtain ⟨q,hq,hr,hq'⟩ := hD (L (j x)) _ ht _ hu hne' (.inr rfl) (.inr (s.snd x h))
      have hd (v) (hv : v ∈ p.support) (hw : v ∈ q.support) : v ∈ P.support := by
        by_contra h'
        exact Set.disjoint_left.mp (hU _ _ he) (hl _ hv h') (hr _ hw h')
      have h1 := both r hcap hm (hY _ h) (hY _ ht) (hY _ hs) (hY _ hu)
        (hn _ h) (hn _ hs) hne hne' (fun eq => by rw [← eq]; exact hn2 x h)
        ((hj _ h).2 _ hs) ((hj _ hs).2 _ h) ((hj _ h).2 _ hu) ((hj _ hs).2 _ ht)
        hp hq hd
      omega
  obtain ⟨z,hz,hz'⟩ := exists_max_image Y (pos P) hy
  have hh : P.length+1-c ≤ ∑ x ∈ Y, T x := by
    apply le_trans _ (single_le_sum (f := T) (fun _ _ => Nat.zero_le _) hz)
    exact (if_neg (hz' _ (hj z hz).1).not_gt).ge
  have hu := sum_le_sum hx
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hu
  rw [sameSum s.inj s.into T,sameSum s.inj s.into S] at hu
  have hc := span_count hY S (fun x h => (hj x h).2)
  omega
end OP3440.Ports

open SimpleGraph Finset OP3440.Ports OP3440.Forest OP3440.Rect OP3440.Fans.Strong in
theorem op3440_shared_mark_cut_budget {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (P : G.Walk a b) (hp : P.IsPath)
    (hmax : ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (c : ℕ) (hcap : c ≤ P.length + 1)
    (hm : ∀ x, ∀ D : G.Walk x x, D.IsCycle → D.length ≤ c)
    (Y : Finset V) (hY : ∀ x ∈ Y, x ∈ P.support) (hcard : 3 ≤ Y.card)
    (A B : V → Bool)
    (hev : (∑ x ∈ Y, OP3440.Forest.bit (A x) (B x)) % 2 = 0)
    (hpos : 0 < ∑ x ∈ Y, OP3440.Forest.bit (A x) (B x))
    (E : Finset ι) (tag : ι → Bool) (f g : ι → V → Bool)
    (hsplit : ∀ e ∈ E, ∀ x ∈ Y, f e x ≠ g e x → A x = tag e ∧ B x = tag e)
    (hodd : ∀ e ∈ E, (∑ x ∈ Y, (entry (tag e) (A x) (f e x) +
      entry (tag e) (B x) (g e x))) % 2 = 1)
    (U : Bool → Set V) (hU : ∀ k l, k ≠ l → Disjoint (U k) (U l))
    (hJ : ∀ i, i = f ∨ i = g → ∀ t, t = f ∨ t = g → ∀ d,
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → useAt A B d x → useAt A B d y →
      ∃ Q : G.Walk x y, Shortcut P Q ∧ (∀ z ∈ Q.support, z ∉ P.support → z ∈ U d) ∧
        OP3440.Forest.cross i t (E.filter (fun e => tag e = d)) x y + 2 ≤ Q.length) :
    E.card + 2 * Y.card ≤ c := by
  classical
  obtain ⟨j,hj,hn,hi⟩ := OP3440.Fans.Strong.Paired.next_map hY (by omega)
  have hn2 (x) (hx : x ∈ Y) : x ≠ j (j x) := by
    intro he
    obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({x,j x} : Finset V).card < Y.card by rw [card_pair (hn x hx)]; omega)
    simp only [mem_insert,mem_singleton,not_or] at hz'
    have h1 := (hj x hx).2 z hz
    have h2 := (hj _ (hj x hx).1).2 z hz
    rw [← he] at h2
    have h3 := OP3440.Fans.pos_lt _ (hY x hx)
    have h4 := OP3440.Fans.pos_lt _ (hY _ (hj x hx).1)
    have h5 := OP3440.Fans.pos_lt _ (hY z hz)
    have n1 : pos P x ≠ pos P (j x) := fun e => hn x hx (idx (hY x hx) (hY _ (hj x hx).1) e)
    have n2 : pos P z ≠ pos P x := fun e => hz'.1 (idx (hY z hz) (hY x hx) e)
    have n3 : pos P z ≠ pos P (j x) := fun e => hz'.2 (idx (hY z hz) (hY _ (hj x hx).1) e)
    unfold span at h1 h2
    split_ifs at * <;> omega
  have into (x) (hx : x ∈ Y) := (hj x hx).1
  obtain ⟨R,L,hor,hcount,hgood⟩ := op3440_two_color_orientation Y j into hi hn hn2 A B hev hpos
  obtain ⟨σ,hs⟩ := rotateSteps hY hcount
  have useAB (x d) (h : useAt R L d x) : useAt A B d x := by
    unfold useAt at *
    rcases hor x with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] at h
    · exact h
    exact h.symm
  let D (i t : ι → V → Bool) (d : Bool) (x y : V) :=
    OP3440.Forest.cross i t (E.filter (fun e => tag e = d)) x y
  have up (i) (ha : i = f ∨ i = g) (t) (hb : t = f ∨ t = g) :=
    OP3440.Ports.collect ⟨hp,hmax⟩ hcap hm hY (card_pos.mp (by omega))
      hj hi hn hn2 hs U hU (D i t)
      (fun d x hx y hy hxy h1 h2 => hJ i ha t hb d x hx y hy hxy (useAB _ _ h1) (useAB _ _ h2))
  have h1 := up f (.inl rfl) f (.inl rfl)
  have h2 := up f (.inl rfl) g (.inr rfl)
  have h3 := up g (.inr rfl) f (.inl rfl)
  have h4 := up g (.inr rfl) g (.inr rfl)
  have low (e) (he : e ∈ E) :
      8 ≤ ∑ x ∈ Y, fee R L j σ (cost (tag e) · (f e) (g e)) x := by
    apply pay into hi hn hs (by rw [labelSum hor]; exact hev)
      (hgood.imp_right And.left)
    · intro x hx hne
      obtain ⟨ha,hb⟩ := hsplit e he x hx hne
      rcases hor x with ⟨hr,hl⟩|⟨hr,hl⟩ <;> simp [hr,hl,ha,hb]
    rw [← hodd e he]
    congr 1
    apply sum_congr rfl
    intro x hx
    rcases hor x with ⟨hr,hl⟩|⟨hr,hl⟩ <;> rw [hr,hl]
    by_cases h : f e x = g e x
    · rw [h,add_comm]
    obtain ⟨ha,hb⟩ := hsplit e he x hx h
    rw [ha,hb]
  have agg (d x y) : ∑ e ∈ E, cost (tag e) d (f e) (g e) x y =
      D f f d x y + D f g d x y + D g f d x y + D g g d x y := by
    simp only [D,OP3440.Forest.cross,cost,← sum_filter,sum_add_distrib]
  have step (x : V) :
      (∑ e ∈ E, fee R L j σ (cost (tag e) · (f e) (g e)) x) =
      fee R L j σ (D f f) x + fee R L j σ (D f g) x +
      fee R L j σ (D g f) x + fee R L j σ (D g g) x := by
    by_cases h : R x = L (j x)
    · simp only [fee,if_pos h,← mul_sum,agg,Nat.mul_add]
    simp only [fee,if_neg h,sum_add_distrib,agg]
    omega
  have hh := sum_le_sum low
  rw [sum_const,smul_eq_mul,sum_comm] at hh
  simp only [step,sum_add_distrib] at hh
  omega
