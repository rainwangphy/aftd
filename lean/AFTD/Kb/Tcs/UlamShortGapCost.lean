import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTriplePlan
import AFTD.Kb.Tcs.UlamPeelExpansion
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamPeelPlacement
import AFTD.Kb.Tcs.UlamPeelRecover
import AFTD.Kb.Tcs.UlamPeelOpposite
import AFTD.Kb.Tcs.UlamPeelMatching
import AFTD.Kb.Tcs.UlamProjectedExpansion
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_short_gap_cost

Topic: combinatorics   Node: c52bfbd0d3bf

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

Let F consist of permutations sharing t≥3 letters in order pairwise. Fix two distinct orders p,w on t labels C. Let Y be a nonempty set of other labels. Let G be any subfamily in the p slice for which a fixed gap j in the order of C contains at most s labels of Y in each row. If m≤|Y| and 2ms≤|Y|, then m|G| is at most 2(t+1) times the number of missing extensions of w.
-/

set_option maxHeartbeats 1800000
open Finset UBound
open scoped Classical
set_option maxHeartbeats 1000000

namespace UDeepSlots

lemma cheapest {α : Type} [DecidableEq α] (Y : Finset α) (f : α → ℕ)
    (m : ℕ) (hm : m ≤ Y.card) :
    ∃ W ⊆ Y, W.card = m ∧ Y.card * (∑ i ∈ W, f i) ≤ m * (∑ i ∈ Y, f i) := by
  obtain ⟨W,hw,low⟩ := (Y.powersetCard m).exists_min_image
    (fun D => ∑ x ∈ D, f x) (powersetCard_nonempty.mpr hm)
  obtain ⟨wy,sz⟩ := mem_powersetCard.mp hw
  refine ⟨W,wy,sz,?_⟩
  have swap (x) (hx : x ∈ W) (y) (hy : y ∈ Y \ W) : f x ≤ f y := by
    have yw := (mem_sdiff.mp hy).2
    have ne : y ∉ W.erase x := fun h => yw (mem_of_mem_erase h)
    have inside : insert y (W.erase x) ⊆ Y :=
      insert_subset (mem_sdiff.mp hy).1 ((erase_subset _ _).trans wy)
    have eq : (insert y (W.erase x)).card = m := by
      rw [card_insert_of_notMem ne,card_erase_add_one hx,sz]
    have h := low _ (mem_powersetCard.mpr ⟨inside,eq⟩)
    change (∑ i ∈ W, f i) ≤ ∑ i ∈ insert y (W.erase x), f i at h
    rw [sum_insert ne,← add_sum_erase _ _ hx] at h
    exact Nat.le_of_add_le_add_right h
  have bound := sum_le_sum (s:=Y \ W) (fun y hy =>
    sum_le_sum (s:=W) (fun x hx => swap x hx y hy))
  simp only [sum_const,smul_eq_mul,sz,← mul_sum] at bound
  have e := card_sdiff_add_card_eq_card wy
  have add := sum_sdiff wy (f:=f)
  rw [← e,← add,sz,add_mul,mul_add]
  exact Nat.add_le_add_right bound _

end UDeepSlots

lemma ulam_gap_sample {n m s : ℕ} (Y : Pool n) (G : Fam n) (Z : Word n → Pool n)
    (small : ∀ a ∈ G, (Z a).card ≤ s) (yp : 0 < Y.card)
    (hm : m ≤ Y.card) (room : 2*m*s ≤ Y.card) :
    ∃ W ⊆ Y, W.card = m ∧ ∃ B ⊆ G, G.card ≤ 2*B.card ∧ ∀ a ∈ B, ∀ x ∈ W, x ∉ Z a := by
  let f (x : Fin n) := (G.filter fun a => x ∈ Z a).card
  have count (V : Pool n) :
      (∑ x ∈ V, f x) = ∑ a ∈ G, (V.filter fun x => x ∈ Z a).card := by
    unfold f
    simp_rw [card_eq_sum_ones,sum_filter]
    exact sum_comm
  have total : (∑ x ∈ Y, f x) ≤ G.card*s := by
    rw [count]
    refine le_trans (sum_le_sum (g:=fun _ => s) ?_) (by rw [sum_const,smul_eq_mul])
    intro a ha
    exact le_trans (card_le_card fun x hx => (mem_filter.mp hx).2) (small a ha)
  obtain ⟨W,wy,sz,le⟩ := UDeepSlots.cheapest Y f m hm
  let good (a) := ∀ x ∈ W, x ∉ Z a
  refine ⟨W,wy,sz,G.filter good,filter_subset _ _,?_,fun _ ha => (mem_filter.mp ha).2⟩
  have loss : (G.filter fun a => ¬good a).card ≤ ∑ x ∈ W, f x := by
    rw [count,card_filter]
    refine sum_le_sum fun a _ => ?_
    split
    · next h =>
        unfold good at h
        push Not at h
        obtain ⟨x,hx,xz⟩ := h
        exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,xz⟩⟩
    exact Nat.zero_le _
  have cost : 2 * (∑ x ∈ W, f x) ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ yp
    calc
      _ = 2 * (Y.card * (∑ x ∈ W, f x)) := by ring
      _ ≤ 2 * (m * (G.card*s)) := Nat.mul_le_mul_left _ (le.trans (Nat.mul_le_mul_left _ total))
      _ = 2*m*s * G.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ room
  have split := card_filter_add_card_filter_not (s:=G) good
  omega

open Finset UBound UPacket UPoint UPeel
set_option maxHeartbeats 1800000
open scoped Classical

lemma ulam_single_omission {n d j : ℕ} (hd : 2 ≤ d) (p w : Word n) (C X : Pool n)
    (tc : C.card = d+1) (dis : Disjoint C X) (jc : j ≤ C.card) (bad : ¬ Same p w C)
    (G : Fam n) (same : ∀ a ∈ G, Same a p C)
    (avoid : ∀ a ∈ G, ∀ x ∈ X, rk a C x ≠ j) :
    ∃ Y ⊆ cylinder w (univ \ C), (∀ b ∈ Y, ∃ a ∈ G,
      (C ∪ X).card < UBound.dist a b (C ∪ X) + (d+1)) ∧
      X.card * (G.image (fun a => UPoint.read a (C ∪ X))).card ≤
        (C.card+1) * (Y.image (fun b => UPoint.read b (C ∪ X))).card := by
  let Q := C ∪ X
  let key (b : Word n) := UPoint.read b Q
  let W := G.image key
  let P := cylinder w (univ \ C)
  let Y := P.filter fun b => ∃ a ∈ G, Q.card < UBound.dist a b Q + (d+1)
  refine ⟨Y,filter_subset _ _,fun b hb => (mem_filter.mp hb).2,?_⟩
  have pick (z : ↥W) : ∃ a ∈ G, key a = z.val := mem_image.mp z.property
  choose a ag az using pick
  have no : ¬ meet p w C (d+1) := by
    rintro ⟨S,sc,le,h⟩
    exact bad ((eq_of_subset_of_card_le sc (tc.le.trans le)) ▸ h)
  obtain ⟨r,hr,_⟩ := ulam_peel_colors p w C no
  let R := (range (C.card+1)).erase j
  have valid (i) (hi : i ∈ R) : i ≤ C.card := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)
  have rc : R.card ≤ C.card := by
    unfold R
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le jc)), card_range]
    omega
  choose f c inj ok dec using ulam_peel_matching hd p w C r hr R valid rc
  let Z := ↥X × ↥W
  let u (z : Z) := rk (a z.2) C z.1.val
  have seen (z : Z) (x) (hx : x ∈ X) : UPeel.part (a z.2) C z.1.val x ∈ slots R (u z) :=
    UPeel.part_mem (mem_erase.mpr ⟨avoid _ (ag _) x hx,
      mem_range.mpr (Nat.lt_succ_of_le (rk_bound _ _ _))⟩)
  choose b placed using fun z : Z =>
    ulam_peel_placement (a z.2) w C X dis z.1.val (f (u z))
      (fun x hx => (ok _ _ (seen z x hx)).1)
  have lower : (univ : Finset Z).card ≤ ((range (C.card+1)) ×ˢ Y.image key).card := by
    refine card_le_card_of_injOn (fun z : Z => (u z,key (b z))) ?_ ?_
    · intro z _
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (rk_bound _ _ _)),
        mem_image.mpr ⟨b z, mem_filter.mpr ⟨?_, a z.2, ag _, ?_⟩, rfl⟩⟩
      · exact mem_cylinder.mpr (by simpa using (placed z).1)
      exact ulam_peel_opposite dis (same _ (ag _)) hr _ _ (seen z) (ok _) (dec _) (placed z)
    intro z _ y _ e
    have eq : Same (b z) (b y) Q := same_read (congrArg Prod.snd e)
    have eu : u y = u z := congrArg Prod.fst e.symm
    have py : UPeel.Placed C X (a y.2) w (b y) y.1.val (f (u z)) := by rw [← eu]; exact placed y
    have sy : ∀ x ∈ X, UPeel.part (a y.2) C y.1.val x ∈ slots R (u z) := by
      rw [← eu]; exact seen y
    obtain ⟨co,cut⟩ := ulam_peel_recover z.1.property y.1.property
      ((same _ (ag _)).trans (same _ (ag _)).symm) _ (seen z) sy (inj _) (placed z) py eq
    exact Prod.ext (Subtype.ext cut)
      (Subtype.ext ((az _).symm.trans ((read_same co).trans (az _))))
  unfold Z at lower
  rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,card_product,card_range] at lower
  exact lower

open Finset UBound UDeepSlots
open scoped Classical
set_option maxHeartbeats 1300000

theorem ulam_short_gap_cost {n t m s j : ℕ} (ht : 3 ≤ t) (p w : Word n) (C Y : Pool n)
    (tc : C.card = t) (dis : Disjoint C Y) (jc : j ≤ C.card) (bad : ¬ Same p w C)
    (F G : Fam n) (ha : Anti F (n-t)) (gf : G ⊆ F)
    (same : ∀ a ∈ G, Same a p C) (few : ∀ a ∈ G, (gap a C Y j).card ≤ s)
    (yp : 0 < Y.card) (hm : m ≤ Y.card) (room : 2*m*s ≤ Y.card) :
    m * G.card ≤ 2*(C.card+1) * (cylinder w (univ \ C) \ F).card := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, t = d+1 := ⟨t-1,by omega⟩
  obtain ⟨X,xy,sz,B,bg,bd,avoid⟩ := ulam_gap_sample Y G (fun a => gap a C Y j) few yp hm room
  let P := cylinder w (univ \ C)
  let V := (F ∩ P) ∪ B
  have vf : V ⊆ F := union_subset inter_subset_left (bg.trans gf)
  have pure (a : Word n) : a ∈ P ↔ Same a w C := by
    unfold P
    rw [mem_cylinder, Finset.sdiff_sdiff_eq_self (subset_univ C)]
  have rem : V \ P = B := by
    ext a
    rw [mem_sdiff]
    constructor
    · rintro ⟨av,ap⟩
      exact (mem_union.mp av).resolve_left (fun h => ap (mem_inter.mp h).2)
    intro ab
    exact ⟨mem_union_right _ ab,fun ap =>
      bad ((same _ (bg ab)).symm.trans ((pure a).mp ap))⟩
  have missing : P \ V = P \ F := by
    ext a
    rw [mem_sdiff, mem_sdiff]
    exact ⟨fun h => ⟨h.1, fun af => h.2 (mem_union_left _ (mem_inter.mpr ⟨af, h.1⟩))⟩,
      fun h => ⟨h.1, fun av => h.2 (vf av)⟩⟩
  have va : Anti V (n-(d+1)) := fun a av b bv => ha a (vf av) b (vf bv)
  have closed : ∀ b ∈ P, ∀ c : Word n, Same c b (C ∪ X) → c ∈ P := by
    intro b bp c cb
    exact (pure c).mpr ((cb.mono subset_union_left).trans ((pure b).mp bp))
  have tq : d+1 ≤ (C ∪ X).card := tc.ge.trans (card_le_card subset_union_left)
  have pay : X.card * (V \ P).card ≤ (C.card+1) * (P \ V).card := by
    apply ulam_projected_expansion ht (C ∪ X) tq V P va closed
    intro A sub
    rw [rem] at sub
    apply ulam_single_omission (by omega) p w C X tc (dis.mono_right xy) jc bad A
      (fun a h => same a (bg (sub h)))
    exact fun a h x hx e => avoid a (sub h) x hx (mem_filter.mpr ⟨xy hx,e⟩)
  rw [rem,missing,sz] at pay
  calc
    _ ≤ m*(2*B.card) := Nat.mul_le_mul_left _ bd
    _ = 2*(m*B.card) := by ring
    _ ≤ 2*((C.card+1)*(P \ F).card) := Nat.mul_le_mul_left _ pay
    _ = _ := Nat.mul_assoc _ _ _ |>.symm
