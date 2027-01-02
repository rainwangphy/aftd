import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGapChoice
import AFTD.Kb.Tcs.UlamEndpointConflict
import AFTD.Kb.Tcs.UlamGridGap
import AFTD.Kb.Tcs.UlamGapGrid
import AFTD.Kb.Tcs.UlamShuffledEndpoint
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamPeelMatching
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamPeelOpposite
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamLayoutCutCoordinates
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamCutPathBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_uniform_order_gap

Topic: combinatorics   Node: 80d09649618d

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

For each natural number s there exists a natural number K such that the following holds for all n and t≥3. Take a set C of s labels out of n and permutations p,w having no subset of C of cardinality at least t on which their relative orders agree. Suppose A,B are families of permutations of n labels, every member of A agrees with p in relative order on C, every member of B agrees with w there, and each pair from A and B has a common subsequence of length at least t. Then min(|A|,|B|) is at most K times the natural number subtraction n.descFactorial (n−s) minus (|A|+|B|).
-/

set_option maxHeartbeats 1800000
open Finset UBound UPeel UPacket UGapCuts
open scoped Classical
namespace USwap
variable {n d : ℕ} {C : Pool n} {a u p w : Word n} {r : Fin n → ℕ}

def changed (a u : Word n) (z y : Fin n) : Prop :=
  ¬ (pos u z < pos u y ↔ pos a z < pos a y)

lemma crossSide {x y z : Fin n} (xz : x ≠ z) (yz : y ≠ z)
    (cx : changed a u z x) (cy : changed a u z y)
    (ord : pos a x < pos a y ↔ pos u x < pos u y) :
    (pos a z < pos a x ↔ pos a z < pos a y) := by
  have neq (f : Word n) : pos f x ≠ pos f z := fun h => xz (pos_inj f h)
  have ne (f : Word n) : pos f y ≠ pos f z := fun h => yz (pos_inj f h)
  unfold changed at cx cy
  have := neq a
  have := ne a
  have := neq u
  have := ne u
  omega

lemma swap_gap {z : Fin n} (zc : z ∈ C) (co : Same u a C) (ord : Same u a (univ \ C))
    (move : ∀ v ∈ C, v ≠ z → ∀ y ∉ C, (pos u v < pos u y ↔ pos a v < pos a y)) :
    ∃ i ≤ C.card, ∀ y ∉ C, changed a u z y → rk a C y = i := by
  have side {y : Fin n} (yn : y ∉ C) (ch : changed a u z y) (v) (vc : v ∈ C)
      (ne : v ≠ z) : (pos a v < pos a y ↔ pos a v < pos a z) := by
    have h := move v vc ne y yn
    have g := co v vc z zc
    have hz (f : Word n) : pos f z ≠ pos f y :=
      fun he => yn ((pos_inj f he) ▸ zc)
    have ha := hz a
    have hu := hz u
    have va : pos a v ≠ pos a z := fun h => ne (pos_inj a h)
    have vu : pos u v ≠ pos u z := fun h => ne (pos_inj u h)
    unfold changed at ch
    omega
  by_cases ex : ∃ x ∉ C, changed a u z x
  · obtain ⟨x,xn,cx⟩ := ex
    refine ⟨rk a C x,rk_bound _ _ _,?_⟩
    intro y yn cy
    unfold rk
    apply congrArg card
    refine filter_congr fun v vc => ?_
    by_cases vz : v = z
    · subst v
      exact crossSide (ne_of_mem_of_not_mem zc yn).symm (ne_of_mem_of_not_mem zc xn).symm
        cy cx (ord _ (mem_sdiff.mpr ⟨mem_univ _,yn⟩) _ (mem_sdiff.mpr ⟨mem_univ _,xn⟩)).symm
    exact (side yn cy v vc vz).trans (side xn cx v vc vz).symm
  exact ⟨0,Nat.zero_le _,fun y yn cy => (ex ⟨y,yn,cy⟩).elim⟩

end USwap

open Finset UBound UGapCuts UPeel UPacket
open scoped Classical
namespace USwap
variable {n d s l : ℕ} {C : Pool n} {p w : Word n} {r : Fin n → ℕ}

lemma hole (I : Coords p C d s) (hr : ranked p w C l r) (M : Map p w C r l)
    (B : Fam n) (inside : ∀ b ∈ B, Same b w C)
    (T : Finset (Grid d s)) (good : ∀ z ∈ T, ∀ b ∈ B, l < ulam_lcs n (row I z) b) :
    ∃ H : Finset (Grid d s), T ⊆ H ∧ H.card + B.card ≤ n.descFactorial (n-C.card) ∧
      ∀ z, (∀ b ∈ B, Sends C M.f (row I z) b → False) → z ∈ H := by
  obtain ⟨f,inj,send⟩ := partner I M
  let H := univ.filter fun z => f z ∉ B
  have sub : H.image f ∪ B ⊆ cylinder w (univ \ C) := by
    intro b hb
    apply mem_cylinder.mpr
    rw [Finset.sdiff_sdiff_eq_self (subset_univ _)]
    rcases mem_union.mp hb with h|h
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact (send z).1
    exact inside b h
  have dis : Disjoint (H.image f) B := by
    apply disjoint_left.mpr
    intro b hb bb
    obtain ⟨z,zh,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp zh).2 bb
  have cap := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_cylinder,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at cap
  refine ⟨H,?_,cap,fun z h => mem_filter.mpr ⟨mem_univ _,fun a => h _ a (send z).2⟩⟩
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,fun lost => ?_⟩
  exact (good z hz _ lost).not_ge (ulam_gap_conflict M hr (anchors I z) (send z).1
    (anchors I z) (Same.refl _ _) (fun _ _ _ _ _ => Iff.rfl) (send z).2)

lemma cut_charge (I : Coords p C d s) (hl : 2 ≤ l) (hr : ranked p w C l r)
    (B : Fam n) (inside : ∀ b ∈ B, Same b w C)
    (T : Finset (Grid d s)) (good : ∀ z ∈ T, ∀ b ∈ B, l < ulam_lcs n (row I z) b)
    (D : ℕ) (price : n.descFactorial (n-C.card) ≤ T.card + B.card + D) :
    ∃ E : Finset (Grid d s), E.card ≤ 2*(s+1)*D ∧
      ∀ a x y, (a,x) ∈ T → (a,y) ∉ T → Near x y → (a,y) ∈ E := by
  let A := Fin (s+1) × Fin 2
  have pick (i : A) : ∃ M : Map p w C r l, M.c i.1.val = i.2.val := by
    have less : i.1.val ≤ C.card := by rw [I.count]; exact Nat.le_of_lt_succ i.1.isLt
    obtain ⟨M,e,_⟩ := ulam_gap_choice hl p w C r hr _ _ less (i.2.isLt.trans_le hl)
    exact ⟨M,e⟩
  choose M col using pick
  choose H sub cap yes using fun i => hole I hr (M i) B inside T good
  let U (i : A) := H i \ T
  refine ⟨univ.biUnion U,?_,?_⟩
  · calc
      _ ≤ ∑ i : A, (U i).card := card_biUnion_le
      _ ≤ ∑ _i : A, D := by
        refine sum_le_sum fun i _ => ?_
        have := cap i
        rw [show U i = H i \ T from rfl,card_sdiff_of_subset (sub i)]
        omega
      _ = 2*(s+1)*D := by rw [sum_const,card_univ,Nat.nsmul_eq_mul]; unfold A; rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm (s+1) 2]
  intro a x y tx ty near
  obtain ⟨z,zc,moves⟩ := I.change a x y near
  have co := (anchors I (a,x)).trans (anchors I (a,y)).symm
  have ord := same_ord I a x y
  obtain ⟨i,ic,only⟩ := swap_gap zc co ord moves
  let h : Fin 2 := if r z = 0 then 1 else 0
  have diff : h.val ≠ r z := by unfold h; split <;> simp <;> omega
  let j : A := (⟨i,by rw [← I.count]; omega⟩,h)
  refine mem_biUnion.mpr ⟨j,mem_univ _,mem_sdiff.mpr ⟨yes j _ ?_,ty⟩⟩
  intro b bb sent
  refine (good _ tx b bb).not_ge (ulam_gap_conflict (M j) hr (anchors I (a,y)) (inside b bb)
    (anchors I (a,x)) ord ?_ sent)
  intro v vc u un eq
  by_cases vz : v = z
  · subst v
    by_contra miss
    rw [only u un miss] at eq
    exact diff ((col j).symm.trans eq)
  exact moves v vc vz u un
end USwap

open Finset UBound UGapCuts UPeel UPacket USwap
open scoped Classical

theorem ulam_uniform_order_gap (s : ℕ) :
    ∃ K : ℕ, ∀ {n t : ℕ}, 3 ≤ t → ∀ (C : Pool n), C.card = s →
      ∀ (p w : Word n), (¬ ∃ S ⊆ C, t ≤ S.card ∧ Same p w S) →
      ∀ A B : Fam n, (∀ a ∈ A, Same a p C) → (∀ b ∈ B, Same b w C) →
      (∀ a ∈ A, ∀ b ∈ B, t ≤ ulam_lcs n a b) →
      min A.card B.card ≤ K * (n.descFactorial (n-s) - (A.card+B.card)) := by
  obtain ⟨K,rule⟩ := ulam_grid_gap s
  refine ⟨K,?_⟩
  intro n t ht C sc p w fail A B ins inside cross
  obtain ⟨l,rfl⟩ : ∃ l, t = l+1 := ⟨t-1,by omega⟩
  have hl : 2 ≤ l := by omega
  obtain ⟨r,hr,_⟩ := ulam_peel_colors (d:=l) p w C fail
  let d := n-s
  obtain ⟨e,g,onto,proj,rank,near⟩ := ulam_gap_grid (d:=d) C p sc rfl
  let I : Coords p C d s := ⟨e,g,sc,onto,proj,rank,near⟩
  let T := univ.filter fun z => row I z ∈ A
  let N := n.descFactorial (n-s)
  let D := N - (A.card+B.card)
  have nt : Fintype.card (Grid d s) = N := by
    rw [Fintype.card_congr g,Fintype.card_coe,card_cylinder,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,sc]
  have ta : T.card = A.card := by
    refine card_bij (fun z _ => row I z) (fun z hz => (mem_filter.mp hz).2)
      (fun _ _ _ _ h => I.g.injective (Subtype.ext h)) ?_
    intro a ha
    have mem : a ∈ cylinder p (univ \ C) := mem_cylinder.mpr (by simpa using ins a ha)
    obtain ⟨z,ez⟩ := I.g.surjective ⟨a,mem⟩
    have eza : row I z = a := congrArg Subtype.val ez
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,by rwa [eza]⟩,eza⟩
  have good : ∀ z ∈ T, ∀ b ∈ B, l < ulam_lcs n (row I z) b :=
    fun z hz b hb => cross _ (mem_filter.mp hz).2 _ hb
  obtain ⟨E,eb,ec⟩ := cut_charge I hl hr B inside T good D (by
    rw [sc,ta]
    change N ≤ _ + (N - _)
    omega)
  have pay : T.card + B.card ≤ N := by
    obtain ⟨M,_⟩ := ulam_gap_choice hl p w C r hr 0 0 (Nat.zero_le _) (by omega)
    obtain ⟨H,sub,size,_⟩ := hole I hr M B inside T good
    rw [sc] at size
    exact (Nat.add_le_add (card_le_card sub) le_rfl).trans size
  have move : ∀ first : Bool, ∃ H : Finset (Grid d s), T ⊆ H ∧ H.card ≤ T.card + D ∧
      ∀ x, Room first x → Trace (frontSlots d first) (fiber T x) (fiber H x) := by
    intro first
    let i := if first then 0 else C.card
    have ic : i ≤ C.card := by unfold i; split <;> omega
    obtain ⟨M,_,lo,hi⟩ := ulam_gap_choice hl p w C r hr i 0 ic (by omega)
    have ext : (first = true → M.f 0 = C.card) ∧ (first = false → M.f C.card = 0) := by
      cases first
      · exact ⟨by simp,fun _ => hi rfl⟩
      exact ⟨fun _ => lo rfl,by simp⟩
    obtain ⟨H,sub,size,yes⟩ := hole I hr M B inside T good
    rw [sc] at size
    refine ⟨H,sub,?_,?_⟩
    · change H.card + B.card ≤ N at size
      unfold D
      omega
    intro x room a ha b c fix same
    refine (at_fiber _ _ _).mpr (yes _ ?_)
    intro v hv send
    exact (good _ ((at_fiber _ _ _).mp ha) _ hv).not_ge
      (ulam_shuffled_endpoint I hl hr M first x room ext a b c fix same v (inside v hv) send)
  have res := rule T E eb ec move
  rw [nt,ta] at res
  change min A.card B.card ≤ K * D
  omega
