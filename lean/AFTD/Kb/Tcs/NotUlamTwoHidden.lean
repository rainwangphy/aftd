import AFTD.Prelude
import AFTD.Kb.Tcs.NotUlamAdaptiveFixedGap

/-!
# not_ulam_two_hidden

Topic: combinatorics   Node: 102a035b01d1

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/two-hidden.md. The auxiliary statement is not asserted by those papers.

Negate the following universal statement. For every natural m and lists A and F of orders (lists of naturals), assume 3 ≤ m, assume explicitly that every p in A is a permutation of List.range m (∀ p ∈ A, p.Perm (List.range m)), and assume UHideTwo.check (UHideTwo.put (m+1) (UHideTwo.put m A)) F = true. Then there exists a list G of orders such that UHideTwo.check (UHideTwo.put m A) G = true and F.length ≤ (m+2) * G.length. Here put inserts the next letter at all slots and check tests distinctness, membership and pairwise sharing of an ordered triple via UAdaptiveTest.full.
-/

open UAdaptiveTest
namespace UHideTwo
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def put (m : ℕ) (A : List Order) : List Order :=
  A.flatMap fun p => (List.range (m+1)).map fun i => p.insertIdx i m

def check (L : List Order) (F : List Order) : Bool :=
  decide F.Nodup && (F.all fun p => L.contains p) && full F

def cap : ℕ → ℕ → List Order → Bool
  | 0, k, L => decide (L.length ≤ k)
  | t+1, k, L =>
    if L.length ≤ k then true else
    match L, k with
    | [], _ => true
    | _ :: _, 0 => false
    | a :: B, j+1 => cap t (j+1) B && cap t j (B.filter (same3 a))

lemma sound {t k : ℕ} {L : List Order} {G : Finset Order}
    (hc : cap t k L = true) (sub : ∀ u ∈ G, u ∈ L)
    (ok : ∀ u ∈ G, ∀ v ∈ G, same3 u v = true) : G.card ≤ k := by
  induction t generalizing k L G with
  | zero =>
    have h : L.length ≤ k := of_decide_eq_true hc
    exact le_trans (Finset.card_le_card (show G ⊆ L.toFinset from
      fun u hu => List.mem_toFinset.mpr (sub u hu))) (L.toFinset_card_le.trans h)
  | succ t ih =>
    by_cases h : L.length ≤ k
    · exact le_trans (Finset.card_le_card (show G ⊆ L.toFinset from
        fun u hu => List.mem_toFinset.mpr (sub u hu))) (L.toFinset_card_le.trans h)
    rw [cap.eq_def] at hc
    simp only [if_neg h] at hc
    cases L with
    | nil => simp at h
    | cons a B =>
      cases k with
      | zero => contradiction
      | succ j =>
        have he : cap t (j+1) B = true ∧ cap t j (B.filter (same3 a)) = true :=
          (Bool.and_eq_true _ _).mp hc
        by_cases ha : a ∈ G
        · have u : (G.erase a).card ≤ j := by
            refine ih he.2 ?_ ?_
            · intro v hv
              obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
              exact List.mem_filter.mpr ⟨(List.mem_cons.mp (sub v hm)).resolve_left hne,ok a ha v hm⟩
            · exact fun u hu v hv => ok u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
          have card := Finset.card_erase_add_one ha
          omega
        · refine ih he.1 ?_ ok
          intro u hu
          exact (List.mem_cons.mp (sub u hu)).resolve_left (fun e => ha (e ▸ hu))

def anchors : List Order := [[0,1,2,3,4,5],[2,1,5,0,4,3],[4,5,1,3,2,0]]
def big : List Order :=
[[6,7,0,1,2,3,4,5],
  [7,0,1,6,2,3,4,5],
  [6,0,1,2,3,7,4,5],
  [6,0,1,2,7,3,4,5],
  [2,7,1,5,0,4,3,6],
  [4,5,1,6,3,2,7,0],
  [0,6,1,2,3,7,4,5],
  [0,6,1,2,7,3,4,5],
  [4,5,1,3,6,2,7,0],
  [2,1,5,7,0,4,3,6],
  [2,1,7,5,0,4,3,6],
  [0,1,6,2,3,7,4,5],
  [7,4,6,5,1,3,2,0],
  [6,2,1,5,0,7,4,3],
  [6,2,7,1,5,0,4,3],
  [0,1,2,3,7,4,6,5],
  [0,1,2,7,3,4,6,5],
  [0,1,6,2,7,3,4,5],
  [7,4,5,1,3,2,0,6],
  [7,4,5,1,6,3,2,0],
  [7,4,5,6,1,3,2,0],
  [2,7,1,5,0,4,6,3],
  [2,7,1,5,0,6,4,3],
  [6,2,1,5,7,0,4,3],
  [6,2,1,7,5,0,4,3],
  [0,1,2,3,7,4,5,6],
  [0,1,2,7,3,4,5,6],
  [0,1,2,3,6,7,4,5],
  [0,1,2,3,7,6,4,5],
  [0,1,2,7,3,6,4,5],
  [0,1,2,6,3,7,4,5],
  [7,4,5,1,3,2,6,0],
  [7,4,5,1,3,6,2,0],
  [6,4,5,1,3,2,7,0],
  [2,1,5,0,6,7,4,3],
  [2,6,7,1,5,0,4,3],
  [2,7,6,1,5,0,4,3],
  [0,1,2,6,7,3,4,5],
  [0,1,2,7,6,3,4,5],
  [6,7,4,5,1,3,2,0],
  [7,6,4,5,1,3,2,0],
  [2,1,5,7,0,4,6,3],
  [2,1,7,5,0,4,6,3],
  [2,1,5,7,0,6,4,3],
  [2,1,7,5,0,6,4,3],
  [2,1,5,6,0,7,4,3],
  [2,7,1,5,6,0,4,3],
  [2,1,6,5,0,7,4,3],
  [2,7,1,6,5,0,4,3],
  [2,6,1,5,7,0,4,3],
  [2,6,1,7,5,0,4,3],
  [2,1,5,6,7,0,4,3],
  [2,1,5,7,6,0,4,3],
  [2,1,7,5,6,0,4,3],
  [2,1,6,5,7,0,4,3],
  [2,1,6,7,5,0,4,3],
  [2,1,7,6,5,0,4,3]]

lemma fits : check (put 7 (put 6 anchors)) big = true := by decide +kernel
lemma small : cap 21 7 (put 6 anchors) = true := by decide +kernel

end UHideTwo

open UHideTwo

theorem not_ulam_two_hidden :
    ¬ (∀ (m : ℕ) (A F : List Order), 3 ≤ m →
       (∀ p ∈ A, p.Perm (List.range m)) →
       UHideTwo.check (UHideTwo.put (m+1) (UHideTwo.put m A)) F = true →
       ∃ G : List Order, UHideTwo.check (UHideTwo.put m A) G = true ∧ F.length ≤ (m+2) * G.length) := by
  intro h
  have perms : ∀ p ∈ UHideTwo.anchors, p.Perm (List.range 6) := by decide
  obtain ⟨G,hG,hc⟩ := h 6 UHideTwo.anchors UHideTwo.big (by decide) perms UHideTwo.fits
  unfold UHideTwo.check at hG
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,UAdaptiveTest.full,
    List.contains_iff_mem] at hG
  have b : G.toFinset.card ≤ 7 := by
    apply UHideTwo.sound UHideTwo.small
    · exact fun u hu => hG.1.2 u (List.mem_toFinset.mp hu)
    · exact fun u hu v hv => hG.2 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)
  rw [List.toFinset_card_of_nodup hG.1.1] at b
  change 57 ≤ 8 * G.length at hc
  omega
