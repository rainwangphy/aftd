import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutShattering
import AFTD.Kb.Tcs.UlamShortDegree
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_universal_anticode

Topic: combinatorics   Node: ccbe79db2638

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Compare shattering by orders in arXiv:2112.01946 and independent transversals in arXiv:1811.02687. See state/campaigns/ulam_anticode_conjecture/shatter-4048.md

Let 2≤t≤n, h≤n and h!≥4 binom(n,h)(t−1)^(2n). Given any family G of permutations of n labels with pairwise common subsequences of length at least t, there exists an inclusion-maximal such family F satisfying h! times |G ∖ F| ≤ binom(n,h)(t−1)^(2n) n!. For every set S of h labels and every permutation p there is a member of F placing all labels outside S at exactly their positions in p. For every label set U with |U| + h ≤ n and every permutation a, it is false that every permutation b with the same relative order as a on U (UBound.Same b a U) belongs to F. Here UBound.Anti F (n−t) means that any two members of F have a common subsequence of length at least t.
-/

set_option maxHeartbeats 1200000
open UBound Finset UGapSpin

namespace UPacked
variable {n t h : ℕ}

lemma saturate (G : Fam n) (ha : Anti G (n-t)) :
    ∃ F : Fam n, G ⊆ F ∧ Anti F (n-t) ∧ ∀ H : Fam n, F ⊆ H → Anti H (n-t) → H = F := by
  classical
  let K := univ.filter fun F : Fam n => G ⊆ F ∧ Anti F (n-t)
  obtain ⟨F,hf,maxi⟩ := exists_max_image K card (show K.Nonempty from
    ⟨G,mem_filter.mpr ⟨mem_univ _,Subset.rfl,ha⟩⟩)
  obtain ⟨sub,af⟩ := (mem_filter.mp hf).2
  exact ⟨F,sub,af,fun H incl ah => (eq_of_subset_of_card_le incl
    (maxi H (mem_filter.mpr ⟨mem_univ _,sub.trans incl,ah⟩))).symm⟩

lemma absent (ht : 2 ≤ t) (tn : t ≤ n) {F : Fam n} (ha : Anti F (n-t))
    (full : ∀ S : Pool n, S.card = h → ∀ p : Word n, ∃ b ∈ F, ∀ x ∉ S, pos p x = pos b x)
    (U : Pool n) (hu : U.card+h ≤ n) (a : Word n) :
    ¬ cylinder a (univ \ U) ⊆ F := by
  intro sub
  obtain ⟨S,hs,sh⟩ := exists_subset_card_eq
    (show h ≤ (univ \ U).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega)
  obtain ⟨p,_,rev⟩ := UForced.extend_reverse (a:=a) (b:=a) (T:=∅) (R:=U) (by simp)
  obtain ⟨b,hb,matchb⟩ := full S sh p
  have free (x) (hx : x ∈ U) : x ∉ S := fun h => (mem_sdiff.mp (hs h)).2 hx
  have only : cylinder b (univ \ univ) ⊆ F := by
    intro w hw
    have e : Same w b univ := by simpa using mem_cylinder.mp hw
    have we : w = b := (show Agree univ w b from by simp [Agree]).fill e
    rwa [we]
  obtain ⟨V,vi,vb,co⟩ := ulam_complete_order_meet ht tn F ha U univ a b sub only
  have vu := vi.trans inter_subset_left
  obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp (show 1 < V.card by omega)
  have clash (x) (hx : x ∈ V) (y) (hy : y ∈ V) (lt : pos a x < pos a y) : False := by
    have gt := rev x (vu hx) y (vu hy) lt
    rw [matchb x (free x (vu hx)),matchb y (free y (vu hy))] at gt
    exact lt_asymm ((co _ hx _ hy).mp lt) gt
  rcases lt_trichotomy (pos a x) (pos a y) with l|e|l
  · exact clash _ hx _ hy l
  · exact diff (a.symm.injective (Fin.ext e))
  exact clash _ hy _ hx l

end UPacked
open UPacked

theorem ulam_universal_anticode {n t h : ℕ} (ht : 2 ≤ t) (tn : t ≤ n) (hn : h ≤ n)
    (room : 4 * (n.choose h * (t-1)^(2*n)) ≤ h.factorial)
    (G : Fam n) (hg : Anti G (n-t)) :
    ∃ F : Fam n, Anti F (n-t) ∧ (∀ H : Fam n, F ⊆ H → Anti H (n-t) → H = F) ∧
      h.factorial * (G \ F).card ≤ n.choose h * (t-1)^(2*n) * n.factorial ∧
      (∀ S : Pool n, S.card = h → ∀ p : Word n, ∃ b ∈ F, ∀ x ∉ S, pos p x = pos b x) ∧
      (∀ U : Pool n, U.card+h ≤ n → ∀ a : Word n, ¬ (∀ b : Word n, Same b a U → b ∈ F)) := by
  classical
  obtain ⟨B,ab,small,hit⟩ := ulam_layout_shattering tn room
  let E (b : Word n) := univ.filter fun a : Word n => ulam_lcs n b a < t
  let X := B.biUnion E
  let Y := B ∪ (G \ X)
  have ok (b : Word n) (hb : b ∈ B) (a : Word n) (ha : a ∈ G \ X) : t ≤ ulam_lcs n b a := by
    by_contra! lt
    exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,lt⟩⟩)
  have ay : Anti Y (n-t) := by
    intro a ha b hb
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact ab _ ha _ hb
    · have := ok _ ha _ hb
      omega
    · have := ok _ hb _ ha
      have z : t ≤ ulam_lcs n a b := le_of_not_gt fun l => this.not_gt (UPacked.flip tn l)
      omega
    exact hg _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1
  obtain ⟨F,yf,af,maxi⟩ := UPacked.saturate Y ay
  have full (S : Pool n) (sh : S.card = h) (p : Word n) :
      ∃ b ∈ F, ∀ x ∉ S, pos p x = pos b x := by
    obtain ⟨b,hb,eq⟩ := hit S sh p
    exact ⟨b,yf (mem_union_left _ hb),eq⟩
  have excluded (U : Pool n) (hu : U.card+h ≤ n) (a : Word n) :
      ¬ (∀ b : Word n, Same b a U → b ∈ F) := by
    intro entire
    apply UPacked.absent ht tn af full U hu a
    exact fun b hb => entire b (by simpa using mem_cylinder.mp hb)
  refine ⟨F, af, maxi, ?_, full, excluded⟩
  have sub : G \ F ⊆ X := by
    intro a ha
    obtain ⟨ag,nf⟩ := mem_sdiff.mp ha
    by_contra nx
    exact nf (yf (mem_union_right _ (mem_sdiff.mpr ⟨ag,nx⟩)))
  have paid : (G \ F).card ≤ (n.choose h * n.descFactorial (n-h)) * (t-1)^(2*n) := by
    calc
      _ ≤ X.card := card_le_card sub
      _ ≤ ∑ b ∈ B, (E b).card := card_biUnion_le
      _ ≤ ∑ _ ∈ B, (t-1)^(2*n) := sum_le_sum fun b _ => ulam_short_degree b
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ small
  have fact := Nat.factorial_mul_descFactorial (Nat.sub_le n h)
  rw [show n-(n-h)=h by omega] at fact
  apply (Nat.mul_le_mul_left h.factorial paid).trans_eq
  rw [← fact]
  ring
