import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamPartialWordCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_positive_deficit_bound

Topic: combinatorics   Node: 69a8ce22d713

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 in arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to lower it. Helper for ulam_polynomial_anticode. Reduces the positive deficit estimate to ulam_partial_word_count.

For positive d≤n, take t≤2d and p,q,h≤d. A nonempty family F has sets Qi⊆P and Hi of respective sizes q,h, with |P|≤1024d². Outside Qi∪Hi each label has at most 4096d² prescribed positions. Suppose every pair has cost at most q+2h+t, where cost is the sum of the two H sizes, size of the Q union, and distance outside both rare sets Qi∪Hi. If each i is within distance p of a fixed permutation off Qi∪Hi and a fixed J of size at most 4d, then 2^h |F|≤2 (2097152 d³)^t n^(q+2h+p).
-/

namespace UBound
open Finset
variable {n d q h t p : ℕ}

end UBound

open Finset UBound

theorem ulam_positive_deficit_bound {n d q h t p : ℕ}
    (F : Fam n) (Q H : Word n → Pool n) (J P : Pool n)
    (options : Fin n → Finset ℕ) (a : Word n)
    (hd : 0 < d) (hn : d ≤ n) (ne : F.Nonempty)
    (ht : t ≤ 2*d) (hp : p ≤ d) (hq : q ≤ d) (hs : h ≤ d)
    (hj : J.card ≤ 4*d) (ml : P.card ≤ 1024*d^2)
    (validQ : ∀ c ∈ F, Q c ⊆ P ∧ (Q c).card = q ∧ (H c).card = h)
    (le : ∀ i ∈ F, ∀ j ∈ F, cost Q H i j ≤ q + 2*h + t)
    (co : ∀ c ∈ F, UBound.dist a c ((univ \ rareSet Q H c) \ J) ≤ p)
    (osl : ∀ x, (options x).card ≤ 4096*d^2)
    (opt : ∀ c ∈ F, ∀ x ∉ Q c ∪ H c, pos c x ∈ options x) :
    2^h * F.card ≤ 2 * (UBound.base d)^t * n^(q+2*h+p) := by
  classical
  obtain ⟨L,hl,G,gf,gn,gs,ge⟩ := pinH F ne H (h := h) (fun c hc => (validQ c hc).2.2)
  have hh (c : Word n) (hc : c ∈ G) :
      ∃ Z : Pool n, Z.card = p ∧ Same a c ((univ \ rareSet Q H c) \ (J ∪ Z)) := by
    obtain ⟨U,_,hu,agree⟩ := deletion a c ((univ \ rareSet Q H c) \ J)
    have ub := hu.le.trans (co c (gf hc))
    have pn : p ≤ (univ : Pool n).card := by simpa using hp.trans hn
    obtain ⟨Z,uz,_,hz⟩ := exists_subsuperset_card_eq (subset_univ U) ub pn
    refine ⟨Z,hz,agree.mono ?_⟩
    intro x hx
    have s : x ∈ U → x ∈ Z := fun h => uz h
    simp at hx ⊢
    tauto
  choose! Z zq using hh
  have sz : ((univ : Pool n).powersetCard p).card ≤ n^p := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  obtain ⟨W,hw,K,kg,kn,ks,ke⟩ := pin G gn Z _ (fun c hc =>
    mem_powersetCard.mpr ⟨subset_univ _,(zq c hc).1⟩) sz
  have kf := kg.trans gf
  have jw : (J ∪ W).card ≤ 5*d := by
    have := (mem_powersetCard.mp hw).2
    have := card_union_le J W
    omega
  have val (i : Word n) (hi : i ∈ K) : Q i ⊆ P ∧ (Q i).card = q :=
    ⟨(validQ i (kf hi)).1,(validQ i (kf hi)).2.1⟩
  have comp (i : Word n) (hi : i ∈ K) (j : Word n) (hj : j ∈ K) :
      bill Q L i j ≤ q+t := by
    have bd := le i (kf hi) j (kf hj)
    unfold cost joint rareSet at bd
    rw [ge i (kg hi),ge j (kg hj),hl] at bd
    have e : univ \ (Q i ∪ L ∪ (Q j ∪ L)) = common Q L i j := by
      ext x
      simp [common]
      tauto
    rw [e] at bd
    unfold bill
    omega
  have same (i : Word n) (hi : i ∈ K) : Same a i ((univ \ (Q i ∪ L)) \ (J ∪ W)) := by
    have e := (zq i (kg hi)).2
    unfold rareSet at e
    rwa [ke i hi,ge i (kg hi)] at e
  have both (i : Word n) (hi : i ∈ K) (j : Word n) (hj : j ∈ K) :
      Same i j (common Q L i j \ (J ∪ W)) := by
    refine Same.trans (b := a) ((same i hi).symm.mono ?_) ((same j hj).mono ?_) <;>
      intro x hx <;> simp [common] at hx ⊢ <;> tauto
  have opt' (i : Word n) (hi : i ∈ K) : ∀ x ∉ Q i ∪ L, pos i x ∈ options x := by
    simpa only [ge i (kg hi)] using opt i (kf hi)
  have f := ulam_partial_word_count K Q L (J ∪ W) P options hd (hd.trans_le hn) kn ht hq hl hs jw ml
    val comp both osl opt'
  calc
    _ ≤ 2*n^h * (n^p * ((UBound.base d)^t * n^(q+h))) :=
      gs.trans (Nat.mul_le_mul_left _ (ks.trans (Nat.mul_le_mul_left _ f)))
    _ = _ := by rw [show q+2*h+p = h+(p+(q+h)) by omega, pow_add n h (p+(q+h)), pow_add n p]; ring
