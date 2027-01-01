import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDenseOrdersMeet
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_dense_cylinders

Topic: combinatorics   Node: 2841fa3b0758

Provenance: original. Related work: IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Beyond ulam_local_cylinders for the local step. Short orders need not force membership. This permits sparse holes in each cylinder independently, with no restriction on d.

Let n=d+t with t≥256(k+256)² and t>2^51(128(2k)^2)^6. A word is a permutation taking positions to labels. Same a b A means equal relative order on the label set A. Suppose F has Ulam diameter at most d, so each pair agrees on at least t labels. For every a in F suppose there is a set A of at most t+k labels with 3 times n! / |A|! strictly less than 4 times the number of b in F satisfying Same a b A. If F has at least n falling d members, then there are a set Q of exactly d free labels and a word b such that F equals cylinder b Q, the full set of all words agreeing with b in relative order on the t labels outside Q.
-/

open UBound Finset
open scoped Classical

theorem ulam_dense_cylinders {n d t k : ℕ} (size : n = d+t) (F : Fam n)
    (anti : Anti F d) (small : 256*(k+256)^2 ≤ t) (room : 2^51*(128*(2*k)^2)^6 < t)
    (locality : ∀ a ∈ F, ∃ A : Pool n, A.card ≤ t+k ∧
      3*n.descFactorial (n-A.card) < 4*(F.filter fun b => Same a b A).card)
    (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  classical
  have chosen (a : Word n) : ∃ A : Pool n, a ∈ F →
      A.card ≤ t+k ∧ 3*n.descFactorial (n-A.card) < 4*(F.filter fun b => Same a b A).card := by
    by_cases ha : a ∈ F
    · obtain ⟨A,hA⟩ := locality a ha
      exact ⟨A,fun _ => hA⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose A cert using chosen
  have meet (a) (ha : a ∈ F) (b) (hb : b ∈ F) :
      ∃ L ⊆ A a ∩ A b, t ≤ L.card ∧ Same a b L := by
    refine ulam_dense_orders_meet a b (A a) (A b) (F.filter fun c => Same a c (A a))
      (F.filter fun c => Same b c (A b)) (cert a ha).1 (cert b hb).1 small
      (fun _ hc => (mem_filter.mp hc).2) (fun _ hc => (mem_filter.mp hc).2) ?_
      (cert a ha).2 (cert b hb).2
    intro c hc e he
    have := anti c (mem_filter.mp hc).1 e (mem_filter.mp he).1
    omega
  have fp := Nat.factorial_mul_descFactorial (show d ≤ n by omega)
  have pos : 0 < n.descFactorial d :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (Nat.factorial_pos n) fp.symm)
  obtain ⟨a,ha⟩ := card_pos.mp (pos.trans_le big)
  obtain ⟨U,ua,ut,_⟩ := meet a ha a ha
  obtain ⟨W,wu,wt⟩ := exists_subset_card_eq ut
  have wa := wu.trans (ua.trans inter_subset_left)
  refine ulam_shared_supports size F W (fun b => A b \ W) wt ?_ room ?_ big
  · intro b hb
    obtain ⟨S,sub,st,_⟩ := meet a ha b hb
    have extra : A b \ W ⊆ (A a \ W) ∪ (A b \ S) := by
      intro x hx
      obtain ⟨xb,xw⟩ := mem_sdiff.mp hx
      by_cases xs : x ∈ S
      · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp (sub xs)).1,xw⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨xb,xs⟩)
    have bound := (card_le_card extra).trans (card_union_le _ _)
    rw [card_sdiff_of_subset wa,card_sdiff_of_subset (sub.trans inter_subset_right)] at bound
    have na := (cert a ha).1
    have nb := (cert b hb).1
    omega
  intro b hb c hc
  obtain ⟨S,sub,st,same⟩ := meet b hb c hc
  refine ⟨S,?_,st,same⟩
  intro x hx
  obtain ⟨xb,xc⟩ := mem_inter.mp (sub hx)
  by_cases xw : x ∈ W
  · exact mem_union_left _ xw
  exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨xb,xw⟩,mem_sdiff.mpr ⟨xc,xw⟩⟩)
