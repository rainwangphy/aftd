import AFTD.Prelude
import AFTD.Kb.Tcs.UlamShortOrdersMeet
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_local_cylinders

Topic: combinatorics   Node: 6728d548c3a5

Provenance: original. Related work: IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. The local step of the campaign. Applies the robust bound to a small set of labels determined by a family of short orders. Compare arXiv:2612.40620 Theorem 1.2 for fixed diameter. The hypothesis concerns unions of arbitrary cylinders.

Let t=n−d, k+3≤t and t>2^51(128(2k)^2)^6. Suppose a family of permutations has Ulam diameter at most d and each member belongs to some cylinder contained in the family fixing at most t+k labels. The choice of labels and their order can depend on the member. Then size at least n falling d forces the whole family to be one cylinder with d free labels. There is no upper restriction on d for fixed admissible t,k.
-/

open UBound Finset

theorem ulam_local_cylinders {n d t k : ℕ} (size : n = d+t) (F : Fam n)
    (anti : Anti F d) (small : k+3 ≤ t) (room : 2^51*(128*(2*k)^2)^6 < t)
    (locality : ∀ a ∈ F, ∃ A : Pool n, A.card ≤ t+k ∧ ∀ b, Same a b A → b ∈ F)
    (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  classical
  have chosen (a : Word n) : ∃ A : Pool n, a ∈ F →
      A.card ≤ t+k ∧ ∀ b, Same a b A → b ∈ F := by
    by_cases ha : a ∈ F
    · obtain ⟨A,hA⟩ := locality a ha
      exact ⟨A,fun _ => hA⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose A cert using chosen
  have meet (a) (ha : a ∈ F) (b) (hb : b ∈ F) :
      ∃ L ⊆ A a ∩ A b, t ≤ L.card ∧ Same a b L :=
    ulam_short_orders_meet size F anti a b (A a) (A b)
      (by have := (cert a ha).1; omega) (by have := (cert b hb).1; omega)
      (cert a ha).2 (cert b hb).2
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
