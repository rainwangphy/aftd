import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_near_cylinder

Topic: combinatorics   Node: ae749488fc11

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. A stability estimate for large Ulam anticodes with no symmetry assumption. Derived from the iterative argument of ulam_common_order_core. The extra parameter u controls the radius on exactly t symbols.

Let t=n−d and w=t−h. Suppose h!≥D binom(n,h), u!≥E binom(n,u), and |F|D^r>n! and |F|w!E>n! binom((r−1)h,w). Then some set of t labels and some row a of F work for every row b. Off the remaining labels the Ulam distance from b to a is strictly below u.
-/

open UBound Finset

theorem ulam_near_cylinder {n d t h r D w u E : ℕ} (size : n = d+t)
    (F : Fam n) (ok : Anti F d) (cost : n.choose h * D ≤ h.factorial)
    (big : n.factorial < F.card * D^r)
    (width : w+h = t) (cost' : n.choose u * E ≤ u.factorial)
    (mass : n.factorial * ((r-1)*h).choose w < F.card * w.factorial * E) :
    ∃ W : Pool n, W.card = t ∧ ∃ a ∈ F, ∀ b ∈ F, UBound.dist a b W < u := by
  classical
  obtain ⟨S,sz,⟨z,zf,core⟩,_⟩ := ulam_common_order_core size F ok cost big
  have pick : ∀ q : Word n, ∃ V : Pool n, q ∈ F → V ⊆ S ∧ V.card = w ∧ Same z q V := by
    intro q
    by_cases qf : q ∈ F
    · obtain ⟨T,ts,l,agree⟩ := core q qf
      obtain ⟨V,vt,eq⟩ := Finset.exists_subset_card_eq (show w ≤ T.card by omega)
      exact ⟨V,fun _ => ⟨vt.trans ts,eq,agree.mono vt⟩⟩
    exact ⟨∅,fun hq => (qf hq).elim⟩
  choose tag cond using pick
  have inside (q : Word n) (qf : q ∈ F) : tag q ∈ S.powersetCard w :=
    mem_powersetCard.mpr ⟨(cond _ qf).1,(cond _ qf).2.1⟩
  have howmany : (S.powersetCard w).card ≤ ((r-1)*h).choose w := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ sz
  obtain ⟨V,vm,G,gf,gn,bd,eq⟩ :=
    UBound.pin F ⟨z,zf⟩ tag _ inside howmany
  have vw := (mem_powersetCard.mp vm).2
  have fixed : UGrow.Fixed G V := by
    have one (q : Word n) (qg : q ∈ G) : Same z q V := by
      rw [← eq q qg]
      exact (cond q (gf qg)).2.2
    exact fun a ag b bg => (one a ag).symm.trans (one b bg)
  have halt : ¬UGrow.Extension G V u E := by
    intro grow
    obtain ⟨H,_,_,U,_,uni,le⟩ := UGrow.step gn fixed grow
    rw [vw] at le
    apply mass.not_ge
    calc
      _ ≤ (((r-1)*h).choose w * G.card) * w.factorial * E :=
        Nat.mul_le_mul_right E (Nat.mul_le_mul_right _ bd)
      _ = G.card * w.factorial * E * ((r-1)*h).choose w := by ring
      _ ≤ n.factorial * ((r-1)*h).choose w :=
        Nat.mul_le_mul_right _ (le.trans (UGrow.cap H U uni))
  obtain ⟨a,ag⟩ := gn
  obtain ⟨W,vw',_,wt⟩ := exists_subsuperset_card_eq (subset_univ V)
    (show V.card ≤ t by omega) (by simp [size])
  refine ⟨W,wt,a,gf ag,?_⟩
  intro b bf
  obtain ⟨T,tv,large,same⟩ := UGrow.core_from size ok gf fixed ag cost' halt b bf
  have tw := tv.trans vw'
  have tb := card_le_card tw
  have up := dist_le (S := W) (U := W \ T) (same.mono (by simp))
  rw [card_sdiff_of_subset tw] at up
  omega
