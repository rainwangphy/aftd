import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamCommonOrderCore

/-!
# ulam_local_second_hit

Topic: combinatorics   Node: e25d816f9c4f

Provenance: helper lemma. IN-3879, OP-4544. For ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6 Problem 2.

Use the second support maximization with a prescribed support A of size at most t+J. The condition t+J+1 ≤ 2^k suffices to force agreement on at least w letters of the stopped support S under the displayed cost and matching hypotheses.
-/

open Finset UBound USlice

theorem ulam_local_second_hit {n t w k j J : ℕ} (A S : Pool n) (G : Fam n) (a b : Word n)
    (ag : a ∈ G) (uni : UGrow.Fixed G S) (sz : S.card = w+j) (ac : A.card ≤ t+J)
    (wh : t = w+2*k) (kp : 1 ≤ k) (cost : 2592*(J+2*k) ≤ k*k) (cheap : t+J+1 ≤ 2^k)
    (stopped : ∀ R : Pool n, ∀ h : ℕ, 0 < h → 2592*R.card ≤ h*h →
      R.card+1 ≤ 2^h → ¬OnSet G S R j h)
    (hit : ∀ c ∈ G, ∃ L ⊆ A, t ≤ L.card+k ∧ Same b c L) :
    ∃ U ⊆ S, w ≤ U.card ∧ Same a b U := Classical.byContradiction fun miss =>
    let R := A \ S;
    let h := max k (#R - (J + k));
    have kh := le_max_left k (#R - (J + k));
    have rk := id (Decidable.byContradiction fun a => @USlice.secondhit._proof_1_1 n t w k j J A S a);
    have rn : #R ≤ t + J := (card_le_card sdiff_subset).trans ac;
    have scale :=
      have je := Decidable.byContradiction fun a => @USlice.secondhit._proof_1_2 n t w k j J A S cost a;
      have kb := Nat.le_of_mul_le_mul_right je kp;
      have diff := Nat.mul_le_mul_left (h - k) kb;
      have pos :=
        have part :=
          Eq.mpr (id (congrArg (fun _a => _a = h * k) (Eq.symm (add_mul (h - k) k k))))
            (Eq.mpr (id (congrArg (fun _a => _a * k = h * k) (Nat.sub_add_cancel kh))) (Eq.refl (h * k)));
        have this := Nat.mul_le_mul_left h kh;
        Decidable.byContradiction fun a =>
          @USlice.secondhit._proof_1_3 n t w k j J A S (Eq.mp (congrArg (fun _a => _a ≤ (h - k) * k) (mul_comm (h - k) 5184)) diff) part
            this a;
      have kk := Nat.mul_le_mul kh kh;
      Decidable.byContradiction fun a => @USlice.secondhit._proof_1_4 n t w k j J A S cost kh rk pos kk a;
    have low :=
      LE.le.trans (Nat.succ_le_succ rn)
        (LE.le.trans cheap (Nat.pow_le_pow_right (n := 2) (by decide) kh));
    stopped R h (Decidable.byContradiction fun a => @USlice.secondhit._proof_1_5 n t w k j J A S kp kh a) scale low
      (Exists.intro b fun q hq =>
        Exists.casesOn (hit q hq) fun L h_1 =>
          And.casesOn h_1 fun la right =>
            And.casesOn right fun large same =>
              have tr := card_sdiff_add_card_inter L S;
              have ts := card_sdiff_add_card_inter S L;
              have gap :=
                Decidable.byContradiction fun h =>
                  miss
                    (Exists.intro (L ∩ S)
                      ⟨inter_subset_right,
                        ⟨not_lt.mp h,
                          Same.trans (Same.mono (uni a ag q hq) inter_subset_right)
                            (Same.mono (Same.symm same) inter_subset_left)⟩⟩);
              have sl := sdiff_subset_sdiff la (Subset.refl S);
              have add := card_sdiff_add_card_inter A S;
              have sub :=
                card_le_card
                  (have this := inter_subset_inter la (Subset.refl S);
                  this);
              have bound :=
                id (id (Decidable.byContradiction fun a => @USlice.secondhit._proof_1_6 n t w k j J A S ac wh kp L large tr gap add sub a));
              Exists.intro (L \ S)
                ⟨sl,
                  ⟨bound,
                    ⟨disjoint_left.mpr fun x xs xt => (mem_sdiff.mp xt).right xs,
                      Exists.intro (S \ L)
                        ⟨sdiff_subset,
                          ⟨Decidable.byContradiction fun a =>
                              @USlice.secondhit._proof_1_7 n t w k j J A S sz wh kp L large tr
                                (Eq.mp (congrArg (fun _a => #(S \ L) + #_a = #S) (inter_comm S L)) ts) a,
                            Same.mono (Same.symm same) fun ⦃x⦄ hx =>
                              Or.casesOn (mem_union.mp hx)
                                (fun first =>
                                  Decidable.byContradiction fun xu =>
                                    (mem_sdiff.mp first).right (mem_sdiff.mpr ⟨(mem_sdiff.mp first).left, xu⟩))
                                fun last => (mem_sdiff.mp last).left⟩⟩⟩⟩⟩)
