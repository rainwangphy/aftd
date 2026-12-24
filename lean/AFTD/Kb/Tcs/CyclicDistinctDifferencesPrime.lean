import AFTD.Prelude

/-!
# cyclic_distinct_differences_prime

Topic: graphs   Node: 7add783f4319

Provenance: formalization of a published result. Source: For the cyclic labels in OP-297. A Complete Annotated Bibliography of Work Related to Sidon Sequences, §3.2, https://plouffe.fr/OEIS/citations/www.combinatorics.org_ds11.pdf . The row with multiplier one is written in the product of the additive group and the unit group of the prime field, then transported along a cyclic group isomorphism. The two-element field is allowed.

For every prime natural number p there is an injective map f from the units of ZMod p to ZMod (p * (p - 1)) such that for all units a,b,c,d of ZMod p, if a ≠ b and f(a) − f(b) = f(c) − f(d) then a = c and b = d.
-/

theorem cyclic_distinct_differences_prime (p : ℕ) [Fact p.Prime] :
    ∃ f : (ZMod p)ˣ ↪ ZMod (p * (p - 1)),
      ∀ a b c d : (ZMod p)ˣ, a ≠ b → f a - f b = f c - f d → a = c ∧ b = d := by
  have hp : p.Prime := Fact.out
  let A := ZMod p × Additive (ZMod p)ˣ
  have card : Nat.card A = p * (p - 1) := by
    simp only [A, Fintype.card_prod, Nat.card_eq_fintype_card, Fintype.card_additive,
      ZMod.card, ZMod.card_units]
  have cyc : IsAddCyclic A := by
    refine AddGroup.isAddCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_additive,
      ZMod.card, ZMod.card_units, Nat.coprime_self_sub_right hp.pos]
    exact Nat.coprime_one_right _
  rw [← card]
  let e := (zmodAddCyclicAddEquiv cyc).symm
  let j : (ZMod p)ˣ ↪ A :=
    ⟨fun x => (↑x, Additive.ofMul x), fun _ _ h => Units.ext (congrArg Prod.fst h)⟩
  refine ⟨j.trans e.toEquiv.toEmbedding, ?_⟩
  intro a b c d hab h
  change e (j a) - e (j b) = e (j c) - e (j d) at h
  rw [← map_sub e, ← map_sub e] at h
  have hpair := e.injective h
  have hD : (a : ZMod p) - b = (c : ZMod p) - d := congrArg Prod.fst hpair
  have hR : a / b = c / d := congrArg (fun z : A => z.2.toMul) hpair
  have hX : (a : ZMod p) * d = (c : ZMod p) * b :=
    congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) (div_eq_div_iff_mul_eq_mul.mp hR)
  have hn : (a : ZMod p) - b ≠ 0 := sub_ne_zero.mpr (fun h => hab (Units.ext h))
  have hbd : b = d := by
    apply Units.ext
    apply mul_left_cancel₀ hn
    calc
      _ = ((c : ZMod p) - d) * b := by rw [hD]
      _ = ((a : ZMod p) - b) * d := by rw [sub_mul, sub_mul, hX, mul_comm (d : ZMod p)]
  subst d
  exact ⟨Units.ext (sub_left_inj.mp hD), rfl⟩
