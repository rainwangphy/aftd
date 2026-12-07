import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056CarryCompressionPreservesSeparation

/-!
# op1056_mixed_radix_systematic_template

Topic: combinatorics   Node: d4b0708757be

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Agreement of the combined first check gives agreement of the low parity, and when all low digits coincide it also gives agreement of the high parity.

Split each information symbol into a low digit modulo p and a high digit of alphabet size b(i), where a(i) is at most p times b(i) and p is positive. Suppose low and high systematic checks separately have fewer than j agreements for every pair of different inputs when their first checks are the digit sums modulo p and H, respectively. Combining them gives the same separation with first check the original digit sum modulo pH, and each later check uses at most the product of the corresponding two capacities.
-/

private theorem layer_agreements {j s : ℕ} {a b : Fin j → ℕ}
    {x y : (i : Fin j) → Fin (a i)} {u v : (i : Fin j) → Fin (b i)}
    {g f : Fin s → Prop} [DecidablePred g] [DecidablePred f] {Q P : Prop} [Decidable Q] [Decidable P]
    (digits : ∀ i,x i=y i → u i=v i) (checks : ∀ k,g k → f k) (parity : Q → P)
    (h : (Finset.univ.filter (fun i => u i=v i)).card+(Finset.univ.filter f).card+(if P then 1 else 0) < j) :
    (Finset.univ.filter (fun i => x i=y i)).card+(Finset.univ.filter g).card+(if Q then 1 else 0) < j := by
  classical
  have l := Finset.card_le_card (Finset.monotone_filter_right (s:=Finset.univ) (fun i _ => digits i))
  have r := Finset.card_le_card (Finset.monotone_filter_right (s:=Finset.univ) (fun k _ => checks k))
  split_ifs at h ⊢ <;> first | omega | tauto

theorem op1056_mixed_radix_systematic_template (j s p H : ℕ) (hp : 0 < p)
    (a b : Fin j → ℕ) (fit : ∀ i,a i ≤ p*b i) (A B : Fin s → ℕ)
    (low : Fin s → (Fin j → Fin p) → ℕ) (high : Fin s → ((i : Fin j) → Fin (b i)) → ℕ)
    (ll : ∀ k x,low k x < A k) (hh : ∀ k x,high k x < B k)
    (ls : ∀ x y, x≠y →
      (Finset.univ.filter (fun i => x i=y i)).card+(Finset.univ.filter (fun k => low k x=low k y)).card+
      (if (∑ i,(x i).val)%p=(∑ i,(y i).val)%p then 1 else 0) < j)
    (hs : ∀ x y, x≠y →
      (Finset.univ.filter (fun i => x i=y i)).card+(Finset.univ.filter (fun k => high k x=high k y)).card+
      (if (∑ i,(x i).val)%H=(∑ i,(y i).val)%H then 1 else 0) < j) :
    ∃ f : Fin s → ((i : Fin j) → Fin (a i)) → ℕ,
      (∀ k x,f k x<A k*B k) ∧ ∀ x y,x≠y →
      (Finset.univ.filter (fun i => x i=y i)).card+(Finset.univ.filter (fun k => f k x=f k y)).card+
      (if (∑ i,(x i).val)%(p*H)=(∑ i,(y i).val)%(p*H) then 1 else 0) < j := by
  classical
  let W := (i : Fin j) → Fin (a i)
  let L (x : W) (i : Fin j) : Fin p := ⟨(x i).val%p,Nat.mod_lt _ hp⟩
  let U (x : W) (i : Fin j) : Fin (b i) := ⟨(x i).val/p,(Nat.div_lt_iff_lt_mul hp).mpr
    (by simpa [Nat.mul_comm p] using (x i).isLt.trans_le (fit i))⟩
  let f (k : Fin s) (x : W) := low k (L x)+A k*high k (U x)
  have dec (x : W) (i : Fin j) : (L x i).val+p*(U x i).val=(x i).val := Nat.mod_add_div _ _
  have sum (x : W) : (∑ i,(L x i).val)+p*(∑ i,(U x i).val)= ∑ i,(x i).val := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib,dec]
  have labels (x y : W) (k : Fin s) (h : f k x=f k y) :
      low k (L x)=low k (L y) ∧ high k (U x)=high k (U y) := by
    have e := congrArg (fun z : ℕ => z%(A k)) h
    have lowEq : low k (L x)=low k (L y) := by
      simpa [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ll k _)] using e
    refine ⟨lowEq,?_⟩
    change low k (L x)+A k*high k (U x)=low k (L y)+A k*high k (U y) at h
    rw [lowEq] at h
    exact Nat.eq_of_mul_eq_mul_left (by have := ll k (L x); omega) (Nat.add_left_cancel h)
  refine ⟨f,?_,?_⟩
  · intro k x
    have e := Nat.mul_le_mul_left (A k) (show high k (U x)+1 ≤ B k from hh k _)
    rw [Nat.mul_add,Nat.mul_one] at e
    have := ll k (L x); dsimp only [f]; omega
  · intro x y ne
    by_cases same : L x=L y
    · have ud : U x≠U y := by
        intro e; apply ne; funext i; apply Fin.ext
        have X := dec x i; rw [same,e] at X; exact X.symm.trans (dec y i)
      apply layer_agreements (u:=U x) (v:=U y) (f:=fun k => high k (U x)=high k (U y))
        (P:=(∑ i,(U x i).val)%H=(∑ i,(U y i).val)%H) _ _ _ (hs _ _ ud)
      · intro i e; apply Fin.ext; exact congrArg (fun z : Fin (a i) => z.val/p) e
      · exact fun k e => (labels x y k e).2
      · intro e
        change (∑ i,(x i).val) ≡ (∑ i,(y i).val) [MOD p*H] at e
        rw [←sum x,←sum y,same] at e
        exact Nat.ModEq.mul_left_cancel' (by omega : p≠0) (Nat.ModEq.add_left_cancel' _ e)
    · apply layer_agreements (u:=L x) (v:=L y) (f:=fun k => low k (L x)=low k (L y))
        (P:=(∑ i,(L x i).val)%p=(∑ i,(L y i).val)%p) _ _ _ (ls _ _ same)
      · intro i e; apply Fin.ext; exact congrArg (fun z : Fin (a i) => z.val%p) e
      · exact fun k e => (labels x y k e).1
      · intro e
        change (∑ i,(x i).val) ≡ (∑ i,(y i).val) [MOD p*H] at e
        have mod := Nat.ModEq.of_dvd (Nat.dvd_mul_right p H) e
        rw [←sum x,←sum y] at mod
        simpa [Nat.ModEq,Nat.add_mul_mod_self_left] using mod
