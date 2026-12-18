import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingOmittedCodeBound
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# no_clash_teaching_edge_saturation

Topic: learning   Node: 7bebfb776ec3

Provenance: helper lemma. OP-3946, related to arXiv:2612.23478 Lemma 39 and the critical density bound of OP-3800

Let X be a finite type of cardinality n = 2p+1 with p natural, and H a binary concept class with n times 2^n at most (n+1) times H.ncard. If T is a no-clash teaching map of size at most p on H, then for any two words g,h differing precisely at x, the condition that the word belongs to H and does not mark x holds at exactly one of g and h.
-/

open Finset StablePuncture

theorem no_clash_teaching_edge_saturation
    {X : Type*} [Fintype X] (p : ℕ) (hn : Fintype.card X = 2 * p + 1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2 ^ Fintype.card X ≤ (Fintype.card X + 1) * H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ h ∈ H, (T h).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x)
    {g h : X → Bool} {x : X} (hx : g x ≠ h x) (he : ∀ y, y ≠ x → g y = h y) :
    (g ∈ H ∧ x ∉ T g) ↔ ¬ (h ∈ H ∧ x ∉ T h) := by
  classical
  let A := fun w : X → Bool => if w ∈ H then T w else univ
  let m := fun (w : X → Bool) i => if i ∈ A w then 1 else (0 : ℕ)
  have hm (w : X → Bool) (i : X) : m w i = 0 ↔ w ∈ H ∧ i ∉ T w := by
    by_cases hw : w ∈ H <;> simp [m,A,hw]
  have lower (w : X → Bool) (i : X) : 1 ≤ m w i + m (StablePuncture.flip i w) i := by
    by_contra! hlt
    obtain ⟨hw,hi⟩ := (hm w i).mp (by omega)
    obtain ⟨hv,hj⟩ := (hm (StablePuncture.flip i w) i).mp (by omega)
    have hn' : w ≠ StablePuncture.flip i w := by
      intro h
      have h' := congrFun h i
      rw [same] at h'
      revert h'; cases w i <;> decide
    obtain ⟨k,hk,hne⟩ := hc _ hw _ hv hn'
    by_cases e : k = i
    · subst k
      exact hk.elim hi hj
    exact hne (other e _).symm
  have bound (w : X → Bool) : ∑ i, m w i ≤
      (if w ∈ H then p else 0) + (if w ∈ Hᶜ then Fintype.card X else 0) := by
    by_cases hw : w ∈ H
    · simpa [m,A,hw] using ht w hw
    simp [m,A,hw]
  have card (K : Set (X → Bool)) [DecidablePred (fun w => w ∈ K)] :
      (univ.filter (fun w => w ∈ K)).card = K.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext; simp
  have upper := sum_le_sum (s:=univ) fun w _ => bound w
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    smul_eq_mul,smul_eq_mul,@card H _,@card Hᶜ _] at upper
  have size : H.ncard + Hᶜ.ncard = 2 ^ Fintype.card X := by
    rw [Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
  have total : (∑ w : X → Bool, ∑ _i : X, 1 : ℕ) =
      ∑ w : X → Bool, ∑ i : X, (m w i + m (StablePuncture.flip i w) i) := by
    apply le_antisymm (sum_le_sum fun w _ => sum_le_sum fun i _ => lower w i)
    simp only [sum_add_distrib, TeachingCode.twice_total, sum_const, card_univ,
      Fintype.card_fun,Fintype.card_bool,smul_eq_mul,mul_one]
    nlinarith [congrArg (fun v => Fintype.card X * v) size]
  have single := (sum_eq_sum_iff_of_le (fun w _ =>
    sum_le_sum (s:=univ) (fun i _ => lower w i))).mp total g (mem_univ g)
  have mark := (sum_eq_sum_iff_of_le (fun i _ => lower g i)).mp single x (mem_univ x)
  have hf : StablePuncture.flip x g = h := by
    funext y
    by_cases hy : y = x
    · subst y
      rw [same]
      revert hx; cases g x <;> cases h x <;> decide
    rw [other hy,he _ hy]
  rw [hf] at mark
  rw [← hm, ← hm]
  omega
