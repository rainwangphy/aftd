import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicIslandShortPairOwner
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicIslandNinthVertex
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_island_lift_two_owners

Topic: combinatorics   Node: 7a587e37bb4b

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let g = 2^j. In a model of width 8g assume every class meeting the middle half has full outer quarters or is the island [0,g) ∪ [3g,5g) ∪ [7g,8g). Suppose the class rooted at p is the island. Suppose there is also a model of width 16g whose selected offsets at every root map to selected offsets in the first model by reduction modulo 8g. In the larger model the class at p+3g contains offsets 4g−1 and 12g−1, and the class at p+7g contains offsets 2g and 10g.
-/

theorem cycle_power_dyadic_island_lift_two_owners (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (y : ℤ → ℕ → Bool)
    (yt : ∀ p, cycle_power_dyadic_class_weight (j+3) (y p) =
      (Finset.range (2^(j+3))).sum (fun a => (y p a).toNat))
    (ye : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (yc : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → y p a = true →
      (∀ i < 2^(j+1), y p i = true ∧ y p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), y p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), y p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)))
    (g : ℕ) (he : g = 2^j)
    (lift : ∀ (r : ℤ) (a : ℕ), a < 8*g → (x r a = true ∨ x r (a+8*g) = true) → y r a = true) :
    x (p+3*g) (4*g-1) = true ∧ x (p+3*g) (12*g-1) = true ∧
    x (p+7*g) (2*g) = true ∧ x (p+7*g) (10*g) = true := by
  have hg : 0 < g := by rw [he]; positivity
  have e2 : (2:ℕ)^(j+1)=2*g := by rw [he]; ring
  have e4 : (2:ℕ)^(j+2)=4*g := by rw [he]; ring
  have e8 : (2:ℕ)^(j+3)=8*g := by rw [he]; ring
  have ec : (2:ℤ)^j = (g:ℤ) := by rw [he]; push_cast; rfl
  have eD : (2:ℕ)^(j+4)=16*g := by rw [he]; ring
  obtain ⟨a,ha,u,v⟩ := hcover (12*g-1) (by omega) (by omega) (p+3*g)
  have h := lift _ a (by omega) (Or.inl u)
  have k := lift (p+3*g-a) (a+4*g-1) (by omega) (Or.inr (by
    rwa [show a+4*g-1+8*g=a+(12*g-1) by omega]))
  have az := cycle_power_dyadic_island_short_pair_owner j y yt ye yc hF p hI g he a (by omega) h k
  subst a
  simp only [Nat.cast_zero,sub_zero,zero_add] at v
  have v' := (cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega)
    (by omega) _ (htight (p+3*g)) (4*g-1) (by omega)).1
    (by change _ < 2^(j+2); omega) (by rwa [show 4*g-1+2^(j+4)-2^(j+3)=12*g-1 by omega])
  refine ⟨v',v,?_⟩
  obtain ⟨b,hb,w,z⟩ := hcover (10*g) (by omega) (by omega) (p+7*g)
  have hb' : b < 4*g := by
    by_contra! ge
    have c := lift _ b (by omega) (Or.inl w)
    have d := (cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega)
      (by omega) _ (yt (p+7*g-b)) (b-4*g) (by omega)).1
      (by change _ < 2^(j+1); omega)
      (by rwa [show b-4*g+2^(j+3)-2^(j+2)=b by omega])
    have i3 : y p (3*g) = true := by
      rw [hI _ (by omega),← he]
      simp [show 3*g<5*g by omega]
    have i7 : y p (7*g) = true := by rw [hI _ (by omega),← he]; simp
    have := rt1h_own (j+3) y ye (j+2) (by omega) (p+7*g-b) p (b-4*g) b (3*g) (7*g)
      (by omega) (by omega) (by omega) (by omega) (by omega) d c i3 i7
    omega
  have h9 : y (p+9*g-((b+2*g:ℕ):ℤ)) (b+2*g) = true := by
    rw [show p+9*(g:ℤ)-((b+2*g:ℕ):ℤ)=p+7*g-b by omega]
    exact lift _ _ (by omega) (Or.inr (by rwa [show b+2*g+8*g=b+10*g by omega]))
  have := cycle_power_dyadic_island_ninth_vertex j y yt ye yc hF p hI g he (b+2*g) (by omega) (by omega) h9
  rw [show b=0 by omega] at z
  simp only [Nat.cast_zero,sub_zero,zero_add] at z
  refine ⟨?_,z⟩
  exact (cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega)
    (by omega) _ (htight (p+7*g)) (2*g) (by omega)).1
    (by change _ < 2^(j+2); omega) (by rwa [show 2*g+2^(j+4)-2^(j+3)=10*g by omega])
