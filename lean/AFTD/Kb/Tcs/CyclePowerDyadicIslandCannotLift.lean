import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicIslandLiftNoRightCover
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull

/-!
# cycle_power_dyadic_island_cannot_lift

Topic: combinatorics   Node: 7ca8b75defc9

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let g = 2^j. In a model of width 8g assume every class meeting the middle half has full outer quarters or is the island [0,g) ∪ [3g,5g) ∪ [7g,8g). Suppose the class rooted at p is the island. Suppose there is also a model of width 16g whose selected offsets at every root map to selected offsets in the first model by reduction modulo 8g. These hypotheses are contradictory. In particular a model having the stated shape dichotomy and an island cannot be the outer projection of a model of twice its width.
-/

theorem cycle_power_dyadic_island_cannot_lift (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (lift : ∀ (r : ℤ) (a : ℕ), a < 8*g → (x r a = true ∨ x r (a+8*g) = true) → y r a = true) : False := by
  have hg : 0 < g := by rw [he]; positivity
  have e2 : (2:ℕ)^(j+1)=2*g := by rw [he]; ring
  have e4 : (2:ℕ)^(j+2)=4*g := by rw [he]; ring
  have e8 : (2:ℕ)^(j+3)=8*g := by rw [he]; ring
  have ec : (2:ℤ)^j = (g:ℤ) := by rw [he]; push_cast; rfl
  have eD : (2:ℕ)^(j+4)=16*g := by rw [he]; ring
  obtain ⟨a,ha,u,v⟩ := hcover (2*g+1) (by omega) (by omega) (p+7*g-1)
  rw [show a+(2*g+1)=a+2*g+1 by omega] at v
  by_cases side : a < 7*g
  · exact cycle_power_dyadic_island_lift_no_right_cover j x htight hexact hcover y yt ye yc hF p hI
      g he lift a side u v
  let X := fun r b => x (2*p-r) (2^(j+4)-1-b)
  let Y := fun r b => y (2*p-r) (2^(j+3)-1-b)
  obtain ⟨xt',xe',xc'⟩ := rt1f_reflect (j+4) x (2*p) htight hexact hcover
  obtain ⟨yt',ye',yc'⟩ := rt1f_reflect (j+3) y (2*p) yt ye yc
  obtain ⟨F,I⟩ := rt1f_reflect_island j y (2*p) hF
  have L : ∀ (r : ℤ) (b : ℕ), b < 8*g → (X r b = true ∨ X r (b+8*g) = true) → Y r b = true := by
    intro r b hb h
    apply lift _ _ (by omega)
    unfold X at h
    rw [show 2^(j+4)-1-b=2^(j+3)-1-b+8*g by omega,
      show 2^(j+4)-1-(b+8*g)=2^(j+3)-1-b by omega] at h
    exact h.symm
  let b := 14*g-2-a
  have eb : b + a = 14*g-2 := by unfold b; omega
  have eq : 2*p-(p+7*g-1-b)=p+7*g-1-a := by omega
  apply cycle_power_dyadic_island_lift_no_right_cover j X xt' xe' xc' Y yt' ye' yc' F p
    (by unfold Y; rw [show 2*p-p=p by ring]; exact I p hI)
    g he L b (by omega)
  · unfold X
    rwa [eq,show 2^(j+4)-1-b=a+2*g+1 by omega]
  · unfold X
    rwa [eq,show 2^(j+4)-1-(b+2*g+1)=a by omega]
