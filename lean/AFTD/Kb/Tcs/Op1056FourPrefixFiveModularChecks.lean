import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056ModularBadDifference
import AFTD.Kb.Tcs.Op1056ShortWordModularObstruction
import AFTD.Kb.Tcs.Op1056FiveCandidateArithmeticExclusion

/-!
# op1056_four_prefix_five_modular_checks

Topic: combinatorics   Node: 2c150f294df8

Provenance: helper lemma.

Except for the four binary factors, every ordered four-factor product whose final recursive inequality fails has a full-prefix systematic distance-three code using a sum check and one of five fixed modulus-and-weight choices: the maximum permitted modulus with weight 3, 4 or 5, or one less than that modulus with weight 4 or 5.
-/

theorem op1056_four_prefix_five_modular_checks :
  ∀ a b c d : ℕ, 2 ≤ a → a ≤ b → b ≤ c → c ≤ d →
    d < a + b + c - 2 → (a, b, c, d) ≠ (2, 2, 2, 2) →
    ∃ m k : ℕ, c ≤ m ∧ ((m = a + b + c + d - 3 ∧ (k = 3 ∨ k = 4 ∨ k = 5)) ∨ (m + 1 = a + b + c + d - 3 ∧ (k = 4 ∨ k = 5))) ∧ k < m ∧
      ∀ x y z x' y' z' : ℕ,
        x < a → y < b → z < c → x' < a → y' < b → z' < c →
        (x, y, z) ≠ (x', y', z') →
        2 < hammingDist (![x, y, z, (x+y+z) % d, (x+2*y+k*z) % m] : Fin 5 → ℕ)
          (![x', y', z', (x'+y'+z') % d, (x'+2*y'+k*z') % m] : Fin 5 → ℕ) := by
  classical
  intro a b c d ha hab hbc hcd hd ne
  let M := a+b+c+d-3
  have hm : (M:ℤ)=(a:ℤ)-1+(b-1)+(c-1)+d := by dsimp [M]; omega
  have HM : ((M-1:ℕ):ℤ)=(a:ℤ)-1+(b-1)+(c-1)+d-1 := by dsimp [M]; omega
  have H (m k : ℕ) (hM : m=M ∨ m+1=M) (hk : k=3 ∨ k=4 ∨ k=5)
      (hgood : ¬∃ w,op1056_modular_bad_difference ((a:ℤ)-1) ((b:ℤ)-1) ((c:ℤ)-1) d m k w) :
      ∀ x y z x' y' z' : ℕ,x < a → y < b → z < c → x'<a → y'<b → z'<c → (x,y,z)≠(x',y',z') →
        2 < hammingDist (![x,y,z,(x+y+z)%d,(x+2*y+k*z)%m] : Fin 5 → ℕ)
        (![x',y',z',(x'+y'+z')%d,(x'+2*y'+k*z')%m] : Fin 5 → ℕ) := by
    intro x y z x' y' z' hx hy hz hx' hy' hz' hne; by_contra! h
    exact hgood (op1056_short_word_modular_obstruction a b c d m k _ _ _ _ _ _ ha hab hbc hcd hd (by dsimp [M] at hM; omega)
      hk hx hy hz hx' hy' hz' hne h)
  have h6 : 5 < M := by dsimp [M]; by_contra! h; apply ne; simp only [Prod.mk.injEq]; omega
  by_cases small : M=6
  · have vals : a=2 ∧ b=2 ∧ c=2 ∧ d=3 := by dsimp [M] at small; omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := vals
    refine ⟨6,3,by decide,Or.inl ⟨rfl,Or.inl rfl⟩,by decide,H 6 3 (Or.inl rfl) (Or.inl rfl) ?_⟩
    rintro ⟨w,hw⟩; dsimp [op1056_modular_bad_difference] at hw; omega
  have ex : ¬ ((a:ℤ)-1=1 ∧ (b:ℤ)-1=1 ∧ (c:ℤ)-1=1 ∧ (d:ℤ)=2) := by
    intro h; apply ne; simp only [Prod.mk.injEq]; omega
  let good (m k : ℕ) := ¬∃ w,op1056_modular_bad_difference ((a:ℤ)-1) ((b:ℤ)-1) ((c:ℤ)-1) d m k w
  have choices : good M 3 ∨ good M 4 ∨ good M 5 ∨ good (M-1) 4 ∨ good (M-1) 5 := by
    by_contra! h
    obtain ⟨h0,h1,h2,h3,h4⟩ := h
    simp only [good,not_not] at h0 h1 h2 h3 h4
    obtain ⟨w0,h0⟩ := h0; obtain ⟨w1,h1⟩ := h1; obtain ⟨w2,h2⟩ := h2
    obtain ⟨w3,h3⟩ := h3; obtain ⟨w4,h4⟩ := h4
    rw [hm] at h0 h1 h2; rw [HM] at h3 h4
    exact op1056_five_candidate_arithmetic_exclusion _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) ex h0 h1 h2 h3 h4
  have hc : c ≤ M-1 := by dsimp [M]; omega
  rcases choices with h|h|h|h|h
  · exact ⟨M,3,by omega,Or.inl ⟨rfl,by omega⟩,by omega,H _ _ (by omega) (by omega) h⟩
  · exact ⟨M,4,by omega,Or.inl ⟨rfl,by omega⟩,by omega,H _ _ (by omega) (by omega) h⟩
  · exact ⟨M,5,by omega,Or.inl ⟨rfl,by omega⟩,by omega,H _ _ (by omega) (by omega) h⟩
  · exact ⟨M-1,4,by omega,Or.inr ⟨by change M-1+1=M; omega,by omega⟩,by omega,H _ _ (by omega) (by omega) h⟩
  · exact ⟨M-1,5,by omega,Or.inr ⟨by change M-1+1=M; omega,by omega⟩,by omega,H _ _ (by omega) (by omega) h⟩
