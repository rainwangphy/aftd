import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_partial_spend_two_party_gap

Topic: social_choice   Node: 393006bb0b15

Provenance: original. Related work: IN-3380, experiment 91376. Two disjoint parties of weights 1 and 4 for the specific procedure behind ejr_ranking_sqrt_loss. With j seats, the next purchase needs total credit j+u(j), so sorting the two lists of purchase times T(j) and T(j)/4 gives precisely the displayed boundary comparisons for a seats versus b. This refutes exact proportionality of this particular procedure and bounds its error from below on the square-root scale.

Let c and l be natural numbers with c ≥ 1, and suppose either l = 2 and c = 1, or l ≥ 16 c². Define T(0) = 1 and T(j) = j + 1 + √((2j+1)/3) for every positive j. Call natural a,b valid if a+b=5l, either a=0 or 4 T(a−1) ≤ T(b), and either b=0 or T(b−1) ≤ 4 T(a). Valid pairs exist and every valid pair satisfies a+c ≤ l.
-/

namespace EJRParty

noncomputable section
private def clock (j : ℕ) : ℝ :=
  if j = 0 then 1 else j + 1 + Real.sqrt ((2*j+1)/3)

private lemma increasing : Monotone clock := by
  intro a b h
  by_cases za : a = 0
  · subst a
    rcases eq_or_ne b 0 with rfl|hb
    · exact le_rfl
    rw [clock,clock,if_neg hb,if_pos rfl]
    linarith [Nat.cast_nonneg (α:=ℝ) b,Real.sqrt_nonneg ((2*(b:ℝ)+1)/3)]
  have zb : b ≠ 0 := by omega
  rw [clock,clock,if_neg za,if_neg zb]
  have t : (a:ℝ) ≤ b := by exact_mod_cast h
  exact add_le_add (by linarith) (Real.sqrt_le_sqrt (by linarith))

private lemma merge (k : ℕ) :
    ∃ a b : ℕ, a+b=k ∧
      (a = 0 ∨ 4 * clock (a-1) ≤ clock b) ∧
      (b = 0 ∨ clock (b-1) ≤ 4 * clock a) := by
  induction k with
  | zero => exact ⟨0,0,rfl,Or.inl rfl,Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨a,b,e,ha,hb⟩ := ih
    rcases le_total (4 * clock a) (clock b) with p|p
    · refine ⟨a+1,b,by omega,Or.inr p,hb.imp_right (fun h => h.trans ?_)⟩
      gcongr
      exact increasing (Nat.le_succ _)
    exact ⟨a,b+1,by omega,ha.imp_right (fun h => h.trans (increasing (Nat.le_succ _))),Or.inr p⟩

private lemma gap (c l : ℕ) (cp : 1 ≤ c)
    (large : (l = 2 ∧ c = 1) ∨ 16*c^2 ≤ l) :
    clock (4*l+c-1) < 4 * clock (l-c) := by
  have cc := Nat.pow_le_pow_left cp 2
  have cs : c ≤ c^2 := by nlinarith
  have lt : c < l := by omega
  rw [clock,clock,if_neg (show 4*l+c-1 ≠ 0 by omega),if_neg (show l-c ≠ 0 by omega),
    Nat.cast_sub (by omega : 1 ≤ 4*l+c),Nat.cast_sub lt.le]
  push_cast
  rcases large with ⟨rfl,rfl⟩|large
  · norm_num
    rw [← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 17)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17/3)]
  have lo : 16*(c:ℝ)^2 ≤ l := by exact_mod_cast large
  have sc : (c:ℝ) ≤ c^2 := by exact_mod_cast cs
  have co : (1:ℝ) ≤ c := by exact_mod_cast cp
  let x := (2*((l:ℝ)-c)+1)/3
  let y := (2*(4*(l:ℝ)+c-1)+1)/3
  have xp : 0 ≤ x := by unfold x; linarith
  have yp : 0 ≤ y := by unfold y; linarith
  have sq : 3*(c:ℝ) ≤ Real.sqrt x := by
    nlinarith only [Real.sqrt_nonneg x,Real.sq_sqrt xp,show 9*(c:ℝ)^2 ≤ x by unfold x; linarith]
  have top : Real.sqrt y ≤ 2*Real.sqrt x + c := by
    nlinarith only [Real.sq_sqrt xp,Real.sq_sqrt yp,Real.sqrt_nonneg x,co,
      mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ c by linarith),
      show y ≤ 4*x + 13*(c:ℝ)^2 by unfold x y; linarith]
  linarith only [sq,top]

end
end EJRParty

theorem ejr_partial_spend_two_party_gap (c l : ℕ) (cp : 1 ≤ c)
    (large : (l = 2 ∧ c = 1) ∨ 16*c^2 ≤ l) :
    let T := fun j : ℕ => if j = 0 then (1:ℝ) else j + 1 + Real.sqrt ((2*j+1)/3)
    let valid := fun a b : ℕ => a+b=5*l ∧ (a = 0 ∨ 4*T (a-1) ≤ T b) ∧
      (b = 0 ∨ T (b-1) ≤ 4*T a)
    (∃ a b, valid a b) ∧ ∀ a b, valid a b → a+c ≤ l := by
  refine ⟨EJRParty.merge (5*l),?_⟩
  rintro a b ⟨sum,h,_⟩
  by_contra! big
  have pos : c ≤ c^2 := by nlinarith
  have le : c ≤ l := by omega
  have p := EJRParty.increasing (show l-c ≤ a-1 by omega)
  have q := EJRParty.increasing (show b ≤ 4*l+c-1 by omega)
  have k : 4*EJRParty.clock (a-1) ≤ EJRParty.clock b :=
    h.resolve_left (by omega)
  linarith only [p,q,k,EJRParty.gap c l cp large]
