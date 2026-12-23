import AFTD.Prelude

/-!
# condorcet_clock_primitive_control

Topic: social_choice   Node: 0ec52e0ea052

Provenance: helper lemma. OP-4157, IN-2587. The independent-clock obstruction test for the fold approach to https://hexagonmath.org/pdf/2611.00898v1. The 28-component floor law mixture in experiment 74479 motivates producing stationary distributions with a prescribed first arrival time. See state/campaigns/condorcet_four_tools/floor_laws.md.

Let the increments of I and J be between the left and right rectangular sums for nondecreasing functions p and q, respectively. If the two integrands differ by at most M on the interval [x,y], then the difference of the two increments has absolute value at most (y−x)M.
-/

open Set
set_option maxHeartbeats 1300000
namespace ClockPrimitives
lemma side (x y M : ℝ) (xy : x ≤ y) (p q I J : ℝ → ℝ)
    (mon : MonotoneOn p (Icc x y))
    (up : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b → I b-I a ≤ (b-a)*p b)
    (lo : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b → (b-a)*q a ≤ J b-J a)
    (cmp : ∀ a ∈ Icc x y, p a-q a ≤ M) :
    (I y-I x)-(J y-J x) ≤ (y-x)*M := by
  by_contra! h
  let w := ((I y-I x)-(J y-J x)-(y-x)*M)/(p y-p x+1)
  have px := mon (left_mem_Icc.mpr xy) (right_mem_Icc.mpr xy) xy
  have den : 0 < p y-p x+1 := by linarith
  have wp : 0 < w := div_pos (sub_pos.mpr h) den
  have pieces (n : ℕ) : ∀ b ∈ Icc x y, b ≤ x+n*w →
      (I b-I x)-(J b-J x) ≤ (b-x)*M + w*(p b-p x) := by
    induction n with
    | zero =>
      intro b hb l
      rw [Nat.cast_zero,zero_mul,add_zero] at l
      rw [le_antisymm l hb.1]
      simp
    | succ n ih =>
      intro b hb l
      let a := max x (b-w)
      have ab : a ≤ b := max_le hb.1 (by linarith)
      have ha : a ∈ Icc x y := ⟨le_max_left _ _,ab.trans hb.2⟩
      have close : b-a ≤ w := by linarith [show b-w ≤ a from le_max_right _ _]
      have l' : a ≤ x+n*w := by
        push_cast at l
        have : 0 ≤ (n:ℝ)*w := by positivity
        exact max_le (by linarith) (by linarith)
      have d := mul_le_mul_of_nonneg_right close (sub_nonneg.mpr (mon ha hb ab))
      have e := mul_le_mul_of_nonneg_left (cmp a ha) (sub_nonneg.mpr ab)
      linarith only [ih a ha l',up a ha b hb ab,lo a ha b hb ab,d,e]
  obtain ⟨k,hk⟩ := exists_nat_gt ((y-x)/w)
  have last := pieces k y ⟨xy,le_rfl⟩ (by linarith [(div_lt_iff₀ wp).1 hk])
  have exactw : w*(p y-p x+1) = (I y-I x)-(J y-J x)-(y-x)*M :=
    div_mul_cancel₀ _ den.ne'
  linarith
end ClockPrimitives

theorem condorcet_clock_primitive_control (x y M : ℝ) (xy : x ≤ y) (p q I J : ℝ → ℝ)
    (pm : MonotoneOn p (Set.Icc x y)) (qm : MonotoneOn q (Set.Icc x y))
    (ip : ∀ a ∈ Set.Icc x y, ∀ b ∈ Set.Icc x y, a ≤ b →
      (b-a)*p a ≤ I b-I a ∧ I b-I a ≤ (b-a)*p b)
    (jq : ∀ a ∈ Set.Icc x y, ∀ b ∈ Set.Icc x y, a ≤ b →
      (b-a)*q a ≤ J b-J a ∧ J b-J a ≤ (b-a)*q b)
    (cmp : ∀ a ∈ Set.Icc x y, |p a-q a| ≤ M) :
    |(I y-I x)-(J y-J x)| ≤ (y-x)*M := by
  rw [abs_le]
  constructor
  · have l := ClockPrimitives.side x y M xy q p J I qm (fun a ha b hb ab => (jq a ha b hb ab).2)
      (fun a ha b hb ab => (ip a ha b hb ab).1) (fun a ha => by linarith [(abs_le.mp (cmp a ha)).1])
    linarith
  exact ClockPrimitives.side x y M xy p q I J pm (fun a ha b hb ab => (ip a ha b hb ab).2)
    (fun a ha b hb ab => (jq a ha b hb ab).1) (fun a ha => (abs_le.mp (cmp a ha)).2)
