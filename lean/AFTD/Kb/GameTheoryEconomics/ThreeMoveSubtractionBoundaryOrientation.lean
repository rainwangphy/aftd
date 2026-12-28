import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionPhaseSuccessor
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# three_move_subtraction_boundary_orientation

Topic: combinatorial_games   Node: be11a62ec801

Provenance: helper lemma. OP-4360 using the orientation and reverse recurrence from arXiv:2612.36820, Sections 5–7

Let p be a period of the outcomes from μ onwards. Suppose two high runs one period apart start at a+x+y and a+x+y+p with a+1 ≥ μ. If their first Grundy values disagree, then a+1=μ, a+p is losing, a and a+x have values 3 and 2, and a+x-y is losing.
-/

namespace TriGame

variable {x y z : ℕ} {f : ℤ → ℕ}

private def rbit (f : ℤ → ℕ) (a : ℤ) : ℤ := if f a = 0 then 1 else 0

private def rweight (f : ℤ → ℕ) (a b c : ℤ) : ℤ :=
  rbit f a + rbit f b + rbit f c - rbit f a * rbit f b -
    rbit f a * rbit f c - rbit f b * rbit f c

private theorem rweight_info (f : ℤ → ℕ) (a b c : ℤ) :
    0 ≤ rweight f a b c ∧ rweight f a b c ≤ 1 ∧
    (rweight f a b c = 0 ↔ (f a = 0 ∧ f b = 0 ∧ f c = 0) ∨
      (f a ≠ 0 ∧ f b ≠ 0 ∧ f c ≠ 0)) := by
  by_cases ha : f a = 0 <;> by_cases hb : f b = 0 <;> by_cases hc : f c = 0 <;>
    norm_num [rweight, rbit, ha, hb, hc]

private theorem rshift {p : ℕ} (m : ℤ) (g : ℤ → ℤ)
    (hg : ∀ a : ℤ, m ≤ a → g (a+p) = g a) (k : ℕ) :
    (∑ i ∈ Finset.range p, g (m+i)) = ∑ i ∈ Finset.range p, g (m+i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    let q : ℕ → ℤ := fun i => g (m+i+k)
    have hq : q p = q 0 := by
      dsimp [q]
      rw [show m + (p : ℤ) + k = m + (0 : ℕ) + k + p by omega]
      exact hg _ (by omega)
    have e := (Finset.sum_range_succ q p).symm.trans (Finset.sum_range_succ' q p)
    rw [hq] at e
    refine (add_right_cancel e).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    dsimp [q]
    congr 1
    omega

theorem reverse (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z)
    (rule : ∀ n : ℤ, 0 ≤ n → (f n = 0 ↔ f (n-x) ≠ 0 ∧ f (n-y) ≠ 0 ∧ f (n-z) ≠ 0))
    {μ p : ℕ} (hp : 0 < p) (per : ∀ n : ℤ, μ ≤ n → (f (n+p) = 0 ↔ f n = 0)) :
    ∀ n : ℤ, μ ≤ n → f n ≠ 0 → f (n+x) = 0 ∨ f (n+y) = 0 ∨ f (n+z) = 0 := by
  have step (u : ℤ) (hu : 0 ≤ u) (h : f u = 0) :
      f (u+x) ≠ 0 ∧ f (u+y) ≠ 0 ∧ f (u+z) ≠ 0 := by
    refine ⟨fun h' => ((rule (u+x) (by omega)).mp h').1 ?_,
      fun h' => ((rule (u+y) (by omega)).mp h').2.1 ?_,
      fun h' => ((rule (u+z) (by omega)).mp h').2.2 ?_⟩ <;>
      simpa only [add_sub_cancel_right] using h
  have triple (u : ℤ) (hu : (z : ℤ) ≤ u)
      (h : f (u-x) = 0 ∧ f (u-y) = 0 ∧ f (u-z) = 0) :
      f (u+x) = 0 ∧ f (u+y) = 0 ∧ f (u+z) = 0 := by
    have a := step (u-x) (by omega) h.1
    have b := step (u-y) (by omega) h.2.1
    have c := step (u-z) (by omega) h.2.2
    have swap (s t : ℕ) : u + s - t = u - t + s := by omega
    refine ⟨(rule (u+x) (by omega)).mpr ?_, (rule (u+y) (by omega)).mpr ?_,
      (rule (u+z) (by omega)).mpr ?_⟩ <;> simp only [swap]
    · exact ⟨a.1, b.1, c.1⟩
    · exact ⟨a.2.1, b.2.1, c.2.1⟩
    · exact ⟨a.2.2, b.2.2, c.2.2⟩
  have mono (u : ℤ) (hu : (z : ℤ) ≤ u) :
      rweight f (u+x) (u+y) (u+z) ≤ rweight f (u-x) (u-y) (u-z) := by
    obtain ⟨hn, _, hin⟩ := rweight_info f (u-x) (u-y) (u-z)
    obtain ⟨_, hb, hout⟩ := rweight_info f (u+x) (u+y) (u+z)
    by_cases h0 : rweight f (u-x) (u-y) (u-z) = 0
    · rw [h0]
      apply le_of_eq
      apply hout.mpr
      rcases hin.mp h0 with hall | hnone
      · exact Or.inl (triple u hu hall)
      · exact Or.inr (step u (by omega) ((rule u (by omega)).mpr hnone))
    · omega
  intro n hn hnw
  have liftZero (a : ℤ) (ha : μ ≤ a) (k : ℕ) :
      f (a + ↑(k*p)) = 0 ↔ f a = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_add, ← add_assoc]
      exact (per _ (by omega)).trans ih
  let m : ℤ := n + ↑(z*p)
  have hm : (μ : ℤ) + z ≤ m := by
    have hz : z ≤ z*p := Nat.le_mul_of_pos_right _ hp
    dsimp [m]
    omega
  have bitper (u : ℤ) (hu : μ ≤ u) : rbit f (u+p) = rbit f u := by
    simp only [rbit, per u hu]
  have single (s : ℕ) (hs : s ≤ z) :
      (∑ i ∈ Finset.range p, rbit f (m+i-s)) =
        ∑ i ∈ Finset.range p, rbit f (m+i+s) := by
    refine (rshift (p := p) m (fun u => rbit f (u-s)) ?_ (s+s)).trans ?_
    · intro u hu
      rw [show u + p - s = u - s + p by omega]
      exact bitper _ (by omega)
    · apply Finset.sum_congr rfl
      intro i _
      rw [show m + i + ↑(s+s) - s = m + i + s by omega]
  have pair (s t : ℕ) (hs : s ≤ z) (ht : t ≤ z) :
      (∑ i ∈ Finset.range p, rbit f (m+i-s) * rbit f (m+i-t)) =
        ∑ i ∈ Finset.range p, rbit f (m+i+s) * rbit f (m+i+t) := by
    refine (rshift (p := p) m (fun u => rbit f (u-s) * rbit f (u-t)) ?_ (s+t)).trans ?_
    · intro u hu
      rw [show u + p - s = u - s + p by omega, show u + p - t = u - t + p by omega,
        bitper (u-s) (by omega), bitper (u-t) (by omega)]
    · apply Finset.sum_congr rfl
      intro i _
      rw [show m + i + ↑(s+t) - s = m + i + t by omega,
        show m + i + ↑(s+t) - t = m + i + s by omega, mul_comm]
  have hxz : x ≤ z := by omega
  have eq : (∑ i ∈ Finset.range p, rweight f (m+i+x) (m+i+y) (m+i+z)) =
             ∑ i ∈ Finset.range p, rweight f (m+i-x) (m+i-y) (m+i-z) := by
    simp only [rweight, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [single x hxz, single y hyz.le, single z le_rfl, pair x y hxz hyz.le,
      pair x z hxz le_rfl, pair y z hyz.le le_rfl]
  have eq0 := (Finset.sum_eq_sum_iff_of_le
      (s := Finset.range p)
      (f := fun i => rweight f (m+i+x) (m+i+y) (m+i+z))
      (g := fun i => rweight f (m+i-x) (m+i-y) (m+i-z))
      (fun i _ => mono (m+i) (by omega))).mp eq 0 (Finset.mem_range.mpr hp)
  simp only [Nat.cast_zero, add_zero] at eq0
  by_contra! h
  have move (s : ℕ) (h : f (n+s) ≠ 0) : f (m+s) ≠ 0 := by
    rw [show m + s = n + s + ↑(z*p) by dsimp [m]; omega]
    exact mt (liftZero (n+s) (by omega) z).mp h
  have out := (rweight_info f (m+x) (m+y) (m+z)).2.2.mpr
    (Or.inr ⟨move x h.1, move y h.2.1, move z h.2.2⟩)
  rw [eq0] at out
  rcases (rweight_info f (m-x) (m-y) (m-z)).2.2.mp out with hall | hnone
  · exact move x h.1 (triple m (by omega) hall).1
  · exact hnw ((liftZero n hn z).mp ((rule m (by omega)).mpr hnone))

end TriGame


namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R
lemma start3 {r : ℤ} (h : f r = 3) (q : f (r-x) = 1) :
    f (r-y) = 2 ∧ f (r-y-x) = 3 ∧ f (r-y-y) = 0 := by
  have a := R.high r (.inr h)
  have b := a.2.2.2 h
  have c := (three_move_subtraction_phase_successor R r).2 h
  have m : f (r-y) = 2 := by omega
  have t := R.longY r (.inr h) (.inl m)
  exact ⟨m,t.2.2.1.trans h,t.2.2.2.1⟩

lemma orient {r : ℤ} (h : f r = 2) (m : f (r-y) ≠ 0)
    (b : f (r-y-x) ≠ 0) (u : 0 ≤ r-y)
    (w : f (r-y-x+x) = 0 ∨ f (r-y-x+y) = 0 ∨ f (r-y-x+z) = 0) : False := by
  have a := R.avoid r (R.nn (by omega))
  have c := R.bound (r-y) u
  have p := R.pair (r-y)
  have d : f (r-y) = 3 := by omega
  have l := R.longY r (.inl h) (.inr d)
  have e := ((three_move_subtraction_phase_successor R _).2 d l.2.2.2.1).1
  have v := R.pair (r-y+z)
  rw [show r-(y:ℤ)+z-x = r-y-x+z by omega] at v
  rw [sub_add_cancel,show r-(y:ℤ)-x+y = r-x by omega] at w
  omega

end TriGame.Rules

open TriGame TriGame.Rules in
theorem three_move_subtraction_boundary_orientation {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
    {p μ : ℕ} (hp : 0 < p)
    (per : ∀ i : ℤ, μ ≤ i → (f (i+p) = 0 ↔ f i = 0))
    (a : ℤ) (u : (μ:ℤ) ≤ a+1)
    (h : f (a+x+y) = 2 ∨ f (a+x+y) = 3)
    (g : f (a+x+y+p) = 2 ∨ f (a+x+y+p) = 3)
    (q : f (a+x+y-x) = 1) (q' : f (a+x+y+p-x) = 1)
    (ne : f (a+x+y+p) ≠ f (a+x+y)) :
    a+1 = μ ∧ f (a+p) = 0 ∧ f a = 3 ∧ f (a+x) = 2 ∧ f (a+x-y) = 0 := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  have rev := TriGame.reverse hx hxy hyz R.zero hp per
  have pm := per (a+x) (by omega)
  have sh : a+(x:ℤ)+y+p-y = a+x+p := by omega
  have sh' : a+(x:ℤ)+y+p-y-x = a+p := by omega
  have a3 : f (a+x+y) = 3 := by
    by_contra hn
    have j := R.start3 (show f (a+x+y+p) = 3 by omega) q'
    rw [sh',sh] at j
    have w := rev (a+p) (by omega) (by omega)
    rw [show a+(p:ℤ)+x = a+x+p by omega, show a+(p:ℤ)+y = a+y+p by omega,
      show a+(p:ℤ)+z = a+z+p by omega,pm,per (a+y) (by omega),per (a+z) (by omega)] at w
    have a0 : f a ≠ 0 := by
      intro l
      have ha : 0 ≤ a := R.nn (by omega)
      have w1 := (R.avoid (a+x) (by omega)).1
      have w2 := (R.avoid (a+y) (by omega)).2.1
      have w3 := (R.avoid (a+z) (by omega)).2.2
      simp only [add_sub_cancel_right] at w1 w2 w3
      omega
    apply R.orient (show f (a+x+y) = 2 by omega)
    all_goals simp only [add_sub_cancel_right]; omega
  have j := R.start3 a3 q
  simp only [add_sub_cancel_right] at j
  have az : f (a+p) = 0 := by
    by_contra hn
    have w := rev (a+p) (by omega) hn
    apply R.orient (show f (a+x+y+p) = 2 by omega)
    all_goals simp only [sh,show a+(x:ℤ)+p-x = a+p by omega]; omega
  have al : a+1 = μ := by
    by_contra! l
    have := (per a (by omega)).mp az
    omega
  exact ⟨al,az,j.2.1,j.1,j.2.2⟩
