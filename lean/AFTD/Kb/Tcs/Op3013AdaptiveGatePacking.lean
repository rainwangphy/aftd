import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013AdaptivePulseBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op_3013_adaptive_gate_packing

Topic: automata   Node: 66e801581ae5

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. IN-3219, adaptive.md. Single-site shared waits toward op_3013_late_marker_cover. Experiments 86878 and 86923.

Fix any family of stationary finite-state gates with given launches, initial states and a common uniform mark alphabet. Take J separated levels on an upper range of size 4Z. Level parameters satisfy the explicit spacing and size inequalities in GateWidth.Orbit.Level. At a level choose a uniform rate-pair index and switch at a uniform site from Z to 2Z−1. Observe 4E independent letters from each launch with pulse rates a/E before and b/E after the switch. Count a gate if its first release is later than E/2 and by 4E and its state count c satisfies cb≤8QE. If the expected count is at least E/8 at every level then 168 times the family size is at least J times 4Z. This is an obstruction for one stationary gate per device, not a lower bound for unrestricted factors.
-/

namespace GateWidth.Orbit

/-- For a fixed register size, at most one of the separated post-switch
rates lies between the coupling bound and the largest eligible size. -/
lemma exceptional_rate_count {G : ℕ} (C Q E c : ℕ) (b : Fin G → ℕ)
    (sep : ∀ i j, i < j → 1000*C^2*Q*(b i)^2 < b j) :
    (Finset.univ.filter fun i => E < 100*C^2*(b i)^2*c ∧ c*b i ≤ 8*Q*E).card ≤ 1 := by
  have ratePair (i j : Fin G) (ij : i < j) (lo : E < 100*C^2*(b i)^2*c)
      (hi : c*b j ≤ 8*Q*E) : False := by
    have cp : 0 < c := by
      by_contra! h
      have hz : c = 0 := by omega
      simp [hz] at lo
    have bad : c*b j ≤ c*(1000*C^2*Q*(b i)^2) := by
      calc
        c*b j ≤ 8*Q*E := hi
        _ ≤ 8*Q*(100*C^2*(b i)^2*c) := Nat.mul_le_mul_left _ lo.le
        _ = c*(800*C^2*Q*(b i)^2) := by ring
        _ ≤ c*(1000*C^2*Q*(b i)^2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (by decide : (800 : ℕ) ≤ 1000))))
    exact (Nat.mul_lt_mul_of_pos_left (sep i j ij) cp).not_ge bad
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have a := (Finset.mem_filter.mp hi).2
  have b' := (Finset.mem_filter.mp hj).2
  rcases lt_trichotomy i j with h | h | h
  · exact (ratePair i j h a.1 b'.2).elim
  · exact h
  · exact (ratePair j i h b'.1 a.2).elim

/-- Summing the per-level capture bounds for a family of waiting gates
gives a lower bound on the number of devices needed to cover every level. -/
lemma rate_budget (J M : ℕ) {ι : Type} [Fintype ι]
    (C G : Fin J → ℕ) (success refMass : ι → Fin J → ℝ)
    (pre post exc : (x : ι) → (i : Fin J) → Fin (G i) → ℝ)
    (cp : ∀ i, 0 < C i) (gs : ∀ i, G i = (C i)^2)
    (cost : (∑ i, 1/(C i : ℝ)) ≤ 1)
    (refSum : ∀ x, (∑ i, refMass x i) ≤ 1)
    (preSum : ∀ x i, (∑ s, pre x i s) ≤ 1)
    (postSum : ∀ x i, (∑ s, post x i s) ≤ 1)
    (excSum : ∀ x i, (∑ s, exc x i s) ≤ 1)
    (capture : ∀ x i, (M : ℝ) * success x i ≤ (C i : ℝ) *
      ((2 : ℝ)/(C i : ℝ)^2 + (∑ s, (pre x i s + post x i s + exc x i s)) /
        (G i : ℝ) + 16 * refMass x i / (C i : ℝ)))
    (cover : ∀ i, 1/8 ≤ ∑ x, success x i) :
    J*M ≤ 168 * Fintype.card ι := by
  have point (x : ι) (i : Fin J) :
      (M : ℝ) * success x i ≤ 5 * (1/(C i : ℝ)) + 16 * refMass x i := by
    have ci : 0 < (C i : ℝ) := by exact_mod_cast cp i
    have gi : (G i : ℝ) = (C i : ℝ)^2 := by exact_mod_cast gs i
    have three : (∑ s, (pre x i s + post x i s + exc x i s)) ≤ 3 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith only [preSum x i, postSum x i, excSum x i]
    have cap := capture x i
    rw [gi] at cap
    calc
      (M : ℝ) * success x i ≤ (C i : ℝ) * (2/(C i : ℝ)^2 +
        (∑ s, (pre x i s + post x i s + exc x i s)) / (C i : ℝ)^2 +
        16 * refMass x i / (C i : ℝ)) := cap
      _ ≤ (C i : ℝ) * (2/(C i : ℝ)^2 + 3/(C i : ℝ)^2 +
            16 * refMass x i / (C i : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add le_rfl (div_le_div_of_nonneg_right three (sq_nonneg _))) le_rfl) ci.le
      _ = 5 * (1/(C i : ℝ)) + 16 * refMass x i := by field_simp; ring
  have device (x : ι) : (∑ i, (M : ℝ) * success x i) ≤ 21 := by
    calc
      (∑ i, (M : ℝ) * success x i) ≤
          ∑ i, (5 * (1/(C i : ℝ)) + 16 * refMass x i) :=
        Finset.sum_le_sum (fun i _ => point x i)
      _ ≤ 21 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith only [cost, refSum x]
  have total : (J : ℝ) * ((M : ℝ) * (1/8)) ≤ (Fintype.card ι : ℝ) * 21 := by
    calc
      (J : ℝ) * ((M : ℝ) * (1/8)) = ∑ _i : Fin J, (M : ℝ) * (1/8) := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin J, ∑ x, (M : ℝ) * success x i := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (cover i) (Nat.cast_nonneg _)
      _ = ∑ x, ∑ i, (M : ℝ) * success x i := Finset.sum_comm
      _ ≤ ∑ _x : ι, (21 : ℝ) := Finset.sum_le_sum (fun x _ => device x)
      _ = (Fintype.card ι : ℝ) * 21 := by simp [nsmul_eq_mul]
  have out : (J : ℝ) * M ≤ 168 * (Fintype.card ι : ℝ) := by linarith only [total]
  exact_mod_cast out

end GateWidth.Orbit
namespace GateWidth.Orbit
noncomputable section

def avg {α : Type} [Fintype α] : List ℝ → (List (Option α) → ℝ) → ℝ
  | [], f => f []
  | p::t, f => (1-p)*avg t (fun w => f (none::w)) +
      p*draw (fun a => avg t (fun w => f (some a::w)))

def cnt {α : Type} : List (Option α) → ℕ
  | [] => 0
  | none::w => cnt w
  | some _::w => cnt w + 1

variable {α : Type} [Fintype α] [Nonempty α]

lemma draw_const (b : ℝ) : draw (α:=α) (fun _ => b) = b :=
  le_antisymm (drawLE (fun _ => le_rfl)) (drawGE (fun _ => le_rfl))

lemma avg_const (t : List ℝ) (b : ℝ) : avg (α:=α) t (fun _ => b) = b := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    simp only [avg, ih, draw_const]
    ring

omit [Nonempty α] in
lemma avg_add (t : List ℝ) (f g : List (Option α) → ℝ) :
    avg t (fun w => f w + g w) = avg t f + avg t g := by
  induction t generalizing f g with
  | nil => rfl
  | cons p t ih =>
    have step (a : Option α) :
        avg t (fun w => f (a::w) + g (a::w)) =
          avg t (fun w => f (a::w)) + avg t (fun w => g (a::w)) :=
      ih (fun w => f (a::w)) (fun w => g (a::w))
    simp only [avg, step, draw, Finset.sum_add_distrib, add_div]
    ring

omit [Nonempty α] in
lemma avg_scale (t : List ℝ) (b : ℝ) (f : List (Option α) → ℝ) :
    avg t (fun w => b * f w) = b * avg t f := by
  induction t generalizing f with
  | nil => rfl
  | cons p t ih =>
    have step (a : Option α) :
        avg t (fun w => b * f (a::w)) = b * avg t (fun w => f (a::w)) :=
      ih (fun w => f (a::w))
    simp only [avg, step, draw, ← Finset.mul_sum]
    ring

lemma avg_le {t : List ℝ} (ok : ∀ p ∈ t, 0 ≤ p ∧ p ≤ 1)
    {f g : List (Option α) → ℝ} (h : ∀ w, w.length=t.length → f w ≤ g w) :
    avg t f ≤ avg t g := by
  induction t generalizing f g with
  | nil => exact h [] rfl
  | cons p t ih =>
    obtain ⟨lo,hi⟩ := ok p (by simp)
    have tail : ∀ z ∈ t, 0 ≤ z ∧ z ≤ 1 :=
      fun z hz => ok z (List.mem_cons_of_mem _ hz)
    have step (a : Option α) :
        avg t (fun w => f (a::w)) ≤ avg t (fun w => g (a::w)) := by
      apply ih tail
      intro w hw
      exact h (a::w) (by simp [hw])
    simp only [avg]
    refine add_le_add (mul_le_mul_of_nonneg_left (step none) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left ?_ lo)
    unfold draw
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => step (some a)))
      (by positivity)

end
end GateWidth.Orbit
namespace GateWidth.Orbit
noncomputable section

variable {α : Type} [Fintype α] [Nonempty α]

lemma cnt_mean (t : List ℝ) (k : ℕ) :
    avg (α := α) t (fun w => (cnt (w.take k) : ℝ)) = (t.take k).sum := by
  induction t generalizing k with
  | nil => simp [avg, cnt]
  | cons p t ih =>
    cases k with
    | zero => simp [cnt, avg_const]
    | succ k =>
      simp only [avg, List.take_succ_cons, List.sum_cons, cnt, Nat.cast_succ,
        draw_const, avg_add, avg_const, ih]
      ring

lemma cnt_center_shift (t : List ℝ) (k : ℕ) (z : ℝ) :
    avg (α := α) t (fun w => ((cnt (w.take k) : ℝ) - (t.take k).sum + z)^2) =
      avg (α := α) t (fun w => ((cnt (w.take k) : ℝ) - (t.take k).sum)^2) + z^2 := by
  let X := fun w : List (Option α) => (cnt (w.take k) : ℝ) - (t.take k).sum
  have centered : avg t X = 0 := by
    simp only [X, sub_eq_add_neg]
    rw [avg_add, avg_const, cnt_mean]
    ring
  change avg t (fun w => (X w + z)^2) = avg t (fun w => (X w)^2) + z^2
  have expand : (fun w => (X w + z)^2) =
      (fun w => (X w)^2 + (2*z)*X w + z^2) := by
    funext w
    ring
  rw [expand, avg_add, avg_add, avg_scale, avg_const, centered]
  ring

lemma variance {t : List ℝ} (ok : ∀ p ∈ t, 0 ≤ p ∧ p ≤ 1) (k : ℕ) :
    avg (α := α) t (fun w => ((cnt (w.take k) : ℝ) - (t.take k).sum)^2) ≤
      (t.take k).sum := by
  induction t generalizing k with
  | nil => simp [avg, cnt]
  | cons p t ih =>
    cases k with
    | zero => simp [cnt, avg_const]
    | succ k =>
      have prev := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)) k
      have blank : (fun w : List (Option α) =>
          ((cnt (w.take k) : ℝ) - (p + (t.take k).sum))^2) =
          (fun w => ((cnt (w.take k) : ℝ) - (t.take k).sum + (-p))^2) := by
        funext w
        ring
      have pulse : (fun w : List (Option α) =>
          ((cnt (w.take k) : ℝ) + 1 - (p + (t.take k).sum))^2) =
          (fun w => ((cnt (w.take k) : ℝ) - (t.take k).sum + (1-p))^2) := by
        funext w
        ring
      simp only [avg, List.take_succ_cons, List.sum_cons, cnt, Nat.cast_succ,
        draw_const]
      rw [blank, pulse, cnt_center_shift, cnt_center_shift]
      linarith only [prev, sq_nonneg p]

end
end GateWidth.Orbit
namespace GateWidth.Orbit
noncomputable section
open Finset
set_option maxHeartbeats 1400000
variable {α σ : Type}

lemma cnt_take (w : List (Option α)) (k : ℕ) : cnt (w.take k) ≤ cnt w := by
  induction w generalizing k with
  | nil => simp
  | cons a w ih =>
    cases k with
    | zero => simp [cnt]
    | succ k =>
      cases a <;> simp [cnt,ih k]

namespace Clock
variable (g : Clock σ α)

/-- None if the word ends before the gate stops. The pair gives the number
of steps and the number of pulses through the stopping transition. -/
def report (x : σ) (w : List (Option α)) : Option (ℕ × ℕ) :=
  if g.stop x then some (0,0) else
    match w with
    | [] => none
    | none::t => (report (g.blank x) t).map fun p => (p.1+1,p.2)
    | some a::t => (report (g.pulse x a) t).map fun p => (p.1+1,p.2+1)
termination_by structural w

def credit (r : ℕ → ℝ) (n : ℕ) (x : σ) (w : List (Option α)) : ℝ :=
  match g.report x w with
  | none => 0
  | some p => if p.2 ≤ n then r (n-p.2) else 0

lemma count {x : σ} {w : List (Option α)} {i k : ℕ} (hit : g.report x w = some (i,k)) :
    k = cnt (w.take i) := by
  induction w generalizing x i k with
  | nil =>
    rw [report.eq_def] at hit
    split at hit <;> simp_all [cnt]
    omega
  | cons a t ih =>
    rw [report.eq_def] at hit
    split at hit
    · simp only [Option.some.injEq,Prod.mk.injEq] at hit
      simp [← hit.1,← hit.2,cnt]
    cases a with
    | none =>
      cases h : g.report (g.blank x) t with
      | none => simp [h] at hit
      | some p =>
        obtain ⟨u,v⟩ := p
        simp [h] at hit
        obtain ⟨rfl,rfl⟩ := hit
        simpa [cnt] using ih h
    | some a =>
      cases h : g.report (g.pulse x a) t with
      | none => simp [h] at hit
      | some p =>
        obtain ⟨u,v⟩ := p
        simp [h] at hit
        obtain ⟨rfl,rfl⟩ := hit
        simp [cnt,← ih h]

lemma onBlank (r : ℕ → ℝ) (n : ℕ) (x : σ) (t : List (Option α)) :
    g.credit r n x (none::t) = g.credit r n (g.blank x) t := by
  unfold credit
  rw [report]
  by_cases done : g.stop x = true
  · rw [g.frozen _ done,report.eq_def g x t]
    simp [done]
  cases h : g.report (g.blank x) t <;> simp [done]

lemma onPulse (r : ℕ → ℝ) (n : ℕ) (x : σ) (a : α) (t : List (Option α)) :
    g.credit r n x (some a::t) = if g.stop x then r n else
      before (fun j y => g.credit r j y t) n (g.pulse x a) := by
  unfold credit
  rw [report]
  by_cases h : g.stop x = true
  · simp [h]
  cases n <;> cases u : g.report (g.pulse x a) t <;> simp [h,u,before]

variable [Fintype α] [Nonempty α]
def score (r : ℕ → ℝ) (rates : List ℝ) (n : ℕ) (x : σ) :=
  avg rates (g.credit r n x)

lemma atRate (r : ℕ → ℝ) (p : ℝ) (t : List ℝ) :
    g.score r (p::t) = g.kernel r p (g.score r t) := by
  funext n x
  rw [score,avg,kernel]
  unfold offer feed
  simp_rw [g.onBlank,g.onPulse]
  by_cases h : g.stop x = true
  · simp [h,avg_const,draw_const,score]
  cases n <;> simp [h,before,score,avg_const]

lemma rateBlock (r : ℕ → ℝ) (p : ℝ) (t : List ℝ) (a : ℕ) :
    g.score r (List.replicate a p ++ t) = (g.kernel r p)^[a] (g.score r t) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,g.atRate,ih,Function.iterate_succ_apply']

omit [Nonempty α] in
lemma empty (r : ℕ → ℝ) : g.score r [] = g.reward r := by
  funext n x
  simp only [score,avg,credit,report,reward]
  cases h : g.stop x <;> simp

lemma rates [Fintype σ] {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1)
    (c : ℕ) (hc : Fintype.card σ ≤ c) (p q : ℝ) (p₀ : 0 ≤ p) (p₁ : p ≤ 1)
    (q₀ : 0 ≤ q) (q₁ : q ≤ 1) (a b n : ℕ) (x : σ) :
    g.score r (List.replicate a p ++ List.replicate b q) n x ≤
      g.ref r c n x + 4*c*(p+q + a*p^2 + b*q^2) := by
  have t := g.rateBlock r q [] b
  rw [List.append_nil,g.empty] at t
  rw [g.rateBlock,t]
  exact op_3013_adaptive_pulse_bound g r hr c hc p q p₀ p₁ q₀ q₁ a b n x

end Clock
end
end GateWidth.Orbit
namespace GateWidth.Orbit
noncomputable section
open Finset
set_option maxHeartbeats 1600000

def bin (n L H k : ℕ) : ℝ := if L ≤ n-k ∧ n-k ≤ H then 1 else 0

lemma bin_unit (n L H k : ℕ) : 0 ≤ bin n L H k ∧ bin n L H k ≤ 1 := by
  unfold bin
  split <;> norm_num

lemma disjoint_bins {ι : Type} [LinearOrder ι] [Fintype ι] (n : ℕ) (L H : ι → ℕ)
    (sep : ∀ i j, i < j → H i < L j) (k : ℕ) : ∑ i, bin n (L i) (H i) k ≤ 1 := by
  by_cases yes : ∃ i, L i ≤ n-k ∧ n-k ≤ H i
  · obtain ⟨i,lo,hi⟩ := yes
    rw [Finset.sum_eq_single i]
    · exact (bin_unit _ _ _ _).2
    · intro j _ ne
      unfold bin
      rcases lt_or_gt_of_ne ne with h|h
      · have := sep j i h
        rw [if_neg (by omega)]
      have := sep i j h
      rw [if_neg (by omega)]
    simp
  push Not at yes
  have nil (i : ι) : bin n (L i) (H i) k = 0 := if_neg (by have := yes i; omega)
  simp [nil]

variable {α σ : Type}

lemma cnt_bound (w : List (Option α)) : cnt w ≤ w.length := by
  induction w with
  | nil => simp [cnt]
  | cons a w ih => cases a <;> simp only [cnt,List.length_cons] <;> omega

def fluct (m : ℝ) (x : ℕ) := (4/m^2)*((x:ℝ)-m)^2

lemma tailCost {m : ℝ} {x : ℕ} (mp : 0 < m)
    (out : 2*(x:ℝ) < m ∨ 2*m < (x:ℝ)) : 1 ≤ fluct m x := by
  unfold fluct
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos mp)]
  rcases out with h|h
  · nlinarith [mul_nonneg (show 0 ≤ m-2*(x:ℝ) by linarith) (show 0 ≤ 3*m-2*(x:ℝ) by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ 2*(x:ℝ)-m by linarith) (show 0 ≤ 2*(x:ℝ)-3*m by linarith)]

namespace Clock
variable (g : Clock σ α)

def inTime (h : ℕ) (x : σ) (w : List (Option α)) : ℝ :=
  match g.report x w with
  | none => 0
  | some p => if h < p.1 then 1 else 0

lemma stamp {n L H h : ℕ} (x : σ) (w : List (Option α)) (len : w.length ≤ n)
    {u v : ℝ} (up : 0 < u) (vp : 0 < v) (lo : 2*(L:ℝ) ≤ u) (hi : 2*v ≤ H) :
    g.inTime h x w ≤ g.credit (bin n L H) n x w +
      fluct u (cnt (w.take h)) + fluct v (cnt w) := by
  have small : 0 ≤ fluct u (cnt (w.take h)) := by unfold fluct; positivity
  have large : 0 ≤ fluct v (cnt w) := by unfold fluct; positivity
  unfold inTime credit
  cases hh : g.report x w with
  | none => simp only; linarith
  | some z =>
    obtain ⟨j,k⟩ := z
    have c := g.count hh
    have km : k ≤ cnt w := c.le.trans (cnt_take w j)
    have kn := km.trans ((cnt_bound w).trans len)
    simp only [if_pos kn]
    have pos := (bin_unit n L H (n-k)).1
    split
    · rename_i hj
      have a : cnt (w.take h) ≤ k := by
        rw [c]
        have cut := cnt_take (w.take j) h
        rwa [List.take_take,min_eq_left hj.le] at cut
      rcases lt_or_ge k L with kl|lk
      · have r : (cnt (w.take h):ℝ) < L := by exact_mod_cast a.trans_lt kl
        linarith [tailCost (x:=cnt (w.take h)) up (Or.inl (by linarith))]
      rcases lt_or_ge H k with kh|hk
      · have r : (H:ℝ) < cnt w := by exact_mod_cast kh.trans_le km
        linarith [tailCost (x:=cnt w) vp (Or.inr (by linarith))]
      rw [bin, Nat.sub_sub_self kn,if_pos ⟨lk,hk⟩]
      linarith
    linarith
end Clock

variable [Fintype α] [Nonempty α]
lemma noiseCost {t : List ℝ} (ok : ∀ p ∈ t, 0 ≤ p ∧ p ≤ 1)
    (k : ℕ) (μ D : ℝ) (eq : μ=(t.take k).sum) (dp : 0 < D) (big : 8*D ≤ μ) :
    avg (α:=α) t (fun w => fluct μ (cnt (w.take k))) ≤ 1/D/2 := by
  subst μ
  unfold fluct
  rw [avg_scale]
  have a := variance (α:=α) ok k
  have mp : 0 < (t.take k).sum := by linarith
  apply (mul_le_mul_of_nonneg_left a (show 0 ≤ 4/(t.take k).sum^2 by positivity)).trans
  field_simp
  linarith

lemma concentration (g : Clock σ α) {t : List ℝ} (ok : ∀ p ∈ t, 0 ≤ p ∧ p ≤ 1)
    (n L H h : ℕ) (len : t.length ≤ n) (x : σ)
    {D : ℝ} (dp : 0 < D) (big : 8*D ≤ (t.take h).sum)
    (lo : 2*(L:ℝ) ≤ (t.take h).sum) (hi : 2*t.sum ≤ H) :
    avg t (g.inTime h x) ≤ g.score (bin n L H) t n x + 1/D := by
  have inc : (t.take h).sum ≤ t.sum := by
    have e := congrArg List.sum (List.take_append_drop h t)
    rw [List.sum_append] at e
    have nn := List.sum_nonneg (l:=t.drop h) (fun p hp => (ok p (List.mem_of_mem_drop hp)).1)
    linarith
  have pos : 0 < (t.take h).sum := by linarith
  have first := noiseCost (α:=α) ok h _ D rfl dp big
  have second := noiseCost (α:=α) ok t.length t.sum D (by simp) dp (big.trans inc)
  have path := avg_le ok (f:=g.inTime h x) (g:= fun w => g.credit (bin n L H) n x w +
      fluct (t.take h).sum (cnt (w.take h)) + fluct t.sum (cnt (w.take t.length))) (by
    intro w eq
    rw [← eq,List.take_length]
    exact g.stamp x w (eq.le.trans len) pos (pos.trans_le inc) lo hi)
  rw [avg_add,avg_add] at path
  unfold Clock.score
  linarith

end
end GateWidth.Orbit
namespace GateWidth.Orbit
noncomputable section
open Finset
set_option maxHeartbeats 1800000
variable {α σ : Type} [Fintype α] [Nonempty α]

def rates (E a b z : ℕ) := List.replicate z ((a:ℝ)/E) ++
    List.replicate (4*E-z) ((b:ℝ)/E)

def window (g : Clock σ α) (x : σ) (E a b z : ℕ) : ℝ :=
  avg (rates E a b z) (g.inTime (E/2) x)

lemma rates_length {E a b z : ℕ} (ze : z ≤ 4*E) : (rates E a b z).length = 4*E := by
  simp only [rates,List.length_append,List.length_replicate]
  omega

lemma rate_between {E a b z : ℕ} (ep : 0 < E) (ab : a ≤ b) (p : ℝ)
    (hp : p ∈ rates E a b z) : (a:ℝ)/E ≤ p ∧ p ≤ (b:ℝ)/E := by
  have le := div_le_div_of_nonneg_right (show (a:ℝ) ≤ b by exact_mod_cast ab)
    (by positivity : (0:ℝ) ≤ E)
  rcases List.mem_append.mp hp with x|x
  · rw [(List.mem_replicate.mp x).2]
    exact ⟨le_rfl,le⟩
  rw [(List.mem_replicate.mp x).2]
  exact ⟨le,le_rfl⟩

lemma rate_range {E a b z : ℕ} (ep : 0 < E) (ab : a ≤ b) (be : b ≤ E)
    (p : ℝ) (hp : p ∈ rates E a b z) : 0 ≤ p ∧ p ≤ 1 := by
  have h := rate_between ep ab p hp
  exact ⟨le_trans (by positivity) h.1,
    h.2.trans ((div_le_one (by positivity : (0:ℝ) < E)).mpr (by exact_mod_cast be))⟩

lemma sumfloor {t : List ℝ} {p : ℝ} (hf : ∀ a ∈ t, p ≤ a) :
    t.length*p ≤ t.sum := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons,List.sum_cons,Nat.cast_succ]
    linarith [ih (fun b hb => hf b (by simp [hb])), hf a (by simp)]

lemma sumroof {t : List ℝ} {p : ℝ} (hf : ∀ a ∈ t, a ≤ p) :
    t.sum ≤ t.length*p := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons,List.sum_cons,Nat.cast_succ]
    linarith [ih (fun b hb => hf b (by simp [hb])), hf a (by simp)]

lemma meanBounds {E a b z : ℕ} (ep : 0 < E) (even : E/2*2=E) (ab : a ≤ b) (ze : z ≤ 4*E) :
    (a:ℝ) ≤ 2*((rates E a b z).take (E/2)).sum ∧ (rates E a b z).sum ≤ 4*b := by
  let t := rates E a b z
  have len : t.length=4*E := rates_length ze
  have l := sumfloor (t:=t.take (E/2)) (p:=(a:ℝ)/E)
    (fun p hp => (rate_between ep ab p (List.mem_of_mem_take hp)).1)
  have u := sumroof (t:=t) (p:=(b:ℝ)/E) (fun p hp => (rate_between ep ab p hp).2)
  rw [List.length_take,len,min_eq_left (by omega)] at l
  rw [len] at u
  have id : ((E/2 : ℕ):ℝ)*2 = E := by exact_mod_cast even
  have nz : (E:ℝ) ≠ 0 := by positivity
  constructor
  · change (a:ℝ) ≤ 2*(t.take (E/2)).sum
    have e : 2*(((E/2:ℕ):ℝ)*((a:ℝ)/E))=a := by
      rw [← mul_assoc,mul_comm 2,id,mul_div_cancel₀ _ nz]
    linarith
  apply u.trans
  push_cast
  field_simp
  exact le_rfl

lemma rateError {c E a b z C : ℕ} (ep : 0 < E) (cp : 0 < C) (ab : a ≤ b)
    (bp : 1 ≤ b) (ze : z ≤ 4*E) (small : 100*C^2*b^2*c ≤ E) :
    4*(c:ℝ)*((a:ℝ)/E + (b:ℝ)/E + z*((a:ℝ)/E)^2 + ↑(4*E-z)*((b:ℝ)/E)^2) ≤
      1/(C:ℝ)^2 := by
  have al : (a:ℝ) ≤ b := by exact_mod_cast ab
  have br : 1 ≤ (b:ℝ) := by exact_mod_cast bp
  have le := div_le_div_of_nonneg_right al (by positivity : (0:ℝ) ≤ E)
  have sq := pow_le_pow_left₀ (by positivity) le 2
  have sr : 100*(C:ℝ)^2*(b:ℝ)^2*c ≤ E := by exact_mod_cast small
  have az : ((4*E-z:ℕ):ℝ) = 4*(E:ℝ)-z := by rw [Nat.cast_sub ze]; push_cast; rfl
  rw [az]
  apply le_trans (b:=4*(c:ℝ)*(6*(b:ℝ)^2/E))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have bb : (b:ℝ)/E ≤ (b:ℝ)^2/E := div_le_div_of_nonneg_right
      (by nlinarith) (by positivity)
    have eq : 4*(E:ℝ)*((b:ℝ)/E)^2=4*((b:ℝ)^2/E) := by field_simp
    rw [show 6*(b:ℝ)^2/E = 6*((b:ℝ)^2/E) by ring]
    linarith [mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ z by positivity)]
  field_simp
  nlinarith [show 0 ≤ (c:ℝ)*b^2*C^2 by positivity]

lemma localBound [Fintype σ] (g : Clock σ α) (x : σ) {E C a b z n L H : ℕ}
    (ep : 0 < E) (even : E/2*2=E) (cp : 0 < C) (ap : 1000*C^2 ≤ a)
    (ab : a ≤ b) (be : b ≤ E) (ze : z ≤ 4*E) (en : 4*E ≤ n)
    (low : 4*L ≤ a) (high : 8*b ≤ H)
    (small : 100*C^2*b^2*Fintype.card σ ≤ E) :
    window g x E a b z ≤ g.ref (bin n L H) (Fintype.card σ) n x + 2/(C:ℝ)^2 := by
  have pos : 0 < C^2 := by positivity
  have pos' : 0 < (C:ℝ)^2 := by positivity
  have lo : (a:ℝ)/E ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ab.trans be)
  have hi : (b:ℝ)/E ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast be)
  obtain ⟨lower,upper⟩ := meanBounds ep even ab ze
  have ap' : 1000*(C:ℝ)^2 ≤ a := by exact_mod_cast ap
  have l' : 4*(L:ℝ) ≤ a := by exact_mod_cast low
  have h' : 8*(b:ℝ) ≤ H := by exact_mod_cast high
  have conc := concentration g (t:=rates E a b z) (rate_range ep ab be) n L H (E/2)
    ((rates_length ze).le.trans en) x pos' (by linarith) (by linarith) (by linarith)
  have clock := g.rates (bin_unit n L H) _ le_rfl _ _ (by positivity) lo
    (by positivity) hi z (4*E-z) n x
  have err := rateError ep cp ab (by omega) ze small
  unfold window
  unfold rates at *
  rw [show (2:ℝ)/(C:ℝ)^2 = 2*(1/(C:ℝ)^2) by ring]
  linarith

end
end GateWidth.Orbit
namespace GateWidth.Orbit
noncomputable section
open Finset
set_option maxHeartbeats 1600000

/-- A range of excesses [E,2E). Choose a pair of rates by a common index.
The switch is at Z+i for i uniform in [0,Z). The upper length is 4Z. -/
structure Level (Z : ℕ) where
  E : ℕ
  C : ℕ
  Q : ℕ
  G : ℕ
  L : ℕ
  H : ℕ
  a : Fin G → ℕ
  b : Fin G → ℕ
  ep : 0 < E
  even : E/2*2=E
  cp : 0 < C
  count : G=C^2
  scale : C*E=4*Z
  low : ∀ s, 4*L ≤ a s
  high : ∀ s, 8*b s ≤ H
  ample : ∀ s, 1000*C^2 ≤ a s
  ab : ∀ s, a s ≤ b s
  cap : ∀ s, b s ≤ E
  pre : ∀ i j, i < j → 8*a i < a j/4
  post : ∀ i j, i < j → 8*b i < b j/4
  spread : ∀ i j, i < j → 1000*C^2*Q*(b i)^2 < b j

variable {α σ : Type} [Fintype α] [Nonempty α] [Fintype σ] {Z : ℕ}

/-- Recommended starting number of pulse allowances, common to every level. -/
def limit (Z : ℕ) := 16*Z

def mass (g : Clock σ α) (x : σ) (Z L H : ℕ) :=
  g.ref (bin (limit Z) L H) (Fintype.card σ) (limit Z) x

lemma positiveMass (g : Clock σ α) (x : σ) (Z L H : ℕ) :
    0 ≤ mass g x Z L H :=
  (g.unitRef _ (bin_unit _ _ _) _ _ x).1

lemma totalMass {ι : Type} [Fintype ι] [LinearOrder ι]
    (g : Clock σ α) (x : σ) (Z : ℕ) (L H : ι → ℕ) (sep : ∀ i j, i < j → H i < L j) :
    ∑ i, mass g x Z (L i) (H i) ≤ 1 :=
  g.partition (fun i => bin (limit Z) (L i) (H i)) (disjoint_bins _ L H sep) _ _ _

def localMass (g : Clock σ α) (x : σ) (Z a : ℕ) := mass g x Z (a/4) (8*a)

namespace Level
variable (l : Level Z)
def splitAt (launch i : ℕ) := min (Z+i-launch) (4*l.E)

def cost (g : Clock σ α) (x : σ) (launch : ℕ) (s : Fin l.G) (i : Fin Z) : ℝ :=
  if Fintype.card σ * l.b s ≤ 8*l.Q*l.E then
    window g x l.E (l.a s) (l.b s) (l.splitAt launch i) else 0

def rare (c : ℕ) (s : Fin l.G) : ℝ :=
  if l.E < 100*l.C^2*(l.b s)^2*c ∧ c*l.b s ≤ 8*l.Q*l.E then 1 else 0

lemma rareSum (c : ℕ) : ∑ s, l.rare c s ≤ 1 := by
  have h := exceptional_rate_count l.C l.Q l.E c l.b l.spread
  unfold rare
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

def cross (q : ℕ) (i : Fin Z) : Prop := q < Z+i ∧ Z+i < q+4*l.E

instance crossDec (q : ℕ) (i : Fin Z) : Decidable (l.cross q i) := by unfold cross; infer_instance

lemma countCross (q : ℕ) : (Finset.univ.filter (l.cross q)).card ≤ 4*l.E := by
  let A := Finset.univ.filter (l.cross q)
  have sub : A.image (fun i => Z+i.val-q) ⊆ Finset.range (4*l.E) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have := (Finset.mem_filter.mp hi).2
    unfold cross at this
    exact Finset.mem_range.mpr (by omega)
  have b := Finset.card_le_card sub
  have inj : Set.InjOn (fun i : Fin Z => Z+i.val-q) ↑A := by
    intro i hi j hj eq
    have x := (Finset.mem_filter.mp hi).2
    have y := (Finset.mem_filter.mp hj).2
    unfold cross at x y
    apply Fin.ext
    change Z+i.val-q=Z+j.val-q at eq
    omega
  rwa [Finset.card_image_of_injOn inj,Finset.card_range] at b

lemma eventBound (g : Clock σ α) (x : σ) (q : ℕ) (s : Fin l.G) (i : Fin Z) :
    l.cost g x q s i ≤ 2/(l.C:ℝ)^2 + (localMass g x Z (l.a s) + localMass g x Z (l.b s)
      + l.rare (Fintype.card σ) s) + if l.cross q i then mass g x Z l.L l.H else 0 := by
  have nn := positiveMass g x Z l.L l.H
  have aa : 0 ≤ localMass g x Z (l.a s) := positiveMass g x Z _ _
  have bb : 0 ≤ localMass g x Z (l.b s) := positiveMass g x Z _ _
  have re : 0 ≤ l.rare (Fintype.card σ) s := by unfold rare; split <;> norm_num
  have cc : 0 ≤ if l.cross q i then mass g x Z l.L l.H else 0 := by split <;> linarith
  have pos : 0 ≤ 2/(l.C:ℝ)^2 := by positivity
  have en : 4*l.E ≤ limit Z := by
    have h := Nat.le_mul_of_pos_left l.E l.cp
    unfold limit
    rw [l.scale] at h
    omega
  have ze : l.splitAt q i ≤ 4*l.E := min_le_right _ _
  unfold cost
  split
  case isFalse => linarith
  rename_i valid
  by_cases little : 100*l.C^2*(l.b s)^2*Fintype.card σ ≤ l.E
  · by_cases crossing : l.cross q i
    · have h := localBound g x l.ep l.even l.cp (l.ample s) (l.ab s) (l.cap s) ze en
        (l.low s) (l.high s) little
      rw [if_pos crossing]
      unfold mass
      linarith
    unfold cross at crossing
    rcases le_or_gt (Z+i.val) q with early|late
    · have eq : l.splitAt q i = 0 := by unfold splitAt; omega
      have id : rates l.E (l.a s) (l.b s) 0 = rates l.E (l.b s) (l.b s) 0 := by simp [rates]
      have h := localBound g x l.ep l.even l.cp ((l.ample s).trans (l.ab s)) le_rfl
        (l.cap s) (Nat.zero_le _) en (show 4*(l.b s/4) ≤ l.b s by omega) le_rfl little
      rw [eq]
      unfold window at *
      rw [id]
      unfold localMass at aa bb ⊢
      unfold mass at aa bb cc ⊢
      linarith
    have eq : l.splitAt q i = 4*l.E := by unfold splitAt; omega
    have id : rates l.E (l.a s) (l.b s) (4*l.E) = rates l.E (l.a s) (l.a s) (4*l.E) := by
      simp [rates]
    have smaller : 100*l.C^2*(l.a s)^2*Fintype.card σ ≤ l.E :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (l.ab s) 2))).trans little
    have h := localBound g x l.ep l.even l.cp (l.ample s) le_rfl ((l.ab s).trans (l.cap s))
      le_rfl en (show 4*(l.a s/4) ≤ l.a s by omega) le_rfl smaller
    rw [eq]
    unfold window at *
    rw [id]
    unfold localMass at aa bb ⊢
    unfold mass at aa bb cc ⊢
    linarith
  have full : l.rare (Fintype.card σ) s = 1 := if_pos ⟨lt_of_not_ge little,valid⟩
  have w : window g x l.E (l.a s) (l.b s) (l.splitAt q i) ≤ 1 := by
    unfold window
    rw [← avg_const (α:=α) (rates l.E (l.a s) (l.b s) (l.splitAt q i)) 1]
    apply avg_le (rate_range l.ep (l.ab s) (l.cap s))
    intro u _
    unfold Clock.inTime
    split
    · norm_num
    split <;> norm_num
  linarith

lemma switchBound (zp : 0 < Z) (g : Clock σ α) (x : σ) (q : ℕ) (s : Fin l.G) :
    draw (l.cost g x q s) ≤ 2/(l.C:ℝ)^2 +
      (localMass g x Z (l.a s) + localMass g x Z (l.b s) + l.rare (Fintype.card σ) s) +
      16*mass g x Z l.L l.H/l.C := by
  let _ : NeZero Z := ⟨zp.ne'⟩
  let m := mass g x Z l.L l.H
  let r := fun i : Fin Z => if l.cross q i then m else 0
  have upper : draw r ≤ 16*m/l.C := by
    have mm : 0 ≤ m := positiveMass _ _ _ _ _
    have z : 0 < (Z:ℝ) := by positivity
    have cp : 0 < (l.C:ℝ) := by exact_mod_cast l.cp
    have id : (l.C:ℝ)*l.E=4*Z := by exact_mod_cast l.scale
    unfold draw r
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Fintype.card_fin]
    have k : (((Finset.univ.filter (l.cross q)).card:ℕ):ℝ) ≤ 4*l.E := by
      exact_mod_cast l.countCross q
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k mm) z.le).trans ?_
    rw [div_le_div_iff₀ z cp]
    linarith [congrArg (fun u : ℝ => u*m) id]
  rw [add_comm _ (16*mass _ _ _ _ _ / _)]
  apply le_trans _ (add_le_add_left upper _)
  exact drawDiff (fun i => by
    have h := l.eventBound g x q s i
    unfold r m
    rw [add_comm]
    exact h)

/-- Expected mass of launches that can pay for the register and release
after E/2 letters but by 4E letters. -/
def timed (g : Clock σ α) (x : σ) (q : ℕ) :=
  draw fun s => draw (l.cost g x q s)

lemma capture (zp : 0 < Z) (g : Clock σ α) (x : σ) (q : ℕ) :
    ((4*Z:ℕ):ℝ) * (l.timed g x q / l.E) ≤ (l.C:ℝ) *
      ((2:ℝ)/(l.C:ℝ)^2 + (∑ s, (localMass g x Z (l.a s) + localMass g x Z (l.b s) +
        l.rare (Fintype.card σ) s)) / (l.G:ℝ) + 16 * mass g x Z l.L l.H / l.C) := by
  have gp : 0 < l.G := by rw [l.count]; exact pow_pos l.cp _
  let _ : NeZero l.G := ⟨gp.ne'⟩
  let v := fun s => localMass g x Z (l.a s) + localMass g x Z (l.b s) + l.rare (Fintype.card σ) s
  have h : l.timed g x q ≤ draw v + (2/(l.C:ℝ)^2 + 16*mass g x Z l.L l.H/l.C) := by
    refine drawDiff (fun s => ?_)
    unfold v
    exact (l.switchBound zp g x q s).trans (by linarith)
  have id : ((4*Z:ℕ):ℝ) = (l.C:ℝ)*l.E := by exact_mod_cast l.scale.symm
  have ep : 0 < (l.E:ℝ) := by exact_mod_cast l.ep
  rw [id,mul_assoc,mul_div_cancel₀ _ ep.ne']
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold draw v at h
  rw [Fintype.card_fin] at h
  linarith

end Level
end
end GateWidth.Orbit

open GateWidth.Orbit in
theorem op_3013_adaptive_gate_packing {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]
    {σ : ι → Type} [∀ i, Fintype (σ i)] (g : ∀ i, Clock (σ i) α) (x : ∀ i, σ i)
    (q : ι → ℕ) (J Z : ℕ) (zp : 0 < Z) (l : Fin J → Level Z)
    (cost : ∑ j, 1/((l j).C:ℝ) ≤ 1)
    (apart : ∀ i j, i < j → (l i).H < (l j).L)
    (cover : ∀ j, ((l j).E:ℝ)/8 ≤ ∑ i, (l j).timed (g i) (x i) (q i)) :
    J*(4*Z) ≤ 168 * Fintype.card ι := by
  refine rate_budget J (4*Z) (ι:=ι) (fun i => (l i).C) (fun i => (l i).G)
    (fun i j => (l j).timed (g i) (x i) (q i) / (l j).E)
    (fun i j => mass (g i) (x i) Z (l j).L (l j).H)
    (fun i j s => localMass (g i) (x i) Z ((l j).a s))
    (fun i j s => localMass (g i) (x i) Z ((l j).b s))
    (fun i j => (l j).rare (Fintype.card (σ i)))
    (fun j => (l j).cp) (fun j => (l j).count) cost
    (fun i => totalMass (g i) (x i) Z _ _ apart) ?_ ?_
    (fun i j => (l j).rareSum _) (fun i j => (l j).capture zp (g i) (x i) (q i)) ?_
  · intro i j
    exact totalMass (g i) (x i) Z (fun s => (l j).a s/4) (fun s => 8*(l j).a s) (l j).pre
  · intro i j
    exact totalMass (g i) (x i) Z (fun s => (l j).b s/4) (fun s => 8*(l j).b s) (l j).post
  intro j
  have ep : 0 < ((l j).E:ℝ) := by exact_mod_cast (l j).ep
  rw [← Finset.sum_div,le_div_iff₀ ep]
  linarith [cover j]
