import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeExitDuration

/-!
# multislope_log_row_of_timed

Topic: online_algorithms   Node: f9bbad06cf5a

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

Suppose the levels are strictly increasing through m and d(i) is nonnegative. Let R>1 and C,D≥0. Take finitely many weighted departures to each destination j with i<j≤m, with nonnegative weights of total mass at most one and times in [0,D]. At each x in [0,D] suppose the weighted sum of rents min(u,x) and prices d(j) for departures with u≤x is at most C+Rx. The destination totals split into nonnegative delayed and immediate masses f,g. Immediate spending P is at most C, duration H is at most D, and P+RH is at most the weighted sum of prices and departure times.
-/

namespace SkiDebit
open Finset

noncomputable def rate (m : ℕ) (R : ℝ) (p : ℕ → ℝ) (i : ℕ) :=
  R - ∑ k ∈ Ioc i m, p k

noncomputable def time (m i : ℕ) (d : ℕ → ℝ) (R : ℝ) (p : ℕ → ℝ) :=
  multislope_exit_duration m i d R (fun _ => p)

lemma rate_le {m i j : ℕ} {R : ℝ} {p : ℕ → ℝ}
    (hp : ∀ k ∈ Ioc i m, 0 ≤ p k) (h : i ≤ j) : rate m R p i ≤ rate m R p j := by
  apply sub_le_sub_left
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left h) fun k hk _ => hp k hk

lemma expand {m i : ℕ} {R : ℝ} {p : ℕ → ℝ} (d : ℕ → ℝ)
    (hp : ∀ k ∈ Ioc i m, 0 ≤ p k) (h : 0 < rate m R p i) :
    time m i d R p =
    ∑ k ∈ Ioc i m, d k * (Real.log (rate m R p k) - Real.log (rate m R p (k-1))) := by
  unfold time multislope_exit_duration
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hk
  have eq : Icc k m = Ioc (k-1) m := by ext; simp only [mem_Icc, mem_Ioc]; omega
  rw [eq, ← Real.log_div (h.trans_le (rate_le hp hl.le)).ne'
    (h.trans_le (rate_le (j:=k-1) hp (by omega))).ne']
  rfl

lemma parts {m i j : ℕ} {d L : ℕ → ℝ} {b : ℝ}
    (hij : i ≤ j) (hjm : j ≤ m)
    (hd : ∀ k, i ≤ k → k < m → d k ≤ d (k+1))
    (hl : ∀ k, i ≤ k → b ≤ L k) (hz : ∀ k, j ≤ k → L k = 0) :
    (∑ k ∈ Ioc i m, d k * (L k - L (k-1))) ≤ d i * (b - L i) - d j * b := by
  have main (r : ℕ) (hr : i ≤ r) (hr' : r ≤ j) :
      (∑ k ∈ Ioc i r, d k * (L k - L (k-1))) ≤ d i * (b - L i) + d r * (L r - b) := by
    induction r, hr using Nat.le_induction with
    | base => simp; linarith
    | succ r hr ih =>
      rw [sum_Ioc_succ_top hr, Nat.add_sub_cancel]
      linarith only [ih (by omega), mul_nonneg (sub_nonneg.mpr (hd r hr (by omega)))
        (sub_nonneg.mpr (hl r hr))]
  rw [← sum_Ioc_consecutive _ hij hjm, sum_eq_zero (s := Ioc j m), add_zero]
  · have := main j hij le_rfl
    rw [hz j le_rfl] at this
    linarith only [this]
  · intro k hk
    have := (mem_Ioc.mp hk).1
    rw [hz k (by omega), hz (k-1) (by omega), sub_self, mul_zero]

lemma debit {m i j : ℕ} {R a q : ℝ} {d p : ℕ → ℝ} (hij : i < j) (hjm : j ≤ m)
    (hd : ∀ k, i ≤ k → k < m → d k ≤ d (k+1)) (hi : 0 ≤ d i)
    (hp : ∀ k ∈ Ioc i m, 0 ≤ p k) (ha : 0 ≤ a)
    (hq : 0 < q) (hc : q + a ≤ rate m R p i) :
    time m i d R (fun k => p k + if j = k then a else 0) ≤
      time m i d R p + d j * a / q := by
  let v := fun k => p k + if j = k then a else 0
  have hv (k) (hk : k ∈ Ioc i m) : 0 ≤ v k :=
    add_nonneg (hp k hk) (by split <;> simp [ha])
  have eq (k : ℕ) : rate m R v k = rate m R p k - if k < j then a else 0 := by
    simp only [rate, v, sum_add_distrib, sum_ite_eq, mem_Ioc, hjm, and_true]
    ring
  have hp0 : 0 < rate m R p i := by linarith
  have hv0 : 0 < rate m R v i := by rw [eq, if_pos hij]; linarith
  let L := fun k => Real.log (rate m R v k) - Real.log (rate m R p k)
  have hz (k) (hk : j ≤ k) : L k = 0 := by
    simp [L, eq, not_lt.mpr hk]
  have hl (k) (hk : i ≤ k) : -(a / q) ≤ L k := by
    by_cases hj : j ≤ k
    · rw [hz k hj]; exact neg_nonpos.mpr (div_nonneg ha hq.le)
    have pr := hp0.trans_le (rate_le hp hk)
    have pv := hv0.trans_le (rate_le hv hk)
    have lq : q ≤ rate m R v k := by
      rw [eq, if_pos (lt_of_not_ge hj)]
      linarith [rate_le (R:=R) hp hk]
    have h := Real.log_le_sub_one_of_pos (div_pos pr pv)
    rw [Real.log_div pr.ne' pv.ne', div_sub_one pv.ne', show rate m R p k - rate m R v k = a by
      rw [eq, if_pos (lt_of_not_ge hj)]; ring] at h
    dsimp [L]
    linarith only [h.trans (div_le_div_of_nonneg_left ha hq lq)]
  have le := parts hij.le hjm hd hl hz
  change time m i d R v ≤ _
  rw [expand d hv hv0, expand d hp hp0, ← sub_le_iff_le_add', ← sum_sub_distrib]
  have e : (∑ k ∈ Ioc i m, (d k * (Real.log (rate m R v k) - Real.log (rate m R v (k-1))) -
        d k * (Real.log (rate m R p k) - Real.log (rate m R p (k-1))))) =
      ∑ k ∈ Ioc i m, d k * (L k - L (k-1)) := by
    refine sum_congr rfl fun k _ => ?_
    dsimp [L]; ring
  rw [e]
  exact le.trans (by
    rw [mul_div_assoc]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hi (sub_nonpos.mpr (hl i le_rfl))])

end SkiDebit

namespace SkiDebit
open Finset

noncomputable def room (R C q : ℝ) := max C 0 + R * (min C 0 / q)

lemma room_base {R : ℝ} (hr : 0 < R) (C : ℝ) : room R C R = C := by
  rw [room, mul_div_cancel₀ _ hr.ne']
  exact (max_add_min C 0).trans (add_zero C)

lemma room_pos {R C q : ℝ} (hc : 0 ≤ C) : room R C q = C := by
  simp [room, max_eq_left hc, min_eq_right hc]

lemma room_step {R C q w t d : ℝ} (hr : 0 < R) (hq : 0 < q)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hd : 0 < d)
    (hs : max C 0 ≤ w*d) (hb : w*d ≤ C + q*t) :
    max C 0 + R * (d * (w - max C 0 / d) / q) +
      room R (C - w*(t+d)) (q+w) ≤ room R C q := by
  have xp : min C 0 + max C 0 = C := (min_add_max C 0).trans (add_zero C)
  have hc : C - w*(t+d) ≤ 0 := by linarith [le_max_left C 0, mul_nonneg hw ht]
  unfold room
  rw [max_eq_right hc, min_eq_left hc, zero_add, add_assoc, ← mul_add]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hr.le) _
  rw [mul_sub, mul_div_cancel₀ _ hd.ne']
  have hh : 0 < q+w := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb hw, congrArg (fun v => v*(q+w)) xp]

lemma paid_sum {i m j : ℕ} (h : j ∈ Ioc i m) (d g : ℕ → ℝ) (v : ℝ) :
    (∑ k ∈ Ioc i m, d k * (g k + if j = k then v else 0)) =
    (∑ k ∈ Ioc i m, d k * g k) + d j * v := by
  simp [mul_add, sum_add_distrib, mul_ite, h]

lemma grouped_sum {α : Type} {s : Finset α} {i m : ℕ} {j : α → ℕ} {w : α → ℝ}
    (hj : ∀ e ∈ s, j e ∈ Ioc i m) :
    (∑ k ∈ Ioc i m, ∑ e ∈ s, if j e = k then w e else 0) = ∑ e ∈ s, w e := by
  rw [sum_comm]
  exact sum_congr rfl fun e he => by simp [hj e he]

lemma peel {α : Type} [DecidableEq α] {m i : ℕ} {R : ℝ} {d : ℕ → ℝ}
    (hd : ∀ k l, k < l → l ≤ m → d k < d l) (hi : 0 ≤ d i) (hr : 0 < R)
    (s : Finset α) (j : α → ℕ) (w t : α → ℝ) (C : ℝ)
    (hj : ∀ e ∈ s, j e ∈ Ioc i m)
    (hw : ∀ e ∈ s, 0 ≤ w e) (ht : ∀ e ∈ s, 0 ≤ t e)
    (hq : 0 < R - ∑ e ∈ s, w e)
    (hb : ∀ e ∈ s, (∑ b ∈ s, w b * (min (t b) (t e) + if t b ≤ t e then d (j b) else 0))
        ≤ C + R * t e) :
    ∃ f g : ℕ → ℝ,
      (∀ k ∈ Ioc i m, 0 ≤ f k ∧ 0 ≤ g k ∧
        f k + g k = ∑ e ∈ s, if j e = k then w e else 0) ∧
      (∑ k ∈ Ioc i m, d k * g k) ≤ max C 0 ∧
      ((∑ k ∈ Ioc i m, d k * g k) = max C 0 ∨ time m i d R f = 0) ∧
      (∑ k ∈ Ioc i m, d k * g k) + R * time m i d R f +
        (C - ∑ b ∈ s, w b * (t b + d (j b))) ≤ room R C (R - ∑ e ∈ s, w e) := by
  induction s using Finset.strongInductionOn generalizing C with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨fun _ => 0, fun _ => 0, ?_⟩
      have h0 : time m i d R (fun _ => 0) = 0 := by
        simp [time, multislope_exit_duration, div_self hr.ne']
      simp [h0, room_base hr]
    obtain ⟨e, he, hmin⟩ := exists_min_image s t hs
    let r := s.erase e
    have er : e ∉ r := notMem_erase e s
    have eq : s = insert e r := (insert_erase he).symm
    have sub : r ⊆ s := erase_subset _ _
    have je := hj e he
    obtain ⟨jlo,jhi⟩ := mem_Ioc.mp je
    have dj := hi.trans_lt (hd i _ jlo jhi)
    have we := hw e he
    have te := ht e he
    have jr (b) (h : b ∈ r) := hj b (sub h)
    have wr (b) (h : b ∈ r) := hw b (sub h)
    have tr (b) (h : b ∈ r) := ht b (sub h)
    let q := R - ∑ b ∈ s, w b
    have qe : R - (∑ b ∈ r, w b) = q + w e := by
      unfold q
      conv_rhs => rw [eq, sum_insert er]
      ring
    have bound : w e * d (j e) ≤ C + q * t e := by
      have h := hb e he
      rw [eq, sum_insert er, min_self, if_pos le_rfl] at h
      have h' : (∑ b ∈ r, w b) * t e ≤
          ∑ b ∈ r, w b * (min (t b) (t e) + if t b ≤ t e then d (j b) else 0) := by
        rw [sum_mul]
        refine sum_le_sum fun b h => mul_le_mul_of_nonneg_left ?_ (wr b h)
        rw [min_eq_right (hmin b (sub h))]
        have h' := mem_Ioc.mp (jr b h)
        exact le_add_of_nonneg_right (by split; exact hi.trans (hd _ _ h'.1 h'.2).le; exact le_rfl)
      linarith only [h, h', congrArg (fun v => v * t e) qe]
    have hq' : 0 < q := hq
    have qr : 0 < R - ∑ b ∈ r, w b := by rw [qe]; positivity
    have recIH (B : ℝ) (le : C - w e * (t e + d (j e)) ≤ B) :=
      ih r (erase_ssubset he) B jr wr tr qr
        (by
          intro b h
          have l := hmin b (sub h)
          have hh := hb b (sub h)
          rw [eq, sum_insert er, min_eq_left l, if_pos l] at hh
          linarith only [hh, le])
    have cost : (∑ b ∈ s, w b * (t b + d (j b))) =
        w e * (t e + d (j e)) + ∑ b ∈ r, w b * (t b + d (j b)) := by
      rw [eq, sum_insert er]
    by_cases now : w e * d (j e) ≤ C
    · have cn := (mul_nonneg we dj.le).trans now
      have bn := sub_nonneg.mpr now
      obtain ⟨f,g,fg,gp,full,fin⟩ := recIH (C - w e * d (j e)) (by
        linarith only [mul_nonneg we te])
      rw [max_eq_left bn] at gp full
      rw [room_pos bn] at fin
      refine ⟨f, fun k => g k + if j e = k then w e else 0, ?_, ?_⟩
      · intro k hk
        obtain ⟨hf,hg,h⟩ := fg k hk
        rw [eq, sum_insert er]
        exact ⟨hf, add_nonneg hg (by split <;> simp [we]), by rw [← add_assoc, h, add_comm]⟩
      · rw [paid_sum je, max_eq_left cn, cost, room_pos cn]
        exact ⟨by linarith, full.imp_left (by intro h; linarith), by
          linarith only [fin,mul_nonneg we te]⟩
    have mx : max C 0 ≤ w e * d (j e) := max_le (lt_of_not_ge now).le (mul_nonneg we dj.le)
    have cn : C - w e * (t e + d (j e)) ≤ 0 := by linarith [mul_nonneg we te]
    obtain ⟨f,g,fg,gp,_,fin⟩ := recIH _ le_rfl
    rw [max_eq_right cn] at gp
    rw [qe] at fin
    have gz : (∑ k ∈ Ioc i m, d k * g k) = 0 := by
      refine le_antisymm gp (sum_nonneg fun k hk => ?_)
      have h := mem_Ioc.mp hk
      exact mul_nonneg (hi.trans (hd _ _ h.1 h.2).le) (fg k hk).2.1
    let v := max C 0 / d (j e)
    let a := w e - v
    have vn : 0 ≤ v := div_nonneg (le_max_right _ _) dj.le
    have an : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ dj).mpr mx)
    have pc : q + a ≤ rate m R f i := by
      have cc : (∑ k ∈ Ioc i m, f k) ≤ ∑ b ∈ r, w b := by
        rw [← grouped_sum (w:=w) jr]
        refine sum_le_sum fun k hk => ?_
        rw [← (fg k hk).2.2]
        exact le_add_of_nonneg_right (fg k hk).2.1
      unfold rate
      dsimp [a]
      linarith only [cc,qe,vn]
    have step := debit jlo jhi (fun k _ h => (hd k _ (Nat.lt_succ_self k) h).le) hi
      (fun k hk => (fg k hk).1) an hq' pc
    have st := room_step hr hq' we te dj mx bound
    refine ⟨fun k => f k + if j e = k then a else 0,
      fun k => g k + if j e = k then v else 0, ?_, ?_⟩
    · intro k hk
      obtain ⟨hf,hg,h⟩ := fg k hk
      rw [eq, sum_insert er]
      refine ⟨add_nonneg hf (by split <;> simp [an]), add_nonneg hg (by split <;> simp [vn]), ?_⟩
      dsimp [a]
      split <;> linarith only [h]
    · have e1 : d (j e) * v = max C 0 := mul_div_cancel₀ _ dj.ne'
      rw [paid_sum je, gz, zero_add, e1, cost]
      refine ⟨le_rfl, Or.inl rfl, ?_⟩
      rw [gz] at fin
      change _ ≤ room R C q
      change max C 0 + R * (d (j e) * a / q) + _ ≤ _ at st
      linarith only [fin,st,mul_le_mul_of_nonneg_left step hr.le]

end SkiDebit

theorem multislope_log_row_of_timed {K m i : ℕ} (d : ℕ → ℝ)
    (hd : ∀ k l, k < l → l ≤ m → d k < d l) (hi : 0 ≤ d i)
    (R C D : ℝ) (hr : 1 < R) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (w u : ℕ → Fin K → ℝ)
    (hw : ∀ j ∈ Finset.Ioc i m, ∀ a, 0 ≤ w j a ∧ 0 ≤ u j a ∧ u j a ≤ D)
    (hq : (∑ j ∈ Finset.Ioc i m, ∑ a, w j a) ≤ 1)
    (hb : ∀ x, 0 ≤ x → x ≤ D → (∑ j ∈ Finset.Ioc i m, ∑ a, w j a *
      (min (u j a) x + if u j a ≤ x then d j else 0)) ≤ C + R*x) :
    ∃ f g : ℕ → ℝ,
      (∀ k ∈ Finset.Ioc i m, 0 ≤ f k ∧ 0 ≤ g k ∧ f k + g k = ∑ a, w k a) ∧
      (∑ k ∈ Finset.Ioc i m, d k * g k) ≤ C ∧
      multislope_exit_duration m i d R (fun _ => f) ≤ D ∧
      (∑ k ∈ Finset.Ioc i m, d k * g k) + R * multislope_exit_duration m i d R (fun _ => f)
        ≤ ∑ j ∈ Finset.Ioc i m, ∑ a, w j a * (u j a + d j) := by
  open Finset SkiDebit in
    let s := (Ioc i m) ×ˢ (univ : Finset (Fin K))
    let v := fun e : ℕ × Fin K => w e.1 e.2
    let t := fun e : ℕ × Fin K => u e.1 e.2
    have hj (e) (he : e ∈ s) : e.1 ∈ Ioc i m := (mem_product.mp he).1
    have hp (e) (he : e ∈ s) := hw _ (hj e he) e.2
    have pos : 0 < R := by linarith
    have cap : 0 < R - ∑ e ∈ s, v e := by
      rw [sum_product]
      exact sub_pos.mpr (hq.trans_lt hr)
    obtain ⟨f,g,hfg,hg,hfull,le⟩ := peel hd hi pos s Prod.fst v t C hj
      (fun e he => (hp e he).1) (fun e he => (hp e he).2.1) cap (by
        intro e he
        rw [sum_product]
        exact hb _ (hp e he).2.1 (hp e he).2.2)
    rw [max_eq_left hc] at hg hfull
    rw [room_pos hc, sum_product] at le
    have final : (∑ k ∈ Ioc i m, d k * g k) + R * time m i d R f ≤
        ∑ j ∈ Ioc i m, ∑ a, w j a * (u j a + d j) := by
      dsimp [v,t] at le
      linarith only [le]
    refine ⟨f,g,?_,hg,?_,final⟩
    · intro k hk
      obtain ⟨h1,h2,h3⟩ := hfg k hk
      refine ⟨h1,h2,h3.trans ?_⟩
      rw [sum_product, sum_comm]
      refine sum_congr rfl fun a _ => ?_
      simp [v,hk]
    · change time m i d R f ≤ D
      rcases hfull with he | he
      · have b : (∑ j ∈ Ioc i m, ∑ a, w j a * (u j a + d j)) ≤ C + R*D := by
          refine le_trans (le_of_eq ?_) (hb D hD le_rfl)
          refine sum_congr rfl fun j hj' => sum_congr rfl fun a _ => ?_
          have l := (hw j hj' a).2.2
          rw [min_eq_left l, if_pos l]
        exact le_of_mul_le_mul_left (by linarith only [final,b,he]) pos
      · exact he.le.trans hD
