import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ArrivalSchedule
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ArrivalBinCharge

/-!
# ordinal_ef1_adversary_lower

Topic: fair_division   Node: 7b12a1d48d79

Provenance: helper lemma. step towards ordinal_ef1_batch_recourse_tight

There exists a fixed sequence of order embeddings forcing at least c * h * T * sqrt(T) total recourse against every valid trajectory of round words.
-/

namespace OrdinalArrivalTotals

open Finset

-- Used twice, for disjoint bins in a step and for disjoint epochs in the stream.
private theorem intervals (f o w : ℕ → ℕ) (m N : ℕ)
    (fit : ∀ b < m, o b + w b ≤ N)
    (sep : ∀ b < m, ∀ c < m, b < c → o b + w b ≤ o c) :
    ∑ b ∈ range m, ∑ i ∈ range (w b), f (o b + i) ≤ ∑ i ∈ range N, f i := by
  induction m generalizing N with
  | zero => simp
  | succ m ih =>
    have before := ih (o m) (fun b hb => sep b (by omega) m (by omega) hb)
      (fun b hb c hc => sep b (by omega) c (by omega))
    rw [sum_range_succ]
    refine (Nat.add_le_add_right before _).trans ?_
    rw [← sum_range_add]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (fit m (by omega)))
      (fun _ _ _ => Nat.zero_le _)

set_option maxHeartbeats 1200000 in
private theorem stream (n r h T : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hT : r*r*(4*n+1) ≤ T) :
    ∃ f : (t : Fin T) → (Fin (t.val*h) ↪o Fin ((t.val+1)*h)),
      ∀ x : (t : Fin (T+1)) → (Fin (t.val*h) → Fin n),
        (∀ (t : Fin (T+1)) (i j : Fin (t.val*h)),
          i.val / n = j.val / n → x t i = x t j → i = j) →
        r * (h * r * r) ≤
          ∑ t : Fin T, (univ.filter (fun i : Fin (t.val*h) =>
            x ⟨t.val+1, Nat.succ_lt_succ t.isLt⟩ (f t i) ≠
            x ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i)).card := by
  let a := n*r
  let D := a+r+a
  let B := (2*a)*r
  have cap : B+r*D ≤ T := by
    refine le_trans (le_of_eq ?_) hT
    dsimp [B, D, a]
    ring
  have early (k : ℕ) (hk : k < r) : B+k*D+D ≤ T := by
    have e := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at e
    omega
  obtain ⟨F,O,p,hmono,hstep,hp,hs⟩ := ordinal_ef1_arrival_schedule n r h hn hr hh
  have inside (t : Fin T) (i : Fin (t.val*h)) : F t.val i.val < (t.val+1)*h := by
    rw [Nat.succ_mul]
    exact (hstep _ _).trans_lt (Nat.add_lt_add_right i.isLt _)
  let f : (t : Fin T) → (Fin (t.val*h) ↪o Fin ((t.val+1)*h)) := fun t =>
    OrderEmbedding.ofStrictMono
      (fun i : Fin (t.val*h) => (⟨F t.val i.val, inside t i⟩ : Fin ((t.val+1)*h)))
      (fun _ _ hlt => hmono t.val (Fin.lt_def.mp hlt))
  refine ⟨f, ?_⟩
  intro x hx
  -- Extend the owners to natural indices. All uses below are within the actual stream.
  let d : Fin n := ⟨0, by omega⟩
  let X := fun t i : ℕ => if ht : t ≤ T then
    if hi : i < t*h then x ⟨t, Nat.lt_succ_of_le ht⟩ ⟨i, hi⟩ else d
    else d
  have atX (t : ℕ) (ht : t ≤ T) (i : ℕ) (hi : i < t*h) :
      X t i = x ⟨t, Nat.lt_succ_of_le ht⟩ ⟨i, hi⟩ := by
    simp only [X, dif_pos ht, dif_pos hi]
  have fair (t : ℕ) (ht : t ≤ T) (i j : ℕ) (hi : i < t*h) (hj : j < t*h)
      (he : i/n = j/n) (he' : X t i = X t j) : i = j := by
    rw [atX t ht i hi, atX t ht j hj] at he'
    exact congrArg Fin.val (hx ⟨t, Nat.lt_succ_of_le ht⟩ ⟨i,hi⟩ ⟨j,hj⟩ he he')
  let loss (t i : ℕ) : ℕ := if X (t+1) (F t i) ≠ X t i then 1 else 0
  let cost (t : ℕ) := ∑ i ∈ range (t*h), loss t i
  have epoch (k : ℕ) (hk : k < r) :
      h*r*r ≤ ∑ s ∈ range D, cost (B+k*D+s) := by
    let w (s b : ℕ) := 2*a+k+(if p b < s then 1 else 0)
    let hit (b s : ℕ) := ∑ i ∈ range (w s b), loss (B+k*D+s) (O k s b+i)
    have each (b : ℕ) (hb : b < h*r) : r ≤ ∑ s ∈ range D, hit b s := by
      have charge := ordinal_ef1_arrival_bin_charge n r k (p b) hn hr
        (fun s => O k s b) (fun s i => X (B+k*D+s) (O k s b+i))
        (hp b hb).1 (hp b hb).2
      have front (s : ℕ) (hf : s < a ∨ a+r ≤ s ∧ s < D) :
          O k (s+1) b = O k s b+1 := by
        have hsD : s ≤ D := by
          rcases hf with hf|hf
          · change s ≤ a+r+a
            omega
          · exact hf.2.le
        exact (hs k hk s hsD b hb).2.2.1 hf
      have localFair (s : ℕ) (hsD : s ≤ D) (i : ℕ) (hi : i < w s b)
          (j : ℕ) (hj : j < w s b)
          (he : (O k s b+i)/n = (O k s b+j)/n)
          (he' : X (B+k*D+s) (O k s b+i) = X (B+k*D+s) (O k s b+j)) : i = j := by
        have fit : O k s b + w s b ≤ (B+k*D+s)*h := (hs k hk s hsD b hb).1
        have live : B+k*D+s ≤ T := (Nat.add_le_add_left hsD _).trans (early k hk)
        exact Nat.add_left_cancel (fair _ live _ _
          ((Nat.add_lt_add_left hi _).trans_le fit) ((Nat.add_lt_add_left hj _).trans_le fit) he he')
      refine (charge localFair front).trans (sum_le_sum fun s hsu => ?_)
      have hlt : s < D := mem_range.mp hsu
      simp only [card_filter, hit]
      refine sum_le_sum fun i hi => le_of_eq ?_
      have step := (hs k hk s hlt.le b hb).2.2.2 hlt i (mem_range.mp hi)
      dsimp only [loss]
      rw [step]
      rfl
    calc
      h*r*r = ∑ _b ∈ range (h*r), r := by simp
      _ ≤ ∑ b ∈ range (h*r), ∑ s ∈ range D, hit b s :=
        sum_le_sum fun b hb => each b (mem_range.mp hb)
      _ = ∑ s ∈ range D, ∑ b ∈ range (h*r), hit b s := sum_comm
      _ ≤ ∑ s ∈ range D, cost (B+k*D+s) := by
        refine sum_le_sum fun s hsu => ?_
        have hle : s ≤ D := (mem_range.mp hsu).le
        exact intervals (loss (B+k*D+s)) (O k s) (w s) (h*r) ((B+k*D+s)*h)
          (fun b hb => (hs k hk s hle b hb).1) (fun b hb => (hs k hk s hle b hb).2.1)
  calc
    r * (h*r*r) = ∑ _k ∈ range r, h*r*r := by simp
    _ ≤ ∑ k ∈ range r, ∑ s ∈ range D, cost (B+k*D+s) :=
      sum_le_sum fun k hk => epoch k (mem_range.mp hk)
    _ ≤ ∑ t ∈ range T, cost t := by
      refine intervals cost (fun k => B+k*D) (fun _ => D) r T early ?_
      intro k _ l _ hkl
      have e := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hkl)
      rw [Nat.succ_mul] at e
      omega
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range cost]
      refine sum_congr rfl fun t _ => ?_
      dsimp only [cost]
      rw [← Fin.sum_univ_eq_sum_range (loss t.val), card_filter]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [loss]
      rw [atX (t.val+1) t.isLt _ (inside t i), atX _ t.isLt.le _ i.isLt]
      rfl

private theorem scale (d T h : ℕ) (hd : 0 < d) (hT : d ≤ T) :
    let r := Nat.sqrt (T / d)
    1 ≤ r ∧ r*r*d ≤ T ∧
    ((4*(d : ℝ))⁻¹)^2 * (h : ℝ) * (T : ℝ) * Real.sqrt (T : ℝ) ≤
      ((r * (h*r*r) : ℕ) : ℝ) := by
  intro r
  have hr : 1 ≤ r := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hd).mpr (by simpa using hT))
  refine ⟨hr, (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le _), ?_⟩
  have hbig : T < (r+1)*(r+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt _)
  have hsize : T ≤ 4*d*r*r := calc
    T ≤ (r+1)*(r+1)*d := hbig.le
    _ ≤ (2*r)*(2*r)*d := by gcongr <;> omega
    _ = _ := by ring
  have bound : (T : ℝ) ≤ 4*(d : ℝ)*r*r := by exact_mod_cast hsize
  have hd' : 1 ≤ 4*(d : ℝ) := by exact_mod_cast (show 1 ≤ 4*d by omega)
  have root : Real.sqrt (T : ℝ) ≤ 4*(d : ℝ)*r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, bound.trans ?_⟩
    calc
      _ ≤ (4*(d : ℝ)) * (4*(d : ℝ)*r*r) := le_mul_of_one_le_left (by positivity) hd'
      _ = _ := by ring
  calc
    _ ≤ ((4*(d : ℝ))⁻¹)^2 * (h : ℝ) * (4*(d : ℝ)*r*r) * (4*(d : ℝ)*r) := by gcongr
    _ = _ := by
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp

end OrdinalArrivalTotals

/-- Fixed adversary embedding sequence forcing Omega(h * T * sqrt(T)) total recourse against any EF1 round word trajectory. -/
theorem ordinal_ef1_adversary_lower :
    ∀ n : ℕ, 2 ≤ n →
      ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ,
        ∀ T : ℕ, T₀ ≤ T → ∀ h : ℕ, 1 ≤ h →
          ∃ f : (t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h)),
            ∀ x : (t : Fin (T + 1)) → (Fin (t.val * h) → Fin n),
              (∀ (t : Fin (T + 1)) (i j : Fin (t.val * h)),
                i.val / n = j.val / n → x t i = x t j → i = j) →
              c * (h : ℝ) * (T : ℝ) * Real.sqrt (T : ℝ) ≤
                ((∑ t : Fin T, (Finset.univ.filter (fun i : Fin (t.val * h) =>
                  x ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (f t i) ≠
                  x ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i)).card) : ℝ) := by
  intro n hn
  let d := 4*n+1
  have hd : 0 < d := by dsimp [d]; omega
  refine ⟨((4*(d : ℝ))⁻¹)^2, by positivity, d, ?_⟩
  intro T hT h hh
  obtain ⟨hr, hfit, hs⟩ := OrdinalArrivalTotals.scale d T h hd hT
  obtain ⟨f, hf⟩ := OrdinalArrivalTotals.stream n (Nat.sqrt (T/d)) h T hn hr hh hfit
  refine ⟨f, fun x hx => hs.trans ?_⟩
  exact_mod_cast hf x hx
