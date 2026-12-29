import AFTD.Prelude
import AFTD.Kb.Tcs.ForestCarpoolComponentCoinLocality
import AFTD.Kb.Tcs.CarpoolStep
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op2130_path_storage_reset

Topic: online_algorithms   Node: b1f0acf0f74f

Provenance: helper lemma. OP-2130, nested path schedules with repeated requests. Related work arXiv:2609.21348, Theorem 1.1 (deterministic greedy bound) and arXiv:2611.00388, Theorem 1.2 (a different randomized algorithm).

Consider a path segment with two working sites followed by L storage sites, all with discrepancy one above or one below a common integer H. When the total relative to H is s with |s| ≤ L, a fixed schedule clears both working sites to H while keeping signs on storage, preserving s and leaving the exterior fixed. In expectation this costs at most 1/2 from any guaranteed payoff r ≤ 5L² on cleared states, provided the payoff is nonnegative everywhere. The schedule has length at most 2L+1+10L²(2L+2).
-/

namespace Op2130
abbrev St (n : ℕ) := Fin n → ℤ
abbrev Word (n : ℕ) := List (Fin n × Fin n)
variable {n : ℕ}
def upd (d : St n) (e : Fin n × Fin n) (c : Bool) : St n :=
  carpool_step n d e (ForestCarpoolLocal.gbit d e c)
noncomputable def E : Word n → (St n → ℝ) → St n → ℝ
  | [], f, d => f d
  | e :: es, f, d => (E es f (upd d e true) + E es f (upd d e false)) / 2

def Flat (m H : ℕ) (d : St n) : Prop := ∀ i : Fin n, i.val < m → d i = (H : ℤ)
open scoped Classical
noncomputable def mass (n : ℕ) (es : Word n) (m H : ℕ) : ℝ :=
  E es (fun d => if Flat m H d then 1 else 0) (fun _ => 0)

theorem E_append (u v : Word n) (f : St n → ℝ) (d : St n) :
    E (u ++ v) f d = E u (E v f) d := by
  induction u generalizing d with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, E, ih]

theorem E_mono (es : Word n) {f g : St n → ℝ} (h : ∀ x, f x ≤ g x) (x : St n) :
    E es f x ≤ E es g x := by
  induction es generalizing x with
  | nil => exact h x
  | cons a es ih =>
    rw [E, E]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem E_nn (es : Word n) (f : St n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : St n) :
    0 ≤ E es f x := by
  induction es generalizing x with
  | nil => exact hf x
  | cons a es ih =>
    rw [E]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem E_add (es : Word n) (f g : St n → ℝ) (x : St n) :
    E es (fun y => f y + g y) x = E es f x + E es g x := by
  induction es generalizing x with
  | nil => rfl
  | cons a es ih => simp only [E, ih]; ring

theorem E_mul (es : Word n) (r : ℝ) (f : St n → ℝ) (x : St n) :
    E es (fun y => r * f y) x = r * E es f x := by
  induction es generalizing x with
  | nil => rfl
  | cons a es ih => simp only [E, ih]; ring

def Path (es : Word n) : Prop := ∀ e ∈ es, (SimpleGraph.pathGraph n).Adj e.1 e.2

theorem Path.cat {u v : Word n} (hu : Path u) (hv : Path v) : Path (u ++ v) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hu e he
  · exact hv e he

def many (es : Word n) : ℕ → Word n
  | 0 => []
  | t+1 => es ++ many es t

theorem many_spec (es : Word n) (hp : Path es) (t : ℕ) :
    Path (many es t) ∧ (many es t).length = t * es.length ∧ E (many es t) = (E es)^[t] := by
  induction t with
  | zero => exact ⟨by simp [Path, many], by simp [many], by funext f x; rfl⟩
  | succ t ih =>
    refine ⟨hp.cat ih.1, ?_, ?_⟩
    · rw [many, List.length_append, ih.2.1, Nat.succ_mul, Nat.add_comm]
    · funext f x
      rw [many, E_append, ih.2.2, Function.iterate_succ_apply']

def delta (a b : ℤ) (c : Bool) : ℤ :=
  if a < b then 1 else if b < a then -1 else if c then 1 else -1

theorem upd_spec (d : St n) (a b : Fin n) (hab : a ≠ b) (c : Bool) (H : ℤ) :
    let z := delta (d a - H) (d b - H) c
    upd d (a,b) c a - H = (d a - H) + z ∧
    upd d (a,b) c b - H = (d b - H) - z ∧
    ∀ i, i ≠ a → i ≠ b → upd d (a,b) c i = d i := by
  dsimp only [upd, carpool_step, ForestCarpoolLocal.gbit, delta]
  simp only [hab, Ne.symm hab, if_true, if_false, sub_lt_sub_iff_right]
  refine ⟨?_, ?_, ?_⟩
  · cases c <;> by_cases h : d a < d b <;> by_cases k : d b < d a <;> simp [h,k] <;> omega
  · cases c <;> by_cases h : d a < d b <;> by_cases k : d b < d a <;> simp [h,k] <;> omega
  · intro i hia hib
    simp [hia, hib]
end Op2130

namespace Op2130
variable {n : ℕ}
def level (H : ℤ) (d : St n) (x : Fin n) : ℤ := d x - H
def total (H : ℤ) (d : St n) (xs : List (Fin n)) : ℤ := (xs.map (level H d)).sum
def Signs (H : ℤ) (d : St n) (xs : List (Fin n)) : Prop :=
  ∀ x ∈ xs, level H d x = 1 ∨ level H d x = -1
def Fr (xs : List (Fin n)) (d y : St n) : Prop := ∀ i ∉ xs, y i = d i
def Chain (xs : List (Fin n)) : Prop := xs.IsChain (SimpleGraph.pathGraph n).Adj

theorem tot_cons (H : ℤ) (d : St n) (x : Fin n) (xs : List (Fin n)) :
    total H d (x :: xs) = level H d x + total H d xs := by simp [total]
theorem tot_eq {H : ℤ} {d y : St n} {xs : List (Fin n)}
    (h : ∀ i ∈ xs, y i = d i) : total H y xs = total H d xs := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro i hi
  simp [level, h i hi]

theorem Fr.trans {xs : List (Fin n)} {d y z : St n} (h : Fr xs d y) (k : Fr xs y z) :
    Fr xs d z := fun i hi => (k i hi).trans (h i hi)

theorem step_vals (H : ℤ) (d : St n) (a b : Fin n) (hab : a ≠ b) (c : Bool) :
    let z := delta (level H d a) (level H d b) c
    level H (upd d (a,b) c) a = level H d a + z ∧
    level H (upd d (a,b) c) b = level H d b - z ∧
    ∀ i, i ≠ a → i ≠ b → upd d (a,b) c i = d i := upd_spec d a b hab c H

def Run (w : Word n) (d : St n) (q : St n → Prop) : Prop :=
  ∀ (f : St n → ℝ) (r : ℝ), (∀ y, q y → r ≤ f y) → r ≤ E w f d

theorem run_cons {e : Fin n × Fin n} {es : Word n} {d : St n} {q : St n → Prop}
    (h : ∀ c, Run es (upd d e c) q) : Run (e :: es) d q := by
  intro f r hr
  rw [E]
  linarith only [h true f r hr, h false f r hr]

theorem run_nil {d : St n} {q : St n → Prop} (h : q d) : Run [] d q :=
  fun _ _ hh => hh d h
end Op2130

namespace Op2130
variable {n : ℕ}

theorem signs_bound {H : ℤ} {d : St n} {xs : List (Fin n)} (hs : Signs H d xs) :
    |total H d xs| ≤ (xs.length : ℤ) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hh := hs x (List.mem_cons_self ..)
    have ht := ih (fun i hi => hs i (List.mem_cons_of_mem x hi))
    rw [tot_cons, List.length_cons, Nat.cast_succ, abs_le]
    rw [abs_le] at ht
    omega

theorem sweep_shift {a b m k : ℤ} (c : Bool)
    (ha : a = 0 ∨ a = 2 ∨ a = -2) (hb : b = 1 ∨ b = -1)
    (hm : |m| ≤ k) (ht : |a + (b + m)| ≤ k + 1) :
    (a + delta a b c = 1 ∨ a + delta a b c = -1) ∧
    (b - delta a b c = 0 ∨ b - delta a b c = 2 ∨ b - delta a b c = -2) ∧
    |b - delta a b c + m| ≤ k := by
  simp only [abs_le] at hm ht ⊢
  unfold delta
  split_ifs <;> omega

theorem sweep_back {a b : ℤ} (c : Bool) (ha : a = 1 ∨ a = -1) (hb : b = 0) :
    a + delta a b c = 0 ∧ b - delta a b c = a := by
  unfold delta
  split_ifs <;> omega

theorem sweep_finish {w : Word n} {d : St n} {q r : St n → Prop} {e : Fin n × Fin n}
    (h : Run w d q) (h' : ∀ y, q y → ∀ c, r (upd y e c)) :
    Run (w ++ [e]) d r := by
  intro f z hz
  rw [E_append]
  apply h
  intro y hy
  have hr : Run [e] y r := run_cons (fun c => run_nil (h' y hy c))
  exact hr f z hz

theorem sweep (H : ℤ) (b : Fin n) (xs : List (Fin n))
    (hn : (b::xs).Nodup) (hc : Chain (b::xs)) :
    ∃ w : Word n, Path w ∧ w.length ≤ 2*xs.length ∧
      ∀ d : St n, (level H d b = 0 ∨ level H d b = 2 ∨ level H d b = -2) →
        Signs H d xs → |level H d b + total H d xs| ≤ (xs.length : ℤ) →
        Run w d (fun y => Fr (b::xs) d y ∧ level H y b = 0 ∧
          Signs H y xs ∧ total H y xs = level H d b + total H d xs) := by
  induction xs generalizing b with
  | nil =>
    refine ⟨[], by simp [Path], by simp, ?_⟩
    intro d _ hs ht
    have hb : level H d b = 0 := by
      simp only [total, List.map_nil, List.sum_nil, add_zero, List.length_nil,
        Nat.cast_zero, abs_le] at ht
      omega
    exact run_nil ⟨fun _ _ => rfl, hb, hs, by rw [hb, zero_add]⟩
  | cons x xs ih =>
    obtain ⟨hbn, hxn⟩ := List.nodup_cons.mp hn
    have hb : b ≠ x := fun e => hbn (List.mem_cons.mpr (Or.inl e))
    have hbt : b ∉ xs := fun h => hbn (List.mem_cons_of_mem x h)
    have hxt : x ∉ xs := (List.nodup_cons.mp hxn).1
    unfold Chain at hc
    obtain ⟨hadj, hchain⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨w, hp, hw, hr⟩ := ih x hxn hchain
    have hp1 : Path [(b,x)] := by
      intro e he
      rw [List.mem_singleton] at he
      subst e
      exact hadj
    refine ⟨(b,x) :: (w ++ [(b,x)]), hp1.cat (hp.cat hp1), ?_, ?_⟩
    · simp only [List.length_cons, List.length_append, List.length_nil]
      omega
    intro d hb0 hs ht
    have hx0 := hs x (List.mem_cons_self ..)
    have hst : Signs H d xs := fun i hi => hs i (List.mem_cons_of_mem x hi)
    rw [tot_cons, List.length_cons, Nat.cast_succ] at ht
    have fixTail (u v : St n) (h : ∀ i, i ≠ b → i ≠ x → v i = u i) :
        ∀ i ∈ xs, v i = u i := by
      intro i hi
      exact h i (fun e => hbt (e ▸ hi)) (fun e => hxt (e ▸ hi))
    apply run_cons
    intro c
    let u := upd d (b,x) c
    have hub : level H u b = level H d b + delta (level H d b) (level H d x) c :=
      (step_vals H d b x hb c).1
    have hux : level H u x = level H d x - delta (level H d b) (level H d x) c :=
      (step_vals H d b x hb c).2.1
    have huf : ∀ i, i ≠ b → i ≠ x → u i = d i := (step_vals H d b x hb c).2.2
    have hut : total H u xs = total H d xs := tot_eq (fixTail d u huf)
    have hus : Signs H u xs := by
      intro i hi
      have he : level H u i = level H d i := by unfold level; rw [fixTail d u huf i hi]
      rw [he]
      exact hst i hi
    have hshift := sweep_shift c hb0 hx0 (signs_bound hst) ht
    rw [← hub, ← hux, ← hut] at hshift
    refine sweep_finish (hr u hshift.2.1 hus hshift.2.2) ?_
    intro y hy c'
    obtain ⟨hyf, hyx, hys, hyt⟩ := hy
    have hyb : level H y b = level H u b := by unfold level; rw [hyf b hbn]
    let z := upd y (b,x) c'
    have hz := sweep_back c' (show level H y b = 1 ∨ level H y b = -1 by
      rw [hyb]; exact hshift.1) hyx
    have hzb : level H z b = 0 := (step_vals H y b x hb c').1.trans hz.1
    have hzx : level H z x = level H u b :=
      (step_vals H y b x hb c').2.1.trans (hz.2.trans hyb)
    have hzf : ∀ i, i ≠ b → i ≠ x → z i = y i := (step_vals H y b x hb c').2.2
    have hzt : total H z xs = total H y xs := tot_eq (fixTail y z hzf)
    change Fr (b::x::xs) d z ∧ level H z b = 0 ∧ Signs H z (x::xs) ∧
      total H z (x::xs) = level H d b + total H d (x::xs)
    refine ⟨?_, hzb, ?_, ?_⟩
    · intro i hi
      have hi' : i ∉ x::xs := fun e => hi (List.mem_cons_of_mem b e)
      have hib : i ≠ b := fun e => hi (List.mem_cons.mpr (Or.inl e))
      have hix : i ≠ x := fun e => hi' (List.mem_cons.mpr (Or.inl e))
      rw [hzf i hib hix, hyf i hi', huf i hib hix]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · rw [hzx]
        exact hshift.1
      · have he : level H z i = level H y i := by unfold level; rw [fixTail y z hzf i h]
        rw [he]
        exact hys i h
    · rw [tot_cons, tot_cons, hzx, hzt, hyt, hut, hux, hub]
      ring

end Op2130

namespace Op2130
variable {n : ℕ}

def Rest (H : ℤ) (a b : Fin n) (xs : List (Fin n)) (s : ℤ) (d : St n) : Prop :=
  (level H d a = 0 ∨ level H d a = 2 ∨ level H d a = -2) ∧
  level H d b = 0 ∧ Signs H d xs ∧ level H d a + total H d xs = s
def Hot (H : ℤ) (a b : Fin n) (xs : List (Fin n)) (s : ℤ) (d : St n) : Prop :=
  (level H d a = 1 ∨ level H d a = -1) ∧
  (level H d b = 1 ∨ level H d b = -1) ∧ Signs H d xs ∧
  level H d a + level H d b + total H d xs = s
def Ready (H : ℤ) (a b : Fin n) (xs : List (Fin n)) (s : ℤ) (d : St n) : Prop :=
  level H d a = 0 ∧ level H d b = 0 ∧ Signs H d xs ∧ total H d xs = s

theorem signs_eq {H : ℤ} {d y : St n} {xs : List (Fin n)}
    (h : ∀ i ∈ xs, y i = d i) (hs : Signs H d xs) : Signs H y xs := by
  intro i hi
  simpa only [level, h i hi] using hs i hi

theorem pair_frame {a b : Fin n} {xs : List (Fin n)} (hn : (a::b::xs).Nodup)
    (d : St n) (c : Bool) :
    Fr (a::b::xs) d (upd d (a,b) c) ∧ ∀ i ∈ xs, upd d (a,b) c i = d i := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  have h := (upd_spec d a b hn.1.1 c 0).2.2
  constructor
  · intro i hi
    simp only [List.mem_cons, not_or] at hi
    exact h i hi.1 hi.2.1
  · intro i hi
    exact h i (by rintro rfl; exact hn.1.2 hi) (by rintro rfl; exact hn.2.1 hi)

theorem rest_hot {H s : ℤ} {a b : Fin n} {xs : List (Fin n)} (hn : (a::b::xs).Nodup)
    (d : St n) (c : Bool) (hd : Rest H a b xs s d) :
    Hot H a b xs s (upd d (a,b) c) ∧
    (level H d a = 0 → level H (upd d (a,b) c) a + level H (upd d (a,b) c) b = 0) := by
  obtain ⟨ha,hb,hs,ht⟩ := hd
  have he := (pair_frame hn d c).2
  have hab : a ≠ b := by simp only [List.nodup_cons, List.mem_cons, not_or] at hn; exact hn.1.1
  obtain ⟨h1,h2,_⟩ := step_vals H d a b hab c
  refine ⟨⟨?_,?_,signs_eq he hs,?_⟩,?_⟩
  · rw [h1]; unfold delta; split_ifs <;> omega
  · rw [h2]; unfold delta; split_ifs <;> omega
  · rw [h1, h2, tot_eq he]; omega
  · rw [h1, h2]; omega

def Wash (H : ℤ) (b : Fin n) (xs : List (Fin n)) (w : Word n) : Prop :=
  ∀ d : St n, (level H d b = 0 ∨ level H d b = 2 ∨ level H d b = -2) →
    Signs H d xs → |level H d b + total H d xs| ≤ (xs.length : ℤ) →
    Run w d (fun y => Fr (b::xs) d y ∧ level H y b = 0 ∧ Signs H y xs ∧
          total H y xs = level H d b + total H d xs)

theorem wash_hot {H s : ℤ} {a b : Fin n} {xs : List (Fin n)} {w : Word n}
    (hn : (a::b::xs).Nodup) (hw : Wash H b xs w) (hsize : |s| ≤ (xs.length : ℤ))
    {d : St n} (hd : Hot H a b xs s d)
    (f : St n → ℝ) (r u : ℝ) (_hu : 0 ≤ u)
    (hpost : ∀ y, Fr (a::b::xs) d y → Rest H a b xs s y →
      r - u ≤ f y ∧ (level H y a = 0 → r ≤ f y)) :
    r - u/2 ≤ E ((a,b)::w) f d ∧
    (level H d a + level H d b = 0 → r ≤ E ((a,b)::w) f d) := by
  obtain ⟨ha,hb,hs,ht⟩ := hd
  have hnot := (List.nodup_cons.mp hn).1
  have hab : a ≠ b := fun e => hnot (List.mem_cons.mpr (.inl e))
  have aux (c : Bool) :
      r - u ≤ E w f (upd d (a,b) c) ∧
      (level H d a + level H d b = 0 ∨ (if c then level H d a = -1 else level H d a = 1) →
       r ≤ E w f (upd d (a,b) c)) := by
    let z := upd d (a,b) c
    obtain ⟨h1,h2,_⟩ := step_vals H d a b hab c
    have hz : (level H z a = 0 ∨ level H z a = 2 ∨ level H z a = -2) ∧
        (level H z b = 0 ∨ level H z b = 2 ∨ level H z b = -2) ∧
        (level H z a = 0 ∨ level H z b = 0) ∧
        (level H d a + level H d b = 0 ∨ (if c then level H d a = -1 else level H d a = 1) →
         level H z a = 0) := by
      dsimp only [z]
      rw [h1,h2]
      unfold delta
      split_ifs <;> omega
    obtain ⟨hfr,he⟩ := pair_frame hn d c
    have sz : Signs H z xs := signs_eq he hs
    have tz : level H z a + level H z b + total H z xs = s := by
      dsimp only [z]; rw [h1,h2,tot_eq he]; omega
    have cap : |level H z b + total H z xs| ≤ (xs.length : ℤ) := by
      rcases hz.2.2.1 with h | h
      · rw [h, zero_add] at tz
        rw [tz]; exact hsize
      · rw [h, zero_add]; exact signs_bound sz
    have ok := hw z hz.2.1 sz cap
    have out (y : St n) (hy : Fr (b::xs) z y ∧ level H y b = 0 ∧
        Signs H y xs ∧ total H y xs = level H z b + total H z xs) :
        r - u ≤ f y ∧ (level H z a = 0 → r ≤ f y) := by
      have hya : level H y a = level H z a := by simp only [level,hy.1 a hnot]
      have hf : Fr (a::b::xs) d y := hfr.trans (fun i hi =>
        hy.1 i (fun hx => hi (List.mem_cons_of_mem _ hx)))
      have hh := hpost y hf ⟨by rw [hya]; exact hz.1, hy.2.1, hy.2.2.1, by rw [hya,hy.2.2.2,← add_assoc]; exact tz⟩
      exact ⟨hh.1, fun h => hh.2 (hya.trans h)⟩
    exact ⟨ok f _ (fun y hy => (out y hy).1), fun h =>
      ok f _ (fun y hy => (out y hy).2 (hz.2.2.2 h))⟩
  rw [E]
  obtain ⟨ht1,ht2⟩ := aux true
  obtain ⟨hf1,hf2⟩ := aux false
  constructor
  · rcases ha with h | h
    · linarith only [ht1,hf2 (Or.inr h)]
    · linarith only [hf1,ht2 (Or.inr h)]
  · intro h
    linarith only [ht2 (Or.inl h),hf2 (Or.inl h)]
end Op2130

namespace Op2130
variable {n : ℕ}

theorem retry {H s : ℤ} {a b : Fin n} {xs : List (Fin n)} {w : Word n}
    (hn : (a::b::xs).Nodup) (hw : Wash H b xs w) (hsize : |s| ≤ (xs.length : ℤ))
    (f : St n → ℝ) (r B : ℝ) (hB : 0 ≤ B) (hr : r ≤ B) (hf : ∀ y, 0 ≤ f y)
    (m : ℕ) (d : St n) (hd : Rest H a b xs s d)
    (hpost : ∀ y, Fr (a::b::xs) d y → Ready H a b xs s y → r ≤ f y) :
    let v := many ((a,b)::(a,b)::w) m
    r - B / (2:ℝ)^m ≤ E v f d ∧ (level H d a = 0 → r ≤ E v f d) := by
  induction m generalizing d with
  | zero =>
    simp only [many, E, pow_zero, div_one]
    refine ⟨(sub_nonpos.mpr hr).trans (hf d), ?_⟩
    intro ha
    obtain ⟨_,hb,hs,ht⟩ := hd
    rw [ha,zero_add] at ht
    exact hpost d (fun _ _ => rfl) ⟨ha,hb,hs,ht⟩
  | succ m ih =>
    let v := many ((a,b)::(a,b)::w) m
    have aux (c : Bool) :
        r - B/(2:ℝ)^m/2 ≤ E ((a,b)::w) (E v f) (upd d (a,b) c) ∧
        (level H d a = 0 → r ≤ E ((a,b)::w) (E v f) (upd d (a,b) c)) := by
      obtain ⟨hot,hs⟩ := rest_hot hn d c hd
      have h := wash_hot hn hw hsize hot (E v f) r (B / (2:ℝ)^m) (by positivity)
        (fun y hy hr' => ih y hr' (fun z hz => hpost z (((pair_frame hn d c).1.trans hy).trans hz)))
      exact ⟨h.1,fun he => h.2 (hs he)⟩
    change r - B / (2:ℝ)^(m+1) ≤ E (((a,b)::(a,b)::w) ++ v) f d ∧
      (level H d a = 0 → r ≤ E (((a,b)::(a,b)::w) ++ v) f d)
    rw [E_append, E, pow_succ, ← div_div]
    constructor
    · linarith only [(aux true).1, (aux false).1]
    · intro he
      linarith only [(aux true).2 he,(aux false).2 he]

end Op2130

open Op2130

/-- Clearing two working sites by repeated out-and-back sweeps. -/
theorem op2130_path_storage_reset {n : ℕ} (H : ℤ) (a b : Fin n) (xs : List (Fin n))
    (hn : (a::b::xs).Nodup) (hc : Op2130.Chain (a::b::xs)) (L : ℕ) (hlen : xs.length = L) :
    ∃ v : Op2130.Word n, Op2130.Path v ∧ v.length ≤ 2*L + 1 + 10*L^2*(2*L+2) ∧
      ∀ (s : ℤ), |s| ≤ (L : ℤ) → ∀ d, Op2130.Hot H a b xs s d →
      ∀ (f : Op2130.St n → ℝ) (r : ℝ), r ≤ 5 * (L : ℝ)^2 → (∀ y, 0 ≤ f y) →
      (∀ y, Op2130.Fr (a::b::xs) d y → Op2130.Ready H a b xs s y → r ≤ f y) →
      r - 1/2 ≤ Op2130.E v f d := by
  obtain ⟨hadj,hc'⟩ := List.isChain_cons_cons.mp hc
  obtain ⟨w,hp,hl,hw⟩ := sweep H b xs (List.nodup_cons.mp hn).2 hc'
  let m := 10*L^2
  let u := (a,b)::(a,b)::w
  let v := many u m
  have hp1 : Path [(a,b)] := by simpa [Op2130.Path] using hadj
  have hp2 : Path u := hp1.cat (hp1.cat hp)
  obtain ⟨hvp,hvl,_⟩ := many_spec u hp2 m
  refine ⟨((a,b)::w) ++ v,(hp1.cat hp).cat hvp,?_,?_⟩
  · have hu : u.length ≤ 2*L+2 := by
      simp only [u, List.length_cons]; omega
    have hv : v.length ≤ m * (2*L+2) := hvl.le.trans (Nat.mul_le_mul_left m hu)
    rw [List.length_append,List.length_cons]
    have : w.length + 1 ≤ 2*L+1 := by omega
    exact Nat.add_le_add this hv
  intro s hsize d hd f r hr hf hpost
  have hs : |s| ≤ (xs.length : ℤ) := by rw [hlen]; exact hsize
  let B : ℝ := 5 * (L:ℝ)^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hsmall : B / (2 : ℝ)^m ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    have hm : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    apply le_trans _ hm
    dsimp only [m,B]
    push_cast
    nlinarith
  rw [E_append]
  have h := wash_hot hn hw hs hd (E v f) r (B/(2:ℝ)^m) (by positivity)
    (fun y hy hr' => retry hn hw hs f r B hB hr hf m y hr' (fun z hz => hpost z (hy.trans hz)))
  linarith only [h.1,hsmall]
