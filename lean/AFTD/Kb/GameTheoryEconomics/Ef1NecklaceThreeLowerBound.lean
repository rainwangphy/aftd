import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# ef1_necklace_three_lower_bound

Topic: fair_division   Node: 822b0853e0a1

Provenance: formalization of a published result. Source: Joshua Wicoff, The sharp cut bound for fair EF1 necklace splitting among three recipients, preprint of 30 December 2026, hexagonmath.org, reported in discussion 7 of the aftd-platform repository. Theorems 1 and 2 (the lower bound, without the refinement to distinct values).

For every k ≥ 2 there is an open necklace whose beads have k colors, with the number of beads of each color divisible by 3, and a nonnegative real value for each bead, such that every assignment of the beads to three recipients that is fair for every color and EF1 for these values has at least 2(k+1)+1 cuts between consecutive beads.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace NeckLB

inductive O | a | b | c
  deriving DecidableEq

def cs : O → O → ℕ
  | .a, .a => 0 | .b, .b => 0 | .c, .c => 0 | _, _ => 1

def nd (r : ℕ) : ℕ := bif Nat.ble 6 r then 0 else 1

def need : O → ℕ → ℕ → ℕ → ℕ
  | .a, _, y, z => nd y + nd z
  | .b, x, _, z => nd x + nd z
  | .c, x, y, _ => nd x + nd y

def mx (m w : ℕ) : ℕ := bif Nat.ble m w then w else m

def go (K : ℕ) (fin : O → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → O → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], l, k, r0, r1, r2, s0, s1, s2, m0, m1, m2 =>
      bif Nat.beq r0 6 && (Nat.beq r1 6 && Nat.beq r2 6) then fin l k s0 s1 s2 m0 m1 m2 else true
  | w :: vs, l, k, r0, r1, r2, s0, s1, s2, m0, m1, m2 =>
      bif Nat.ble (k + need l r0 r1 r2) K && (Nat.ble r0 6 && (Nat.ble r1 6 && Nat.ble r2 6)) then
        go K fin vs .a (k + cs l .a) (r0 + 1) r1 r2 (s0 + w) s1 s2 (mx m0 w) m1 m2 &&
        (go K fin vs .b (k + cs l .b) r0 (r1 + 1) r2 s0 (s1 + w) s2 m0 (mx m1 w) m2 &&
         go K fin vs .c (k + cs l .c) r0 r1 (r2 + 1) s0 s1 (s2 + w) m0 m1 (mx m2 w))
      else true

/-- EF1 fails for bundle totals `s` and largest values `m`. -/
def bad (_ : O) (_ : ℕ) (s0 s1 s2 m0 m1 m2 : ℕ) : Bool :=
  !(Nat.ble s1 (s0 + m1) && (Nat.ble s2 (s0 + m2) && (Nat.ble s0 (s1 + m0) &&
    (Nat.ble s2 (s1 + m2) && (Nat.ble s0 (s2 + m0) && Nat.ble s1 (s2 + m1))))))

def redT : List ℕ := [50,50,50,50,50,0,0,0,12,0,0,0,1,8,0,1,50]
def blue : List ℕ := [1,0,0,8,1,0,0,0,12,0,0,0,50,50,50,50,50,50]

def leafR (l : O) (k s0 s1 s2 m0 m1 m2 : ℕ) : Bool :=
  go 6 bad blue l k 0 0 0 s0 s1 s2 m0 m1 m2

theorem chk_a : go 4 leafR redT .a 0 1 0 0 50 0 0 50 0 0 = true := by decide +kernel
theorem chk_b : go 4 leafR redT .b 0 0 1 0 0 50 0 0 50 0 = true := by decide +kernel
theorem chk_c : go 4 leafR redT .c 0 0 0 1 0 0 50 0 0 50 = true := by decide +kernel

section spec
variable (τ : ℕ → O) (vn : ℕ → ℕ)

def C (x : O) : List ℕ → ℕ
  | [] => 0
  | i :: l => (if τ i = x then 1 else 0) + C x l
def S (x : O) : List ℕ → ℕ
  | [] => 0
  | i :: l => (if τ i = x then vn i else 0) + S x l
def mm (x : O) : ℕ → List ℕ → ℕ
  | m, [] => m
  | m, i :: l => mm x (if τ i = x then mx m (vn i) else m) l
def cut : O → List ℕ → ℕ
  | _, [] => 0
  | o, i :: l => cs o (τ i) + cut (τ i) l
def lst : O → List ℕ → O
  | o, [] => o
  | _, i :: l => lst (τ i) l

lemma mx_eq (m w : ℕ) : mx m w = max m w := by
  unfold mx; cases h : Nat.ble m w
  · have : ¬ m ≤ w := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    simp only [cond_false]; omega
  · have := Nat.le_of_ble_eq_true h
    simp only [cond_true]; omega

lemma nd_eq (r : ℕ) : nd r = if 6 ≤ r then 0 else 1 := by
  unfold nd; cases h : Nat.ble 6 r
  · have : ¬ 6 ≤ r := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    simp [this]
  · have := Nat.le_of_ble_eq_true h
    simp [this]

lemma need_le (l : List ℕ) : ∀ (o : O) (r0 r1 r2 : ℕ), r0 + C τ .a l = 6 → r1 + C τ .b l = 6 →
    r2 + C τ .c l = 6 → need o r0 r1 r2 ≤ cut τ o l := by
  induction l with
  | nil => intro o r0 r1 r2 h0 h1 h2; simp only [C, Nat.add_zero] at h0 h1 h2; subst h0 h1 h2
           cases o <;> simp [need, nd_eq, cut]
  | cons i l ih =>
    intro o r0 r1 r2 h0 h1 h2
    simp only [C] at h0 h1 h2
    cases hi : τ i <;> rw [hi] at h0 h1 h2 <;> simp at h0 h1 h2
    · have := ih .a (r0+1) r1 r2 (by omega) h1 h2
      simp only [cut, hi]; revert this
      cases o <;> simp only [need, nd_eq, cs] <;> split_ifs <;> omega
    · have := ih .b r0 (r1+1) r2 h0 (by omega) h2
      simp only [cut, hi]; revert this
      cases o <;> simp only [need, nd_eq, cs] <;> split_ifs <;> omega
    · have := ih .c r0 r1 (r2+1) h0 h1 (by omega)
      simp only [cut, hi]; revert this
      cases o <;> simp only [need, nd_eq, cs] <;> split_ifs <;> omega

lemma go_sound (K : ℕ) (fin : O → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (l : List ℕ) :
    ∀ (o : O) (k r0 r1 r2 s0 s1 s2 m0 m1 m2 : ℕ),
    go K fin (l.map vn) o k r0 r1 r2 s0 s1 s2 m0 m1 m2 = true → k + cut τ o l ≤ K →
    r0 + C τ .a l = 6 → r1 + C τ .b l = 6 → r2 + C τ .c l = 6 →
    fin (lst τ o l) (k + cut τ o l) (s0 + S τ vn .a l) (s1 + S τ vn .b l) (s2 + S τ vn .c l)
      (mm τ vn .a m0 l) (mm τ vn .b m1 l) (mm τ vn .c m2 l) = true := by
  induction l with
  | nil =>
    intro o k r0 r1 r2 s0 s1 s2 m0 m1 m2 h _ h0 h1 h2
    simp only [C, Nat.add_zero] at h0 h1 h2; subst h0 h1 h2
    simpa [go, lst, cut, S, mm] using h
  | cons i l ih =>
    intro o k r0 r1 r2 s0 s1 s2 m0 m1 m2 h hk h0 h1 h2
    have hn := need_le τ (i :: l) o r0 r1 r2 h0 h1 h2
    have e : (Nat.ble (k + need o r0 r1 r2) K && (Nat.ble r0 6 && (Nat.ble r1 6 && Nat.ble r2 6))) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [List.map_cons, go, e, cond_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, hb, hc⟩ := h
    simp only [C] at h0 h1 h2
    simp only [cut] at hk
    cases hi : τ i <;> rw [hi] at h0 h1 h2 hk <;> simp at h0 h1 h2
    · have := ih _ _ _ _ _ _ _ _ _ _ _ ha (by omega) (by omega) h1 h2
      simpa [lst, cut, S, mm, hi, Nat.add_assoc] using this
    · have := ih _ _ _ _ _ _ _ _ _ _ _ hb (by omega) h0 (by omega) h2
      simpa [lst, cut, S, mm, hi, Nat.add_assoc] using this
    · have := ih _ _ _ _ _ _ _ _ _ _ _ hc (by omega) h0 h1 (by omega)
      simpa [lst, cut, S, mm, hi, Nat.add_assoc] using this
end spec
end NeckLB

namespace NeckLB
open Finset

section core
variable (τ : ℕ → O) (vn : ℕ → ℕ)

lemma C_append (x : O) (l l' : List ℕ) : C τ x (l ++ l') = C τ x l + C τ x l' := by
  induction l with
  | nil => simp [C]
  | cons i l ih => simp only [List.cons_append, C, ih]; omega
lemma S_append (x : O) (l l' : List ℕ) : S τ vn x (l ++ l') = S τ vn x l + S τ vn x l' := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [List.cons_append, S, ih]; omega
lemma mm_append (x : O) (l l' : List ℕ) : ∀ m, mm τ vn x m (l ++ l') = mm τ vn x (mm τ vn x m l) l' := by
  induction l with
  | nil => intro m; simp [mm]
  | cons i l ih => intro m; simp only [List.cons_append, mm, ih]
lemma cut_append (l l' : List ℕ) : ∀ o, cut τ o (l ++ l') = cut τ o l + cut τ (lst τ o l) l' := by
  induction l with
  | nil => intro o; simp [cut, lst]
  | cons i l ih => intro o; simp only [List.cons_append, cut, lst, ih]; omega
lemma le_mm (x : O) (l : List ℕ) : ∀ m, m ≤ mm τ vn x m l := by
  induction l with
  | nil => intro m; simp [mm]
  | cons i l ih =>
    intro m; simp only [mm]
    refine le_trans ?_ (ih _)
    split_ifs
    · rw [mx_eq]; exact le_max_left _ _
    · exact le_rfl
lemma val_le_mm (x : O) (l : List ℕ) : ∀ m, ∀ i ∈ l, τ i = x → vn i ≤ mm τ vn x m l := by
  induction l with
  | nil => intro m i hi; simp at hi
  | cons j l ih =>
    intro m i hi hx; simp only [mm]
    rcases List.mem_cons.1 hi with rfl | hi
    · refine le_trans ?_ (le_mm τ vn x l _)
      rw [if_pos hx, mx_eq]; exact le_max_right _ _
    · exact ih _ i hi hx

lemma core (h0 : vn 0 = 50) (hR : (List.range' 1 17).map vn = redT)
    (hB : (List.range' 18 18).map vn = blue)
    (cR : ∀ x, C τ x (List.range' 0 18) = 6) (cB : ∀ x, C τ x (List.range' 18 18) = 6)
    (ef : ∀ x y, S τ vn y (List.range' 0 36) ≤ S τ vn x (List.range' 0 36) + mm τ vn y 0 (List.range' 0 36)) :
    7 ≤ cut τ (τ 0) (List.range' 1 35) := by
  by_contra hlt
  have e1 : List.range' 0 18 = 0 :: List.range' 1 17 := rfl
  have e2 : List.range' 0 36 = 0 :: (List.range' 1 17 ++ List.range' 18 18) := rfl
  have e3 : List.range' 1 35 = List.range' 1 17 ++ List.range' 18 18 := rfl
  rw [e3, cut_append] at hlt
  rw [e1] at cR
  rw [e2] at ef
  generalize List.range' 1 17 = R at *
  generalize List.range' 18 18 = B at *
  have hb : ∀ o, 2 ≤ cut τ o B := by
    intro o
    have := need_le τ B o 0 0 0 (by simp [cB]) (by simp [cB]) (by simp [cB])
    have h2 : need o 0 0 0 = 2 := by cases o <;> rfl
    omega
  have hb' := hb (lst τ (τ 0) R)
  have ca := cR .a
  have cb := cR .b
  have cc := cR .c
  simp only [C] at ca cb cc
  have key : ∀ (s0 s1 s2 m0 m1 m2 : ℕ) , 
      leafR (lst τ (τ 0) R) (0 + cut τ (τ 0) R) s0 s1 s2 m0 m1 m2 = true →
      bad .a 0 (s0 + S τ vn .a B) (s1 + S τ vn .b B) (s2 + S τ vn .c B)
        (mm τ vn .a m0 B) (mm τ vn .b m1 B) (mm τ vn .c m2 B) = true := by
    intro s0 s1 s2 m0 m1 m2 h
    unfold leafR at h
    rw [← hB] at h
    exact go_sound τ vn 6 bad B _ _ _ _ _ _ _ _ _ _ _ h (by omega)
      (by simp [cB]) (by simp [cB]) (by simp [cB])
  have fin : ∀ s0 s1 s2 m0 m1 m2 : ℕ, bad .a 0 s0 s1 s2 m0 m1 m2 = true →
      s1 ≤ s0 + m1 → s2 ≤ s0 + m2 → s0 ≤ s1 + m0 → s2 ≤ s1 + m2 → s0 ≤ s2 + m0 → s1 ≤ s2 + m1 → False := by
    intro s0 s1 s2 m0 m1 m2 h a1 a2 a3 a4 a5 a6
    simp [bad, Nat.ble_eq_true_of_le a1, Nat.ble_eq_true_of_le a2, Nat.ble_eq_true_of_le a3,
      Nat.ble_eq_true_of_le a4, Nat.ble_eq_true_of_le a5, Nat.ble_eq_true_of_le a6] at h
  have ab := ef .a .b
  have ac := ef .a .c
  have ba := ef .b .a
  have bc := ef .b .c
  have ca' := ef .c .a
  have cb' := ef .c .b
  simp only [S, mm, S_append, mm_append, h0, mx_eq] at ab ac ba bc ca' cb'
  have hk : 0 + cut τ (τ 0) R ≤ 4 := by omega
  cases hz : τ 0 <;> rw [hz] at ca cb cc hk key ab ac ba bc ca' cb' <;>
    simp at ca cb cc ab ac ba bc ca' cb'
  · have g := go_sound τ vn 4 leafR R .a 0 1 0 0 50 0 0 50 0 0 (by rw [hR]; exact chk_a) hk
      (by omega) (by omega) (by omega)
    refine fin _ _ _ _ _ _ (key _ _ _ _ _ _ g) ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · have g := go_sound τ vn 4 leafR R .b 0 0 1 0 0 50 0 0 50 0 (by rw [hR]; exact chk_b) hk
      (by omega) (by omega) (by omega)
    refine fin _ _ _ _ _ _ (key _ _ _ _ _ _ g) ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · have g := go_sound τ vn 4 leafR R .c 0 0 0 1 0 0 50 0 0 50 (by rw [hR]; exact chk_c) hk
      (by omega) (by omega) (by omega)
    refine fin _ _ _ _ _ _ (key _ _ _ _ _ _ g) ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

lemma C_range (x : O) (n : ℕ) : ∀ a, C τ x (List.range' a n) = ∑ i ∈ range n, if τ (a + i) = x then 1 else 0 := by
  induction n with
  | zero => intro a; simp [C]
  | succ n ih =>
    intro a
    rw [List.range'_succ, C, ih, Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 3; omega
lemma S_range (x : O) (n : ℕ) : ∀ a, S τ vn x (List.range' a n) = ∑ i ∈ range n, if τ (a + i) = x then vn (a + i) else 0 := by
  induction n with
  | zero => intro a; simp [S]
  | succ n ih =>
    intro a
    rw [List.range'_succ, S, ih, Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have : a + 1 + i = a + (i + 1) := by omega
    rw [this]
lemma cs_eq (x y : O) : cs x y = if x = y then 0 else 1 := by cases x <;> cases y <;> rfl
lemma cut_range (n : ℕ) : ∀ a, cut τ (τ a) (List.range' (a + 1) n)
    = ∑ i ∈ range n, if τ (a + i) = τ (a + i + 1) then 0 else 1 := by
  induction n with
  | zero => intro a; simp [cut]
  | succ n ih =>
    intro a
    rw [List.range'_succ, cut, ih, Finset.sum_range_succ', Nat.add_zero, Nat.add_comm, cs_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have : a + 1 + i = a + (i + 1) := by omega
    rw [this]
end core

lemma block_sum (f : ℕ → ℕ) (m : ℕ) : ∑ i ∈ range (36 + 3 * m), f i =
    ∑ i ∈ range 36, f i + ∑ j ∈ range m, (f (36 + 3 * j) + f (36 + 3 * j + 1) + f (36 + 3 * j + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : 36 + 3 * (m + 1) = 36 + 3 * m + 1 + 1 + 1 := by ring
    rw [this, sum_range_succ f, sum_range_succ f, sum_range_succ f, ih, sum_range_succ _ m]
    simp only [Nat.add_assoc]

def colN (i : ℕ) : ℕ := if i < 18 then 0 else if i < 36 then 1 else 2 + (i - 36) / 3
def valN (i : ℕ) : ℕ := (50 :: (redT ++ blue)).getD i 0

lemma colN_lt {m i : ℕ} (h : i < 36 + 3 * m) : colN i < m + 2 := by
  unfold colN; split_ifs <;> omega

lemma colN_red {i : ℕ} (h : i < 18) : colN i = 0 := by simp only [colN]; split_ifs; rfl
lemma colN_blue {i : ℕ} (h : i < 18) : colN (18 + i) = 1 := by
  simp only [colN]; split_ifs <;> omega

lemma colN_block (j : ℕ) : colN (36 + 3 * j) = 2 + j ∧ colN (36 + 3 * j + 1) = 2 + j ∧
    colN (36 + 3 * j + 2) = 2 + j := by
  unfold colN; refine ⟨?_, ?_, ?_⟩ <;> rw [if_neg (by omega), if_neg (by omega)] <;> omega

lemma valN_big {i : ℕ} (h : 36 ≤ i) : valN i = 0 := by
  unfold valN; rw [List.getD_eq_default]; simpa [redT, blue] using h

/-- The necklace: Wicoff's 36 beads followed by `m` triples of worthless beads in new colors. -/
def col (m : ℕ) (i : Fin (36 + 3 * m)) : Fin (m + 2) := ⟨colN i, colN_lt i.2⟩
def val (m : ℕ) (i : Fin (36 + 3 * m)) : ℝ := (valN i : ℝ)

def enc : Fin 3 → O := ![.a, .b, .c]
lemma enc_inj : Function.Injective enc := by decide
lemma enc_surj : ∀ x, ∃ o, enc o = x := by intro x; cases x; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

def ext {n : ℕ} (σ : Fin n → Fin 3) (i : ℕ) : Fin 3 := if h : i < n then σ ⟨i, h⟩ else 0
lemma ext_val {n : ℕ} (σ : Fin n → Fin 3) (i : Fin n) : ext σ i = σ i := by simp [ext]

lemma col_dvd (m : ℕ) (c : Fin (m + 2)) : 3 ∣ (univ.filter fun i => col m i = c).card := by
  have : (univ.filter fun i => col m i = c).card = ∑ i ∈ range (36 + 3 * m), if colN i = c then 1 else 0 := by
    rw [card_filter, Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    simp [col, Fin.ext_iff]
  rw [this, block_sum]
  refine dvd_add ?_ (dvd_sum fun j _ => ?_)
  · have : ∑ i ∈ range 36, (if colN i = c then 1 else 0) = ∑ i ∈ range (18 + 18), (if colN i = c then 1 else 0) := rfl
    rw [this, sum_range_add]
    have a1 : ∑ i ∈ range 18, (if colN i = (c : ℕ) then 1 else 0) = ∑ i ∈ range 18, (if 0 = (c : ℕ) then 1 else 0) :=
      sum_congr rfl fun i hi => by rw [colN_red (mem_range.1 hi)]
    have a2 : ∑ i ∈ range 18, (if colN (18 + i) = (c : ℕ) then 1 else 0) = ∑ i ∈ range 18, (if 1 = (c : ℕ) then 1 else 0) :=
      sum_congr rfl fun i hi => by
        rw [colN_blue (mem_range.1 hi)]
    rw [a1, a2, sum_const, sum_const, card_range]
    exact dvd_add (dvd_mul_of_dvd_left (by norm_num) _) (dvd_mul_of_dvd_left (by norm_num) _)
  · obtain ⟨h1, h2, h3⟩ := colN_block j
    rw [h1, h2, h3]; split_ifs <;> norm_num

theorem lower (m : ℕ) (σ : Fin (36 + 3 * m) → Fin 3)
    (hf : is_fair_necklace_splitting (col m) σ) (he : is_ef1_necklace_splitting (val m) σ) :
    2 * m + 7 ≤ open_necklace_cuts σ := by
  set s := ext σ with hs
  set τ : ℕ → O := fun i => enc (s i) with hτ
  have τe : ∀ i o, τ i = enc o ↔ s i = o := fun i o => enc_inj.eq_iff
  -- color counts
  have cnt : ∀ (o : Fin 3) (c : Fin (m + 2)), ((bundle_of σ o).filter fun i => col m i = c).card =
      ∑ i ∈ range (36 + 3 * m), if s i = o ∧ colN i = c then 1 else 0 := by
    intro o c
    rw [bundle_of, filter_filter, card_filter, Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [hs, ext_val]; simp [col, Fin.ext_iff]
  have hfair : ∀ (o o' : Fin 3) (c : Fin (m + 2)),
      ∑ i ∈ range (36 + 3 * m), (if s i = o ∧ colN i = c then 1 else 0) =
      ∑ i ∈ range (36 + 3 * m), (if s i = o' ∧ colN i = c then 1 else 0) := by
    intro o o' c; rw [← cnt, ← cnt]; exact hf o o' c
  have tot : ∀ a n, C τ .a (List.range' a n) + C τ .b (List.range' a n) + C τ .c (List.range' a n) = n := by
    intro a n
    rw [C_range, C_range, C_range, ← sum_add_distrib, ← sum_add_distrib]
    have : ∀ i ∈ range n, ((if τ (a + i) = .a then 1 else 0) + (if τ (a + i) = .b then 1 else 0) +
        (if τ (a + i) = .c then 1 else 0) : ℕ) = 1 := by
      intro i _; cases τ (a + i) <;> simp
    rw [sum_congr rfl this]; simp
  have red : ∀ o, ∑ i ∈ range (36 + 3 * m), (if s i = o ∧ colN i = 0 then 1 else 0) = C τ (enc o) (List.range' 0 18) := by
    intro o
    rw [block_sum, C_range]
    have z : ∑ j ∈ range m, ((if s (36 + 3 * j) = o ∧ colN (36 + 3 * j) = 0 then 1 else 0) +
        (if s (36 + 3 * j + 1) = o ∧ colN (36 + 3 * j + 1) = 0 then 1 else 0) +
        (if s (36 + 3 * j + 2) = o ∧ colN (36 + 3 * j + 2) = 0 then 1 else 0)) = 0 :=
      sum_eq_zero fun j _ => by obtain ⟨h1, h2, h3⟩ := colN_block j; rw [h1, h2, h3]; simp
    rw [z, show range 36 = range (18 + 18) from rfl, sum_range_add]
    have z2 : ∑ i ∈ range 18, (if s (18 + i) = o ∧ colN (18 + i) = 0 then 1 else 0) = 0 :=
      sum_eq_zero fun i hi => by
        rw [colN_blue (mem_range.1 hi)]; simp
    rw [z2]; simp only [Nat.add_zero]
    refine sum_congr rfl fun i hi => ?_
    simp [τe, colN_red (mem_range.1 hi)]
  have blu : ∀ o, ∑ i ∈ range (36 + 3 * m), (if s i = o ∧ colN i = 1 then 1 else 0) = C τ (enc o) (List.range' 18 18) := by
    intro o
    rw [block_sum, C_range]
    have z : ∑ j ∈ range m, ((if s (36 + 3 * j) = o ∧ colN (36 + 3 * j) = 1 then 1 else 0) +
        (if s (36 + 3 * j + 1) = o ∧ colN (36 + 3 * j + 1) = 1 then 1 else 0) +
        (if s (36 + 3 * j + 2) = o ∧ colN (36 + 3 * j + 2) = 1 then 1 else 0)) = 0 :=
      sum_eq_zero fun j _ => by
        obtain ⟨h1, h2, h3⟩ := colN_block j; rw [h1, h2, h3]
        have : ¬ 2 + j = 1 := by omega
        simp [this]
    rw [z, show range 36 = range (18 + 18) from rfl, sum_range_add]
    have z2 : ∑ i ∈ range 18, (if s i = o ∧ colN i = 1 then 1 else 0) = 0 :=
      sum_eq_zero fun i hi => by
        rw [colN_red (mem_range.1 hi)]; simp
    rw [z2]; simp only [Nat.add_zero, Nat.zero_add]
    refine sum_congr rfl fun i hi => ?_
    simp [τe, colN_blue (mem_range.1 hi)]
  have cR : ∀ x, C τ x (List.range' 0 18) = 6 := by
    have h1 := hfair 0 1 ⟨0, by omega⟩
    have h2 := hfair 0 2 ⟨0, by omega⟩
    simp only [red] at h1 h2
    have h3 := tot 0 18
    change C τ .a _ = C τ .b _ at h1
    change C τ .a _ = C τ .c _ at h2
    intro x; cases x <;> omega
  have cB : ∀ x, C τ x (List.range' 18 18) = 6 := by
    have h1 := hfair 0 1 ⟨1, by omega⟩
    have h2 := hfair 0 2 ⟨1, by omega⟩
    simp only [blu] at h1 h2
    have h3 := tot 18 18
    change C τ .a _ = C τ .b _ at h1
    change C τ .a _ = C τ .c _ at h2
    intro x; cases x <;> omega
  -- values
  have sumv : ∀ o, ∑ i ∈ bundle_of σ o, val m i = (S τ valN (enc o) (List.range' 0 36) : ℝ) := by
    intro o
    have h1 : S τ valN (enc o) (List.range' 0 36) = ∑ i ∈ range (36 + 3 * m), if s i = o then valN i else 0 := by
      rw [block_sum, S_range]
      have z : ∑ j ∈ range m, ((if s (36 + 3 * j) = o then valN (36 + 3 * j) else 0) +
          (if s (36 + 3 * j + 1) = o then valN (36 + 3 * j + 1) else 0) +
          (if s (36 + 3 * j + 2) = o then valN (36 + 3 * j + 2) else 0)) = 0 :=
        sum_eq_zero fun j _ => by
          rw [valN_big (by omega), valN_big (by omega), valN_big (by omega)]; simp
      rw [z]; simp [τe]
    rw [h1, bundle_of, sum_filter, Finset.sum_range]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [hs, ext_val]; rfl
  have ef : ∀ x y, S τ valN y (List.range' 0 36) ≤ S τ valN x (List.range' 0 36) + mm τ valN y 0 (List.range' 0 36) := by
    intro x y
    obtain ⟨i, rfl⟩ := enc_surj x
    obtain ⟨j, rfl⟩ := enc_surj y
    rcases he i j with h | ⟨g, hg, h⟩
    · rw [sumv, sumv] at h
      have h' : S τ valN (enc j) (List.range' 0 36) ≤ S τ valN (enc i) (List.range' 0 36) := by exact_mod_cast h
      omega
    · have hsum := Finset.sum_erase_add (bundle_of σ j) (val m) hg
      rw [sumv] at h hsum
      have hgj : s g = j := by
        rw [hs, ext_val]; simpa [bundle_of] using hg
      have hm : valN g ≤ mm τ valN (enc j) 0 (List.range' 0 36) := by
        by_cases hlt : (g : ℕ) < 36
        · exact val_le_mm τ valN _ _ 0 g (by simp [List.mem_range'_1, hlt]) ((τe _ _).2 hgj)
        · rw [valN_big (by omega)]; exact Nat.zero_le _
      have h2 : (S τ valN (enc j) (List.range' 0 36) : ℝ) ≤ S τ valN (enc i) (List.range' 0 36) + valN g := by
        rw [← hsum]; exact add_le_add h (le_of_eq rfl)
      have h3 : S τ valN (enc j) (List.range' 0 36) ≤ S τ valN (enc i) (List.range' 0 36) + valN g := by exact_mod_cast h2
      omega
  have h7 := core τ valN rfl rfl rfl cR cB ef
  rw [cut_range τ 35 0] at h7
  -- triples
  have trip : ∀ j < m, s (36 + 3 * j) ≠ s (36 + 3 * j + 1) ∧ s (36 + 3 * j + 1) ≠ s (36 + 3 * j + 2) := by
    intro j hj
    have one : ∀ o, ∑ i ∈ range (36 + 3 * m), (if s i = o ∧ colN i = 2 + j then 1 else 0) =
        (if s (36 + 3 * j) = o then 1 else 0) + (if s (36 + 3 * j + 1) = o then 1 else 0) +
        (if s (36 + 3 * j + 2) = o then 1 else 0) := by
      intro o
      rw [block_sum]
      have z : ∑ i ∈ range 36, (if s i = o ∧ colN i = 2 + j then 1 else 0) = 0 :=
        sum_eq_zero fun i hi => by
          have := mem_range.1 hi
          have : ¬ colN i = 2 + j := by unfold colN; split_ifs <;> omega
          simp [this]
      rw [z, Nat.zero_add, sum_eq_single j]
      · obtain ⟨h1, h2, h3⟩ := colN_block j; rw [h1, h2, h3]; simp
      · intro b _ hb
        obtain ⟨h1, h2, h3⟩ := colN_block b; rw [h1, h2, h3]
        simp [hb]
      · intro h; exact absurd (mem_range.2 hj) h
    have h1 := hfair 0 1 ⟨2 + j, by omega⟩
    have h2 := hfair 0 2 ⟨2 + j, by omega⟩
    simp only [one] at h1 h2
    clear one
    generalize s (36 + 3 * j) = x at *
    generalize s (36 + 3 * j + 1) = y at *
    generalize s (36 + 3 * j + 2) = z at *
    revert h1 h2; revert x y z; decide
  have hc : open_necklace_cuts σ = ∑ i ∈ range (36 + 3 * m),
      if i + 1 < 36 + 3 * m ∧ s i ≠ s (i + 1) then 1 else 0 := by
    rw [open_necklace_cuts, card_filter, Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) + 1 < 36 + 3 * m
    · have h' : s (i + 1) = σ ⟨i + 1, h⟩ := by simp [hs, ext, h]
      rw [hs, ext_val, ← hs, h']; simp [h]
    · simp [h]
  rw [hc, block_sum]
  have b1 : 7 ≤ ∑ i ∈ range 36, (if i + 1 < 36 + 3 * m ∧ s i ≠ s (i + 1) then 1 else 0) := by
    refine le_trans h7 ?_
    rw [show range 36 = range (35 + 1) from rfl, sum_range_succ _ 35]
    refine le_trans (sum_le_sum fun i hi => ?_) (Nat.le_add_right _ _)
    have := mem_range.1 hi
    have e1 : (τ (0 + i) = τ (0 + i + 1)) ↔ s i = s (i + 1) := by rw [Nat.zero_add]; exact enc_inj.eq_iff
    by_cases hq : s i = s (i + 1)
    · rw [if_pos (e1.2 hq)]; exact Nat.zero_le _
    · rw [if_neg (fun h => hq (e1.1 h)), if_pos ⟨by omega, hq⟩]
  have b2 : 2 * m ≤ ∑ j ∈ range m, ((if 36 + 3 * j + 1 < 36 + 3 * m ∧ s (36 + 3 * j) ≠ s (36 + 3 * j + 1) then 1 else 0) +
      (if 36 + 3 * j + 1 + 1 < 36 + 3 * m ∧ s (36 + 3 * j + 1) ≠ s (36 + 3 * j + 1 + 1) then 1 else 0) +
      (if 36 + 3 * j + 2 + 1 < 36 + 3 * m ∧ s (36 + 3 * j + 2) ≠ s (36 + 3 * j + 2 + 1) then 1 else 0)) := by
    have : ∑ j ∈ range m, 2 = 2 * m := by simp [mul_comm]
    rw [← this]
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    obtain ⟨t1, t2⟩ := trip j hj
    rw [if_pos ⟨by omega, t1⟩, if_pos ⟨by omega, t2⟩]; omega
  omega
end NeckLB

theorem ef1_necklace_three_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (color : Fin n → Fin k) (v : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧
      (∀ c, 3 ∣ (Finset.univ.filter fun i => color i = c).card) ∧
      ∀ σ : Fin n → Fin 3, is_fair_necklace_splitting color σ → is_ef1_necklace_splitting v σ →
        2 * (k + 1) + 1 ≤ open_necklace_cuts σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨36 + 3 * m, NeckLB.col m, NeckLB.val m, fun i => Nat.cast_nonneg _, NeckLB.col_dvd m, ?_⟩
  intro σ hf he
  have := NeckLB.lower m σ hf he
  omega
