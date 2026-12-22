import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# not_condorcet_dimension_le_three

Topic: social_choice   Node: e811df10109e

Provenance: formalization of a published result. Source: Elections with Condorcet Dimension 4 (hexagon:2611.00898v1, November 2026), Propositions 4 and 5: A_2 > 2/3 and A_3 >= (1 + 3 A_2)/6 > 1/2

It is not true that every election with at least one voter has a Condorcet winning set of at most three candidates: there is a finite election with strict rankings in which, for every set S of at most three candidates, some candidate outside S is ranked above every member of S by at least half of the voters. So the Condorcet dimension of an election can exceed 3.
-/

/-- A finite weighted election with possibly tied ballots: smaller `rk` is better. -/
structure TiedElection where
  V : Type
  C : Type
  O : Type
  [fV : Fintype V]
  [fC : Fintype C]
  [nC : Nonempty C]
  [lO : LinearOrder O]
  w : V → ℕ
  rk : V → C → O
  pos : 0 < ∑ v, w v
attribute [instance] TiedElection.fV TiedElection.fC TiedElection.nC TiedElection.lO
namespace TiedElection
def tot (e : TiedElection) : ℕ := ∑ v, e.w v
open scoped Classical in
noncomputable def mass (e : TiedElection) (A : e.V → Prop) : ℕ := ∑ v, if A v then e.w v else 0

theorem mass_mono (e : TiedElection) {A B : e.V → Prop} (h : ∀ v, A v → B v) :
    e.mass A ≤ e.mass B := by
  classical
  unfold mass
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases a : A v
  · simp [a, h v a]
  · simp [a]

theorem mass_true (e : TiedElection) {A : e.V → Prop} (h : ∀ v, A v) : e.mass A = e.tot := by
  classical
  simp [mass, tot, h]

theorem mass_and (e : TiedElection) (A B : e.V → Prop) :
    e.mass A + e.mass B ≤ e.tot + e.mass (fun v => A v ∧ B v) := by
  classical
  unfold mass tot
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases a : A v <;> by_cases b : B v <;> simp [a, b]

/-- Every rival is beaten on `x/N` of the ballots and every two rivals together on `y/N`. -/
def Pairs (e : TiedElection) (N x y : ℕ) : Prop :=
  (∀ a, ∃ h, x * e.tot ≤ N * e.mass (fun v => e.rk v h < e.rk v a)) ∧
  (∀ a b, ∃ h, y * e.tot ≤ N * e.mass (fun v => e.rk v h < e.rk v a ∧ e.rk v h < e.rk v b))

/-- Any set of at most `k` rivals is beaten jointly, on a share `c i / N` when it has `i` members. -/
def Has (e : TiedElection) (k N : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ (s : Finset (Fin k)) (u : Fin k → e.C), ∃ h,
    c s.card * e.tot ≤ N * e.mass (fun v => ∀ j ∈ s, e.rk v h < e.rk v (u j))

def Beaten (e : TiedElection) (k N x : ℕ) : Prop :=
  ∀ u : Fin k → e.C, ∃ h, x * e.tot ≤ N * e.mass (fun v => ∀ j, e.rk v h < e.rk v (u j))

/-- `L + 1` cyclic clones of every candidate. -/
def clones (e : TiedElection) (L : ℕ) : TiedElection where
  V := e.V × Fin (L + 1)
  C := e.C × Fin (L + 1)
  O := e.O ×ₗ Fin (L + 1)
  w := fun v => e.w v.1
  rk := fun v c => toLex (e.rk v.1 c.1, c.2 + v.2)
  pos := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum]
    exact Nat.mul_pos (Nat.succ_pos _) e.pos

theorem clones_tot (e : TiedElection) (L : ℕ) : (e.clones L).tot = (L + 1) * e.tot := by
  unfold tot clones
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum]

theorem clones_pairs (e : TiedElection) {N y : ℕ} (L : ℕ)
    (h : ∀ a b, ∃ h, y * e.tot ≤ N * e.mass (fun v => e.rk v h < e.rk v a ∧ e.rk v h < e.rk v b)) :
    (e.clones L).Pairs ((L + 1) * N) (L * N) ((L + 1) * y) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨a, r⟩
    refine ⟨(a, r - 1), ?_⟩
    have key : L * e.tot ≤ (e.clones L).mass
        (fun v => (e.clones L).rk v (a, r - 1) < (e.clones L).rk v (a, r)) := by
      unfold mass tot
      change L * _ ≤ ∑ v : e.V × Fin (L + 1), _
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hle : ∀ s : Fin (L + 1), (if s ≠ -r then e.w v else 0) ≤
          @ite ℕ ((e.clones L).rk (v, s) (a, r - 1) < (e.clones L).rk (v, s) (a, r))
            (Classical.propDecidable _) ((e.clones L).w (v, s)) 0 := by
        intro s
        by_cases hs : s = -r
        · simp [hs]
        · have hne : r + s ≠ 0 := fun h0 => hs (eq_neg_of_add_eq_zero_right h0)
          have hlt : r - 1 + s < r + s := by
            rw [sub_add_eq_add_sub]
            exact Fin.sub_one_lt_iff.mpr (Fin.pos_of_ne_zero hne)
          have : (e.clones L).rk (v, s) (a, r - 1) < (e.clones L).rk (v, s) (a, r) :=
            Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hlt⟩)
          rw [if_pos hs, if_pos this]
          exact le_refl _
      refine le_trans ?_ (Finset.sum_le_sum fun s _ => hle s)
      rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp
    rw [clones_tot]
    calc L * N * ((L + 1) * e.tot) = (L + 1) * N * (L * e.tot) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ key
  · rintro ⟨a, r⟩ ⟨b, s⟩
    obtain ⟨c, hc⟩ := h a b
    refine ⟨(c, 0), ?_⟩
    have key : (L + 1) * e.mass (fun v => e.rk v c < e.rk v a ∧ e.rk v c < e.rk v b) ≤
        (e.clones L).mass (fun v => (e.clones L).rk v (c, 0) < (e.clones L).rk v (a, r) ∧
          (e.clones L).rk v (c, 0) < (e.clones L).rk v (b, s)) := by
      unfold mass
      change _ ≤ ∑ v : e.V × Fin (L + 1), _
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : e.rk v c < e.rk v a ∧ e.rk v c < e.rk v b
      · have : ∀ t : Fin (L + 1), (e.clones L).rk (v, t) (c, 0) < (e.clones L).rk (v, t) (a, r) ∧
            (e.clones L).rk (v, t) (c, 0) < (e.clones L).rk (v, t) (b, s) := fun t =>
          ⟨Prod.Lex.toLex_lt_toLex.mpr (Or.inl hv.1), Prod.Lex.toLex_lt_toLex.mpr (Or.inl hv.2)⟩
        rw [if_pos hv]
        simp only [this, and_self, if_true]
        simp [clones]
      · simp [hv]
    rw [clones_tot]
    calc (L + 1) * y * ((L + 1) * e.tot) = (L + 1) * (L + 1) * (y * e.tot) := by ring
      _ ≤ (L + 1) * (L + 1) * (N * _) := Nat.mul_le_mul_left _ hc
      _ = (L + 1) * N * ((L + 1) * _) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ key

/-- Credit of a challenger grade `x` against rival grades. -/
def credit {k : ℕ} (c : ℕ → ℕ) (x : ℕ) (y : Fin k → ℕ) : ℕ :=
  if ∃ j, y j < x then 0 else c (Finset.univ.filter fun j => y j = x).card

/-- The election of a grade table over an inner election: grade first, then the name chosen. -/
def table (e : TiedElection) {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [Nonempty G]
    (ω : I → ℕ) (hω : 0 < ∑ i, ω i) (g : I → G → ℕ) : TiedElection where
  V := I × e.V
  C := G × (I → e.C)
  O := ℕ ×ₗ e.O
  w := fun v => ω v.1 * e.w v.2
  rk := fun v c => toLex (g v.1 c.1, e.rk v.2 (c.2 v.1))
  pos := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact Nat.mul_pos hω e.pos

theorem table_beaten (e : TiedElection) {I G : Type} [Fintype I] [DecidableEq I] [Fintype G]
    [Nonempty G] (ω : I → ℕ) (hω : 0 < ∑ i, ω i) (g : I → G → ℕ) {k N : ℕ} {c : ℕ → ℕ} {x : ℕ}
    (he : e.Has k N c)
    (hx : ∀ t : Fin k → G, ∃ h, x * (∑ i, ω i) ≤ ∑ i, ω i * credit c (g i h) (fun j => g i (t j))) :
    (e.table ω hω g).Beaten k N x := by
  classical
  intro u
  obtain ⟨h, hh⟩ := hx (fun j => (u j).1)
  choose f hf using fun i => he (Finset.univ.filter fun j => g i (u j).1 = g i h) (fun j => (u j).2 i)
  refine ⟨(h, f), ?_⟩
  have htot : (e.table ω hω g).tot = (∑ i, ω i) * e.tot := by
    unfold tot table
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  let F : I × e.V → ℕ := fun q =>
    @ite _ (∀ j, (e.table ω hω g).rk q (h, f) < (e.table ω hω g).rk q (u j))
      (Classical.propDecidable _) (ω q.1 * e.w q.2) 0
  have key : ∀ i, ω i * credit c (g i h) (fun j => g i (u j).1) * e.tot ≤ N * ∑ v, F (i, v) := by
    intro i
    unfold credit
    split_ifs with hj
    · simp
    · have hj' : ∀ j, g i h ≤ g i (u j).1 := fun j => not_lt.mp fun hlt => hj ⟨j, hlt⟩
      have h5 : ω i * e.mass (fun v => ∀ j ∈ Finset.univ.filter fun j => g i (u j).1 = g i h,
          e.rk v (f i) < e.rk v ((u j).2 i)) ≤ ∑ v, F (i, v) := by
        unfold mass
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases h1 : ∀ j ∈ Finset.univ.filter fun j => g i (u j).1 = g i h,
          e.rk v (f i) < e.rk v ((u j).2 i)
        · have h2 : ∀ j, (e.table ω hω g).rk (i, v) (h, f) < (e.table ω hω g).rk (i, v) (u j) := by
            intro j
            apply Prod.Lex.toLex_lt_toLex.mpr
            rcases (hj' j).lt_or_eq with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, h1 j (by simp [heq])⟩
          rw [if_pos h1]
          exact le_of_eq (if_pos h2).symm
        · rw [if_neg h1]
          simp
      rw [Nat.mul_assoc]
      exact ((Nat.mul_le_mul_left (ω i) (hf i)).trans (Nat.mul_left_comm _ _ _).le).trans
        (Nat.mul_le_mul_left N h5)
  have hF : (e.table ω hω g).mass (fun v => ∀ j, (e.table ω hω g).rk v (h, f) <
      (e.table ω hω g).rk v (u j)) = ∑ i, ∑ v, F (i, v) :=
    Fintype.sum_prod_type F
  rw [htot, hF, Finset.mul_sum]
  calc x * ((∑ i, ω i) * e.tot) = x * (∑ i, ω i) * e.tot := by ring
    _ ≤ (∑ i, ω i * credit c (g i h) (fun j => g i (u j).1)) * e.tot := Nat.mul_le_mul_right _ hh
    _ = ∑ i, ω i * credit c (g i h) (fun j => g i (u j).1) * e.tot := by rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => key i

def cr (N x y : ℕ) (i : ℕ) : ℕ := if i = 0 then N else if i = 1 then x else if i = 2 then y
  else if i = 3 then 2 * y - N else 0

theorem Pairs.has {e : TiedElection} {N x y : ℕ} (h : e.Pairs N x y) {k : ℕ} (hk : k ≤ 3) :
    e.Has k N (cr N x y) := by
  classical
  intro s u
  have hs : s.card ≤ 3 := (Finset.card_le_univ s).trans (by simpa using hk)
  interval_cases hc : s.card
  · obtain rfl := Finset.card_eq_zero.mp hc
    refine ⟨Classical.arbitrary _, ?_⟩
    rw [e.mass_true (by simp)]
    simp [cr]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    obtain ⟨c, hc'⟩ := h.1 (u i)
    exact ⟨c, by simpa [cr] using hc'⟩
  · obtain ⟨i, j, -, rfl⟩ := Finset.card_eq_two.mp hc
    obtain ⟨c, hc'⟩ := h.2 (u i) (u j)
    exact ⟨c, by simpa [cr] using hc'⟩
  · obtain ⟨i, j, l, -, -, -, rfl⟩ := Finset.card_eq_three.mp hc
    obtain ⟨c, hc'⟩ := h.2 (u i) (u j)
    obtain ⟨d, hd⟩ := h.2 c (u l)
    refine ⟨d, ?_⟩
    have h1 := e.mass_and (fun v => e.rk v c < e.rk v (u i) ∧ e.rk v c < e.rk v (u j))
      (fun v => e.rk v d < e.rk v c ∧ e.rk v d < e.rk v (u l))
    have h2 : e.mass (fun v => (e.rk v c < e.rk v (u i) ∧ e.rk v c < e.rk v (u j)) ∧
        (e.rk v d < e.rk v c ∧ e.rk v d < e.rk v (u l))) ≤
        e.mass (fun v => ∀ t ∈ ({i, j, l} : Finset (Fin k)), e.rk v d < e.rk v (u t)) := by
      apply e.mass_mono
      rintro v ⟨⟨a1, a2⟩, a3, a4⟩ t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact a3.trans a1
      · exact a3.trans a2
      · exact a4
    have h3 := Nat.mul_le_mul_left N (h1.trans (Nat.add_le_add_left h2 _))
    change (2 * y - N) * e.tot ≤ _
    rw [Nat.sub_mul]
    rw [Nat.mul_add, Nat.mul_add] at h3
    rw [Nat.sub_le_iff_le_add]
    linarith

def pairWord : Fin 3 → Fin 12 → ℕ :=
  ![![5,0,1,4,0,1,3,0,1,2,0,1], ![2,0,1,0,0,0,2,0,0,0,0,1], ![5,0,1,2,3,4,5,0,1,2,3,4]]
def pairWt (i : Fin 3 × Fin 12) : ℕ := ![64, 16, 1] i.1
def pairGr (i : Fin 3 × Fin 12) (t : Fin 12) : ℕ := pairWord i.1 (t + i.2)
def nWin (h a b : Fin 12) : ℕ := ∑ i, if pairGr i h ≤ min (pairGr i a) (pairGr i b) ∧
  ¬ (pairGr i a = pairGr i h ∧ pairGr i b = pairGr i h) then pairWt i else 0
def nTie (h a b : Fin 12) : ℕ := ∑ i, if pairGr i a = pairGr i h ∧ pairGr i b = pairGr i h
  then pairWt i else 0
theorem pairWt_sum : ∑ i, pairWt i = 972 := by decide +kernel
theorem pair_table : ∀ a b : Fin 12, ∃ h, nWin h a b + nTie h a b ≤ 972 ∧
    2 * 972 + 4 ≤ 3 * nWin h a b + 2 * nTie h a b := by decide +kernel

theorem pair_step (n : ℕ) (hn : n ≤ 648) (a b : Fin 12) : ∃ h,
    (3 * n + 3) * 972 ≤ ∑ i, pairWt i * credit (k := 2) (cr 2916 2915 (3 * n)) (pairGr i h)
      (fun j => pairGr i (![a, b] j)) := by
  obtain ⟨h, h1, h2⟩ := pair_table a b
  refine ⟨h, ?_⟩
  have key : 2915 * nWin h a b + 3 * n * nTie h a b ≤
      ∑ i, pairWt i * credit (k := 2) (cr 2916 2915 (3 * n)) (pairGr i h)
      (fun j => pairGr i (![a, b] j)) := by
    unfold nWin nTie
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    generalize pairWt i = w
    generalize pairGr i h = x
    have e0 : pairGr i (![a, b] 0) = pairGr i a := rfl
    have e1 : pairGr i (![a, b] 1) = pairGr i b := rfl
    unfold credit
    simp only [Fin.exists_fin_two, e0, e1, Finset.card_filter, Fin.sum_univ_two]
    generalize pairGr i a = y
    generalize pairGr i b = z
    by_cases ha : y = x <;> by_cases hb : z = x
    · simp [ha, hb, cr, Nat.mul_comm]
    · by_cases hz : z < x
      · have : ¬ x ≤ z := by omega
        simp [ha, hb, hz, this]
      · have : x ≤ z := by omega
        simp [ha, hb, hz, this, cr, Nat.mul_comm]
    · by_cases hz : y < x
      · have : ¬ x ≤ y := by omega
        simp [ha, hb, hz, this]
      · have : x ≤ y := by omega
        simp [ha, hb, hz, this, cr, Nat.mul_comm]
    · by_cases hz : y < x ∨ z < x
      · have : ¬ (x ≤ y ∧ x ≤ z) := by omega
        simp [ha, hb, hz, this]
      · have h3 : x ≤ y := by omega
        have h4 : x ≤ z := by omega
        simp [ha, hb, hz, h3, h4, cr]
        nlinarith
  refine le_trans ?_ key
  generalize nWin h a b = W at *
  generalize nTie h a b = T at *
  nlinarith [Nat.mul_le_mul_right (972 - T) hn, Nat.sub_add_cancel (show T ≤ 972 by omega)]

/-- Six types in two groups of three; the row of a group ranks it cyclically, the other group is tied on top. -/
def triGr (i : Fin 2 × Fin 3) (t : Fin 2 × Fin 3) : ℕ := if t.1 = i.1 then (t.2 + i.2 : Fin 3).val else 0
theorem tri_table : ∀ a b c : Fin 2 × Fin 3, ∃ h, 1458 * 6 ≤ ∑ i : Fin 2 × Fin 3,
    1 * credit (k := 3) (cr 2916 2915 1947) (triGr i h) (fun j => triGr i (![a, b, c] j)) := by
  decide +kernel

theorem pairs_clone {e : TiedElection} {n : ℕ} (he : e.Beaten 2 972 n) :
    (e.clones 2915).Pairs 2916 2915 (3 * n) := by
  have h := e.clones_pairs (N := 972) (y := n) 2915 (by
    intro a b
    obtain ⟨h, hh⟩ := he ![a, b]
    exact ⟨h, by simpa [Fin.forall_fin_two] using hh⟩)
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · obtain ⟨c, hc⟩ := h.1 a
    refine ⟨c, ?_⟩
    generalize (e.clones 2915).tot = t at *
    generalize (e.clones 2915).mass _ = m at *
    omega
  · obtain ⟨c, hc⟩ := h.2 a b
    refine ⟨c, ?_⟩
    rw [Nat.mul_assoc] at hc ⊢
    generalize n * (e.clones 2915).tot = t at *
    generalize (e.clones 2915).mass _ = m at *
    omega

theorem pairs_exist : ∀ n : ℕ, n ≤ 649 → ∃ e : TiedElection, e.Beaten 2 972 n := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨{ V := Unit, C := Unit, O := ℕ, w := fun _ => 1, rk := fun _ _ => 0, pos := by simp },
      fun _ => ⟨(), by simp⟩⟩
  | succ n ih =>
    intro hn
    obtain ⟨e, he⟩ := ih (by omega)
    have h2 := (pairs_clone he).has (k := 2) (by norm_num)
    refine ⟨(e.clones 2915).table pairWt (by rw [pairWt_sum]; norm_num) pairGr, ?_⟩
    have := (e.clones 2915).table_beaten pairWt (by rw [pairWt_sum]; norm_num) pairGr h2
      (x := 3 * n + 3) (by
        intro t
        obtain ⟨h, hh⟩ := pair_step n (by omega) (t 0) (t 1)
        refine ⟨h, ?_⟩
        have ht : t = ![t 0, t 1] := by ext j; fin_cases j <;> rfl
        rw [pairWt_sum]
        rw [ht]
        exact hh)
    intro u
    obtain ⟨h, hh⟩ := this u
    refine ⟨h, ?_⟩
    have h3 : ∀ T M : ℕ, (3 * n + 3) * T ≤ 2916 * M → (n + 1) * T ≤ 972 * M := by
      intro T M h0
      have : (3 * n + 3) * T = 3 * ((n + 1) * T) := by ring
      omega
    exact h3 _ _ hh

theorem triples_exist : ∃ e : TiedElection, e.Beaten 3 2916 1458 := by
  obtain ⟨e, he⟩ := pairs_exist 649 le_rfl
  have h3 := (pairs_clone he).has (k := 3) le_rfl
  refine ⟨(e.clones 2915).table (fun _ : Fin 2 × Fin 3 => 1) (by simp) triGr, ?_⟩
  apply (e.clones 2915).table_beaten _ _ _ h3
  intro t
  obtain ⟨h, hh⟩ := tri_table (t 0) (t 1) (t 2)
  refine ⟨h, ?_⟩
  have ht : t = ![t 0, t 1, t 2] := by ext j <;> fin_cases j <;> rfl
  rw [ht]
  simpa using hh

theorem strict_refinement {m : ℕ} {O : Type} [LinearOrder O] (f : Fin m → O) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i j, f i < f j → σ i < σ j := by
  refine ⟨(Tuple.sort f)⁻¹, fun i j hij => ?_⟩
  by_contra hle
  have := Tuple.monotone_sort f (not_lt.mp hle)
  change f ((Tuple.sort f) ((Tuple.sort f).symm j)) ≤ f ((Tuple.sort f) ((Tuple.sort f).symm i)) at this
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact absurd hij (not_lt.mpr this)

theorem three_cover {α : Type} [Nonempty α] (S : Finset α) (hS : S.card ≤ 3) :
    ∃ u : Fin 3 → α, ∀ b ∈ S, ∃ j, u j = b := by
  classical
  refine ⟨fun j => S.toList.getD j (Classical.arbitrary α), fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hb)
  have : i < 3 := by rw [Finset.length_toList] at hi; omega
  exact ⟨⟨i, this⟩, List.getD_eq_getElem _ _ hi⟩

end TiedElection

theorem not_condorcet_dimension_le_three :
    ¬ ∀ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n →
      ∃ S : Finset (Fin m), S.card ≤ 3 ∧ is_condorcet_winning_set P S := by
  classical
  intro H
  obtain ⟨e, he⟩ := TiedElection.triples_exist
  let ε : Fin (Fintype.card e.C) ≃ e.C := (Fintype.equivFin e.C).symm
  let B := Σ v : e.V, Fin (e.w v)
  have hB : Fintype.card B = e.tot := by simp [B, TiedElection.tot]
  let β : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  choose P hP using fun v : Fin (Fintype.card B) => TiedElection.strict_refinement (fun i => e.rk (β v).1 (ε i))
  have hpos : 0 < Fintype.card B := by rw [hB]; exact e.pos
  obtain ⟨S, hS, hw⟩ := H _ _ P hpos
  have : Nonempty (Fin (Fintype.card e.C)) := ⟨ε.symm (Classical.arbitrary _)⟩
  obtain ⟨u, hu⟩ := TiedElection.three_cover S hS
  obtain ⟨h, hh⟩ := he (fun j => ε (u j))
  have hm : e.mass (fun v => ∀ j, e.rk v h < e.rk v (ε (u j))) ≤
      (Finset.univ.filter fun v => ∀ b ∈ S, P v (ε.symm h) < P v b).card := by
    have h1 : e.mass (fun v => ∀ j, e.rk v h < e.rk v (ε (u j))) =
        (Finset.univ.filter fun b : B => ∀ j, e.rk b.1 h < e.rk b.1 (ε (u j))).card := by
      rw [Finset.card_filter]
      unfold TiedElection.mass
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : ∀ j, e.rk v h < e.rk v (ε (u j))
      · simp [hv]
      · simp [hv]
    rw [h1]
    refine Finset.card_le_card_of_injOn β.symm ?_ β.symm.injective.injOn
    intro b hb
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    intro x hx
    obtain ⟨j, rfl⟩ := hu x hx
    apply hP
    simpa using hb j
  have hhalf : Fintype.card B ≤
      2 * (Finset.univ.filter fun v => ∀ b ∈ S, P v (ε.symm h) < P v b).card := by
    refine hB.le.trans ?_
    omega
  have hout : ε.symm h ∉ S := by
    intro hin
    have : (Finset.univ.filter fun v => ∀ b ∈ S, P v (ε.symm h) < P v b) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro v _ hv
      exact lt_irrefl _ (hv _ hin)
    rw [this] at hhalf
    simp at hhalf
    omega
  exact absurd (hw _ hout) (not_lt.mpr hhalf)
