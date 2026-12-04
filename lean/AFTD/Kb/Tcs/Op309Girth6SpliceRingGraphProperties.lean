import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C

/-!
# op309_girth6_splice_ring_graph_properties

Topic: graphs   Node: 210acda1248a

Provenance: helper lemma. OP-309 girth-six near-extremal splice family (experiments 41726, 45455): helper for op309_girth6_near_extremal_bad_p3_forest.

For every m at least one, the helper graph in1335_G m on Fin (16+56m) -- the 16-vertex block with its edge 6-15 removed and m copies of the 56-vertex block with its edge 0-36 removed, spliced in a ring by joining vertex 6 of the 16-block to vertex 36 of the first copy, vertex 0 of each copy to vertex 36 of the next, and vertex 0 of the last copy to vertex 15 of the 16-block -- is connected, has exactly three neighbours at every vertex and has girth at least six.
-/

set_option maxRecDepth 100000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

def in1335_blk (x : ℕ) : ℕ := if x < 16 then 0 else (x - 16) / 56 + 1
def in1335_lab (x : ℕ) : ℕ := if x < 16 then x else 16 + (x - 16) % 56
def in1335_nxt (m b : ℕ) : ℕ := if b = m then 0 else b + 1
def in1335_prv (m b : ℕ) : ℕ := if b = 0 then m else b - 1
def in1335_op (b : ℕ) : ℕ := if b = 0 then 6 else 16
def in1335_ip (b : ℕ) : ℕ := if b = 0 then 15 else 52
def in1335_NI (a : ℕ) : List ℕ := ([[8, 9, 10], [8, 11, 13], [8, 12, 15], [9, 11, 12], [9, 13, 14], [10, 12, 14], [10, 13], [11, 14, 15], [0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 7], [2, 3, 5], [1, 4, 6], [4, 5, 7], [2, 7], [17, 55], [16, 18, 71], [17, 58, 61], [20, 52, 56], [19, 21, 66], [20, 59, 62], [23, 52, 57], [22, 24, 68], [23, 60, 63], [26, 53, 55], [25, 27, 70], [26, 60, 62], [29, 53, 56], [28, 30, 68], [29, 58, 63], [32, 53, 57], [31, 33, 67], [32, 59, 61], [35, 54, 55], [34, 36, 64], [35, 59, 63], [38, 54, 56], [37, 39, 69], [38, 60, 61], [41, 54, 57], [40, 42, 67], [41, 58, 62], [44, 64, 67], [43, 45, 65], [44, 70, 71], [47, 68, 70], [46, 48, 65], [47, 66, 69], [50, 69, 71], [49, 51, 65], [50, 64, 66], [19, 22], [25, 28, 31], [34, 37, 40], [16, 25, 34], [19, 28, 37], [22, 31, 40], [18, 30, 42], [21, 33, 36], [24, 27, 39], [18, 33, 39], [21, 27, 42], [24, 30, 36], [35, 43, 51], [44, 47, 50], [20, 48, 51], [32, 41, 43], [23, 29, 46], [38, 48, 49], [26, 45, 46], [17, 45, 49]] : List (List ℕ)).getD a []
def in1335_NH (a : ℕ) : List ℕ := ([[8, 9, 10], [8, 11, 13], [8, 12, 15], [9, 11, 12], [9, 13, 14], [10, 12, 14], [10, 13, 52], [11, 14, 15], [0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 7], [2, 3, 5], [1, 4, 6], [4, 5, 7], [2, 7, 16], [17, 55, 52, 15], [16, 18, 71], [17, 58, 61], [20, 52, 56], [19, 21, 66], [20, 59, 62], [23, 52, 57], [22, 24, 68], [23, 60, 63], [26, 53, 55], [25, 27, 70], [26, 60, 62], [29, 53, 56], [28, 30, 68], [29, 58, 63], [32, 53, 57], [31, 33, 67], [32, 59, 61], [35, 54, 55], [34, 36, 64], [35, 59, 63], [38, 54, 56], [37, 39, 69], [38, 60, 61], [41, 54, 57], [40, 42, 67], [41, 58, 62], [44, 64, 67], [43, 45, 65], [44, 70, 71], [47, 68, 70], [46, 48, 65], [47, 66, 69], [50, 69, 71], [49, 51, 65], [50, 64, 66], [19, 22, 6, 16], [25, 28, 31], [34, 37, 40], [16, 25, 34], [19, 28, 37], [22, 31, 40], [18, 30, 42], [21, 33, 36], [24, 27, 39], [18, 33, 39], [21, 27, 42], [24, 30, 36], [35, 43, 51], [44, 47, 50], [20, 48, 51], [32, 41, 43], [23, 29, 46], [38, 48, 49], [26, 45, 46], [17, 45, 49]] : List (List ℕ)).getD a []
def in1335_NT (a j : ℕ) : ℕ := (([[8, 9, 10], [8, 11, 13], [8, 12, 15], [9, 11, 12], [9, 13, 14], [10, 12, 14], [10, 13, 99], [11, 14, 15], [0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 7], [2, 3, 5], [1, 4, 6], [4, 5, 7], [2, 7, 99], [17, 55, 99], [16, 18, 71], [17, 58, 61], [20, 52, 56], [19, 21, 66], [20, 59, 62], [23, 52, 57], [22, 24, 68], [23, 60, 63], [26, 53, 55], [25, 27, 70], [26, 60, 62], [29, 53, 56], [28, 30, 68], [29, 58, 63], [32, 53, 57], [31, 33, 67], [32, 59, 61], [35, 54, 55], [34, 36, 64], [35, 59, 63], [38, 54, 56], [37, 39, 69], [38, 60, 61], [41, 54, 57], [40, 42, 67], [41, 58, 62], [44, 64, 67], [43, 45, 65], [44, 70, 71], [47, 68, 70], [46, 48, 65], [47, 66, 69], [50, 69, 71], [49, 51, 65], [50, 64, 66], [19, 22, 99], [25, 28, 31], [34, 37, 40], [16, 25, 34], [19, 28, 37], [22, 31, 40], [18, 30, 42], [21, 33, 36], [24, 27, 39], [18, 33, 39], [21, 27, 42], [24, 30, 36], [35, 43, 51], [44, 47, 50], [20, 48, 51], [32, 41, 43], [23, 29, 46], [38, 48, 49], [26, 45, 46], [17, 45, 49]] : List (List ℕ)).getD a []).getD j 0
def in1335_DP (a : ℕ) : ℕ := ([2, 2, 4, 4, 2, 2, 0, 4, 3, 3, 1, 3, 3, 1, 3, 5, 0, 1, 2, 6, 7, 6, 6, 7, 6, 2, 3, 4, 4, 5, 4, 4, 5, 4, 2, 3, 4, 4, 5, 4, 4, 5, 4, 5, 4, 3, 5, 6, 5, 3, 4, 5, 7, 3, 3, 1, 5, 5, 3, 5, 5, 3, 5, 5, 4, 5, 6, 6, 6, 4, 4, 2] : List ℕ).getD a 0
def in1335_PAR (a : ℕ) : ℕ := ([10, 13, 8, 9, 13, 10, 6, 14, 0, 0, 6, 1, 5, 6, 5, 2, 16, 16, 17, 56, 21, 62, 57, 68, 63, 55, 25, 26, 53, 30, 58, 53, 33, 61, 55, 34, 35, 54, 39, 61, 54, 42, 58, 44, 45, 71, 70, 65, 69, 71, 49, 50, 19, 25, 34, 16, 28, 31, 18, 33, 39, 18, 42, 30, 35, 44, 51, 41, 29, 49, 45, 17] : List ℕ).getD a 0
def in1335_I (a b : ℕ) : Bool := (in1335_NI a).contains b || (in1335_NI b).contains a
def in1335_spl (m x y : ℕ) : Prop :=
  in1335_blk y = in1335_nxt m (in1335_blk x) ∧ in1335_lab x = in1335_op (in1335_blk x) ∧
    in1335_lab y = in1335_ip (in1335_blk y)
def in1335_adj (m x y : ℕ) : Prop :=
  (in1335_blk x = in1335_blk y ∧ in1335_I (in1335_lab x) (in1335_lab y) = true) ∨
    in1335_spl m x y ∨ in1335_spl m y x
def in1335_third (m x : ℕ) : ℕ :=
  if in1335_lab x = in1335_op (in1335_blk x) then in1335_ip (in1335_nxt m (in1335_blk x))
  else if in1335_lab x = in1335_ip (in1335_blk x) then in1335_op (in1335_prv m (in1335_blk x))
  else in1335_NT (in1335_lab x) 2

theorem in1335_lab_lt (x : ℕ) : in1335_lab x < 72 := by
  unfold in1335_lab; split_ifs <;> omega
theorem in1335_cons (x : ℕ) : in1335_blk x = 0 ↔ in1335_lab x < 16 := by
  by_cases h : x < 16
  · simp [in1335_blk, in1335_lab, h]
  · simp [in1335_blk, in1335_lab, h]
theorem in1335_prv_nxt (m b : ℕ) : in1335_prv m (in1335_nxt m b) = b := by
  by_cases h : b = m
  · simp [in1335_prv, in1335_nxt, h]
  · simp [in1335_prv, in1335_nxt, h]
theorem in1335_blk_le (m x : ℕ) (h : x < 16 + 56 * m) : in1335_blk x ≤ m := by
  unfold in1335_blk; split_ifs <;> omega
theorem in1335_uniq (x y : ℕ) (h1 : in1335_blk x = in1335_blk y)
    (h2 : in1335_lab x = in1335_lab y) : x = y := by
  unfold in1335_blk at h1; unfold in1335_lab at h2; split_ifs at h1 h2 <;> omega
theorem in1335_ex (m b l : ℕ) (hb : b ≤ m) (hl : l < 72) (hc : b = 0 ↔ l < 16) :
    ∃ v : Fin (16 + 56 * m), in1335_blk v.val = b ∧ in1335_lab v.val = l := by
  by_cases h0 : b = 0
  · refine ⟨⟨l, by omega⟩, ?_, ?_⟩ <;> simp only [in1335_blk, in1335_lab] <;> split_ifs <;> omega
  · refine ⟨⟨16 + 56 * (b - 1) + (l - 16), by omega⟩, ?_, ?_⟩ <;>
      simp only [in1335_blk, in1335_lab] <;> split_ifs <;> omega

theorem in1335_I_irrefl : ∀ a, a < 72 → in1335_I a a = false := by decide +kernel
theorem in1335_I_symm (a b : ℕ) : in1335_I a b = in1335_I b a := by
  unfold in1335_I; rw [Bool.or_comm]

theorem in1335_spl_lab (m x y : ℕ) (hm : 1 ≤ m) (h : in1335_spl m x y) :
    in1335_blk x ≠ in1335_blk y ∧ ((in1335_lab x = 6 ∧ in1335_lab y = 52) ∨
      (in1335_lab x = 16 ∧ in1335_lab y = 52) ∨ (in1335_lab x = 16 ∧ in1335_lab y = 15)) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold in1335_nxt at h1; unfold in1335_op at h2; unfold in1335_ip at h3
  split_ifs at h1 h2 h3 <;> omega

theorem in1335_adj_symm (m x y : ℕ) (h : in1335_adj m x y) : in1335_adj m y x := by
  rcases h with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨h1.symm, by rw [in1335_I_symm]; exact h2⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem in1335_adj_irrefl (m x : ℕ) (h : in1335_adj m x x) : False := by
  rcases h with ⟨-, h2⟩ | h | h
  · rw [in1335_I_irrefl _ (in1335_lab_lt x)] at h2; exact Bool.false_ne_true h2
  · obtain ⟨-, h2, h3⟩ := h
    unfold in1335_op at h2; unfold in1335_ip at h3; split_ifs at h2 h3 <;> omega
  · obtain ⟨-, h2, h3⟩ := h
    unfold in1335_op at h2; unfold in1335_ip at h3; split_ifs at h2 h3 <;> omega

def in1335_G (m : ℕ) : SimpleGraph (Fin (16 + 56 * m)) where
  Adj u v := in1335_adj m u.val v.val
  symm := ⟨fun _ _ h => in1335_adj_symm m _ _ h⟩
  loopless := ⟨fun _ h => in1335_adj_irrefl m _ h⟩

theorem in1335_tH : ∀ a, a < 72 → ∀ b, b < 72 → in1335_I a b = true → b ∈ in1335_NH a := by
  decide +kernel

theorem in1335_hom (m x y : ℕ) (hm : 1 ≤ m) (h : in1335_adj m x y) :
    in1335_lab y ∈ in1335_NH (in1335_lab x) := by
  rcases h with ⟨-, h⟩ | h | h
  · exact in1335_tH _ (in1335_lab_lt x) _ (in1335_lab_lt y) h
  · rcases (in1335_spl_lab m x y hm h).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide +kernel
  · rcases (in1335_spl_lab m y x hm h).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide +kernel

theorem in1335_tP : in1335_I 16 52 = false ∧ in1335_I 52 16 = false ∧ in1335_I 6 15 = false ∧
    in1335_I 15 6 = false ∧ in1335_I 6 6 = false ∧ in1335_I 15 15 = false ∧
    in1335_I 16 16 = false ∧ in1335_I 52 52 = false := by decide +kernel

theorem in1335_spl_spl (m x y z : ℕ)
    (hy : in1335_spl m x y ∨ in1335_spl m y x) (hz : in1335_spl m x z ∨ in1335_spl m z x) :
    in1335_blk y = in1335_blk z ∧ in1335_lab y = in1335_lab z := by
  rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    obtain ⟨a1, a2, a3⟩ := hy <;> obtain ⟨b1, b2, b3⟩ := hz <;>
    unfold in1335_nxt at a1 b1 <;> unfold in1335_op at a2 b2 <;> unfold in1335_ip at a3 b3 <;>
    split_ifs at a1 b1 a2 b2 a3 b3 <;> omega

theorem in1335_blk_eq (m x y z : ℕ) (hm : 1 ≤ m) (hy : in1335_adj m x y) (hz : in1335_adj m x z)
    (hl : in1335_lab y = in1335_lab z) : in1335_blk y = in1335_blk z := by
  have cx := in1335_cons x
  have cy := in1335_cons y
  have cz := in1335_cons z
  obtain ⟨t1, t2, t3, t4, -⟩ := in1335_tP
  rcases hy with ⟨hy1, hy2⟩ | hy | hy <;> rcases hz with ⟨hz1, hz2⟩ | hz | hz
  · omega
  · rcases (in1335_spl_lab m x z hm hz).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · exfalso; rw [a, show in1335_lab y = 52 by omega, t1] at hy2; exact Bool.false_ne_true hy2
    · omega
  · rcases (in1335_spl_lab m z x hm hz).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · exfalso; rw [b, show in1335_lab y = 16 by omega, t2] at hy2; exact Bool.false_ne_true hy2
    · omega
  · rcases (in1335_spl_lab m x y hm hy).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · exfalso; rw [a, show in1335_lab z = 52 by omega, t1] at hz2; exact Bool.false_ne_true hz2
    · omega
  · exact (in1335_spl_spl m x y z (Or.inl hy) (Or.inl hz)).1
  · exact (in1335_spl_spl m x y z (Or.inl hy) (Or.inr hz)).1
  · rcases (in1335_spl_lab m y x hm hy).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · exfalso; rw [b, show in1335_lab z = 16 by omega, t2] at hz2; exact Bool.false_ne_true hz2
    · omega
  · exact (in1335_spl_spl m x y z (Or.inr hy) (Or.inl hz)).1
  · exact (in1335_spl_spl m x y z (Or.inr hy) (Or.inr hz)).1

theorem in1335_inj (m x y z : ℕ) (hm : 1 ≤ m) (hy : in1335_adj m x y) (hz : in1335_adj m x z)
    (hl : in1335_lab y = in1335_lab z) : y = z :=
  in1335_uniq y z (in1335_blk_eq m x y z hm hy hz hl) hl

def in1335_P4 (l : ℕ) : Prop := l = 6 ∨ l = 15 ∨ l = 16 ∨ l = 52

theorem in1335_port (m x y z : ℕ) (hy : in1335_adj m x y) (hz : in1335_adj m x z)
    (px : in1335_P4 (in1335_lab x)) (py : in1335_P4 (in1335_lab y)) (pz : in1335_P4 (in1335_lab z)) :
    y = z := by
  have cx := in1335_cons x
  have cy := in1335_cons y
  have cz := in1335_cons z
  unfold in1335_P4 at px py pz
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := in1335_tP
  have hy' : in1335_spl m x y ∨ in1335_spl m y x := by
    rcases hy with ⟨hy1, hy2⟩ | hy | hy
    · exfalso
      rcases px with a | a | a | a <;> rcases py with b | b | b | b <;>
        first
          | omega
          | (rw [a, b] at hy2; simp only [t1, t2, t3, t4, t5, t6, t7, t8] at hy2; exact Bool.false_ne_true hy2)
    · exact Or.inl hy
    · exact Or.inr hy
  have hz' : in1335_spl m x z ∨ in1335_spl m z x := by
    rcases hz with ⟨hz1, hz2⟩ | hz | hz
    · exfalso
      rcases px with a | a | a | a <;> rcases pz with b | b | b | b <;>
        first
          | omega
          | (rw [a, b] at hz2; simp only [t1, t2, t3, t4, t5, t6, t7, t8] at hz2; exact Bool.false_ne_true hz2)
    · exact Or.inl hz
    · exact Or.inr hz
  obtain ⟨e1, e2⟩ := in1335_spl_spl m x y z hy' hz'
  exact in1335_uniq y z e1 e2

theorem in1335_tN : ∀ a, a < 72 → ∀ b, b < 72 → in1335_I a b = true →
    b = in1335_NT a 0 ∨ b = in1335_NT a 1 ∨
      (b = in1335_NT a 2 ∧ a ≠ 6 ∧ a ≠ 15 ∧ a ≠ 16 ∧ a ≠ 52) := by decide +kernel

theorem in1335_tN2 : ∀ a, a < 72 → in1335_NT a 0 < 72 ∧ in1335_NT a 1 < 72 ∧
    (in1335_NT a 0 < 16 ↔ a < 16) ∧ (in1335_NT a 1 < 16 ↔ a < 16) ∧
    in1335_I a (in1335_NT a 0) = true ∧ in1335_I a (in1335_NT a 1) = true ∧
    in1335_NT a 0 ≠ in1335_NT a 1 ∧ in1335_NT a 0 ≠ in1335_NT a 2 ∧
    in1335_NT a 1 ≠ in1335_NT a 2 ∧
    ((a = 6 ∨ a = 15 ∨ a = 16 ∨ a = 52) →
      (in1335_NT a 0 ≠ 6 ∧ in1335_NT a 0 ≠ 15 ∧ in1335_NT a 0 ≠ 16 ∧ in1335_NT a 0 ≠ 52) ∧
      (in1335_NT a 1 ≠ 6 ∧ in1335_NT a 1 ≠ 15 ∧ in1335_NT a 1 ≠ 16 ∧ in1335_NT a 1 ≠ 52)) ∧
    ((a ≠ 6 ∧ a ≠ 15 ∧ a ≠ 16 ∧ a ≠ 52) →
      in1335_NT a 2 < 72 ∧ (in1335_NT a 2 < 16 ↔ a < 16) ∧
      in1335_I a (in1335_NT a 2) = true) := by decide +kernel

theorem in1335_third_cases (m x : ℕ) :
    ((in1335_lab x ≠ 6 ∧ in1335_lab x ≠ 15 ∧ in1335_lab x ≠ 16 ∧ in1335_lab x ≠ 52) ∧
      in1335_lab x ≠ in1335_op (in1335_blk x) ∧ in1335_lab x ≠ in1335_ip (in1335_blk x) ∧
      in1335_third m x = in1335_NT (in1335_lab x) 2) ∨
    ((in1335_lab x = 6 ∨ in1335_lab x = 15 ∨ in1335_lab x = 16 ∨ in1335_lab x = 52) ∧
      (in1335_third m x = 6 ∨ in1335_third m x = 15 ∨ in1335_third m x = 16 ∨
        in1335_third m x = 52)) := by
  have cx := in1335_cons x
  unfold in1335_third in1335_op in1335_ip
  split_ifs <;> omega

theorem in1335_nb_fwd (m x y : ℕ) (h : in1335_adj m x y) :
    in1335_lab y = in1335_NT (in1335_lab x) 0 ∨ in1335_lab y = in1335_NT (in1335_lab x) 1 ∨
      in1335_lab y = in1335_third m x := by
  rcases h with ⟨h1, h2⟩ | h | h
  · rcases in1335_tN _ (in1335_lab_lt x) _ (in1335_lab_lt y) h2 with e | e | ⟨e, np⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · right; right
      rcases in1335_third_cases m x with ⟨-, -, -, h3⟩ | ⟨h3, -⟩
      · rw [h3]; exact e
      · omega
  · right; right
    obtain ⟨a1, a2, a3⟩ := h
    unfold in1335_third; rw [if_pos a2, a3, a1]
  · right; right
    obtain ⟨a1, a2, a3⟩ := h
    have hne : in1335_lab x ≠ in1335_op (in1335_blk x) := by
      rw [a3]; unfold in1335_op in1335_ip; split_ifs <;> omega
    unfold in1335_third; rw [if_neg hne, if_pos a3, a2]; congr 1
    rw [a1, in1335_prv_nxt]

theorem in1335_nb_bwd (m : ℕ) (v : Fin (16 + 56 * m)) (l : ℕ)
    (hl : l = in1335_NT (in1335_lab v.val) 0 ∨ l = in1335_NT (in1335_lab v.val) 1 ∨
      l = in1335_third m v.val) :
    ∃ w : Fin (16 + 56 * m), (in1335_G m).Adj v w ∧ in1335_lab w.val = l := by
  obtain ⟨n0, n1, c0, c1, i0, i1, -, -, -, -, hnp⟩ := in1335_tN2 _ (in1335_lab_lt v.val)
  have cv := in1335_cons v.val
  have bv := in1335_blk_le m v.val v.isLt
  rcases hl with rfl | rfl | rfl
  · obtain ⟨w, hw1, hw2⟩ := in1335_ex m (in1335_blk v.val) _ bv n0 (by omega)
    exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i0⟩, hw2⟩
  · obtain ⟨w, hw1, hw2⟩ := in1335_ex m (in1335_blk v.val) _ bv n1 (by omega)
    exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i1⟩, hw2⟩
  · by_cases k1 : in1335_lab v.val = in1335_op (in1335_blk v.val)
    · obtain ⟨w, hw1, hw2⟩ := in1335_ex m (in1335_nxt m (in1335_blk v.val))
        (in1335_ip (in1335_nxt m (in1335_blk v.val)))
        (by unfold in1335_nxt; split_ifs <;> omega) (by unfold in1335_ip; split_ifs <;> omega)
        (by unfold in1335_ip; split_ifs <;> omega)
      refine ⟨w, Or.inr (Or.inl ⟨hw1, k1, by rw [hw2, hw1]⟩), ?_⟩
      rw [hw2]; unfold in1335_third; rw [if_pos k1]
    · by_cases k2 : in1335_lab v.val = in1335_ip (in1335_blk v.val)
      · obtain ⟨w, hw1, hw2⟩ := in1335_ex m (in1335_prv m (in1335_blk v.val))
          (in1335_op (in1335_prv m (in1335_blk v.val)))
          (by unfold in1335_prv; split_ifs <;> omega) (by unfold in1335_op; split_ifs <;> omega)
          (by unfold in1335_op; split_ifs <;> omega)
        refine ⟨w, Or.inr (Or.inr ⟨?_, by rw [hw2, hw1], k2⟩), ?_⟩
        · rw [hw1]; unfold in1335_nxt in1335_prv; split_ifs <;> omega
        · rw [hw2]; unfold in1335_third; rw [if_neg k1, if_pos k2]
      · rcases in1335_third_cases m v.val with ⟨np, -, -, h3⟩ | ⟨h3, -⟩
        · obtain ⟨n2, c2, i2⟩ := hnp np
          obtain ⟨w, hw1, hw2⟩ := in1335_ex m (in1335_blk v.val) _ bv n2 (by omega)
          exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i2⟩, by rw [hw2, h3]⟩
        · exfalso
          unfold in1335_op at k1; unfold in1335_ip at k2
          split_ifs at k1 k2 <;> omega

theorem in1335_cubic (m : ℕ) (hm : 1 ≤ m) (v : Fin (16 + 56 * m)) :
    ((in1335_G m).neighborSet v).ncard = 3 := by
  have hinjOn : Set.InjOn (fun w : Fin (16 + 56 * m) => in1335_lab w.val)
      ((in1335_G m).neighborSet v) :=
    fun w1 h1 w2 h2 e => Fin.ext (in1335_inj m _ _ _ hm h1 h2 e)
  rw [← Set.InjOn.ncard_image hinjOn]
  obtain ⟨-, -, -, -, -, -, d01, d02, d12, hp, -⟩ := in1335_tN2 _ (in1335_lab_lt v.val)
  have himg : (fun w : Fin (16 + 56 * m) => in1335_lab w.val) '' (in1335_G m).neighborSet v =
      {in1335_NT (in1335_lab v.val) 0, in1335_NT (in1335_lab v.val) 1, in1335_third m v.val} := by
    ext x
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact in1335_nb_fwd m _ _ hw
    · intro hx
      exact in1335_nb_bwd m v x hx
  rw [himg]
  refine Set.ncard_eq_three.mpr ⟨_, _, _, d01, ?_, ?_, rfl⟩
  · rcases in1335_third_cases m v.val with ⟨-, -, -, h3⟩ | ⟨h3, h4⟩
    · rw [h3]; exact d02
    · have := (hp h3).1; omega
  · rcases in1335_third_cases m v.val with ⟨-, -, -, h3⟩ | ⟨h3, h4⟩
    · rw [h3]; exact d12
    · have := (hp h3).2; omega

theorem in1335_tG3 : ∀ a, a < 72 → ∀ b ∈ in1335_NH a, ∀ c ∈ in1335_NH b, c ≠ a →
    a ∈ in1335_NH c → False := by decide +kernel
theorem in1335_tG4 : ∀ a, a < 72 → ∀ b ∈ in1335_NH a, ∀ c ∈ in1335_NH b, c ≠ a →
    ∀ d ∈ in1335_NH c, d ≠ b → a ∈ in1335_NH d → False := by decide +kernel
theorem in1335_tG5 : ∀ a, a < 72 → ∀ b ∈ in1335_NH a, ∀ c ∈ in1335_NH b, c ≠ a →
    ∀ d ∈ in1335_NH c, d ≠ b → ∀ e ∈ in1335_NH d, e ≠ c → a ∈ in1335_NH e → a ≠ d → b ≠ e →
    False := by decide +kernel

theorem in1335_noTri (m : ℕ) (hm : 1 ≤ m) (a b d : Fin (16 + 56 * m))
    (h1 : (in1335_G m).Adj a b) (h2 : (in1335_G m).Adj b d) (h3 : (in1335_G m).Adj d a) : False := by
  refine in1335_tG3 _ (in1335_lab_lt a.val) _ (in1335_hom m _ _ hm h1) _ (in1335_hom m _ _ hm h2)
    ?_ (in1335_hom m _ _ hm h3)
  intro e
  have := in1335_inj m _ _ _ hm h2 h1.symm e
  exact h3.ne (Fin.ext this)

theorem in1335_girth (m : ℕ) (hm : 1 ≤ m) : (6 : ℕ∞) ≤ (in1335_G m).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have hl := hw.three_le_length
  by_contra hb
  have hlt : w.length < 6 := by
    by_contra h
    exact hb (by exact_mod_cast (not_lt.mp h))
  have hne : ∀ i j, i < w.length → j < w.length → i ≠ j → w.getVert i ≠ w.getVert j := by
    intro i j hi hj hij he
    apply hij
    apply hw.getVert_injOn' _ _ he <;> simp only [Set.mem_ofPred_eq] <;> omega
  have hadj : ∀ j, j < w.length →
      in1335_lab (w.getVert (j+1)).val ∈ in1335_NH (in1335_lab (w.getVert j).val) :=
    fun j hj => in1335_hom m _ _ hm (w.adj_getVert_succ hj)
  have hNB : ∀ j, j + 1 < w.length →
      in1335_lab (w.getVert (j+2)).val ≠ in1335_lab (w.getVert j).val := by
    intro j hj h
    have h1 : (in1335_G m).Adj (w.getVert (j+1)) (w.getVert (j+1+1)) := w.adj_getVert_succ (by omega)
    have h2 : (in1335_G m).Adj (w.getVert (j+1)) (w.getVert j) := (w.adj_getVert_succ (by omega)).symm
    have heq : w.getVert (j+1+1) = w.getVert j := Fin.ext (in1335_inj m _ _ _ hm h1 h2 h)
    by_cases hj2 : j + 2 < w.length
    · exact hne (j+2) j hj2 (by omega) (by omega) heq
    · have e2 : j + 1 + 1 = w.length := by omega
      rw [e2, w.getVert_length] at heq
      have h0 : w.getVert 0 = a := w.getVert_zero
      exact hne 0 j (by omega) (by omega) (by omega) (by rw [h0]; exact heq)
  have hW : in1335_lab (w.getVert 1).val ≠ in1335_lab (w.getVert (w.length - 1)).val := by
    intro h
    have h1 : (in1335_G m).Adj (w.getVert 0) (w.getVert (0+1)) := w.adj_getVert_succ (by omega)
    have h2 : (in1335_G m).Adj (w.getVert (w.length - 1)) (w.getVert (w.length - 1 + 1)) :=
      w.adj_getVert_succ (by omega)
    have hend' : w.getVert (w.length - 1 + 1) = w.getVert 0 := by
      rw [show w.length - 1 + 1 = w.length by omega, w.getVert_length, w.getVert_zero]
    rw [hend'] at h2
    have heq : w.getVert (0+1) = w.getVert (w.length - 1) := Fin.ext (in1335_inj m _ _ _ hm h1 h2.symm h)
    exact hne 1 (w.length - 1) (by omega) (by omega) (by omega) heq
  have hend : w.getVert w.length = w.getVert 0 := by rw [w.getVert_length, w.getVert_zero]
  have h0 := in1335_lab_lt (w.getVert 0).val
  have hk : w.length = 3 ∨ w.length = 4 ∨ w.length = 5 := by omega
  rcases hk with hk | hk | hk
  · have a0 := hadj 0 (by omega)
    have a1 := hadj 1 (by omega)
    have a2 := hadj 2 (by omega)
    have n0 := hNB 0 (by omega)
    rw [show (2 : ℕ) + 1 = w.length by omega, hend] at a2
    exact in1335_tG3 _ h0 _ a0 _ a1 n0 a2
  · have a0 := hadj 0 (by omega)
    have a1 := hadj 1 (by omega)
    have a2 := hadj 2 (by omega)
    have a3 := hadj 3 (by omega)
    have n0 := hNB 0 (by omega)
    have n1 := hNB 1 (by omega)
    rw [show (3 : ℕ) + 1 = w.length by omega, hend] at a3
    exact in1335_tG4 _ h0 _ a0 _ a1 n0 _ a2 n1 a3
  · have a0 := hadj 0 (by omega)
    have a1 := hadj 1 (by omega)
    have a2 := hadj 2 (by omega)
    have a3 := hadj 3 (by omega)
    have a4 := hadj 4 (by omega)
    have n0 := hNB 0 (by omega)
    have n1 := hNB 1 (by omega)
    have n2 := hNB 2 (by omega)
    have n3 := hNB 3 (by omega)
    rw [show (4 : ℕ) + 1 = w.length by omega, hend] at a4
    rw [show (3 : ℕ) + 2 = w.length by omega, hend] at n3
    rw [show w.length - 1 = 4 by omega] at hW
    exact in1335_tG5 _ h0 _ a0 _ a1 n0 _ a2 n1 _ a3 n2 a4 n3 hW

theorem in1335_tC : ∀ l, l < 72 → l = 6 ∨ l = 16 ∨ (in1335_PAR l < 72 ∧
    (in1335_PAR l < 16 ↔ l < 16) ∧ in1335_I l (in1335_PAR l) = true ∧
    in1335_DP (in1335_PAR l) < in1335_DP l) := by decide +kernel

theorem in1335_reach_op (m : ℕ) : ∀ n, ∀ x y : Fin (16 + 56 * m),
    in1335_blk y.val = in1335_blk x.val → in1335_lab y.val = in1335_op (in1335_blk x.val) →
    in1335_DP (in1335_lab x.val) < n → (in1335_G m).Reachable x y := by
  intro n
  induction n with
  | zero => intro x y _ _ h; omega
  | succ n ih =>
    intro x y hb hl hd
    have cx := in1335_cons x.val
    have hroot : in1335_lab x.val = in1335_op (in1335_blk x.val) → (in1335_G m).Reachable x y := by
      intro h
      have : x = y := Fin.ext (in1335_uniq _ _ hb.symm (h.trans hl.symm))
      rw [this]
    rcases in1335_tC _ (in1335_lab_lt x.val) with h | h | ⟨p1, p2, p3, p4⟩
    · exact hroot (by unfold in1335_op; split_ifs <;> omega)
    · exact hroot (by unfold in1335_op; split_ifs <;> omega)
    · obtain ⟨z, hz1, hz2⟩ := in1335_ex m (in1335_blk x.val) _ (in1335_blk_le m _ x.isLt) p1 (by omega)
      have hxz : (in1335_G m).Adj x z := Or.inl ⟨hz1.symm, by rw [hz2]; exact p3⟩
      exact hxz.reachable.trans (ih z y (by rw [hz1, hb]) (by rw [hz1]; exact hl) (by rw [hz2]; omega))

theorem in1335_connected (m : ℕ) (hm : 1 ≤ m) : (in1335_G m).Connected := by
  obtain ⟨r, hr1, hr2⟩ := in1335_ex m 0 6 (by omega) (by norm_num) (by norm_num)
  have hB : ∀ k, ∀ y : Fin (16 + 56 * m), in1335_lab y.val = in1335_op (in1335_blk y.val) →
      (in1335_blk y.val = 0 ∨ m - in1335_blk y.val < k) → (in1335_G m).Reachable y r := by
    intro k
    induction k with
    | zero =>
      intro y hl hk
      have hb0 : in1335_blk y.val = 0 := by omega
      have : y = r := Fin.ext (in1335_uniq _ _ (hb0.trans hr1.symm)
        (by rw [hl, hr2, hb0]; rfl))
      rw [this]
    | succ k ih =>
      intro y hl hk
      by_cases hb0 : in1335_blk y.val = 0
      · have : y = r := Fin.ext (in1335_uniq _ _ (hb0.trans hr1.symm)
          (by rw [hl, hr2, hb0]; rfl))
        rw [this]
      · have by' := in1335_blk_le m _ y.isLt
        obtain ⟨w, hw1, hw2⟩ := in1335_ex m (in1335_nxt m (in1335_blk y.val))
          (in1335_ip (in1335_nxt m (in1335_blk y.val)))
          (by unfold in1335_nxt; split_ifs <;> omega) (by unfold in1335_ip; split_ifs <;> omega)
          (by unfold in1335_ip; split_ifs <;> omega)
        have hyw : (in1335_G m).Adj y w := Or.inr (Or.inl ⟨hw1, hl, by rw [hw2, hw1]⟩)
        obtain ⟨w', hw1', hw2'⟩ := in1335_ex m (in1335_blk w.val) (in1335_op (in1335_blk w.val))
          (in1335_blk_le m _ w.isLt) (by unfold in1335_op; split_ifs <;> omega)
          (by unfold in1335_op; split_ifs <;> omega)
        refine hyw.reachable.trans ((in1335_reach_op m _ w w' hw1' hw2' (Nat.lt_succ_self _)).trans ?_)
        refine ih w' (by rw [hw2', hw1']) ?_
        rw [hw1', hw1]; unfold in1335_nxt; split_ifs <;> omega
  have hall : ∀ x : Fin (16 + 56 * m), (in1335_G m).Reachable x r := by
    intro x
    obtain ⟨x', h1, h2⟩ := in1335_ex m (in1335_blk x.val) (in1335_op (in1335_blk x.val))
      (in1335_blk_le m _ x.isLt) (by unfold in1335_op; split_ifs <;> omega)
      (by unfold in1335_op; split_ifs <;> omega)
    refine (in1335_reach_op m _ x x' h1 h2 (Nat.lt_succ_self _)).trans ?_
    exact hB (m + 1) x' (by rw [h2, h1]) (by right; omega)
  have : Nonempty (Fin (16 + 56 * m)) := ⟨r⟩
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

theorem op309_girth6_splice_ring_graph_properties :
    ∀ m : ℕ, 1 ≤ m → (in1335_G m).Connected ∧
      (∀ v, ((in1335_G m).neighborSet v).ncard = 3) ∧ (6 : ℕ∞) ≤ (in1335_G m).egirth := by
  intro m hm
  exact ⟨in1335_connected m hm, fun v => in1335_cubic m hm v, in1335_girth m hm⟩
