import AFTD.Prelude
import AFTD.Kb.Tcs.Op309UncoloredAlmostStarForest
import AFTD.Kb.Tcs.SimpleGraphEdgeIsRich
import AFTD.Kb.Tcs.SimpleGraphIsRichNeighborColoring
import AFTD.Kb.Tcs.Op309P3LeafPortsPaired
import AFTD.Kb.Tcs.Op309Girth5PortfreeIndexedObstruction
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Op309Girth5TwentyIndexedEdges
import AFTD.Kb.Tcs.Op309IndexedEdgeAdj
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op309_girth5_dense_paired_global_obstructions

Topic: graphs   Node: 1c6711873146

Provenance: helper lemma. OP-309; port-consistent girth-five obstruction and mixed-block constructions, experiments 41785–41788, 41796–41797, 41804, 41806 and 41807. Experiment 41808 explicitly checks all P3 leaf-port label pairs.

For positive k and m there is a connected cubic girth-five graph on 20k+56m vertices with a totally dominating P3 forest leaving 2k+20m vertices uncovered, whose leaf-port pairs are consistent with a proper coloring and selected richness but which contains k disjoint sets each impossible to make all rich with five colors. A separate selected-rich P3 forest leaves 5k+20m vertices uncovered.
-/

set_option maxRecDepth 100000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

def in1338_NI (a : ℕ) : List ℕ := ([[7, 9, 15], [6, 8, 14], [11, 14, 16], [4, 8, 19], [3, 6, 18], [8, 10, 13], [1, 4, 13], [0, 14, 18], [1, 3, 5], [0, 10, 17], [5, 9], [2, 12, 17], [11, 13, 15], [5, 6, 12], [1, 2, 7], [0, 12, 19], [2, 18], [9, 11, 19], [4, 7, 16], [3, 15, 17], [21, 59], [20, 22, 75], [21, 62, 65], [24, 56, 60], [23, 25, 70], [24, 63, 66], [27, 56, 61], [26, 28, 72], [27, 64, 67], [30, 57, 59], [29, 31, 74], [30, 64, 66], [33, 57, 60], [32, 34, 72], [33, 62, 67], [36, 57, 61], [35, 37, 71], [36, 63, 65], [39, 58, 59], [38, 40, 68], [39, 63, 67], [42, 58, 60], [41, 43, 73], [42, 64, 65], [45, 58, 61], [44, 46, 71], [45, 62, 66], [48, 68, 71], [47, 49, 69], [48, 74, 75], [51, 72, 74], [50, 52, 69], [51, 70, 73], [54, 73, 75], [53, 55, 69], [54, 68, 70], [23, 26], [29, 32, 35], [38, 41, 44], [20, 29, 38], [23, 32, 41], [26, 35, 44], [22, 34, 46], [25, 37, 40], [28, 31, 43], [22, 37, 43], [25, 31, 46], [28, 34, 40], [39, 47, 55], [48, 51, 54], [24, 52, 55], [36, 45, 47], [27, 33, 50], [42, 52, 53], [30, 49, 50], [21, 49, 53]] : List (List ℕ)).getD a []
def in1338_NH (a : ℕ) : List ℕ := ([[7, 9, 15], [6, 8, 14], [11, 14, 16], [4, 8, 19], [3, 6, 18], [8, 10, 13], [1, 4, 13], [0, 14, 18], [1, 3, 5], [0, 10, 17], [5, 9, 16, 20], [2, 12, 17], [11, 13, 15], [5, 6, 12], [1, 2, 7], [0, 12, 19], [2, 18, 10, 56], [9, 11, 19], [4, 7, 16], [3, 15, 17], [21, 59, 10, 56], [20, 22, 75], [21, 62, 65], [24, 56, 60], [23, 25, 70], [24, 63, 66], [27, 56, 61], [26, 28, 72], [27, 64, 67], [30, 57, 59], [29, 31, 74], [30, 64, 66], [33, 57, 60], [32, 34, 72], [33, 62, 67], [36, 57, 61], [35, 37, 71], [36, 63, 65], [39, 58, 59], [38, 40, 68], [39, 63, 67], [42, 58, 60], [41, 43, 73], [42, 64, 65], [45, 58, 61], [44, 46, 71], [45, 62, 66], [48, 68, 71], [47, 49, 69], [48, 74, 75], [51, 72, 74], [50, 52, 69], [51, 70, 73], [54, 73, 75], [53, 55, 69], [54, 68, 70], [23, 26, 16, 20], [29, 32, 35], [38, 41, 44], [20, 29, 38], [23, 32, 41], [26, 35, 44], [22, 34, 46], [25, 37, 40], [28, 31, 43], [22, 37, 43], [25, 31, 46], [28, 34, 40], [39, 47, 55], [48, 51, 54], [24, 52, 55], [36, 45, 47], [27, 33, 50], [42, 52, 53], [30, 49, 50], [21, 49, 53]] : List (List ℕ)).getD a []
def in1338_NT (a j : ℕ) : ℕ := (([[7, 9, 15], [6, 8, 14], [11, 14, 16], [4, 8, 19], [3, 6, 18], [8, 10, 13], [1, 4, 13], [0, 14, 18], [1, 3, 5], [0, 10, 17], [5, 9, 99], [2, 12, 17], [11, 13, 15], [5, 6, 12], [1, 2, 7], [0, 12, 19], [2, 18, 99], [9, 11, 19], [4, 7, 16], [3, 15, 17], [21, 59, 99], [20, 22, 75], [21, 62, 65], [24, 56, 60], [23, 25, 70], [24, 63, 66], [27, 56, 61], [26, 28, 72], [27, 64, 67], [30, 57, 59], [29, 31, 74], [30, 64, 66], [33, 57, 60], [32, 34, 72], [33, 62, 67], [36, 57, 61], [35, 37, 71], [36, 63, 65], [39, 58, 59], [38, 40, 68], [39, 63, 67], [42, 58, 60], [41, 43, 73], [42, 64, 65], [45, 58, 61], [44, 46, 71], [45, 62, 66], [48, 68, 71], [47, 49, 69], [48, 74, 75], [51, 72, 74], [50, 52, 69], [51, 70, 73], [54, 73, 75], [53, 55, 69], [54, 68, 70], [23, 26, 99], [29, 32, 35], [38, 41, 44], [20, 29, 38], [23, 32, 41], [26, 35, 44], [22, 34, 46], [25, 37, 40], [28, 31, 43], [22, 37, 43], [25, 31, 46], [28, 34, 40], [39, 47, 55], [48, 51, 54], [24, 52, 55], [36, 45, 47], [27, 33, 50], [42, 52, 53], [30, 49, 50], [21, 49, 53]] : List (List ℕ)).getD a []).getD j 0
def in1338_DP (a : ℕ) : ℕ := ([3, 3, 1, 3, 2, 5, 3, 2, 4, 4, 5, 2, 3, 4, 2, 4, 0, 3, 1, 4, 0, 1, 2, 6, 7, 6, 6, 7, 6, 2, 3, 4, 4, 5, 4, 4, 5, 4, 2, 3, 4, 4, 5, 4, 4, 5, 4, 5, 4, 3, 5, 6, 5, 3, 4, 5, 7, 3, 3, 1, 5, 5, 3, 5, 5, 3, 5, 5, 4, 5, 6, 6, 6, 4, 4, 2] : List ℕ).getD a 0
def in1338_PAR (a : ℕ) : ℕ := ([7, 14, 16, 4, 18, 13, 4, 18, 1, 17, 9, 2, 11, 12, 2, 12, 16, 11, 16, 17, 20, 20, 21, 60, 25, 66, 61, 72, 67, 59, 29, 30, 57, 34, 62, 57, 37, 65, 59, 38, 39, 58, 43, 65, 58, 46, 62, 48, 49, 75, 74, 69, 73, 75, 53, 54, 23, 29, 38, 20, 32, 35, 22, 37, 43, 22, 46, 34, 39, 48, 55, 45, 33, 53, 49, 21] : List ℕ).getD a 0
def in1338_I (a b : ℕ) : Bool := (in1338_NI a).contains b || (in1338_NI b).contains a
theorem in1338_I_irrefl : ∀ a, a < 76 → in1338_I a a = false := by decide +kernel
theorem in1338_I_symm (a b : ℕ) : in1338_I a b = in1338_I b a := by
  unfold in1338_I; rw [Bool.or_comm]

theorem in1338_tN : ∀ a, a < 76 → ∀ b, b < 76 → in1338_I a b = true →
    b = in1338_NT a 0 ∨ b = in1338_NT a 1 ∨
      (b = in1338_NT a 2 ∧ a ≠ 16 ∧ a ≠ 10 ∧ a ≠ 20 ∧ a ≠ 56) := by decide +kernel

theorem in1338_tN2 : ∀ a, a < 76 → in1338_NT a 0 < 76 ∧ in1338_NT a 1 < 76 ∧
    (in1338_NT a 0 < 20 ↔ a < 20) ∧ (in1338_NT a 1 < 20 ↔ a < 20) ∧
    in1338_I a (in1338_NT a 0) = true ∧ in1338_I a (in1338_NT a 1) = true ∧
    in1338_NT a 0 ≠ in1338_NT a 1 ∧ in1338_NT a 0 ≠ in1338_NT a 2 ∧
    in1338_NT a 1 ≠ in1338_NT a 2 ∧
    ((a = 16 ∨ a = 10 ∨ a = 20 ∨ a = 56) →
      (in1338_NT a 0 ≠ 16 ∧ in1338_NT a 0 ≠ 10 ∧ in1338_NT a 0 ≠ 20 ∧ in1338_NT a 0 ≠ 56) ∧
      (in1338_NT a 1 ≠ 16 ∧ in1338_NT a 1 ≠ 10 ∧ in1338_NT a 1 ≠ 20 ∧ in1338_NT a 1 ≠ 56)) ∧
    ((a ≠ 16 ∧ a ≠ 10 ∧ a ≠ 20 ∧ a ≠ 56) →
      in1338_NT a 2 < 76 ∧ (in1338_NT a 2 < 20 ↔ a < 20) ∧
      in1338_I a (in1338_NT a 2) = true) := by decide +kernel

theorem in1338_tC : ∀ l, l < 76 → l = 16 ∨ l = 20 ∨ (in1338_PAR l < 76 ∧
    (in1338_PAR l < 20 ↔ l < 20) ∧ in1338_I l (in1338_PAR l) = true ∧
    in1338_DP (in1338_PAR l) < in1338_DP l) := by decide +kernel

def in1338_blk (k x : ℕ) : ℕ := if x < 20 * k then x / 20 else k + (x - 20 * k) / 56
def in1338_lab (k x : ℕ) : ℕ := if x < 20 * k then x % 20 else 20 + (x - 20 * k) % 56
def in1338_nxt (n b : ℕ) : ℕ := if b = n then 0 else b + 1
def in1338_prv (n b : ℕ) : ℕ := if b = 0 then n else b - 1
def in1338_op (k b : ℕ) : ℕ := if b < k then 16 else 20
def in1338_ip (k b : ℕ) : ℕ := if b < k then 10 else 56
def in1338_spl (k m x y : ℕ) : Prop :=
  in1338_blk k y = in1338_nxt (k + m - 1) (in1338_blk k x) ∧ in1338_lab k x = in1338_op k (in1338_blk k x) ∧
    in1338_lab k y = in1338_ip k (in1338_blk k y)
def in1338_adj (k m x y : ℕ) : Prop :=
  (in1338_blk k x = in1338_blk k y ∧ in1338_I (in1338_lab k x) (in1338_lab k y) = true) ∨
    in1338_spl k m x y ∨ in1338_spl k m y x
def in1338_third (k m x : ℕ) : ℕ :=
  if in1338_lab k x = in1338_op k (in1338_blk k x) then in1338_ip k (in1338_nxt (k + m - 1) (in1338_blk k x))
  else if in1338_lab k x = in1338_ip k (in1338_blk k x) then in1338_op k (in1338_prv (k + m - 1) (in1338_blk k x))
  else in1338_NT (in1338_lab k x) 2
abbrev in1338_P4 (l : ℕ) : Prop := l = 16 ∨ l = 10 ∨ l = 20 ∨ l = 56

theorem in1338_lab_lt (k x : ℕ) : in1338_lab k x < 76 := by
  unfold in1338_lab; split_ifs <;> omega
theorem in1338_cons (k x : ℕ) : in1338_blk k x < k ↔ in1338_lab k x < 20 := by
  unfold in1338_blk in1338_lab; split_ifs <;> omega
theorem in1338_prv_nxt (n b : ℕ) : in1338_prv n (in1338_nxt n b) = b := by
  by_cases h : b = n
  · simp [in1338_prv, in1338_nxt, h]
  · simp [in1338_prv, in1338_nxt, h]
theorem in1338_blk_lt (k m x : ℕ) (h : x < 20 * k + 56 * m) : in1338_blk k x < k + m := by
  unfold in1338_blk; split_ifs <;> omega
theorem in1338_uniq (k x y : ℕ) (h1 : in1338_blk k x = in1338_blk k y)
    (h2 : in1338_lab k x = in1338_lab k y) : x = y := by
  unfold in1338_blk at h1; unfold in1338_lab at h2; split_ifs at h1 h2 <;> omega
theorem in1338_ex (k m b l : ℕ) (hb : b < k + m) (hl : l < 76) (hc : b < k ↔ l < 20) :
    ∃ v : Fin (20 * k + 56 * m), in1338_blk k v.val = b ∧ in1338_lab k v.val = l := by
  by_cases h0 : b < k
  · refine ⟨⟨20 * b + l, by omega⟩, ?_, ?_⟩ <;> simp only [in1338_blk, in1338_lab] <;> split_ifs <;> omega
  · refine ⟨⟨20 * k + 56 * (b - k) + (l - 20), by omega⟩, ?_, ?_⟩ <;>
      simp only [in1338_blk, in1338_lab] <;> split_ifs <;> omega

theorem in1338_IP : ∀ a b, in1338_P4 a → in1338_P4 b → in1338_I a b = false := by
  rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide +kernel

theorem in1338_spl_lab (k m x y : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (h : in1338_spl k m x y) :
    in1338_blk k x ≠ in1338_blk k y ∧ ((in1338_lab k x = 16 ∧ in1338_lab k y = 56) ∨
      (in1338_lab k x = 20 ∧ in1338_lab k y = 56) ∨ (in1338_lab k x = 20 ∧ in1338_lab k y = 10) ∨
      (in1338_lab k x = 16 ∧ in1338_lab k y = 10)) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold in1338_nxt at h1; unfold in1338_op at h2; unfold in1338_ip at h3
  split_ifs at h1 h2 h3 <;> omega

theorem in1338_spl_P4 (k m x y : ℕ) (h : in1338_spl k m x y) :
    in1338_P4 (in1338_lab k x) ∧ in1338_P4 (in1338_lab k y) := by
  obtain ⟨-, h2, h3⟩ := h
  unfold in1338_op at h2; unfold in1338_ip at h3
  simp only [in1338_P4]
  constructor <;> split_ifs at h2 h3 <;> omega

theorem in1338_adj_symm (k m x y : ℕ) (h : in1338_adj k m x y) : in1338_adj k m y x := by
  rcases h with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨h1.symm, by rw [in1338_I_symm]; exact h2⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem in1338_adj_irrefl (k m x : ℕ) (h : in1338_adj k m x x) : False := by
  rcases h with ⟨-, h2⟩ | h | h
  · rw [in1338_I_irrefl _ (in1338_lab_lt k x)] at h2; exact Bool.false_ne_true h2
  · obtain ⟨-, h2, h3⟩ := h
    unfold in1338_op at h2; unfold in1338_ip at h3; split_ifs at h2 h3 <;> omega
  · obtain ⟨-, h2, h3⟩ := h
    unfold in1338_op at h2; unfold in1338_ip at h3; split_ifs at h2 h3 <;> omega

def in1338_G (k m : ℕ) : SimpleGraph (Fin (20 * k + 56 * m)) where
  Adj u v := in1338_adj k m u.val v.val
  symm := ⟨fun _ _ h => in1338_adj_symm k m _ _ h⟩
  loopless := ⟨fun _ h => in1338_adj_irrefl k m _ h⟩

theorem in1338_tH : ∀ a, a < 76 → ∀ b, b < 76 → in1338_I a b = true → b ∈ in1338_NH a := by
  decide +kernel

theorem in1338_hom (k m x y : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (h : in1338_adj k m x y) :
    in1338_lab k y ∈ in1338_NH (in1338_lab k x) := by
  rcases h with ⟨-, h⟩ | h | h
  · exact in1338_tH _ (in1338_lab_lt k x) _ (in1338_lab_lt k y) h
  · rcases (in1338_spl_lab k m x y hk hm h).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
      decide +kernel
  · rcases (in1338_spl_lab k m y x hk hm h).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
      decide +kernel

theorem in1338_spl_spl (k m x y z : ℕ)
    (hy : in1338_spl k m x y ∨ in1338_spl k m y x) (hz : in1338_spl k m x z ∨ in1338_spl k m z x) :
    in1338_blk k y = in1338_blk k z ∧ in1338_lab k y = in1338_lab k z := by
  have cx := in1338_cons k x
  have cy := in1338_cons k y
  have cz := in1338_cons k z
  rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    obtain ⟨a1, a2, a3⟩ := hy <;> obtain ⟨b1, b2, b3⟩ := hz <;>
    unfold in1338_nxt at a1 b1 <;> unfold in1338_op at a2 b2 <;> unfold in1338_ip at a3 b3 <;>
    split_ifs at a1 b1 a2 b2 a3 b3 <;> omega

theorem in1338_blk_eq (k m x y z : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hy : in1338_adj k m x y)
    (hz : in1338_adj k m x z) (hl : in1338_lab k y = in1338_lab k z) :
    in1338_blk k y = in1338_blk k z := by
  rcases hy with ⟨hy1, hy2⟩ | hy | hy <;> rcases hz with ⟨hz1, hz2⟩ | hz | hz
  · omega
  · obtain ⟨p1, p2⟩ := in1338_spl_P4 k m x z hz
    rw [in1338_IP _ _ p1 (hl ▸ p2)] at hy2; exact absurd hy2 Bool.false_ne_true
  · obtain ⟨p2, p1⟩ := in1338_spl_P4 k m z x hz
    rw [in1338_IP _ _ p1 (hl ▸ p2)] at hy2; exact absurd hy2 Bool.false_ne_true
  · obtain ⟨p1, p2⟩ := in1338_spl_P4 k m x y hy
    rw [in1338_IP _ _ p1 (hl.symm ▸ p2)] at hz2; exact absurd hz2 Bool.false_ne_true
  · exact (in1338_spl_spl k m x y z (Or.inl hy) (Or.inl hz)).1
  · exact (in1338_spl_spl k m x y z (Or.inl hy) (Or.inr hz)).1
  · obtain ⟨p2, p1⟩ := in1338_spl_P4 k m y x hy
    rw [in1338_IP _ _ p1 (hl.symm ▸ p2)] at hz2; exact absurd hz2 Bool.false_ne_true
  · exact (in1338_spl_spl k m x y z (Or.inr hy) (Or.inl hz)).1
  · exact (in1338_spl_spl k m x y z (Or.inr hy) (Or.inr hz)).1

theorem in1338_inj (k m x y z : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hy : in1338_adj k m x y)
    (hz : in1338_adj k m x z) (hl : in1338_lab k y = in1338_lab k z) : y = z :=
  in1338_uniq k y z (in1338_blk_eq k m x y z hk hm hy hz hl) hl

theorem in1338_port (k m x y z : ℕ) (hy : in1338_adj k m x y) (hz : in1338_adj k m x z)
    (px : in1338_P4 (in1338_lab k x)) (py : in1338_P4 (in1338_lab k y))
    (pz : in1338_P4 (in1338_lab k z)) : y = z := by
  have hy' : in1338_spl k m x y ∨ in1338_spl k m y x := by
    rcases hy with ⟨-, hy2⟩ | hy | hy
    · rw [in1338_IP _ _ px py] at hy2; exact absurd hy2 Bool.false_ne_true
    · exact Or.inl hy
    · exact Or.inr hy
  have hz' : in1338_spl k m x z ∨ in1338_spl k m z x := by
    rcases hz with ⟨-, hz2⟩ | hz | hz
    · rw [in1338_IP _ _ px pz] at hz2; exact absurd hz2 Bool.false_ne_true
    · exact Or.inl hz
    · exact Or.inr hz
  obtain ⟨e1, e2⟩ := in1338_spl_spl k m x y z hy' hz'
  exact in1338_uniq k y z e1 e2

theorem in1338_third_cases (k m x : ℕ) :
    ((in1338_lab k x ≠ 16 ∧ in1338_lab k x ≠ 10 ∧ in1338_lab k x ≠ 20 ∧ in1338_lab k x ≠ 56) ∧
      in1338_lab k x ≠ in1338_op k (in1338_blk k x) ∧ in1338_lab k x ≠ in1338_ip k (in1338_blk k x) ∧
      in1338_third k m x = in1338_NT (in1338_lab k x) 2) ∨
    ((in1338_lab k x = 16 ∨ in1338_lab k x = 10 ∨ in1338_lab k x = 20 ∨ in1338_lab k x = 56) ∧
      (in1338_third k m x = 16 ∨ in1338_third k m x = 10 ∨ in1338_third k m x = 20 ∨
        in1338_third k m x = 56)) := by
  have cx := in1338_cons k x
  unfold in1338_third in1338_op in1338_ip
  split_ifs <;> omega

theorem in1338_nb_fwd (k m x y : ℕ) (h : in1338_adj k m x y) :
    in1338_lab k y = in1338_NT (in1338_lab k x) 0 ∨ in1338_lab k y = in1338_NT (in1338_lab k x) 1 ∨
      in1338_lab k y = in1338_third k m x := by
  rcases h with ⟨h1, h2⟩ | h | h
  · rcases in1338_tN _ (in1338_lab_lt k x) _ (in1338_lab_lt k y) h2 with e | e | ⟨e, np⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · right; right
      rcases in1338_third_cases k m x with ⟨-, -, -, h3⟩ | ⟨h3, -⟩
      · rw [h3]; exact e
      · omega
  · right; right
    obtain ⟨a1, a2, a3⟩ := h
    unfold in1338_third; rw [if_pos a2, a3, a1]
  · right; right
    obtain ⟨a1, a2, a3⟩ := h
    have hne : in1338_lab k x ≠ in1338_op k (in1338_blk k x) := by
      rw [a3]; unfold in1338_op in1338_ip; split_ifs <;> omega
    unfold in1338_third; rw [if_neg hne, if_pos a3, a2]; congr 1
    rw [a1, in1338_prv_nxt]

theorem in1338_nb_bwd (k m : ℕ) (hk : 1 ≤ k) (v : Fin (20 * k + 56 * m)) (l : ℕ)
    (hl : l = in1338_NT (in1338_lab k v.val) 0 ∨ l = in1338_NT (in1338_lab k v.val) 1 ∨
      l = in1338_third k m v.val) :
    ∃ w : Fin (20 * k + 56 * m), (in1338_G k m).Adj v w ∧ in1338_lab k w.val = l := by
  obtain ⟨n0, n1, c0, c1, i0, i1, -, -, -, -, hnp⟩ := in1338_tN2 _ (in1338_lab_lt k v.val)
  have cv := in1338_cons k v.val
  have bv := in1338_blk_lt k m v.val v.isLt
  rcases hl with rfl | rfl | rfl
  · obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_blk k v.val) _ bv n0 (by omega)
    exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i0⟩, hw2⟩
  · obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_blk k v.val) _ bv n1 (by omega)
    exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i1⟩, hw2⟩
  · by_cases k1 : in1338_lab k v.val = in1338_op k (in1338_blk k v.val)
    · obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_nxt (k + m - 1) (in1338_blk k v.val))
        (in1338_ip k (in1338_nxt (k + m - 1) (in1338_blk k v.val)))
        (by unfold in1338_nxt; split_ifs <;> omega) (by unfold in1338_ip; split_ifs <;> omega)
        (by unfold in1338_ip; split_ifs <;> omega)
      refine ⟨w, Or.inr (Or.inl ⟨hw1, k1, by rw [hw2, hw1]⟩), ?_⟩
      rw [hw2]; unfold in1338_third; rw [if_pos k1]
    · by_cases k2 : in1338_lab k v.val = in1338_ip k (in1338_blk k v.val)
      · obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_prv (k + m - 1) (in1338_blk k v.val))
          (in1338_op k (in1338_prv (k + m - 1) (in1338_blk k v.val)))
          (by unfold in1338_prv; split_ifs <;> omega) (by unfold in1338_op; split_ifs <;> omega)
          (by unfold in1338_op; split_ifs <;> omega)
        refine ⟨w, Or.inr (Or.inr ⟨?_, by rw [hw2, hw1], k2⟩), ?_⟩
        · rw [hw1]; unfold in1338_nxt in1338_prv; split_ifs <;> omega
        · rw [hw2]; unfold in1338_third; rw [if_neg k1, if_pos k2]
      · rcases in1338_third_cases k m v.val with ⟨np, -, -, h3⟩ | ⟨h3, -⟩
        · obtain ⟨n2, c2, i2⟩ := hnp np
          obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_blk k v.val) _ bv n2 (by omega)
          exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i2⟩, by rw [hw2, h3]⟩
        · exfalso
          unfold in1338_op at k1; unfold in1338_ip at k2
          split_ifs at k1 k2 <;> omega

theorem in1338_cubic (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (v : Fin (20 * k + 56 * m)) :
    ((in1338_G k m).neighborSet v).ncard = 3 := by
  have hinjOn : Set.InjOn (fun w : Fin (20 * k + 56 * m) => in1338_lab k w.val)
      ((in1338_G k m).neighborSet v) :=
    fun w1 h1 w2 h2 e => Fin.ext (in1338_inj k m _ _ _ hk hm h1 h2 e)
  rw [← Set.InjOn.ncard_image hinjOn]
  obtain ⟨-, -, -, -, -, -, d01, d02, d12, hp, -⟩ := in1338_tN2 _ (in1338_lab_lt k v.val)
  have himg : (fun w : Fin (20 * k + 56 * m) => in1338_lab k w.val) '' (in1338_G k m).neighborSet v =
      {in1338_NT (in1338_lab k v.val) 0, in1338_NT (in1338_lab k v.val) 1, in1338_third k m v.val} := by
    ext x
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact in1338_nb_fwd k m _ _ hw
    · intro hx
      exact in1338_nb_bwd k m hk v x hx
  rw [himg]
  refine Set.ncard_eq_three.mpr ⟨_, _, _, d01, ?_, ?_, rfl⟩
  · rcases in1338_third_cases k m v.val with ⟨-, -, -, h3⟩ | ⟨h3, h4⟩
    · rw [h3]; exact d02
    · have := (hp h3).1; omega
  · rcases in1338_third_cases k m v.val with ⟨-, -, -, h3⟩ | ⟨h3, h4⟩
    · rw [h3]; exact d12
    · have := (hp h3).2; omega

abbrev in1338_W (a b c : ℕ) : Prop := c ≠ a ∧ ¬ (in1338_P4 a ∧ in1338_P4 b ∧ in1338_P4 c)

theorem in1338_tG3 : ∀ a, a < 76 → ∀ b ∈ in1338_NH a, ∀ c ∈ in1338_NH b, in1338_W a b c →
    a ∈ in1338_NH c → in1338_W b c a → in1338_W c a b → False := by decide +kernel
theorem in1338_tG4 : ∀ a, a < 76 → ∀ b ∈ in1338_NH a, ∀ c ∈ in1338_NH b, in1338_W a b c →
    ∀ d ∈ in1338_NH c, in1338_W b c d → a ∈ in1338_NH d → in1338_W c d a → in1338_W d a b →
    False := by decide +kernel

theorem in1338_Wv (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (x y z : Fin (20 * k + 56 * m))
    (hy : (in1338_G k m).Adj y x) (hz : (in1338_G k m).Adj x z) (hne : y ≠ z) :
    in1338_W (in1338_lab k y.val) (in1338_lab k x.val) (in1338_lab k z.val) := by
  refine ⟨fun e => hne (Fin.ext (in1338_inj k m _ _ _ hk hm hy.symm hz e.symm)), ?_⟩
  rintro ⟨p1, p2, p3⟩
  exact hne (Fin.ext (in1338_port k m _ _ _ hy.symm hz p2 p1 p3))

theorem in1338_girth (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : (5 : ℕ∞) ≤ (in1338_G k m).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have hl := hw.three_le_length
  by_contra hb
  have hlt : w.length < 5 := by
    by_contra h
    exact hb (by exact_mod_cast (not_lt.mp h))
  have hne : ∀ i j, i < w.length → j < w.length → i ≠ j → w.getVert i ≠ w.getVert j := by
    intro i j hi hj hij he
    apply hij
    apply hw.getVert_injOn' _ _ he <;> simp only [Set.mem_ofPred_eq] <;> omega
  have hadj : ∀ j, j < w.length →
      in1338_lab k (w.getVert (j+1)).val ∈ in1338_NH (in1338_lab k (w.getVert j).val) :=
    fun j hj => in1338_hom k m _ _ hk hm (w.adj_getVert_succ hj)
  have hend : w.getVert w.length = w.getVert 0 := by rw [w.getVert_length, w.getVert_zero]
  have hNB : ∀ j, j + 1 < w.length → in1338_W (in1338_lab k (w.getVert j).val)
      (in1338_lab k (w.getVert (j+1)).val) (in1338_lab k (w.getVert (j+2)).val) := by
    intro j hj
    have h1 : (in1338_G k m).Adj (w.getVert (j+1)) (w.getVert (j+1+1)) := w.adj_getVert_succ (by omega)
    have h2 : (in1338_G k m).Adj (w.getVert j) (w.getVert (j+1)) := w.adj_getVert_succ (by omega)
    refine in1338_Wv k m hk hm _ _ _ h2 h1 ?_
    by_cases hj2 : j + 2 < w.length
    · exact (hne (j+2) j hj2 (by omega) (by omega)).symm
    · have e2 : j + 1 + 1 = w.length := by omega
      rw [e2, hend]
      exact (hne 0 j (by omega) (by omega) (by omega)).symm
  have hW : in1338_W (in1338_lab k (w.getVert (w.length - 1)).val) (in1338_lab k (w.getVert 0).val)
      (in1338_lab k (w.getVert 1).val) := by
    have h1 : (in1338_G k m).Adj (w.getVert 0) (w.getVert (0+1)) := w.adj_getVert_succ (by omega)
    have h2 : (in1338_G k m).Adj (w.getVert (w.length - 1)) (w.getVert (w.length - 1 + 1)) :=
      w.adj_getVert_succ (by omega)
    rw [show w.length - 1 + 1 = w.length by omega, hend] at h2
    exact in1338_Wv k m hk hm _ _ _ h2 h1 (hne (w.length - 1) 1 (by omega) (by omega) (by omega))
  have h0 := in1338_lab_lt k (w.getVert 0).val
  have hk' : w.length = 3 ∨ w.length = 4 := by omega
  rcases hk' with hk' | hk'
  · have a0 := hadj 0 (by omega)
    have a1 := hadj 1 (by omega)
    have a2 := hadj 2 (by omega)
    have n0 := hNB 0 (by omega)
    have n1 := hNB 1 (by omega)
    rw [show (2 : ℕ) + 1 = w.length by omega, hend] at a2 n1
    rw [show w.length - 1 = 2 by omega] at hW
    exact in1338_tG3 _ h0 _ a0 _ a1 n0 a2 n1 hW
  · have a0 := hadj 0 (by omega)
    have a1 := hadj 1 (by omega)
    have a2 := hadj 2 (by omega)
    have a3 := hadj 3 (by omega)
    have n0 := hNB 0 (by omega)
    have n1 := hNB 1 (by omega)
    have n2 := hNB 2 (by omega)
    rw [show (3 : ℕ) + 1 = w.length by omega, hend] at a3
    rw [show (2 : ℕ) + 2 = w.length by omega, hend] at n2
    rw [show w.length - 1 = 3 by omega] at hW
    exact in1338_tG4 _ h0 _ a0 _ a1 n0 _ a2 n1 a3 n2 hW

theorem in1338_reach_op (k m : ℕ) : ∀ n, ∀ x y : Fin (20 * k + 56 * m),
    in1338_blk k y.val = in1338_blk k x.val → in1338_lab k y.val = in1338_op k (in1338_blk k x.val) →
    in1338_DP (in1338_lab k x.val) < n → (in1338_G k m).Reachable x y := by
  intro n
  induction n with
  | zero => intro x y _ _ h; omega
  | succ n ih =>
    intro x y hb hl hd
    have cx := in1338_cons k x.val
    have hroot : in1338_lab k x.val = in1338_op k (in1338_blk k x.val) → (in1338_G k m).Reachable x y := by
      intro h
      have : x = y := Fin.ext (in1338_uniq k _ _ hb.symm (h.trans hl.symm))
      rw [this]
    rcases in1338_tC _ (in1338_lab_lt k x.val) with h | h | ⟨p1, p2, p3, p4⟩
    · exact hroot (by unfold in1338_op; split_ifs <;> omega)
    · exact hroot (by unfold in1338_op; split_ifs <;> omega)
    · obtain ⟨z, hz1, hz2⟩ := in1338_ex k m (in1338_blk k x.val) _ (in1338_blk_lt k m _ x.isLt) p1 (by omega)
      have hxz : (in1338_G k m).Adj x z := Or.inl ⟨hz1.symm, by rw [hz2]; exact p3⟩
      exact hxz.reachable.trans (ih z y (by rw [hz1, hb]) (by rw [hz1]; exact hl) (by rw [hz2]; omega))

theorem in1338_connected (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : (in1338_G k m).Connected := by
  obtain ⟨r, hr1, hr2⟩ := in1338_ex k m 0 16 (by omega) (by norm_num) (by omega)
  have hB : ∀ n, ∀ y : Fin (20 * k + 56 * m), in1338_lab k y.val = in1338_op k (in1338_blk k y.val) →
      (in1338_blk k y.val = 0 ∨ k + m - 1 - in1338_blk k y.val < n) → (in1338_G k m).Reachable y r := by
    intro n
    induction n with
    | zero =>
      intro y hl hn
      have hb0 : in1338_blk k y.val = 0 := by omega
      have : y = r := Fin.ext (in1338_uniq k _ _ (hb0.trans hr1.symm)
        (by rw [hl, hr2, hb0]; unfold in1338_op; rw [if_pos (by omega)]))
      rw [this]
    | succ n ih =>
      intro y hl hn
      by_cases hb0 : in1338_blk k y.val = 0
      · have : y = r := Fin.ext (in1338_uniq k _ _ (hb0.trans hr1.symm)
          (by rw [hl, hr2, hb0]; unfold in1338_op; rw [if_pos (by omega)]))
        rw [this]
      · have by' := in1338_blk_lt k m _ y.isLt
        obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_nxt (k + m - 1) (in1338_blk k y.val))
          (in1338_ip k (in1338_nxt (k + m - 1) (in1338_blk k y.val)))
          (by unfold in1338_nxt; split_ifs <;> omega) (by unfold in1338_ip; split_ifs <;> omega)
          (by unfold in1338_ip; split_ifs <;> omega)
        have hyw : (in1338_G k m).Adj y w := Or.inr (Or.inl ⟨hw1, hl, by rw [hw2, hw1]⟩)
        obtain ⟨w', hw1', hw2'⟩ := in1338_ex k m (in1338_blk k w.val) (in1338_op k (in1338_blk k w.val))
          (in1338_blk_lt k m _ w.isLt) (by unfold in1338_op; split_ifs <;> omega)
          (by unfold in1338_op; split_ifs <;> omega)
        refine hyw.reachable.trans ((in1338_reach_op k m _ w w' hw1' hw2' (Nat.lt_succ_self _)).trans ?_)
        refine ih w' (by rw [hw2', hw1']) ?_
        rw [hw1', hw1]; unfold in1338_nxt; split_ifs <;> omega
  have hall : ∀ x : Fin (20 * k + 56 * m), (in1338_G k m).Reachable x r := by
    intro x
    obtain ⟨x', h1, h2⟩ := in1338_ex k m (in1338_blk k x.val) (in1338_op k (in1338_blk k x.val))
      (in1338_blk_lt k m _ x.isLt) (by unfold in1338_op; split_ifs <;> omega)
      (by unfold in1338_op; split_ifs <;> omega)
    refine (in1338_reach_op k m _ x x' h1 h2 (Nat.lt_succ_self _)).trans ?_
    exact hB (k + m) x' (by rw [h2, h1]) (by right; omega)
  have : Nonempty (Fin (20 * k + 56 * m)) := ⟨r⟩
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

def in1338_FL (t : Bool) : List (ℕ × ℕ) := (if t then [(2, 11), (2, 16), (4, 3), (4, 18), (7, 0), (7, 14), (8, 1), (8, 5), (13, 6), (13, 12), (17, 9), (17, 19)] else [(0, 7), (0, 9), (6, 4), (6, 13), (8, 1), (8, 5), (2, 11), (2, 16), (19, 3), (19, 15)]) ++ [(21, 20), (21, 22), (24, 23), (24, 25), (27, 26), (27, 28), (30, 29), (30, 31), (33, 32), (33, 34), (36, 35), (36, 37), (39, 38), (39, 40), (42, 41), (42, 43), (45, 44), (45, 46), (48, 47), (48, 49), (51, 50), (51, 52), (54, 53), (54, 55)]

theorem in1338_tF1 : ∀ t : Bool, ∀ p ∈ in1338_FL t, p.1 < 76 ∧ p.2 < 76 ∧ (p.1 < 20 ↔ p.2 < 20) ∧
    in1338_I p.1 p.2 = true := by decide +kernel
theorem in1338_tF2 : ∀ t : Bool, ∀ p ∈ in1338_FL t, ∀ q ∈ in1338_FL t,
    q.2 ≠ p.1 ∧ (q.2 = p.2 → q.1 = p.1) := by decide +kernel
theorem in1338_tF3 : ∀ t : Bool, ∀ p ∈ in1338_FL t, ∀ q ∈ in1338_FL t, p.1 = q.1 →
    ∀ r ∈ in1338_FL t, q.1 = r.1 → p.2 = q.2 ∨ p.2 = r.2 ∨ q.2 = r.2 := by decide +kernel
theorem in1338_tF4 : ∀ t : Bool, ∀ p ∈ in1338_FL t,
    ∃ c, c < 76 ∧ (p.1, c) ∈ in1338_FL t ∧ c ≠ p.2 := by decide +kernel

def in1338_Cov (t : Bool) (l : ℕ) : Prop :=
  ∃ p ∈ in1338_FL t, p.1 = l ∨ p.2 = l

instance in1338_CovDec (t : Bool) : DecidablePred (in1338_Cov t) := fun l => by
  unfold in1338_Cov; infer_instance

theorem in1338_tF6 : ∀ t : Bool,
    ((Finset.range 20).filter (fun j => ¬ in1338_Cov t j)).card = (if t then 2 else 5) ∧
    ((Finset.range 56).filter (fun j => ¬ in1338_Cov t (20 + j))).card = 20 := by
  decide +kernel

theorem in1338_tF5n : ∀ t : Bool, ∀ a, a < 76 → ∀ b ∈ in1338_NH a,
    ∃ p ∈ in1338_FL t, (p.1 = a ∧ p.2 ≠ b) ∨ (p.2 = a ∧ p.1 ≠ b) ∨ (p.1 = b ∧ p.2 ≠ a) ∨
      (p.2 = b ∧ p.1 ≠ a) := by decide +kernel
theorem in1338_tF5 (t : Bool) (a : ℕ) (ha : a < 76) (b : ℕ) (hb : b ∈ in1338_NH a) :
    ∃ c, c < 76 ∧ ((((a, c) ∈ in1338_FL t ∨ (c, a) ∈ in1338_FL t) ∧ c ≠ b) ∨
      (((b, c) ∈ in1338_FL t ∨ (c, b) ∈ in1338_FL t) ∧ c ≠ a)) := by
  obtain ⟨⟨p1, p2⟩, hp, h⟩ := in1338_tF5n t a ha b hb
  have q := in1338_tF1 t _ hp
  dsimp only at h q
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨p2, q.2.1, Or.inl ⟨Or.inl hp, h⟩⟩
  · exact ⟨p1, q.1, Or.inl ⟨Or.inr hp, h⟩⟩
  · exact ⟨p2, q.2.1, Or.inr ⟨Or.inl hp, h⟩⟩
  · exact ⟨p1, q.1, Or.inr ⟨Or.inr hp, h⟩⟩

def in1338_isC (t : Bool) (k m : ℕ) (e : Sym2 (Fin (20 * k + 56 * m))) (u : Fin (20 * k + 56 * m)) : Prop :=
  ∃ v : Fin (20 * k + 56 * m), e = s(u, v) ∧ in1338_blk k u.val = in1338_blk k v.val ∧
    (in1338_lab k u.val, in1338_lab k v.val) ∈ in1338_FL t
def in1338_Rp (t : Bool) (k m : ℕ) (e : Sym2 (Fin (20 * k + 56 * m))) : Prop :=
  ∃ u, in1338_isC t k m e u
noncomputable def in1338_R (t : Bool) (k m : ℕ) : Finset (in1338_G k m).edgeSet :=
  (Set.toFinite {e : (in1338_G k m).edgeSet | in1338_Rp t k m e.1}).toFinset
noncomputable def in1338_B (k m : ℕ) (i : Fin k) : Finset (in1338_G k m).edgeSet :=
  (Set.toFinite {e : (in1338_G k m).edgeSet |
    ∃ u, in1338_isC true k m e.1 u ∧ in1338_blk k u.val = i.val}).toFinset

theorem in1338_mem_R (t : Bool) (k m : ℕ) (e : (in1338_G k m).edgeSet) :
    e ∈ in1338_R t k m ↔ in1338_Rp t k m e.1 := by
  simp [in1338_R]
theorem in1338_mem_B (k m : ℕ) (i : Fin k) (e : (in1338_G k m).edgeSet) :
    e ∈ in1338_B k m i ↔ ∃ u, in1338_isC true k m e.1 u ∧ in1338_blk k u.val = i.val := by
  simp [in1338_B]

theorem in1338_isC_mem (t : Bool) (k m : ℕ) (e : Sym2 (Fin (20 * k + 56 * m))) (u : Fin (20 * k + 56 * m))
    (h : in1338_isC t k m e u) : u ∈ e := by
  obtain ⟨v, rfl, -⟩ := h
  exact Sym2.mem_mk_left _ _

theorem in1338_FC (t : Bool) (k m : ℕ) (e f : Sym2 (Fin (20 * k + 56 * m)))
    (u u' x : Fin (20 * k + 56 * m)) (h : in1338_isC t k m e u) (h' : in1338_isC t k m f u')
    (hx : x ∈ e) (hx' : x ∈ f) : u = u' := by
  obtain ⟨v, rfl, hb, hF⟩ := h
  obtain ⟨v', rfl, hb', hF'⟩ := h'
  rw [Sym2.mem_iff] at hx hx'
  have t2 := in1338_tF2 t _ hF _ hF'
  have t2' := in1338_tF2 t _ hF' _ hF
  dsimp only at t2 t2'
  rcases hx with h1 | h1 <;> rcases hx' with h2 | h2
  · exact h1.symm.trans h2
  · exact absurd (by rw [← h2, h1]) t2.1
  · exact absurd (by rw [← h1, h2]) t2'.1
  · have e : v = v' := h1.symm.trans h2
    subst e
    exact Fin.ext (in1338_uniq k _ _ (hb.trans hb'.symm) (t2'.2 rfl))

theorem in1338_L3 (t : Bool) (k m : ℕ) (a b c : Sym2 (Fin (20 * k + 56 * m))) (x : Fin (20 * k + 56 * m))
    (ha : in1338_Rp t k m a) (hb : in1338_Rp t k m b) (hc : in1338_Rp t k m c)
    (xa : x ∈ a) (xb : x ∈ b) (xc : x ∈ c) : a = b ∨ a = c ∨ b = c := by
  obtain ⟨u0, h0⟩ := ha
  obtain ⟨u1, h1⟩ := hb
  obtain ⟨u2, h2⟩ := hc
  have e1 : u0 = u1 := in1338_FC t k m _ _ _ _ x h0 h1 xa xb
  have e2 : u0 = u2 := in1338_FC t k m _ _ _ _ x h0 h2 xa xc
  subst e1; subst e2
  obtain ⟨v0, rfl, b0, F0⟩ := h0
  obtain ⟨v1, rfl, b1, F1⟩ := h1
  obtain ⟨v2, rfl, b2, F2⟩ := h2
  rcases in1338_tF3 t _ F0 _ F1 rfl _ F2 rfl with e | e | e
  · left; rw [show v0 = v1 from Fin.ext (in1338_uniq k _ _ (b0.symm.trans b1) e)]
  · right; left; rw [show v0 = v2 from Fin.ext (in1338_uniq k _ _ (b0.symm.trans b2) e)]
  · right; right; rw [show v1 = v2 from Fin.ext (in1338_uniq k _ _ (b1.symm.trans b2) e)]

theorem in1338_L2 (t : Bool) (k m : ℕ) (u v : Fin (20 * k + 56 * m)) (f : Sym2 (Fin (20 * k + 56 * m)))
    (hb : in1338_blk k u.val = in1338_blk k v.val)
    (hF : (in1338_lab k u.val, in1338_lab k v.val) ∈ in1338_FL t)
    (hf : in1338_Rp t k m f) (hv : v ∈ f) : f = s(u, v) := by
  obtain ⟨u', h'⟩ := hf
  have hu : u = u' := in1338_FC t k m s(u, v) f u u' v ⟨v, rfl, hb, hF⟩ h' (Sym2.mem_mk_right _ _) hv
  subst hu
  obtain ⟨v', rfl, hb', hF'⟩ := h'
  rw [Sym2.mem_iff] at hv
  have t2 := (in1338_tF2 t _ hF _ hF).1
  dsimp only at t2
  rcases hv with h | h
  · exact absurd (by rw [h]) t2
  · rw [h]

theorem in1338_FA (t : Bool) (k m : ℕ) (u v : Fin (20 * k + 56 * m))
    (hb : in1338_blk k u.val = in1338_blk k v.val)
    (hF : (in1338_lab k u.val, in1338_lab k v.val) ∈ in1338_FL t) : (in1338_G k m).Adj u v :=
  Or.inl ⟨hb, (in1338_tF1 t _ hF).2.2.2⟩

theorem in1338_EX (t : Bool) (k m : ℕ) (x : Fin (20 * k + 56 * m)) (c : ℕ)
    (hc : (in1338_lab k x.val, c) ∈ in1338_FL t ∨ (c, in1338_lab k x.val) ∈ in1338_FL t) :
    ∃ w : Fin (20 * k + 56 * m), in1338_lab k w.val = c ∧ ∃ f ∈ in1338_R t k m, f.1 = s(x, w) := by
  have cx := in1338_cons k x.val
  have bx := in1338_blk_lt k m _ x.isLt
  rcases hc with h | h
  · have p := in1338_tF1 t _ h
    dsimp only at p
    obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_blk k x.val) c bx p.2.1 (by omega)
    have hF : (in1338_lab k x.val, in1338_lab k w.val) ∈ in1338_FL t := by rw [hw2]; exact h
    exact ⟨w, hw2, ⟨s(x, w), (SimpleGraph.mem_edgeSet _).2 (in1338_FA t k m x w hw1.symm hF)⟩,
      (in1338_mem_R t k m _).2 ⟨x, w, rfl, hw1.symm, hF⟩, rfl⟩
  · have p := in1338_tF1 t _ h
    dsimp only at p
    obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_blk k x.val) c bx p.1 (by omega)
    have hF : (in1338_lab k w.val, in1338_lab k x.val) ∈ in1338_FL t := by rw [hw2]; exact h
    exact ⟨w, hw2, ⟨s(x, w), (SimpleGraph.mem_edgeSet _).2 (in1338_FA t k m w x hw1 hF).symm⟩,
      (in1338_mem_R t k m _).2 ⟨w, x, Sym2.eq_swap, hw1, hF⟩, rfl⟩

theorem in1338_sumA (g : ℕ → ℕ) : ∀ k, ∑ x ∈ Finset.range (20 * k), g (x % 20) =
    k * ∑ j ∈ Finset.range 20, g j := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 20 * (k + 1) = 20 * k + 20 by ring, Finset.sum_range_add, ih]
    have : ∀ x ∈ Finset.range 20, g ((20 * k + x) % 20) = g x := by
      intro x hx; rw [Finset.mem_range] at hx; congr 1; omega
    rw [Finset.sum_congr rfl this]; ring

theorem in1338_sumB (g : ℕ → ℕ) : ∀ m, ∑ x ∈ Finset.range (56 * m), g (20 + x % 56) =
    m * ∑ j ∈ Finset.range 56, g (20 + j) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 56 * (m + 1) = 56 * m + 56 by ring, Finset.sum_range_add, ih]
    have : ∀ x ∈ Finset.range 56, g (20 + (56 * m + x) % 56) = g (20 + x) := by
      intro x hx; rw [Finset.mem_range] at hx; congr 1; omega
    rw [Finset.sum_congr rfl this]; ring

theorem in1338_cnt_range (t : Bool) (k m : ℕ) :
    ((Finset.range (20 * k + 56 * m)).filter (fun x => ¬ in1338_Cov t (in1338_lab k x))).card =
      (if t then 2 else 5) * k + 20 * m := by
  rw [Finset.card_filter, Finset.sum_range_add]
  have h1 : ∀ x ∈ Finset.range (20 * k), (if ¬ in1338_Cov t (in1338_lab k x) then 1 else 0) =
      (fun l => if ¬ in1338_Cov t l then 1 else 0) (x % 20) := by
    intro x hx; rw [Finset.mem_range] at hx
    simp only; rw [show in1338_lab k x = x % 20 by unfold in1338_lab; rw [if_pos hx]]
  have h2 : ∀ x ∈ Finset.range (56 * m), (if ¬ in1338_Cov t (in1338_lab k (20 * k + x)) then 1 else 0) =
      (fun l => if ¬ in1338_Cov t l then 1 else 0) (20 + x % 56) := by
    intro x hx
    simp only; rw [show in1338_lab k (20 * k + x) = 20 + x % 56 by
      unfold in1338_lab; rw [if_neg (by omega)]; congr 1; omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    in1338_sumA (fun l => if ¬ in1338_Cov t l then 1 else 0),
    in1338_sumB (fun l => if ¬ in1338_Cov t l then 1 else 0)]
  obtain ⟨c1, c2⟩ := in1338_tF6 t
  rw [Finset.card_filter] at c1 c2

  rw [c1, c2]; ring

theorem in1338_cnt (t : Bool) (k m : ℕ) :
    (Finset.univ.filter (fun v : Fin (20 * k + 56 * m) => ¬ in1338_Cov t (in1338_lab k v.val))).card =
      (if t then 2 else 5) * k + 20 * m := by
  rw [← in1338_cnt_range t k m, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.isLt, hv⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

theorem in1338_unc_iff (t : Bool) (k m : ℕ) (v : Fin (20 * k + 56 * m)) :
    (∀ e ∈ in1338_R t k m, v ∉ e.1) ↔ ¬ in1338_Cov t (in1338_lab k v.val) := by
  constructor
  · rintro h ⟨⟨p1, p2⟩, hp, hcc⟩
    dsimp only at hcc
    rcases hcc with rfl | rfl
    · obtain ⟨w, -, f, hf, hfe⟩ := in1338_EX t k m v p2 (Or.inl hp)
      exact h f hf (by rw [hfe]; exact Sym2.mem_mk_left _ _)
    · obtain ⟨w, -, f, hf, hfe⟩ := in1338_EX t k m v p1 (Or.inr hp)
      exact h f hf (by rw [hfe]; exact Sym2.mem_mk_left _ _)
  · intro h e he hv
    apply h
    rw [in1338_mem_R] at he
    obtain ⟨u, w, hew, hb, hF⟩ := he
    rw [hew, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨_, hF, Or.inl rfl⟩
    · exact ⟨_, hF, Or.inr rfl⟩

theorem in1338_noTri (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (a b d : Fin (20 * k + 56 * m))
    (h1 : (in1338_G k m).Adj a b) (h2 : (in1338_G k m).Adj b d) (h3 : (in1338_G k m).Adj d a) : False :=
  in1338_tG3 _ (in1338_lab_lt k a.val) _ (in1338_hom k m _ _ hk hm h1) _ (in1338_hom k m _ _ hk hm h2)
    (in1338_Wv k m hk hm b a d h1 h2 h3.ne.symm) (in1338_hom k m _ _ hk hm h3)
    (in1338_Wv k m hk hm d b a h2 h3 h1.ne.symm) (in1338_Wv k m hk hm a d b h3 h1 h2.ne.symm)

theorem in1338_forest (t : Bool) (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    op309_uncolored_almost_star_forest (in1338_G k m) (in1338_R t k m) ∧
    (∀ v, ((in1338_R t k m).filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ in1338_R t k m, ¬ ∃ a b, e.1 = s(a,b) ∧
      ((in1338_R t k m).filter fun f => a ∈ f.1).card = 2 ∧
      ((in1338_R t k m).filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : (in1338_G k m).edgeSet, (∃ f, (in1338_G k m).lineGraph.Adj e f) →
      ∃ f ∈ in1338_R t k m, (in1338_G k m).lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ in1338_R t k m, v ∉ e.1).card = (if t then 2 else 5) * k + 20 * m := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [in1338_mem_R] at he
    obtain ⟨u, v, hev, hb, hF⟩ := he
    obtain ⟨c, hc, hF2, hne⟩ := in1338_tF4 t _ hF
    obtain ⟨w, hw, f, hf, hfe⟩ := in1338_EX t k m u c (Or.inl hF2)
    refine ⟨f, hf, ?_⟩
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨fun h => ?_, u, by rw [hev]; exact Sym2.mem_mk_left _ _, by rw [hfe]; exact Sym2.mem_mk_left _ _⟩
    have h2 : s(u, v) = s(u, w) := by rw [← hev, ← hfe, h]
    have h3 : v = w := Sym2.congr_right.1 h2
    exact hne (by rw [← hw, ← h3])
  · intro a b d _
    simp only [Finset.mem_image]
    rintro ⟨⟨e1, -, h1⟩, ⟨e2, -, h2⟩, ⟨e3, -, h3⟩⟩
    have a1 := e1.2
    have a2 := e2.2
    have a3 := e3.2
    rw [h1] at a1; rw [h2] at a2; rw [h3] at a3
    exact in1338_noTri k m hk hm a b d ((SimpleGraph.mem_edgeSet _).1 a1)
      ((SimpleGraph.mem_edgeSet _).1 a2) ((SimpleGraph.mem_edgeSet _).1 a3)
  · intro e0 h0 e1 h1 e2 h2 e3 h3 hnd
    rintro ⟨a01, a2, -⟩
    rw [in1338_mem_R] at h0 h1 h2
    obtain ⟨u0, c0⟩ := h0
    obtain ⟨u1, c1⟩ := h1
    obtain ⟨u2, c2⟩ := h2
    rw [SimpleGraph.lineGraph_adj_iff_exists] at a01
    obtain ⟨n01, x, x0, x1⟩ := a01
    have e01 : u0 = u1 := in1338_FC t k m _ _ _ _ x c0 c1 x0 x1
    have e2' : u2 = u0 := by
      rcases a2 with a | a <;> rw [SimpleGraph.lineGraph_adj_iff_exists] at a <;>
        obtain ⟨-, y, y2, y0⟩ := a
      · exact in1338_FC t k m _ _ _ _ y c2 c0 y2 y0
      · exact (in1338_FC t k m _ _ _ _ y c2 c1 y2 y0).trans e01.symm
    have m0 : u0 ∈ e0.1 := in1338_isC_mem t k m _ _ c0
    have m1 : u0 ∈ e1.1 := by rw [e01]; exact in1338_isC_mem t k m _ _ c1
    have m2 : u0 ∈ e2.1 := by rw [← e2']; exact in1338_isC_mem t k m _ _ c2
    have hnd' : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 := by
      simp at hnd; tauto
    rcases in1338_L3 t k m e0.1 e1.1 e2.1 u0 ⟨u0, c0⟩ ⟨u1, c1⟩ ⟨u2, c2⟩ m0 m1 m2 with h | h | h
    · exact hnd'.1 (Subtype.ext h)
    · exact hnd'.2.1 (Subtype.ext h)
    · exact hnd'.2.2 (Subtype.ext h)
  · intro v
    by_contra h
    rw [not_le] at h
    obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3⟩ := Finset.two_lt_card.1 h
    rw [Finset.mem_filter] at ha hb hc
    rcases in1338_L3 t k m a.1 b.1 c.1 v ((in1338_mem_R t k m _).1 ha.1) ((in1338_mem_R t k m _).1 hb.1)
      ((in1338_mem_R t k m _).1 hc.1) ha.2 hb.2 hc.2 with e | e | e
    · exact n1 (Subtype.ext e)
    · exact n2 (Subtype.ext e)
    · exact n3 (Subtype.ext e)
  · rintro e he ⟨a, b, hab, ha, hb⟩
    rw [in1338_mem_R] at he
    obtain ⟨u, v, hev, hbb, hF⟩ := he
    have hleaf : ((in1338_R t k m).filter fun f => v ∈ f.1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro f hf f2 hg
      rw [Finset.mem_filter] at hf hg
      exact Subtype.ext ((in1338_L2 t k m u v f.1 hbb hF ((in1338_mem_R t k m _).1 hf.1) hf.2).trans
        (in1338_L2 t k m u v f2.1 hbb hF ((in1338_mem_R t k m _).1 hg.1) hg.2).symm)
    rw [hev] at hab
    rcases Sym2.eq_iff.1 hab with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at hleaf; omega
    · rw [h] at hleaf; omega
  · rintro ⟨e, he⟩ -
    revert he
    refine Sym2.ind (fun x y => ?_) e
    intro he
    have hxy : (in1338_G k m).Adj x y := (SimpleGraph.mem_edgeSet _).1 he
    obtain ⟨c, hc, hcc⟩ := in1338_tF5 t _ (in1338_lab_lt k x.val) _ (in1338_hom k m _ _ hk hm hxy)
    rcases hcc with ⟨h, hne⟩ | ⟨h, hne⟩
    · obtain ⟨w, hw, f, hf, hfe⟩ := in1338_EX t k m x c h
      refine ⟨f, hf, ?_⟩
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h' => ?_, x, Sym2.mem_mk_left _ _, by rw [hfe]; exact Sym2.mem_mk_left _ _⟩
      have h2 : s(x, y) = s(x, w) := by rw [← hfe, ← h']
      have h3 : y = w := Sym2.congr_right.1 h2
      exact hne (by rw [← hw, ← h3])
    · obtain ⟨w, hw, f, hf, hfe⟩ := in1338_EX t k m y c h
      refine ⟨f, hf, ?_⟩
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h' => ?_, y, Sym2.mem_mk_right _ _, by rw [hfe]; exact Sym2.mem_mk_left _ _⟩
      have h2 : s(x, y) = s(y, w) := by rw [← hfe, ← h']
      rcases Sym2.eq_iff.1 h2 with ⟨a, -⟩ | ⟨a, -⟩
      · exact hxy.ne a
      · exact hne (by rw [← hw, ← a])
  · rw [← in1338_cnt t k m]
    congr 1
    apply Finset.filter_congr
    intro v _
    exact in1338_unc_iff t k m v

def in1338_vA (k m : ℕ) (i : Fin k) (a : ℕ) : Fin (20 * k + 56 * m) :=
  ⟨20 * i.val + a % 20, by have := i.isLt; omega⟩

theorem in1338_vA_blk (k m : ℕ) (i : Fin k) (a : ℕ) : in1338_blk k (in1338_vA k m i a).val = i.val := by
  have := i.isLt
  show in1338_blk k (20 * i.val + a % 20) = i.val
  unfold in1338_blk; rw [if_pos (by omega)]; omega
theorem in1338_vA_lab (k m : ℕ) (i : Fin k) (a : ℕ) (ha : a < 20) :
    in1338_lab k (in1338_vA k m i a).val = a := by
  have := i.isLt
  show in1338_lab k (20 * i.val + a % 20) = a
  unfold in1338_lab; rw [if_pos (by omega)]; omega
theorem in1338_vA_inj (k m : ℕ) (i : Fin k) (a b : ℕ) (ha : a < 20) (hb : b < 20)
    (h : in1338_vA k m i a = in1338_vA k m i b) : a = b := by
  have := congrArg Fin.val h
  simp only [in1338_vA] at this
  omega
theorem in1338_vA_adj (k m : ℕ) (i : Fin k) (a b : ℕ) (ha : a < 20) (hb : b < 20)
    (h : in1338_I a b = true) : (in1338_G k m).Adj (in1338_vA k m i a) (in1338_vA k m i b) :=
  Or.inl ⟨by rw [in1338_vA_blk, in1338_vA_blk],
    by rw [in1338_vA_lab k m i a ha, in1338_vA_lab k m i b hb]; exact h⟩

def in1338_CM (a b : ℕ) : ℕ := (([[0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 4, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD a []).getD b 0
def in1338_cS (a b : ℕ) : ℕ := in1338_CM (min a b) (max a b) % 5
theorem in1338_cS_symm (a b : ℕ) : in1338_cS a b = in1338_cS b a := by
  unfold in1338_cS; rw [min_comm, max_comm]
theorem in1338_cS_lt (a b : ℕ) : in1338_cS a b < 5 := Nat.mod_lt _ (by norm_num)

theorem in1338_tK1 : ∀ a, a < 76 → ∀ b ∈ in1338_NH a, ∀ d ∈ in1338_NH a, b ≠ d →
    ¬ ((a = 16 ∨ a = 10 ∨ a = 20 ∨ a = 56) ∧ (b = 16 ∨ b = 10 ∨ b = 20 ∨ b = 56) ∧
      (d = 16 ∨ d = 10 ∨ d = 20 ∨ d = 56)) → in1338_cS a b ≠ in1338_cS a d := by decide +kernel
theorem in1338_tK2 : ∀ p ∈ in1338_FL false, ∀ z ∈ in1338_NH p.1, z ≠ p.2 →
    ∀ w ∈ in1338_NH p.2, w ≠ p.1 → in1338_cS p.1 z ≠ in1338_cS p.2 w := by decide +kernel

def in1338_colS (k m : ℕ) : Sym2 (Fin (20 * k + 56 * m)) → Fin 5 :=
  Sym2.lift ⟨fun u v => ⟨in1338_cS (in1338_lab k u.val) (in1338_lab k v.val), in1338_cS_lt _ _⟩,
    fun _ _ => Fin.ext (in1338_cS_symm _ _)⟩

theorem in1338_KP (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (x y z : Fin (20 * k + 56 * m))
    (hy : (in1338_G k m).Adj x y) (hz : (in1338_G k m).Adj x z) (hne : y ≠ z) :
    in1338_colS k m s(x, y) ≠ in1338_colS k m s(x, z) := by
  intro h
  have h' : in1338_cS (in1338_lab k x.val) (in1338_lab k y.val) =
      in1338_cS (in1338_lab k x.val) (in1338_lab k z.val) := congrArg Fin.val h
  exact in1338_tK1 _ (in1338_lab_lt k _) _ (in1338_hom k m _ _ hk hm hy) _ (in1338_hom k m _ _ hk hm hz)
    (fun e => hne (Fin.ext (in1338_inj k m _ _ _ hk hm hy hz e)))
    (fun ⟨px, py, pz⟩ => hne (Fin.ext (in1338_port k m _ _ _ hy hz px py pz))) h'

theorem in1338_KV (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (e f : Sym2 (Fin (20 * k + 56 * m)))
    (he : e ∈ (in1338_G k m).edgeSet) (hf : f ∈ (in1338_G k m).edgeSet) (hne : e ≠ f)
    (x : Fin (20 * k + 56 * m)) (xe : x ∈ e) (xf : x ∈ f) : in1338_colS k m e ≠ in1338_colS k m f := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 xe
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 xf
  exact in1338_KP k m hk hm x y z ((SimpleGraph.mem_edgeSet _).1 he) ((SimpleGraph.mem_edgeSet _).1 hf)
    (fun h => hne (by rw [h]))

theorem in1338_KR1 (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (u v z w : Fin (20 * k + 56 * m))
    (hb : in1338_blk k u.val = in1338_blk k v.val)
    (hF : (in1338_lab k u.val, in1338_lab k v.val) ∈ in1338_FL false)
    (hz : (in1338_G k m).Adj u z) (hw : (in1338_G k m).Adj v w) (nz : z ≠ v) (nw : w ≠ u) :
    in1338_colS k m s(u, z) ≠ in1338_colS k m s(v, w) := by
  have huv := in1338_FA false k m u v hb hF
  intro h
  have h' : in1338_cS (in1338_lab k u.val) (in1338_lab k z.val) =
      in1338_cS (in1338_lab k v.val) (in1338_lab k w.val) := congrArg Fin.val h
  exact in1338_tK2 _ hF _ (in1338_hom k m _ _ hk hm hz)
    (fun e => nz (Fin.ext (in1338_inj k m _ _ _ hk hm hz huv e))) _ (in1338_hom k m _ _ hk hm hw)
    (fun e => nw (Fin.ext (in1338_inj k m _ _ _ hk hm hw huv.symm e))) h'

theorem in1338_KR (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (u v : Fin (20 * k + 56 * m))
    (hb : in1338_blk k u.val = in1338_blk k v.val)
    (hF : (in1338_lab k u.val, in1338_lab k v.val) ∈ in1338_FL false)
    (f gg : Sym2 (Fin (20 * k + 56 * m))) (hf : f ∈ (in1338_G k m).edgeSet) (hg : gg ∈ (in1338_G k m).edgeSet)
    (nf : s(u, v) ≠ f) (ng : s(u, v) ≠ gg) (hfg : f ≠ gg)
    (x y : Fin (20 * k + 56 * m)) (xe : x ∈ s(u, v)) (xf : x ∈ f) (ye : y ∈ s(u, v)) (yg : y ∈ gg) :
    in1338_colS k m f ≠ in1338_colS k m gg := by
  rw [Sym2.mem_iff] at xe ye
  rcases xe with rfl | rfl <;> rcases ye with rfl | rfl
  · exact in1338_KV k m hk hm f gg hf hg hfg _ xf yg
  · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 xf
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 yg
    exact in1338_KR1 k m hk hm _ _ z w hb hF ((SimpleGraph.mem_edgeSet _).1 hf)
      ((SimpleGraph.mem_edgeSet _).1 hg) (fun h => nf (by rw [h]))
      (fun h => ng (by rw [h]; exact Sym2.eq_swap))
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 xf
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 yg
    exact (in1338_KR1 k m hk hm _ _ z w hb hF ((SimpleGraph.mem_edgeSet _).1 hg)
      ((SimpleGraph.mem_edgeSet _).1 hf) (fun h => ng (by rw [h]))
      (fun h => nf (by rw [h]; exact Sym2.eq_swap))).symm
  · exact in1338_KV k m hk hm f gg hf hg hfg _ xf yg

theorem in1338_colex (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ col : (in1338_G k m).lineGraph.Coloring (Fin 5),
      ∀ e ∈ in1338_R false k m, simple_graph_edge_is_rich (in1338_G k m) col e := by
  refine ⟨SimpleGraph.Coloring.mk (fun e => in1338_colS k m e.1) ?_, ?_⟩
  · intro e f h
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h
    obtain ⟨hne, x, xe, xf⟩ := h
    exact in1338_KV k m hk hm e.1 f.1 e.2 f.2 (fun h => hne (Subtype.ext h)) x xe xf
  · intro e he f gg af ag hfg
    rw [in1338_mem_R] at he
    obtain ⟨u, v, hev, hb, hF⟩ := he
    rw [SimpleGraph.lineGraph_adj_iff_exists] at af ag
    obtain ⟨nf, x, xe, xf⟩ := af
    obtain ⟨ng, y, ye, yg⟩ := ag
    rw [hev] at xe ye
    exact in1338_KR k m hk hm u v hb hF f.1 gg.1 f.2 gg.2 (fun h => nf (Subtype.ext (hev.trans h)))
      (fun h => ng (Subtype.ext (hev.trans h))) (fun h => hfg (Subtype.ext h)) x y xe xf ye yg



theorem in1338_B_sub (k m : ℕ) (i : Fin k) : in1338_B k m i ⊆ in1338_R true k m := by
  intro e he
  obtain ⟨u, hu, -⟩ := (in1338_mem_B k m i e).1 he
  exact (in1338_mem_R true k m e).2 ⟨u, hu⟩

theorem in1338_B_disj (k m : ℕ) (i j : Fin k) (hij : i ≠ j) : Disjoint (in1338_B k m i) (in1338_B k m j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  obtain ⟨u, hu, bu⟩ := (in1338_mem_B k m i e).1 hi
  obtain ⟨u', hu', bu'⟩ := (in1338_mem_B k m j e).1 hj
  have := in1338_FC true k m _ _ u u' u hu hu' (in1338_isC_mem true k m _ _ hu) (in1338_isC_mem true k m _ _ hu)
  subst this
  exact hij (Fin.ext (bu.symm.trans bu'))

def in1338_LM (a b : ℕ) : ℕ := (([[0, 0, 0, 0, 0, 0, 0, 1, 0, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 14, 0, 2, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 6, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 14, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 16, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 14, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 15, 9, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 15, 4, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 16, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 7, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 20, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 21, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 21, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 21, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 20, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD a []).getD b 0
def in1338_cL (a b : ℕ) : ℕ := in1338_LM (min a b) (max a b) % 30
theorem in1338_cL_symm (a b : ℕ) : in1338_cL a b = in1338_cL b a := by
  unfold in1338_cL; rw [min_comm, max_comm]
theorem in1338_cL_lt (a b : ℕ) : in1338_cL a b < 30 := Nat.mod_lt _ (by norm_num)

theorem in1338_tL1 : ∀ a, a < 76 → ∀ b ∈ in1338_NH a, ∀ d ∈ in1338_NH a, b ≠ d →
    ¬ ((a = 16 ∨ a = 10 ∨ a = 20 ∨ a = 56) ∧ (b = 16 ∨ b = 10 ∨ b = 20 ∨ b = 56) ∧
      (d = 16 ∨ d = 10 ∨ d = 20 ∨ d = 56)) → in1338_cL a b ≠ in1338_cL a d := by decide +kernel
theorem in1338_tL2 : ∀ p ∈ in1338_FL true, ∀ z ∈ in1338_NH p.1, z ≠ p.2 →
    ∀ w ∈ in1338_NH p.2, w ≠ p.1 → in1338_cL p.1 z ≠ in1338_cL p.2 w := by decide +kernel

def in1338_colL (k m : ℕ) : Sym2 (Fin (20 * k + 56 * m)) → Fin 30 :=
  Sym2.lift ⟨fun u v => ⟨in1338_cL (in1338_lab k u.val) (in1338_lab k v.val), in1338_cL_lt _ _⟩,
    fun _ _ => Fin.ext (in1338_cL_symm _ _)⟩

theorem in1338_LP (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (x y z : Fin (20 * k + 56 * m))
    (hy : (in1338_G k m).Adj x y) (hz : (in1338_G k m).Adj x z) (hne : y ≠ z) :
    in1338_colL k m s(x, y) ≠ in1338_colL k m s(x, z) := by
  intro h
  have h' : in1338_cL (in1338_lab k x.val) (in1338_lab k y.val) =
      in1338_cL (in1338_lab k x.val) (in1338_lab k z.val) := congrArg Fin.val h
  exact in1338_tL1 _ (in1338_lab_lt k _) _ (in1338_hom k m _ _ hk hm hy) _ (in1338_hom k m _ _ hk hm hz)
    (fun e => hne (Fin.ext (in1338_inj k m _ _ _ hk hm hy hz e)))
    (fun ⟨px, py, pz⟩ => hne (Fin.ext (in1338_port k m _ _ _ hy hz px py pz))) h'

theorem in1338_LV (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (e f : Sym2 (Fin (20 * k + 56 * m)))
    (he : e ∈ (in1338_G k m).edgeSet) (hf : f ∈ (in1338_G k m).edgeSet) (hne : e ≠ f)
    (x : Fin (20 * k + 56 * m)) (xe : x ∈ e) (xf : x ∈ f) : in1338_colL k m e ≠ in1338_colL k m f := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 xe
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 xf
  exact in1338_LP k m hk hm x y z ((SimpleGraph.mem_edgeSet _).1 he) ((SimpleGraph.mem_edgeSet _).1 hf)
    (fun h => hne (by rw [h]))

theorem in1338_LR1 (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (u v z w : Fin (20 * k + 56 * m))
    (hb : in1338_blk k u.val = in1338_blk k v.val)
    (hF : (in1338_lab k u.val, in1338_lab k v.val) ∈ in1338_FL true)
    (hz : (in1338_G k m).Adj u z) (hw : (in1338_G k m).Adj v w) (nz : z ≠ v) (nw : w ≠ u) :
    in1338_colL k m s(u, z) ≠ in1338_colL k m s(v, w) := by
  have huv := in1338_FA true k m u v hb hF
  intro h
  have h' : in1338_cL (in1338_lab k u.val) (in1338_lab k z.val) =
      in1338_cL (in1338_lab k v.val) (in1338_lab k w.val) := congrArg Fin.val h
  exact in1338_tL2 _ hF _ (in1338_hom k m _ _ hk hm hz)
    (fun e => nz (Fin.ext (in1338_inj k m _ _ _ hk hm hz huv e))) _ (in1338_hom k m _ _ hk hm hw)
    (fun e => nw (Fin.ext (in1338_inj k m _ _ _ hk hm hw huv.symm e))) h'

theorem in1338_LR (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (u v : Fin (20 * k + 56 * m))
    (hb : in1338_blk k u.val = in1338_blk k v.val)
    (hF : (in1338_lab k u.val, in1338_lab k v.val) ∈ in1338_FL true)
    (f gg : Sym2 (Fin (20 * k + 56 * m))) (hf : f ∈ (in1338_G k m).edgeSet) (hg : gg ∈ (in1338_G k m).edgeSet)
    (nf : s(u, v) ≠ f) (ng : s(u, v) ≠ gg) (hfg : f ≠ gg)
    (x y : Fin (20 * k + 56 * m)) (xe : x ∈ s(u, v)) (xf : x ∈ f) (ye : y ∈ s(u, v)) (yg : y ∈ gg) :
    in1338_colL k m f ≠ in1338_colL k m gg := by
  rw [Sym2.mem_iff] at xe ye
  rcases xe with rfl | rfl <;> rcases ye with rfl | rfl
  · exact in1338_LV k m hk hm f gg hf hg hfg _ xf yg
  · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 xf
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 yg
    exact in1338_LR1 k m hk hm _ _ z w hb hF ((SimpleGraph.mem_edgeSet _).1 hf)
      ((SimpleGraph.mem_edgeSet _).1 hg) (fun h => nf (by rw [h]))
      (fun h => ng (by rw [h]; exact Sym2.eq_swap))
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 xf
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 yg
    exact (in1338_LR1 k m hk hm _ _ z w hb hF ((SimpleGraph.mem_edgeSet _).1 hg)
      ((SimpleGraph.mem_edgeSet _).1 hf) (fun h => ng (by rw [h]))
      (fun h => nf (by rw [h]; exact Sym2.eq_swap))).symm
  · exact in1338_LV k m hk hm f gg hf hg hfg _ xf yg

def in1338_colLc (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : (in1338_G k m).lineGraph.Coloring (Fin 30) :=
  SimpleGraph.Coloring.mk (fun e => in1338_colL k m e.1) (by
    intro e f h
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h
    obtain ⟨hne, x, xe, xf⟩ := h
    exact in1338_LV k m hk hm e.1 f.1 e.2 f.2 (fun h => hne (Subtype.ext h)) x xe xf)

theorem in1338_colLc_val (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (p : (in1338_G k m).edgeSet) :
    ((in1338_colLc k m hk hm) p).val = (in1338_colL k m p.1).val := rfl

theorem in1338_colLc_rich (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ e ∈ in1338_R true k m, simple_graph_edge_is_rich (in1338_G k m) (in1338_colLc k m hk hm) e := by
  intro e he f gg af ag hfg
  rw [in1338_mem_R] at he
  obtain ⟨u, v, hev, hb, hF⟩ := he
  rw [SimpleGraph.lineGraph_adj_iff_exists] at af ag
  obtain ⟨nf, x, xe, xf⟩ := af
  obtain ⟨ng, y, ye, yg⟩ := ag
  rw [hev] at xe ye
  exact in1338_LR k m hk hm u v hb hF f.1 gg.1 f.2 gg.2 (fun h => nf (Subtype.ext (hev.trans h)))
    (fun h => ng (Subtype.ext (hev.trans h))) (fun h => hfg (Subtype.ext h)) x y xe xf ye yg

def in1338_K (l i : ℕ) : ℕ :=
  if i = 2 then (if in1338_P4 l then 0 else in1338_cL l (in1338_NT l 2)) else in1338_cL l (in1338_NT l i)
def in1338_oth (la lb : ℕ) : ℕ × ℕ :=
  if lb = in1338_NT la 0 then (in1338_K la 1, in1338_K la 2)
  else if lb = in1338_NT la 1 then (in1338_K la 0, in1338_K la 2)
  else (in1338_K la 0, in1338_K la 1)

theorem in1338_tPair : ∀ p ∈ in1338_FL true, ∀ q ∈ in1338_FL true, p.1 = q.1 → p.2 ≠ q.2 →
    in1338_oth p.2 p.1 = in1338_oth q.2 q.1 ∨
      in1338_oth p.2 p.1 = ((in1338_oth q.2 q.1).2, (in1338_oth q.2 q.1).1) := by decide +kernel
theorem in1338_tL0 : ∀ a b, in1338_P4 a → in1338_P4 b → in1338_cL a b = 0 := by
  rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide +kernel

theorem in1338_edge_ne (k m : ℕ) (a w w' : Fin (20 * k + 56 * m))
    (h : in1338_lab k w.val ≠ in1338_lab k w'.val) : s(a, w) ≠ s(a, w') :=
  fun h' => h (by rw [Sym2.congr_right.1 h'])

theorem in1338_others (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (a b : Fin (20 * k + 56 * m))
    (hab : (in1338_G k m).Adj a b) :
    ∃ p₁ p₂ : (in1338_G k m).edgeSet, p₁ ≠ p₂ ∧ p₁.1 ≠ s(a, b) ∧ p₂.1 ≠ s(a, b) ∧ a ∈ p₁.1 ∧ a ∈ p₂.1 ∧
      (in1338_colL k m p₁.1).val = (in1338_oth (in1338_lab k a.val) (in1338_lab k b.val)).1 ∧
      (in1338_colL k m p₂.1).val = (in1338_oth (in1338_lab k a.val) (in1338_lab k b.val)).2 := by
  obtain ⟨w0, a0, l0⟩ := in1338_nb_bwd k m hk a _ (Or.inl rfl)
  obtain ⟨w1, a1, l1⟩ := in1338_nb_bwd k m hk a _ (Or.inr (Or.inl rfl))
  obtain ⟨w2, a2, l2⟩ := in1338_nb_bwd k m hk a _ (Or.inr (Or.inr rfl))
  obtain ⟨-, -, -, -, -, -, d01, d02, d12, hp, -⟩ := in1338_tN2 _ (in1338_lab_lt k a.val)
  have d02' : in1338_NT (in1338_lab k a.val) 0 ≠ in1338_third k m a.val := by
    rcases in1338_third_cases k m a.val with ⟨-, -, -, h3⟩ | ⟨h3, h4⟩
    · rw [h3]; exact d02
    · have := (hp h3).1; omega
  have d12' : in1338_NT (in1338_lab k a.val) 1 ≠ in1338_third k m a.val := by
    rcases in1338_third_cases k m a.val with ⟨-, -, -, h3⟩ | ⟨h3, h4⟩
    · rw [h3]; exact d12
    · have := (hp h3).2; omega
  have c0 : (in1338_colL k m s(a, w0)).val = in1338_K (in1338_lab k a.val) 0 := by
    show in1338_cL (in1338_lab k a.val) (in1338_lab k w0.val) = _
    rw [l0]; rfl
  have c1 : (in1338_colL k m s(a, w1)).val = in1338_K (in1338_lab k a.val) 1 := by
    show in1338_cL (in1338_lab k a.val) (in1338_lab k w1.val) = _
    rw [l1]; rfl
  have c2 : (in1338_colL k m s(a, w2)).val = in1338_K (in1338_lab k a.val) 2 := by
    show in1338_cL (in1338_lab k a.val) (in1338_lab k w2.val) = _
    rw [l2]
    rcases in1338_third_cases k m a.val with ⟨np, -, -, h3⟩ | ⟨h3, h4⟩
    · have hnp : ¬ in1338_P4 (in1338_lab k a.val) := by simp only [in1338_P4]; omega
      rw [h3]; unfold in1338_K; rw [if_pos rfl, if_neg hnp]
    · rw [in1338_tL0 _ _ h3 h4]; unfold in1338_K; rw [if_pos rfl, if_pos h3]
  have hb := in1338_nb_fwd k m a.val b.val hab
  have e0 : s(a, w0) ∈ (in1338_G k m).edgeSet := (SimpleGraph.mem_edgeSet _).2 a0
  have e1 : s(a, w1) ∈ (in1338_G k m).edgeSet := (SimpleGraph.mem_edgeSet _).2 a1
  have e2 : s(a, w2) ∈ (in1338_G k m).edgeSet := (SimpleGraph.mem_edgeSet _).2 a2
  rcases hb with e | e | e
  · refine ⟨⟨_, e1⟩, ⟨_, e2⟩, fun h => in1338_edge_ne k m a w1 w2 (by rw [l1, l2]; exact d12') (congrArg Subtype.val h),
      in1338_edge_ne k m a w1 b (by rw [l1, e]; exact d01.symm),
      in1338_edge_ne k m a w2 b (by rw [l2, e]; exact d02'.symm),
      Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, ?_, ?_⟩
    · rw [c1]; unfold in1338_oth; rw [if_pos e]
    · rw [c2]; unfold in1338_oth; rw [if_pos e]
  · have ne0 : in1338_lab k b.val ≠ in1338_NT (in1338_lab k a.val) 0 := by rw [e]; exact d01.symm
    refine ⟨⟨_, e0⟩, ⟨_, e2⟩, fun h => in1338_edge_ne k m a w0 w2 (by rw [l0, l2]; exact d02') (congrArg Subtype.val h),
      in1338_edge_ne k m a w0 b (by rw [l0, e]; exact d01),
      in1338_edge_ne k m a w2 b (by rw [l2, e]; exact d12'.symm),
      Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, ?_, ?_⟩
    · rw [c0]; unfold in1338_oth; rw [if_neg ne0, if_pos e]
    · rw [c2]; unfold in1338_oth; rw [if_neg ne0, if_pos e]
  · have ne0 : in1338_lab k b.val ≠ in1338_NT (in1338_lab k a.val) 0 := by rw [e]; exact d02'.symm
    have ne1 : in1338_lab k b.val ≠ in1338_NT (in1338_lab k a.val) 1 := by rw [e]; exact d12'.symm
    refine ⟨⟨_, e0⟩, ⟨_, e1⟩, fun h => in1338_edge_ne k m a w0 w1 (by rw [l0, l1]; exact d01) (congrArg Subtype.val h),
      in1338_edge_ne k m a w0 b (by rw [l0, e]; exact d02'),
      in1338_edge_ne k m a w1 b (by rw [l1, e]; exact d12'),
      Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, ?_, ?_⟩
    · rw [c0]; unfold in1338_oth; rw [if_neg ne0, if_neg ne1]
    · rw [c1]; unfold in1338_oth; rw [if_neg ne0, if_neg ne1]

theorem in1338_paired (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    op309_p3_leaf_ports_paired (in1338_G k m) (in1338_R true k m) (in1338_colLc k m hk hm) := by
  intro a b d hnd e he f hf hea hfb
  rw [in1338_mem_R] at he hf
  obtain ⟨u, hu⟩ := he
  obtain ⟨u', hu'⟩ := hf
  have hbe : b ∈ e.1 := by rw [hea]; exact Sym2.mem_mk_right _ _
  have hbf : b ∈ f.1 := by rw [hfb]; exact Sym2.mem_mk_left _ _
  have huu : u = u' := in1338_FC true k m _ _ _ _ b hu hu' hbe hbf
  subst huu
  have nad : a ≠ d ∧ a ≠ b ∧ b ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd
    exact ⟨hnd.1.2, hnd.1.1, hnd.2⟩
  have ub : u = b := by
    have h1 := in1338_isC_mem true k m _ _ hu
    have h2 := in1338_isC_mem true k m _ _ hu'
    rw [hea, Sym2.mem_iff] at h1
    rw [hfb, Sym2.mem_iff] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact h2
      · exact absurd (h1.symm.trans h2) nad.1
    · exact h1
  obtain ⟨v, hev, hb1, hF1⟩ := hu
  obtain ⟨v', hfv, hb2, hF2⟩ := hu'
  have va : v = a := by
    have h := hev.symm.trans hea
    rw [ub] at h
    rcases Sym2.eq_iff.1 h with ⟨x, -⟩ | ⟨-, y⟩
    · exact absurd x.symm nad.2.1
    · exact y
  have vd : v' = d := by
    have h := hfv.symm.trans hfb
    rw [ub] at h
    rcases Sym2.eq_iff.1 h with ⟨-, y⟩ | ⟨x, -⟩
    · exact y
    · exact absurd x nad.2.2
  rw [ub, va] at hb1 hF1
  rw [ub, vd] at hb2 hF2
  have hab : (in1338_G k m).Adj a b := (SimpleGraph.mem_edgeSet _).1 (hea ▸ e.2)
  have hdb : (in1338_G k m).Adj d b := ((SimpleGraph.mem_edgeSet _).1 (hfb ▸ f.2)).symm
  obtain ⟨p1, p2, n12, n1, n2, m1, m2, c1, c2⟩ := in1338_others k m hk hm a b hab
  obtain ⟨q1, q2, n12', n1', n2', m1', m2', c1', c2'⟩ := in1338_others k m hk hm d b hdb
  have hne : in1338_lab k a.val ≠ in1338_lab k d.val :=
    fun h => nad.1 (Fin.ext (in1338_uniq k _ _ (hb1.symm.trans hb2) h))
  have T := in1338_tPair _ hF1 _ hF2 rfl hne
  dsimp only at T
  refine ⟨p1, p2, q1, q2, n12, n12', fun h => n1 (h ▸ hea), fun h => n2 (h ▸ hea),
    fun h => n1' (by rw [h, hfb]; exact Sym2.eq_swap), fun h => n2' (by rw [h, hfb]; exact Sym2.eq_swap),
    m1, m2, m1', m2', ?_⟩
  rcases T with h | h
  · left
    exact ⟨Fin.ext (by rw [in1338_colLc_val, in1338_colLc_val, c1, c1', h]),
      Fin.ext (by rw [in1338_colLc_val, in1338_colLc_val, c2, c2', h])⟩
  · right
    exact ⟨Fin.ext (by rw [in1338_colLc_val, in1338_colLc_val, c1, c2', h]),
      Fin.ext (by rw [in1338_colLc_val, in1338_colLc_val, c2, c1', h])⟩

abbrev in1338_E : Fin 30 → Fin 20 × Fin 20 := op309_girth5_twenty_indexed_edges

theorem in1338_tE1 : ∀ j : Fin 30, j ≠ 22 →
    in1338_I (in1338_E j).1.val (in1338_E j).2.val = true := by decide +kernel
theorem in1338_tE2 : ∀ i j : Fin 30,
    ((in1338_E i).1 = (in1338_E j).1 ∧ (in1338_E i).2 = (in1338_E j).2) ∨
      ((in1338_E i).1 = (in1338_E j).2 ∧ (in1338_E i).2 = (in1338_E j).1) → i = j := by decide +kernel
theorem in1338_tE3 : ∀ i ∈ ({0,4,6,8,9,13,14,17,18,21,25,29} : Finset (Fin 30)), i ≠ 22 ∧
    (((in1338_E i).1.val, (in1338_E i).2.val) ∈ in1338_FL true ∨
      ((in1338_E i).2.val, (in1338_E i).1.val) ∈ in1338_FL true) ∧
    ((in1338_E i).1 = 10 ∨ (in1338_E i).1 = 16 ∨ (in1338_E i).2 = 10 ∨ (in1338_E i).2 = 16 →
      (in1338_E i).1 = 16 ∨ (in1338_E i).2 = 16) := by decide +kernel
theorem in1338_tE4 : (in1338_E 22).1 = 10 ∧ (in1338_E 22).2 = 16 ∧
    op309_indexed_edge_adj in1338_E 2 26 ∧ op309_indexed_edge_adj in1338_E 15 20 ∧
    op309_indexed_edge_adj in1338_E 26 27 := by
  unfold op309_indexed_edge_adj; decide +kernel

theorem in1338_noncol (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (i : Fin k)
    (col : (in1338_G k m).lineGraph.Coloring (Fin 5)) :
    ¬ ∀ e ∈ in1338_B k m i, simple_graph_edge_is_rich (in1338_G k m) col e := by
  intro hr
  have hbi := i.isLt
  obtain ⟨w, hw1, hw2⟩ := in1338_ex k m (in1338_nxt (k + m - 1) i.val)
    (in1338_ip k (in1338_nxt (k + m - 1) i.val))
    (by unfold in1338_nxt; split_ifs <;> omega) (by unfold in1338_ip; split_ifs <;> omega)
    (by unfold in1338_ip; split_ifs <;> omega)
  have hsw : (in1338_G k m).Adj (in1338_vA k m i 16) w :=
    Or.inr (Or.inl ⟨by rw [in1338_vA_blk]; exact hw1,
      by rw [in1338_vA_lab k m i 16 (by norm_num), in1338_vA_blk]; unfold in1338_op; rw [if_pos hbi],
      by rw [hw2, hw1]⟩)
  have hwb : in1338_blk k w.val ≠ i.val := by
    rw [hw1]; unfold in1338_nxt; split_ifs <;> omega
  have hw_ne : ∀ a, w ≠ in1338_vA k m i a := fun a h => hwb (by rw [h, in1338_vA_blk])
  have hadjE : ∀ j : Fin 30, j ≠ 22 →
      (in1338_G k m).Adj (in1338_vA k m i (in1338_E j).1.val) (in1338_vA k m i (in1338_E j).2.val) :=
    fun j hj => in1338_vA_adj k m i _ _ (in1338_E j).1.isLt (in1338_E j).2.isLt (in1338_tE1 j hj)
  obtain ⟨ed, hed22, hedj⟩ : ∃ ed : Fin 30 → (in1338_G k m).edgeSet,
      (ed 22).1 = s(in1338_vA k m i 16, w) ∧ ∀ j, j ≠ 22 →
        (ed j).1 = s(in1338_vA k m i (in1338_E j).1.val, in1338_vA k m i (in1338_E j).2.val) := by
    classical
    refine ⟨fun j => if h : j = 22 then ⟨s(in1338_vA k m i 16, w), (SimpleGraph.mem_edgeSet _).2 hsw⟩
      else ⟨s(in1338_vA k m i (in1338_E j).1.val, in1338_vA k m i (in1338_E j).2.val),
        (SimpleGraph.mem_edgeSet _).2 (hadjE j h)⟩, ?_, ?_⟩
    · dsimp only; rw [dif_pos rfl]
    · intro j hj; dsimp only; rw [dif_neg hj]
  have hinj : ∀ i' j : Fin 30, i' ≠ j → (ed i').1 ≠ (ed j).1 := by
    intro i' j hne h
    by_cases h1 : i' = 22
    · subst h1
      have h2 : j ≠ 22 := fun h2 => hne h2.symm
      rw [hed22, hedj j h2] at h
      rcases Sym2.eq_iff.1 h with ⟨-, y⟩ | ⟨-, y⟩
      · exact hw_ne _ y
      · exact hw_ne _ y
    · by_cases h2 : j = 22
      · subst h2
        rw [hed22, hedj i' h1] at h
        rcases Sym2.eq_iff.1 h with ⟨-, y⟩ | ⟨y, -⟩
        · exact hw_ne _ y.symm
        · exact hw_ne _ y.symm
      · rw [hedj i' h1, hedj j h2] at h
        apply hne
        apply in1338_tE2
        rcases Sym2.eq_iff.1 h with ⟨x, y⟩ | ⟨x, y⟩
        · exact Or.inl ⟨Fin.ext (in1338_vA_inj k m i _ _ (in1338_E i').1.isLt (in1338_E j).1.isLt x),
            Fin.ext (in1338_vA_inj k m i _ _ (in1338_E i').2.isLt (in1338_E j).2.isLt y)⟩
        · exact Or.inr ⟨Fin.ext (in1338_vA_inj k m i _ _ (in1338_E i').1.isLt (in1338_E j).2.isLt x),
            Fin.ext (in1338_vA_inj k m i _ _ (in1338_E i').2.isLt (in1338_E j).1.isLt y)⟩
  have hK0 : ∀ i' j : Fin 30, i' ≠ 22 → j ≠ 22 → op309_indexed_edge_adj in1338_E i' j →
      (in1338_G k m).lineGraph.Adj (ed i') (ed j) := by
    intro i' j h1 h2 hadj
    obtain ⟨hne, hsh⟩ := hadj
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨fun h => hinj i' j hne (congrArg Subtype.val h), ?_⟩
    rw [hedj i' h1, hedj j h2]
    rcases hsh with h | h | h | h
    · exact ⟨_, Sym2.mem_mk_left _ _, by rw [h]; exact Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Sym2.mem_mk_left _ _, by rw [h]; exact Sym2.mem_mk_right _ _⟩
    · exact ⟨_, Sym2.mem_mk_right _ _, by rw [h]; exact Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Sym2.mem_mk_right _ _, by rw [h]; exact Sym2.mem_mk_right _ _⟩
  have hK22 : ∀ i' ∈ ({0,4,6,8,9,13,14,17,18,21,25,29} : Finset (Fin 30)),
      op309_indexed_edge_adj in1338_E i' 22 → (in1338_G k m).lineGraph.Adj (ed i') (ed 22) := by
    intro i' hi hadj
    obtain ⟨hne, hsh⟩ := hadj
    obtain ⟨n22, -, h16⟩ := in1338_tE3 i' hi
    rw [in1338_tE4.1, in1338_tE4.2.1] at hsh
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨fun h => hinj i' 22 hne (congrArg Subtype.val h), in1338_vA k m i 16, ?_,
      by rw [hed22]; exact Sym2.mem_mk_left _ _⟩
    rw [hedj i' n22]
    rcases h16 hsh with h | h
    · rw [h]; exact Sym2.mem_mk_left _ _
    · rw [h]; exact Sym2.mem_mk_right _ _
  have hK : ∀ i' ∈ ({0,4,6,8,9,13,14,17,18,21,25,29} : Finset (Fin 30)), ∀ j,
      op309_indexed_edge_adj in1338_E i' j → (in1338_G k m).lineGraph.Adj (ed i') (ed j) := by
    intro i' hi j hadj
    by_cases hj : j = 22
    · subst hj; exact hK22 i' hi hadj
    · exact hK0 i' j (in1338_tE3 i' hi).1 hj hadj
  refine op309_girth5_portfree_indexed_obstruction (fun j => col (ed j)) ?_ ?_ ?_ ?_ ?_
  · intro i' hi j hadj
    exact col.valid (hK i' hi j hadj)
  · intro i' hi j k' aj ak hjk
    obtain ⟨n22, hF, -⟩ := in1338_tE3 i' hi
    have hmemB : ed i' ∈ in1338_B k m i := by
      rw [in1338_mem_B, hedj i' n22]
      rcases hF with hF | hF
      · exact ⟨in1338_vA k m i (in1338_E i').1.val, ⟨in1338_vA k m i (in1338_E i').2.val, rfl,
          by rw [in1338_vA_blk, in1338_vA_blk],
          by rw [in1338_vA_lab k m i _ (in1338_E i').1.isLt, in1338_vA_lab k m i _ (in1338_E i').2.isLt]; exact hF⟩,
          in1338_vA_blk k m i _⟩
      · exact ⟨in1338_vA k m i (in1338_E i').2.val, ⟨in1338_vA k m i (in1338_E i').1.val, Sym2.eq_swap,
          by rw [in1338_vA_blk, in1338_vA_blk],
          by rw [in1338_vA_lab k m i _ (in1338_E i').1.isLt, in1338_vA_lab k m i _ (in1338_E i').2.isLt]; exact hF⟩,
          in1338_vA_blk k m i _⟩
    exact hr _ hmemB (ed j) (ed k') (hK i' hi j aj) (hK i' hi k' ak)
      (fun h => hinj j k' hjk (congrArg Subtype.val h))
  · exact col.valid (hK0 2 26 (by decide) (by decide) in1338_tE4.2.2.1)
  · exact col.valid (hK0 15 20 (by decide) (by decide) in1338_tE4.2.2.2.1)
  · exact col.valid (hK0 26 27 (by decide) (by decide) in1338_tE4.2.2.2.2)

theorem op309_girth5_dense_paired_global_obstructions :
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
  ∃ (G : SimpleGraph (Fin (20 * k + 56 * m))) (R S : Finset G.edgeSet) (B : Fin k → Finset G.edgeSet),
    G.Connected ∧
    (∀ v, (G.neighborSet v).ncard = 3) ∧
    (5 : ℕ∞) ≤ G.egirth ∧
    op309_uncolored_almost_star_forest G R ∧
    (∀ v, (R.filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ R, ¬ ∃ a b, e.1 = s(a,b) ∧
      (R.filter fun f => a ∈ f.1).card = 2 ∧
      (R.filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : G.edgeSet, (∃ f, G.lineGraph.Adj e f) → ∃ f ∈ R, G.lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ R, v ∉ e.1).card = 2 * k + 20 * m ∧
    (∃ c : G.lineGraph.Coloring (Fin 30),
      (∀ f ∈ R, simple_graph_edge_is_rich G c f) ∧
      op309_p3_leaf_ports_paired G R c) ∧
    (∀ i, B i ⊆ R) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ c : G.lineGraph.Coloring (Fin 5), ∀ i, ¬ ∀ e ∈ B i, simple_graph_edge_is_rich G c e) ∧
    op309_uncolored_almost_star_forest G S ∧
    (∀ v, (S.filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ S, ¬ ∃ a b, e.1 = s(a,b) ∧
      (S.filter fun f => a ∈ f.1).card = 2 ∧
      (S.filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : G.edgeSet, (∃ f, G.lineGraph.Adj e f) → ∃ f ∈ S, G.lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ S, v ∉ e.1).card = 5 * k + 20 * m ∧
    ∃ c : G.lineGraph.Coloring (Fin 5), ∀ e ∈ S, simple_graph_edge_is_rich G c e := by
  intro k m hk hm
  obtain ⟨f1, f2, f3, f4, f5⟩ := in1338_forest true k m hk hm
  obtain ⟨g1, g2, g3, g4, g5⟩ := in1338_forest false k m hk hm
  refine ⟨in1338_G k m, in1338_R true k m, in1338_R false k m, in1338_B k m, in1338_connected k m hk hm,
    in1338_cubic k m hk hm, in1338_girth k m hk hm, f1, f2, f3, f4, ?_,
    ⟨in1338_colLc k m hk hm, in1338_colLc_rich k m hk hm, in1338_paired k m hk hm⟩, in1338_B_sub k m,
    in1338_B_disj k m, fun c i => in1338_noncol k m hk hm i c, g1, g2, g3, g4, ?_, in1338_colex k m hk hm⟩
  · rw [f5]; simp
  · rw [g5]; simp
