import AFTD.Prelude
import AFTD.Kb.Tcs.Op309UncoloredAlmostStarForest
import AFTD.Kb.Tcs.SimpleGraphEdgeIsRich
import AFTD.Kb.Tcs.SimpleGraphIsRichNeighborColoring
import AFTD.Kb.Tcs.Op309Girth6NearExtremalBadP3Forest
import AFTD.Kb.Tcs.Op309Girth6SpliceRingGraphProperties
import AFTD.Kb.Tcs.Op309Girth6SpliceRingP3ForestProperties
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op309_girth6_dense_disjoint_palette_obstructions

Topic: graphs   Node: 16f73f527d90

Provenance: helper lemma. OP-309; experiments 41697, 41698, 41701, 41713, 41722, and 41726, with the 56-vertex block from experiments 40692 and 40694. Experiment 41733 checks multiple disjoint obstruction blocks.

For positive k and m there is a connected cubic girth-at-least-six graph on 16k+56m vertices with a totally dominating P3 forest leaving k+20m uncovered vertices and containing k pairwise edge-disjoint local sets, each of which cannot all be rich in any proper five-edge-coloring. The graph also has a totally dominating selected-rich P3 forest leaving 4k+20m uncovered vertices.
-/

set_option maxRecDepth 100000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

def in1336_blk (k x : ℕ) : ℕ := if x < 16 * k then x / 16 else k + (x - 16 * k) / 56
def in1336_lab (k x : ℕ) : ℕ := if x < 16 * k then x % 16 else 16 + (x - 16 * k) % 56
def in1336_nxt (n b : ℕ) : ℕ := if b = n then 0 else b + 1
def in1336_prv (n b : ℕ) : ℕ := if b = 0 then n else b - 1
def in1336_op (k b : ℕ) : ℕ := if b < k then 6 else 16
def in1336_ip (k b : ℕ) : ℕ := if b < k then 15 else 52
def in1336_NH (a : ℕ) : List ℕ :=
  if a = 6 then [10, 13, 52, 15] else if a = 15 then [2, 7, 16, 6] else in1335_NH a
def in1336_spl (k m x y : ℕ) : Prop :=
  in1336_blk k y = in1336_nxt (k + m - 1) (in1336_blk k x) ∧ in1336_lab k x = in1336_op k (in1336_blk k x) ∧
    in1336_lab k y = in1336_ip k (in1336_blk k y)
def in1336_adj (k m x y : ℕ) : Prop :=
  (in1336_blk k x = in1336_blk k y ∧ in1335_I (in1336_lab k x) (in1336_lab k y) = true) ∨
    in1336_spl k m x y ∨ in1336_spl k m y x
def in1336_third (k m x : ℕ) : ℕ :=
  if in1336_lab k x = in1336_op k (in1336_blk k x) then in1336_ip k (in1336_nxt (k + m - 1) (in1336_blk k x))
  else if in1336_lab k x = in1336_ip k (in1336_blk k x) then in1336_op k (in1336_prv (k + m - 1) (in1336_blk k x))
  else in1335_NT (in1336_lab k x) 2
abbrev in1336_P4 (l : ℕ) : Prop := l = 6 ∨ l = 15 ∨ l = 16 ∨ l = 52

theorem in1336_lab_lt (k x : ℕ) : in1336_lab k x < 72 := by
  unfold in1336_lab; split_ifs <;> omega
theorem in1336_cons (k x : ℕ) : in1336_blk k x < k ↔ in1336_lab k x < 16 := by
  unfold in1336_blk in1336_lab; split_ifs <;> omega
theorem in1336_prv_nxt (n b : ℕ) : in1336_prv n (in1336_nxt n b) = b := by
  by_cases h : b = n
  · simp [in1336_prv, in1336_nxt, h]
  · simp [in1336_prv, in1336_nxt, h]
theorem in1336_blk_lt (k m x : ℕ) (h : x < 16 * k + 56 * m) : in1336_blk k x < k + m := by
  unfold in1336_blk; split_ifs <;> omega
theorem in1336_uniq (k x y : ℕ) (h1 : in1336_blk k x = in1336_blk k y)
    (h2 : in1336_lab k x = in1336_lab k y) : x = y := by
  unfold in1336_blk at h1; unfold in1336_lab at h2; split_ifs at h1 h2 <;> omega
theorem in1336_ex (k m b l : ℕ) (hb : b < k + m) (hl : l < 72) (hc : b < k ↔ l < 16) :
    ∃ v : Fin (16 * k + 56 * m), in1336_blk k v.val = b ∧ in1336_lab k v.val = l := by
  by_cases h0 : b < k
  · refine ⟨⟨16 * b + l, by omega⟩, ?_, ?_⟩ <;> simp only [in1336_blk, in1336_lab] <;> split_ifs <;> omega
  · refine ⟨⟨16 * k + 56 * (b - k) + (l - 16), by omega⟩, ?_, ?_⟩ <;>
      simp only [in1336_blk, in1336_lab] <;> split_ifs <;> omega

theorem in1336_IP : ∀ a b, in1336_P4 a → in1336_P4 b → in1335_I a b = false := by
  rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide +kernel

theorem in1336_spl_lab (k m x y : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (h : in1336_spl k m x y) :
    in1336_blk k x ≠ in1336_blk k y ∧ ((in1336_lab k x = 6 ∧ in1336_lab k y = 52) ∨
      (in1336_lab k x = 16 ∧ in1336_lab k y = 52) ∨ (in1336_lab k x = 16 ∧ in1336_lab k y = 15) ∨
      (in1336_lab k x = 6 ∧ in1336_lab k y = 15)) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold in1336_nxt at h1; unfold in1336_op at h2; unfold in1336_ip at h3
  split_ifs at h1 h2 h3 <;> omega

theorem in1336_spl_P4 (k m x y : ℕ) (h : in1336_spl k m x y) :
    in1336_P4 (in1336_lab k x) ∧ in1336_P4 (in1336_lab k y) := by
  obtain ⟨-, h2, h3⟩ := h
  unfold in1336_op at h2; unfold in1336_ip at h3
  simp only [in1336_P4]
  constructor <;> split_ifs at h2 h3 <;> omega

theorem in1336_adj_symm (k m x y : ℕ) (h : in1336_adj k m x y) : in1336_adj k m y x := by
  rcases h with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨h1.symm, by rw [in1335_I_symm]; exact h2⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem in1336_adj_irrefl (k m x : ℕ) (h : in1336_adj k m x x) : False := by
  rcases h with ⟨-, h2⟩ | h | h
  · rw [in1335_I_irrefl _ (in1336_lab_lt k x)] at h2; exact Bool.false_ne_true h2
  · obtain ⟨-, h2, h3⟩ := h
    unfold in1336_op at h2; unfold in1336_ip at h3; split_ifs at h2 h3 <;> omega
  · obtain ⟨-, h2, h3⟩ := h
    unfold in1336_op at h2; unfold in1336_ip at h3; split_ifs at h2 h3 <;> omega

def in1336_G (k m : ℕ) : SimpleGraph (Fin (16 * k + 56 * m)) where
  Adj u v := in1336_adj k m u.val v.val
  symm := ⟨fun _ _ h => in1336_adj_symm k m _ _ h⟩
  loopless := ⟨fun _ h => in1336_adj_irrefl k m _ h⟩

theorem in1336_tH : ∀ a, a < 72 → ∀ b, b < 72 → in1335_I a b = true → b ∈ in1336_NH a := by
  decide +kernel

theorem in1336_hom (k m x y : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (h : in1336_adj k m x y) :
    in1336_lab k y ∈ in1336_NH (in1336_lab k x) := by
  rcases h with ⟨-, h⟩ | h | h
  · exact in1336_tH _ (in1336_lab_lt k x) _ (in1336_lab_lt k y) h
  · rcases (in1336_spl_lab k m x y hk hm h).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
      decide +kernel
  · rcases (in1336_spl_lab k m y x hk hm h).2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
      decide +kernel

theorem in1336_spl_spl (k m x y z : ℕ)
    (hy : in1336_spl k m x y ∨ in1336_spl k m y x) (hz : in1336_spl k m x z ∨ in1336_spl k m z x) :
    in1336_blk k y = in1336_blk k z ∧ in1336_lab k y = in1336_lab k z := by
  have cx := in1336_cons k x
  have cy := in1336_cons k y
  have cz := in1336_cons k z
  rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    obtain ⟨a1, a2, a3⟩ := hy <;> obtain ⟨b1, b2, b3⟩ := hz <;>
    unfold in1336_nxt at a1 b1 <;> unfold in1336_op at a2 b2 <;> unfold in1336_ip at a3 b3 <;>
    split_ifs at a1 b1 a2 b2 a3 b3 <;> omega

theorem in1336_blk_eq (k m x y z : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hy : in1336_adj k m x y)
    (hz : in1336_adj k m x z) (hl : in1336_lab k y = in1336_lab k z) :
    in1336_blk k y = in1336_blk k z := by
  rcases hy with ⟨hy1, hy2⟩ | hy | hy <;> rcases hz with ⟨hz1, hz2⟩ | hz | hz
  · omega
  · obtain ⟨p1, p2⟩ := in1336_spl_P4 k m x z hz
    rw [in1336_IP _ _ p1 (hl ▸ p2)] at hy2; exact absurd hy2 Bool.false_ne_true
  · obtain ⟨p2, p1⟩ := in1336_spl_P4 k m z x hz
    rw [in1336_IP _ _ p1 (hl ▸ p2)] at hy2; exact absurd hy2 Bool.false_ne_true
  · obtain ⟨p1, p2⟩ := in1336_spl_P4 k m x y hy
    rw [in1336_IP _ _ p1 (hl.symm ▸ p2)] at hz2; exact absurd hz2 Bool.false_ne_true
  · exact (in1336_spl_spl k m x y z (Or.inl hy) (Or.inl hz)).1
  · exact (in1336_spl_spl k m x y z (Or.inl hy) (Or.inr hz)).1
  · obtain ⟨p2, p1⟩ := in1336_spl_P4 k m y x hy
    rw [in1336_IP _ _ p1 (hl.symm ▸ p2)] at hz2; exact absurd hz2 Bool.false_ne_true
  · exact (in1336_spl_spl k m x y z (Or.inr hy) (Or.inl hz)).1
  · exact (in1336_spl_spl k m x y z (Or.inr hy) (Or.inr hz)).1

theorem in1336_inj (k m x y z : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hy : in1336_adj k m x y)
    (hz : in1336_adj k m x z) (hl : in1336_lab k y = in1336_lab k z) : y = z :=
  in1336_uniq k y z (in1336_blk_eq k m x y z hk hm hy hz hl) hl

theorem in1336_port (k m x y z : ℕ) (hy : in1336_adj k m x y) (hz : in1336_adj k m x z)
    (px : in1336_P4 (in1336_lab k x)) (py : in1336_P4 (in1336_lab k y))
    (pz : in1336_P4 (in1336_lab k z)) : y = z := by
  have hy' : in1336_spl k m x y ∨ in1336_spl k m y x := by
    rcases hy with ⟨-, hy2⟩ | hy | hy
    · rw [in1336_IP _ _ px py] at hy2; exact absurd hy2 Bool.false_ne_true
    · exact Or.inl hy
    · exact Or.inr hy
  have hz' : in1336_spl k m x z ∨ in1336_spl k m z x := by
    rcases hz with ⟨-, hz2⟩ | hz | hz
    · rw [in1336_IP _ _ px pz] at hz2; exact absurd hz2 Bool.false_ne_true
    · exact Or.inl hz
    · exact Or.inr hz
  obtain ⟨e1, e2⟩ := in1336_spl_spl k m x y z hy' hz'
  exact in1336_uniq k y z e1 e2

theorem in1336_third_cases (k m x : ℕ) :
    ((in1336_lab k x ≠ 6 ∧ in1336_lab k x ≠ 15 ∧ in1336_lab k x ≠ 16 ∧ in1336_lab k x ≠ 52) ∧
      in1336_lab k x ≠ in1336_op k (in1336_blk k x) ∧ in1336_lab k x ≠ in1336_ip k (in1336_blk k x) ∧
      in1336_third k m x = in1335_NT (in1336_lab k x) 2) ∨
    ((in1336_lab k x = 6 ∨ in1336_lab k x = 15 ∨ in1336_lab k x = 16 ∨ in1336_lab k x = 52) ∧
      (in1336_third k m x = 6 ∨ in1336_third k m x = 15 ∨ in1336_third k m x = 16 ∨
        in1336_third k m x = 52)) := by
  have cx := in1336_cons k x
  unfold in1336_third in1336_op in1336_ip
  split_ifs <;> omega

theorem in1336_nb_fwd (k m x y : ℕ) (h : in1336_adj k m x y) :
    in1336_lab k y = in1335_NT (in1336_lab k x) 0 ∨ in1336_lab k y = in1335_NT (in1336_lab k x) 1 ∨
      in1336_lab k y = in1336_third k m x := by
  rcases h with ⟨h1, h2⟩ | h | h
  · rcases in1335_tN _ (in1336_lab_lt k x) _ (in1336_lab_lt k y) h2 with e | e | ⟨e, np⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · right; right
      rcases in1336_third_cases k m x with ⟨-, -, -, h3⟩ | ⟨h3, -⟩
      · rw [h3]; exact e
      · omega
  · right; right
    obtain ⟨a1, a2, a3⟩ := h
    unfold in1336_third; rw [if_pos a2, a3, a1]
  · right; right
    obtain ⟨a1, a2, a3⟩ := h
    have hne : in1336_lab k x ≠ in1336_op k (in1336_blk k x) := by
      rw [a3]; unfold in1336_op in1336_ip; split_ifs <;> omega
    unfold in1336_third; rw [if_neg hne, if_pos a3, a2]; congr 1
    rw [a1, in1336_prv_nxt]

theorem in1336_nb_bwd (k m : ℕ) (hk : 1 ≤ k) (v : Fin (16 * k + 56 * m)) (l : ℕ)
    (hl : l = in1335_NT (in1336_lab k v.val) 0 ∨ l = in1335_NT (in1336_lab k v.val) 1 ∨
      l = in1336_third k m v.val) :
    ∃ w : Fin (16 * k + 56 * m), (in1336_G k m).Adj v w ∧ in1336_lab k w.val = l := by
  obtain ⟨n0, n1, c0, c1, i0, i1, -, -, -, -, hnp⟩ := in1335_tN2 _ (in1336_lab_lt k v.val)
  have cv := in1336_cons k v.val
  have bv := in1336_blk_lt k m v.val v.isLt
  rcases hl with rfl | rfl | rfl
  · obtain ⟨w, hw1, hw2⟩ := in1336_ex k m (in1336_blk k v.val) _ bv n0 (by omega)
    exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i0⟩, hw2⟩
  · obtain ⟨w, hw1, hw2⟩ := in1336_ex k m (in1336_blk k v.val) _ bv n1 (by omega)
    exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i1⟩, hw2⟩
  · by_cases k1 : in1336_lab k v.val = in1336_op k (in1336_blk k v.val)
    · obtain ⟨w, hw1, hw2⟩ := in1336_ex k m (in1336_nxt (k + m - 1) (in1336_blk k v.val))
        (in1336_ip k (in1336_nxt (k + m - 1) (in1336_blk k v.val)))
        (by unfold in1336_nxt; split_ifs <;> omega) (by unfold in1336_ip; split_ifs <;> omega)
        (by unfold in1336_ip; split_ifs <;> omega)
      refine ⟨w, Or.inr (Or.inl ⟨hw1, k1, by rw [hw2, hw1]⟩), ?_⟩
      rw [hw2]; unfold in1336_third; rw [if_pos k1]
    · by_cases k2 : in1336_lab k v.val = in1336_ip k (in1336_blk k v.val)
      · obtain ⟨w, hw1, hw2⟩ := in1336_ex k m (in1336_prv (k + m - 1) (in1336_blk k v.val))
          (in1336_op k (in1336_prv (k + m - 1) (in1336_blk k v.val)))
          (by unfold in1336_prv; split_ifs <;> omega) (by unfold in1336_op; split_ifs <;> omega)
          (by unfold in1336_op; split_ifs <;> omega)
        refine ⟨w, Or.inr (Or.inr ⟨?_, by rw [hw2, hw1], k2⟩), ?_⟩
        · rw [hw1]; unfold in1336_nxt in1336_prv; split_ifs <;> omega
        · rw [hw2]; unfold in1336_third; rw [if_neg k1, if_pos k2]
      · rcases in1336_third_cases k m v.val with ⟨np, -, -, h3⟩ | ⟨h3, -⟩
        · obtain ⟨n2, c2, i2⟩ := hnp np
          obtain ⟨w, hw1, hw2⟩ := in1336_ex k m (in1336_blk k v.val) _ bv n2 (by omega)
          exact ⟨w, Or.inl ⟨hw1.symm, by rw [hw2]; exact i2⟩, by rw [hw2, h3]⟩
        · exfalso
          unfold in1336_op at k1; unfold in1336_ip at k2
          split_ifs at k1 k2 <;> omega

theorem in1336_cubic (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (v : Fin (16 * k + 56 * m)) :
    ((in1336_G k m).neighborSet v).ncard = 3 := by
  have hinjOn : Set.InjOn (fun w : Fin (16 * k + 56 * m) => in1336_lab k w.val)
      ((in1336_G k m).neighborSet v) :=
    fun w1 h1 w2 h2 e => Fin.ext (in1336_inj k m _ _ _ hk hm h1 h2 e)
  rw [← Set.InjOn.ncard_image hinjOn]
  obtain ⟨-, -, -, -, -, -, d01, d02, d12, hp, -⟩ := in1335_tN2 _ (in1336_lab_lt k v.val)
  have himg : (fun w : Fin (16 * k + 56 * m) => in1336_lab k w.val) '' (in1336_G k m).neighborSet v =
      {in1335_NT (in1336_lab k v.val) 0, in1335_NT (in1336_lab k v.val) 1, in1336_third k m v.val} := by
    ext x
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact in1336_nb_fwd k m _ _ hw
    · intro hx
      exact in1336_nb_bwd k m hk v x hx
  rw [himg]
  refine Set.ncard_eq_three.mpr ⟨_, _, _, d01, ?_, ?_, rfl⟩
  · rcases in1336_third_cases k m v.val with ⟨-, -, -, h3⟩ | ⟨h3, h4⟩
    · rw [h3]; exact d02
    · have := (hp h3).1; omega
  · rcases in1336_third_cases k m v.val with ⟨-, -, -, h3⟩ | ⟨h3, h4⟩
    · rw [h3]; exact d12
    · have := (hp h3).2; omega

abbrev in1336_W (a b c : ℕ) : Prop := c ≠ a ∧ ¬ (in1336_P4 a ∧ in1336_P4 b ∧ in1336_P4 c)

theorem in1336_tG3 : ∀ a, a < 72 → ∀ b ∈ in1336_NH a, ∀ c ∈ in1336_NH b, in1336_W a b c →
    a ∈ in1336_NH c → in1336_W b c a → in1336_W c a b → False := by decide +kernel
theorem in1336_tG4 : ∀ a, a < 72 → ∀ b ∈ in1336_NH a, ∀ c ∈ in1336_NH b, in1336_W a b c →
    ∀ d ∈ in1336_NH c, in1336_W b c d → a ∈ in1336_NH d → in1336_W c d a → in1336_W d a b →
    False := by decide +kernel
theorem in1336_tG5 : ∀ a, a < 72 → ∀ b ∈ in1336_NH a, ∀ c ∈ in1336_NH b, in1336_W a b c →
    ∀ d ∈ in1336_NH c, in1336_W b c d → ∀ e ∈ in1336_NH d, in1336_W c d e → a ∈ in1336_NH e →
    in1336_W d e a → in1336_W e a b → False := by decide +kernel

theorem in1336_Wv (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (x y z : Fin (16 * k + 56 * m))
    (hy : (in1336_G k m).Adj y x) (hz : (in1336_G k m).Adj x z) (hne : y ≠ z) :
    in1336_W (in1336_lab k y.val) (in1336_lab k x.val) (in1336_lab k z.val) := by
  refine ⟨fun e => hne (Fin.ext (in1336_inj k m _ _ _ hk hm hy.symm hz e.symm)), ?_⟩
  rintro ⟨p1, p2, p3⟩
  exact hne (Fin.ext (in1336_port k m _ _ _ hy.symm hz p2 p1 p3))

theorem in1336_girth (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : (6 : ℕ∞) ≤ (in1336_G k m).egirth := by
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
      in1336_lab k (w.getVert (j+1)).val ∈ in1336_NH (in1336_lab k (w.getVert j).val) :=
    fun j hj => in1336_hom k m _ _ hk hm (w.adj_getVert_succ hj)
  have hend : w.getVert w.length = w.getVert 0 := by rw [w.getVert_length, w.getVert_zero]
  have hNB : ∀ j, j + 1 < w.length → in1336_W (in1336_lab k (w.getVert j).val)
      (in1336_lab k (w.getVert (j+1)).val) (in1336_lab k (w.getVert (j+2)).val) := by
    intro j hj
    have h1 : (in1336_G k m).Adj (w.getVert (j+1)) (w.getVert (j+1+1)) := w.adj_getVert_succ (by omega)
    have h2 : (in1336_G k m).Adj (w.getVert j) (w.getVert (j+1)) := w.adj_getVert_succ (by omega)
    refine in1336_Wv k m hk hm _ _ _ h2 h1 ?_
    by_cases hj2 : j + 2 < w.length
    · exact (hne (j+2) j hj2 (by omega) (by omega)).symm
    · have e2 : j + 1 + 1 = w.length := by omega
      rw [e2, hend]
      exact (hne 0 j (by omega) (by omega) (by omega)).symm
  have hW : in1336_W (in1336_lab k (w.getVert (w.length - 1)).val) (in1336_lab k (w.getVert 0).val)
      (in1336_lab k (w.getVert 1).val) := by
    have h1 : (in1336_G k m).Adj (w.getVert 0) (w.getVert (0+1)) := w.adj_getVert_succ (by omega)
    have h2 : (in1336_G k m).Adj (w.getVert (w.length - 1)) (w.getVert (w.length - 1 + 1)) :=
      w.adj_getVert_succ (by omega)
    rw [show w.length - 1 + 1 = w.length by omega, hend] at h2
    exact in1336_Wv k m hk hm _ _ _ h2 h1 (hne (w.length - 1) 1 (by omega) (by omega) (by omega))
  have h0 := in1336_lab_lt k (w.getVert 0).val
  have hk' : w.length = 3 ∨ w.length = 4 ∨ w.length = 5 := by omega
  rcases hk' with hk' | hk' | hk'
  · have a0 := hadj 0 (by omega)
    have a1 := hadj 1 (by omega)
    have a2 := hadj 2 (by omega)
    have n0 := hNB 0 (by omega)
    have n1 := hNB 1 (by omega)
    rw [show (2 : ℕ) + 1 = w.length by omega, hend] at a2 n1
    rw [show w.length - 1 = 2 by omega] at hW
    exact in1336_tG3 _ h0 _ a0 _ a1 n0 a2 n1 hW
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
    exact in1336_tG4 _ h0 _ a0 _ a1 n0 _ a2 n1 a3 n2 hW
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
    exact in1336_tG5 _ h0 _ a0 _ a1 n0 _ a2 n1 _ a3 n2 a4 n3 hW

theorem in1336_reach_op (k m : ℕ) : ∀ n, ∀ x y : Fin (16 * k + 56 * m),
    in1336_blk k y.val = in1336_blk k x.val → in1336_lab k y.val = in1336_op k (in1336_blk k x.val) →
    in1335_DP (in1336_lab k x.val) < n → (in1336_G k m).Reachable x y := by
  intro n
  induction n with
  | zero => intro x y _ _ h; omega
  | succ n ih =>
    intro x y hb hl hd
    have cx := in1336_cons k x.val
    have hroot : in1336_lab k x.val = in1336_op k (in1336_blk k x.val) → (in1336_G k m).Reachable x y := by
      intro h
      have : x = y := Fin.ext (in1336_uniq k _ _ hb.symm (h.trans hl.symm))
      rw [this]
    rcases in1335_tC _ (in1336_lab_lt k x.val) with h | h | ⟨p1, p2, p3, p4⟩
    · exact hroot (by unfold in1336_op; split_ifs <;> omega)
    · exact hroot (by unfold in1336_op; split_ifs <;> omega)
    · obtain ⟨z, hz1, hz2⟩ := in1336_ex k m (in1336_blk k x.val) _ (in1336_blk_lt k m _ x.isLt) p1 (by omega)
      have hxz : (in1336_G k m).Adj x z := Or.inl ⟨hz1.symm, by rw [hz2]; exact p3⟩
      exact hxz.reachable.trans (ih z y (by rw [hz1, hb]) (by rw [hz1]; exact hl) (by rw [hz2]; omega))

theorem in1336_connected (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : (in1336_G k m).Connected := by
  obtain ⟨r, hr1, hr2⟩ := in1336_ex k m 0 6 (by omega) (by norm_num) (by omega)
  have hB : ∀ n, ∀ y : Fin (16 * k + 56 * m), in1336_lab k y.val = in1336_op k (in1336_blk k y.val) →
      (in1336_blk k y.val = 0 ∨ k + m - 1 - in1336_blk k y.val < n) → (in1336_G k m).Reachable y r := by
    intro n
    induction n with
    | zero =>
      intro y hl hn
      have hb0 : in1336_blk k y.val = 0 := by omega
      have : y = r := Fin.ext (in1336_uniq k _ _ (hb0.trans hr1.symm)
        (by rw [hl, hr2, hb0]; unfold in1336_op; rw [if_pos (by omega)]))
      rw [this]
    | succ n ih =>
      intro y hl hn
      by_cases hb0 : in1336_blk k y.val = 0
      · have : y = r := Fin.ext (in1336_uniq k _ _ (hb0.trans hr1.symm)
          (by rw [hl, hr2, hb0]; unfold in1336_op; rw [if_pos (by omega)]))
        rw [this]
      · have by' := in1336_blk_lt k m _ y.isLt
        obtain ⟨w, hw1, hw2⟩ := in1336_ex k m (in1336_nxt (k + m - 1) (in1336_blk k y.val))
          (in1336_ip k (in1336_nxt (k + m - 1) (in1336_blk k y.val)))
          (by unfold in1336_nxt; split_ifs <;> omega) (by unfold in1336_ip; split_ifs <;> omega)
          (by unfold in1336_ip; split_ifs <;> omega)
        have hyw : (in1336_G k m).Adj y w := Or.inr (Or.inl ⟨hw1, hl, by rw [hw2, hw1]⟩)
        obtain ⟨w', hw1', hw2'⟩ := in1336_ex k m (in1336_blk k w.val) (in1336_op k (in1336_blk k w.val))
          (in1336_blk_lt k m _ w.isLt) (by unfold in1336_op; split_ifs <;> omega)
          (by unfold in1336_op; split_ifs <;> omega)
        refine hyw.reachable.trans ((in1336_reach_op k m _ w w' hw1' hw2' (Nat.lt_succ_self _)).trans ?_)
        refine ih w' (by rw [hw2', hw1']) ?_
        rw [hw1', hw1]; unfold in1336_nxt; split_ifs <;> omega
  have hall : ∀ x : Fin (16 * k + 56 * m), (in1336_G k m).Reachable x r := by
    intro x
    obtain ⟨x', h1, h2⟩ := in1336_ex k m (in1336_blk k x.val) (in1336_op k (in1336_blk k x.val))
      (in1336_blk_lt k m _ x.isLt) (by unfold in1336_op; split_ifs <;> omega)
      (by unfold in1336_op; split_ifs <;> omega)
    refine (in1336_reach_op k m _ x x' h1 h2 (Nat.lt_succ_self _)).trans ?_
    exact hB (k + m) x' (by rw [h2, h1]) (by right; omega)
  have : Nonempty (Fin (16 * k + 56 * m)) := ⟨r⟩
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

theorem in1336_tF5n : ∀ t : Bool, ∀ a, a < 72 → ∀ b ∈ in1336_NH a,
    ∃ p ∈ in1335_FL t, (p.1 = a ∧ p.2 ≠ b) ∨ (p.2 = a ∧ p.1 ≠ b) ∨ (p.1 = b ∧ p.2 ≠ a) ∨
      (p.2 = b ∧ p.1 ≠ a) := by decide +kernel
theorem in1336_tF5 (t : Bool) (a : ℕ) (ha : a < 72) (b : ℕ) (hb : b ∈ in1336_NH a) :
    ∃ c, c < 72 ∧ ((((a, c) ∈ in1335_FL t ∨ (c, a) ∈ in1335_FL t) ∧ c ≠ b) ∨
      (((b, c) ∈ in1335_FL t ∨ (c, b) ∈ in1335_FL t) ∧ c ≠ a)) := by
  obtain ⟨⟨p1, p2⟩, hp, h⟩ := in1336_tF5n t a ha b hb
  have q := in1335_tF1 t _ hp
  dsimp only at h q
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨p2, q.2.1, Or.inl ⟨Or.inl hp, h⟩⟩
  · exact ⟨p1, q.1, Or.inl ⟨Or.inr hp, h⟩⟩
  · exact ⟨p2, q.2.1, Or.inr ⟨Or.inl hp, h⟩⟩
  · exact ⟨p1, q.1, Or.inr ⟨Or.inr hp, h⟩⟩

def in1336_isC (t : Bool) (k m : ℕ) (e : Sym2 (Fin (16 * k + 56 * m))) (u : Fin (16 * k + 56 * m)) : Prop :=
  ∃ v : Fin (16 * k + 56 * m), e = s(u, v) ∧ in1336_blk k u.val = in1336_blk k v.val ∧
    (in1336_lab k u.val, in1336_lab k v.val) ∈ in1335_FL t
def in1336_Rp (t : Bool) (k m : ℕ) (e : Sym2 (Fin (16 * k + 56 * m))) : Prop :=
  ∃ u, in1336_isC t k m e u
noncomputable def in1336_R (t : Bool) (k m : ℕ) : Finset (in1336_G k m).edgeSet :=
  (Set.toFinite {e : (in1336_G k m).edgeSet | in1336_Rp t k m e.1}).toFinset
noncomputable def in1336_B (k m : ℕ) (i : Fin k) : Finset (in1336_G k m).edgeSet :=
  (Set.toFinite {e : (in1336_G k m).edgeSet |
    ∃ u, in1336_isC true k m e.1 u ∧ in1336_blk k u.val = i.val}).toFinset

theorem in1336_mem_R (t : Bool) (k m : ℕ) (e : (in1336_G k m).edgeSet) :
    e ∈ in1336_R t k m ↔ in1336_Rp t k m e.1 := by
  simp [in1336_R]
theorem in1336_mem_B (k m : ℕ) (i : Fin k) (e : (in1336_G k m).edgeSet) :
    e ∈ in1336_B k m i ↔ ∃ u, in1336_isC true k m e.1 u ∧ in1336_blk k u.val = i.val := by
  simp [in1336_B]

theorem in1336_isC_mem (t : Bool) (k m : ℕ) (e : Sym2 (Fin (16 * k + 56 * m))) (u : Fin (16 * k + 56 * m))
    (h : in1336_isC t k m e u) : u ∈ e := by
  obtain ⟨v, rfl, -⟩ := h
  exact Sym2.mem_mk_left _ _

theorem in1336_FC (t : Bool) (k m : ℕ) (e f : Sym2 (Fin (16 * k + 56 * m)))
    (u u' x : Fin (16 * k + 56 * m)) (h : in1336_isC t k m e u) (h' : in1336_isC t k m f u')
    (hx : x ∈ e) (hx' : x ∈ f) : u = u' := by
  obtain ⟨v, rfl, hb, hF⟩ := h
  obtain ⟨v', rfl, hb', hF'⟩ := h'
  rw [Sym2.mem_iff] at hx hx'
  have t2 := in1335_tF2 t _ hF _ hF'
  have t2' := in1335_tF2 t _ hF' _ hF
  dsimp only at t2 t2'
  rcases hx with h1 | h1 <;> rcases hx' with h2 | h2
  · exact h1.symm.trans h2
  · exact absurd (by rw [← h2, h1]) t2.1
  · exact absurd (by rw [← h1, h2]) t2'.1
  · have e : v = v' := h1.symm.trans h2
    subst e
    exact Fin.ext (in1336_uniq k _ _ (hb.trans hb'.symm) (t2'.2 rfl))

theorem in1336_L3 (t : Bool) (k m : ℕ) (a b c : Sym2 (Fin (16 * k + 56 * m))) (x : Fin (16 * k + 56 * m))
    (ha : in1336_Rp t k m a) (hb : in1336_Rp t k m b) (hc : in1336_Rp t k m c)
    (xa : x ∈ a) (xb : x ∈ b) (xc : x ∈ c) : a = b ∨ a = c ∨ b = c := by
  obtain ⟨u0, h0⟩ := ha
  obtain ⟨u1, h1⟩ := hb
  obtain ⟨u2, h2⟩ := hc
  have e1 : u0 = u1 := in1336_FC t k m _ _ _ _ x h0 h1 xa xb
  have e2 : u0 = u2 := in1336_FC t k m _ _ _ _ x h0 h2 xa xc
  subst e1; subst e2
  obtain ⟨v0, rfl, b0, F0⟩ := h0
  obtain ⟨v1, rfl, b1, F1⟩ := h1
  obtain ⟨v2, rfl, b2, F2⟩ := h2
  rcases in1335_tF3 t _ F0 _ F1 rfl _ F2 rfl with e | e | e
  · left; rw [show v0 = v1 from Fin.ext (in1336_uniq k _ _ (b0.symm.trans b1) e)]
  · right; left; rw [show v0 = v2 from Fin.ext (in1336_uniq k _ _ (b0.symm.trans b2) e)]
  · right; right; rw [show v1 = v2 from Fin.ext (in1336_uniq k _ _ (b1.symm.trans b2) e)]

theorem in1336_L2 (t : Bool) (k m : ℕ) (u v : Fin (16 * k + 56 * m)) (f : Sym2 (Fin (16 * k + 56 * m)))
    (hb : in1336_blk k u.val = in1336_blk k v.val)
    (hF : (in1336_lab k u.val, in1336_lab k v.val) ∈ in1335_FL t)
    (hf : in1336_Rp t k m f) (hv : v ∈ f) : f = s(u, v) := by
  obtain ⟨u', h'⟩ := hf
  have hu : u = u' := in1336_FC t k m s(u, v) f u u' v ⟨v, rfl, hb, hF⟩ h' (Sym2.mem_mk_right _ _) hv
  subst hu
  obtain ⟨v', rfl, hb', hF'⟩ := h'
  rw [Sym2.mem_iff] at hv
  have t2 := (in1335_tF2 t _ hF _ hF).1
  dsimp only at t2
  rcases hv with h | h
  · exact absurd (by rw [h]) t2
  · rw [h]

theorem in1336_FA (t : Bool) (k m : ℕ) (u v : Fin (16 * k + 56 * m))
    (hb : in1336_blk k u.val = in1336_blk k v.val)
    (hF : (in1336_lab k u.val, in1336_lab k v.val) ∈ in1335_FL t) : (in1336_G k m).Adj u v :=
  Or.inl ⟨hb, (in1335_tF1 t _ hF).2.2.2⟩

theorem in1336_EX (t : Bool) (k m : ℕ) (x : Fin (16 * k + 56 * m)) (c : ℕ)
    (hc : (in1336_lab k x.val, c) ∈ in1335_FL t ∨ (c, in1336_lab k x.val) ∈ in1335_FL t) :
    ∃ w : Fin (16 * k + 56 * m), in1336_lab k w.val = c ∧ ∃ f ∈ in1336_R t k m, f.1 = s(x, w) := by
  have cx := in1336_cons k x.val
  have bx := in1336_blk_lt k m _ x.isLt
  rcases hc with h | h
  · have p := in1335_tF1 t _ h
    dsimp only at p
    obtain ⟨w, hw1, hw2⟩ := in1336_ex k m (in1336_blk k x.val) c bx p.2.1 (by omega)
    have hF : (in1336_lab k x.val, in1336_lab k w.val) ∈ in1335_FL t := by rw [hw2]; exact h
    exact ⟨w, hw2, ⟨s(x, w), (SimpleGraph.mem_edgeSet _).2 (in1336_FA t k m x w hw1.symm hF)⟩,
      (in1336_mem_R t k m _).2 ⟨x, w, rfl, hw1.symm, hF⟩, rfl⟩
  · have p := in1335_tF1 t _ h
    dsimp only at p
    obtain ⟨w, hw1, hw2⟩ := in1336_ex k m (in1336_blk k x.val) c bx p.1 (by omega)
    have hF : (in1336_lab k w.val, in1336_lab k x.val) ∈ in1335_FL t := by rw [hw2]; exact h
    exact ⟨w, hw2, ⟨s(x, w), (SimpleGraph.mem_edgeSet _).2 (in1336_FA t k m w x hw1 hF).symm⟩,
      (in1336_mem_R t k m _).2 ⟨w, x, Sym2.eq_swap, hw1, hF⟩, rfl⟩

theorem in1336_sumA (g : ℕ → ℕ) : ∀ k, ∑ x ∈ Finset.range (16 * k), g (x % 16) =
    k * ∑ j ∈ Finset.range 16, g j := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 16 * (k + 1) = 16 * k + 16 by ring, Finset.sum_range_add, ih]
    have : ∀ x ∈ Finset.range 16, g ((16 * k + x) % 16) = g x := by
      intro x hx; rw [Finset.mem_range] at hx; congr 1; omega
    rw [Finset.sum_congr rfl this]; ring

theorem in1336_sumB (g : ℕ → ℕ) : ∀ m, ∑ x ∈ Finset.range (56 * m), g (16 + x % 56) =
    m * ∑ j ∈ Finset.range 56, g (16 + j) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 56 * (m + 1) = 56 * m + 56 by ring, Finset.sum_range_add, ih]
    have : ∀ x ∈ Finset.range 56, g (16 + (56 * m + x) % 56) = g (16 + x) := by
      intro x hx; rw [Finset.mem_range] at hx; congr 1; omega
    rw [Finset.sum_congr rfl this]; ring

theorem in1336_cnt_range (t : Bool) (k m : ℕ) :
    ((Finset.range (16 * k + 56 * m)).filter (fun x => ¬ in1335_Cov t (in1336_lab k x))).card =
      (if t then 1 else 4) * k + 20 * m := by
  rw [Finset.card_filter, Finset.sum_range_add]
  have h1 : ∀ x ∈ Finset.range (16 * k), (if ¬ in1335_Cov t (in1336_lab k x) then 1 else 0) =
      (fun l => if ¬ in1335_Cov t l then 1 else 0) (x % 16) := by
    intro x hx; rw [Finset.mem_range] at hx
    simp only; rw [show in1336_lab k x = x % 16 by unfold in1336_lab; rw [if_pos hx]]
  have h2 : ∀ x ∈ Finset.range (56 * m), (if ¬ in1335_Cov t (in1336_lab k (16 * k + x)) then 1 else 0) =
      (fun l => if ¬ in1335_Cov t l then 1 else 0) (16 + x % 56) := by
    intro x hx
    simp only; rw [show in1336_lab k (16 * k + x) = 16 + x % 56 by
      unfold in1336_lab; rw [if_neg (by omega)]; congr 1; omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    in1336_sumA (fun l => if ¬ in1335_Cov t l then 1 else 0),
    in1336_sumB (fun l => if ¬ in1335_Cov t l then 1 else 0)]
  obtain ⟨c1, c2⟩ := in1335_tF6 t
  rw [Finset.card_filter] at c1 c2

  rw [c1, c2]; ring

theorem in1336_cnt (t : Bool) (k m : ℕ) :
    (Finset.univ.filter (fun v : Fin (16 * k + 56 * m) => ¬ in1335_Cov t (in1336_lab k v.val))).card =
      (if t then 1 else 4) * k + 20 * m := by
  rw [← in1336_cnt_range t k m, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.isLt, hv⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

theorem in1336_unc_iff (t : Bool) (k m : ℕ) (v : Fin (16 * k + 56 * m)) :
    (∀ e ∈ in1336_R t k m, v ∉ e.1) ↔ ¬ in1335_Cov t (in1336_lab k v.val) := by
  constructor
  · rintro h ⟨⟨p1, p2⟩, hp, hcc⟩
    dsimp only at hcc
    rcases hcc with rfl | rfl
    · obtain ⟨w, -, f, hf, hfe⟩ := in1336_EX t k m v p2 (Or.inl hp)
      exact h f hf (by rw [hfe]; exact Sym2.mem_mk_left _ _)
    · obtain ⟨w, -, f, hf, hfe⟩ := in1336_EX t k m v p1 (Or.inr hp)
      exact h f hf (by rw [hfe]; exact Sym2.mem_mk_left _ _)
  · intro h e he hv
    apply h
    rw [in1336_mem_R] at he
    obtain ⟨u, w, hew, hb, hF⟩ := he
    rw [hew, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨_, hF, Or.inl rfl⟩
    · exact ⟨_, hF, Or.inr rfl⟩

theorem in1336_noTri (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (a b d : Fin (16 * k + 56 * m))
    (h1 : (in1336_G k m).Adj a b) (h2 : (in1336_G k m).Adj b d) (h3 : (in1336_G k m).Adj d a) : False :=
  in1336_tG3 _ (in1336_lab_lt k a.val) _ (in1336_hom k m _ _ hk hm h1) _ (in1336_hom k m _ _ hk hm h2)
    (in1336_Wv k m hk hm b a d h1 h2 h3.ne.symm) (in1336_hom k m _ _ hk hm h3)
    (in1336_Wv k m hk hm d b a h2 h3 h1.ne.symm) (in1336_Wv k m hk hm a d b h3 h1 h2.ne.symm)

theorem in1336_forest (t : Bool) (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    op309_uncolored_almost_star_forest (in1336_G k m) (in1336_R t k m) ∧
    (∀ v, ((in1336_R t k m).filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ in1336_R t k m, ¬ ∃ a b, e.1 = s(a,b) ∧
      ((in1336_R t k m).filter fun f => a ∈ f.1).card = 2 ∧
      ((in1336_R t k m).filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : (in1336_G k m).edgeSet, (∃ f, (in1336_G k m).lineGraph.Adj e f) →
      ∃ f ∈ in1336_R t k m, (in1336_G k m).lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ in1336_R t k m, v ∉ e.1).card = (if t then 1 else 4) * k + 20 * m := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [in1336_mem_R] at he
    obtain ⟨u, v, hev, hb, hF⟩ := he
    obtain ⟨c, hc, hF2, hne⟩ := in1335_tF4 t _ hF
    obtain ⟨w, hw, f, hf, hfe⟩ := in1336_EX t k m u c (Or.inl hF2)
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
    exact in1336_noTri k m hk hm a b d ((SimpleGraph.mem_edgeSet _).1 a1)
      ((SimpleGraph.mem_edgeSet _).1 a2) ((SimpleGraph.mem_edgeSet _).1 a3)
  · intro e0 h0 e1 h1 e2 h2 e3 h3 hnd
    rintro ⟨a01, a2, -⟩
    rw [in1336_mem_R] at h0 h1 h2
    obtain ⟨u0, c0⟩ := h0
    obtain ⟨u1, c1⟩ := h1
    obtain ⟨u2, c2⟩ := h2
    rw [SimpleGraph.lineGraph_adj_iff_exists] at a01
    obtain ⟨n01, x, x0, x1⟩ := a01
    have e01 : u0 = u1 := in1336_FC t k m _ _ _ _ x c0 c1 x0 x1
    have e2' : u2 = u0 := by
      rcases a2 with a | a <;> rw [SimpleGraph.lineGraph_adj_iff_exists] at a <;>
        obtain ⟨-, y, y2, y0⟩ := a
      · exact in1336_FC t k m _ _ _ _ y c2 c0 y2 y0
      · exact (in1336_FC t k m _ _ _ _ y c2 c1 y2 y0).trans e01.symm
    have m0 : u0 ∈ e0.1 := in1336_isC_mem t k m _ _ c0
    have m1 : u0 ∈ e1.1 := by rw [e01]; exact in1336_isC_mem t k m _ _ c1
    have m2 : u0 ∈ e2.1 := by rw [← e2']; exact in1336_isC_mem t k m _ _ c2
    have hnd' : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 := by
      simp at hnd; tauto
    rcases in1336_L3 t k m e0.1 e1.1 e2.1 u0 ⟨u0, c0⟩ ⟨u1, c1⟩ ⟨u2, c2⟩ m0 m1 m2 with h | h | h
    · exact hnd'.1 (Subtype.ext h)
    · exact hnd'.2.1 (Subtype.ext h)
    · exact hnd'.2.2 (Subtype.ext h)
  · intro v
    by_contra h
    rw [not_le] at h
    obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3⟩ := Finset.two_lt_card.1 h
    rw [Finset.mem_filter] at ha hb hc
    rcases in1336_L3 t k m a.1 b.1 c.1 v ((in1336_mem_R t k m _).1 ha.1) ((in1336_mem_R t k m _).1 hb.1)
      ((in1336_mem_R t k m _).1 hc.1) ha.2 hb.2 hc.2 with e | e | e
    · exact n1 (Subtype.ext e)
    · exact n2 (Subtype.ext e)
    · exact n3 (Subtype.ext e)
  · rintro e he ⟨a, b, hab, ha, hb⟩
    rw [in1336_mem_R] at he
    obtain ⟨u, v, hev, hbb, hF⟩ := he
    have hleaf : ((in1336_R t k m).filter fun f => v ∈ f.1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro f hf f2 hg
      rw [Finset.mem_filter] at hf hg
      exact Subtype.ext ((in1336_L2 t k m u v f.1 hbb hF ((in1336_mem_R t k m _).1 hf.1) hf.2).trans
        (in1336_L2 t k m u v f2.1 hbb hF ((in1336_mem_R t k m _).1 hg.1) hg.2).symm)
    rw [hev] at hab
    rcases Sym2.eq_iff.1 hab with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at hleaf; omega
    · rw [h] at hleaf; omega
  · rintro ⟨e, he⟩ -
    revert he
    refine Sym2.ind (fun x y => ?_) e
    intro he
    have hxy : (in1336_G k m).Adj x y := (SimpleGraph.mem_edgeSet _).1 he
    obtain ⟨c, hc, hcc⟩ := in1336_tF5 t _ (in1336_lab_lt k x.val) _ (in1336_hom k m _ _ hk hm hxy)
    rcases hcc with ⟨h, hne⟩ | ⟨h, hne⟩
    · obtain ⟨w, hw, f, hf, hfe⟩ := in1336_EX t k m x c h
      refine ⟨f, hf, ?_⟩
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h' => ?_, x, Sym2.mem_mk_left _ _, by rw [hfe]; exact Sym2.mem_mk_left _ _⟩
      have h2 : s(x, y) = s(x, w) := by rw [← hfe, ← h']
      have h3 : y = w := Sym2.congr_right.1 h2
      exact hne (by rw [← hw, ← h3])
    · obtain ⟨w, hw, f, hf, hfe⟩ := in1336_EX t k m y c h
      refine ⟨f, hf, ?_⟩
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h' => ?_, y, Sym2.mem_mk_right _ _, by rw [hfe]; exact Sym2.mem_mk_left _ _⟩
      have h2 : s(x, y) = s(y, w) := by rw [← hfe, ← h']
      rcases Sym2.eq_iff.1 h2 with ⟨a, -⟩ | ⟨a, -⟩
      · exact hxy.ne a
      · exact hne (by rw [← hw, ← a])
  · rw [← in1336_cnt t k m]
    congr 1
    apply Finset.filter_congr
    intro v _
    exact in1336_unc_iff t k m v

def in1336_vA (k m : ℕ) (i : Fin k) (a : ℕ) : Fin (16 * k + 56 * m) :=
  ⟨16 * i.val + a % 16, by have := i.isLt; omega⟩

theorem in1336_vA_blk (k m : ℕ) (i : Fin k) (a : ℕ) : in1336_blk k (in1336_vA k m i a).val = i.val := by
  have := i.isLt
  show in1336_blk k (16 * i.val + a % 16) = i.val
  unfold in1336_blk; rw [if_pos (by omega)]; omega
theorem in1336_vA_lab (k m : ℕ) (i : Fin k) (a : ℕ) (ha : a < 16) :
    in1336_lab k (in1336_vA k m i a).val = a := by
  have := i.isLt
  show in1336_lab k (16 * i.val + a % 16) = a
  unfold in1336_lab; rw [if_pos (by omega)]; omega
theorem in1336_vA_inj (k m : ℕ) (i : Fin k) (a b : ℕ) (ha : a < 16) (hb : b < 16)
    (h : in1336_vA k m i a = in1336_vA k m i b) : a = b := by
  have := congrArg Fin.val h
  simp only [in1336_vA] at this
  omega
theorem in1336_vA_adj (k m : ℕ) (i : Fin k) (a b : ℕ) (ha : a < 16) (hb : b < 16)
    (h : in1335_I a b = true) : (in1336_G k m).Adj (in1336_vA k m i a) (in1336_vA k m i b) :=
  Or.inl ⟨by rw [in1336_vA_blk, in1336_vA_blk],
    by rw [in1336_vA_lab k m i a ha, in1336_vA_lab k m i b hb]; exact h⟩

theorem in1336_noncol (k m : ℕ) (i : Fin k) (col : (in1336_G k m).lineGraph.Coloring (Fin 5)) :
    ¬ ∀ e ∈ in1336_B k m i, simple_graph_edge_is_rich (in1336_G k m) col e := by
  intro hr
  obtain ⟨gc, hgc⟩ : ∃ gc : ℕ → ℕ → Fin 5, ∀ a b (h : (in1336_G k m).Adj (in1336_vA k m i a) (in1336_vA k m i b)),
      gc a b = col ⟨s(in1336_vA k m i a, in1336_vA k m i b), (SimpleGraph.mem_edgeSet _).2 h⟩ := by
    classical
    exact ⟨fun a b => if h : (in1336_G k m).Adj (in1336_vA k m i a) (in1336_vA k m i b) then
      col ⟨s(in1336_vA k m i a, in1336_vA k m i b), (SimpleGraph.mem_edgeSet _).2 h⟩ else 0,
      fun a b h => dif_pos h⟩
  have hsym : ∀ a b, a < 16 → b < 16 → in1335_I a b = true → gc a b = gc b a := by
    intro a b ha hb h
    have h1 := in1336_vA_adj k m i a b ha hb h
    rw [hgc a b h1, hgc b a h1.symm]
    exact congrArg col (Subtype.ext Sym2.eq_swap)
  have hmm : ∀ a b, a < 16 → b < 16 → in1335_I a b = true → gc (min a b) (max a b) = gc a b := by
    intro a b ha hb h
    rcases le_total a b with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1]
    · rw [min_eq_right h1, max_eq_left h1]
      exact hsym b a hb ha (by rw [in1335_I_symm]; exact h)
  have hP1 : ∀ a b d, (a < 16 ∧ b < 16 ∧ d < 16 ∧ in1335_I a b = true ∧ in1335_I a d = true ∧ b ≠ d) →
      gc (min a b) (max a b) ≠ gc (min a d) (max a d) := by
    rintro a b d ⟨ha, hb, hd, i1, i2, hne⟩
    have h1 := in1336_vA_adj k m i a b ha hb i1
    have h2 := in1336_vA_adj k m i a d ha hd i2
    rw [hmm a b ha hb i1, hmm a d ha hd i2, hgc a b h1, hgc a d h2]
    apply col.valid
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨fun h => ?_, in1336_vA k m i a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have h3 : s(in1336_vA k m i a, in1336_vA k m i b) = s(in1336_vA k m i a, in1336_vA k m i d) := congrArg Subtype.val h
    exact hne (in1336_vA_inj k m i b d hb hd (Sym2.congr_right.1 h3))
  have hP2 : ∀ a b z w, (a < 16 ∧ b < 16 ∧ z < 16 ∧ w < 16 ∧ (a, b) ∈ in1335_FL true ∧
      in1335_I a z = true ∧ in1335_I b w = true ∧ z ≠ b ∧ w ≠ a) →
      gc (min a z) (max a z) ≠ gc (min b w) (max b w) := by
    rintro a b z w ⟨ha, hb, hz, hw, hF, i1, i2, n1, n2⟩
    have hab := in1336_vA_adj k m i a b ha hb (in1335_tF1 true _ hF).2.2.2
    have h1 := in1336_vA_adj k m i a z ha hz i1
    have h2 := in1336_vA_adj k m i b w hb hw i2
    have nab : a ≠ b := fun h => hab.ne (by rw [h])
    rw [hmm a z ha hz i1, hmm b w hb hw i2, hgc a z h1, hgc b w h2]
    have he : (⟨s(in1336_vA k m i a, in1336_vA k m i b), (SimpleGraph.mem_edgeSet _).2 hab⟩ :
        (in1336_G k m).edgeSet) ∈ in1336_B k m i :=
      (in1336_mem_B k m i _).2 ⟨in1336_vA k m i a, ⟨in1336_vA k m i b, rfl,
        by rw [in1336_vA_blk, in1336_vA_blk],
        by rw [in1336_vA_lab k m i a ha, in1336_vA_lab k m i b hb]; exact hF⟩, in1336_vA_blk k m i a⟩
    refine hr _ he _ _ ?_ ?_ ?_
    · rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h => ?_, in1336_vA k m i a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      have h3 : s(in1336_vA k m i a, in1336_vA k m i b) = s(in1336_vA k m i a, in1336_vA k m i z) := congrArg Subtype.val h
      exact n1 (in1336_vA_inj k m i z b hz hb (Sym2.congr_right.1 h3).symm)
    · rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h => ?_, in1336_vA k m i b, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      have h3 : s(in1336_vA k m i a, in1336_vA k m i b) = s(in1336_vA k m i b, in1336_vA k m i w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.1 h3 with ⟨q, -⟩ | ⟨q, -⟩
      · exact nab (in1336_vA_inj k m i a b ha hb q)
      · exact n2 (in1336_vA_inj k m i w a hw ha q.symm)
    · intro h
      have h3 : s(in1336_vA k m i a, in1336_vA k m i z) = s(in1336_vA k m i b, in1336_vA k m i w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.1 h3 with ⟨q, -⟩ | ⟨-, q⟩
      · exact nab (in1336_vA_inj k m i a b ha hb q)
      · exact n1 (in1336_vA_inj k m i z b hz hb q)
  exact in1335_obs (gc 7 11) (gc 1 11) ((hP1 11 1 7 (by decide))).symm (gc 3 11) ((hP1 11 3 7 (by decide))).symm (hP1 11 1 3 (by decide)) (gc 7 15) (hP1 7 11 15 (by decide)) ((hP2 7 11 15 1 (by decide))).symm ((hP2 7 11 15 3 (by decide))).symm (gc 7 14) (hP1 7 11 14 (by decide)) ((hP2 7 11 14 1 (by decide))).symm ((hP2 7 11 14 3 (by decide))).symm ((hP1 7 14 15 (by decide))).symm (gc 5 14) (hP2 7 14 11 5 (by decide)) (hP2 7 14 15 5 (by decide)) ((hP1 14 5 7 (by decide))).symm (gc 4 14) (hP2 7 14 11 4 (by decide)) (hP2 7 14 15 4 (by decide)) ((hP1 14 4 7 (by decide))).symm ((hP1 14 4 5 (by decide))).symm (gc 4 9) ((hP2 9 3 4 11 (by decide))).symm ((hP1 4 9 14 (by decide))).symm (gc 6 13) ((hP2 13 1 6 11 (by decide))).symm ((hP2 13 4 6 14 (by decide))).symm ((hP2 13 4 6 9 (by decide))).symm (gc 4 13) ((hP2 13 1 4 11 (by decide))).symm ((hP1 4 13 14 (by decide))).symm (hP1 4 9 13 (by decide)) ((hP1 13 4 6 (by decide))).symm (gc 1 13) (hP1 1 11 13 (by decide)) ((hP2 13 4 1 14 (by decide))).symm ((hP2 13 4 1 9 (by decide))).symm ((hP1 13 1 6 (by decide))).symm ((hP1 13 1 4 (by decide))).symm (gc 1 8) ((hP1 1 8 11 (by decide))).symm (hP2 13 1 6 8 (by decide)) (hP2 13 1 4 8 (by decide)) ((hP1 1 8 13 (by decide))).symm (gc 0 10) ((hP2 10 5 0 14 (by decide))).symm (hP2 9 0 4 10 (by decide)) ((hP2 10 6 0 13 (by decide))).symm (gc 0 8) (hP2 9 0 4 8 (by decide)) ((hP1 8 0 1 (by decide))).symm ((hP1 0 8 10 (by decide))).symm (gc 0 9) ((hP2 9 3 0 11 (by decide))).symm ((hP1 9 0 4 (by decide))).symm ((hP1 0 9 10 (by decide))).symm (hP1 0 8 9 (by decide)) (gc 3 9) ((hP1 3 9 11 (by decide))).symm ((hP1 9 3 4 (by decide))).symm ((hP2 9 0 3 10 (by decide))).symm ((hP2 9 0 3 8 (by decide))).symm (hP1 9 0 3 (by decide)) (gc 3 12) (hP1 3 11 12 (by decide)) (hP2 9 3 4 12 (by decide)) (hP2 9 3 0 12 (by decide)) (hP1 3 9 12 (by decide)) (gc 2 15) ((hP1 15 2 7 (by decide))).symm ((hP2 2 8 15 1 (by decide))).symm ((hP2 2 8 15 0 (by decide))).symm ((hP2 2 12 15 3 (by decide))).symm (gc 5 12) ((hP1 5 12 14 (by decide))).symm (hP2 10 5 0 12 (by decide)) (hP1 12 3 5 (by decide)) (hP2 2 12 15 5 (by decide)) (gc 2 8) (hP1 8 1 2 (by decide)) (hP1 8 0 2 (by decide)) ((hP2 2 12 8 3 (by decide))).symm ((hP1 2 8 15 (by decide))).symm ((hP2 2 12 8 5 (by decide))).symm (gc 2 12) ((hP2 2 8 12 1 (by decide))).symm ((hP2 2 8 12 0 (by decide))).symm ((hP1 12 2 3 (by decide))).symm ((hP1 2 12 15 (by decide))).symm ((hP1 12 2 5 (by decide))).symm (hP1 2 8 12 (by decide)) (gc 5 10) ((hP1 5 10 14 (by decide))).symm ((hP2 10 6 5 13 (by decide))).symm (hP1 10 0 5 (by decide)) ((hP1 5 10 12 (by decide))).symm (gc 6 10) ((hP2 10 5 6 14 (by decide))).symm ((hP1 6 10 13 (by decide))).symm (hP1 10 0 6 (by decide)) ((hP2 10 5 6 12 (by decide))).symm (hP1 10 5 6 (by decide))


theorem in1336_tK1 : ∀ a, a < 72 → ∀ b ∈ in1336_NH a, ∀ d ∈ in1336_NH a, b ≠ d →
    ¬ ((a = 6 ∨ a = 15 ∨ a = 16 ∨ a = 52) ∧ (b = 6 ∨ b = 15 ∨ b = 16 ∨ b = 52) ∧
      (d = 6 ∨ d = 15 ∨ d = 16 ∨ d = 52)) → in1335_cS a b ≠ in1335_cS a d := by decide +kernel
theorem in1336_tK2 : ∀ p ∈ in1335_FL false, ∀ z ∈ in1336_NH p.1, z ≠ p.2 →
    ∀ w ∈ in1336_NH p.2, w ≠ p.1 → in1335_cS p.1 z ≠ in1335_cS p.2 w := by decide +kernel

def in1336_colS (k m : ℕ) : Sym2 (Fin (16 * k + 56 * m)) → Fin 5 :=
  Sym2.lift ⟨fun u v => ⟨in1335_cS (in1336_lab k u.val) (in1336_lab k v.val), in1335_cS_lt _ _⟩,
    fun _ _ => Fin.ext (in1335_cS_symm _ _)⟩

theorem in1336_KP (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (x y z : Fin (16 * k + 56 * m))
    (hy : (in1336_G k m).Adj x y) (hz : (in1336_G k m).Adj x z) (hne : y ≠ z) :
    in1336_colS k m s(x, y) ≠ in1336_colS k m s(x, z) := by
  intro h
  have h' : in1335_cS (in1336_lab k x.val) (in1336_lab k y.val) =
      in1335_cS (in1336_lab k x.val) (in1336_lab k z.val) := congrArg Fin.val h
  exact in1336_tK1 _ (in1336_lab_lt k _) _ (in1336_hom k m _ _ hk hm hy) _ (in1336_hom k m _ _ hk hm hz)
    (fun e => hne (Fin.ext (in1336_inj k m _ _ _ hk hm hy hz e)))
    (fun ⟨px, py, pz⟩ => hne (Fin.ext (in1336_port k m _ _ _ hy hz px py pz))) h'

theorem in1336_KV (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (e f : Sym2 (Fin (16 * k + 56 * m)))
    (he : e ∈ (in1336_G k m).edgeSet) (hf : f ∈ (in1336_G k m).edgeSet) (hne : e ≠ f)
    (x : Fin (16 * k + 56 * m)) (xe : x ∈ e) (xf : x ∈ f) : in1336_colS k m e ≠ in1336_colS k m f := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 xe
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 xf
  exact in1336_KP k m hk hm x y z ((SimpleGraph.mem_edgeSet _).1 he) ((SimpleGraph.mem_edgeSet _).1 hf)
    (fun h => hne (by rw [h]))

theorem in1336_KR1 (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (u v z w : Fin (16 * k + 56 * m))
    (hb : in1336_blk k u.val = in1336_blk k v.val)
    (hF : (in1336_lab k u.val, in1336_lab k v.val) ∈ in1335_FL false)
    (hz : (in1336_G k m).Adj u z) (hw : (in1336_G k m).Adj v w) (nz : z ≠ v) (nw : w ≠ u) :
    in1336_colS k m s(u, z) ≠ in1336_colS k m s(v, w) := by
  have huv := in1336_FA false k m u v hb hF
  intro h
  have h' : in1335_cS (in1336_lab k u.val) (in1336_lab k z.val) =
      in1335_cS (in1336_lab k v.val) (in1336_lab k w.val) := congrArg Fin.val h
  exact in1336_tK2 _ hF _ (in1336_hom k m _ _ hk hm hz)
    (fun e => nz (Fin.ext (in1336_inj k m _ _ _ hk hm hz huv e))) _ (in1336_hom k m _ _ hk hm hw)
    (fun e => nw (Fin.ext (in1336_inj k m _ _ _ hk hm hw huv.symm e))) h'

theorem in1336_KR (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (u v : Fin (16 * k + 56 * m))
    (hb : in1336_blk k u.val = in1336_blk k v.val)
    (hF : (in1336_lab k u.val, in1336_lab k v.val) ∈ in1335_FL false)
    (f gg : Sym2 (Fin (16 * k + 56 * m))) (hf : f ∈ (in1336_G k m).edgeSet) (hg : gg ∈ (in1336_G k m).edgeSet)
    (nf : s(u, v) ≠ f) (ng : s(u, v) ≠ gg) (hfg : f ≠ gg)
    (x y : Fin (16 * k + 56 * m)) (xe : x ∈ s(u, v)) (xf : x ∈ f) (ye : y ∈ s(u, v)) (yg : y ∈ gg) :
    in1336_colS k m f ≠ in1336_colS k m gg := by
  rw [Sym2.mem_iff] at xe ye
  rcases xe with rfl | rfl <;> rcases ye with rfl | rfl
  · exact in1336_KV k m hk hm f gg hf hg hfg _ xf yg
  · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 xf
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 yg
    exact in1336_KR1 k m hk hm _ _ z w hb hF ((SimpleGraph.mem_edgeSet _).1 hf)
      ((SimpleGraph.mem_edgeSet _).1 hg) (fun h => nf (by rw [h]))
      (fun h => ng (by rw [h]; exact Sym2.eq_swap))
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 xf
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 yg
    exact (in1336_KR1 k m hk hm _ _ z w hb hF ((SimpleGraph.mem_edgeSet _).1 hg)
      ((SimpleGraph.mem_edgeSet _).1 hf) (fun h => ng (by rw [h]))
      (fun h => nf (by rw [h]; exact Sym2.eq_swap))).symm
  · exact in1336_KV k m hk hm f gg hf hg hfg _ xf yg

theorem in1336_colex (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ col : (in1336_G k m).lineGraph.Coloring (Fin 5),
      ∀ e ∈ in1336_R false k m, simple_graph_edge_is_rich (in1336_G k m) col e := by
  refine ⟨SimpleGraph.Coloring.mk (fun e => in1336_colS k m e.1) ?_, ?_⟩
  · intro e f h
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h
    obtain ⟨hne, x, xe, xf⟩ := h
    exact in1336_KV k m hk hm e.1 f.1 e.2 f.2 (fun h => hne (Subtype.ext h)) x xe xf
  · intro e he f gg af ag hfg
    rw [in1336_mem_R] at he
    obtain ⟨u, v, hev, hb, hF⟩ := he
    rw [SimpleGraph.lineGraph_adj_iff_exists] at af ag
    obtain ⟨nf, x, xe, xf⟩ := af
    obtain ⟨ng, y, ye, yg⟩ := ag
    rw [hev] at xe ye
    exact in1336_KR k m hk hm u v hb hF f.1 gg.1 f.2 gg.2 (fun h => nf (Subtype.ext (hev.trans h)))
      (fun h => ng (Subtype.ext (hev.trans h))) (fun h => hfg (Subtype.ext h)) x y xe xf ye yg



theorem in1336_B_sub (k m : ℕ) (i : Fin k) : in1336_B k m i ⊆ in1336_R true k m := by
  intro e he
  obtain ⟨u, hu, -⟩ := (in1336_mem_B k m i e).1 he
  exact (in1336_mem_R true k m e).2 ⟨u, hu⟩

theorem in1336_B_disj (k m : ℕ) (i j : Fin k) (hij : i ≠ j) : Disjoint (in1336_B k m i) (in1336_B k m j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  obtain ⟨u, hu, bu⟩ := (in1336_mem_B k m i e).1 hi
  obtain ⟨u', hu', bu'⟩ := (in1336_mem_B k m j e).1 hj
  have := in1336_FC true k m _ _ u u' u hu hu' (in1336_isC_mem true k m _ _ hu) (in1336_isC_mem true k m _ _ hu)
  subst this
  exact hij (Fin.ext (bu.symm.trans bu'))

theorem op309_girth6_dense_disjoint_palette_obstructions :
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
  ∃ (G : SimpleGraph (Fin (16 * k + 56 * m))) (R S : Finset G.edgeSet) (B : Fin k → Finset G.edgeSet),
    G.Connected ∧
    (∀ v, (G.neighborSet v).ncard = 3) ∧
    (6 : ℕ∞) ≤ G.egirth ∧
    op309_uncolored_almost_star_forest G R ∧
    (∀ v, (R.filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ R, ¬ ∃ a b, e.1 = s(a,b) ∧
      (R.filter fun f => a ∈ f.1).card = 2 ∧
      (R.filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : G.edgeSet, (∃ f, G.lineGraph.Adj e f) → ∃ f ∈ R, G.lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ R, v ∉ e.1).card = k + 20 * m ∧
    (∀ i, B i ⊆ R) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ c : G.lineGraph.Coloring (Fin 5), ∀ i, ¬ ∀ e ∈ B i, simple_graph_edge_is_rich G c e) ∧
    op309_uncolored_almost_star_forest G S ∧
    (∀ v, (S.filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ S, ¬ ∃ a b, e.1 = s(a,b) ∧
      (S.filter fun f => a ∈ f.1).card = 2 ∧
      (S.filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : G.edgeSet, (∃ f, G.lineGraph.Adj e f) → ∃ f ∈ S, G.lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ S, v ∉ e.1).card = 4 * k + 20 * m ∧
    ∃ c : G.lineGraph.Coloring (Fin 5), ∀ e ∈ S, simple_graph_edge_is_rich G c e := by
  intro k m hk hm
  obtain ⟨f1, f2, f3, f4, f5⟩ := in1336_forest true k m hk hm
  obtain ⟨g1, g2, g3, g4, g5⟩ := in1336_forest false k m hk hm
  refine ⟨in1336_G k m, in1336_R true k m, in1336_R false k m, in1336_B k m, in1336_connected k m hk hm,
    in1336_cubic k m hk hm, in1336_girth k m hk hm, f1, f2, f3, f4, ?_, in1336_B_sub k m,
    in1336_B_disj k m, fun c i => in1336_noncol k m i c, g1, g2, g3, g4, g5, in1336_colex k m hk hm⟩
  rw [f5]; simp
