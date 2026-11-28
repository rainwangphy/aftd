import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth9ExampleGraphProperties
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op309_girth9_block_ring_graph_properties

Topic: graphs   Node: 0645e5521774

Provenance: helper lemma. OP-309 girth-nine block-ring construction (experiment 42423): helper for op309_girth9_acyclic_source_unbounded_switch_cost.

For every k at least two, the graph on 132k vertices formed by k copies of the explicit 132-vertex cubic girth-nine graph, with each copy's edge 36-39 deleted and vertex 36 of copy j joined to vertex 39 of copy j+1 (mod k), is connected, 3-regular and has girth at least 9.
-/

def in1267_P2 : ℕ := 205484735341419258661402951814228508455808514581874589481962138112812867451737961792799298863099385594545686250546821035826759915199047085163286739365484441522586705327108160882762782497571044519248943180998844938414109182130850648266757728632784960629082007333067553381448262341668822441290386653635744670175304089600
def in1267_D2 : ℕ := 15115672263052547865081502645603529893192787986583476082914058514797149339291638340091195438615242946932914277294480027249074893048849241984942905486277809018632647161974766940137519032983007710425024066089811426537403063553911618598162137963458376125398257582464391191830737387885928544189218226106395304975092744448

def in1267_par2 (v : ℕ) : ℕ := (in1267_P2 >>> (8 * v)) % 256
def in1267_dep2 (v : ℕ) : ℕ := (in1267_D2 >>> (8 * v)) % 256

theorem in1267_nb_facts : ∀ a, a < 132 → in1267_nb a 0 < 132 ∧ in1267_nb a 1 < 132 ∧
    in1267_nb a 2 < 132 ∧ in1267_nb a 0 ≠ in1267_nb a 1 ∧ in1267_nb a 0 ≠ in1267_nb a 2 ∧
    in1267_nb a 1 ≠ in1267_nb a 2 := by
  decide +kernel

theorem in1267_nb_36 : in1267_nb 36 2 = 39 ∧ in1267_nb 39 0 = 36 := by decide +kernel

theorem in1267_par2_facts : ∀ v, v < 132 → v = 0 ∨ (in1267_par2 v < 132 ∧
    (v = in1267_nb (in1267_par2 v) 0 ∨ v = in1267_nb (in1267_par2 v) 1 ∨
      v = in1267_nb (in1267_par2 v) 2) ∧
    ¬ (in1267_par2 v = 36 ∧ v = 39) ∧ ¬ (in1267_par2 v = 39 ∧ v = 36) ∧
    in1267_dep2 (in1267_par2 v) < in1267_dep2 v) := by
  decide +kernel

theorem in1267_base_iff (a b : ℕ) (ha : a < 132) (hb : b < 132) :
    ((a ≠ b ∧ a / 3 = b / 3 ∧ (a % 3 = 0 ∨ b % 3 = 0)) ∨ (a, b) ∈ in1267_outside ∨
      (b, a) ∈ in1267_outside) ↔
    (b = in1267_nb a 0 ∨ b = in1267_nb a 1 ∨ b = in1267_nb a 2) := by
  constructor
  · rintro (h | h | h)
    · exact in1267_blk_fwd _ ha _ hb h
    · exact (in1267_out_fwd _ h).2.2.1
    · exact (in1267_out_fwd _ h).2.2.2
  · intro h
    have key : ∀ i, i < 3 → b = in1267_nb a i →
        ((a ≠ b ∧ a / 3 = b / 3 ∧ (a % 3 = 0 ∨ b % 3 = 0)) ∨ (a, b) ∈ in1267_outside ∨
          (b, a) ∈ in1267_outside) := by
      intro i hi e
      have hb' := in1267_bwd _ ha i hi
      rw [← e] at hb'
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb'
      rcases hb' with (h' | h') | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    rcases h with e | e | e
    · exact key 0 (by norm_num) e
    · exact key 1 (by norm_num) e
    · exact key 2 (by norm_num) e

def in1267_mk (k j b : ℕ) (h : 132 * j + b < 132 * k) : Fin (132 * k) := ⟨132 * j + b, h⟩

theorem in1267_lt {k j b : ℕ} (hj : j < k) (hb : b < 132) : 132 * j + b < 132 * k := by omega

theorem in1267_modinj {k x y : ℕ} (hx : x < k) (hy : y < k) (h : (x + 1) % k = (y + 1) % k) :
    x = y := by
  rcases Nat.lt_or_ge (x + 1) k with h1 | h1 <;> rcases Nat.lt_or_ge (y + 1) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show y + 1 = k by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show x + 1 = k by omega, Nat.mod_self] at h; omega
  · omega

theorem in1267_outside_def : in1267_outside = [(0,34), (1,6), (1,67), (2,10), (2,91), (3,31), (4,29), (4,88), (5,23), (5,71), (7,21), (7,65), (8,30), (8,125), (9,31), (10,116), (11,13), (11,113), (12,37), (13,79), (14,16), (14,85), (15,35), (16,106), (17,18), (17,115), (19,28), (19,124), (20,22), (20,38), (22,46), (23,110), (24,32), (25,94), (25,97), (26,89), (26,104), (27,34), (28,112), (29,62), (32,35), (33,130), (36,39), (37,53), (38,88), (40,61), (40,71), (41,44), (41,116), (42,45), (43,62), (43,103), (44,73), (46,80), (47,95), (47,118), (48,51), (49,77), (49,115), (50,92), (50,98), (52,124), (52,128), (53,104), (54,57), (55,103), (55,119), (56,64), (56,113), (58,89), (58,127), (59,67), (59,76), (60,63), (61,128), (64,100), (65,85), (66,69), (68,109), (68,131), (70,80), (70,122), (72,75), (73,121), (74,119), (74,131), (76,94), (77,79), (78,81), (82,97), (82,110), (83,91), (83,127), (84,87), (86,92), (86,122), (90,93), (95,109), (96,99), (98,107), (100,130), (101,118), (101,125), (102,105), (106,121), (107,112), (108,111), (114,117), (120,123), (126,129)] := rfl

theorem in1267_ring_hA (k : ℕ) (G : SimpleGraph (Fin (132 * k)))
    (hG : ∀ u v : Fin (132 * k), G.Adj u v ↔
      let outside : List (ℕ × ℕ) := [(0,34), (1,6), (1,67), (2,10), (2,91), (3,31), (4,29), (4,88), (5,23), (5,71), (7,21), (7,65), (8,30), (8,125), (9,31), (10,116), (11,13), (11,113), (12,37), (13,79), (14,16), (14,85), (15,35), (16,106), (17,18), (17,115), (19,28), (19,124), (20,22), (20,38), (22,46), (23,110), (24,32), (25,94), (25,97), (26,89), (26,104), (27,34), (28,112), (29,62), (32,35), (33,130), (36,39), (37,53), (38,88), (40,61), (40,71), (41,44), (41,116), (42,45), (43,62), (43,103), (44,73), (46,80), (47,95), (47,118), (48,51), (49,77), (49,115), (50,92), (50,98), (52,124), (52,128), (53,104), (54,57), (55,103), (55,119), (56,64), (56,113), (58,89), (58,127), (59,67), (59,76), (60,63), (61,128), (64,100), (65,85), (66,69), (68,109), (68,131), (70,80), (70,122), (72,75), (73,121), (74,119), (74,131), (76,94), (77,79), (78,81), (82,97), (82,110), (83,91), (83,127), (84,87), (86,92), (86,122), (90,93), (95,109), (96,99), (98,107), (100,130), (101,118), (101,125), (102,105), (106,121), (107,112), (108,111), (114,117), (120,123), (126,129)]
      let base : ℕ → ℕ → Prop := fun a b =>
        (a ≠ b ∧ a / 3 = b / 3 ∧ (a % 3 = 0 ∨ b % 3 = 0)) ∨ (a, b) ∈ outside ∨ (b, a) ∈ outside
      (u.val / 132 = v.val / 132 ∧ base (u.val % 132) (v.val % 132) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k)) :
    ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k) := by
  intro u v
  rw [hG u v]
  dsimp only
  rw [← in1267_outside_def, in1267_base_iff _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]

theorem in1267_ring_hom (k : ℕ) (G : SimpleGraph (Fin (132 * k)))
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k)) :
    ∀ u v : Fin (132 * k), G.Adj u v → (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
      v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) := by
  intro u v h
  rcases (hA u v).1 h with ⟨-, h1, -⟩ | ⟨a1, b1, -⟩ | ⟨a1, b1, -⟩
  · exact h1
  · rw [a1, b1, in1267_nb_36.1]; simp
  · rw [a1, b1, in1267_nb_36.2]; simp

theorem in1267_ring_inj (k : ℕ) (G : SimpleGraph (Fin (132 * k)))
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k)) :
    ∀ v w1 w2 : Fin (132 * k), G.Adj v w1 → G.Adj v w2 →
      w1.val % 132 = w2.val % 132 → w1 = w2 := by
  have hbl : ∀ v : Fin (132 * k), v.val / 132 < k := fun v => by have := v.isLt; omega
  intro v w1 w2 h1 h2 e
  have hb : w1.val / 132 = w2.val / 132 := by
    rcases (hA v w1).1 h1 with ⟨a1, -, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ <;>
    rcases (hA v w2).1 h2 with ⟨a2, -, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ <;>
    first
      | omega
      | exact c1.trans c2.symm
      | exact in1267_modinj (hbl w1) (hbl w2) (c1.symm.trans c2)
  exact Fin.ext (by omega)

theorem op309_girth9_block_ring_graph_properties (k : ℕ) (hk : 2 ≤ k)
    (G : SimpleGraph (Fin (132 * k))) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin (132 * k), G.Adj u v ↔
      let outside : List (ℕ × ℕ) := [(0,34), (1,6), (1,67), (2,10), (2,91), (3,31), (4,29), (4,88), (5,23), (5,71), (7,21), (7,65), (8,30), (8,125), (9,31), (10,116), (11,13), (11,113), (12,37), (13,79), (14,16), (14,85), (15,35), (16,106), (17,18), (17,115), (19,28), (19,124), (20,22), (20,38), (22,46), (23,110), (24,32), (25,94), (25,97), (26,89), (26,104), (27,34), (28,112), (29,62), (32,35), (33,130), (36,39), (37,53), (38,88), (40,61), (40,71), (41,44), (41,116), (42,45), (43,62), (43,103), (44,73), (46,80), (47,95), (47,118), (48,51), (49,77), (49,115), (50,92), (50,98), (52,124), (52,128), (53,104), (54,57), (55,103), (55,119), (56,64), (56,113), (58,89), (58,127), (59,67), (59,76), (60,63), (61,128), (64,100), (65,85), (66,69), (68,109), (68,131), (70,80), (70,122), (72,75), (73,121), (74,119), (74,131), (76,94), (77,79), (78,81), (82,97), (82,110), (83,91), (83,127), (84,87), (86,92), (86,122), (90,93), (95,109), (96,99), (98,107), (100,130), (101,118), (101,125), (102,105), (106,121), (107,112), (108,111), (114,117), (120,123), (126,129)]
      let base : ℕ → ℕ → Prop := fun a b =>
        (a ≠ b ∧ a / 3 = b / 3 ∧ (a % 3 = 0 ∨ b % 3 = 0)) ∨ (a, b) ∈ outside ∨ (b, a) ∈ outside
      (u.val / 132 = v.val / 132 ∧ base (u.val % 132) (v.val % 132) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k)) :
    G.Connected ∧ (∀ v, (G.neighborSet v).ncard = 3) ∧ (9 : ℕ∞) ≤ G.egirth := by
  have hA := in1267_ring_hA k G hG
  have hloc : ∀ v : Fin (132 * k), v.val % 132 < 132 := fun v => Nat.mod_lt _ (by norm_num)
  have hbl : ∀ v : Fin (132 * k), v.val / 132 < k := fun v => by have := v.isLt; omega
  have hAmk : ∀ (u v : Fin (132 * k)) (i a j b : ℕ), u.val = 132 * i + a → v.val = 132 * j + b →
      a < 132 → b < 132 → (G.Adj u v ↔
      (i = j ∧ (b = in1267_nb a 0 ∨ b = in1267_nb a 1 ∨ b = in1267_nb a 2) ∧
        ¬ (a = 36 ∧ b = 39) ∧ ¬ (a = 39 ∧ b = 36)) ∨
      (a = 36 ∧ b = 39 ∧ j = (i + 1) % k) ∨ (a = 39 ∧ b = 36 ∧ i = (j + 1) % k)) := by
    intro u v i a j b hu hv ha hb
    rw [hA u v, hu, hv]
    have e1 : (132 * i + a) % 132 = a := by omega
    have e2 : (132 * i + a) / 132 = i := by omega
    have e3 : (132 * j + b) % 132 = b := by omega
    have e4 : (132 * j + b) / 132 = j := by omega
    rw [e1, e2, e3, e4]
  have hhom := in1267_ring_hom k G hA
  have hinj := in1267_ring_inj k G hA
  refine ⟨?_, ?_, ?_⟩
  · -- connected
    have hk0 : 0 < k := by omega
    have hin : ∀ j (hj : j < k) n b (hb : b < 132), in1267_dep2 b ≤ n →
        G.Reachable (in1267_mk k j 0 (in1267_lt hj (by norm_num))) (in1267_mk k j b (in1267_lt hj hb)) := by
      intro j hj n
      induction n with
      | zero =>
        intro b hb hd
        rcases in1267_par2_facts b hb with h | ⟨_, _, _, _, hlt⟩
        · subst h; rfl
        · omega
      | succ n ih =>
        intro b hb hd
        rcases in1267_par2_facts b hb with h | ⟨hp, hadj, hx1, hx2, hlt⟩
        · subst h; rfl
        · refine (ih _ hp (by omega)).trans (SimpleGraph.Adj.reachable ?_)
          rw [hAmk _ _ j _ j b rfl rfl hp hb]
          exact Or.inl ⟨rfl, hadj, hx1, hx2⟩
    have hblk : ∀ j (hj : j < k), G.Reachable (in1267_mk k 0 0 (in1267_lt hk0 (by norm_num)))
        (in1267_mk k j 0 (in1267_lt hj (by norm_num))) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hj' : j < k := by omega
        refine ((ih hj').trans (hin j hj' _ 36 (by norm_num) le_rfl)).trans ?_
        refine (SimpleGraph.Adj.reachable ?_).trans (hin (j+1) hj _ 39 (by norm_num) le_rfl).symm
        rw [hAmk _ _ j 36 (j+1) 39 rfl rfl (by norm_num) (by norm_num)]
        exact Or.inr (Or.inl ⟨rfl, rfl, (Nat.mod_eq_of_lt hj).symm⟩)
    have hall : ∀ v : Fin (132 * k), G.Reachable (in1267_mk k 0 0 (in1267_lt hk0 (by norm_num))) v := by
      intro v
      have ev : v = in1267_mk k (v.val / 132) (v.val % 132) (in1267_lt (hbl v) (hloc v)) :=
        Fin.ext (by simp only [in1267_mk]; omega)
      rw [ev]
      exact (hblk _ (hbl v)).trans (hin _ (hbl v) _ _ (hloc v) le_rfl)
    haveI : Nonempty (Fin (132 * k)) := ⟨in1267_mk k 0 0 (in1267_lt hk0 (by norm_num))⟩
    exact ⟨fun u v => (hall u).symm.trans (hall v)⟩
  · intro v
    have hinjOn : Set.InjOn (fun w : Fin (132 * k) => w.val % 132) (G.neighborSet v) :=
      fun w1 h1 w2 h2 e => hinj v w1 w2 h1 h2 e
    rw [← Set.ncard_image_of_injOn hinjOn]
    obtain ⟨n0, n1, n2, h01, h02, h12⟩ := in1267_nb_facts _ (hloc v)
    have hsurj : ∀ x, (x = in1267_nb (v.val % 132) 0 ∨ x = in1267_nb (v.val % 132) 1 ∨
        x = in1267_nb (v.val % 132) 2) → ∃ w, G.Adj v w ∧ w.val % 132 = x := by
      intro x hx
      have hx132 : x < 132 := by rcases hx with e | e | e <;> rw [e] <;> assumption
      have hvv : v.val = 132 * (v.val / 132) + v.val % 132 := by omega
      by_cases s1 : v.val % 132 = 36 ∧ x = 39
      · have hm : (v.val / 132 + 1) % k < k := Nat.mod_lt _ (by omega)
        refine ⟨in1267_mk k _ x (in1267_lt hm hx132), ?_, by simp only [in1267_mk]; omega⟩
        rw [hAmk _ _ _ _ _ _ hvv rfl (hloc v) hx132]
        exact Or.inr (Or.inl ⟨s1.1, s1.2, rfl⟩)
      by_cases s2 : v.val % 132 = 39 ∧ x = 36
      · by_cases hj0 : v.val / 132 = 0
        · have hm : k - 1 < k := by omega
          refine ⟨in1267_mk k _ x (in1267_lt hm hx132), ?_, by simp only [in1267_mk]; omega⟩
          rw [hAmk _ _ _ _ _ _ hvv rfl (hloc v) hx132]
          refine Or.inr (Or.inr ⟨s2.1, s2.2, ?_⟩)
          rw [show k - 1 + 1 = k by omega, Nat.mod_self, hj0]
        · have hm : v.val / 132 - 1 < k := by have := hbl v; omega
          refine ⟨in1267_mk k _ x (in1267_lt hm hx132), ?_, by simp only [in1267_mk]; omega⟩
          rw [hAmk _ _ _ _ _ _ hvv rfl (hloc v) hx132]
          refine Or.inr (Or.inr ⟨s2.1, s2.2, ?_⟩)
          rw [show v.val / 132 - 1 + 1 = v.val / 132 by omega, Nat.mod_eq_of_lt (hbl v)]
      · refine ⟨in1267_mk k (v.val / 132) x (in1267_lt (hbl v) hx132), ?_, by simp only [in1267_mk]; omega⟩
        rw [hAmk _ _ _ _ _ _ hvv rfl (hloc v) hx132]
        exact Or.inl ⟨rfl, hx, s1, s2⟩
    have himg : (fun w : Fin (132 * k) => w.val % 132) '' G.neighborSet v =
        {in1267_nb (v.val % 132) 0, in1267_nb (v.val % 132) 1, in1267_nb (v.val % 132) 2} := by
      ext x
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hhom v w hw
      · intro hx
        exact hsurj x hx
    rw [himg]
    exact Set.ncard_eq_three.mpr ⟨_, _, _, h01, h02, h12, rfl⟩
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    have hl := hw.three_le_length
    by_contra hb
    have hlt : w.length < 9 := by
      by_contra h
      exact hb (by exact_mod_cast (not_lt.mp h))
    have hne : ∀ i j, i < w.length → j < w.length → i ≠ j → w.getVert i ≠ w.getVert j := by
      intro i j hi hj hij he
      apply hij
      apply hw.getVert_injOn' _ _ he <;> simp only [Set.mem_ofPred_eq] <;> omega
    have hadj : ∀ j, j ≤ w.length - 1 →
        ((w.getVert (j+1)).val % 132 = in1267_nb ((w.getVert j).val % 132) 0 ∨
         (w.getVert (j+1)).val % 132 = in1267_nb ((w.getVert j).val % 132) 1 ∨
         (w.getVert (j+1)).val % 132 = in1267_nb ((w.getVert j).val % 132) 2) :=
      fun j hj => hhom _ _ (w.adj_getVert_succ (by omega))
    have hNB : ∀ j, j < w.length - 1 →
        (w.getVert (j+2)).val % 132 ≠ (w.getVert j).val % 132 := by
      intro j hj h
      have h1 : G.Adj (w.getVert (j+1)) (w.getVert (j+1+1)) := w.adj_getVert_succ (by omega)
      have h2 : G.Adj (w.getVert (j+1)) (w.getVert j) := (w.adj_getVert_succ (by omega)).symm
      have heq := hinj _ _ _ h1 h2 h
      by_cases hj2 : j + 2 < w.length
      · exact hne (j+2) j hj2 (by omega) (by omega) heq
      · have e2 : j + 1 + 1 = w.length := by omega
        rw [e2, w.getVert_length] at heq
        have h0 : w.getVert 0 = a := w.getVert_zero
        exact hne 0 j (by omega) (by omega) (by omega) (by rw [h0]; exact heq)
    have hsound := in1267_chk_sound (w.length - 1) ((w.getVert 0).val % 132)
      (fun j => (w.getVert j).val % 132) hadj hNB
    have hfin : (w.getVert (w.length - 1 + 1)).val % 132 = (w.getVert 0).val % 132 := by
      rw [show w.length - 1 + 1 = w.length by omega, w.getVert_length, w.getVert_zero]
    apply hsound _ hfin
    have hm : w.length - 1 = (w.length - 3) + 2 := by omega
    have hs := hloc (w.getVert 0)
    rcases hadj 0 (by omega) with e | e | e <;> simp only [zero_add] at e <;> rw [e, hm]
    · exact in1267_chk_all _ hs 0 (by norm_num) _ (by omega)
    · exact in1267_chk_all _ hs 1 (by norm_num) _ (by omega)
    · exact in1267_chk_all _ hs 2 (by norm_num) _ (by omega)
