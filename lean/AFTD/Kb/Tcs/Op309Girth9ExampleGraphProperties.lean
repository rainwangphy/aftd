import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C

/-!
# op309_girth9_example_graph_properties

Topic: graphs   Node: e5547280dc14

Provenance: helper lemma. step towards op309_girth9_source_forest_clique5_nonfive_example

The explicit 132-vertex simple graph G is connected, 3-regular, and has girth at least 9.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def in1267_T : ℕ := 232461799712729640564247525039372089448511452463720353006968436875474950818961627868403140802696897099897398420613762977527502534856378705635771086210928057381375841654016340620650142858585019362779163706488108306280834985734352043403375023108962086313558544593032843925611577009146968340910210575595172658636834571228392593063831280715551915275454322682961780041914811759575052651987446941201523134618712971479739562479010431688751898350027229999713299021152081737288024534727571001265920400799119000369425099569042120691168648908019186079253105558857887165369446132808382963222528901770633253439847772721596431084662850100310488971709051692851206456240939509705494106053742120022411842848053147562211379511077598587200705683642685725139401081453137825238945465401857862163994574446221073293364351200818569778423340837186078123287739977647565643279987929177583382809435777317431051903267519277583232967985093219352922878410800000680071423059294010081793
def in1267_P : ℕ := 205484735341419258661402951814228508455808514581874589481962138112812867451737961792799298863099385594545686250546821035826759915199047085163286739365484441522586705327108160882762782497571044519248943180998844938414109182130850648764080965042571602784464255479888393481904413139016539881754363546795241682708679622656
def in1267_D : ℕ := 15115672263052547865081502645603529893192787986583476082914058514797149339291638340091195438615242946932914277294480027249074893048849241984942905486277809018632647161974766940137519032983007710425024066089811426537403063553911618100838901553671733970016009435643551091374586590538211103725241332946898292441717211392

def in1267_nb (u i : ℕ) : ℕ := (in1267_T >>> (8 * (3 * u + i))) % 256
def in1267_par (v : ℕ) : ℕ := (in1267_P >>> (8 * v)) % 256
def in1267_dep (v : ℕ) : ℕ := (in1267_D >>> (8 * v)) % 256

def in1267_chk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, _, c => c != s
  | n+1, s, p, c =>
      (in1267_nb c 0 == p || in1267_chk n s c (in1267_nb c 0)) &&
      (in1267_nb c 1 == p || in1267_chk n s c (in1267_nb c 1)) &&
      (in1267_nb c 2 == p || in1267_chk n s c (in1267_nb c 2))

theorem in1267_chk_sound (n : ℕ) : ∀ (s : ℕ) (y : ℕ → ℕ),
    (∀ j, j ≤ n → (y (j+1) = in1267_nb (y j) 0 ∨ y (j+1) = in1267_nb (y j) 1 ∨
      y (j+1) = in1267_nb (y j) 2)) →
    (∀ j, j < n → y (j+2) ≠ y j) →
    in1267_chk n s (y 0) (y 1) = true → y (n+1) ≠ s := by
  induction n with
  | zero =>
    intro s y _ _ h
    simpa [in1267_chk] using h
  | succ n ih =>
    intro s y hadj hnb h
    have key : in1267_chk n s (y 1) (y 2) = true := by
      have h2 := hadj 1 (by omega)
      have hne := hnb 0 (by omega)
      simp only [in1267_chk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h0, h1⟩, h2'⟩ := h
      rcases h2 with e | e | e <;> rw [e] at hne ⊢
      · exact h0.resolve_left hne
      · exact h1.resolve_left hne
      · exact h2'.resolve_left hne
    have := ih s (fun j => y (j+1)) (fun j hj => hadj (j+1) (by omega))
      (fun j hj => hnb (j+1) (by omega)) key
    simpa using this

theorem in1267_chk_all : ∀ s, s < 132 → ∀ i, i < 3 → ∀ m, m < 6 →
    in1267_chk (m+2) s s (in1267_nb s i) = true := by
  decide +kernel

def in1267_outside : List (ℕ × ℕ) := [(0,34), (1,6), (1,67), (2,10), (2,91), (3,31), (4,29), (4,88), (5,23), (5,71), (7,21), (7,65), (8,30), (8,125), (9,31), (10,116), (11,13), (11,113), (12,37), (13,79), (14,16), (14,85), (15,35), (16,106), (17,18), (17,115), (19,28), (19,124), (20,22), (20,38), (22,46), (23,110), (24,32), (25,94), (25,97), (26,89), (26,104), (27,34), (28,112), (29,62), (32,35), (33,130), (36,39), (37,53), (38,88), (40,61), (40,71), (41,44), (41,116), (42,45), (43,62), (43,103), (44,73), (46,80), (47,95), (47,118), (48,51), (49,77), (49,115), (50,92), (50,98), (52,124), (52,128), (53,104), (54,57), (55,103), (55,119), (56,64), (56,113), (58,89), (58,127), (59,67), (59,76), (60,63), (61,128), (64,100), (65,85), (66,69), (68,109), (68,131), (70,80), (70,122), (72,75), (73,121), (74,119), (74,131), (76,94), (77,79), (78,81), (82,97), (82,110), (83,91), (83,127), (84,87), (86,92), (86,122), (90,93), (95,109), (96,99), (98,107), (100,130), (101,118), (101,125), (102,105), (106,121), (107,112), (108,111), (114,117), (120,123), (126,129)]

theorem in1267_out_fwd : ∀ p ∈ in1267_outside, p.1 < 132 ∧ p.2 < 132 ∧
    (p.2 = in1267_nb p.1 0 ∨ p.2 = in1267_nb p.1 1 ∨ p.2 = in1267_nb p.1 2) ∧
    (p.1 = in1267_nb p.2 0 ∨ p.1 = in1267_nb p.2 1 ∨ p.1 = in1267_nb p.2 2) := by
  decide +kernel

theorem in1267_blk_fwd : ∀ u, u < 132 → ∀ v, v < 132 →
    (u ≠ v ∧ u / 3 = v / 3 ∧ (u % 3 = 0 ∨ v % 3 = 0)) →
    (v = in1267_nb u 0 ∨ v = in1267_nb u 1 ∨ v = in1267_nb u 2) := by
  decide +kernel

theorem in1267_bwd : ∀ u, u < 132 → ∀ i, i < 3 →
    (decide (u ≠ in1267_nb u i ∧ u / 3 = in1267_nb u i / 3 ∧ (u % 3 = 0 ∨ in1267_nb u i % 3 = 0)) ||
    in1267_outside.contains (u, in1267_nb u i) || in1267_outside.contains (in1267_nb u i, u)) = true := by
  decide +kernel

theorem in1267_adj_check (u v : Fin 132) :
      (let outside : List (ℕ × ℕ) := [(0,34), (1,6), (1,67), (2,10), (2,91), (3,31), (4,29), (4,88), (5,23), (5,71), (7,21), (7,65), (8,30), (8,125), (9,31), (10,116), (11,13), (11,113), (12,37), (13,79), (14,16), (14,85), (15,35), (16,106), (17,18), (17,115), (19,28), (19,124), (20,22), (20,38), (22,46), (23,110), (24,32), (25,94), (25,97), (26,89), (26,104), (27,34), (28,112), (29,62), (32,35), (33,130), (36,39), (37,53), (38,88), (40,61), (40,71), (41,44), (41,116), (42,45), (43,62), (43,103), (44,73), (46,80), (47,95), (47,118), (48,51), (49,77), (49,115), (50,92), (50,98), (52,124), (52,128), (53,104), (54,57), (55,103), (55,119), (56,64), (56,113), (58,89), (58,127), (59,67), (59,76), (60,63), (61,128), (64,100), (65,85), (66,69), (68,109), (68,131), (70,80), (70,122), (72,75), (73,121), (74,119), (74,131), (76,94), (77,79), (78,81), (82,97), (82,110), (83,91), (83,127), (84,87), (86,92), (86,122), (90,93), (95,109), (96,99), (98,107), (100,130), (101,118), (101,125), (102,105), (106,121), (107,112), (108,111), (114,117), (120,123), (126,129)]
      (u ≠ v ∧ u.val / 3 = v.val / 3 ∧ (u.val % 3 = 0 ∨ v.val % 3 = 0)) ∨
      (u.val,v.val) ∈ outside ∨ (v.val,u.val) ∈ outside) ↔
      (v.val = in1267_nb u.val 0 ∨ v.val = in1267_nb u.val 1 ∨ v.val = in1267_nb u.val 2) := by
  show ((u ≠ v ∧ u.val / 3 = v.val / 3 ∧ (u.val % 3 = 0 ∨ v.val % 3 = 0)) ∨
      (u.val,v.val) ∈ in1267_outside ∨ (v.val,u.val) ∈ in1267_outside) ↔ _
  constructor
  · rintro (h | h | h)
    · exact in1267_blk_fwd _ u.isLt _ v.isLt ⟨fun e => h.1 (Fin.ext e), h.2⟩
    · exact (in1267_out_fwd _ h).2.2.1
    · exact (in1267_out_fwd _ h).2.2.2
  · intro h
    have key : ∀ i, i < 3 → v.val = in1267_nb u.val i →
        ((u ≠ v ∧ u.val / 3 = v.val / 3 ∧ (u.val % 3 = 0 ∨ v.val % 3 = 0)) ∨
        (u.val,v.val) ∈ in1267_outside ∨ (v.val,u.val) ∈ in1267_outside) := by
      intro i hi e
      have hb := in1267_bwd _ u.isLt i hi
      rw [← e] at hb
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
      rcases hb with (h' | h') | h'
      · exact Or.inl ⟨fun e' => h'.1 (congrArg Fin.val e'), h'.2⟩
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    rcases h with e | e | e
    · exact key 0 (by norm_num) e
    · exact key 1 (by norm_num) e
    · exact key 2 (by norm_num) e

/-- The explicit 132-vertex simple graph G is connected, 3-regular, and has girth at least 9. -/
theorem op309_girth9_example_graph_properties
    (G : SimpleGraph (Fin 132)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin 132, G.Adj u v ↔
      let outside : List (ℕ × ℕ) := [(0,34), (1,6), (1,67), (2,10), (2,91), (3,31), (4,29), (4,88), (5,23), (5,71), (7,21), (7,65), (8,30), (8,125), (9,31), (10,116), (11,13), (11,113), (12,37), (13,79), (14,16), (14,85), (15,35), (16,106), (17,18), (17,115), (19,28), (19,124), (20,22), (20,38), (22,46), (23,110), (24,32), (25,94), (25,97), (26,89), (26,104), (27,34), (28,112), (29,62), (32,35), (33,130), (36,39), (37,53), (38,88), (40,61), (40,71), (41,44), (41,116), (42,45), (43,62), (43,103), (44,73), (46,80), (47,95), (47,118), (48,51), (49,77), (49,115), (50,92), (50,98), (52,124), (52,128), (53,104), (54,57), (55,103), (55,119), (56,64), (56,113), (58,89), (58,127), (59,67), (59,76), (60,63), (61,128), (64,100), (65,85), (66,69), (68,109), (68,131), (70,80), (70,122), (72,75), (73,121), (74,119), (74,131), (76,94), (77,79), (78,81), (82,97), (82,110), (83,91), (83,127), (84,87), (86,92), (86,122), (90,93), (95,109), (96,99), (98,107), (100,130), (101,118), (101,125), (102,105), (106,121), (107,112), (108,111), (114,117), (120,123), (126,129)]
      (u ≠ v ∧ u.val / 3 = v.val / 3 ∧ (u.val % 3 = 0 ∨ v.val % 3 = 0)) ∨
      (u.val,v.val) ∈ outside ∨ (v.val,u.val) ∈ outside) :
    G.Connected ∧ (∀ v, (G.neighborSet v).ncard = 3) ∧ (9 : ℕ∞) ≤ G.egirth := by
  have hnb : ∀ u v : Fin 132, G.Adj u v ↔ (v.val = in1267_nb u.val 0 ∨
      v.val = in1267_nb u.val 1 ∨ v.val = in1267_nb u.val 2) :=
    fun u v => (hG u v).trans (in1267_adj_check u v)
  refine ⟨?_, ?_, ?_⟩
  · have hpar : ∀ v : Fin 132, v.val = 0 ∨ (in1267_par v.val < 132 ∧
        (v.val = in1267_nb (in1267_par v.val) 0 ∨ v.val = in1267_nb (in1267_par v.val) 1 ∨
          v.val = in1267_nb (in1267_par v.val) 2) ∧
        in1267_dep (in1267_par v.val) < in1267_dep v.val) := by decide +kernel
    have hr : ∀ n, ∀ v : Fin 132, in1267_dep v.val ≤ n → G.Reachable 0 v := by
      intro n
      induction n with
      | zero =>
        intro v hv
        rcases hpar v with h | ⟨_, _, hlt⟩
        · have : v = 0 := Fin.ext h
          subst this; rfl
        · omega
      | succ n ih =>
        intro v hv
        rcases hpar v with h | ⟨hp, hadj, hlt⟩
        · have : v = 0 := Fin.ext h
          subst this; rfl
        · exact (ih ⟨_, hp⟩ (by simp only; omega)).trans ((hnb ⟨_, hp⟩ v).2 hadj).reachable
    exact ⟨fun u v => (hr _ u le_rfl).symm.trans (hr _ v le_rfl)⟩
  · intro v
    have e : G.neighborSet v = {w | w.val = in1267_nb v.val 0 ∨ w.val = in1267_nb v.val 1 ∨
        w.val = in1267_nb v.val 2} := Set.ext fun w => hnb v w
    rw [e, Set.ncard_eq_toFinset_card']
    simp only [Set.toFinset_ofPred]
    clear e
    revert v
    decide +kernel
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
        ((w.getVert (j+1)).val = in1267_nb (w.getVert j).val 0 ∨
         (w.getVert (j+1)).val = in1267_nb (w.getVert j).val 1 ∨
         (w.getVert (j+1)).val = in1267_nb (w.getVert j).val 2) :=
      fun j hj => (hnb _ _).1 (w.adj_getVert_succ (by omega))
    have hNB : ∀ j, j < w.length - 1 → (w.getVert (j+2)).val ≠ (w.getVert j).val := by
      intro j hj h
      by_cases hj2 : j + 2 < w.length
      · exact hne (j+2) j hj2 (by omega) (by omega) (Fin.ext h)
      · have e2 : j + 2 = w.length := by omega
        rw [e2, w.getVert_length] at h
        have h0 : w.getVert 0 = a := w.getVert_zero
        exact hne 0 j (by omega) (by omega) (by omega) (Fin.ext (by rw [h0]; exact h))
    have hsound := in1267_chk_sound (w.length - 1) (w.getVert 0).val (fun j => (w.getVert j).val)
      hadj hNB
    have hfin : (w.getVert (w.length - 1 + 1)).val = (w.getVert 0).val := by
      rw [show w.length - 1 + 1 = w.length by omega, w.getVert_length, w.getVert_zero]
    apply hsound _ hfin
    have hm : w.length - 1 = (w.length - 3) + 2 := by omega
    have hs := (w.getVert 0).isLt
    rcases hadj 0 (by omega) with e | e | e <;> simp only [zero_add] at e <;> rw [e, hm]
    · exact in1267_chk_all _ hs 0 (by norm_num) _ (by omega)
    · exact in1267_chk_all _ hs 1 (by norm_num) _ (by omega)
    · exact in1267_chk_all _ hs 2 (by norm_num) _ (by omega)
