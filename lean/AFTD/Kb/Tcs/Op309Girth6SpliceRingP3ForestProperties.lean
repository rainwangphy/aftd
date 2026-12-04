import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth6SpliceRingGraphProperties
import AFTD.Kb.Tcs.Op309UncoloredAlmostStarForest

/-!
# op309_girth6_splice_ring_p3_forest_properties

Topic: graphs   Node: 3a3195ed9266

Provenance: helper lemma. OP-309 girth-six near-extremal splice family (experiments 41726, 45455): helper for op309_girth6_near_extremal_bad_p3_forest.

For every m at least one and each of the two helper P3 forests in1335_R t m of the splice graph in1335_G m (t = true: the bad forest, t = false: the selected-rich one): it is an uncoloured almost-star forest, every vertex meets at most two of its edges, no edge has both ends of forest degree two, every edge of the graph is adjacent to a forest edge, and the number of vertices it misses is 1+20m for t = true and 4+20m for t = false.
-/

set_option maxRecDepth 100000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

def in1335_FL (t : Bool) : List (ℕ × ℕ) := (if t then [(2, 8), (2, 12), (7, 11), (7, 14), (9, 0), (9, 3), (10, 5), (10, 6), (13, 1), (13, 4)] else [(0, 8), (0, 9), (3, 11), (3, 12), (6, 10), (6, 13), (7, 14), (7, 15)]) ++ [(17, 16), (17, 18), (20, 19), (20, 21), (23, 22), (23, 24), (26, 25), (26, 27), (29, 28), (29, 30), (32, 31), (32, 33), (35, 34), (35, 36), (38, 37), (38, 39), (41, 40), (41, 42), (44, 43), (44, 45), (47, 46), (47, 48), (50, 49), (50, 51)]

theorem in1335_tF1 : ∀ t : Bool, ∀ p ∈ in1335_FL t, p.1 < 72 ∧ p.2 < 72 ∧ (p.1 < 16 ↔ p.2 < 16) ∧
    in1335_I p.1 p.2 = true := by decide +kernel
theorem in1335_tF2 : ∀ t : Bool, ∀ p ∈ in1335_FL t, ∀ q ∈ in1335_FL t,
    q.2 ≠ p.1 ∧ (q.2 = p.2 → q.1 = p.1) := by decide +kernel
theorem in1335_tF3 : ∀ t : Bool, ∀ p ∈ in1335_FL t, ∀ q ∈ in1335_FL t, p.1 = q.1 →
    ∀ r ∈ in1335_FL t, q.1 = r.1 → p.2 = q.2 ∨ p.2 = r.2 ∨ q.2 = r.2 := by decide +kernel
theorem in1335_tF4 : ∀ t : Bool, ∀ p ∈ in1335_FL t,
    ∃ c, c < 72 ∧ (p.1, c) ∈ in1335_FL t ∧ c ≠ p.2 := by decide +kernel
theorem in1335_tF5n : ∀ t : Bool, ∀ a, a < 72 → ∀ b ∈ in1335_NH a,
    ∃ p ∈ in1335_FL t, (p.1 = a ∧ p.2 ≠ b) ∨ (p.2 = a ∧ p.1 ≠ b) ∨ (p.1 = b ∧ p.2 ≠ a) ∨
      (p.2 = b ∧ p.1 ≠ a) := by decide +kernel
theorem in1335_tF5 (t : Bool) (a : ℕ) (ha : a < 72) (b : ℕ) (hb : b ∈ in1335_NH a) :
    ∃ c, c < 72 ∧ ((((a, c) ∈ in1335_FL t ∨ (c, a) ∈ in1335_FL t) ∧ c ≠ b) ∨
      (((b, c) ∈ in1335_FL t ∨ (c, b) ∈ in1335_FL t) ∧ c ≠ a)) := by
  obtain ⟨⟨p1, p2⟩, hp, h⟩ := in1335_tF5n t a ha b hb
  have q := in1335_tF1 t _ hp
  dsimp only at h q
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨p2, q.2.1, Or.inl ⟨Or.inl hp, h⟩⟩
  · exact ⟨p1, q.1, Or.inl ⟨Or.inr hp, h⟩⟩
  · exact ⟨p2, q.2.1, Or.inr ⟨Or.inl hp, h⟩⟩
  · exact ⟨p1, q.1, Or.inr ⟨Or.inr hp, h⟩⟩

def in1335_isC (t : Bool) (m : ℕ) (e : Sym2 (Fin (16 + 56 * m))) (u : Fin (16 + 56 * m)) : Prop :=
  ∃ v : Fin (16 + 56 * m), e = s(u, v) ∧ in1335_blk u.val = in1335_blk v.val ∧
    (in1335_lab u.val, in1335_lab v.val) ∈ in1335_FL t
def in1335_Rp (t : Bool) (m : ℕ) (e : Sym2 (Fin (16 + 56 * m))) : Prop :=
  ∃ u, in1335_isC t m e u
noncomputable def in1335_R (t : Bool) (m : ℕ) : Finset (in1335_G m).edgeSet :=
  (Set.toFinite {e : (in1335_G m).edgeSet | in1335_Rp t m e.1}).toFinset

theorem in1335_mem_R (t : Bool) (m : ℕ) (e : (in1335_G m).edgeSet) :
    e ∈ in1335_R t m ↔ in1335_Rp t m e.1 := by
  simp [in1335_R]

theorem in1335_isC_mem (t : Bool) (m : ℕ) (e : Sym2 (Fin (16 + 56 * m))) (u : Fin (16 + 56 * m))
    (h : in1335_isC t m e u) : u ∈ e := by
  obtain ⟨v, rfl, -⟩ := h
  exact Sym2.mem_mk_left _ _

theorem in1335_FC (t : Bool) (m : ℕ) (e f : Sym2 (Fin (16 + 56 * m)))
    (u u' x : Fin (16 + 56 * m)) (h : in1335_isC t m e u) (h' : in1335_isC t m f u')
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
    exact Fin.ext (in1335_uniq _ _ (hb.trans hb'.symm) (t2'.2 rfl))

theorem in1335_L3 (t : Bool) (m : ℕ) (a b c : Sym2 (Fin (16 + 56 * m))) (x : Fin (16 + 56 * m))
    (ha : in1335_Rp t m a) (hb : in1335_Rp t m b) (hc : in1335_Rp t m c)
    (xa : x ∈ a) (xb : x ∈ b) (xc : x ∈ c) : a = b ∨ a = c ∨ b = c := by
  obtain ⟨u0, h0⟩ := ha
  obtain ⟨u1, h1⟩ := hb
  obtain ⟨u2, h2⟩ := hc
  have e1 : u0 = u1 := in1335_FC t m _ _ _ _ x h0 h1 xa xb
  have e2 : u0 = u2 := in1335_FC t m _ _ _ _ x h0 h2 xa xc
  subst e1; subst e2
  obtain ⟨v0, rfl, b0, F0⟩ := h0
  obtain ⟨v1, rfl, b1, F1⟩ := h1
  obtain ⟨v2, rfl, b2, F2⟩ := h2
  rcases in1335_tF3 t _ F0 _ F1 rfl _ F2 rfl with e | e | e
  · left; rw [show v0 = v1 from Fin.ext (in1335_uniq _ _ (b0.symm.trans b1) e)]
  · right; left; rw [show v0 = v2 from Fin.ext (in1335_uniq _ _ (b0.symm.trans b2) e)]
  · right; right; rw [show v1 = v2 from Fin.ext (in1335_uniq _ _ (b1.symm.trans b2) e)]

theorem in1335_L2 (t : Bool) (m : ℕ) (u v : Fin (16 + 56 * m)) (f : Sym2 (Fin (16 + 56 * m)))
    (hb : in1335_blk u.val = in1335_blk v.val)
    (hF : (in1335_lab u.val, in1335_lab v.val) ∈ in1335_FL t)
    (hf : in1335_Rp t m f) (hv : v ∈ f) : f = s(u, v) := by
  obtain ⟨u', h'⟩ := hf
  have hu : u = u' := in1335_FC t m s(u, v) f u u' v ⟨v, rfl, hb, hF⟩ h' (Sym2.mem_mk_right _ _) hv
  subst hu
  obtain ⟨v', rfl, hb', hF'⟩ := h'
  rw [Sym2.mem_iff] at hv
  have t2 := (in1335_tF2 t _ hF _ hF).1
  dsimp only at t2
  rcases hv with h | h
  · exact absurd (by rw [h]) t2
  · rw [h]

theorem in1335_FA (t : Bool) (m : ℕ) (u v : Fin (16 + 56 * m))
    (hb : in1335_blk u.val = in1335_blk v.val)
    (hF : (in1335_lab u.val, in1335_lab v.val) ∈ in1335_FL t) : (in1335_G m).Adj u v :=
  Or.inl ⟨hb, (in1335_tF1 t _ hF).2.2.2⟩

theorem in1335_EX (t : Bool) (m : ℕ) (x : Fin (16 + 56 * m)) (c : ℕ)
    (hc : (in1335_lab x.val, c) ∈ in1335_FL t ∨ (c, in1335_lab x.val) ∈ in1335_FL t) :
    ∃ w : Fin (16 + 56 * m), in1335_lab w.val = c ∧ ∃ f ∈ in1335_R t m, f.1 = s(x, w) := by
  have cx := in1335_cons x.val
  have bx := in1335_blk_le m _ x.isLt
  rcases hc with h | h
  · have p := in1335_tF1 t _ h
    dsimp only at p
    obtain ⟨w, hw1, hw2⟩ := in1335_ex m (in1335_blk x.val) c bx p.2.1 (by omega)
    have hF : (in1335_lab x.val, in1335_lab w.val) ∈ in1335_FL t := by rw [hw2]; exact h
    exact ⟨w, hw2, ⟨s(x, w), (SimpleGraph.mem_edgeSet _).2 (in1335_FA t m x w hw1.symm hF)⟩,
      (in1335_mem_R t m _).2 ⟨x, w, rfl, hw1.symm, hF⟩, rfl⟩
  · have p := in1335_tF1 t _ h
    dsimp only at p
    obtain ⟨w, hw1, hw2⟩ := in1335_ex m (in1335_blk x.val) c bx p.1 (by omega)
    have hF : (in1335_lab w.val, in1335_lab x.val) ∈ in1335_FL t := by rw [hw2]; exact h
    exact ⟨w, hw2, ⟨s(x, w), (SimpleGraph.mem_edgeSet _).2 (in1335_FA t m w x hw1 hF).symm⟩,
      (in1335_mem_R t m _).2 ⟨w, x, Sym2.eq_swap, hw1, hF⟩, rfl⟩

def in1335_Cov (t : Bool) (l : ℕ) : Prop :=
  ∃ p ∈ in1335_FL t, p.1 = l ∨ p.2 = l

instance in1335_CovDec (t : Bool) : DecidablePred (in1335_Cov t) := fun l => by
  unfold in1335_Cov; infer_instance

theorem in1335_tF6 : ∀ t : Bool,
    ((Finset.range 16).filter (fun j => ¬ in1335_Cov t j)).card = (if t then 1 else 4) ∧
    ((Finset.range 56).filter (fun j => ¬ in1335_Cov t (16 + j))).card = 20 := by
  decide +kernel

theorem in1335_cnt_range (t : Bool) (m : ℕ) :
    ((Finset.range (16 + 56 * m)).filter (fun x => ¬ in1335_Cov t (in1335_lab x))).card =
      (if t then 1 else 4) + 20 * m := by
  induction m with
  | zero =>
    have : (Finset.range (16 + 56 * 0)).filter (fun x => ¬ in1335_Cov t (in1335_lab x)) =
        (Finset.range 16).filter (fun j => ¬ in1335_Cov t j) := by
      apply Finset.filter_congr
      intro x hx
      rw [Finset.mem_range] at hx
      rw [show in1335_lab x = x by unfold in1335_lab; rw [if_pos (by omega)]]
    rw [this, (in1335_tF6 t).1]; rfl
  | succ m ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [show 16 + 56 * (m + 1) = (16 + 56 * m) + 56 by ring, Finset.sum_range_add, ih]
    have : ∀ x ∈ Finset.range 56, (if ¬ in1335_Cov t (in1335_lab (16 + 56 * m + x)) then 1 else 0) =
        (if ¬ in1335_Cov t (16 + x) then 1 else 0) := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [show in1335_lab (16 + 56 * m + x) = 16 + x by
        unfold in1335_lab; rw [if_neg (by omega)]; omega]
    rw [Finset.sum_congr rfl this, ← Finset.card_filter, (in1335_tF6 t).2]
    ring

theorem in1335_cnt (t : Bool) (m : ℕ) :
    (Finset.univ.filter (fun v : Fin (16 + 56 * m) => ¬ in1335_Cov t (in1335_lab v.val))).card =
      (if t then 1 else 4) + 20 * m := by
  rw [← in1335_cnt_range t m, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.isLt, hv⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

theorem in1335_unc_iff (t : Bool) (m : ℕ) (v : Fin (16 + 56 * m)) :
    (∀ e ∈ in1335_R t m, v ∉ e.1) ↔ ¬ in1335_Cov t (in1335_lab v.val) := by
  constructor
  · rintro h ⟨⟨p1, p2⟩, hp, hcc⟩
    dsimp only at hcc
    rcases hcc with rfl | rfl
    · obtain ⟨w, -, f, hf, hfe⟩ := in1335_EX t m v p2 (Or.inl hp)
      exact h f hf (by rw [hfe]; exact Sym2.mem_mk_left _ _)
    · obtain ⟨w, -, f, hf, hfe⟩ := in1335_EX t m v p1 (Or.inr hp)
      exact h f hf (by rw [hfe]; exact Sym2.mem_mk_left _ _)
  · intro h e he hv
    apply h
    rw [in1335_mem_R] at he
    obtain ⟨u, w, hew, hb, hF⟩ := he
    rw [hew, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨_, hF, Or.inl rfl⟩
    · exact ⟨_, hF, Or.inr rfl⟩

theorem op309_girth6_splice_ring_p3_forest_properties (t : Bool) (m : ℕ) (hm : 1 ≤ m) :
    op309_uncolored_almost_star_forest (in1335_G m) (in1335_R t m) ∧
    (∀ v, ((in1335_R t m).filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ in1335_R t m, ¬ ∃ a b, e.1 = s(a,b) ∧
      ((in1335_R t m).filter fun f => a ∈ f.1).card = 2 ∧
      ((in1335_R t m).filter fun f => b ∈ f.1).card = 2) ∧
    (∀ e : (in1335_G m).edgeSet, (∃ f, (in1335_G m).lineGraph.Adj e f) →
      ∃ f ∈ in1335_R t m, (in1335_G m).lineGraph.Adj e f) ∧
    (Finset.univ.filter fun v => ∀ e ∈ in1335_R t m, v ∉ e.1).card = (if t then 1 else 4) + 20 * m := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [in1335_mem_R] at he
    obtain ⟨u, v, hev, hb, hF⟩ := he
    obtain ⟨c, hc, hF2, hne⟩ := in1335_tF4 t _ hF
    obtain ⟨w, hw, f, hf, hfe⟩ := in1335_EX t m u c (Or.inl hF2)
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
    exact in1335_noTri m hm a b d ((SimpleGraph.mem_edgeSet _).1 a1)
      ((SimpleGraph.mem_edgeSet _).1 a2) ((SimpleGraph.mem_edgeSet _).1 a3)
  · intro e0 h0 e1 h1 e2 h2 e3 h3 hnd
    rintro ⟨a01, a2, -⟩
    rw [in1335_mem_R] at h0 h1 h2
    obtain ⟨u0, c0⟩ := h0
    obtain ⟨u1, c1⟩ := h1
    obtain ⟨u2, c2⟩ := h2
    rw [SimpleGraph.lineGraph_adj_iff_exists] at a01
    obtain ⟨n01, x, x0, x1⟩ := a01
    have e01 : u0 = u1 := in1335_FC t m _ _ _ _ x c0 c1 x0 x1
    have e2' : u2 = u0 := by
      rcases a2 with a | a <;> rw [SimpleGraph.lineGraph_adj_iff_exists] at a <;>
        obtain ⟨-, y, y2, y0⟩ := a
      · exact in1335_FC t m _ _ _ _ y c2 c0 y2 y0
      · exact (in1335_FC t m _ _ _ _ y c2 c1 y2 y0).trans e01.symm
    have m0 : u0 ∈ e0.1 := in1335_isC_mem t m _ _ c0
    have m1 : u0 ∈ e1.1 := by rw [e01]; exact in1335_isC_mem t m _ _ c1
    have m2 : u0 ∈ e2.1 := by rw [← e2']; exact in1335_isC_mem t m _ _ c2
    have hnd' : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 := by
      simp at hnd; tauto
    rcases in1335_L3 t m e0.1 e1.1 e2.1 u0 ⟨u0, c0⟩ ⟨u1, c1⟩ ⟨u2, c2⟩ m0 m1 m2 with h | h | h
    · exact hnd'.1 (Subtype.ext h)
    · exact hnd'.2.1 (Subtype.ext h)
    · exact hnd'.2.2 (Subtype.ext h)
  · intro v
    by_contra h
    rw [not_le] at h
    obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3⟩ := Finset.two_lt_card.1 h
    rw [Finset.mem_filter] at ha hb hc
    rcases in1335_L3 t m a.1 b.1 c.1 v ((in1335_mem_R t m _).1 ha.1) ((in1335_mem_R t m _).1 hb.1)
      ((in1335_mem_R t m _).1 hc.1) ha.2 hb.2 hc.2 with e | e | e
    · exact n1 (Subtype.ext e)
    · exact n2 (Subtype.ext e)
    · exact n3 (Subtype.ext e)
  · rintro e he ⟨a, b, hab, ha, hb⟩
    rw [in1335_mem_R] at he
    obtain ⟨u, v, hev, hbb, hF⟩ := he
    have hleaf : ((in1335_R t m).filter fun f => v ∈ f.1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro f hf g hg
      rw [Finset.mem_filter] at hf hg
      exact Subtype.ext ((in1335_L2 t m u v f.1 hbb hF ((in1335_mem_R t m _).1 hf.1) hf.2).trans
        (in1335_L2 t m u v g.1 hbb hF ((in1335_mem_R t m _).1 hg.1) hg.2).symm)
    rw [hev] at hab
    rcases Sym2.eq_iff.1 hab with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at hleaf; omega
    · rw [h] at hleaf; omega
  · rintro ⟨e, he⟩ -
    revert he
    refine Sym2.ind (fun x y => ?_) e
    intro he
    have hxy : (in1335_G m).Adj x y := (SimpleGraph.mem_edgeSet _).1 he
    obtain ⟨c, hc, hcc⟩ := in1335_tF5 t _ (in1335_lab_lt x.val) _ (in1335_hom m _ _ hm hxy)
    rcases hcc with ⟨h, hne⟩ | ⟨h, hne⟩
    · obtain ⟨w, hw, f, hf, hfe⟩ := in1335_EX t m x c h
      refine ⟨f, hf, ?_⟩
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h' => ?_, x, Sym2.mem_mk_left _ _, by rw [hfe]; exact Sym2.mem_mk_left _ _⟩
      have h2 : s(x, y) = s(x, w) := by rw [← hfe, ← h']
      have h3 : y = w := Sym2.congr_right.1 h2
      exact hne (by rw [← hw, ← h3])
    · obtain ⟨w, hw, f, hf, hfe⟩ := in1335_EX t m y c h
      refine ⟨f, hf, ?_⟩
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h' => ?_, y, Sym2.mem_mk_right _ _, by rw [hfe]; exact Sym2.mem_mk_left _ _⟩
      have h2 : s(x, y) = s(y, w) := by rw [← hfe, ← h']
      rcases Sym2.eq_iff.1 h2 with ⟨a, -⟩ | ⟨a, -⟩
      · exact hxy.ne a
      · exact hne (by rw [← hw, ← a])
  · rw [← in1335_cnt t m]
    congr 1
    apply Finset.filter_congr
    intro v _
    exact in1335_unc_iff t m v
