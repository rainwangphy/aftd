import AFTD.Prelude
import AFTD.Kb.Tcs.Op2130PathStorageReset
import AFTD.Kb.Tcs.Op2130BatteryExit
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op2130_path_charge_stage

Topic: online_algorithms   Node: c708ab85dbdd

Provenance: helper lemma. OP-2130, nested path schedules with repeated requests. Related work arXiv:2609.21348, Theorem 1.1 (deterministic greedy bound) and arXiv:2611.00388, Theorem 1.2 (a different randomized algorithm).

For any even L ≥ 2 and n ≥ 2(L+2), after any fixed request list es there is a continuation of at most 2^20 L^7 path requests. The chance that all of the first L vertices end at discrepancy H+1 is at least 1/(25L²) times the chance that the first 2(L+2) were all at H after es.
-/

namespace Op2130

theorem layout (n L : ℕ) (hn : 2 * (L + 2) ≤ n) :
    ∃ (a b c e : Fin n) (xs ys : List (Fin n)),
      xs.length = L ∧ ys.length = L ∧ Chain (a :: b :: xs) ∧ Chain (c :: e :: ys) ∧
      (SimpleGraph.pathGraph n).Adj a c ∧ ((a :: b :: xs) ++ (c :: e :: ys)).Nodup ∧
      (∀ i : Fin n, i.val < L → i ∈ xs) ∧
      (∀ i ∈ ((a :: b :: xs) ++ (c :: e :: ys)), i.val < 2 * (L + 2)) := by
  let u : Fin (L + 2) → Fin n := fun j => ⟨L + 1 - j.val, by omega⟩
  let v : Fin (L + 2) → Fin n := fun j => ⟨L + 2 + j.val, by omega⟩
  let rest := fun f : Fin (L + 2) → Fin n => List.ofFn (fun j : Fin L => f j.succ.succ)
  have row (f : Fin (L + 2) → Fin n) :
      f 0 :: f (Fin.succ (0 : Fin (L + 1))) :: rest f = List.ofFn f := by
    symm
    rw [List.ofFn_succ, List.ofFn_succ]
  refine ⟨u 0, u (Fin.succ (0 : Fin (L + 1))), v 0, v (Fin.succ (0 : Fin (L + 1))),
    rest u, rest v, by simp [rest], by simp [rest], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [row u]
    unfold Chain
    apply List.isChain_ofFn.mpr
    intro i hi
    rw [SimpleGraph.pathGraph_adj]
    dsimp only [u]
    omega
  · rw [row v]
    unfold Chain
    apply List.isChain_ofFn.mpr
    intro i hi
    rw [SimpleGraph.pathGraph_adj]
    dsimp only [v]
    omega
  · rw [SimpleGraph.pathGraph_adj]
    simp only [u, v, Fin.val_zero]
    omega
  · rw [row u, row v, List.nodup_append', List.nodup_ofFn, List.nodup_ofFn]
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      have he := congrArg Fin.val h
      dsimp only [u] at he
      apply Fin.ext
      omega
    · intro i j h
      have he := congrArg Fin.val h
      dsimp only [v] at he
      apply Fin.ext
      omega
    · apply List.disjoint_left.mpr
      intro i hi hj
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      obtain ⟨k, hk⟩ := List.mem_ofFn.mp hj
      have he := congrArg Fin.val hk
      dsimp only [u, v] at he
      omega
  · intro i hi
    dsimp only [rest]
    apply List.mem_ofFn.mpr
    refine ⟨⟨L - 1 - i.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [u, Fin.val_succ]
    omega
  · rw [row u, row v]
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      dsimp only [u]
      omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      dsimp only [v]
      omega

end Op2130

namespace Op2130
variable {n : ℕ}

theorem prepare (H : ℤ) (xs : List (Fin n)) (hn : xs.Nodup) (hc : Chain xs)
    (he : xs.length % 2 = 0) :
    ∃ w : Word n, Path w ∧ w.length ≤ xs.length ∧ ∀ d : St n,
      (∀ i ∈ xs, level H d i = 0) →
      Run w d (fun y => Fr xs d y ∧ Signs H y xs ∧ total H y xs = 0) := by
  induction xs using List.twoStepInduction with
  | nil =>
    refine ⟨[], by simp [Path], by simp, ?_⟩
    intro d _
    apply run_nil
    simp [Fr, Signs, total]
  | singleton a => simp at he
  | cons_cons a b xs ih _ =>
    unfold Chain at hc
    have hadj := (List.isChain_cons_cons.mp hc).1
    have hab : a ≠ b := hadj.ne
    have hna : a ∉ xs := fun ha => (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem b ha)
    have hnd := List.nodup_cons.mp (List.nodup_cons.mp hn).2
    have hnb : b ∉ xs := hnd.1
    simp only [List.length_cons] at he
    obtain ⟨w, hp, hw, hr⟩ := ih hnd.2 hc.tail.tail (by omega)
    refine ⟨(a,b) :: w, ?_, ?_, ?_⟩
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | h
      · exact hadj
      · exact hp e h
    · simp only [List.length_cons]
      omega
    intro d hd
    apply run_cons
    intro c
    have h0a := hd a (by simp)
    have h0b := hd b (by simp)
    obtain ⟨ha, hb, hu⟩ := step_vals H d a b hab c
    rw [h0a, h0b] at ha hb
    have hz : ∀ i ∈ xs, level H (upd d (a,b) c) i = 0 := by
      intro i hi
      have hia : i ≠ a := fun eq => hna (eq ▸ hi)
      have hib : i ≠ b := fun eq => hnb (eq ▸ hi)
      have hi' := hd i (by simp [hi])
      unfold level at hi' ⊢
      rw [hu i hia hib, hi']
    intro f r h
    apply hr (upd d (a,b) c) hz f r
    rintro y ⟨hy, hs, ht⟩
    have hya : level H y a = 0 + delta 0 0 c := by
      rw [← ha]
      unfold level
      rw [hy a hna]
    have hyb : level H y b = 0 - delta 0 0 c := by
      rw [← hb]
      unfold level
      rw [hy b hnb]
    apply h y
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hia : i ≠ a := fun e => hi (by simp [e])
      have hib : i ≠ b := fun e => hi (by simp [e])
      have hix : i ∉ xs := fun hix => hi (by simp [hix])
      exact (hy i hix).trans (hu i hia hib)
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | rfl | hi
      · rw [hya]
        cases c <;> norm_num [delta]
      · rw [hyb]
        cases c <;> norm_num [delta]
      · exact hs i hi
    · rw [tot_cons, tot_cons, hya, hyb, ht]
      ring

theorem init_signs_upper {H : ℤ} {d : St n} {xs : List (Fin n)} (hs : Signs H d xs) :
    total H d xs ≤ (xs.length : ℤ) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have ha := hs a (by simp)
    have ht := ih (fun i hi => hs i (List.mem_cons_of_mem a hi))
    rw [tot_cons, List.length_cons]
    omega

theorem full {H : ℤ} {d : St n} {xs : List (Fin n)} (hs : Signs H d xs)
    (ht : total H d xs = (xs.length : ℤ)) : ∀ i ∈ xs, level H d i = 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hs a (by simp)
    have hs' : Signs H d xs := fun i hi => hs i (List.mem_cons_of_mem a hi)
    have hb := init_signs_upper hs'
    rw [tot_cons, List.length_cons] at ht
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact ih hs' (by omega) i hi

end Op2130

namespace Op2130
variable {n : ℕ}

def Phase (H : ℤ) (a b : Fin n) (xs : List (Fin n)) (p q s : ℤ) (d : St n) : Prop :=
  level H d a = p ∧ level H d b = q ∧ Signs H d xs ∧ total H d xs = s

theorem keep_phase {H p q s : ℤ} {a b : Fin n} {xs : List (Fin n)} {d y : St n}
    (h : Phase H a b xs p q s d) (he : ∀ i ∈ (a::b::xs), y i = d i) :
    Phase H a b xs p q s y := by
  have hh : ∀ i ∈ xs, y i = d i := fun i hi => he i (by simp [hi])
  exact ⟨by simpa only [level, he a (by simp)] using h.1,
    by simpa only [level, he b (by simp)] using h.2.1,
    signs_eq hh h.2.2.1, (tot_eq hh).trans h.2.2.2⟩

theorem keep_hot {H s : ℤ} {a b : Fin n} {xs : List (Fin n)} {d y : St n}
    (h : Hot H a b xs s d) (he : ∀ i ∈ (a::b::xs), y i = d i) :
    Hot H a b xs s y := by
  have hh : ∀ i ∈ xs, y i = d i := fun i hi => he i (by simp [hi])
  have ha : level H y a = level H d a := by simp only [level,he a (by simp)]
  have hb : level H y b = level H d b := by simp only [level,he b (by simp)]
  unfold Hot
  rw [ha,hb,tot_eq hh]
  exact ⟨h.1,h.2.1,signs_eq hh h.2.2.1,h.2.2.2⟩

theorem phase_new {H u q s : ℤ} {a b : Fin n} {xs : List (Fin n)} {d y : St n}
    (h : Phase H a b xs 0 q s d) (ha : level H y a = u)
    (he : ∀ i ∈ (b::xs), y i = d i) : Phase H a b xs u q s y := by
  have hh : ∀ i ∈ xs, y i = d i := fun i hi => he i (by simp [hi])
  exact ⟨ha, by simpa only [level,he b (by simp)] using h.2.1, signs_eq hh h.2.2.1,
    (tot_eq hh).trans h.2.2.2⟩

theorem phase_shift {H p s : ℤ} {a b : Fin n} {xs : List (Fin n)} {d : St n}
    (hn : (a::b::xs).Nodup) (h : Phase H a b xs p 0 s d)
    (hp : p = 1 ∨ p = -1) (k : Bool) : Phase H a b xs 0 p s (upd d (a,b) k) := by
  have hab : a ≠ b := fun e => (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (.inl e))
  obtain ⟨ha,hb,_⟩ := step_vals H d a b hab k
  obtain ⟨xa,xb⟩ := sweep_back k (show level H d a = 1 ∨ level H d a = -1 by rw [h.1]; exact hp) h.2.1
  have he := (pair_frame hn d k).2
  exact ⟨ha.trans xa, hb.trans (xb.trans h.1), signs_eq he h.2.2.1, (tot_eq he).trans h.2.2.2⟩

def toss (k : Bool) : ℤ := if k then 1 else -1

theorem toss_spec (k : Bool) : toss k = 1 ∨ toss k = -1 := by cases k <;> simp [toss]

theorem cross {H q r s t : ℤ} {a b c e : Fin n} {xs ys : List (Fin n)} {d : St n}
    (hn : ((a::b::xs) ++ (c::e::ys)).Nodup)
    (h1 : Phase H a b xs 0 q s d) (h2 : Phase H c e ys 0 r t d) (k : Bool) :
    Phase H a b xs (toss k) q s (upd d (a,c) k) ∧
    Phase H c e ys (-toss k) r t (upd d (a,c) k) := by
  obtain ⟨hl,hr,hdis⟩ := List.nodup_append'.mp hn
  have hac : a ≠ c := fun eq => List.disjoint_left.mp hdis (List.mem_cons_self ..) (by simp [eq])
  obtain ⟨ha,hc,hf⟩ := step_vals H d a c hac k
  rw [h1.1,h2.1] at ha hc
  refine ⟨phase_new h1 ?_ ?_,phase_new h2 ?_ ?_⟩
  · simpa [delta,toss] using ha
  · intro i hi
    exact hf i (fun h => (List.nodup_cons.mp hl).1 (h ▸ hi))
      (fun h => List.disjoint_left.mp hdis (List.mem_cons_of_mem a hi) (by simp [h]))
  · simpa [delta,toss] using hc
  · intro i hi
    exact hf i (fun h => List.disjoint_left.mp hdis (by simp [h]) (List.mem_cons_of_mem c hi))
      (fun h => (List.nodup_cons.mp hr).1 (h ▸ hi))

theorem two_kicks {H s : ℤ} {a b c e : Fin n} {xs ys : List (Fin n)} {d : St n}
    (hn : ((a::b::xs) ++ (c::e::ys)).Nodup)
    (h1 : Ready H a b xs s d) (h2 : Ready H c e ys (-s) d)
    (k i j l : Bool) :
    let z := upd (upd (upd (upd d (a,c) k) (a,b) i) (c,e) j) (a,c) l
    Hot H a b xs (s + toss k + toss l) z ∧ Hot H c e ys (-(s + toss k + toss l)) z := by
  obtain ⟨hl,hr,hdis⟩ := List.nodup_append'.mp hn
  obtain ⟨x1,x2⟩ := cross (q := 0) (r := 0) hn h1 h2 k
  have hk := toss_spec k
  have t1 := phase_shift hl x1 hk i
  have t2 := keep_phase x2 (fun m hm => (pair_frame hl _ i).1 m
    (fun hx => List.disjoint_left.mp hdis hx hm))
  have t3 := phase_shift hr t2 (by omega) j
  have t4 := keep_phase t1 (fun m hm => (pair_frame hr _ j).1 m
    (List.disjoint_left.mp hdis hm))
  obtain ⟨y1,y2⟩ := cross hn t4 t3 l
  have hv := toss_spec l
  dsimp only
  refine ⟨⟨?_,?_,y1.2.2.1,?_⟩, ⟨?_,?_,y2.2.2.1,?_⟩⟩
  · rw [y1.1]; exact hv
  · rw [y1.2.1]; exact hk
  · rw [y1.1,y1.2.1,y1.2.2.2]; ring
  · rw [y2.1]; omega
  · rw [y2.2.1]; omega
  · rw [y2.1,y2.2.1,y2.2.2.2]; ring
end Op2130

namespace Op2130
variable {n : ℕ}

def Good (H : ℤ) (a b c e : Fin n) (xs ys : List (Fin n)) (d : St n) (s : ℤ) : Prop :=
  Ready H a b xs s d ∧ Ready H c e ys (-s) d ∧ s % 2 = 0

theorem kick_avg (a b c e : Fin n) (d : St n) (s : ℤ)
    (f : St n → ℝ) (g : ℤ → ℝ)
    (h : ∀ k i j l : Bool, g (s + toss k + toss l) - 1 ≤
      f (upd (upd (upd (upd d (a,c) k) (a,b) i) (c,e) j) (a,c) l)) :
    (g (s - 2) + 2 * g s + g (s + 2)) / 4 - 1 ≤ E [(a,c),(a,b),(c,e),(a,c)] f d := by
  have aux (k : Bool) : (g (s + toss k + 1) + g (s + toss k + -1))/2 - 1 ≤
      E [(a,b),(c,e),(a,c)] f (upd d (a,c) k) := by
    have aux2 (i j : Bool) : (g (s + toss k + 1) + g (s + toss k + -1))/2 - 1 ≤
        E [(a,c)] f (upd (upd (upd d (a,c) k) (a,b) i) (c,e) j) := by
      simp only [E]
      have hp := h k i j true
      have hm := h k i j false
      rw [show toss true = 1 by rfl] at hp
      rw [show toss false = -1 by rfl] at hm
      linarith only [hp,hm]
    have aux3 (i : Bool) : (g (s + toss k + 1) + g (s + toss k + -1))/2 - 1 ≤
        E [(c,e),(a,c)] f (upd (upd d (a,c) k) (a,b) i) := by
      rw [E]; linarith only [aux2 i true, aux2 i false]
    rw [E]; linarith only [aux3 true, aux3 false]
  have hp := aux true
  have hm := aux false
  rw [show toss true = 1 by rfl,show s+1+1=s+2 by omega,show s+1+ -1=s by omega] at hp
  rw [show toss false = -1 by rfl,show s+ -1+1=s by omega,show s+ -1+ -1=s-2 by omega] at hm
  rw [E]; linarith only [hp,hm]

theorem round_word (H : ℤ) (a b c e : Fin n) (xs ys : List (Fin n)) (L : ℕ)
    (hx : xs.length = L) (hy : ys.length = L)
    (hl : Chain (a::b::xs)) (hr : Chain (c::e::ys))
    (hac : (SimpleGraph.pathGraph n).Adj a c) (hn : ((a::b::xs) ++ (c::e::ys)).Nodup) :
    ∃ w : Word n, Path w ∧ w.length ≤ 4 + 2*(2*L+1+10*L^2*(2*L+2)) ∧
      ∀ x s, Good H a b c e xs ys x s → -(L : ℤ) + 2 ≤ s → s ≤ (L : ℤ) - 2 →
      ∀ (F : St n → ℝ) (g : ℤ → ℝ), (∀ y, 0 ≤ F y) →
      (∀ z, |z| ≤ (L : ℤ) → g z ≤ 5 * (L : ℝ)^2) →
      (∀ y z, |z| ≤ (L : ℤ) → Good H a b c e xs ys y z → g z ≤ F y) →
      (g (s - 2) + 2 * g s + g (s + 2)) / 4 - 1 ≤ E w F x := by
  obtain ⟨hnl,hnr,hdis⟩ := List.nodup_append'.mp hn
  obtain ⟨u,hu,lu,ru⟩ := op2130_path_storage_reset H a b xs hnl hl L hx
  obtain ⟨v,hv,lv,rv⟩ := op2130_path_storage_reset H c e ys hnr hr L hy
  have hk : Path [(a,c),(a,b),(c,e),(a,c)] := by
    have hab := (List.isChain_cons_cons.mp hl).1
    have hce := (List.isChain_cons_cons.mp hr).1
    simp [Path,hac,hab,hce]
  refine ⟨[(a,c),(a,b),(c,e),(a,c)] ++ (u ++ v), hk.cat (hu.cat hv), ?_, ?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  intro x s h h1 h2 F g hf hg hp
  rw [E_append]
  apply kick_avg
  intro k i j l
  let z := s + toss k + toss l
  have hz : |z| ≤ (L : ℤ) := by
    have := toss_spec k
    have := toss_spec l
    dsimp only [z]; rw [abs_le]; omega
  have hze : z % 2 = 0 := by
    have := toss_spec k
    have := toss_spec l
    have := h.2.2
    dsimp only [z]; omega
  obtain ⟨t1,t2⟩ := two_kicks hn h.1 h.2.1 k i j l
  rw [E_append, show g (s + toss k + toss l) - 1 = g z - 1/2 - 1/2 by dsimp only [z]; ring]
  apply ru z hz _ t1 _ _ (by linarith only [hg z hz]) (E_nn v F hf)
  intro d hd hready
  have hot := keep_hot t2 (fun m hm => hd m (fun h' => List.disjoint_left.mp hdis h' hm))
  apply rv (-z) (by rwa [abs_neg]) d hot F _ (hg z hz) hf
  intro y hy' hr'
  have hyo : Ready H a b xs z y :=
    keep_phase (p := 0) (q := 0) hready (fun m hm => hy' m (List.disjoint_left.mp hdis hm))
  exact hp y z hz ⟨hyo,hr',hze⟩
end Op2130

namespace Op2130
variable {n : ℕ}

theorem set_row (H : ℤ) (a b : Fin n) (xs : List (Fin n))
    (hn : (a::b::xs).Nodup) (hc : Chain (a::b::xs)) (he : xs.length % 2 = 0) :
    ∃ w : Word n, Path w ∧ w.length ≤ xs.length ∧ ∀ d : St n,
      (∀ i ∈ (a::b::xs), level H d i = 0) →
      Run w d (fun y => Fr (a::b::xs) d y ∧ Ready H a b xs 0 y) := by
  obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
  obtain ⟨hb,hxs⟩ := List.nodup_cons.mp hn'
  obtain ⟨w,hp,hl,hw⟩ := prepare H xs hxs
    (List.isChain_cons_cons.mp hc).2.tail he
  refine ⟨w,hp,hl,?_⟩
  intro d hd f r hf
  apply hw d (fun i hi => hd i (by simp [hi])) f r
  rintro y ⟨hfr,hs,ht⟩
  have ha' : a ∉ xs := fun hi => ha (List.mem_cons_of_mem _ hi)
  apply hf y
  refine ⟨fun i hi => hfr i (fun hx => hi (by simp [hx])),?_,?_,hs,ht⟩
  · simpa only [level,hfr a ha'] using hd a (by simp)
  · simpa only [level,hfr b hb] using hd b (by simp)

theorem start_word (H : ℕ) (a b c e : Fin n) (xs ys : List (Fin n)) (L : ℕ)
    (hx : xs.length = L) (hy : ys.length = L) (he : L % 2 = 0)
    (hl : Chain (a::b::xs)) (hr : Chain (c::e::ys))
    (hn : ((a::b::xs) ++ (c::e::ys)).Nodup)
    (hfit : ∀ i ∈ ((a::b::xs) ++ (c::e::ys)), i.val < 2*(L+2)) :
    ∃ w : Word n, Path w ∧ w.length ≤ 2*L ∧
      ∀ d, Flat (2*(L+2)) H d → Run w d (fun y => Good H a b c e xs ys y 0) := by
  obtain ⟨hnl,hnr,hdis⟩ := List.nodup_append'.mp hn
  obtain ⟨u,hu,lu,ru⟩ := set_row H a b xs hnl hl (by rwa [hx])
  obtain ⟨v,hv,lv,rv⟩ := set_row H c e ys hnr hr (by rwa [hy])
  refine ⟨u++v,hu.cat hv,by rw [List.length_append]; omega,?_⟩
  intro d hd f r hf
  rw [E_append]
  have h0 (i) (hi : i ∈ ((a::b::xs) ++ (c::e::ys))) : level H d i = 0 :=
    sub_eq_zero.mpr (hd i (hfit i hi))
  apply ru d (fun i hi => h0 i (List.mem_append.mpr (Or.inl hi))) (E v f) r
  rintro z ⟨hz,hzl⟩
  have hz0 (i) (hi : i ∈ c::e::ys) : level H z i = 0 := by
    have hne : i ∉ a::b::xs := fun h => List.disjoint_left.mp hdis h hi
    simpa only [level,hz i hne] using h0 i (List.mem_append.mpr (Or.inr hi))
  apply rv z hz0 f r
  rintro y ⟨hyf,hyr⟩
  apply hf y
  exact ⟨keep_phase (p := 0) (q := 0) hzl (fun i hi => hyf i (List.disjoint_left.mp hdis hi)),
    by simpa only [neg_zero] using hyr, by norm_num⟩
end Op2130

namespace Op2130
open scoped Classical

theorem stage_length (L m j t : ℕ) (hL : 2 ≤ L) (hm : m ≤ 2*L)
    (hj : j ≤ 4 + 2*(2*L+1+10*L^2*(2*L+2))) (ht : t ≤ 5*L^2) :
    m + t*j ≤ 2^20 * L^7 := by
  have h1 : L ≤ L^7 := by simpa using (Nat.pow_le_pow_right (by omega : 0 < L) (show 1 ≤ 7 by decide))
  have h2 : L^2 ≤ L^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : L^3 ≤ L^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : L^4 ≤ L^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h5 : L^5 ≤ L^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h := Nat.add_le_add hm (Nat.mul_le_mul ht hj)
  linarith only [h,h1,h2,h3,h4,h5,Nat.zero_le (L^7)]

end Op2130

open Op2130
open scoped Classical

/-- A fixed path continuation raises a whole prefix one level. -/
theorem op2130_path_charge_stage (n : ℕ) (es : Op2130.Word n) (L H : ℕ)
    (hL : 2 ≤ L) (he : L % 2 = 0) (hn : 2*(L+2) ≤ n) :
    ∃ w : Op2130.Word n, Op2130.Path w ∧ w.length ≤ 2^20 * L^7 ∧
      Op2130.mass n es (2*(L+2)) H ≤ 25 * (L : ℝ)^2 * Op2130.mass n (es ++ w) L (H+1) := by
  obtain ⟨a,b,c,e,xs,ys,hx,hy,hl,hr,hac,hnd,hmem,hfit⟩ := layout n L hn
  obtain ⟨u,hu,lu,ru⟩ := start_word H a b c e xs ys L hx hy he hl hr hnd hfit
  obtain ⟨v,hv,lv,rv⟩ := round_word H a b c e xs ys L hx hy hl hr hac hnd
  let f : St n → ℝ := fun d => if Flat L (H+1) d then 1 else 0
  let G := Good (H:ℤ) a b c e xs ys
  let Q : (St n → ℝ) → ℝ := fun F => E (es ++ u) F (fun _ => 0)
  have hf (x) : 0 ≤ f x := by dsimp only [f]; split <;> norm_num
  have hwin (x) (hg : G x (L:ℤ)) : 1 ≤ f x := by
    have hflat : Flat L (H+1) x := by
      intro i hi
      have h := full hg.1.2.2.1 (by rw [hx]; exact hg.1.2.2.2) i (hmem i hi)
      unfold level at h
      omega
    simp [f,hflat]
  have hshape (x s) (hg : G x s) : s = -(L:ℤ) ∨ s = (L:ℤ) ∨
      (-(L:ℤ)+2 ≤ s ∧ s ≤ (L:ℤ)-2) := by
    have hs := signs_bound hg.1.2.2.1
    rw [hg.1.2.2.2,hx,abs_le] at hs
    have hm := hg.2.2
    omega
  have qinit (F : St n → ℝ) (hF : ∀ x, 0 ≤ F x)
      (h : ∀ x, G x 0 → (L:ℝ)^2 ≤ F x) :
      (L:ℝ)^2 * mass n es (2*(L+2)) H ≤ Q F := by
    dsimp only [Op2130.mass,Q]
    rw [E_append,← E_mul]
    apply E_mono
    intro x
    split
    · rename_i hflat
      rw [mul_one]
      exact ru x hflat F _ h
    · rw [mul_zero]; exact E_nn u F hF x
  obtain ⟨t,ht,hbound⟩ := op2130_battery_exit (E v) G L hL f hf hwin hshape
    (E_nn v) (E_add v) (E_mul v _) rv Q
    (fun F G' => E_add (es ++ u) F G' _) (fun F => E_mul (es ++ u) _ F _) _ qinit
  obtain ⟨hp,hw,hei⟩ := many_spec v hv t
  refine ⟨u ++ many v t,hu.cat hp,?_,?_⟩
  · rw [List.length_append, hw]
    exact stage_length _ _ _ _ hL lu lv ht
  · rw [← List.append_assoc]
    change mass n es (2*(L+2)) H ≤ 25 * (L:ℝ)^2 *
      E ((es ++ u) ++ many v t) f (fun _ => 0)
    rw [E_append,hei]
    exact hbound
