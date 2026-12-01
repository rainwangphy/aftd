import AFTD.Prelude
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Vertices

/-!
# even_cycle_diagonal_ramsey_upper_on_subset

Topic: combinatorics   Node: 037f9a13397f

Provenance: formalization of a published result. Source: Ramsey Numbers of Most Even-Linked Double Stars, Lemma 11 (upper bound), https://arxiv.org/abs/2611.19632. All Ramsey numbers for cycles in graphs, https://doi.org/10.1016/0012-365X(74)90151-4.

For every k≥3, any two-coloring of the complete graph on any finite set of at least 3k−1 vertices contains a monochromatic cycle on exactly 2k distinct vertices in that set.
-/

open SimpleGraph Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private theorem ds_three_bits {V : Type*} {G : SimpleGraph V} (a b c : V) (f : Bool → V)
    (ha : ∃ i, G.Adj a (f i)) (hb : ∃ i, G.Adj b (f i)) (hc : ∃ i, G.Adj c (f i)) :
    (∃ i, G.Adj a (f i) ∧ G.Adj b (f i)) ∨
    (∃ i, G.Adj a (f i) ∧ G.Adj c (f i)) ∨ ∃ i, G.Adj b (f i) ∧ G.Adj c (f i) := by
  obtain ⟨i,hi⟩ := ha; obtain ⟨j,hj⟩ := hb; obtain ⟨k,hk⟩ := hc
  by_cases h : i=j
  · subst j; exact Or.inl ⟨i,hi,hj⟩
  by_cases h' : i=k
  · subst k; exact Or.inr (Or.inl ⟨i,hi,hk⟩)
  have he : j=k := by cases i <;> cases j <;> cases k <;> simp_all
  subst k; exact Or.inr (Or.inr ⟨j,hj,hk⟩)

private def ds1321_jump (n d i j : ℕ) : Prop := i+d=j ∨ i+d=j+n

private def ds1321_chords {V : Type*} {n : ℕ} (K : SimpleGraph V) (Z : Fin n ↪ V) (d : ℕ) : Prop :=
  ∀ i j : Fin n, ds1321_jump n d i j → K.Adj (Z i) (Z j)
private def ds1321_mono_order {V : Type*} (G : SimpleGraph V) (S : Set V) (n : ℕ) : Prop :=
  ∃ Z : Fin n ↪ V, (∀ i, Z i∈S) ∧ (ds1321_chords G Z 1 ∨ ds1321_chords Gᶜ Z 1)


private theorem ds1321_flip_order {V : Type*} (G : SimpleGraph V) (S : Set V) (q : ℕ) :
    ds1321_mono_order Gᶜ S q ↔ ds1321_mono_order G S q := by
  simp only [ds1321_mono_order,compl_compl,or_comm]


private theorem ds1321_rotate_jump (n : ℕ) (i : Fin n) : ds1321_jump n 1 i (finRotate _ i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    by_cases e : i=Fin.last n
    · subst i
      exact Or.inr (by simp [finRotate_last])
    · exact Or.inl (coe_finRotate_of_ne_last e).symm

private def ds1321_near (n d i j : ℕ) : Prop := ds1321_jump n d i j ∨ ds1321_jump n d j i
private def ds1321_turn (n a i : ℕ) : ℕ := if a+i<n then a+i else a+i-n
private theorem ds1321_chords_at {V : Type*} {n : ℕ} {K : SimpleGraph V} {Z : Fin n ↪ V}
    {d : ℕ} (ch : ds1321_chords K Z d) {i j : Fin n} (h : ds1321_near n d i j) : K.Adj (Z i) (Z j) :=
  h.elim (ch i j) (fun hh => (ch j i hh).symm)

private theorem ds1321_circ_pattern {V : Type*} {n q : ℕ} {G : SimpleGraph V} {S : Set V}
    (Z : Fin n ↪ V) (inside : ∀ i, Z i∈S) (a : Fin n) (f : ℕ → ℕ)
    (bounds : ∀ i<q, f i<n) (inject : ∀ i<q, ∀ j<q, f i=f j → i=j)
    (edges : ∀ i<q, ∀ j<q, ds1321_jump q 1 i j →
      ∀ x y : Fin n, x.val=ds1321_turn n a (f i) → y.val=ds1321_turn n a (f j) → G.Adj (Z x) (Z y)) :
    ds1321_mono_order G S q := by
  let move (i : Fin q) : Fin n := ⟨ds1321_turn n a (f i),by
    have ha := a.isLt
    have hb := bounds i i.isLt
    dsimp only [ds1321_turn]; split <;> omega⟩
  have unique : Function.Injective move := by
    intro i j eq
    have e := congrArg Fin.val eq
    change ds1321_turn n a (f i)=ds1321_turn n a (f j) at e
    have ha := a.isLt
    have hi := bounds i i.isLt
    have hj := bounds j j.isLt
    apply Fin.ext (inject i i.isLt j j.isLt ?_)
    dsimp only [ds1321_turn] at e; split_ifs at e <;> omega
  refine ⟨(⟨move,unique⟩ : Fin q ↪ Fin n).trans Z,fun i => inside _, Or.inl ?_⟩
  intro i j h
  exact edges i i.isLt j j.isLt h (move i) (move j) rfl rfl

private theorem ds1321_turn_near {n d a i j : ℕ} (ha : a<n) (hi : i<n) (hj : j<n) (hd : d≤n)
    (h : ds1321_near n d i j) :
    ds1321_near n d (ds1321_turn n a i) (ds1321_turn n a j) := by
  dsimp only [ds1321_near,ds1321_jump,ds1321_turn] at *
  split_ifs <;> omega

private def ds1321_except (d i j : ℕ) : Prop := (i=0 ∧ j=d) ∨ (j=0 ∧ i=d)
private def ds1321_allowed (n d e b i j : ℕ) : Prop :=
  ds1321_near n d i j ∨ ds1321_near n e i j ∨ ds1321_except b i j

private theorem ds1321_missing_chord {V : Type*} {n q : ℕ} {G : SimpleGraph V} {S : Set V}
    (Z : Fin n ↪ V) (inside : ∀ i, Z i ∈ S) (none : ¬ ds1321_mono_order G S q)
    {d e b : ℕ} (hd : ds1321_chords G Z d) (he : ds1321_chords G Z e) (dn : d≤n) (en : e≤n) (bp : 0<b) (bn : b<n)
    (f : ℕ → ℕ) (bounds : ∀ i<q, f i<n) (inject : ∀ i<q, ∀ j<q, f i=f j → i=j)
    (good : ∀ i<q, ∀ j<q, ds1321_jump q 1 i j → ds1321_allowed n d e b (f i) (f j)) :
    ds1321_chords Gᶜ Z b := by
  intro a v av
  have ha := a.isLt
  have hv := v.isLt
  have av' : ds1321_turn n a b = v.val := by
    dsimp only [ds1321_jump] at av; dsimp only [ds1321_turn]; split <;> omega
  refine ⟨fun h => ?_, fun edge => none ?_⟩
  · have h' := congrArg Fin.val (Z.injective h)
    dsimp only [ds1321_jump] at av; omega
  apply ds1321_circ_pattern Z inside a f bounds inject
  intro i hi j hj ij x y hx hy
  rcases good i hi j hj ij with h|h|⟨h,h'⟩|⟨h,h'⟩
  · exact ds1321_chords_at hd (by rw [hx,hy]; exact ds1321_turn_near ha (bounds i hi) (bounds j hj) dn h)
  · exact ds1321_chords_at he (by rw [hx,hy]; exact ds1321_turn_near ha (bounds i hi) (bounds j hj) en h)
  · have xx : x=a := Fin.ext (by rw [hx,h]; simp [ds1321_turn,ha])
    have yy : y=v := Fin.ext (by rw [hy,h',av'])
    simpa only [xx,yy] using edge
  · have yy : y=a := Fin.ext (by rw [hy,h]; simp [ds1321_turn,ha])
    have xx : x=v := Fin.ext (by rw [hx,h',av'])
    simpa only [xx,yy] using edge.symm

private theorem ds1321_from_chords {V : Type*} {n q : ℕ} {G : SimpleGraph V} {S : Set V}
    (Z : Fin n ↪ V) (inside : ∀ i, Z i∈S) (hn : 0<n)
    {d e : ℕ} (hd : ds1321_chords G Z d) (he : ds1321_chords G Z e)
    (f : ℕ → ℕ) (bounds : ∀ i<q, f i<n) (inject : ∀ i<q, ∀ j<q, f i=f j → i=j)
    (good : ∀ i<q, ∀ j<q, ds1321_jump q 1 i j →
      ds1321_near n d (f i) (f j) ∨ ds1321_near n e (f i) (f j)) :
    ds1321_mono_order G S q := by
  apply ds1321_circ_pattern Z inside ⟨0,hn⟩ f bounds inject
  intro i hi j hj ij x y hx hy
  simp [ds1321_turn,bounds i hi,bounds j hj] at hx hy
  rcases good i hi j hj ij with h|h
  · exact ds1321_chords_at hd (by rwa [hx,hy])
  · exact ds1321_chords_at he (by rwa [hx,hy])

-- These patterns use zero-based indices. The successor after the last index is zero.
private def ds1321_skip (b i : ℕ) := if i=0 then 0 else i+b-1
private def ds1321_double (l i : ℕ) := if i ≤ l then 2*i else 2*i-(2*l+1)
private def ds1321_skip_double (l i : ℕ) := ds1321_double l (ds1321_skip 2 i)
private def ds1321_detour (i : ℕ) := if i=0 then 0 else if i<4 then 4-i else i+1
private def ds1321_odd_pattern (l i : ℕ) :=
  if i=0 then 0 else if i=1 then 3 else if i<l then 2*i+2
  else if i=l then 1 else if i=2*l-1 then 2 else 4*l+1-2*i
private def ds1321_even_pattern (l i : ℕ) :=
  if i=0 then 0 else if i<l then 2*l-2*i else 4*l-1-2*i

local macro "ds_pattern" : tactic => `(tactic|
  (intros; simp only [ds1321_skip_double,ds1321_double,ds1321_skip,ds1321_detour,
    ds1321_odd_pattern,ds1321_even_pattern,ds1321_allowed,ds1321_except,ds1321_near,ds1321_jump] at *;
    (try split_ifs at * <;> try omega) <;> omega))


private theorem ds1321_odd_indices (l : ℕ) (hl : 3 ≤ l) :
    ∀ i<2*l, ds1321_odd_pattern l i<2*l+1 := by ds_pattern

private theorem ds1321_odd_distinct (l : ℕ) (hl : 3 ≤ l) :
    ∀ i<2*l, ∀ j<2*l, ds1321_odd_pattern l i=ds1321_odd_pattern l j → i=j := by ds_pattern

private theorem ds1321_odd_steps (l : ℕ) (hl : 3 ≤ l) :
    ∀ i<2*l, ∀ j<2*l, ds1321_jump (2*l) 1 i j →
      ds1321_near (2*l+1) 2 (ds1321_odd_pattern l i) (ds1321_odd_pattern l j) ∨
      ds1321_near (2*l+1) 3 (ds1321_odd_pattern l i) (ds1321_odd_pattern l j) := by ds_pattern

private theorem ds1321_shrink_odd {V : Type*} {G : SimpleGraph V} {S : Set V} (l : ℕ) (hl : 3 ≤ l)
    (h : ds1321_mono_order G S (2*l+1)) : ds1321_mono_order G S (2*l) := by
  have work (K : SimpleGraph V) (Z : Fin (2*l+1) ↪ V) (inside : ∀ i, Z i∈S)
      (one : ds1321_chords K Z 1) : ds1321_mono_order K S (2*l) := by
    by_contra none
    have two : ds1321_chords Kᶜ Z 2 := ds1321_missing_chord Z inside none one one (by omega) (by omega) (by omega) (by omega)
      (ds1321_skip 2) (by ds_pattern) (by ds_pattern) (by ds_pattern)
    have none' : ¬ds1321_mono_order Kᶜ S (2*l) := fun hh => none ((ds1321_flip_order K _ _).mp hh)
    have four : ds1321_chords K Z 4 := by
      simpa only [compl_compl] using ds1321_missing_chord Z inside none' two two (b:=4) (by omega) (by omega) (by omega) (by omega)
        (ds1321_skip_double l) (by ds_pattern) (by ds_pattern) (by ds_pattern)
    have three : ds1321_chords Kᶜ Z 3 := ds1321_missing_chord Z inside none one four (by omega) (by omega) (by omega) (by omega)
      ds1321_detour (by ds_pattern) (by ds_pattern) (by ds_pattern)
    exact none' (ds1321_from_chords Z inside (by omega) two three (ds1321_odd_pattern l)
      (ds1321_odd_indices l hl) (ds1321_odd_distinct l hl) (ds1321_odd_steps l hl))
  obtain ⟨Z,inS,c|c⟩ := h
  · exact work G Z inS c
  · exact (ds1321_flip_order G _ _).mp (work Gᶜ Z inS c)

private theorem ds1321_shrink_even {V : Type*} {G : SimpleGraph V} {S : Set V} (l : ℕ) (hl : 4 ≤ l)
    (h : ds1321_mono_order G S (2*l)) : ds1321_mono_order G S (2*(l-1)) := by
  by_cases odd : ds1321_mono_order G S (2*(l-1)+1)
  · exact ds1321_shrink_odd (l-1) (by omega) odd
  have work (K : SimpleGraph V) (Z : Fin (2*l) ↪ V) (inside : ∀ i, Z i∈S)
      (one : ds1321_chords K Z 1) (odd : ¬ds1321_mono_order K S (2*(l-1)+1)) :
      ds1321_mono_order K S (2*(l-1)) := by
    by_contra none
    have two : ds1321_chords Kᶜ Z 2 := ds1321_missing_chord Z inside odd one one (by omega) (by omega) (by omega) (by omega)
      (ds1321_skip 2) (by ds_pattern) (by ds_pattern) (by ds_pattern)
    have three : ds1321_chords Kᶜ Z 3 := ds1321_missing_chord Z inside none one one (by omega) (by omega) (by omega) (by omega)
      (ds1321_skip 3) (by ds_pattern) (by ds_pattern) (by ds_pattern)
    apply odd
    exact (ds1321_flip_order K _ _).mp (ds1321_from_chords Z inside (by omega) two three
      (ds1321_even_pattern l) (by ds_pattern) (by ds_pattern) (by ds_pattern))
  obtain ⟨Z,inS,c|c⟩ := h
  · exact work G Z inS c odd
  · exact (ds1321_flip_order G _ _).mp (work Gᶜ Z inS c (fun hh => odd ((ds1321_flip_order G _ _).mp hh)))

private theorem ds1321_shorten_to_even {V : Type*} (G : SimpleGraph V) (S : Set V) (k L : ℕ) (hk : 3 ≤ k)
    (long : 2*k ≤ L) (existsLong : ds1321_mono_order G S L) : ds1321_mono_order G S (2*k) := by
  have ev (l : ℕ) (h : k ≤ l) (cycle : ds1321_mono_order G S (2*l)) : ds1321_mono_order G S (2*k) := by
    induction l, h using Nat.le_induction with
    | base => exact cycle
    | succ l hl ih => exact ih (ds1321_shrink_even (l+1) (by omega) cycle)
  by_cases even : L%2=0
  · exact ev (L/2) (by omega) (by rwa [show 2*(L/2)=L by omega])
  · have h : ds1321_mono_order G S (2*(L/2)+1) := by rwa [show 2*(L/2)+1=L by omega]
    exact ev (L/2) (by omega) (ds1321_shrink_odd (L/2) (by omega) h)

private inductive ds1321_cert_tree where
  | leaf (i : ℕ) | fork (e : ℕ) (blue red : ds1321_cert_tree)

private abbrev ds1321_cert_literal := ℕ × Bool
private abbrev ds1321_cert_word := Bool × List ℕ

private def ds1321_cert_edge (a b : ℕ) : ℕ := 16*(min a b)+max a b

private def ds1321_cert_next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val+1<n then i.val+1 else 0,by have h := i.isLt; split <;> omega⟩

private def ds1321_cert_edges (p : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (p.length-1) =>
    ds1321_cert_edge (p.get ⟨i.val,by have h := i.isLt; omega⟩)
      (p.get ⟨i.val+1,by have h := i.isLt; omega⟩))

private def ds1321_cert_guards (cyclic : Bool) (bridge : Option ℕ) (w : ds1321_cert_word) : List ds1321_cert_literal :=
  let es := if cyclic then List.ofFn (fun i : Fin w.2.length =>
      ds1321_cert_edge (w.2.get i) (w.2.get (ds1321_cert_next i)))
    else ds1321_cert_edges w.2
  (es.filter (fun e => !(w.1 && decide (some e=bridge)))).map (fun e => (e,w.1))

private def ds1321_cert_valid (accepts : ds1321_cert_word → Bool) (guards : ds1321_cert_word → List ds1321_cert_literal)
    (W : Array ds1321_cert_word) (A : List ds1321_cert_literal) : ds1321_cert_tree → Bool
  | .leaf i => match W[i]? with
    | some w => accepts w && (guards w).all (fun l => decide (l∈A))
    | none => false
  | .fork e b r => ds1321_cert_valid accepts guards W ((e,false)::A) b &&
                    ds1321_cert_valid accepts guards W ((e,true)::A) r

private theorem ds1321_cert_sound (accepts : ds1321_cert_word → Bool) (guards : ds1321_cert_word → List ds1321_cert_literal)
    (W : Array ds1321_cert_word) (A : List ds1321_cert_literal) (T : ds1321_cert_tree)
    (check : ds1321_cert_valid accepts guards W A T=true) (red : ℕ → Bool)
    (fixed : ∀ l∈A, red l.1=l.2) :
    ∃ w : ds1321_cert_word, accepts w=true ∧ ∀ l∈guards w, red l.1=l.2 := by
  induction T generalizing A with
  | leaf i =>
    simp only [ds1321_cert_valid] at check
    split at check
    next w eq =>
      obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp check
      exact ⟨w,ok,fun l hl => fixed l (of_decide_eq_true ((List.all_eq_true.mp all) l hl))⟩
    next => contradiction
  | fork e b r ib ir =>
    obtain ⟨cb,cr⟩ := Bool.and_eq_true_iff.mp check
    cases h : red e
    · apply ib ((e,false)::A) cb
      intro l hl; rcases List.mem_cons.mp hl with rfl|hl
      · exact h
      · exact fixed l hl
    · apply ir ((e,true)::A) cr
      intro l hl; rcases List.mem_cons.mp hl with rfl|hl
      · exact h
      · exact fixed l hl

private def ds1321_cert_base_shape (n low : ℕ) (w : ds1321_cert_word) : Bool :=
  decide (w.2.Nodup ∧ low≤w.2.length) && w.2.all (fun i => decide (i<n))

private def ds1321_cert_closing (g : ℕ) (stretch : Bool) (w : ds1321_cert_word) : Bool :=
  let path := w.2
  decide (path.Nodup ∧ path.head?=some 0 ∧ path.getLast?=some (g+1)) &&
  path.all (fun i => decide (i<g+5)) &&
  if w.1 then decide (g+3 ≤ path.length) && (!stretch || decide (ds1321_cert_edge 2 3∈ds1321_cert_edges path))
  else decide (path.length=7 ∨ (g=3 ∧ path.length=6))

private def ds1321_cert_growing (h last bound : ℕ) (single : Bool) (w : ds1321_cert_word) : Bool :=
  let p := w.2
  decide p.Nodup && p.all (fun i => decide (i<last+5)) &&
  if w.1 then
    match p.head?,p.getLast? with
    | some i,some j => decide (i<j ∧ j≤last ∧ j+2 ≤ i+p.length) &&
        p.all (fun x => decide (i≤x ∧ x≤j ∨ last<x))
    | _,_ => false
  else
    if single then match p with
      | [u,x,v,y,w] => decide (last<u ∧ last<v ∧ last<w ∧ x<y ∧ y≤x+2 ∧ y≤last)
      | _ => false
    else match p with
      | [s,u,x,v,y,w] => decide (s=h ∧ last<u ∧ last<v ∧ last<w ∧
          h<x ∧ x≤h+2 ∧ x<y ∧ y≤x+2 ∧ y≤bound)
      | _ => false

private def ds1321_certificate_base0_words : Array ds1321_cert_word := #[
  (true,[0,1,3]),
  (false,[0,1,3]),
  (true,[0,1,4]),
  (false,[0,1,4]),
  (true,[0,1,5]),
  (false,[0,1,5]),
  (true,[0,2,3]),
  (false,[0,2,3]),
  (true,[0,2,4]),
  (false,[0,2,4]),
  (true,[0,2,5]),
  (false,[0,2,5]),
  (true,[0,3,4]),
  (false,[0,3,4]),
  (true,[0,3,5]),
  (false,[0,3,5]),
  (true,[0,4,5]),
  (false,[0,4,5]),
  (true,[1,2,3]),
  (false,[1,2,3]),
  (true,[1,2,4]),
  (false,[1,2,4]),
  (true,[1,2,5]),
  (false,[1,2,5]),
  (true,[1,3,4]),
  (false,[1,3,4]),
  (true,[1,3,5]),
  (false,[1,3,5]),
  (true,[1,4,5]),
  (false,[1,4,5]),
  (true,[2,3,4]),
  (false,[2,3,4]),
  (true,[2,3,5]),
  (false,[2,3,5]),
  (true,[2,4,5]),
  (false,[2,4,5]),
  (true,[3,4,5]),
  (false,[3,4,5])
]
private def ds1321_certificate_base0_tree : ds1321_cert_tree := (.fork 69 (.fork 4 (.fork 5 (.leaf 17) (.fork 53 (.fork 52 (.leaf 37) (.fork 35 (.fork 37 (.leaf 33) (.fork 2 (.fork 3 (.leaf 7) (.fork 36 (.leaf 9) (.fork 20 (.fork 1 (.leaf 3) (.fork 21 (.leaf 29) (.leaf 4))) (.fork 19 (.fork 18 (.leaf 19) (.leaf 20)) (.leaf 24))))) (.leaf 10))) (.fork 36 (.fork 2 (.leaf 9) (.fork 37 (.leaf 35) (.leaf 10))) (.leaf 30)))) (.fork 3 (.fork 52 (.leaf 13) (.fork 37 (.fork 36 (.leaf 35) (.fork 35 (.fork 2 (.leaf 7) (.fork 21 (.fork 18 (.leaf 23) (.fork 20 (.leaf 29) (.leaf 20))) (.fork 19 (.fork 1 (.leaf 1) (.leaf 4)) (.leaf 26)))) (.leaf 30))) (.fork 35 (.fork 2 (.leaf 7) (.leaf 10)) (.leaf 32)))) (.leaf 14)))) (.fork 3 (.fork 36 (.fork 37 (.leaf 35) (.fork 53 (.fork 5 (.leaf 15) (.fork 2 (.fork 35 (.leaf 7) (.fork 52 (.leaf 37) (.fork 20 (.fork 18 (.leaf 21) (.fork 21 (.leaf 29) (.leaf 22))) (.fork 19 (.fork 1 (.leaf 1) (.leaf 2)) (.leaf 24))))) (.leaf 10))) (.fork 35 (.fork 2 (.leaf 7) (.fork 5 (.fork 52 (.leaf 31) (.fork 21 (.fork 1 (.leaf 5) (.fork 20 (.leaf 29) (.leaf 2))) (.fork 19 (.fork 18 (.leaf 19) (.leaf 22)) (.leaf 26)))) (.leaf 10))) (.leaf 32)))) (.fork 2 (.fork 35 (.leaf 7) (.fork 52 (.fork 53 (.leaf 37) (.fork 37 (.fork 5 (.leaf 11) (.fork 21 (.fork 18 (.leaf 23) (.fork 20 (.leaf 29) (.leaf 20))) (.fork 19 (.fork 1 (.leaf 1) (.leaf 4)) (.leaf 26)))) (.leaf 32))) (.leaf 30))) (.leaf 8))) (.fork 52 (.fork 53 (.leaf 37) (.fork 5 (.fork 37 (.fork 2 (.leaf 11) (.fork 36 (.leaf 35) (.leaf 8))) (.fork 35 (.fork 36 (.leaf 31) (.fork 2 (.fork 21 (.fork 1 (.leaf 5) (.fork 20 (.leaf 29) (.leaf 2))) (.fork 19 (.fork 18 (.leaf 19) (.leaf 22)) (.leaf 26))) (.leaf 8))) (.leaf 32))) (.leaf 14))) (.leaf 12)))) (.fork 53 (.fork 36 (.fork 21 (.fork 19 (.leaf 27) (.fork 4 (.fork 2 (.leaf 9) (.fork 52 (.fork 3 (.leaf 13) (.fork 35 (.leaf 31) (.leaf 6))) (.fork 20 (.fork 1 (.leaf 3) (.fork 3 (.fork 5 (.leaf 15) (.fork 37 (.fork 18 (.leaf 21) (.fork 35 (.leaf 33) (.leaf 18))) (.leaf 10))) (.leaf 0))) (.leaf 24)))) (.fork 5 (.fork 1 (.leaf 5) (.fork 20 (.fork 3 (.leaf 15) (.leaf 0)) (.leaf 2))) (.leaf 16)))) (.fork 20 (.fork 18 (.leaf 21) (.fork 37 (.fork 35 (.leaf 33) (.fork 19 (.fork 52 (.leaf 25) (.fork 5 (.fork 2 (.leaf 11) (.fork 3 (.leaf 15) (.leaf 6))) (.fork 4 (.fork 1 (.leaf 3) (.leaf 4)) (.leaf 16)))) (.leaf 18))) (.leaf 22))) (.leaf 28))) (.fork 37 (.fork 35 (.leaf 33) (.fork 52 (.fork 21 (.fork 18 (.leaf 23) (.fork 20 (.fork 19 (.leaf 25) (.leaf 18)) (.leaf 20))) (.fork 20 (.fork 19 (.leaf 25) (.fork 18 (.fork 5 (.fork 2 (.leaf 11) (.fork 4 (.fork 3 (.leaf 13) (.leaf 6)) (.leaf 8))) (.fork 4 (.fork 1 (.leaf 3) (.leaf 4)) (.leaf 16))) (.leaf 18))) (.leaf 28))) (.leaf 30))) (.leaf 34))) (.fork 52 (.fork 37 (.fork 20 (.fork 19 (.leaf 25) (.fork 21 (.fork 18 (.leaf 23) (.fork 35 (.fork 36 (.leaf 31) (.fork 5 (.fork 1 (.leaf 5) (.fork 3 (.fork 2 (.leaf 7) (.fork 4 (.leaf 13) (.leaf 8))) (.leaf 0))) (.fork 4 (.fork 3 (.leaf 13) (.leaf 14)) (.leaf 16)))) (.leaf 18))) (.leaf 26))) (.fork 21 (.fork 18 (.leaf 23) (.fork 36 (.fork 35 (.leaf 31) (.fork 19 (.fork 5 (.fork 1 (.leaf 5) (.fork 4 (.fork 2 (.leaf 9) (.fork 3 (.leaf 13) (.leaf 6))) (.leaf 2))) (.fork 4 (.fork 3 (.leaf 13) (.leaf 14)) (.leaf 16))) (.leaf 18))) (.leaf 20))) (.leaf 28))) (.fork 36 (.fork 35 (.leaf 31) (.leaf 32)) (.leaf 34))) (.leaf 36))))

private theorem ds1321_certificate_base0 (red : ℕ → Bool) (fixed : ∀ l∈([] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_base_shape 6 3) w=true ∧ ∀ l∈(ds1321_cert_guards true none) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_base_shape 6 3) (ds1321_cert_guards true none) ds1321_certificate_base0_words [] ds1321_certificate_base0_tree _ red fixed
  decide

private def ds1321_certificate_base3_words : Array ds1321_cert_word := #[
  (true,[0,1,2,3]),
  (true,[0,1,3,2]),
  (true,[0,2,1,3]),
  (true,[0,1,2,4]),
  (true,[0,1,4,2]),
  (true,[0,2,1,4]),
  (true,[0,1,2,5]),
  (true,[0,1,5,2]),
  (true,[0,2,1,5]),
  (true,[0,1,2,6]),
  (true,[0,1,6,2]),
  (true,[0,1,2,7]),
  (true,[0,1,7,2]),
  (true,[0,2,1,7]),
  (false,[0,3,1,4]),
  (false,[0,3,1,5]),
  (false,[0,4,1,5]),
  (false,[0,5,1,7]),
  (false,[0,6,1,7]),
  (false,[0,3,2,4]),
  (false,[0,3,2,5]),
  (false,[0,3,2,7]),
  (false,[0,4,2,5]),
  (false,[0,4,2,7]),
  (false,[0,5,2,7]),
  (true,[0,2,7,6]),
  (false,[1,3,2,4]),
  (false,[1,3,2,5]),
  (false,[1,3,2,7]),
  (false,[1,4,2,5]),
  (false,[1,4,2,7]),
  (false,[1,5,2,7]),
  (true,[1,2,7,6]),
  (false,[0,5,2,6,7]),
  (false,[1,5,2,6,7])
]
private def ds1321_certificate_base3_tree : ds1321_cert_tree := (.fork 39 (.fork 38 (.fork 37 (.fork 36 (.fork 35 (.fork 23 (.fork 19 (.leaf 28) (.fork 3 (.fork 4 (.leaf 19) (.fork 20 (.leaf 30) (.leaf 5))) (.leaf 2))) (.fork 7 (.fork 3 (.leaf 21) (.fork 19 (.fork 4 (.leaf 23) (.fork 20 (.leaf 26) (.leaf 5))) (.leaf 2))) (.leaf 13))) (.fork 19 (.fork 3 (.fork 23 (.fork 20 (.leaf 30) (.fork 4 (.fork 5 (.leaf 22) (.fork 21 (.leaf 31) (.leaf 8))) (.leaf 5))) (.fork 7 (.fork 4 (.leaf 23) (.fork 20 (.fork 5 (.leaf 24) (.fork 21 (.leaf 29) (.leaf 8))) (.leaf 5))) (.leaf 13))) (.leaf 0)) (.leaf 1))) (.fork 20 (.fork 4 (.fork 35 (.fork 23 (.fork 19 (.leaf 28) (.fork 3 (.fork 5 (.leaf 20) (.fork 21 (.leaf 31) (.leaf 8))) (.leaf 2))) (.fork 7 (.fork 3 (.leaf 21) (.fork 19 (.fork 5 (.leaf 24) (.fork 21 (.leaf 27) (.leaf 8))) (.leaf 2))) (.leaf 13))) (.fork 19 (.fork 3 (.leaf 14) (.leaf 0)) (.leaf 1))) (.leaf 3)) (.leaf 4))) (.fork 21 (.fork 5 (.fork 36 (.fork 35 (.fork 23 (.fork 7 (.leaf 17) (.fork 19 (.leaf 28) (.fork 3 (.fork 4 (.leaf 19) (.fork 20 (.leaf 30) (.leaf 5))) (.leaf 2)))) (.fork 7 (.fork 3 (.leaf 21) (.fork 19 (.fork 4 (.leaf 23) (.fork 20 (.leaf 26) (.leaf 5))) (.leaf 2))) (.leaf 13))) (.fork 19 (.fork 3 (.leaf 15) (.leaf 0)) (.leaf 1))) (.fork 20 (.fork 4 (.leaf 16) (.leaf 3)) (.leaf 4))) (.leaf 6)) (.leaf 7))) (.fork 22 (.fork 6 (.fork 37 (.fork 36 (.fork 35 (.fork 23 (.fork 7 (.leaf 18) (.fork 19 (.leaf 28) (.fork 3 (.fork 4 (.leaf 19) (.fork 20 (.leaf 30) (.leaf 5))) (.leaf 2)))) (.fork 7 (.fork 3 (.leaf 21) (.fork 19 (.fork 4 (.leaf 23) (.fork 20 (.leaf 26) (.leaf 5))) (.leaf 2))) (.leaf 13))) (.fork 19 (.fork 3 (.fork 23 (.fork 7 (.leaf 18) (.fork 20 (.leaf 30) (.fork 4 (.fork 5 (.leaf 22) (.fork 21 (.leaf 31) (.leaf 8))) (.leaf 5)))) (.fork 7 (.fork 4 (.leaf 23) (.fork 20 (.fork 5 (.leaf 24) (.fork 21 (.leaf 29) (.leaf 8))) (.leaf 5))) (.leaf 13))) (.leaf 0)) (.leaf 1))) (.fork 20 (.fork 4 (.fork 35 (.fork 23 (.fork 7 (.leaf 18) (.fork 19 (.leaf 28) (.fork 3 (.fork 5 (.leaf 20) (.fork 21 (.leaf 31) (.leaf 8))) (.leaf 2)))) (.fork 7 (.fork 3 (.leaf 21) (.fork 19 (.fork 5 (.leaf 24) (.fork 21 (.leaf 27) (.leaf 8))) (.leaf 2))) (.leaf 13))) (.fork 19 (.fork 3 (.leaf 14) (.leaf 0)) (.leaf 1))) (.leaf 3)) (.leaf 4))) (.fork 21 (.fork 5 (.fork 36 (.fork 35 (.fork 23 (.fork 7 (.leaf 17) (.fork 19 (.leaf 28) (.fork 3 (.fork 4 (.leaf 19) (.fork 20 (.leaf 30) (.leaf 5))) (.leaf 2)))) (.fork 7 (.fork 3 (.leaf 21) (.fork 19 (.fork 4 (.leaf 23) (.fork 20 (.leaf 26) (.leaf 5))) (.leaf 2))) (.leaf 13))) (.fork 19 (.fork 3 (.leaf 15) (.leaf 0)) (.leaf 1))) (.fork 20 (.fork 4 (.leaf 16) (.leaf 3)) (.leaf 4))) (.leaf 6)) (.leaf 7))) (.leaf 9)) (.leaf 10))) (.fork 23 (.fork 7 (.fork 38 (.fork 37 (.fork 36 (.fork 35 (.fork 21 (.fork 5 (.leaf 17) (.fork 19 (.leaf 27) (.fork 3 (.fork 4 (.leaf 19) (.fork 20 (.leaf 29) (.leaf 5))) (.leaf 2)))) (.fork 5 (.fork 3 (.leaf 20) (.fork 19 (.fork 4 (.leaf 22) (.fork 20 (.leaf 26) (.leaf 5))) (.leaf 2))) (.leaf 8))) (.fork 19 (.fork 3 (.fork 21 (.fork 5 (.leaf 15) (.fork 20 (.leaf 29) (.fork 4 (.fork 103 (.leaf 34) (.fork 22 (.fork 6 (.leaf 18) (.leaf 25)) (.leaf 32))) (.leaf 5)))) (.fork 5 (.fork 4 (.leaf 22) (.fork 20 (.fork 103 (.leaf 33) (.fork 22 (.fork 6 (.leaf 18) (.leaf 25)) (.leaf 32))) (.leaf 5))) (.leaf 8))) (.leaf 0)) (.leaf 1))) (.fork 20 (.fork 4 (.fork 19 (.fork 3 (.leaf 14) (.fork 35 (.fork 21 (.leaf 27) (.fork 5 (.fork 103 (.leaf 33) (.fork 22 (.fork 6 (.leaf 18) (.leaf 25)) (.leaf 32))) (.leaf 8))) (.leaf 0))) (.fork 35 (.fork 3 (.fork 5 (.leaf 20) (.fork 21 (.fork 103 (.leaf 34) (.fork 22 (.fork 6 (.leaf 18) (.leaf 25)) (.leaf 32))) (.leaf 8))) (.leaf 2)) (.leaf 1))) (.leaf 3)) (.leaf 4))) (.fork 21 (.fork 5 (.leaf 17) (.leaf 6)) (.leaf 7))) (.fork 22 (.fork 6 (.leaf 18) (.leaf 9)) (.leaf 10))) (.leaf 11)) (.leaf 12)))

private theorem ds1321_certificate_base3 (red : ℕ → Bool) (fixed : ∀ l∈([(1,true),(18,true),(2,true)] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_base_shape 8 4) w=true ∧ ∀ l∈(ds1321_cert_guards true none) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_base_shape 8 4) (ds1321_cert_guards true none) ds1321_certificate_base3_words [(1,true),(18,true),(2,true)] ds1321_certificate_base3_tree _ red fixed
  decide

private def ds1321_certificate_base4_words : Array ds1321_cert_word := #[
  (true,[0,1,2,3,4]),
  (true,[0,1,2,4,3]),
  (true,[0,1,4,2,3]),
  (true,[0,3,2,1,4]),
  (true,[0,1,2,3,5]),
  (true,[0,1,2,5,3]),
  (true,[0,1,3,2,5]),
  (true,[0,1,5,2,3]),
  (true,[0,1,5,3,2]),
  (true,[0,3,2,1,5]),
  (true,[0,1,2,3,6]),
  (true,[0,1,2,6,3]),
  (true,[0,1,3,2,6]),
  (true,[0,1,6,2,3]),
  (true,[0,3,2,1,6]),
  (true,[0,1,2,3,7]),
  (true,[0,1,2,7,3]),
  (true,[0,1,7,2,3]),
  (true,[0,1,7,3,2]),
  (true,[0,3,2,1,7]),
  (true,[0,1,2,6,4]),
  (true,[0,1,2,7,4]),
  (true,[0,1,2,6,5]),
  (true,[0,1,2,7,5]),
  (true,[0,1,5,6,3]),
  (true,[0,1,5,7,3]),
  (true,[0,1,7,5,3]),
  (true,[0,1,6,7,3]),
  (false,[0,5,1,7,6]),
  (false,[0,6,5,1,7]),
  (false,[0,5,2,4,6]),
  (false,[0,2,5,7,4]),
  (false,[0,4,7,2,5]),
  (false,[0,2,7,6,5]),
  (false,[0,5,2,6,7]),
  (false,[0,6,2,5,7]),
  (false,[0,4,3,7,5]),
  (false,[0,4,7,3,5]),
  (false,[0,5,3,6,7]),
  (false,[1,4,3,5,6]),
  (false,[1,5,3,4,6]),
  (false,[1,4,3,6,7]),
  (false,[1,4,3,7,6]),
  (false,[1,6,3,4,7]),
  (false,[1,3,6,7,5]),
  (false,[1,3,7,6,5]),
  (false,[1,5,7,3,6]),
  (false,[2,4,5,3,7]),
  (false,[2,5,4,3,7]),
  (false,[2,6,4,3,7]),
  (false,[2,5,3,6,7]),
  (false,[2,5,3,7,6]),
  (false,[2,5,6,3,7]),
  (false,[2,6,3,5,7]),
  (false,[2,6,5,3,7]),
  (true,[0,1,2,3,5,4]),
  (true,[0,1,2,5,4,3]),
  (true,[0,1,2,3,6,4]),
  (true,[0,1,2,4,6,3]),
  (true,[0,1,4,6,2,3]),
  (true,[0,1,6,3,2,4]),
  (true,[0,1,2,7,4,3]),
  (true,[0,1,4,7,2,3]),
  (true,[0,3,2,1,4,7]),
  (true,[0,1,2,5,6,3]),
  (true,[0,1,2,6,5,3]),
  (true,[0,1,5,6,2,3]),
  (true,[0,1,2,3,7,5]),
  (true,[0,1,2,7,5,3]),
  (true,[0,1,7,3,2,5]),
  (true,[0,1,7,5,2,3]),
  (true,[0,3,2,1,5,7]),
  (true,[0,1,2,3,6,7]),
  (true,[0,1,2,3,7,6]),
  (true,[0,1,2,6,7,3]),
  (true,[0,1,6,7,2,3]),
  (false,[0,4,1,7,2,5]),
  (false,[0,5,1,6,2,7]),
  (false,[0,4,1,6,3,5]),
  (true,[0,1,4,7,5,3]),
  (false,[0,4,2,5,3,7]),
  (false,[0,5,2,6,3,7]),
  (false,[1,4,3,6,2,5]),
  (false,[1,5,3,6,2,7])
]
private def ds1321_certificate_base4_tree : ds1321_cert_tree := (.fork 55 (.fork 38 (.fork 54 (.fork 53 (.fork 52 (.fork 39 (.fork 70 (.leaf 49) (.fork 87 (.leaf 53) (.fork 86 (.leaf 54) (.fork 37 (.fork 103 (.leaf 51) (.fork 69 (.leaf 48) (.fork 20 (.fork 21 (.leaf 82) (.fork 5 (.fork 7 (.leaf 81) (.leaf 71)) (.leaf 9))) (.fork 36 (.fork 4 (.fork 7 (.leaf 80) (.fork 23 (.fork 21 (.leaf 83) (.leaf 71)) (.leaf 19))) (.leaf 3)) (.leaf 2))))) (.fork 21 (.fork 23 (.leaf 83) (.leaf 70)) (.leaf 7)))))) (.fork 23 (.fork 21 (.fork 20 (.fork 103 (.leaf 41) (.fork 22 (.fork 86 (.leaf 39) (.fork 70 (.leaf 40) (.fork 87 (.leaf 46) (.fork 5 (.fork 71 (.leaf 43) (.fork 4 (.leaf 78) (.leaf 21))) (.leaf 23))))) (.leaf 75))) (.fork 36 (.fork 4 (.fork 71 (.fork 5 (.leaf 37) (.fork 87 (.fork 22 (.leaf 46) (.fork 6 (.fork 103 (.fork 19 (.leaf 44) (.fork 37 (.leaf 51) (.leaf 6))) (.leaf 75)) (.leaf 14))) (.leaf 23))) (.leaf 62)) (.leaf 3)) (.leaf 2))) (.fork 37 (.fork 5 (.fork 103 (.leaf 51) (.fork 22 (.fork 71 (.leaf 43) (.fork 20 (.fork 4 (.leaf 78) (.leaf 21)) (.leaf 62))) (.leaf 75))) (.leaf 9)) (.leaf 7))) (.leaf 17))) (.fork 36 (.fork 4 (.fork 39 (.fork 69 (.leaf 47) (.fork 37 (.fork 103 (.leaf 51) (.fork 86 (.leaf 52) (.fork 87 (.leaf 53) (.fork 7 (.leaf 80) (.fork 23 (.fork 21 (.leaf 83) (.leaf 71)) (.leaf 19)))))) (.leaf 56))) (.fork 23 (.fork 71 (.fork 5 (.leaf 37) (.fork 21 (.fork 87 (.fork 22 (.leaf 46) (.fork 6 (.fork 103 (.fork 19 (.leaf 44) (.fork 37 (.leaf 51) (.leaf 6))) (.leaf 75)) (.leaf 14))) (.leaf 23)) (.leaf 9))) (.leaf 61)) (.leaf 17))) (.leaf 0)) (.leaf 1))) (.fork 37 (.fork 5 (.fork 7 (.leaf 81) (.fork 23 (.fork 52 (.fork 20 (.fork 103 (.leaf 41) (.fork 21 (.leaf 82) (.fork 87 (.fork 2 (.fork 4 (.leaf 36) (.fork 69 (.fork 39 (.leaf 48) (.fork 22 (.fork 71 (.leaf 43) (.leaf 21)) (.leaf 75))) (.leaf 55))) (.leaf 8)) (.leaf 71)))) (.fork 36 (.fork 4 (.fork 71 (.fork 39 (.leaf 32) (.fork 87 (.leaf 36) (.leaf 68))) (.leaf 63)) (.leaf 3)) (.leaf 2))) (.fork 36 (.fork 4 (.fork 22 (.fork 39 (.fork 71 (.leaf 32) (.fork 20 (.leaf 76) (.leaf 63))) (.fork 87 (.fork 71 (.fork 2 (.leaf 31) (.fork 21 (.leaf 46) (.leaf 8))) (.leaf 61)) (.leaf 68))) (.fork 6 (.fork 70 (.leaf 30) (.fork 39 (.fork 71 (.leaf 32) (.fork 20 (.leaf 76) (.leaf 63))) (.fork 103 (.fork 87 (.fork 71 (.fork 2 (.leaf 31) (.fork 21 (.leaf 28) (.leaf 8))) (.leaf 61)) (.leaf 68)) (.leaf 75)))) (.leaf 14))) (.leaf 0)) (.leaf 1))) (.leaf 19))) (.leaf 4)) (.leaf 5))) (.fork 6 (.fork 53 (.fork 52 (.fork 39 (.fork 70 (.leaf 49) (.fork 36 (.fork 4 (.fork 69 (.leaf 47) (.fork 86 (.leaf 54) (.fork 37 (.fork 21 (.fork 103 (.leaf 51) (.fork 7 (.leaf 80) (.leaf 72))) (.leaf 24)) (.leaf 64)))) (.leaf 57)) (.leaf 58))) (.fork 23 (.fork 37 (.fork 103 (.leaf 51) (.fork 7 (.fork 22 (.fork 87 (.leaf 35) (.fork 5 (.fork 36 (.fork 70 (.leaf 30) (.fork 4 (.leaf 80) (.leaf 57))) (.fork 20 (.fork 70 (.fork 86 (.leaf 39) (.fork 21 (.leaf 40) (.leaf 24))) (.leaf 58)) (.leaf 2))) (.leaf 23))) (.leaf 75)) (.leaf 72))) (.fork 21 (.fork 86 (.fork 7 (.leaf 29) (.fork 103 (.fork 5 (.leaf 28) (.fork 87 (.fork 19 (.leaf 45) (.leaf 6)) (.leaf 23))) (.leaf 72))) (.leaf 64)) (.leaf 7))) (.leaf 17))) (.fork 36 (.fork 4 (.fork 39 (.fork 69 (.leaf 47) (.fork 37 (.fork 103 (.leaf 51) (.fork 7 (.leaf 80) (.leaf 72))) (.leaf 56))) (.fork 23 (.fork 71 (.fork 5 (.leaf 37) (.fork 21 (.fork 87 (.fork 103 (.fork 37 (.leaf 51) (.fork 86 (.fork 69 (.fork 19 (.leaf 45) (.leaf 6)) (.leaf 56)) (.leaf 64))) (.fork 7 (.fork 22 (.fork 86 (.leaf 29) (.fork 37 (.leaf 35) (.leaf 64))) (.leaf 75)) (.leaf 72))) (.leaf 23)) (.leaf 9))) (.leaf 61)) (.leaf 17))) (.leaf 0)) (.leaf 1))) (.fork 37 (.fork 5 (.fork 52 (.fork 39 (.fork 69 (.leaf 48) (.fork 4 (.fork 71 (.leaf 32) (.fork 87 (.leaf 36) (.fork 23 (.fork 20 (.leaf 76) (.leaf 79)) (.leaf 26)))) (.leaf 55))) (.fork 23 (.fork 87 (.fork 4 (.leaf 36) (.fork 20 (.fork 71 (.fork 70 (.fork 69 (.fork 36 (.leaf 30) (.fork 22 (.fork 7 (.leaf 35) (.fork 103 (.leaf 42) (.leaf 72))) (.leaf 60))) (.leaf 55)) (.leaf 57)) (.leaf 21)) (.leaf 3))) (.leaf 68)) (.leaf 17))) (.fork 36 (.fork 4 (.fork 70 (.leaf 30) (.fork 39 (.fork 71 (.leaf 32) (.fork 7 (.fork 103 (.leaf 34) (.fork 87 (.leaf 35) (.fork 23 (.fork 20 (.leaf 76) (.leaf 79)) (.leaf 26)))) (.fork 23 (.fork 103 (.fork 20 (.leaf 76) (.leaf 63)) (.leaf 72)) (.leaf 19)))) (.fork 23 (.fork 87 (.fork 71 (.fork 2 (.leaf 31) (.fork 21 (.fork 103 (.leaf 28) (.fork 7 (.leaf 35) (.leaf 72))) (.leaf 8))) (.leaf 61)) (.leaf 68)) (.leaf 17)))) (.leaf 0)) (.leaf 1))) (.leaf 4)) (.leaf 5))) (.leaf 10))) (.fork 54 (.fork 22 (.fork 53 (.fork 52 (.fork 39 (.fork 37 (.fork 69 (.leaf 48) (.fork 103 (.leaf 50) (.fork 86 (.leaf 52) (.fork 21 (.fork 5 (.fork 70 (.leaf 40) (.fork 20 (.fork 4 (.leaf 78) (.leaf 20)) (.leaf 59))) (.leaf 22)) (.leaf 66))))) (.fork 21 (.fork 70 (.leaf 40) (.fork 20 (.fork 4 (.fork 86 (.leaf 39) (.fork 5 (.leaf 78) (.leaf 22))) (.leaf 20)) (.leaf 59))) (.leaf 7))) (.fork 23 (.fork 71 (.leaf 43) (.fork 20 (.fork 4 (.fork 86 (.leaf 39) (.fork 21 (.fork 5 (.leaf 78) (.leaf 22)) (.leaf 66))) (.leaf 21)) (.leaf 62))) (.leaf 17))) (.fork 36 (.fork 4 (.fork 39 (.fork 69 (.leaf 47) (.fork 37 (.fork 103 (.leaf 50) (.fork 86 (.leaf 52) (.fork 21 (.fork 5 (.fork 71 (.leaf 32) (.fork 87 (.leaf 46) (.fork 20 (.leaf 78) (.fork 7 (.leaf 80) (.leaf 63))))) (.leaf 22)) (.leaf 66)))) (.leaf 56))) (.fork 23 (.fork 71 (.fork 5 (.leaf 37) (.fork 21 (.fork 87 (.leaf 46) (.leaf 23)) (.leaf 9))) (.leaf 61)) (.leaf 17))) (.leaf 0)) (.leaf 1))) (.fork 37 (.fork 5 (.fork 86 (.fork 39 (.leaf 52) (.fork 23 (.fork 87 (.fork 21 (.leaf 46) (.fork 2 (.fork 52 (.fork 4 (.leaf 36) (.fork 20 (.fork 71 (.leaf 43) (.leaf 21)) (.leaf 3))) (.fork 36 (.fork 4 (.fork 71 (.leaf 31) (.leaf 61)) (.leaf 0)) (.leaf 1))) (.leaf 8))) (.leaf 68)) (.leaf 17))) (.leaf 65)) (.leaf 4)) (.leaf 5))) (.leaf 13)) (.leaf 11))) (.fork 39 (.fork 7 (.fork 38 (.fork 54 (.fork 37 (.fork 5 (.fork 103 (.leaf 34) (.fork 22 (.fork 6 (.fork 87 (.leaf 35) (.fork 21 (.leaf 77) (.leaf 25))) (.leaf 73)) (.leaf 27))) (.fork 53 (.fork 21 (.fork 87 (.leaf 53) (.leaf 67)) (.leaf 9)) (.leaf 4))) (.fork 53 (.fork 21 (.fork 87 (.leaf 53) (.fork 5 (.fork 23 (.leaf 83) (.leaf 70)) (.leaf 67))) (.leaf 7)) (.leaf 5))) (.fork 6 (.fork 37 (.fork 87 (.leaf 35) (.fork 21 (.fork 5 (.fork 103 (.leaf 34) (.fork 22 (.leaf 77) (.leaf 27))) (.leaf 67)) (.leaf 25))) (.fork 53 (.fork 21 (.fork 86 (.fork 23 (.leaf 29) (.fork 87 (.fork 2 (.fork 5 (.fork 103 (.leaf 33) (.fork 22 (.leaf 77) (.leaf 27))) (.leaf 69)) (.leaf 18)) (.leaf 70))) (.leaf 64)) (.leaf 7)) (.leaf 5))) (.leaf 10))) (.fork 54 (.fork 22 (.fork 103 (.fork 53 (.fork 5 (.leaf 38) (.fork 21 (.fork 87 (.fork 86 (.fork 19 (.leaf 44) (.fork 6 (.fork 37 (.leaf 50) (.leaf 6)) (.leaf 12))) (.leaf 22)) (.leaf 67)) (.leaf 9))) (.fork 37 (.fork 5 (.fork 86 (.fork 2 (.leaf 33) (.fork 23 (.fork 21 (.fork 6 (.leaf 28) (.fork 19 (.fork 87 (.leaf 44) (.fork 52 (.fork 20 (.leaf 41) (.fork 36 (.fork 4 (.fork 70 (.fork 71 (.leaf 32) (.leaf 79)) (.leaf 59)) (.leaf 3)) (.leaf 2))) (.fork 36 (.fork 4 (.fork 71 (.leaf 32) (.fork 20 (.leaf 76) (.leaf 79))) (.leaf 0)) (.leaf 1)))) (.leaf 12))) (.leaf 8)) (.leaf 18))) (.leaf 65)) (.leaf 4)) (.leaf 5))) (.leaf 74)) (.leaf 13)) (.leaf 11))) (.leaf 15)) (.leaf 16)))

private theorem ds1321_certificate_base4 (red : ℕ → Bool) (fixed : ∀ l∈([(1,true),(18,true),(35,true),(3,true)] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_base_shape 8 5) w=true ∧ ∀ l∈(ds1321_cert_guards true none) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_base_shape 8 5) (ds1321_cert_guards true none) ds1321_certificate_base4_words [(1,true),(18,true),(35,true),(3,true)] ds1321_certificate_base4_tree _ red fixed
  decide

private def ds1321_certificate_base5_words : Array ds1321_cert_word := #[
  (true,[0,1,2,3,4,5]),
  (true,[0,1,2,3,5,4]),
  (true,[0,1,2,5,3,4]),
  (true,[0,1,3,2,5,4]),
  (true,[0,1,4,3,2,5]),
  (true,[0,1,5,2,3,4]),
  (true,[0,1,5,4,3,2]),
  (true,[0,2,1,5,3,4]),
  (true,[0,3,2,1,5,4]),
  (true,[0,4,1,2,3,5]),
  (true,[0,4,3,1,2,5]),
  (true,[0,4,3,2,1,5]),
  (true,[0,1,2,3,4,6]),
  (true,[0,1,2,3,6,4]),
  (true,[0,1,2,4,3,6]),
  (true,[0,1,2,6,3,4]),
  (true,[0,1,3,2,6,4]),
  (true,[0,1,6,2,3,4]),
  (true,[0,1,6,4,3,2]),
  (true,[0,2,1,6,3,4]),
  (true,[0,3,2,1,6,4]),
  (true,[0,4,3,1,2,6]),
  (true,[0,4,3,2,1,6]),
  (true,[0,1,2,3,4,7]),
  (true,[0,1,2,3,7,4]),
  (true,[0,1,2,4,3,7]),
  (true,[0,1,2,7,3,4]),
  (true,[0,1,2,7,4,3]),
  (true,[0,1,3,2,7,4]),
  (true,[0,1,4,3,2,7]),
  (true,[0,1,7,2,3,4]),
  (true,[0,1,7,4,3,2]),
  (true,[0,2,1,7,3,4]),
  (true,[0,3,2,1,7,4]),
  (true,[0,4,1,2,3,7]),
  (true,[0,4,3,2,1,7]),
  (true,[0,1,2,3,6,5]),
  (true,[0,1,2,3,5,7]),
  (true,[0,1,2,3,7,6]),
  (true,[0,1,2,5,7,4]),
  (true,[0,1,2,6,7,4]),
  (true,[0,1,2,7,6,4]),
  (false,[0,5,1,7,2,6]),
  (false,[0,6,1,5,2,7]),
  (true,[0,1,5,6,3,4]),
  (true,[0,1,7,5,3,4]),
  (true,[0,1,6,7,3,4]),
  (false,[0,3,7,6,1,5]),
  (false,[0,5,3,1,6,7]),
  (false,[0,5,3,1,7,6]),
  (false,[0,5,3,7,1,6]),
  (false,[0,6,3,1,5,7]),
  (false,[0,2,5,7,3,6]),
  (false,[0,2,6,7,3,5]),
  (false,[0,2,7,6,3,5]),
  (false,[0,5,2,6,3,7]),
  (false,[0,2,5,4,6,7]),
  (false,[0,2,7,4,5,6]),
  (false,[0,2,7,4,6,5]),
  (false,[0,5,4,6,2,7]),
  (false,[0,3,5,4,6,7]),
  (false,[0,3,7,4,5,6]),
  (false,[0,3,7,4,6,5]),
  (false,[0,5,3,7,4,6]),
  (true,[1,2,3,4,6,7]),
  (false,[1,4,5,2,6,7]),
  (false,[1,4,6,2,7,5]),
  (false,[1,5,2,4,6,7]),
  (false,[1,5,2,4,7,6]),
  (false,[1,5,2,7,4,6]),
  (false,[1,6,2,5,4,7]),
  (false,[1,3,5,4,7,6]),
  (false,[1,3,7,4,5,6]),
  (false,[1,3,7,4,6,5]),
  (false,[1,5,3,6,4,7]),
  (false,[1,5,4,6,3,7]),
  (false,[1,5,4,7,3,6]),
  (false,[1,6,4,5,3,7]),
  (false,[2,5,3,6,4,7]),
  (false,[2,6,3,5,4,7]),
  (true,[0,1,2,3,4,5,6]),
  (true,[0,1,2,3,4,6,5]),
  (true,[0,1,2,3,5,6,4]),
  (true,[0,1,2,3,6,5,4]),
  (true,[0,1,2,6,5,3,4]),
  (true,[0,1,2,3,4,7,5]),
  (true,[0,1,2,3,5,7,4]),
  (true,[0,1,2,5,7,3,4]),
  (true,[0,1,5,7,2,3,4]),
  (true,[0,1,2,3,4,6,7]),
  (true,[0,1,2,3,4,7,6]),
  (true,[0,1,2,3,6,7,4]),
  (true,[0,1,2,3,7,6,4]),
  (true,[0,1,2,6,7,3,4]),
  (true,[0,1,2,7,6,3,4])
]
private def ds1321_certificate_base5_tree : ds1321_cert_tree := (.fork 71 (.fork 70 (.fork 53 (.fork 69 (.fork 55 (.fork 54 (.fork 39 (.fork 37 (.leaf 78) (.fork 21 (.fork 22 (.leaf 76) (.fork 38 (.leaf 79) (.leaf 17))) (.leaf 5))) (.fork 23 (.fork 21 (.leaf 74) (.fork 37 (.fork 5 (.fork 87 (.fork 6 (.leaf 63) (.fork 22 (.leaf 77) (.leaf 22))) (.leaf 88)) (.leaf 11)) (.leaf 5))) (.leaf 30))) (.fork 38 (.fork 39 (.fork 37 (.fork 23 (.fork 22 (.leaf 70) (.fork 6 (.fork 2 (.fork 86 (.leaf 57) (.fork 21 (.fork 5 (.leaf 42) (.leaf 36)) (.leaf 44))) (.leaf 19)) (.leaf 22))) (.fork 7 (.fork 5 (.leaf 59) (.fork 21 (.fork 86 (.fork 19 (.leaf 73) (.fork 22 (.leaf 69) (.fork 6 (.fork 2 (.leaf 57) (.leaf 19)) (.leaf 22)))) (.leaf 36)) (.leaf 11))) (.leaf 35))) (.fork 21 (.fork 23 (.fork 22 (.leaf 77) (.fork 6 (.fork 2 (.fork 86 (.leaf 57) (.fork 5 (.leaf 42) (.leaf 36))) (.leaf 19)) (.leaf 22))) (.fork 7 (.fork 5 (.leaf 59) (.fork 86 (.fork 20 (.fork 19 (.leaf 73) (.leaf 10)) (.leaf 4)) (.leaf 36))) (.leaf 35))) (.leaf 5))) (.fork 23 (.fork 103 (.fork 22 (.leaf 77) (.fork 6 (.fork 2 (.fork 5 (.leaf 53) (.fork 21 (.fork 86 (.fork 3 (.leaf 61) (.fork 19 (.leaf 73) (.fork 37 (.fork 7 (.leaf 56) (.fork 20 (.leaf 65) (.leaf 29))) (.leaf 10)))) (.leaf 36)) (.leaf 11))) (.leaf 19)) (.leaf 22))) (.leaf 94)) (.leaf 30))) (.leaf 15))) (.fork 39 (.fork 54 (.fork 37 (.leaf 78) (.fork 21 (.fork 87 (.fork 23 (.leaf 74) (.fork 7 (.fork 2 (.fork 38 (.leaf 79) (.fork 22 (.fork 103 (.fork 5 (.leaf 54) (.fork 20 (.fork 19 (.leaf 71) (.leaf 10)) (.leaf 4))) (.leaf 93)) (.leaf 17))) (.leaf 32)) (.leaf 35))) (.leaf 87)) (.leaf 5))) (.fork 38 (.fork 37 (.fork 7 (.fork 5 (.leaf 59) (.fork 21 (.fork 86 (.fork 22 (.leaf 69) (.fork 6 (.fork 103 (.fork 2 (.leaf 57) (.leaf 19)) (.leaf 46)) (.leaf 22))) (.leaf 36)) (.leaf 11))) (.fork 23 (.fork 36 (.fork 20 (.fork 103 (.leaf 65) (.fork 22 (.leaf 70) (.leaf 46))) (.leaf 34)) (.leaf 25)) (.leaf 35))) (.fork 21 (.fork 87 (.fork 20 (.leaf 66) (.fork 7 (.fork 5 (.leaf 59) (.leaf 4)) (.leaf 34))) (.leaf 87)) (.leaf 5))) (.leaf 15))) (.leaf 26))) (.fork 5 (.fork 55 (.fork 6 (.leaf 63) (.fork 22 (.fork 86 (.fork 3 (.leaf 62) (.fork 21 (.fork 19 (.leaf 73) (.fork 37 (.fork 38 (.fork 39 (.leaf 69) (.fork 23 (.fork 54 (.leaf 74) (.fork 103 (.fork 36 (.leaf 68) (.leaf 14)) (.leaf 94))) (.leaf 30))) (.leaf 21)) (.leaf 3))) (.leaf 8))) (.leaf 80)) (.leaf 22))) (.fork 39 (.fork 54 (.fork 37 (.leaf 78) (.fork 21 (.fork 87 (.fork 19 (.fork 23 (.leaf 74) (.fork 7 (.fork 2 (.fork 103 (.leaf 54) (.fork 38 (.fork 22 (.fork 6 (.leaf 51) (.leaf 38)) (.leaf 46)) (.leaf 93))) (.leaf 32)) (.leaf 35))) (.leaf 3)) (.leaf 87)) (.leaf 5))) (.fork 38 (.fork 86 (.fork 2 (.leaf 58) (.fork 21 (.fork 23 (.fork 22 (.fork 6 (.leaf 42) (.fork 103 (.fork 36 (.fork 37 (.leaf 68) (.fork 87 (.fork 19 (.fork 7 (.leaf 48) (.fork 20 (.leaf 66) (.leaf 34))) (.leaf 3)) (.leaf 87))) (.leaf 14)) (.leaf 38))) (.leaf 19)) (.leaf 32)) (.leaf 6))) (.leaf 83)) (.leaf 15))) (.leaf 26))) (.leaf 0))) (.fork 69 (.fork 37 (.fork 55 (.fork 54 (.fork 39 (.fork 38 (.fork 23 (.fork 21 (.leaf 75) (.fork 5 (.fork 2 (.fork 86 (.leaf 58) (.fork 7 (.leaf 55) (.fork 87 (.fork 6 (.leaf 52) (.fork 22 (.leaf 70) (.leaf 22))) (.leaf 37)))) (.leaf 7)) (.leaf 11))) (.fork 7 (.fork 87 (.fork 5 (.leaf 55) (.fork 21 (.fork 20 (.leaf 66) (.leaf 9)) (.leaf 11))) (.leaf 45)) (.leaf 35))) (.fork 22 (.fork 86 (.fork 19 (.leaf 72) (.fork 6 (.fork 2 (.leaf 57) (.fork 21 (.leaf 69) (.leaf 7))) (.leaf 21))) (.leaf 84)) (.leaf 17))) (.fork 23 (.fork 21 (.leaf 75) (.fork 5 (.fork 87 (.fork 2 (.fork 6 (.leaf 52) (.fork 22 (.fork 38 (.leaf 70) (.fork 86 (.fork 19 (.leaf 72) (.leaf 21)) (.leaf 84))) (.leaf 22))) (.leaf 7)) (.leaf 88)) (.leaf 11))) (.leaf 30))) (.fork 38 (.fork 39 (.fork 23 (.fork 22 (.leaf 70) (.fork 6 (.fork 2 (.fork 86 (.leaf 57) (.fork 21 (.fork 5 (.leaf 42) (.leaf 36)) (.leaf 44))) (.leaf 19)) (.leaf 22))) (.fork 7 (.fork 87 (.fork 5 (.leaf 59) (.fork 21 (.fork 86 (.fork 20 (.leaf 66) (.leaf 9)) (.leaf 36)) (.leaf 11))) (.leaf 45)) (.leaf 35))) (.fork 23 (.fork 103 (.fork 20 (.leaf 65) (.fork 5 (.fork 7 (.fork 2 (.leaf 56) (.fork 22 (.leaf 70) (.leaf 19))) (.leaf 29)) (.leaf 9))) (.leaf 94)) (.leaf 30))) (.leaf 15))) (.fork 39 (.fork 38 (.fork 23 (.fork 22 (.leaf 70) (.fork 6 (.fork 103 (.fork 20 (.leaf 65) (.fork 7 (.fork 5 (.leaf 59) (.leaf 9)) (.leaf 34))) (.leaf 46)) (.leaf 22))) (.fork 7 (.fork 87 (.fork 2 (.fork 103 (.leaf 56) (.fork 22 (.fork 6 (.fork 86 (.leaf 57) (.fork 5 (.leaf 59) (.fork 21 (.leaf 43) (.leaf 11)))) (.leaf 38)) (.leaf 46))) (.leaf 32)) (.leaf 45)) (.leaf 35))) (.fork 54 (.fork 22 (.fork 103 (.fork 86 (.fork 21 (.leaf 69) (.fork 5 (.fork 2 (.leaf 58) (.leaf 7)) (.leaf 11))) (.leaf 84)) (.leaf 93)) (.leaf 17)) (.leaf 15))) (.leaf 26))) (.leaf 2)) (.leaf 1))) (.fork 54 (.fork 6 (.fork 69 (.fork 55 (.fork 53 (.fork 39 (.fork 38 (.leaf 79) (.fork 22 (.fork 19 (.fork 103 (.leaf 71) (.fork 23 (.fork 7 (.fork 5 (.leaf 50) (.fork 21 (.leaf 76) (.leaf 11))) (.leaf 89)) (.leaf 64))) (.leaf 16)) (.leaf 17))) (.fork 23 (.fork 103 (.fork 22 (.fork 5 (.leaf 50) (.fork 21 (.leaf 76) (.leaf 11))) (.fork 38 (.fork 3 (.fork 2 (.fork 5 (.leaf 53) (.fork 21 (.fork 86 (.leaf 61) (.leaf 81)) (.leaf 11))) (.leaf 18)) (.leaf 20)) (.leaf 17))) (.leaf 41)) (.leaf 30))) (.fork 37 (.fork 86 (.fork 3 (.leaf 61) (.fork 22 (.fork 19 (.leaf 72) (.fork 38 (.fork 21 (.leaf 76) (.fork 5 (.fork 2 (.fork 87 (.leaf 52) (.fork 23 (.leaf 70) (.leaf 45))) (.leaf 7)) (.leaf 11))) (.leaf 16))) (.leaf 20))) (.leaf 82)) (.leaf 2))) (.fork 39 (.fork 103 (.fork 53 (.fork 38 (.leaf 79) (.fork 22 (.fork 19 (.leaf 71) (.leaf 16)) (.leaf 17))) (.fork 37 (.fork 86 (.fork 2 (.leaf 57) (.fork 22 (.fork 23 (.fork 21 (.fork 7 (.leaf 43) (.fork 87 (.fork 36 (.leaf 68) (.leaf 25)) (.leaf 37))) (.leaf 7)) (.leaf 32)) (.leaf 18))) (.leaf 82)) (.leaf 2))) (.leaf 92)) (.leaf 26))) (.fork 53 (.fork 5 (.fork 55 (.fork 39 (.fork 22 (.fork 23 (.leaf 50) (.fork 7 (.fork 103 (.fork 2 (.leaf 54) (.fork 21 (.fork 3 (.leaf 47) (.fork 19 (.leaf 48) (.fork 38 (.fork 37 (.leaf 55) (.leaf 3)) (.leaf 16)))) (.leaf 6))) (.leaf 64)) (.leaf 35))) (.fork 38 (.fork 3 (.fork 2 (.fork 103 (.leaf 53) (.fork 23 (.fork 7 (.fork 21 (.leaf 42) (.fork 37 (.leaf 55) (.leaf 5))) (.leaf 89)) (.leaf 64))) (.leaf 18)) (.leaf 20)) (.leaf 17))) (.fork 23 (.fork 103 (.fork 19 (.leaf 49) (.fork 38 (.fork 37 (.fork 2 (.leaf 53) (.fork 22 (.leaf 50) (.leaf 18))) (.leaf 3)) (.leaf 16))) (.leaf 41)) (.leaf 30))) (.fork 39 (.fork 103 (.fork 2 (.leaf 54) (.fork 22 (.fork 21 (.fork 23 (.fork 19 (.leaf 49) (.fork 38 (.leaf 42) (.leaf 16))) (.leaf 32)) (.leaf 6)) (.leaf 18))) (.leaf 92)) (.leaf 26))) (.leaf 0)) (.leaf 1))) (.leaf 12)) (.leaf 13))) (.fork 55 (.fork 7 (.fork 54 (.fork 70 (.fork 69 (.fork 53 (.fork 39 (.fork 38 (.fork 5 (.leaf 59) (.fork 21 (.fork 87 (.fork 20 (.leaf 66) (.fork 37 (.fork 23 (.leaf 75) (.fork 3 (.fork 2 (.fork 6 (.leaf 52) (.fork 22 (.fork 103 (.leaf 56) (.leaf 90)) (.leaf 22))) (.leaf 31)) (.leaf 33))) (.leaf 4))) (.leaf 85)) (.leaf 11))) (.fork 22 (.fork 103 (.fork 3 (.leaf 60) (.fork 23 (.leaf 77) (.leaf 33))) (.leaf 40)) (.leaf 17))) (.fork 23 (.fork 19 (.fork 3 (.fork 103 (.leaf 60) (.fork 38 (.fork 6 (.fork 21 (.leaf 75) (.fork 37 (.fork 5 (.leaf 55) (.leaf 11)) (.leaf 5))) (.leaf 90)) (.leaf 40))) (.leaf 27)) (.leaf 28)) (.leaf 30))) (.fork 37 (.fork 87 (.fork 39 (.fork 38 (.fork 5 (.leaf 55) (.fork 21 (.fork 20 (.leaf 66) (.leaf 9)) (.leaf 11))) (.fork 22 (.fork 103 (.fork 86 (.fork 2 (.leaf 56) (.fork 23 (.fork 21 (.leaf 75) (.leaf 7)) (.leaf 31))) (.leaf 84)) (.leaf 40)) (.leaf 17))) (.fork 23 (.fork 19 (.fork 3 (.fork 21 (.leaf 75) (.fork 5 (.fork 2 (.fork 6 (.leaf 52) (.fork 22 (.fork 103 (.leaf 56) (.leaf 90)) (.leaf 22))) (.leaf 7)) (.leaf 11))) (.leaf 27)) (.leaf 28)) (.leaf 30))) (.leaf 86)) (.leaf 2))) (.fork 53 (.fork 5 (.fork 39 (.fork 38 (.fork 37 (.leaf 55) (.fork 21 (.fork 87 (.fork 19 (.fork 6 (.leaf 51) (.fork 22 (.fork 103 (.leaf 48) (.leaf 90)) (.leaf 22))) (.leaf 3)) (.leaf 39)) (.leaf 5))) (.fork 22 (.fork 103 (.fork 2 (.leaf 54) (.fork 23 (.fork 21 (.fork 3 (.leaf 47) (.fork 6 (.leaf 50) (.fork 86 (.fork 19 (.leaf 48) (.leaf 21)) (.leaf 80)))) (.leaf 6)) (.leaf 31))) (.leaf 40)) (.leaf 17))) (.fork 23 (.fork 19 (.fork 3 (.fork 22 (.fork 6 (.leaf 50) (.fork 103 (.leaf 48) (.leaf 90))) (.fork 38 (.fork 6 (.fork 103 (.leaf 49) (.fork 37 (.leaf 55) (.fork 21 (.fork 87 (.leaf 51) (.leaf 39)) (.leaf 5)))) (.leaf 22)) (.leaf 17))) (.leaf 27)) (.leaf 28)) (.leaf 30))) (.leaf 0)) (.leaf 1))) (.fork 6 (.fork 53 (.fork 5 (.fork 39 (.fork 22 (.fork 23 (.leaf 50) (.fork 103 (.fork 3 (.fork 2 (.leaf 54) (.leaf 31)) (.leaf 33)) (.leaf 64))) (.fork 38 (.fork 3 (.fork 2 (.fork 103 (.leaf 53) (.fork 23 (.fork 21 (.leaf 42) (.fork 37 (.leaf 55) (.leaf 5))) (.leaf 64))) (.leaf 18)) (.leaf 20)) (.leaf 17))) (.fork 23 (.fork 103 (.fork 19 (.leaf 49) (.leaf 28)) (.leaf 41)) (.leaf 30))) (.fork 69 (.fork 21 (.fork 87 (.fork 86 (.fork 19 (.leaf 51) (.fork 39 (.fork 38 (.fork 37 (.fork 2 (.leaf 52) (.fork 23 (.fork 22 (.leaf 43) (.leaf 18)) (.leaf 31))) (.leaf 10)) (.leaf 16)) (.leaf 28))) (.leaf 81)) (.leaf 85)) (.leaf 11)) (.leaf 0))) (.fork 69 (.fork 37 (.fork 87 (.fork 86 (.fork 2 (.leaf 52) (.fork 23 (.fork 22 (.fork 21 (.fork 19 (.leaf 51) (.fork 39 (.leaf 43) (.leaf 28))) (.leaf 7)) (.leaf 18)) (.leaf 31))) (.leaf 82)) (.leaf 86)) (.leaf 2)) (.leaf 1))) (.leaf 12))) (.fork 70 (.fork 38 (.fork 103 (.fork 69 (.fork 53 (.fork 3 (.leaf 60) (.fork 39 (.fork 23 (.fork 5 (.leaf 59) (.fork 21 (.fork 87 (.fork 86 (.fork 20 (.leaf 66) (.fork 37 (.fork 2 (.leaf 56) (.fork 22 (.leaf 77) (.leaf 19))) (.leaf 4))) (.leaf 36)) (.leaf 85)) (.leaf 11))) (.leaf 33)) (.leaf 27))) (.fork 37 (.fork 87 (.fork 2 (.leaf 56) (.fork 23 (.fork 22 (.fork 21 (.fork 20 (.leaf 65) (.fork 5 (.fork 3 (.leaf 47) (.fork 39 (.leaf 59) (.leaf 27))) (.leaf 9))) (.leaf 7)) (.leaf 19)) (.leaf 31))) (.leaf 86)) (.leaf 2))) (.fork 53 (.fork 5 (.fork 86 (.fork 2 (.leaf 53) (.fork 23 (.fork 21 (.fork 22 (.fork 3 (.leaf 47) (.fork 39 (.fork 6 (.leaf 42) (.fork 36 (.fork 19 (.leaf 48) (.fork 37 (.leaf 67) (.leaf 3))) (.leaf 14))) (.leaf 27))) (.leaf 19)) (.leaf 6)) (.leaf 31))) (.leaf 83)) (.leaf 0)) (.leaf 1))) (.leaf 91)) (.leaf 15)) (.leaf 13))) (.leaf 23)) (.leaf 24)))

private theorem ds1321_certificate_base5 (red : ℕ → Bool) (fixed : ∀ l∈([(1,true),(18,true),(35,true),(52,true),(4,true)] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_base_shape 8 6) w=true ∧ ∀ l∈(ds1321_cert_guards true none) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_base_shape 8 6) (ds1321_cert_guards true none) ds1321_certificate_base5_words [(1,true),(18,true),(35,true),(52,true),(4,true)] ds1321_certificate_base5_tree _ red fixed
  decide

private def ds1321_certificate_close3_words : Array ds1321_cert_word := #[
  (true,[0,1,2,3,7,4]),
  (true,[0,1,2,5,3,4]),
  (true,[0,1,2,6,3,4]),
  (true,[0,1,2,7,3,4]),
  (true,[0,1,5,3,2,4]),
  (true,[0,1,5,7,3,4]),
  (true,[0,1,6,2,3,4]),
  (true,[0,1,6,7,3,4]),
  (true,[0,1,7,2,3,4]),
  (true,[0,1,7,5,3,4]),
  (false,[0,5,1,7,6,4]),
  (false,[0,5,2,7,6,4]),
  (false,[0,5,3,6,7,4]),
  (false,[0,5,3,7,6,4]),
  (false,[0,5,7,2,6,4]),
  (false,[0,5,7,3,6,4]),
  (false,[0,5,7,6,2,4]),
  (true,[0,1,2,6,7,3,4]),
  (true,[0,1,2,7,5,3,4]),
  (true,[0,1,2,7,6,3,4]),
  (true,[0,1,6,7,2,3,4]),
  (true,[0,1,6,7,5,3,4]),
  (true,[0,1,7,5,2,3,4]),
  (false,[0,5,1,6,2,7,4]),
  (false,[0,5,2,7,1,6,4]),
  (false,[0,5,2,7,3,6,4]),
  (false,[0,5,3,7,1,6,4]),
  (false,[0,5,3,7,2,6,4])
]
private def ds1321_certificate_close3_tree : ds1321_cert_tree := (.fork 55 (.fork 54 (.fork 87 (.leaf 15) (.fork 53 (.fork 103 (.leaf 13) (.fork 39 (.fork 37 (.leaf 25) (.fork 23 (.fork 22 (.leaf 26) (.fork 38 (.leaf 27) (.leaf 6))) (.leaf 22))) (.fork 23 (.fork 22 (.leaf 26) (.leaf 20)) (.leaf 8)))) (.fork 37 (.fork 39 (.leaf 25) (.leaf 18)) (.leaf 1)))) (.fork 38 (.fork 53 (.fork 103 (.leaf 13) (.fork 39 (.leaf 27) (.leaf 19))) (.fork 37 (.fork 39 (.fork 103 (.leaf 11) (.fork 87 (.leaf 14) (.fork 23 (.fork 22 (.leaf 24) (.leaf 21)) (.leaf 9)))) (.fork 23 (.fork 103 (.fork 87 (.fork 21 (.leaf 10) (.fork 36 (.leaf 16) (.leaf 4))) (.leaf 18)) (.leaf 19)) (.leaf 8))) (.leaf 1))) (.leaf 2))) (.fork 71 (.fork 39 (.fork 38 (.fork 87 (.leaf 14) (.fork 21 (.fork 22 (.leaf 23) (.fork 103 (.fork 23 (.leaf 10) (.fork 53 (.fork 37 (.leaf 11) (.leaf 22)) (.leaf 9))) (.leaf 7))) (.leaf 5))) (.fork 54 (.fork 22 (.fork 103 (.fork 37 (.leaf 11) (.fork 53 (.leaf 12) (.leaf 1))) (.leaf 17)) (.leaf 6)) (.leaf 2))) (.leaf 3)) (.leaf 0)))

private theorem ds1321_certificate_close3 (red : ℕ → Bool) (fixed : ∀ l∈([(1,true),(18,true),(35,true),(52,true),(5,false),(70,false)] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_closing 3 false) w=true ∧ ∀ l∈(ds1321_cert_guards false none) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_closing 3 false) (ds1321_cert_guards false none) ds1321_certificate_close3_words [(1,true),(18,true),(35,true),(52,true),(5,false),(70,false)] ds1321_certificate_close3_tree _ red fixed
  decide

private def ds1321_certificate_close4stretch_words : Array ds1321_cert_word := #[
  (true,[0,1,2,3,4,6,5]),
  (true,[0,1,2,3,4,8,5]),
  (true,[0,1,2,3,6,4,5]),
  (true,[0,1,2,3,7,4,5]),
  (true,[0,1,2,3,8,4,5]),
  (true,[0,1,3,2,6,4,5]),
  (true,[0,1,3,2,7,4,5]),
  (true,[0,1,3,2,8,4,5]),
  (true,[0,1,4,3,2,8,5]),
  (true,[0,1,4,8,2,3,5]),
  (true,[0,1,6,2,3,4,5]),
  (true,[0,1,7,2,3,4,5]),
  (true,[0,1,7,3,2,4,5]),
  (true,[0,1,7,4,2,3,5]),
  (true,[0,1,7,4,3,2,5]),
  (true,[0,1,8,2,3,4,5]),
  (true,[0,1,8,3,2,4,5]),
  (true,[0,1,8,4,3,2,5]),
  (true,[0,2,3,1,7,4,5]),
  (false,[0,2,6,8,7,3,5]),
  (true,[0,3,2,1,6,4,5]),
  (true,[0,3,2,1,8,4,5]),
  (false,[0,3,6,7,8,2,5]),
  (false,[0,3,6,8,4,7,5]),
  (false,[0,6,1,8,3,7,5]),
  (false,[0,6,1,8,4,7,5]),
  (false,[0,6,2,4,8,7,5]),
  (false,[0,6,2,7,4,8,5]),
  (false,[0,6,2,8,3,7,5]),
  (false,[0,6,2,8,4,7,5]),
  (false,[0,6,3,1,8,7,5]),
  (false,[0,6,3,8,1,7,5]),
  (false,[0,6,3,8,2,7,5]),
  (false,[0,6,3,8,4,7,5]),
  (false,[0,6,4,1,8,7,5]),
  (false,[0,6,4,2,8,7,5]),
  (false,[0,6,4,7,1,8,5]),
  (false,[0,6,4,7,3,8,5]),
  (false,[0,6,4,7,8,2,5]),
  (false,[0,6,4,7,8,3,5]),
  (false,[0,6,4,8,1,7,5]),
  (false,[0,6,4,8,3,7,5]),
  (false,[0,6,4,8,7,2,5]),
  (false,[0,6,8,1,3,7,5]),
  (false,[0,6,8,2,4,7,5]),
  (false,[0,6,8,3,7,2,5]),
  (false,[0,6,8,4,1,7,5]),
  (true,[0,8,1,2,3,4,5]),
  (false,[0,8,1,7,2,6,5]),
  (true,[0,8,3,2,1,4,5]),
  (false,[0,8,4,6,1,7,5]),
  (false,[0,8,6,1,3,7,5]),
  (true,[0,1,2,3,7,6,4,5]),
  (true,[0,1,2,3,7,8,4,5]),
  (true,[0,1,2,3,8,6,4,5]),
  (true,[0,1,2,3,8,7,4,5]),
  (true,[0,1,6,8,2,3,4,5]),
  (true,[0,1,7,8,2,3,4,5]),
  (true,[0,1,8,6,2,3,4,5])
]
private def ds1321_certificate_close4stretch_tree : ds1321_cert_tree := (.fork 72 (.fork 70 (.fork 71 (.fork 24 (.fork 22 (.leaf 25) (.fork 38 (.fork 23 (.leaf 40) (.fork 39 (.fork 40 (.leaf 29) (.fork 120 (.fork 104 (.fork 20 (.leaf 34) (.fork 88 (.leaf 27) (.leaf 8))) (.leaf 56)) (.leaf 57))) (.leaf 11))) (.leaf 10))) (.fork 40 (.fork 8 (.fork 38 (.leaf 29) (.fork 22 (.fork 104 (.fork 36 (.leaf 44) (.fork 56 (.fork 54 (.leaf 33) (.fork 55 (.leaf 41) (.fork 23 (.leaf 50) (.leaf 12)))) (.leaf 16))) (.leaf 58)) (.leaf 10))) (.leaf 47)) (.leaf 15))) (.fork 55 (.fork 56 (.leaf 41) (.fork 120 (.fork 24 (.fork 20 (.leaf 34) (.fork 8 (.fork 23 (.leaf 40) (.fork 39 (.fork 37 (.leaf 42) (.leaf 14)) (.leaf 11))) (.leaf 49))) (.fork 40 (.fork 8 (.fork 36 (.leaf 35) (.leaf 16)) (.leaf 47)) (.leaf 15))) (.leaf 55))) (.leaf 3))) (.fork 86 (.fork 54 (.fork 71 (.fork 56 (.leaf 33) (.fork 104 (.fork 3 (.leaf 23) (.fork 22 (.fork 24 (.leaf 25) (.fork 40 (.fork 8 (.fork 36 (.leaf 44) (.leaf 16)) (.leaf 47)) (.leaf 15))) (.leaf 20))) (.leaf 54))) (.fork 55 (.fork 24 (.fork 23 (.fork 56 (.leaf 31) (.fork 120 (.fork 104 (.fork 19 (.leaf 30) (.fork 39 (.fork 38 (.fork 20 (.leaf 46) (.fork 8 (.leaf 48) (.leaf 49))) (.leaf 5)) (.leaf 6))) (.leaf 54)) (.leaf 55))) (.fork 39 (.fork 37 (.fork 22 (.fork 56 (.leaf 24) (.fork 120 (.fork 104 (.fork 19 (.leaf 30) (.fork 38 (.fork 2 (.fork 36 (.leaf 26) (.fork 53 (.leaf 19) (.leaf 13))) (.leaf 18)) (.leaf 5))) (.leaf 54)) (.leaf 55))) (.fork 38 (.fork 3 (.fork 120 (.fork 19 (.leaf 30) (.fork 2 (.fork 36 (.leaf 26) (.fork 53 (.fork 104 (.leaf 19) (.fork 56 (.fork 40 (.leaf 28) (.leaf 56)) (.leaf 54))) (.leaf 13))) (.leaf 18))) (.fork 56 (.fork 40 (.leaf 28) (.leaf 57)) (.leaf 55))) (.leaf 20)) (.leaf 10))) (.leaf 14)) (.leaf 11))) (.fork 40 (.fork 8 (.fork 23 (.fork 38 (.fork 56 (.leaf 28) (.fork 120 (.fork 104 (.fork 36 (.leaf 26) (.leaf 16)) (.leaf 54)) (.leaf 55))) (.fork 22 (.fork 104 (.fork 19 (.leaf 51) (.leaf 5)) (.leaf 58)) (.leaf 10))) (.fork 39 (.fork 37 (.fork 56 (.leaf 32) (.fork 120 (.fork 104 (.fork 36 (.fork 38 (.leaf 26) (.fork 22 (.fork 19 (.leaf 51) (.leaf 5)) (.leaf 10))) (.leaf 16)) (.leaf 54)) (.leaf 55))) (.leaf 14)) (.leaf 11))) (.leaf 47)) (.leaf 15))) (.leaf 3))) (.leaf 2)) (.leaf 0))) (.fork 88 (.fork 56 (.fork 70 (.fork 71 (.fork 55 (.leaf 37) (.fork 120 (.fork 53 (.leaf 39) (.fork 24 (.fork 20 (.leaf 34) (.fork 40 (.fork 36 (.leaf 35) (.fork 23 (.leaf 36) (.leaf 12))) (.leaf 9))) (.fork 40 (.fork 8 (.fork 37 (.leaf 38) (.leaf 17)) (.leaf 47)) (.leaf 15)))) (.leaf 53))) (.fork 55 (.fork 24 (.fork 22 (.leaf 24) (.fork 38 (.fork 40 (.leaf 28) (.fork 104 (.fork 19 (.leaf 43) (.leaf 7)) (.leaf 56))) (.leaf 10))) (.fork 40 (.fork 8 (.fork 37 (.fork 3 (.fork 38 (.leaf 28) (.fork 22 (.fork 104 (.fork 19 (.leaf 51) (.fork 39 (.leaf 45) (.leaf 6))) (.leaf 58)) (.leaf 10))) (.leaf 21)) (.leaf 17)) (.leaf 47)) (.leaf 15))) (.leaf 3))) (.fork 86 (.fork 54 (.fork 55 (.fork 24 (.fork 22 (.leaf 24) (.fork 38 (.fork 3 (.fork 23 (.leaf 31) (.fork 39 (.fork 40 (.leaf 28) (.fork 120 (.fork 104 (.fork 19 (.leaf 30) (.leaf 7)) (.leaf 56)) (.leaf 57))) (.leaf 11))) (.leaf 20)) (.leaf 10))) (.fork 40 (.fork 8 (.fork 37 (.fork 3 (.fork 38 (.leaf 28) (.fork 22 (.fork 104 (.fork 19 (.leaf 51) (.leaf 5)) (.leaf 58)) (.leaf 10))) (.leaf 21)) (.leaf 17)) (.leaf 47)) (.leaf 15))) (.fork 71 (.fork 120 (.fork 103 (.fork 40 (.fork 39 (.leaf 32) (.fork 23 (.fork 24 (.leaf 31) (.fork 8 (.fork 37 (.fork 3 (.leaf 22) (.leaf 21)) (.leaf 17)) (.leaf 47))) (.leaf 11))) (.fork 24 (.fork 19 (.leaf 30) (.leaf 7)) (.leaf 15))) (.leaf 52)) (.leaf 53)) (.leaf 3))) (.leaf 2)) (.leaf 0))) (.leaf 4)) (.leaf 1)))

private theorem ds1321_certificate_close4stretch (red : ℕ → Bool) (fixed : ∀ l∈([(1,true),(18,true),(52,true),(69,true),(6,false),(87,false)] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_closing 4 true) w=true ∧ ∀ l∈(ds1321_cert_guards false (some 35)) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_closing 4 true) (ds1321_cert_guards false (some 35)) ds1321_certificate_close4stretch_words [(1,true),(18,true),(52,true),(69,true),(6,false),(87,false)] ds1321_certificate_close4stretch_tree _ red fixed
  decide

private def ds1321_certificate_grow1_words : Array ds1321_cert_word := #[
  (true,[0,1,9,2]),
  (true,[0,1,2,10,3]),
  (true,[0,1,2,3,8,4]),
  (true,[0,1,2,3,9,4]),
  (true,[0,1,2,3,10,4]),
  (true,[1,2,3,4,10,5]),
  (true,[1,2,9,4,3,8,5]),
  (false,[1,7,2,8,3,9]),
  (false,[1,7,2,8,3,10]),
  (false,[1,7,2,9,3,10]),
  (false,[1,7,2,8,4,9]),
  (false,[1,7,2,8,4,10]),
  (false,[1,7,2,10,4,9]),
  (false,[1,9,3,10,5,8])
]
private def ds1321_certificate_grow1_tree : ds1321_cert_tree := (.fork 74 (.fork 72 (.leaf 11) (.fork 56 (.fork 57 (.leaf 7) (.fork 73 (.fork 58 (.leaf 8) (.fork 42 (.leaf 12) (.leaf 1))) (.leaf 3))) (.leaf 2))) (.fork 90 (.fork 58 (.fork 56 (.leaf 8) (.fork 72 (.fork 73 (.leaf 10) (.fork 57 (.fork 41 (.leaf 9) (.fork 25 (.fork 88 (.leaf 13) (.leaf 6)) (.leaf 0))) (.leaf 3))) (.leaf 2))) (.leaf 4)) (.leaf 5)))

private theorem ds1321_certificate_grow1 (red : ℕ → Bool) (fixed : ∀ l∈([(1,true),(18,true),(35,true),(52,true),(69,true),(86,true),(39,false),(40,false),(23,false)] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_growing 1 6 5 false) w=true ∧ ∀ l∈(ds1321_cert_guards false none) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_growing 1 6 5 false) (ds1321_cert_guards false none) ds1321_certificate_grow1_words [(1,true),(18,true),(35,true),(52,true),(69,true),(86,true),(39,false),(40,false),(23,false)] ds1321_certificate_grow1_tree _ red fixed
  decide

private def ds1321_certificate_grow2_words : Array ds1321_cert_word := #[
  (true,[0,1,9,2]),
  (true,[0,1,2,10,3]),
  (true,[0,1,2,3,8,4]),
  (true,[0,1,2,3,9,4]),
  (true,[0,1,2,3,10,4]),
  (true,[0,8,3,2,10,4]),
  (true,[0,1,8,3,2,10,4]),
  (false,[0,8,1,9,3,10]),
  (false,[0,7,2,8,3,9]),
  (false,[0,7,2,8,3,10]),
  (false,[0,7,2,9,3,10]),
  (false,[0,7,2,10,3,9]),
  (false,[0,7,2,8,4,9]),
  (false,[0,7,2,8,4,10]),
  (false,[0,7,2,10,4,9])
]
private def ds1321_certificate_grow2_tree : ds1321_cert_tree := (.fork 74 (.fork 72 (.leaf 13) (.fork 56 (.fork 57 (.leaf 8) (.fork 73 (.fork 58 (.leaf 9) (.fork 42 (.leaf 14) (.leaf 1))) (.leaf 3))) (.leaf 2))) (.fork 58 (.fork 56 (.leaf 9) (.fork 72 (.fork 73 (.leaf 12) (.fork 57 (.fork 41 (.leaf 10) (.fork 25 (.fork 42 (.leaf 11) (.fork 24 (.fork 8 (.leaf 7) (.leaf 5)) (.leaf 6))) (.leaf 0))) (.leaf 3))) (.leaf 2))) (.leaf 4)))

private theorem ds1321_certificate_grow2 (red : ℕ → Bool) (fixed : ∀ l∈([(1,true),(18,true),(35,true),(52,true),(69,true),(86,true),(39,false),(40,false),(7,false)] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_growing 0 6 4 false) w=true ∧ ∀ l∈(ds1321_cert_guards false none) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_growing 0 6 4 false) (ds1321_cert_guards false none) ds1321_certificate_grow2_words [(1,true),(18,true),(35,true),(52,true),(69,true),(86,true),(39,false),(40,false),(7,false)] ds1321_certificate_grow2_tree _ red fixed
  decide

private def ds1321_certificate_start_words : Array ds1321_cert_word := #[
  (true,[0,4,1]),
  (true,[0,5,1]),
  (true,[0,6,1]),
  (true,[0,7,1]),
  (true,[0,1,6,2]),
  (true,[0,1,2,7,3]),
  (true,[0,7,2,1,4,3]),
  (false,[6,0,4,2,5]),
  (false,[7,0,5,2,4]),
  (false,[4,1,5,2,6]),
  (false,[6,1,5,2,4]),
  (false,[6,1,7,2,4]),
  (false,[7,1,4,2,5]),
  (false,[5,2,4,3,7])
]
private def ds1321_certificate_start_tree : ds1321_cert_tree := (.fork 39 (.fork 22 (.fork 21 (.leaf 10) (.fork 5 (.fork 7 (.leaf 8) (.fork 23 (.leaf 11) (.leaf 3))) (.leaf 1))) (.fork 38 (.fork 6 (.fork 4 (.leaf 7) (.fork 20 (.fork 23 (.leaf 12) (.fork 7 (.fork 5 (.leaf 8) (.fork 21 (.leaf 9) (.leaf 1))) (.leaf 3))) (.leaf 0))) (.leaf 2)) (.leaf 4))) (.fork 55 (.fork 52 (.leaf 13) (.fork 22 (.fork 21 (.leaf 10) (.fork 5 (.fork 7 (.leaf 8) (.fork 23 (.fork 20 (.leaf 12) (.leaf 6)) (.leaf 3))) (.leaf 1))) (.fork 38 (.fork 6 (.fork 4 (.leaf 7) (.fork 20 (.fork 23 (.leaf 12) (.fork 7 (.fork 5 (.leaf 8) (.fork 21 (.leaf 9) (.leaf 1))) (.leaf 3))) (.leaf 0))) (.leaf 2)) (.leaf 4)))) (.leaf 5)))

private theorem ds1321_certificate_start (red : ℕ → Bool) (fixed : ∀ l∈([(1,true),(18,true),(35,true),(36,false),(37,false)] : List ds1321_cert_literal), red l.1=l.2) :
    ∃ w : ds1321_cert_word, (ds1321_cert_growing 2 3 3 true) w=true ∧ ∀ l∈(ds1321_cert_guards false none) w, red l.1=l.2 := by
  apply ds1321_cert_sound (ds1321_cert_growing 2 3 3 true) (ds1321_cert_guards false none) ds1321_certificate_start_words [(1,true),(18,true),(35,true),(36,false),(37,false)] ds1321_certificate_start_tree _ red fixed
  decide

private theorem ds1321_pick {V : Type*} (S : Finset V) (n : ℕ) (room : n≤S.card) :
    ∃ Z : Fin n ↪ V, ∀ i, Z i∈S := by
  classical
  have he : Nonempty (Fin n ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1321_pad_order {V : Type*} [DecidableEq V] (S : Finset V) {l N : ℕ} (Z : Fin l ↪ V)
    (inside : ∀ i, Z i∈S) (small : l≤N) (room : N≤S.card) :
    ∃ f : Fin N ↪ V, (∀ i, f i∈S) ∧ ∀ i : Fin l, f (i.castLE small)=Z i := by
  classical
  let U := Finset.univ.map Z
  have sub : U⊆S := by intro w h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact inside i
  have uc : U.card=l := by simp [U]
  obtain ⟨B,rB⟩ := ds1321_pick (S \ U) (N-l) (by rw [Finset.card_sdiff_of_subset sub,uc]; omega)
  let f (i : Fin N) : V := if h : i.val<l then Z ⟨i,h⟩ else B ⟨i.val-l,by have := i.isLt; omega⟩
  have dis (i j) : Z i≠B j := fun eq =>
    (Finset.mem_sdiff.mp (rB j)).2 (eq ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have inj : Function.Injective f := by
    intro i j e
    dsimp only [f] at e
    split at e <;> split at e
    · exact Fin.ext (congrArg (fun i : Fin (l) => i.val) (Z.injective e))
    · exact (dis _ _ e).elim
    · exact (dis _ _ e.symm).elim
    · have eq := congrArg Fin.val (B.injective e); apply Fin.ext; dsimp at eq; omega
  refine ⟨⟨f,inj⟩,?_,?_⟩
  · intro i; change f i∈S; dsimp only [f]; split
    · exact inside _
    · exact (Finset.mem_sdiff.mp (rB _)).1
  · intro i; change f (i.castLE small)=_; simp [f,i.isLt]

private def ds1321_bool_color {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (e : ℕ) :=
  decide (G.Adj (f (e/16)) (f (e%16)))

private theorem ds1321_bool_edge {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) {a b : ℕ}
    (ha : a<16) (hb : b<16) :
    ds1321_bool_color G f (ds1321_cert_edge a b)=decide (G.Adj (f a) (f b)) := by
  by_cases h : a≤b
  · simp only [ds1321_bool_color,ds1321_cert_edge,min_eq_left h,max_eq_right h]
    rw [show (16*a+b)/16=a by omega,show (16*a+b)%16=b by omega]
  · have rev : b≤a := by omega
    simp only [ds1321_bool_color,ds1321_cert_edge,min_eq_right rev,max_eq_left rev]
    rw [show (16*b+a)/16=b by omega,show (16*b+a)%16=a by omega]
    exact Bool.decide_congr (G.adj_comm _ _)

private theorem ds1321_realize_base {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (n low : ℕ) (hn : n≤16) (hl : 3≤low)
    (f : ℕ → V) (inside : ∀ i<n, f i∈S) (fi : ∀ i<n, ∀ j<n, f i=f j → i=j)
    (w : ds1321_cert_word) (ok : ds1321_cert_base_shape n low w=true)
    (good : ∀ e∈ds1321_cert_guards true none w, ds1321_bool_color G f e.1=e.2) :
    ∃ L, low≤L ∧ ds1321_mono_order G (S:Set V) L := by
  obtain ⟨conditions,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nd,size⟩ := of_decide_eq_true conditions
  have small (i : Fin w.2.length) : w.2.get i<n :=
    of_decide_eq_true ((List.all_eq_true.mp all) _ (List.get_mem _ _))
  let J : Fin w.2.length ↪ V := ⟨fun i => f (w.2.get i),fun i j h =>
    (List.nodup_iff_injective_get.mp nd) (fi _ (small i) _ (small j) h)⟩
  have edge (i : Fin w.2.length) :
      ds1321_bool_color G f (ds1321_cert_edge (w.2.get i) (w.2.get (ds1321_cert_next i)))=w.1 := by
    apply good (ds1321_cert_edge (w.2.get i) (w.2.get (ds1321_cert_next i)),w.1)
    simp only [ds1321_cert_guards,if_true,Option.some_ne_none,decide_false,
      Bool.and_false,Bool.not_false,List.filter_true,List.mem_map]
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
  have adj (i j : Fin w.2.length) (h : ds1321_jump w.2.length 1 i j) :
      decide (G.Adj (J i) (J j))=w.1 ∧ J i≠J j := by
    have hi := i.isLt; have hj := j.isLt
    have eq : ds1321_cert_next i=j := Fin.ext (by dsimp only [ds1321_jump] at h; dsimp only [ds1321_cert_next]; split <;> omega)
    have col := edge i
    rw [eq,ds1321_bool_edge G f (by have := small i;omega) (by have := small j;omega)] at col
    refine ⟨col,fun e => ?_⟩
    have e' := congrArg Fin.val (J.injective e)
    dsimp only [ds1321_jump] at h; omega
  refine ⟨w.2.length,size,J,fun i => inside _ (small i),?_⟩
  cases h : w.1
  · right
    intro i j hij; obtain ⟨col,ne⟩ := adj i j hij
    exact ⟨ne,of_decide_eq_false (col.trans h)⟩
  · left
    intro i j hij; exact of_decide_eq_true ((adj i j hij).1.trans h)

private theorem ds1321_next_jump {l : ℕ} (i : Fin l) : ds1321_jump l 1 i (ds1321_cert_next i) := by
  have h := i.isLt; dsimp only [ds1321_jump,ds1321_cert_next]; split <;> omega

private theorem ds1321_small_longer {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (big : 8≤S.card) (l : ℕ) (hl : 3≤l) (bound : l≤5) (h : ds1321_mono_order G (S:Set V) l) :
    ∃ L, l+1≤L ∧ ds1321_mono_order G (S:Set V) L := by
  classical
  have work (K : SimpleGraph V) (Z : Fin l ↪ V) (inside : ∀ i, Z i∈S) (ch : ds1321_chords K Z 1) :
      ∃ L, l+1≤L ∧ ds1321_mono_order K (S:Set V) L := by
    obtain ⟨F,inF,first⟩ := ds1321_pad_order S Z inside (show l≤8 by omega) big
    let f (i : ℕ) := F (⟨i%8,Nat.mod_lt _ (by decide)⟩ : Fin 8)
    have fS (i) (_ : i<8) : f i∈S := inF _
    have fi (i) (hi : i<8) (j) (hj : j<8) (e : f i=f j) : i=j := by
      simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val (F.injective e)
    have zf (i : Fin l) : f i=Z i := by
      rw [←first i]; apply congrArg F; apply Fin.ext; simp [Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val<8)]
    let red := ds1321_bool_color K f
    have r i j (hi : i<l) (hj : j<l) (e : ds1321_jump l 1 i j) :
        red (ds1321_cert_edge i j)=true := by
      rw [show red _=decide (K.Adj (f i) (f j)) from ds1321_bool_edge K f (by omega) (by omega)]
      apply decide_eq_true
      simpa only [zf ⟨i,hi⟩,zf ⟨j,hj⟩] using ch ⟨i,hi⟩ ⟨j,hj⟩ e
    interval_cases l
    all_goals
      first
      | obtain ⟨w,ok,c⟩ := ds1321_certificate_base3 red (by
          intro l hl; simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl|rfl|rfl
          all_goals first | exact r 0 1 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 1 2 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 2 0 (by decide) (by decide) (by dsimp [ds1321_jump]; omega))
        exact ds1321_realize_base K S 8 4 (by decide) (by decide) f fS fi w ok c
      | obtain ⟨w,ok,c⟩ := ds1321_certificate_base4 red (by
          intro l hl; simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl|rfl|rfl|rfl
          all_goals first | exact r 0 1 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 1 2 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 2 3 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 3 0 (by decide) (by decide) (by dsimp [ds1321_jump]; omega))
        exact ds1321_realize_base K S 8 5 (by decide) (by decide) f fS fi w ok c
      | obtain ⟨w,ok,c⟩ := ds1321_certificate_base5 red (by
          intro l hl; simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl|rfl|rfl|rfl|rfl
          all_goals first | exact r 0 1 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 1 2 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 2 3 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 3 4 (by decide) (by decide) (by dsimp [ds1321_jump]; omega)
                          | exact r 4 0 (by decide) (by decide) (by dsimp [ds1321_jump]; omega))
        exact ds1321_realize_base K S 8 6 (by decide) (by decide) f fS fi w ok c
  obtain ⟨Z,inZ,c|c⟩ := h
  · exact work G Z inZ c
  · obtain ⟨L,hL,cc⟩ := work Gᶜ Z inZ c
    exact ⟨L,hL,(ds1321_flip_order G _ _).mp cc⟩

private theorem ds1321_base_cycle_six {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (room : 8≤S.card) :
    ds1321_mono_order G (S:Set V) 6 := by
  classical
  obtain ⟨F,inF⟩ := ds1321_pick S 6 (by omega)
  let f (i : ℕ) := F ⟨i%6,Nat.mod_lt _ (by decide)⟩
  obtain ⟨w,ok,mark⟩ := ds1321_certificate_base0 (ds1321_bool_color G f) (by simp)
  have fi (i) (hi : i<6) (j) (hj : j<6) (e : f i=f j) : i=j := by
    simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val (F.injective e)
  obtain ⟨L,hL,c⟩ := ds1321_realize_base G S 6 3 (by decide) (by decide) f (fun i _ => inF _) fi w ok mark
  have finish (d : ℕ) : ∀ l, 6-l=d → 3≤l → ds1321_mono_order G (S:Set V) l → ds1321_mono_order G (S:Set V) 6 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l eq low cyc
      by_cases sz : 6≤l
      · exact ds1321_shorten_to_even G _ 3 l (by decide) sz cyc
      obtain ⟨L,up,cc⟩ := ds1321_small_longer G S room l low (by omega) cyc
      exact ih (6-L) (by omega) L rfl (by omega) cc
  exact finish (6-L) L rfl hL c

private def ds1321_line {V : Type*} {l : ℕ} (G : SimpleGraph V) (P : Fin (l+1) ↪ V) : Prop :=
  ∀ i j : Fin (l+1), i.val+1=j.val → G.Adj (P i) (P j)

-- Close two paths with the same ends, traversing the second in reverse.
private theorem ds1321_cyclic_union {V : Type*} {G : SimpleGraph V} {S : Set V} {q r : ℕ}
    (qp : 0<q) (rp : 0<r) (A : Fin (q+1) ↪ V) (B : Fin (r+1) ↪ V)
    (pa : ds1321_line G A) (pb : ds1321_line G B)
    (aS : ∀ i, A i∈S) (bS : ∀ i, B i∈S) (h0 : A 0=B 0) (hl : A (Fin.last q)=B (Fin.last r))
    (sep : ∀ i j, 0<j.val → j.val<r → A i≠B j) : ds1321_mono_order G S (q+r) := by
  let f (i : Fin (q+r)) := if h : i.val≤q then A ⟨i.val,by omega⟩ else B ⟨q+r-i.val,by have := i.isLt; omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have hi := i.isLt; have hj := j.isLt
    dsimp only [f] at e
    split at e <;> split at e
    · exact Fin.ext (congrArg (fun i : Fin (q+1) => i.val) (A.injective e))
    · exact (sep _ _ (by dsimp; omega) (by dsimp; omega) e).elim
    · exact (sep _ _ (by dsimp; omega) (by dsimp; omega) e.symm).elim
    · have eq := congrArg Fin.val (B.injective e); dsimp at eq; apply Fin.ext; omega
  let e : Fin (q+r) ↪ V := ⟨f,inj⟩
  refine ⟨e,?_,Or.inl ?_⟩
  · intro i; change f i∈S; dsimp only [f]; split
    · exact aS _
    · exact bS _
  intro i j edge
  have hi := i.isLt; have hj := j.isLt
  dsimp only [ds1321_jump] at edge
  change G.Adj (f i) (f j)
  dsimp only [f]
  split <;> split
  · rcases edge with h|h
    · exact pa _ _ h
    · have il : (⟨i.val,by omega⟩ : Fin (q+1))=Fin.last q := Fin.ext (by dsimp;omega)
      have j0 : (⟨j.val,by omega⟩ : Fin (q+1))=0 := Fin.ext (by dsimp;omega)
      rw [il,j0,hl,h0]
      exact (pb 0 (Fin.last r) (by dsimp;omega)).symm
  · have il : (⟨i.val,by omega⟩ : Fin (q+1))=Fin.last q := Fin.ext (by dsimp;omega)
    rw [il,hl]
    exact (pb _ (Fin.last r) (by dsimp;omega)).symm
  · have j0 : (⟨j.val,by omega⟩ : Fin (q+1))=0 := Fin.ext (by dsimp;omega)
    rw [j0,h0]
    exact (pb 0 _ (by dsimp;omega)).symm
  · exact (pb _ _ (by dsimp;omega)).symm

private theorem ds1321_longer_arc {V : Type*} {G : SimpleGraph V} {S : Set V} {n d q : ℕ}
    (Z : Fin n ↪ V) (inside : ∀ i, Z i∈S) (cycle : ds1321_chords G Z 1)
    (hd : 0<d) (hn : d<n) (qh : d<q) (P : Fin (q+1) ↪ V) (path : ds1321_line G P)
    (pS : ∀ i, P i∈S) (head : P 0=Z ⟨0,by omega⟩) (last : P (Fin.last q)=Z ⟨d,hn⟩)
    (off : ∀ i j, P i=Z j → j.val≤d) : ∃ L, n<L ∧ ds1321_mono_order G S L := by
  let r := n-d
  let b (i : Fin (r+1)) : Fin n := ⟨if i.val=0 then 0 else n-i.val,by
    have := i.isLt; dsimp only [r] at *; split <;> omega⟩
  have binj : Function.Injective b := by
    intro i j e
    have hi := i.isLt; have hj := j.isLt
    have eq := congrArg Fin.val e
    dsimp only [b,r] at *; split_ifs at eq <;> apply Fin.ext <;> omega
  let B := (⟨b,binj⟩ : Fin (r+1) ↪ Fin n).trans Z
  have rev : ds1321_line G B := by
    intro i j ij
    apply (cycle (b j) (b i) ?_).symm
    have hi := i.isLt; have hj := j.isLt
    dsimp only [ds1321_jump,b,r] at *; split_ifs <;> omega
  refine ⟨q+r,by dsimp [r]; omega,ds1321_cyclic_union (by omega) (by dsimp [r]; omega) P B path rev
    pS (fun i => inside _) ?_ ?_ ?_⟩
  · rw [head]; apply congrArg Z; apply Fin.ext; simp [B,b]
  · rw [last]; apply congrArg Z; apply Fin.ext; dsimp [B,b,r]; split <;> omega
  · intro i j hj h' eq
    have h := off i (b j) eq
    dsimp only [b,r] at *; split at h <;> omega

private def ds1321_offset {n : ℕ} (a i : Fin n) : Fin n :=
  ⟨if a.val+i.val<n then a.val+i.val else a.val+i.val-n,by
    have := a.isLt; have := i.isLt; split <;> omega⟩

private theorem ds1321_offset_injective {n : ℕ} (a : Fin n) : Function.Injective (ds1321_offset a) := by
  intro i j e
  have ha := a.isLt; have hi := i.isLt; have hj := j.isLt
  have eq := congrArg Fin.val e; dsimp only [ds1321_offset] at eq
  split_ifs at eq <;> apply Fin.ext <;> omega

private theorem ds1321_offset_cycle {V : Type*} {n : ℕ} {G : SimpleGraph V} (Z : Fin n ↪ V)
    (cycle : ds1321_chords G Z 1) (a : Fin n) :
    ds1321_chords G ((⟨ds1321_offset a,ds1321_offset_injective a⟩ : Fin n ↪ Fin n).trans Z) 1 := by
  intro i j ij
  have ha := a.isLt; have hi := i.isLt; have hj := j.isLt
  apply cycle (ds1321_offset a i) (ds1321_offset a j)
  dsimp only [ds1321_jump,ds1321_offset] at ij ⊢; split_ifs <;> omega

private theorem ds1321_longer_interval {V : Type*} {G : SimpleGraph V} {S : Set V} {n q : ℕ}
    (Z : Fin n ↪ V) (inside : ∀ i, Z i∈S) (cycle : ds1321_chords G Z 1)
    (a b : Fin n) (ab : a.val<b.val) (qh : b.val-a.val<q) (P : Fin (q+1) ↪ V) (path : ds1321_line G P)
    (pS : ∀ i, P i∈S) (head : P 0=Z a) (last : P (Fin.last q)=Z b)
    (off : ∀ i j, P i=Z j → a.val≤j.val ∧ j.val≤b.val) : ∃ L, n<L ∧ ds1321_mono_order G S L := by
  let d := b.val-a.val
  have ha := a.isLt; have hb := b.isLt
  let rot := (⟨ds1321_offset a,ds1321_offset_injective a⟩ : Fin n ↪ Fin n).trans Z
  apply ds1321_longer_arc (d:=d) rot (fun i => inside _) (ds1321_offset_cycle _ cycle a)
    (by dsimp [d];omega) (by dsimp [d];omega) qh P path pS
  · rw [head]; apply congrArg Z; apply Fin.ext; dsimp [rot,ds1321_offset]; split <;> omega
  · rw [last]; apply congrArg Z; apply Fin.ext; dsimp [rot,ds1321_offset,d]; split <;> omega
  · intro i j eq
    have h := off i (ds1321_offset a j) eq
    have hj := j.isLt
    dsimp only [ds1321_offset,d] at h ⊢; split at h <;> omega

private theorem ds1321_longer_list_interval {V : Type*} {G : SimpleGraph V} {S : Set V} {n : ℕ}
    (Z : Fin n ↪ V) (inside : ∀ i, Z i∈S) (cycle : ds1321_chords G Z 1) (a b : Fin n) (ab : a.val < b.val)
    (P : List V) (long : b.val-a.val+2 ≤ P.length) (nd : P.Nodup) (ch : P.IsChain G.Adj)
    (sub : ∀ v∈P, v∈S) (head : P.head?=some (Z a)) (last : P.getLast?=some (Z b))
    (off : ∀ j, Z j∈P → a.val ≤ j.val ∧ j.val ≤ b.val) : ∃ L, n < L ∧ ds1321_mono_order G S L := by
  let q := P.length-1
  have len : q+1=P.length := by dsimp [q]; omega
  let A : Fin (q+1) ↪ V := ⟨fun i => P.get (Fin.cast len i),fun i j e =>
    Fin.ext (congrArg (fun v : Fin P.length => v.val) (List.nodup_iff_injective_get.mp nd e))⟩
  have pa : ds1321_line G A := by
    intro i j ij
    have jj : j.val < P.length := by have h := j.isLt; omega
    have h := List.isChain_iff_getElem.mp ch i.val (by omega)
    change G.Adj (P.get ⟨i.val,by omega⟩) (P.get ⟨j.val,jj⟩)
    simpa only [List.get_eq_getElem,ij] using h
  apply ds1321_longer_interval Z inside cycle a b ab (show b.val-a.val < q by dsimp [q];omega) A pa
    (fun i => sub _ (List.get_mem _ _))
  · change P[0]'(by omega)=Z a
    simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega : 0 < P.length), Option.some.injEq] using head
  · change P[q]'(by omega)=Z b
    simpa only [q,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : P.length-1 < P.length),Option.some.injEq] using last
  · intro i j e
    exact off j (e ▸ List.get_mem P (Fin.cast len i))

private theorem ds1321_word_neighbor {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V)
    (w : ds1321_cert_word) (bridge : Option ℕ) (good : ∀ l∈ds1321_cert_guards false bridge w, ds1321_bool_color G f l.1=l.2)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : ds1321_cert_edge a b∈ds1321_cert_edges w.2)
    (real : w.1=false ∨ some (ds1321_cert_edge a b)≠bridge) :
    decide (G.Adj (f a) (f b))=w.1 := by
  rw [←ds1321_bool_edge G f ha hb]
  apply good (ds1321_cert_edge a b,w.1)
  dsimp only [ds1321_cert_guards,if_false]
  apply List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨e,?_⟩,rfl⟩
  rcases real with h|h <;> simp [h]

private theorem ds1321_word_chain {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V)
    (w : ds1321_cert_word) (bound : ∀ a∈w.2, a < 16) (nd : (w.2.map f).Nodup)
    (good : ∀ l∈ds1321_cert_guards false none w, ds1321_bool_color G f l.1=l.2) :
    (w.2.map f).IsChain (if w.1 then G.Adj else Gᶜ.Adj) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have h : i+1 < w.2.length := by simpa using hi
  let j : Fin (w.2.length-1) := ⟨i,by omega⟩
  have e : ds1321_cert_edge w.2[i] w.2[i+1]∈ds1321_cert_edges w.2 := List.mem_ofFn.mpr ⟨j,rfl⟩
  have col := ds1321_word_neighbor G f w none good (bound _ (List.getElem_mem ..)) (bound _ (List.getElem_mem ..)) e (Or.inr (by simp))
  simp only [List.getElem_map]
  cases eq : w.1
  · simp only [Bool.false_eq_true,if_false]
    refine ⟨?_,of_decide_eq_false (col.trans eq)⟩
    intro same
    have eq := List.nodup_iff_injective_get.mp nd (a₁:=⟨i,by omega⟩) (a₂:=⟨i+1,hi⟩)
      (by simpa using same)
    have h := congrArg Fin.val eq; dsimp at h; omega
  · simp only [if_true]
    exact of_decide_eq_true (col.trans eq)

-- Realize a purely numerical red witness in a consecutive window on the longest red cycle.
private theorem ds1321_window_obstruction {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {N : ℕ} (Z : Fin N ↪ V) (inside : ∀ i, Z i∈S) (cycle : ds1321_chords G Z 1)
    (maximal : ∀ l, ds1321_mono_order G (S:Set V) l → l ≤ N)
    (start k : ℕ) (endLt : start+k < N) (bound : k+5 ≤ 16) (f : ℕ → V) (fS : ∀ i < k+5, f i∈S)
    (fi : ∀ i < k+5, ∀ j < k+5, f i=f j → i=j)
    (order : ∀ i, ∀ h : i ≤ k, f i=Z ⟨start+i,by omega⟩)
    (outside : ∀ i, k < i → i < k+5 → ∀ j, f i≠Z j)
    (w : ds1321_cert_word) (red : w.1=true) (all : ∀ i∈w.2, i < k+5) (nd : w.2.Nodup)
    (i j : ℕ) (ij : i < j) (jk : j ≤ k) (h : w.2.head?=some i) (l : w.2.getLast?=some j)
    (len : j-i+2 ≤ w.2.length) (locality : ∀ y∈w.2, i ≤ y ∧ y ≤ j ∨ k < y)
    (good : ∀ l∈ds1321_cert_guards false none w, ds1321_bool_color G f l.1=l.2) : False := by
  let P := w.2.map f
  have simple : P.Nodup := nd.map_on (fun a ha b hb => fi a (all _ ha) b (all _ hb))
  have path := ds1321_word_chain G f w (fun a ha => lt_of_lt_of_le (all a ha) bound) simple good
  simp only [red,if_true] at path
  let a : Fin N := ⟨start+i,by omega⟩
  let b : Fin N := ⟨start+j,by omega⟩
  obtain ⟨L,greater,hL⟩ := ds1321_longer_list_interval Z inside cycle a b (by dsimp [a,b];omega) P
      (by dsimp only [P,a,b]; rw [List.length_map]; omega) simple path
      (fun v hv => by obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv; exact fS x (all x hx))
      (by simp [P,h,a,order i (by omega)]) (by simp [P,l,b,order j jk]) (by
        intro u hu
        obtain ⟨x,hx,eq⟩ := List.mem_map.mp hu
        rcases locality x hx with hl|beyond
        · rw [order x (by omega)] at eq
          have e := congrArg Fin.val (Z.injective eq)
          dsimp [a,b] at *; omega
        · exact (outside x beyond (all x hx) u eq).elim)
  exact (not_lt_of_ge (maximal L hL)) greater

-- The first chosen column has position one, leaving position zero free at the cut.
private def ds1321_alt_rows {V : Type*} (B : SimpleGraph V) (C : ℕ → V) (D : Finset V) (L s : ℕ)
    (U : ℕ → V) (p : ℕ → ℕ) : Prop :=
  (∀ i < s, U i∈D) ∧ (∀ i < s, ∀ j < s, U i=U j → i=j) ∧ p 0=1 ∧
  (∀ i, i+1 < s → i+1 ≤ p i ∧ p i ≤ 2*i+1 ∧ p i+3 ≤ L) ∧
  (∀ i, i+2 < s → p i < p (i+1) ∧ p (i+1) ≤ p i+2) ∧
  ∀ i, i+1 < s → B.Adj (U i) (C (p i)) ∧ B.Adj (U (i+1)) (C (p i))

private def ds1321_alt {V : Type*} (B : SimpleGraph V) (C : ℕ → V) (D : Finset V) (L s : ℕ) : Prop :=
  ∃ U p, ds1321_alt_rows B C D L s U p

private def ds1321_cycle_point {V : Type*} {L : ℕ} (Z : Fin L ↪ V) (pos : 0 < L) (i : ℕ) : V := Z ⟨i%L,Nat.mod_lt _ pos⟩

private theorem ds1321_spare_rows {V : Type*} [DecidableEq V] (D : Finset V) (s : ℕ) (hs : 2 ≤ s) (room : s+2 ≤ D.card)
    (U : ℕ → V) (inside : ∀ i < s, U i∈D) (inj : ∀ i < s, ∀ j < s, U i=U j → i=j) :
    ∃ E : ℕ → V, E 0=U (s-2) ∧ E 1=U (s-1) ∧ (∀ i < 4, E i∈D) ∧
      (∀ i < 4, ∀ j < 4, E i=E j → i=j) ∧ ∀ i < 4, ∀ j < s-2, E i≠U j := by
  classical
  let F : Fin s ↪ V := ⟨fun i => U i,fun i j h => Fin.ext (inj _ i.isLt _ j.isLt h)⟩
  let used := Finset.univ.map F
  have sub : used⊆D := by
    intro v h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact inside _ i.isLt
  have card : used.card=s := by simp [used]
  obtain ⟨X,hX⟩ := ds1321_pick (D \ used) 2 (by rw [Finset.card_sdiff_of_subset sub,card]; omega)
  have fresh (i : Fin 2) (j : ℕ) (hj : j < s) : X i≠U j := fun h =>
    (Finset.mem_sdiff.mp (hX i)).2 (h ▸ Finset.mem_map.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩)
  let E (i : ℕ) := if i=0 then U (s-2) else if i=1 then U (s-1) else if i=2 then X 0 else X 1
  refine ⟨E,by simp [E],by simp [E],?_,?_,?_⟩
  · intro i hi; dsimp only [E]; split <;> try split <;> try split
    all_goals first | exact inside _ (by omega) | exact (Finset.mem_sdiff.mp (hX _)).1
  · intro i hi j hj eq
    have diff : U (s-2)≠U (s-1) := fun h => by have := inj _ (by omega) _ (by omega) h; omega
    have xx : X 0≠X 1 := fun h => (by decide : (0:Fin 2)≠1) (X.injective h)
    interval_cases i <;> interval_cases j
    all_goals first | rfl | exact (diff eq).elim | exact (diff eq.symm).elim | exact (xx eq).elim | exact (xx eq.symm).elim
                    | exact (fresh 0 (s-2) (by omega) eq).elim | exact (fresh 0 (s-1) (by omega) eq).elim
                    | exact (fresh 1 (s-2) (by omega) eq).elim | exact (fresh 1 (s-1) (by omega) eq).elim
                    | exact (fresh 0 (s-2) (by omega) eq.symm).elim | exact (fresh 0 (s-1) (by omega) eq.symm).elim
                    | exact (fresh 1 (s-2) (by omega) eq.symm).elim | exact (fresh 1 (s-1) (by omega) eq.symm).elim
  · intro i hi j hj e; dsimp only [E] at e
    split at e
    · have := inj _ (by omega) _ (by omega) e; omega
    split at e
    · have := inj _ (by omega) _ (by omega) e; omega
    split at e <;> exact fresh _ _ (by omega) e

private theorem ds1321_alt_extend {V : Type*} {B : SimpleGraph V} {C : ℕ → V} {D : Finset V} {L s : ℕ}
    {U : ℕ → V} {p : ℕ → ℕ} (old : ds1321_alt_rows B C D L s U p) (hs : 3 ≤ s)
    (a b c : V) (ad : a∈D) (bd : b∈D) (cd : c∈D) (ab : a≠b) (bc : b≠c) (ac : a≠c)
    (fresh : ∀ i < s-2, U i≠a ∧ U i≠b ∧ U i≠c)
    (x y : ℕ) (hx : p (s-3) < x) (xgap : x ≤ p (s-3)+2) (hy : x < y) (ygap : y ≤ x+2) (limit : y+3 ≤ L)
    (ea : B.Adj a (C (p (s-3)))) (ax : B.Adj a (C x)) (bx : B.Adj b (C x))
    (by' : B.Adj b (C y)) (cy : B.Adj c (C y)) : ds1321_alt B C D L (s+1) := by
  obtain ⟨inside,inj,first,pos,steps,edges⟩ := old
  let U' (i : ℕ) := if i < s-2 then U i else if i=s-2 then a else if i=s-1 then b else c
  let p' (i : ℕ) := if i < s-2 then p i else if i=s-2 then x else y
  have pre (i) (h : i < s-2) : U' i=U i := by simp [U',h]
  have pp (i) (h : i < s-2) : p' i=p i := by simp [p',h]
  have ra : U' (s-2)=a := by simp [U']
  have rb : U' (s-1)=b := by dsimp only [U']; split_ifs <;> first | rfl | omega
  have rc : U' s=c := by dsimp only [U']; split_ifs <;> first | rfl | omega
  have x' : p' (s-2)=x := by simp [p']
  have y' : p' (s-1)=y := by dsimp only [p']; split_ifs <;> first | rfl | omega
  have hp := pos (s-3) (by omega)
  refine ⟨U',p',?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases small : i < s-2
    · rw [pre _ small]; exact inside _ (by omega)
    rcases (show i=s-2 ∨ i=s-1 ∨ i=s by omega) with ie|ie|ie <;> subst i <;> simp only [ra,rb,rc] <;> assumption
  · intro i hi j hj e
    by_cases im : i < s-2
    · rw [pre _ im] at e
      by_cases jm : j < s-2
      · rw [pre _ jm] at e; exact inj _ (by omega) _ (by omega) e
      obtain ⟨fa,fb,fc⟩ := fresh i im
      rcases (show j=s-2 ∨ j=s-1 ∨ j=s by omega) with rfl|rfl|rfl <;> simp only [ra,rb,rc] at e <;> contradiction
    by_cases jm : j < s-2
    · rw [pre _ jm] at e; obtain ⟨fa,fb,fc⟩ := fresh j jm
      rcases (show i=s-2 ∨ i=s-1 ∨ i=s by omega) with ie|ie|ie <;> subst i <;> simp only [ra,rb,rc] at e <;> first | exact (fa e.symm).elim | exact (fb e.symm).elim | exact (fc e.symm).elim
    rcases (show i=s-2 ∨ i=s-1 ∨ i=s by omega) with ie|ie|ie <;> subst i <;>
      rcases (show j=s-2 ∨ j=s-1 ∨ j=s by omega) with rfl|rfl|rfl <;> first | rfl | simp only [ra,rb,rc] at e; first | contradiction | exact (ab e.symm).elim | exact (bc e.symm).elim | exact (ac e.symm).elim
  · rw [pp 0 (by omega),first]
  · intro i hi
    by_cases small : i < s-2
    · rw [pp _ small]; exact pos i (by omega)
    rcases (show i=s-2 ∨ i=s-1 by omega) with rfl|rfl
    · rw [x']; omega
    · rw [y']; omega
  · intro i hi
    by_cases small : i+1 < s-2
    · rw [pp i (by omega),pp (i+1) small]; exact steps _ (by omega)
    rcases (show i=s-3 ∨ i=s-2 by omega) with rfl|rfl
    · rw [pp _ (by omega),show s-3+1=s-2 by omega,x']; exact ⟨hx,xgap⟩
    · rw [x',show s-2+1=s-1 by omega,y']; exact ⟨hy,ygap⟩
  · intro i hi
    by_cases small : i+1 < s-2
    · rw [pre i (by omega),pp i (by omega),pre (i+1) small]; exact edges _ (by omega)
    rcases (show i=s-3 ∨ i=s-2 ∨ i=s-1 by omega) with rfl|rfl|rfl
    · rw [pre _ (by omega),pp _ (by omega),show s-3+1=s-2 by omega,ra]
      exact ⟨(edges (s-3) (by omega)).1,ea⟩
    · rw [ra,x',show s-2+1=s-1 by omega,rb]; exact ⟨ax,bx⟩
    · rw [rb,y',show s-1+1=s by omega,rc]; exact ⟨by',cy⟩

-- Alternatives decoded from a local alternating-path certificate.
private theorem ds1321_grow_decode {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {N : ℕ} (Z : Fin N ↪ V) (inside : ∀ i, Z i∈S) (cy : ds1321_chords G Z 1)
    (mx : ∀ l, ds1321_mono_order G (S:Set V) l → l ≤ N)
    (start h last bd : ℕ) (cap : start+last < N) (size : last+5 ≤ 16) (f : ℕ → V)
    (fS : ∀ i < last+5, f i∈S) (fi : ∀ i < last+5, ∀ j < last+5, f i=f j → i=j)
    (ord : ∀ i, ∀ h : i ≤ last, f i=Z ⟨start+i,by omega⟩)
    (ex : ∀ i, last < i → i < last+5 → ∀ j, f i≠Z j)
    (cert : ∃ w : ds1321_cert_word, ds1321_cert_growing h last bd false w=true ∧
      ∀ e∈ds1321_cert_guards false none w, ds1321_bool_color G f e.1=e.2) :
    ∃ u x v y w : ℕ, last < u ∧ u < last+5 ∧ last < v ∧ v < last+5 ∧ last < w ∧ w < last+5 ∧
      u≠v ∧ u≠w ∧ v≠w ∧ h < x ∧ x ≤ h+2 ∧ x < y ∧ y ≤ x+2 ∧ y ≤ bd ∧
      Gᶜ.Adj (f u) (f h) ∧ Gᶜ.Adj (f u) (f x) ∧ Gᶜ.Adj (f v) (f x) ∧
      Gᶜ.Adj (f v) (f y) ∧ Gᶜ.Adj (f w) (f y) := by
  classical
  obtain ⟨⟨red,P⟩,shape,good⟩ := cert
  cases red with
  | true =>
    cases hd : P.head? with
    | none => simp [ds1321_cert_growing,hd] at shape
    | some i =>
      cases tl : P.getLast? with
      | none => simp [ds1321_cert_growing,hd,tl] at shape
      | some j =>
        simp [ds1321_cert_growing,hd,tl] at shape
        apply False.elim
        apply ds1321_window_obstruction G S Z inside cy mx start last cap size f fS fi ord ex (true,P) rfl
          shape.1.2 shape.1.1 i j shape.2.1.1 shape.2.1.2.1 hd tl _ shape.2.2 good
        change j-i+2 ≤ P.length
        have less := shape.2.1.1
        have len := shape.2.1.2.2
        omega
  | false =>
    obtain ⟨a,u,x,v,y,w,rfl⟩ : ∃ a u x v y w, P=[a,u,x,v,y,w] := by
      rcases P with _|⟨a,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨u,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨x,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨v,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨y,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨w,P⟩
      · simp [ds1321_cert_growing] at shape
      cases P with
      | nil => exact ⟨a,u,x,v,y,w,rfl⟩
      | cons a xs => simp [ds1321_cert_growing] at shape
    have nd : [a,u,x,v,y,w].Nodup := (of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1))
    have bounded (z) (mem : z∈[a,u,x,v,y,w]) : z < last+5 :=
      of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2 z mem)
    have ch := ds1321_word_chain G f (false,[a,u,x,v,y,w]) (fun z mem => lt_of_lt_of_le (bounded z mem) size)
      (nd.map_on (fun z hz w hw => fi _ (bounded _ hz) _ (bounded _ hw))) good
    simp [ds1321_cert_growing] at shape
    simp only [List.map_cons,List.map_nil,List.isChain_cons_cons,List.isChain_singleton,and_true,Bool.false_eq_true,if_false] at ch
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,and_true,List.nodup_nil] at nd
    refine ⟨u,x,v,y,w,?_,bounded _ (by simp),?_,bounded _ (by simp),?_,bounded _ (by simp),?_⟩ <;> try tauto
    rcases ch with ⟨c0,c1,c2,c3,c4⟩
    have eq : a=h := by tauto
    subst a
    have c0' := c0.symm; have c2' := c2.symm; have c4' := c4.symm
    tauto

private theorem ds1321_cycle_window {V : Type*} [DecidableEq V] {N : ℕ} (Z : Fin N ↪ V)
    (S : Finset V) (inside : ∀ i, Z i∈S) (start last : ℕ) (cap : start+last < N)
    (E : ℕ → V) (es : ∀ i < 4, E i∈S) (ei : ∀ i < 4, ∀ j < 4, E i=E j → i=j)
    (dis : ∀ i < 4, ∀ j, E i≠Z j) :
    ∃ f : ℕ → V, (∀ i, ∀ hi : i ≤ last, f i=Z ⟨start+i,by omega⟩) ∧
      (∀ i, last < i → i < last+5 → f i=E (i-last-1)) ∧ (∀ i < last+5, f i∈S) ∧
      (∀ i < last+5, ∀ j < last+5, f i=f j → i=j) ∧ ∀ i, last < i → i < last+5 → ∀ j, f i≠Z j := by
  let f (i : ℕ) := if h : i ≤ last then Z ⟨start+i,by omega⟩ else E (i-last-1)
  refine ⟨f,fun i hi => by simp [f,hi],fun i hi _ => by simp [f,show ¬i ≤ last by omega],?_,?_,?_⟩
  · intro i hi; dsimp only [f]; split
    · exact inside _
    · exact es _ (by omega)
  · intro i hi j hj eq; dsimp only [f] at eq; split at eq <;> split at eq
    · have e := congrArg Fin.val (Z.injective eq); dsimp at e; omega
    · exact (dis _ (by omega) _ eq.symm).elim
    · exact (dis _ (by omega) _ eq).elim
    · have e := ei _ (by omega) _ (by omega) eq; omega
  · intro i hi h j; simpa [f,show ¬i ≤ last by omega] using dis (i-last-1) (by omega) j

private theorem ds1321_normal_growth {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N k s : ℕ} (hn : 2*k-2 ≤ N) (sk : s < k-1) (hs : 3 ≤ s)
    (S D : Finset V) (Z : Fin N ↪ V) (zS : ∀ i, Z i∈S) (cy : ds1321_chords G Z 1)
    (mx : ∀ l, ds1321_mono_order G (S:Set V) l → l ≤ N)
    (dS : D⊆S) (dis : ∀ x∈D, ∀ j, x≠Z j) (count : k ≤ D.card)
    (alt : ds1321_alt Gᶜ (ds1321_cycle_point Z (by omega)) D N s) :
    ds1321_alt Gᶜ (ds1321_cycle_point Z (by omega)) D N (s+1) := by
  classical
  obtain ⟨U,p,old⟩ := alt
  obtain ⟨inU,ui,p0,pos,step,edge⟩ := old
  let t := p (s-2)
  let a := p (s-3)
  have ap := pos (s-3) (by omega)
  have tp := pos (s-2) (by omega)
  have gap := step (s-3) (by omega)
  have succ : s-3+1=s-2 := by omega
  have succ' : s-2+1=s-1 := by omega
  rw [succ] at gap
  change a < t ∧ t ≤ a+2 at gap
  change _ ≤ a ∧ a ≤ _ ∧ a+3 ≤ N at ap
  change _ ≤ t ∧ t ≤ _ ∧ t+3 ≤ N at tp
  let st := t-2
  have endLt : st+6 < N := by dsimp [st]; omega
  obtain ⟨E,e0,e1,eD,ei,fresh⟩ := ds1321_spare_rows D s (by omega) (by omega) U inU ui
  obtain ⟨f,ord,outer,fS,fi,off⟩ := ds1321_cycle_window Z S zS st 6 endLt E (fun i hi => dS (eD i hi))
    ei (fun i hi => dis _ (eD i hi))
  let C := ds1321_cycle_point Z (show 0 < N by omega)
  have cpt (i) (h : i ≤ 6) : f i=C (st+i) := by
    rw [ord i h]; dsimp [C,ds1321_cycle_point]; congr 2; simp [Nat.mod_eq_of_lt (by omega : st+i < N)]
  have rr (i : ℕ) (hi : i < 6) : ds1321_bool_color G f (ds1321_cert_edge i (i+1))=true := by
    rw [ds1321_bool_edge G f (by omega) (by omega),ord i (by omega),ord (i+1) (by omega)]
    exact decide_eq_true (cy _ _ (Or.inl (by dsimp;omega)))
  have ea := (edge (s-3) (by omega)).2
  rw [succ] at ea
  have tb := edge (s-2) (by omega)
  rw [succ'] at tb
  have rows7 : f 7=U (s-2) := (outer 7 (by decide) (by decide)).trans e0
  have rows8 : f 8=U (s-1) := (outer 8 (by decide) (by decide)).trans e1
  have atT : f 2=C t := by rw [cpt 2 (by decide)]; congr 1; dsimp [st];omega
  have blue (i j) (hi : i < 16) (hj : j < 16) (adj : Gᶜ.Adj (f i) (f j)) :
      ds1321_bool_color G f (ds1321_cert_edge i j)=false := by
    rw [ds1321_bool_edge G f hi hj]; exact decide_eq_false adj.2
  have uT := blue 2 7 (by decide) (by decide) (by rw [atT,rows7];exact tb.1.symm)
  have vT := blue 2 8 (by decide) (by decide) (by rw [atT,rows8];exact tb.2.symm)
  have run (h bd : ℕ) (bd6 : bd ≤ 6) (hh : st+h=a) (hBd : st+bd+3 ≤ N)
      (cert : ∃ w : ds1321_cert_word, ds1321_cert_growing h 6 bd false w=true ∧
        ∀ e∈ds1321_cert_guards false none w, ds1321_bool_color G f e.1=e.2) :
      ds1321_alt Gᶜ C D N (s+1) := by
    obtain ⟨u,x,v,y,w,lu,us,lv,vs,lw,ws,uv,uw,vw,hx,xh,xy,yx,yb,b0,b1,b2,b3,b4⟩ :=
      ds1321_grow_decode G S Z zS cy mx st h 6 bd endLt (by decide) f fS fi ord off cert
    have hu := outer u lu us; have hv := outer v lv vs; have hw := outer w lw ws
    have x6 : x ≤ 6 := by omega
    have y6 : y ≤ 6 := by omega
    have h6 : h ≤ 6 := by omega
    rw [cpt h h6,hh] at b0
    rw [cpt x x6] at b1 b2
    rw [cpt y y6] at b3 b4
    apply ds1321_alt_extend (U:=U) (p:=p) ⟨inU,ui,p0,pos,step,edge⟩ hs (f u) (f v) (f w)
      (hu.symm ▸ eD _ (by omega)) (hv.symm ▸ eD _ (by omega)) (hw.symm ▸ eD _ (by omega))
      (fun e => uv (fi _ us _ vs e)) (fun e => vw (fi _ vs _ ws e)) (fun e => uw (fi _ us _ ws e)) _
      (st+x) (st+y) (by dsimp [a] at hh;omega) (by dsimp [a] at hh;omega) (by omega) (by omega) (by omega) b0 b1 b2 b3 b4
    intro i hi; rw [hu,hv,hw]
    exact ⟨Ne.symm (fresh _ (by omega) _ hi),Ne.symm (fresh _ (by omega) _ hi),Ne.symm (fresh _ (by omega) _ hi)⟩
  by_cases one : t=a+1
  · have h1 : st+1=a := by dsimp [st];omega
    have ba := blue 1 7 (by decide) (by decide) (by rw [cpt 1 (by decide),h1,rows7];exact ea.symm)
    apply run 1 5 (by decide) h1 (by dsimp [st];omega)
    apply ds1321_certificate_grow1
    intro e mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact rr 0 (by decide) | exact rr 1 (by decide) | exact rr 2 (by decide)
                    | exact rr 3 (by decide) | exact rr 4 (by decide) | exact rr 5 (by decide) | exact ba | exact uT | exact vT
  · have h0 : st+0=a := by dsimp [st];omega
    have ba := blue 0 7 (by decide) (by decide) (by rw [cpt 0 (by decide),h0,rows7];exact ea.symm)
    apply run 0 4 (by decide) h0 (by dsimp [st];omega)
    apply ds1321_certificate_grow2
    intro e mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact rr 0 (by decide) | exact rr 1 (by decide) | exact rr 2 (by decide)
                    | exact rr 3 (by decide) | exact rr 4 (by decide) | exact rr 5 (by decide) | exact ba | exact uT | exact vT

private theorem ds1321_start_decode {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {N : ℕ} (Z : Fin N ↪ V) (inside : ∀ i, Z i∈S) (cy : ds1321_chords G Z 1)
    (mx : ∀ l, ds1321_mono_order G (S:Set V) l → l ≤ N) (st : ℕ) (cap : st+3 < N)
    (f : ℕ → V) (fS : ∀ i < 8, f i∈S) (fi : ∀ i < 8, ∀ j < 8, f i=f j → i=j)
    (ord : ∀ i, ∀ h : i ≤ 3, f i=Z ⟨st+i,by omega⟩)
    (ex : ∀ i, 3 < i → i < 8 → ∀ j, f i≠Z j)
    (cert : ∃ w : ds1321_cert_word, ds1321_cert_growing 2 3 3 true w=true ∧
      ∀ e∈ds1321_cert_guards false none w, ds1321_bool_color G f e.1=e.2) :
    ∃ u x v y w : ℕ, 3 < u ∧ u < 8 ∧ 3 < v ∧ v < 8 ∧ 3 < w ∧ w < 8 ∧
      u≠v ∧ u≠w ∧ v≠w ∧ x < y ∧ y ≤ x+2 ∧ y ≤ 3 ∧
      Gᶜ.Adj (f u) (f x) ∧ Gᶜ.Adj (f v) (f x) ∧ Gᶜ.Adj (f v) (f y) ∧ Gᶜ.Adj (f w) (f y) := by
  classical
  obtain ⟨⟨red,P⟩,shape,good⟩ := cert
  cases red with
  | true =>
    cases hd : P.head? with
    | none => simp [ds1321_cert_growing,hd] at shape
    | some i =>
      cases tl : P.getLast? with
      | none => simp [ds1321_cert_growing,hd,tl] at shape
      | some j =>
        simp [ds1321_cert_growing,hd,tl] at shape
        apply False.elim
        apply ds1321_window_obstruction G S Z inside cy mx st 3 cap (by decide) f fS fi ord ex (true,P) rfl
          shape.1.2 shape.1.1 i j shape.2.1.1 shape.2.1.2.1 hd tl _ shape.2.2 good
        change j-i+2 ≤ P.length
        have less := shape.2.1.1
        have len := shape.2.1.2.2
        omega
  | false =>
    obtain ⟨u,x,v,y,w,rfl⟩ : ∃ u x v y w, P=[u,x,v,y,w] := by
      rcases P with _|⟨u,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨x,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨v,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨y,P⟩
      · simp [ds1321_cert_growing] at shape
      rcases P with _|⟨w,P⟩
      · simp [ds1321_cert_growing] at shape
      cases P with
      | nil => exact ⟨u,x,v,y,w,rfl⟩
      | cons a xs => simp [ds1321_cert_growing] at shape
    have nd : [u,x,v,y,w].Nodup := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1)
    have bounded (z) (mem : z∈[u,x,v,y,w]) : z < 8 :=
      of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2 z mem)
    have ch := ds1321_word_chain G f (false,[u,x,v,y,w]) (fun z mem => lt_trans (bounded z mem) (by decide : 8 < 16))
      (nd.map_on (fun z hz w hw => fi _ (bounded _ hz) _ (bounded _ hw))) good
    simp [ds1321_cert_growing] at shape
    simp only [List.map_cons,List.map_nil,List.isChain_cons_cons,List.isChain_singleton,and_true,Bool.false_eq_true,if_false] at ch
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,and_true,List.nodup_nil] at nd
    rcases ch with ⟨c0,c1,c2,c3⟩
    have c1' := c1.symm; have c3' := c3.symm
    refine ⟨u,x,v,y,w,?_,bounded _ (by simp),?_,bounded _ (by simp),?_,bounded _ (by simp),?_⟩ <;> tauto

private theorem ds1321_start_alt {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : ℕ} (hn : 6 ≤ N) (S D : Finset V) (Z : Fin N ↪ V) (zS : ∀ i, Z i∈S) (cy : ds1321_chords G Z 1)
    (mx : ∀ l, ds1321_mono_order G (S:Set V) l → l ≤ N)
    (dS : D⊆S) (dis : ∀ x∈D, ∀ j, x≠Z j) (count : 4 ≤ D.card) :
    ∃ Z' : Fin N ↪ V, (∀ i, Z' i∈S) ∧ (∀ x∈D, ∀ j, x≠Z' j) ∧ ds1321_chords G Z' 1 ∧
      ds1321_alt Gᶜ (ds1321_cycle_point Z' (by omega)) D N 3 := by
  classical
  let col (b : Bool) : Fin N := ⟨if b then 3 else 2,by split <;> omega⟩
  have hit (x) (xd : x∈D) : ∃ b, Gᶜ.Adj x (Z (col b)) := by
    by_contra! none
    have red (b : Bool) : G.Adj x (Z (col b)) := by
      by_contra h; exact none b ⟨dis _ xd _,h⟩
    let i := col false
    let j := col true
    obtain ⟨L,big,mono⟩ := ds1321_longer_list_interval Z zS cy i j (by change 2 < 3; decide)
      [Z i,x,Z j] (by change 3-2+2 ≤ 3; decide) (by simp [dis x xd,Ne.symm (dis x xd i),show Z i≠Z j from fun e =>
        (by decide : (2:ℕ)≠3) (congrArg Fin.val (Z.injective e))]) (by simpa [i,j] using And.intro (red false).symm (red true))
      (by intro v h; simp at h;rcases h with rfl|rfl|rfl <;> first | exact zS _ | exact dS xd)
      rfl rfl (by intro u h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
                  rcases h with e|e|e
                  · have eq := congrArg Fin.val (Z.injective e); dsimp [i,j,col] at *;omega
                  · exact (dis x xd u e.symm).elim
                  · have eq := congrArg Fin.val (Z.injective e); dsimp [i,j,col] at *;omega)
    exact (not_lt_of_ge (mx L mono)) big
  obtain ⟨X,inX⟩ := ds1321_pick D 3 (by omega)
  have seed (i j : Fin 3) (ij : i≠j) (b : Bool) (a0 : Gᶜ.Adj (X i) (Z (col b))) (a1 : Gᶜ.Adj (X j) (Z (col b))) :
      ∃ st u v, st ≤ 1 ∧ u∈D ∧ v∈D ∧ u≠v ∧ Gᶜ.Adj u (ds1321_cycle_point Z (by omega) (st+2)) ∧ Gᶜ.Adj v (ds1321_cycle_point Z (by omega) (st+2)) := by
    cases b
    · refine ⟨0,X i,X j,by decide,inX i,inX j,fun e => ij (X.injective e),?_,?_⟩ <;> simpa [ds1321_cycle_point,col,Nat.mod_eq_of_lt (by omega : 2 < N)] using (by first | exact a0 | exact a1)
    · refine ⟨1,X i,X j,by decide,inX i,inX j,fun e => ij (X.injective e),?_,?_⟩ <;> simpa [ds1321_cycle_point,col,Nat.mod_eq_of_lt (by omega : 3 < N)] using (by first | exact a0 | exact a1)
  have starts := ds_three_bits (G:=Gᶜ) (X 0) (X 1) (X 2) (fun b => Z (col b))
    (hit _ (inX 0)) (hit _ (inX 1)) (hit _ (inX 2))
  obtain ⟨st,u,v,st1,ud,vd,uv,ub,vb⟩ := starts.elim
    (fun ⟨b,e,e'⟩ => seed 0 1 (by decide) b e e')
    (fun alt => alt.elim (fun ⟨b,e,e'⟩ => seed 0 2 (by decide) b e e') (fun ⟨b,e,e'⟩ => seed 1 2 (by decide) b e e'))
  let U (i : ℕ) := if i=0 then u else v
  obtain ⟨E,e0,e1,eD,ei,_⟩ := ds1321_spare_rows D 2 (by decide) count U
    (by intro i hi; dsimp [U];split <;> assumption)
    (by intro i hi j hj e; interval_cases i <;> interval_cases j <;> first | rfl | exact (uv e).elim | exact (uv e.symm).elim)
  obtain ⟨f,ord,outer,fS,fi,off⟩ := ds1321_cycle_window Z S zS st 3 (by omega) E (fun i hi => dS (eD i hi))
    ei (fun i hi => dis _ (eD i hi))
  have rr (i : ℕ) (hi : i < 3) : ds1321_bool_color G f (ds1321_cert_edge i (i+1))=true := by
    rw [ds1321_bool_edge G f (by omega) (by omega),ord i (by omega),ord (i+1) (by omega)]
    exact decide_eq_true (cy _ _ (Or.inl (by dsimp;omega)))
  have ef4 : f 4=u := (outer 4 (by decide) (by decide)).trans e0
  have ef5 : f 5=v := (outer 5 (by decide) (by decide)).trans e1
  have b4 : ds1321_bool_color G f (ds1321_cert_edge 2 4)=false := by
    rw [ds1321_bool_edge G f (by decide) (by decide),ord 2 (by decide),ef4]; apply decide_eq_false; simpa [ds1321_cycle_point,Nat.mod_eq_of_lt (by omega : st+2 < N)] using ub.symm.2
  have b5 : ds1321_bool_color G f (ds1321_cert_edge 2 5)=false := by
    rw [ds1321_bool_edge G f (by decide) (by decide),ord 2 (by decide),ef5]; apply decide_eq_false; simpa [ds1321_cycle_point,Nat.mod_eq_of_lt (by omega : st+2 < N)] using vb.symm.2
  have cert := ds1321_certificate_start (ds1321_bool_color G f) (by
    intro e mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact rr 0 (by decide) | exact rr 1 (by decide) | exact rr 2 (by decide) | exact b4 | exact b5)
  obtain ⟨a,x,b,y,c,la,ha,lb,hb,lc,hc,ab,ac,bc,xy,yg,y3,ax,bx,by',cy'⟩ := ds1321_start_decode
    G S Z zS cy mx st (by omega) f fS fi ord off cert
  let origin : Fin N := ⟨if st+x=0 then N-1 else st+x-1, by split <;> omega⟩
  let Z' := (⟨ds1321_offset origin,ds1321_offset_injective origin⟩ : Fin N ↪ Fin N).trans Z
  let C := ds1321_cycle_point Z' (by omega : 0 < N)
  have points (i : ℕ) (lo : x ≤ i) (hi : i ≤ y) : C (1+i-x)=f i := by
    rw [ord i (by omega)]
    apply congrArg Z; apply Fin.ext
    change (ds1321_offset origin ⟨(1+i-x)%N,Nat.mod_lt _ (by omega)⟩).val=st+i
    dsimp only [ds1321_offset,origin]
    have md : (1+i-x)%N=1+i-x := Nat.mod_eq_of_lt (by omega)
    split_ifs <;> omega
  have cx : C 1=f x := by simpa using points x le_rfl xy.le
  have yy := points y xy.le le_rfl
  let U' (i : ℕ) := if i=0 then f a else if i=1 then f b else f c
  let p (i : ℕ) := if i=0 then 1 else 1+y-x
  refine ⟨Z',fun i => zS _,fun w wd j => dis w wd _,ds1321_offset_cycle Z cy origin,U',p,?_,?_,by simp [p],?_,?_,?_⟩
  · have ins (q) (l : 3 < q) (h : q < 8) : f q∈D := by rw [outer q l h];exact eD _ (by omega)
    intro i hi; interval_cases i <;> simp [U',ins a la ha,ins b lb hb,ins c lc hc]
  · have dab : f a≠f b := fun e => ab (fi _ ha _ hb e)
    have dac : f a≠f c := fun e => ac (fi _ ha _ hc e)
    have dbc : f b≠f c := fun e => bc (fi _ hb _ hc e)
    intro i hi j hj e; interval_cases i <;> interval_cases j <;> first | rfl | exact (dab e).elim | exact (dac e).elim | exact (dbc e).elim | exact (dab e.symm).elim | exact (dac e.symm).elim | exact (dbc e.symm).elim
  · intro i hi; have : i ≤ 1 := by omega
    interval_cases i <;> simp [p] <;> omega
  · intro i hi; have : i=0 := by omega
    subst i; simp [p];omega
  · intro i hi; have : i ≤ 1 := by omega
    interval_cases i
    · change Gᶜ.Adj (f a) (C 1) ∧ Gᶜ.Adj (f b) (C 1)
      rw [cx]; exact ⟨ax,bx⟩
    · change Gᶜ.Adj (f b) (C (1+y-x)) ∧ Gᶜ.Adj (f c) (C (1+y-x))
      rw [yy]; exact ⟨by',cy'⟩

private theorem ds1321_increasing_positions {s : ℕ} (p : ℕ → ℕ) (step : ∀ i, i+2 < s → p i < p (i+1)) :
    ∀ j, j+1 < s → ∀ i, i < j → p i < p j := by
  intro j; induction j with
  | zero => omega
  | succ j ih =>
    intro small i ij
    have h := step j (by omega)
    by_cases eq : i=j
    · simpa [eq] using h
    · exact (ih (by omega) i (by omega)).trans h

private theorem ds1321_blue_core {V : Type*} {B : SimpleGraph V} {S D : Finset V} {L s : ℕ}
    (C : ℕ → V) (hs : 3 ≤ s) (cS : ∀ i < L, C i∈S) (ci : ∀ i < L, ∀ j < L, C i=C j → i=j)
    (dS : D⊆S) (dis : ∀ x∈D, ∀ i < L, x≠C i) {U : ℕ → V} {p : ℕ → ℕ}
    (alt : ds1321_alt_rows B C D L s U p) :
    ∃ P : Fin (2*(s-2)+1) ↪ V, ds1321_line B P ∧ (∀ i, P i∈S) ∧ P 0=C 1 ∧
      P (Fin.last (2*(s-2)))=C (p (s-2)) ∧
      ∀ i, (∃ j, j+1 < s ∧ P i=C (p j)) ∨ (∃ j, 0 < j ∧ j < s-1 ∧ P i=U j) := by
  obtain ⟨ud,ui,first,pos,steps,edges⟩ := alt
  have inc := ds1321_increasing_positions p (fun i hi => (steps i hi).1)
  have pi (i j : ℕ) (hi : i+1 < s) (hj : j+1 < s) (eq : p i=p j) : i=j := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact (ne_of_lt (inc j hj i h)) eq
    · exact (ne_of_gt (inc i hi j h)) eq
  let N := 2*(s-2)
  let f (i : Fin (N+1)) := if i.val%2=0 then C (p (i.val/2)) else U (i.val/2+1)
  have ib (i : Fin (N+1)) : i.val/2+1 < s := by have hh := i.isLt; dsimp only [N] at hh;omega
  have cb (i : Fin (N+1)) : p (i.val/2) < L := by have h := pos _ (ib i);omega
  have inj : Function.Injective f := by
    intro i j e
    dsimp only [f] at e
    split at e <;> split at e
    · have h := pi _ _ (ib i) (ib j) (ci _ (cb i) _ (cb j) e)
      apply Fin.ext;omega
    · exact (dis _ (ud _ (ib j)) _ (cb i) e.symm).elim
    · exact (dis _ (ud _ (ib i)) _ (cb j) e).elim
    · have h := ui _ (ib i) _ (ib j) e; apply Fin.ext;omega
  let P : Fin (N+1) ↪ V := ⟨f,inj⟩
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro i j ij; change B.Adj (f i) (f j)
    dsimp only [f]
    split <;> split
    · omega
    · have h := (edges (i.val/2) (ib i)).2.symm
      simpa only [show j.val/2=i.val/2 by omega] using h
    · have h := (edges (j.val/2) (ib j)).1
      simpa only [show i.val/2+1=j.val/2 by omega] using h
    · omega
  · intro i; change f i∈S; dsimp only [f]; split
    · exact cS _ (cb i)
    · exact dS (ud _ (ib i))
  · change f 0=C 1; simp [f,first]
  · change f (Fin.last N)=C (p (s-2)); simp [f,N]
  · intro i; change (∃ j, j+1 < s ∧ f i=C (p j)) ∨ ∃ j, 0 < j ∧ j < s-1 ∧ f i=U j
    dsimp only [f]; split
    · exact Or.inl ⟨_,ib i,rfl⟩
    · exact Or.inr ⟨i.val/2+1,by omega,by have := i.isLt; try dsimp only [N] at *;omega,rfl⟩

-- Replace one distinguished step of a simple path by a longer path with fresh internal vertices.
private theorem ds1321_fill_bridge {V : Type*} {G : SimpleGraph V} {S : Set V} {q r j : ℕ}
    (jq : j < q) (rp : 0 < r) (P : Fin (q+1) ↪ V) (T : Fin (r+1) ↪ V)
    (tp : ds1321_line G T) (line : ∀ a b : Fin (q+1), a.val+1=b.val → a.val≠j → G.Adj (P a) (P b))
    (head : T 0=P ⟨j,by omega⟩) (last : T (Fin.last r)=P ⟨j+1,by omega⟩)
    (ps : ∀ i, P i∈S) (ts : ∀ i, T i∈S) (dis : ∀ i a, 0 < a.val → a.val < r → P i≠T a) :
    ∃ X : Fin (q+r-1+1) ↪ V, ds1321_line G X ∧ (∀ i, X i∈S) ∧ X 0=P 0 ∧
      X (Fin.last (q+r-1))=P (Fin.last q) ∧
      ∀ i, (∃ a, X i=P a) ∨ ∃ a, 0 < a.val ∧ a.val < r ∧ X i=T a := by
  let N := q+r-1
  let f (i : Fin (N+1)) :=
    if a : i.val ≤ j then P ⟨i.val,by omega⟩
    else if b : i.val < j+r then T ⟨i.val-j,by omega⟩
    else P ⟨i.val+1-r,by have := i.isLt; try dsimp only [N] at *;omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have hi := i.isLt; have hk := k.isLt
    dsimp only [N] at hi hk
    dsimp only [f] at e
    split at e <;> (try split at e) <;> (try split at e) <;> (try split at e)
    all_goals first
      | exact (dis _ _ (by dsimp;omega) (by dsimp;omega) e).elim
      | exact (dis _ _ (by dsimp;omega) (by dsimp;omega) e.symm).elim
      | have h := congrArg Fin.val (P.injective e); try dsimp at h; apply Fin.ext;omega
      | have h := congrArg Fin.val (T.injective e); try dsimp at h; apply Fin.ext;omega
  let X : Fin (N+1) ↪ V := ⟨f,inj⟩
  refine ⟨X,?_,?_,?_,?_,?_⟩
  · intro i k ik; change G.Adj (f i) (f k)
    have hi := i.isLt; have hk := k.isLt; try dsimp only [N] at *
    dsimp only [f]
    split
    next ij =>
      split
      next kj => exact line _ _ ik (by dsimp;omega)
      next kj =>
        split
        next kr =>
          have ii : (⟨i.val,by omega⟩ : Fin (q+1))=⟨j,by omega⟩ := Fin.ext (by dsimp;omega)
          rw [ii,←head]; exact tp 0 _ (by dsimp;omega)
        next kr =>
          have ii : (⟨i.val,by omega⟩ : Fin (q+1))=⟨j,by omega⟩ := Fin.ext (by dsimp;omega)
          have kk : (⟨k.val+1-r,by omega⟩ : Fin (q+1))=⟨j+1,by omega⟩ := Fin.ext (by dsimp;omega)
          rw [ii,kk,←head,←last]; exact tp 0 (Fin.last r) (by dsimp;omega)
    next ij =>
      split
      next ir =>
        split
        next kj => omega
        next kj =>
          split
          next kr => exact tp _ _ (by dsimp;omega)
          next kr =>
            have kk : (⟨k.val+1-r,by omega⟩ : Fin (q+1))=⟨j+1,by omega⟩ := Fin.ext (by dsimp;omega)
            rw [kk,←last]; exact tp _ (Fin.last r) (by dsimp;omega)
      next ir =>
        split
        next kj => omega
        next kj =>
          split
          next kr => omega
          next kr => exact line _ _ (by dsimp;omega) (by dsimp;omega)
  · intro i; change f i∈S; dsimp only [f];split <;> try split
    all_goals first | exact ps _ | exact ts _
  · change f 0=P 0; simp [f]
  · change f (Fin.last N)=P (Fin.last q)
    dsimp only [f,Fin.val_last,N];split
    next => omega
    next =>
      split
      next => omega
      next => apply congrArg P;apply Fin.ext;dsimp;omega
  · intro i; change (∃ a, f i=P a) ∨ (∃ a, 0 < a.val ∧ a.val < r ∧ f i=T a)
    dsimp only [f]; split
    next => exact Or.inl ⟨_,rfl⟩
    next =>
      split
      next => exact Or.inr ⟨_,by dsimp;omega,by dsimp;omega,rfl⟩
      next => exact Or.inl ⟨_,rfl⟩

private theorem ds1321_label_pair {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (e : ds1321_cert_edge a b=ds1321_cert_edge 2 3) : a=2 ∧ b=3 ∨ a=3 ∧ b=2 := by
  by_cases h : a ≤ b
  · simp [ds1321_cert_edge,min_eq_left h,max_eq_right h] at e;omega
  · have rev : b ≤ a := by omega
    simp [ds1321_cert_edge,min_eq_right rev,max_eq_left rev] at e;omega

private theorem ds1321_reverse_line {V : Type*} {G : SimpleGraph V} {r : ℕ} (T : Fin (r+1) ↪ V)
    (line : ds1321_line G T) : ds1321_line G ((Fin.revPerm : Equiv.Perm (Fin (r+1))).toEmbedding.trans T) := by
  intro i j ij
  apply (line j.rev i.rev ?_).symm
  have hi := i.isLt; have hj := j.isLt
  simp only [Fin.val_rev];omega

private def ds1321_word_indices (p : List ℕ) (pos : 0 < p.length) (i : Fin (p.length-1+1)) : ℕ :=
  p.get ⟨i.val,by have h := i.isLt;omega⟩

private theorem ds1321_word_pair_mem (p : List ℕ) (pos : 0 < p.length) (i j : Fin (p.length-1+1))
    (ij : i.val+1=j.val) : ds1321_cert_edge (ds1321_word_indices p pos i) (ds1321_word_indices p pos j)∈ds1321_cert_edges p := by
  let v : Fin (p.length-1) := ⟨i.val,by have h := j.isLt;omega⟩
  refine List.mem_ofFn.mpr ⟨v,?_⟩
  dsimp only [v,ds1321_word_indices,List.get_eq_getElem]
  simp only [ij]

private theorem ds1321_word_pair_find (p : List ℕ) (pos : 0 < p.length)
    (hit : ds1321_cert_edge 2 3∈ds1321_cert_edges p) :
    ∃ j : ℕ, ∃ h : j < p.length-1,
      ds1321_cert_edge (ds1321_word_indices p pos ⟨j,by omega⟩)
        (ds1321_word_indices p pos ⟨j+1,by omega⟩)=ds1321_cert_edge 2 3 := by
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp hit
  exact ⟨j.val,j.isLt,eq⟩

-- The virtual edge of the four-column closing certificate is expanded in the red path.
private theorem ds1321_expand_word {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ → V) (M : ℕ) (small : M ≤ 16) (fi : ∀ i < M, ∀ j < M, f i=f j → i=j) (p : List ℕ)
    (nd : p.Nodup) (mem : ∀ i∈p, i < M) (a b : ℕ) (ha : p.head?=some a) (hb : p.getLast?=some b)
    (hit : ds1321_cert_edge 2 3∈ds1321_cert_edges p)
    (good : ∀ e∈ds1321_cert_guards false (some (ds1321_cert_edge 2 3)) (true,p), ds1321_bool_color G f e.1=e.2)
    (r : ℕ) (rp : 0 < r) (T : Fin (r+1) ↪ V) (line : ds1321_line G T)
    (th : T 0=f 2) (tl : T (Fin.last r)=f 3)
    (off : ∀ i < M, ∀ j, 0 < j.val → j.val < r → f i≠T j) :
    ∃ q : ℕ, q=p.length-1+r-1 ∧ ∃ X : Fin (q+1) ↪ V, ds1321_line G X ∧ X 0=f a ∧ X (Fin.last q)=f b ∧
      ∀ i, (∃ z < M, X i=f z) ∨ (∃ j, 0 < j.val ∧ j.val < r ∧ X i=T j) := by
  classical
  have pos : 0 < p.length := by cases p <;> simp_all
  let q := p.length-1
  let atI := ds1321_word_indices p pos
  have bounded (i : Fin (q+1)) : atI i < M := mem _ (List.get_mem _ _)
  have ainj : Function.Injective atI := fun i j e => Fin.ext (congrArg (fun z : Fin p.length => z.val) (List.nodup_iff_injective_get.mp nd e))
  let P : Fin (q+1) ↪ V := ⟨fun i => f (atI i),fun i j e => ainj (fi _ (bounded i) _ (bounded j) e)⟩
  have first : atI 0=a := by
    change p[0]'pos=a
    simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem pos,Option.some.injEq] using ha
  have last : atI (Fin.last q)=b := by
    change p[p.length-1]'(by omega)=b
    simpa only [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : p.length-1 < p.length),Option.some.injEq] using hb
  obtain ⟨j,jq,edge⟩ := ds1321_word_pair_find p pos hit
  change j < q at jq
  let i0 : Fin (q+1) := ⟨j,by omega⟩
  let i1 : Fin (q+1) := ⟨j+1,by omega⟩
  change ds1321_cert_edge (atI i0) (atI i1)=_ at edge
  have dirs := ds1321_label_pair (by have := bounded i0;omega) (by have := bounded i1;omega) edge
  have rest (i k : Fin (q+1)) (ik : i.val+1=k.val) (ne : i.val≠j) : G.Adj (P i) (P k) := by
    have different : ds1321_cert_edge (atI i) (atI k)≠ds1321_cert_edge 2 3 := by
      intro same
      have dirs' := ds1321_label_pair (by have := bounded i;omega) (by have := bounded k;omega) same
      rcases dirs with ⟨e0,e1⟩|⟨e0,e1⟩ <;> rcases dirs' with ⟨ie,ke⟩|⟨ie,ke⟩
      all_goals first
        | exact ne (congrArg Fin.val (ainj (ie.trans e0.symm)))
        | have i' := congrArg Fin.val (ainj (ie.trans e1.symm))
          have k' := congrArg Fin.val (ainj (ke.trans e0.symm))
          dsimp [i0,i1] at i' k';omega
    exact of_decide_eq_true (ds1321_word_neighbor G f (true,p) (some (ds1321_cert_edge 2 3)) good
      (by have := bounded i;omega) (by have := bounded k;omega) (ds1321_word_pair_mem p pos i k ik) (Or.inr (fun eq => different (Option.some.inj eq))))
  let H : Set V := {v | (∃ z < M, v=f z) ∨ ∃ j : Fin (r+1), 0 < j.val ∧ j.val < r ∧ v=T j}
  have ps (i) : P i∈H := Or.inl ⟨atI i,bounded i,rfl⟩
  have done (T' : Fin (r+1) ↪ V) (line' : ds1321_line G T') (h : T' 0=P i0) (l : T' (Fin.last r)=P i1)
      (sub : ∀ i, T' i∈H) (dis : ∀ i u, 0 < u.val → u.val < r → P i≠T' u) :
      ∃ X : Fin (q+r-1+1) ↪ V, ds1321_line G X ∧ X 0=f a ∧ X (Fin.last (q+r-1))=f b ∧ ∀ i, X i∈H := by
    obtain ⟨X,path,ins,head,last',_⟩ := ds1321_fill_bridge jq rp P T' line' rest h l ps sub dis
    exact ⟨X,path,head.trans (congrArg f first),last'.trans (congrArg f last),ins⟩
  have tS (j : Fin (r+1)) : T j∈H := by
    by_cases h : j.val=0
    · have eq : j=0 := Fin.ext h
      rw [eq,th]; exact Or.inl ⟨2,by rcases dirs with ⟨a,_⟩|⟨_,a⟩ <;> first | simpa [a] using bounded i0 | simpa [a] using bounded i1,rfl⟩
    by_cases l : j.val=r
    · have eq : j=Fin.last r := Fin.ext l
      rw [eq,tl]; exact Or.inl ⟨3,by rcases dirs with ⟨_,a⟩|⟨a,_⟩ <;> first | simpa [a] using bounded i0 | simpa [a] using bounded i1,rfl⟩
    · exact Or.inr ⟨j,by omega,by have := j.isLt;omega,rfl⟩
  refine ⟨q+r-1,rfl,?_⟩
  rcases dirs with ⟨e0,e1⟩|⟨e0,e1⟩
  · exact done T line (th.trans (congrArg f e0).symm) (tl.trans (congrArg f e1).symm)
      tS (fun i u hu hl => off _ (bounded i) u hu hl)
  · let T' := (Fin.revPerm : Equiv.Perm (Fin (r+1))).toEmbedding.trans T
    refine done T' (ds1321_reverse_line T line) ?_ ?_ ?_ ?_
    · change T (Fin.rev 0)=_; rw [Fin.rev_zero,tl];exact (congrArg f e0).symm
    · change T (Fin.last r).rev=_; rw [Fin.rev_last,th];exact (congrArg f e1).symm
    · exact fun i => tS _
    · intro i u hu hl
      have u0 : 0 < u.val := hu
      have ur : u.val < r := hl
      exact off _ (bounded i) u.rev (by change 0 < r+1-(u.val+1);omega) (by change r+1-(u.val+1) < r;omega)

private theorem ds1321_direct_word {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ → V) (M : ℕ) (small : M ≤ 16) (fi : ∀ i < M, ∀ j < M, f i=f j → i=j) (p : List ℕ)
    (nd : p.Nodup) (mem : ∀ i∈p, i < M) (a b : ℕ) (ha : p.head?=some a) (hb : p.getLast?=some b)
    (color : Bool) (bridge : Option ℕ) (real : color=false ∨ bridge=none)
    (good : ∀ e∈ds1321_cert_guards false bridge (color,p), ds1321_bool_color G f e.1=e.2) :
    ∃ Y : Fin (p.length-1+1) ↪ V, ds1321_line (if color then G else Gᶜ) Y ∧ Y 0=f a ∧
      Y (Fin.last (p.length-1))=f b ∧ ∀ i, ∃ z < M, Y i=f z := by
  have pos : 0 < p.length := by cases p <;> simp_all
  let atI := ds1321_word_indices p pos
  have bounded (i) : atI i < M := mem _ (List.get_mem _ _)
  have ainj : Function.Injective atI := fun i j e => Fin.ext (congrArg (fun z : Fin p.length => z.val) (List.nodup_iff_injective_get.mp nd e))
  let Y : Fin (p.length-1+1) ↪ V := ⟨fun i => f (atI i),fun i j e => ainj (fi _ (bounded i) _ (bounded j) e)⟩
  refine ⟨Y,?_,?_,?_,fun i => ⟨_,bounded i,rfl⟩⟩
  · intro i j ij
    have col := ds1321_word_neighbor G f (color,p) bridge good (lt_of_lt_of_le (bounded i) small) (lt_of_lt_of_le (bounded j) small)
      (ds1321_word_pair_mem p pos i j ij) (real.imp_right (fun h => by simp [h]))
    cases h : color
    · refine ⟨fun eq => ?_,of_decide_eq_false (col.trans h)⟩
      have e := congrArg Fin.val (Y.injective eq);omega
    · change G.Adj (f (atI i)) (f (atI j))
      exact of_decide_eq_true (col.trans h)
  · apply congrArg f;change p[0]'pos=a
    simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem pos,Option.some.injEq] using ha
  · apply congrArg f
    change p[p.length-1]'(by omega)=b
    simpa only [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : p.length-1 < p.length),Option.some.injEq] using hb

private def ds1321_terminal_pos (N t m i : ℕ) :=
  if i=0 then 1 else if i=1 then 0 else if i=2 then N-1 else t+(m+1-i)

private theorem ds1321_close_alt {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N k s : ℕ} (hn : 2*k-2 ≤ N) (small : N < 2*k) (smax : s=k-1) (hs : 3 ≤ s)
    (S D : Finset V) (Z : Fin N ↪ V) (zS : ∀ i, Z i∈S) (cy : ds1321_chords G Z 1)
    (mx : ∀ l, ds1321_mono_order G (S:Set V) l → l ≤ N)
    (dS : D⊆S) (dis : ∀ x∈D, ∀ j, x≠Z j) (count : k ≤ D.card)
    (alt : ds1321_alt Gᶜ (ds1321_cycle_point Z (by omega)) D N s) : False := by
  classical
  let C := ds1321_cycle_point Z (by omega : 0 < N)
  obtain ⟨U,p,old⟩ := alt
  obtain ⟨ud,ui,p0,pos,steps,edge⟩ := old
  let t := p (s-2)
  have tp := pos (s-2) (by omega)
  change s-2+1 ≤ t ∧ t ≤ 2*(s-2)+1 ∧ t+3 ≤ N at tp
  have t2 : 2 ≤ t := by omega
  have cmap (i) (h : i < N) : C i=Z ⟨i,h⟩ := by dsimp [C,ds1321_cycle_point];apply congrArg Z;apply Fin.ext;simp [Nat.mod_eq_of_lt h]
  have cS (i) (h : i < N) : C i∈S := by rw [cmap i h];exact zS _
  have ci (i) (hi : i < N) (j) (hj : j < N) (e : C i=C j) : i=j := by
    rw [cmap i hi,cmap j hj] at e;exact congrArg Fin.val (Z.injective e)
  have sep (x) (xd : x∈D) (i) (h : i < N) : x≠C i := by rw [cmap i h]; exact dis x xd _
  have red (i j) (hi : i < N) (hj : j < N) (step : i+1=j ∨ i+1=j+N ∨ j+1=i ∨ j+1=i+N) : G.Adj (C i) (C j) := by
    rw [cmap i hi,cmap j hj]
    rcases step with a|a|a|a
    · exact cy _ _ (Or.inl a)
    · exact cy _ _ (Or.inr a)
    · exact (cy _ _ (Or.inl a)).symm
    · exact (cy _ _ (Or.inr a)).symm
  let F : Fin s ↪ V := ⟨fun i => U i,fun i j e => Fin.ext (ui _ i.isLt _ j.isLt e)⟩
  let used := Finset.univ.map F
  have sub : used⊆D := by intro x h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact ud i i.isLt
  have usedc : used.card=s := by simp [used]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(D \ used).card by rw [Finset.card_sdiff_of_subset sub,usedc];omega)
  obtain ⟨zd,zout⟩ := Finset.mem_sdiff.mp hz
  have zU (i) (h : i < s) : z≠U i := fun e => zout (e ▸ Finset.mem_map.mpr ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩)
  have inc := ds1321_increasing_positions p (fun i hi => (steps i hi).1)
  have cols (i) (h : i+1 < s) : 1 ≤ p i ∧ p i ≤ t := by
    have bounds := pos i h
    by_cases eq : i=s-2
    · subst i;omega
    · have less := inc (s-2) (by omega) i (by omega);dsimp [t];omega
  obtain ⟨B,blueCore,bS,bh,bl,pool⟩ := ds1321_blue_core C hs cS ci dS sep ⟨ud,ui,p0,pos,steps,edge⟩
  let A : Fin (t-1+1) ↪ V := ⟨fun i => C (i.val+1),fun i j e => Fin.ext (by
    have hi := i.isLt; have hj := j.isLt;have eq := ci _ (by omega) _ (by omega) e;omega)⟩
  have redCore : ds1321_line G A := by
    intro i j ij; have hi := i.isLt;have hj := j.isLt
    apply red _ _ (by omega) (by omega);omega
  have aS (i : Fin (t-1+1)) : A i∈S := cS _ (by have h := i.isLt;omega)
  have ah : A 0=C 1 := rfl
  have al : A (Fin.last (t-1))=C t := by change C (t-1+1)=C t;congr 1;omega
  let m := if N=t+3 then 3 else 4
  have regime : (m=3 ∧ N=t+3) ∨ (m=4 ∧ t+4 ≤ N) := by dsimp [m];split <;> omega
  have m3 : 3 ≤ m := by omega
  have m4 : m ≤ 4 := by omega
  let atC := ds1321_terminal_pos N t m
  have cBound (i) (hi : i ≤ m+1) : atC i < N := by dsimp [atC,ds1321_terminal_pos];split_ifs <;> omega
  have cInject (i) (hi : i ≤ m+1) (j) (hj : j ≤ m+1) (eq : atC i=atC j) : i=j := by
    dsimp only [atC,ds1321_terminal_pos] at eq; split_ifs at eq <;> omega
  have cGap (i) (hi : i ≤ m+1) : atC i=1 ∨ atC i=0 ∨ t ≤ atC i := by
    dsimp only [atC,ds1321_terminal_pos];split_ifs <;> omega
  let E (i : ℕ) := if i=0 then U 0 else if i=1 then U (s-1) else z
  have ed (i) : E i∈D := by
    dsimp only [E]
    split
    · exact ud 0 (by omega)
    · split
      · exact ud (s-1) (by omega)
      · exact zd
  have ei (i) (hi : i < 3) (j) (hj : j < 3) (eq : E i=E j) : i=j := by
    dsimp only [E] at eq;split_ifs at eq
    all_goals first | omega | have h := ui _ (by omega) _ (by omega) eq;omega
                    | exact (zU _ (by omega) eq).elim | exact (zU _ (by omega) eq.symm).elim
  let f (i : ℕ) := if i ≤ m+1 then C (atC i) else E (i-(m+2))
  have fcol (i) (hi : i ≤ m+1) : f i=C (atC i) := by simp [f,hi]
  have fex (i) (hi : m+1 < i) : f i=E (i-(m+2)) := by simp [f,show ¬i ≤ m+1 by omega]
  have fS (i) (h : i < m+5) : f i∈S := by
    by_cases cp : i ≤ m+1
    · rw [fcol i cp];exact cS _ (cBound i cp)
    · rw [fex i (by omega)];exact dS (ed _)
  have fi (i) (hi : i < m+5) (j) (hj : j < m+5) (eq : f i=f j) : i=j := by
    dsimp only [f] at eq;split at eq <;> split at eq
    · exact cInject i (by omega) j (by omega) (ci _ (cBound i (by omega)) _ (cBound j (by omega)) eq)
    · exact (sep _ (ed _) _ (cBound i (by omega)) eq.symm).elim
    · exact (sep _ (ed _) _ (cBound j (by omega)) eq).elim
    · have h := ei _ (by omega) _ (by omega) eq;omega
  have f0 : f 0=C 1 := by simp [f,atC,ds1321_terminal_pos]
  have fB : f (m+1)=C t := by rw [fcol _ (by omega)];congr 1;dsimp [atC,ds1321_terminal_pos];split_ifs <;> omega
  have leftE : f (m+2)=U 0 := by rw [fex _ (by omega)];simp [E]
  have rightE : f (m+3)=U (s-1) := by rw [fex _ (by omega),show m+3-(m+2)=1 by omega];rfl
  have fOff (i) (hi : i < m+5) (j) (jh : 1 < j) (jt : j < t) : f i≠C j := by
    by_cases cp : i ≤ m+1
    · rw [fcol _ cp];intro eq
      have e := ci _ (cBound i cp) _ (by omega) eq; have gap := cGap i cp;omega
    · rw [fex _ (by omega)];exact sep _ (ed _) _ (by omega)
  have blueOff (i) (hi : i < m+5) (j : Fin (2*(s-2)+1)) (jh : 0 < j.val) (jt : j.val < 2*(s-2)) :
      f i≠B j := by
    intro eq
    have nh : B j≠C 1 := fun h => by have e := congrArg Fin.val (B.injective (h.trans bh.symm));dsimp at e;omega
    have nb : B j≠C t := fun h => by have e := congrArg Fin.val (B.injective (h.trans bl.symm));dsimp [t] at e;omega
    rcases pool j with ⟨l,lh,where'⟩|⟨l,lp,lh,where'⟩
    · have lr := cols l lh
      have lo : 1 < p l := by by_contra h;exact nh (where'.trans (congrArg C (by omega)))
      have up : p l < t := by by_contra h;exact nb (where'.trans (congrArg C (by omega)))
      exact fOff _ hi _ lo up (eq.trans where')
    · by_cases cp : i ≤ m+1
      · rw [fcol _ cp] at eq
        exact sep _ (ud _ (by omega)) _ (cBound i cp) (eq.trans where').symm
      rw [fex _ (by omega)] at eq
      have e := eq.trans where'
      dsimp only [E] at e;split at e
      · have h := ui _ (by omega) _ (by omega) e;omega
      split at e
      · have h := ui _ (by omega) _ (by omega) e;omega
      · exact zU l (by omega) e
  have conn (i) (hi : i ≤ m) (actual : i≠2 ∨ m=3) : G.Adj (f i) (f (i+1)) := by
    rw [fcol _ (by omega),fcol _ (by omega)]
    apply red _ _ (cBound _ (by omega)) (cBound _ (by omega))
    have ub : i ≤ 4 := by omega
    rcases regime with ⟨mval,mh⟩|⟨mval,mh⟩ <;> interval_cases i <;>
      simp [atC,ds1321_terminal_pos,mval] <;> omega
  have rr (i) (hi : i ≤ m) (h : i≠2 ∨ m=3) : ds1321_bool_color G f (ds1321_cert_edge i (i+1))=true := by
    rw [ds1321_bool_edge G f (by omega) (by omega)];exact decide_eq_true (conn i hi h)
  have left : ds1321_bool_color G f (ds1321_cert_edge 0 (m+2))=false := by
    rw [ds1321_bool_edge G f (by decide) (by omega),f0,leftE]
    have e := (edge 0 (by omega)).1.symm.2
    simpa only [p0] using decide_eq_false e
  have right : ds1321_bool_color G f (ds1321_cert_edge (m+1) (m+3))=false := by
    rw [ds1321_bool_edge G f (by omega) (by omega),fB,rightE]
    have e := (edge (s-2) (by omega)).2.symm.2
    rw [show s-2+1=s-1 by omega] at e
    exact decide_eq_false e
  let stretch := decide (m=4)
  let bridge := if stretch then some (ds1321_cert_edge 2 3) else none
  have cert : ∃ w : ds1321_cert_word, ds1321_cert_closing m stretch w=true ∧
      ∀ l∈ds1321_cert_guards false bridge w, ds1321_bool_color G f l.1=l.2 := by
    rcases regime with ⟨m',h⟩|⟨m',h⟩
    · simp only [m',stretch,bridge] at left right ⊢
      apply ds1321_certificate_close3
      intro e mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact rr 0 (by omega) (by omega) | exact rr 1 (by omega) (by omega)
                      | exact rr 2 (by omega) (by omega) | exact rr 3 (by omega) (by omega) | exact left | exact right
    · simp only [m',stretch,bridge] at left right ⊢
      apply ds1321_certificate_close4stretch
      intro e mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact rr 0 (by omega) (by omega) | exact rr 1 (by omega) (by omega)
                      | exact rr 3 (by omega) (by omega) | exact rr 4 (by omega) (by omega) | exact left | exact right
  obtain ⟨⟨col,P⟩,ok,good⟩ := cert
  have specs : P.Nodup ∧ P.head?=some 0 ∧ P.getLast?=some (m+1) :=
    of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  have bound (i) (hi : i∈P) : i < m+5 := of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 _ hi)
  obtain ⟨nd,ph,pl⟩ := specs
  have finishRed (q : ℕ) (len : N < q+(t-1)) (Y : Fin (q+1) ↪ V) (path : ds1321_line G Y)
      (yy : ∀ i, Y i∈S) (h : Y 0=f 0) (l : Y (Fin.last q)=f (m+1))
      (apart : ∀ i j, 1 < j → j < t → Y i≠C j) : False := by
    have mon := ds1321_cyclic_union (by omega : 0 < q) (by omega : 0 < t-1) Y A path redCore yy aS
      ((h.trans f0).trans ah.symm) ((l.trans fB).trans al.symm) (fun i j j0 j1 => apart i (j.val+1) (by omega) (by omega))
    exact (not_lt_of_ge (mx _ mon)) len
  cases col with
  | false =>
    obtain ⟨Y,path,h,l,inY⟩ := ds1321_direct_word G f (m+5) (by omega) fi P nd bound 0 (m+1) ph pl
      false bridge (Or.inl rfl) good
    have ln : P.length=7 ∨ m=3 ∧ P.length=6 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    have len : N < P.length-1+2*(s-2) := by omega
    have mon := ds1321_cyclic_union (by omega : 0 < P.length-1) (by omega : 0 < 2*(s-2)) Y B path blueCore
      (fun i => by obtain ⟨z,hz,e⟩ := inY i;rw [e];exact fS z hz) bS
      ((h.trans f0).trans bh.symm) ((l.trans fB).trans bl.symm) (by
        intro i j j0 j1;obtain ⟨z,hz,e⟩ := inY i;rw [e];exact blueOff z hz j j0 j1)
    exact (not_lt_of_ge (mx _ ((ds1321_flip_order G _ _).mp mon))) len
  | true =>
    obtain ⟨lg,virt⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
    have lg : m+3 ≤ P.length := of_decide_eq_true lg
    rcases regime with ⟨m',real⟩|⟨m',stretched⟩
    · have br : bridge=none := by simp [bridge,stretch,m']
      obtain ⟨Y,path,h,l,inY⟩ := ds1321_direct_word G f (m+5) (by omega) fi P nd bound 0 (m+1) ph pl
        true bridge (Or.inr br) good
      refine finishRed _ (by omega) Y path ?_ h l ?_
      · intro i;obtain ⟨v,hv,e⟩ := inY i;rw [e];exact fS v hv
      · intro i j lo up; obtain ⟨v,hv,e⟩ := inY i;rw [e];exact fOff v hv j lo up
    · have br : bridge=some (ds1321_cert_edge 2 3) := by simp [bridge,stretch,m']
      rw [br] at good
      have found : ds1321_cert_edge 2 3∈ds1321_cert_edges P := by simpa [stretch,m'] using virt
      let r := N-t-3
      have rp : 0 < r := by dsimp [r];omega
      let T : Fin (r+1) ↪ V := ⟨fun i => C (N-1-i.val),fun i j e => Fin.ext (by
        have hi := i.isLt;have hj := j.isLt
        have e := ci _ (by omega) _ (by omega) e
        dsimp only [r] at *;omega)⟩
      have path : ds1321_line G T := by
        intro i j ij;have hi := i.isLt;have hj := j.isLt
        apply red _ _ (by omega) (by omega);dsimp only [r] at *;omega
      have head : T 0=f 2 := by rw [fcol _ (by omega)];change C (N-1-0)=C (N-1); rfl
      have tail : T (Fin.last r)=f 3 := by
        rw [fcol _ (by omega)];change C (N-1-r)=C (atC 3);congr 1
        simp [atC,ds1321_terminal_pos,m',r];omega
      have off (i) (hi : i < m+5) (j : Fin (r+1)) (j0 : 0 < j.val) (j1 : j.val < r) : f i≠T j := by
        by_cases cp : i ≤ m+1
        · rw [fcol _ cp];intro eq
          have e := ci _ (cBound i cp) _ (by omega) eq
          dsimp only [atC,ds1321_terminal_pos,r] at *;split_ifs at e <;> omega
        · rw [fex _ (by omega)];exact sep _ (ed _) _ (by omega)
      obtain ⟨q,qLen,Y,yp,y0,yL,inY⟩ := ds1321_expand_word G f (m+5) (by omega) fi P nd bound 0 (m+1) ph pl found good r rp T path head tail off
      refine finishRed q (by dsimp only [r] at *;omega) Y yp ?_ y0 yL ?_
      · intro i;rcases inY i with ⟨v,hv,e⟩|⟨j,j0,j1,e⟩
        · rw [e];exact fS v hv
        · rw [e];exact cS (N-1-j.val) (by omega)
      · intro i j lo up;rcases inY i with ⟨v,hv,e⟩|⟨v,v0,v1,e⟩
        · rw [e];exact fOff v hv j lo up
        · rw [e];intro eq;have ci' := ci _ (by omega) _ (by omega) eq
          dsimp only [r] at *;omega

private theorem ds1321_maximal_short_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k N : ℕ) (hk : 4 ≤ k) (hn : 2*k-2 ≤ N) (small : N < 2*k) (S : Finset V)
    (room : 3*k-1 ≤ S.card) (Z : Fin N ↪ V) (zS : ∀ i, Z i∈S) (cy : ds1321_chords G Z 1)
    (mx : ∀ l, ds1321_mono_order G (S:Set V) l → l ≤ N) : False := by
  classical
  let used := Finset.univ.map Z
  have sub : used⊆S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact zS i
  let D := S \ used
  have dS : D⊆S := Finset.sdiff_subset
  have dis (x) (xd : x∈D) (j) : x≠Z j := by
    rintro rfl
    exact (Finset.mem_sdiff.mp xd).2 (Finset.mem_map_of_mem Z (Finset.mem_univ j))
  have usedCard : used.card=N := by simp [used]
  have count : k ≤ D.card := by
    rw [show D=S \ used from rfl, Finset.card_sdiff_of_subset sub,usedCard]
    omega
  obtain ⟨T,tS,off,red,start⟩ :=
    ds1321_start_alt G (by omega) S D Z zS cy mx dS dis (by omega)
  let C := ds1321_cycle_point T (by omega : 0 < N)
  let heights := (Finset.Icc 3 (k-1)).filter (ds1321_alt Gᶜ C D N)
  have mem (s) : s∈heights ↔ (3 ≤ s ∧ s ≤ k-1) ∧ ds1321_alt Gᶜ C D N s := by
    simp [heights]
  obtain ⟨s,sh,top⟩ := heights.exists_max_image id
    ⟨3,(mem 3).mpr ⟨⟨le_rfl,by omega⟩,start⟩⟩
  obtain ⟨⟨hs,sk⟩,alt⟩ := (mem s).mp sh
  by_cases eq : s=k-1
  · exact ds1321_close_alt G hn small eq hs S D T tS red mx dS off count alt
  have grows := ds1321_normal_growth G hn (by omega : s < k-1) hs S D T tS red mx dS off count alt
  have contra : s+1 ≤ s := top _ ((mem _).mpr ⟨⟨by omega,by omega⟩,grows⟩)
  omega

private theorem ds1321_even_order {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (hk : 3 ≤ k) : ∀ (S : Finset V), 3*k-1 ≤ S.card → ds1321_mono_order G (S:Set V) (2*k) := by
  classical
  induction k,hk using Nat.le_induction with
  | base =>
    intro S room
    exact ds1321_base_cycle_six G S room
  | succ k hk ih =>
    intro S room
    have prev := ih S (by omega)
    let lengths := (Finset.range (S.card+1)).filter (ds1321_mono_order G (S:Set V))
    have mem (l) (cy : ds1321_mono_order G (S:Set V) l) : l∈lengths := by
      obtain ⟨Z,inside,col⟩ := cy
      have sub : Finset.univ.map Z⊆S := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
        exact inside i
      have bound : l ≤ S.card := by simpa using Finset.card_le_card sub
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨Z,inside,col⟩⟩
    obtain ⟨N,member,mx⟩ := lengths.exists_max_image id ⟨_,mem _ prev⟩
    have cyc : ds1321_mono_order G (S:Set V) N := (Finset.mem_filter.mp member).2
    have longest (l) (cy : ds1321_mono_order G (S:Set V) l) : l ≤ N := mx l (mem l cy)
    by_cases large : 2*(k+1) ≤ N
    · exact ds1321_shorten_to_even G _ _ _ (by omega) large cyc
    have hn : 2*(k+1)-2 ≤ N := by have h := longest _ prev; omega
    exfalso
    obtain ⟨Z,inside,red|blue⟩ := cyc
    · exact ds1321_maximal_short_cycle G _ _ (by omega) hn (by omega) S room Z inside red longest
    · exact ds1321_maximal_short_cycle Gᶜ _ _ (by omega) hn (by omega) S room Z inside blue
        (fun l cy => longest l ((ds1321_flip_order G _ _).mp cy))

theorem even_cycle_diagonal_ramsey_upper_on_subset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) (S : Finset V) (hS : 3*k-1 ≤ S.card) :
    ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ S ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i)))) := by
  obtain ⟨Z,inside,col⟩ := ds1321_even_order G k hk S hS
  refine ⟨Z,?_,col.imp (fun h i => h i _ (ds1321_rotate_jump _ i)) (fun h i => h i _ (ds1321_rotate_jump _ i))⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  exact inside i
