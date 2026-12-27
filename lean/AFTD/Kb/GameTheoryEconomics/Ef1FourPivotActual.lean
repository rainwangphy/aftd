import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotPropagation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_pivot_actual

Topic: fair_division   Node: 32542589238c

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. Realize the bit-coded slots by actual bundles, keeping a private item in each slot.

In a frame of four disjoint bases with three remaining items, at most one upper erasure per slot and a private surviving item in each, take injective scores with the bases sorted. If an upper crossing and a middle lower crossing occur and no allocation solves the three-common plus binary instance, all three lower items cross both middle levels in every slot.
-/

namespace EfBridge
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Slot := Fin 4
abbrev New := Fin 3
abbrev Bag (m : ℕ) := Finset (Fin m)
variable {m : ℕ}

/-- The three movers lie outside the bases and account for every missing item.
The erasable set U s is empty or a singleton. -/
structure Frame (m : ℕ) where
  S : Slot → Bag m
  L : New → Fin m
  U : Slot → Bag m
  inj : Function.Injective L
  cover : ∀ x, (∃ s, x ∈ S s) ∨ ∃ i, L i = x
  apart : ∀ {x s t}, x ∈ S s → x ∈ S t → s = t
  fresh : ∀ i s, L i ∉ S s
  inside : ∀ s, U s ⊆ S s
  one : ∀ s, ∀ x ∈ U s, ∀ y ∈ U s, x = y
  keep : ∀ s, ∃ x ∈ S s, x ∉ U s

def winner (u : Bag m → ℝ) (X Y : Bag m) :=
  u Y ≤ u X ∨ ∃ x ∈ X ∪ Y, u (Y.erase x) ≤ u (X.erase x)

def bag (a : Fin m → Slot) (s : Slot) := univ.filter (fun x => a x = s)

noncomputable def binary (h : Bag m → Prop) (X : Bag m) : ℝ := by
  classical
  exact if h X then 1 else 0

def solution (v : Bag m → ℝ) (h : Bag m → Prop) :=
  ∃ a : Fin m → Slot, ∀ i j : Slot,
    winner (if i = 3 then binary h else v) (bag a i) (bag a j)

def partitioned (B : Slot → Bag m) := ∀ x, ∃ i, ∀ j, x ∈ B j ↔ j = i

lemma realize (v : Bag m → ℝ) (h : Bag m → Prop)
    (B : Slot → Bag m) (hb : partitioned B) (t : Slot)
    (win : ∀ i j : Slot, i ≠ j → winner (if i = t then binary h else v) (B i) (B j)) :
    solution v h := by
  classical
  unfold partitioned at hb
  choose f hf using hb
  let e := Equiv.swap t (3 : Slot)
  have et : e t = 3 := Equiv.swap_apply_left _ _
  have eq (i) : bag (e ∘ f) (e i) = B i := by
    ext x
    simp only [bag,mem_filter,mem_univ,true_and,Function.comp_apply,e.injective.eq_iff,hf]
    exact eq_comm
  refine ⟨e ∘ f,?_⟩
  intro i j
  obtain ⟨r,rfl⟩ := e.surjective i
  obtain ⟨s,rfl⟩ := e.surjective j
  rw [eq,eq]
  simp only [show e r = 3 ↔ r = t by rw [← et,e.injective.eq_iff]]
  by_cases hrs : r = s
  · subst s
    exact Or.inl le_rfl
  exact win r s hrs

def short (X Z : Bag m) := Z = X ∨ ∃ x ∈ X, Z = X.erase x

lemma failed (u : Bag m → ℝ) (X Y : Bag m) (disj : ∀ x ∈ X, x ∉ Y)
    (no : ¬ winner u X Y) :
    (∀ Z, short X Z → u Z < u Y) ∧ (∀ Z, short Y Z → u X < u Z) := by
  have lt : u X < u Y := lt_of_not_ge fun h => no (Or.inl h)
  constructor
  · rintro Z (rfl|⟨x,hx,rfl⟩)
    · exact lt
    apply lt_of_not_ge
    intro h
    exact no (.inr ⟨x,mem_union_left _ hx,by rwa [erase_eq_of_notMem (disj x hx)]⟩)
  rintro Z (rfl|⟨x,hx,rfl⟩)
  · exact lt
  apply lt_of_not_ge
  intro h
  have nx : x ∉ X := fun hy => disj x hy hx
  exact no (.inr ⟨x,mem_union_right _ hx,by rwa [erase_eq_of_notMem nx]⟩)

lemma binary_lt (h : Bag m → Prop) (X Y : Bag m) (lt : binary h X < binary h Y) :
    ¬h X ∧ h Y := by
  classical
  by_cases a : h X <;> by_cases b : h Y <;> simp [binary,a,b] at lt ⊢ <;> norm_num at lt

def slot (n : ℕ) : Slot := ⟨(n / 64) % 4, Nat.mod_lt _ (by decide)⟩
def bit (i : Fin 5) := 2 ^ i.val
def active (n : ℕ) (i : Fin 5) : Bool := (n &&& bit i) == bit i
def low (k : New) : Fin 5 := ⟨k.val,by omega⟩
def extra (F : Frame m) (s : Slot) (i : Fin 5) : Bag m :=
  ![{F.L 0},{F.L 1},{F.L 2},F.U s,F.U 1] i

def decode (F : Frame m) (n : ℕ) : Bag m :=
  (F.S (slot n) \ F.U (slot n)) ∪
    (univ.filter (fun i => active n i)).biUnion (extra F (slot n))

lemma mem_decode (F : Frame m) (n : ℕ) (x : Fin m) :
    x ∈ decode F n ↔ (x ∈ F.S (slot n) ∧ x ∉ F.U (slot n)) ∨
      ∃ i, active n i = true ∧ x ∈ extra F (slot n) i := by
  simp [decode]

lemma mem_forms (F : Frame m) (n : ℕ) (x : Fin m) :
    x ∈ decode F n ↔ (x ∈ F.S (slot n) ∧ x ∉ F.U (slot n)) ∨
      (active n 3 = true ∧ x ∈ F.U (slot n)) ∨
      (active n 4 = true ∧ x ∈ F.U 1) ∨
      ∃ i : New, active n (low i) = true ∧ x = F.L i := by
  rw [mem_decode]
  have lo (i : New) : extra F (slot n) (low i) = {F.L i} := by fin_cases i <;> rfl
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨i,hi,hx⟩
    by_cases e : i.val < 3
    · let k : New := ⟨i.val,e⟩
      have eq : i = low k := rfl
      rw [eq,lo,mem_singleton] at hx
      exact Or.inr (.inr ⟨k,hi,hx⟩)
    rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl
    · exact .inl ⟨hi,hx⟩
    exact .inr (.inl ⟨hi,hx⟩)
  rintro (⟨ht,hx⟩|⟨ht,hx⟩|⟨i,hi,hx⟩)
  · exact ⟨3,ht,hx⟩
  · exact ⟨4,ht,hx⟩
  exact ⟨low i,hi,by rwa [lo,mem_singleton]⟩

lemma one_extra (F : Frame m) (s : Slot) (i : Fin 5) :
    ∀ x ∈ extra F s i, ∀ y ∈ extra F s i, x = y := by
  fin_cases i
  · simp [extra]
  · simp [extra]
  · simp [extra]
  · exact F.one s
  exact F.one 1

lemma bit_cut : ∀ n : Fin 256, ∀ i : Fin 5, active n.val i = true →
    slot (n.val - bit i) = slot n.val ∧
    ∀ j : Fin 5, active (n.val - bit i) j = true ↔ active n.val j = true ∧ j ≠ i := by
  decide +kernel

lemma cut_short (F : Frame m) (n z : ℕ) (hn : n < 256) (hc : EfPivot.cut n z) :
    short (decode F n) (decode F z) := by
  unfold EfPivot.cut at hc
  rw [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at hc
  rcases hc with rfl|⟨k,hk,h⟩
  · exact .inl rfl
  obtain ⟨i,hi⟩ : ∃ i : Fin 5, k = bit i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  subst k
  rw [Bool.and_eq_true] at h
  obtain ⟨act,hz⟩ := h
  rw [beq_iff_eq] at hz
  subst z
  obtain ⟨same,del⟩ := bit_cut ⟨n,hn⟩ i act
  have sub : decode F (n - bit i) ⊆ decode F n := by
    intro x hx
    rw [mem_decode,same] at hx
    rw [mem_decode]
    rcases hx with a|⟨j,hj,hx⟩
    · exact .inl a
    exact .inr ⟨j,((del j).mp hj).1,hx⟩
  have diff (x) (hx : x ∈ decode F n) (hz : x ∉ decode F (n - bit i)) :
      x ∈ extra F (slot n) i := by
    rw [mem_decode] at hx
    rw [mem_decode,same] at hz
    rcases hx with a|⟨j,hj,hx⟩
    · exact (hz (.inl a)).elim
    by_cases e : j = i
    · exact e ▸ hx
    exact (hz (.inr ⟨j,(del j).mpr ⟨hj,e⟩,hx⟩)).elim
  by_cases eq : decode F (n - bit i) = decode F n
  · exact .inl eq
  have ex : ∃ x ∈ decode F n, x ∉ decode F (n - bit i) := by
    by_contra! h
    exact eq (Subset.antisymm sub (fun _ => h _))
  obtain ⟨x,hx,hz⟩ := ex
  refine .inr ⟨x,hx,?_⟩
  ext y
  rw [mem_erase]
  refine ⟨fun hy => ⟨fun e => hz (e ▸ hy),sub hy⟩,?_⟩
  rintro ⟨ne,hy⟩
  by_contra ny
  exact ne (one_extra F _ _ _ (diff y hy ny) _ (diff x hx hz))

lemma private_mem (F : Frame m) {s : Slot} {x : Fin m} (hx : x ∈ F.S s)
    (hu : x ∉ F.U s) (n : ℕ) : x ∈ decode F n ↔ slot n = s := by
  have none (j) : x ∉ F.U j := by
    intro h
    have e := F.apart (F.inside j h) hx
    subst j
    exact hu h
  rw [mem_forms]
  constructor
  · rintro (⟨h,_⟩|⟨_,h⟩|⟨_,h⟩|⟨i,_,e⟩)
    · exact F.apart h hx
    · exact (none _ h).elim
    · exact (none _ h).elim
    exact (F.fresh i s (e ▸ hx)).elim
  intro he
  exact Or.inl ⟨he.symm ▸ hx,none _⟩

noncomputable def top (v : Bag m → ℝ) :=
  (univ : Finset (Bag m)).sup' univ_nonempty v
noncomputable def rank (F : Frame m) (v : Bag m → ℝ) (n : ℕ) :=
  if n < 256 then v (decode F n) else top v + (n : ℝ)

lemma rank_code (F : Frame m) (v : Bag m → ℝ) (n : ℕ) (hn : n < 256) :
    rank F v n = v (decode F n) := if_pos hn

lemma rank_sep (F : Frame m) (v : Bag m → ℝ) (hv : Function.Injective v)
    (i j : ℕ) (hne : i / 64 ≠ j / 64) : rank F v i ≠ rank F v j := by
  have ub (X : Bag m) : v X ≤ top v := le_sup' v (mem_univ X)
  unfold rank
  split_ifs with hi hj
  · have ne : slot i ≠ slot j := by
      unfold slot
      intro e
      have eq := congrArg Fin.val e
      dsimp only at eq
      omega
    obtain ⟨x,hx,hu⟩ := F.keep (slot i)
    intro e
    apply ne
    have hi' := (private_mem F hx hu i).mpr rfl
    rw [hv e] at hi'
    exact ((private_mem F hx hu j).mp hi').symm
  · have p : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    exact ne_of_lt ((ub _).trans_lt (lt_add_of_pos_right _ p))
  · have p : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    exact ne_of_gt ((ub _).trans_lt (lt_add_of_pos_right _ p))
  intro e
  apply hne
  have eq : i = j := by exact_mod_cast (add_left_cancel e : (i : ℝ) = (j : ℝ))
  rw [eq]

/-- On the second group of completions, the marker of slot 1 moves to slot 3. -/
def off (moved : Bool) : Slot → ℕ :=
  ![8, if moved then 64 else 80, 136, if moved then 216 else 200]

def code (moved : Bool) (K : Slot → Fin 8) (s : Slot) := off moved s + (K s).val

lemma read_code : ∀ moved : Bool, ∀ s : Slot, ∀ n : Fin 8,
    off moved s + n.val < 256 ∧ slot (off moved s + n.val) = s ∧
    (active (off moved s + n.val) 3 = true ↔ s ≠ 1) ∧
    (active (off moved s + n.val) 4 = true ↔
      (moved = false ∧ s = 1) ∨ (moved = true ∧ s = 3)) ∧
    ∀ i : New, active (off moved s + n.val) (low i) = active n.val (low i) := by
  decide +kernel

lemma mask_split : ∀ a b c d : Fin 8, EfPivot.masks a.val b.val c.val d.val →
    ∀ i : New, ∃ j : Slot, ∀ s : Slot, active (![a,b,c,d] s).val (low i) = true ↔ s = j := by
  decide +kernel

lemma code_mem (F : Frame m) (t : Bool) (K : Slot → Fin 8) (s : Slot) (x : Fin m) :
    x ∈ decode F (code t K s) ↔
      (x ∈ F.S s ∧ (s ≠ 1 ∨ x ∉ F.U 1)) ∨
      (((t = false ∧ s = 1) ∨ (t = true ∧ s = 3)) ∧ x ∈ F.U 1) ∨
      ∃ i : New, active (K s).val (low i) = true ∧ x = F.L i := by
  obtain ⟨_,hs,hr,hb,hl⟩ := read_code t s (K s)
  rw [mem_forms]
  unfold code
  simp only [hs,hr,hb,hl]
  by_cases e : s = 1
  · subst s
    simp
  have h : x ∈ F.U s → x ∈ F.S s := fun a => F.inside s a
  simp only [e]
  tauto

lemma complete (F : Frame m) (t : Bool) (K : Slot → Fin 8)
    (hk : ∀ i : New, ∃ j : Slot, ∀ s : Slot, active (K s).val (low i) = true ↔ s = j) :
    partitioned (fun s => decode F (code t K s)) := by
  intro x
  rcases F.cover x with ⟨r,hx⟩ | ⟨i,rfl⟩
  · have he (s) : x ∈ F.S s ↔ s = r :=
      ⟨fun h => F.apart h hx,fun e => e.symm ▸ hx⟩
    have hn (i) : x ≠ F.L i := fun h => F.fresh i r (h ▸ hx)
    by_cases hu : x ∈ F.U 1
    · have hr : r = 1 := F.apart hx (F.inside _ hu)
      subst r
      refine ⟨if t then 3 else 1,?_⟩
      intro s
      rw [code_mem]
      cases t <;> simp [he,hu,hn]
    refine ⟨r,?_⟩
    intro s
    rw [code_mem]
    simp [he,hu,hn]
  obtain ⟨j,hj⟩ := hk i
  refine ⟨j,?_⟩
  intro s
  have hu : F.L i ∉ F.U 1 := fun h => F.fresh i 1 (F.inside _ h)
  rw [code_mem]
  simp [F.fresh,hu,F.inj.eq_iff,hj]

def label (F : Frame m) (h : Bag m → Prop) (n : ℕ) := h (decode F n)

lemma reject_of_fail (F : Frame m) (v : Bag m → ℝ) (h : Bag m → Prop)
    (t i : Slot) (n k : ℕ) (hn : n < 256) (hk : k < 256)
    (disj : ∀ x ∈ decode F n, x ∉ decode F k)
    (no : ¬ winner (if i = t then binary h else v) (decode F n) (decode F k)) :
    EfPivot.reject (rank F v) (label F h) t.val i.val n k := by
  unfold EfPivot.reject
  by_cases e : i = t
  · subst i
    rw [if_pos rfl]
    rw [if_pos rfl] at no
    obtain ⟨l,r⟩ := failed _ _ _ disj no
    exact ⟨fun z hz => (binary_lt h _ _ (l _ (cut_short F _ _ hn hz))).1,
      fun z hz => (binary_lt h _ _ (r _ (cut_short F _ _ hk hz))).2⟩
  rw [if_neg (fun h => e (Fin.ext h.symm))]
  rw [if_neg e] at no
  obtain ⟨l,r⟩ := failed _ _ _ disj no
  have small (a b : ℕ) (ha : a < 256) (hc : EfPivot.cut a b) : b < 256 := by
    unfold EfPivot.cut at hc
    rw [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at hc
    rcases hc with rfl|⟨t,_,ht⟩
    · exact ha
    rw [Bool.and_eq_true] at ht
    have eq := beq_iff_eq.mp ht.2
    omega
  constructor
  · intro z hz
    rw [rank_code F v _ (small _ _ hn hz),rank_code F v _ hk]
    exact l _ (cut_short F _ _ hn hz)
  intro z hz
  rw [rank_code F v _ hn,rank_code F v _ (small _ _ hk hz)]
  exact r _ (cut_short F _ _ hk hz)

lemma all_blocked (F : Frame m) (v : Bag m → ℝ) (h : Bag m → Prop)
    (hn : ¬ solution v h) (a b c d : ℕ)
    (bound : ∀ s : Slot, ![a,b,c,d] s < 256)
    (full : partitioned (fun s => decode F (![a,b,c,d] s))) :
    EfPivot.blocked (rank F v) (label F h) a b c d := by
  intro t ht
  let T : Slot := ⟨t,ht⟩
  let B := fun s : Slot => decode F (![a,b,c,d] s)
  obtain ⟨i,j,ne,no⟩ : ∃ i j : Slot, i ≠ j ∧
      ¬ winner (if i = T then binary h else v) (B i) (B j) := by
    by_contra! hy
    exact hn (realize v h B full T hy)
  have disj (x) (hx : x ∈ B i) (hy : x ∈ B j) : False := by
    obtain ⟨r,hr⟩ := full x
    exact ne (((hr i).mp hx).trans ((hr j).mp hy).symm)
  have bad := reject_of_fail F v h T i _ _ (bound i) (bound j) disj no
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact Or.inl bad
  · exact Or.inr (Or.inl bad)
  · exact Or.inr (Or.inr (Or.inl bad))
  · exact Or.inr (Or.inr (Or.inr (Or.inl bad)))
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bad))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bad)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bad))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bad)))))))
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bad))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bad)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bad))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (bad)))))))))))
  · exact (ne rfl).elim

lemma all_closed (F : Frame m) (v : Bag m → ℝ) (h : Bag m → Prop)
    (hn : ¬ solution v h) (t : Bool) :
    EfPivot.closed (rank F v) (label F h) (off t 1) (off t 3) := by
  intro a b c d hm
  have sum : a+b+c+d = 7 := by
    unfold EfPivot.masks at hm
    rw [Bool.and_eq_true] at hm
    exact beq_iff_eq.mp hm.2
  let K : Slot → Fin 8 := ![⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,⟨d,by omega⟩]
  have hk := mask_split (K 0) (K 1) (K 2) (K 3) hm
  have full := complete F t K hk
  have eq : ![8+a,off t 1+b,136+c,off t 3+d] = code t K := by
    funext s
    fin_cases s <;> rfl
  apply all_blocked F v h hn
  · rw [eq]
    exact fun s => (read_code t s (K s)).1
  rw [eq]
  exact full

lemma empty_mask (i : New) : active 0 (low i) = false := by fin_cases i <;> rfl
lemma singleton_mask : ∀ i j : New, active (bit (low i)) (low j) = true ↔ i = j := by
  decide +kernel

lemma original (F : Frame m) (s : Slot) : decode F (off false s) = F.S s := by
  have e : off false s = code false (fun _ => 0) s := rfl
  ext x
  rw [e,code_mem]
  have h : x ∈ F.U 1 → x ∈ F.S 1 := fun a => F.inside 1 a
  change (_ ∨ _ ∨ ∃ i : New, active 0 (low i) = true ∧ _) ↔ _
  simp only [empty_mask,Bool.false_eq_true,false_and,exists_false,or_false]
  by_cases eq : s = 1
  · subst s
    simp
    tauto
  simp [eq]

lemma added (F : Frame m) (s : Slot) (i : New) :
    decode F (off false s + bit (low i)) = insert (F.L i) (F.S s) := by
  let k : Fin 8 := ⟨bit (low i),by fin_cases i <;> decide⟩
  ext x
  change x ∈ decode F (code false (fun _ => k) s) ↔ _
  rw [code_mem,mem_insert]
  have h : x ∈ F.U 1 → x ∈ F.S 1 := fun a => F.inside 1 a
  change (_ ∨ _ ∨ ∃ j : New, active (bit (low i)) (low j) = true ∧ _) ↔ _
  simp only [singleton_mask]
  by_cases eq : s = 1
  · subst s
    simp
    tauto
  simp [eq,or_comm]

lemma removed (F : Frame m) (s : Slot) :
    decode F (64 * s.val) = F.S s \ F.U s := by
  have e : slot (64 * s.val) = s := by fin_cases s <;> rfl
  have f (i) : active (64 * s.val) i = false := by fin_cases s <;> fin_cases i <;> rfl
  ext x
  rw [mem_decode,e,mem_sdiff]
  simp [f]

lemma rank_original (F : Frame m) (v : Bag m → ℝ) (s : Slot) :
    rank F v (off false s) = v (F.S s) := by
  rw [rank_code,original]
  fin_cases s <;> decide

lemma rank_removed (F : Frame m) (v : Bag m → ℝ) (s : Slot) :
    rank F v (64 * s.val) = v (F.S s \ F.U s) := by
  rw [rank_code,removed]
  omega

lemma rank_added (F : Frame m) (v : Bag m → ℝ) (s : Slot) (i : New) :
    rank F v (off false s + bit (low i)) = v (insert (F.L i) (F.S s)) := by
  rw [rank_code,added]
  fin_cases s <;> fin_cases i <;> decide

def up (F : Frame m) (v : Bag m → ℝ) (q : Slot) :=
  ∀ s : Slot, (s < q → v (F.S q) < v (F.S s \ F.U s)) ∧
    (q < s → v (F.S s \ F.U s) < v (F.S q))

def down (F : Frame m) (v : Bag m → ℝ) (p : Slot) :=
  (p = 1 ∨ p = 2) ∧ v (F.S p) < v (insert (F.L 0) (F.S 0)) ∧
  (p = 1 → v (insert (F.L 1) (F.S 2)) < v (F.S p)) ∧
  (p = 2 → v (F.S p) < v (insert (F.L 1) (F.S 1))) ∧
  v (insert (F.L 2) (F.S 3)) < v (F.S p)

def all_moves (F : Frame m) (v : Bag m → ℝ) :=
  ∀ i : New, v (F.S 2) < v (insert (F.L i) (F.S 0)) ∧
    v (F.S 2) < v (insert (F.L i) (F.S 1)) ∧
    v (insert (F.L i) (F.S 2)) < v (F.S 1) ∧
    v (insert (F.L i) (F.S 3)) < v (F.S 1)

lemma upper (F : Frame m) (v : Bag m → ℝ) (q : Slot) (u : up F v q) :
    EfPivot.upper (rank F v) q.val := by
  have lo (s : Slot) (hs : s < q) : rank F v (off false q) < rank F v (64 * s.val) := by
    rw [rank_original,rank_removed]
    exact (u s).1 hs
  have hi (s : Slot) (hs : q < s) : rank F v (64 * s.val) < rank F v (off false q) := by
    rw [rank_original,rank_removed]
    exact (u s).2 hs
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro eq
    have eq' : q = 0 := Fin.ext eq
    subst q
    exact ⟨hi 1 (by decide),hi 2 (by decide),hi 3 (by decide)⟩
  · intro eq
    have eq' : q = 1 := Fin.ext eq
    subst q
    exact ⟨lo 0 (by decide),hi 2 (by decide),hi 3 (by decide)⟩
  · intro eq
    have eq' : q = 2 := Fin.ext eq
    subst q
    exact ⟨lo 0 (by decide),lo 1 (by decide),hi 3 (by decide)⟩
  intro eq
  have eq' : q = 3 := Fin.ext eq
  subst q
  exact ⟨lo 0 (by decide),lo 1 (by decide),lo 2 (by decide)⟩

lemma lower (F : Frame m) (v : Bag m → ℝ) (p : Slot) (d : down F v p) :
    EfPivot.lower (rank F v) p.val := by
  obtain ⟨hp,hx,hy,hz,hw⟩ := d
  have ax : rank F v (off false p) < rank F v (off false 0 + bit (low 0)) := by
    rw [rank_original,rank_added]
    exact hx
  have dz : rank F v (off false 3 + bit (low 2)) < rank F v (off false p) := by
    rw [rank_original,rank_added]
    exact hw
  refine ⟨by rcases hp with rfl|rfl <;> decide,?_,?_⟩
  · intro e
    have eq : p = 1 := Fin.ext e
    have cy : rank F v (off false 2 + bit (low 1)) < rank F v (off false p) := by
      rw [rank_original,rank_added]
      exact hy eq
    subst p
    exact ⟨ax,cy,dz⟩
  intro e
  have eq : p = 2 := Fin.ext e
  have by' : rank F v (off false p) < rank F v (off false 1 + bit (low 1)) := by
    rw [rank_original,rank_added]
    exact hz eq
  subst p
  exact ⟨ax,by',dz⟩

end EfBridge

open EfBridge

theorem ef1_four_pivot_actual (m : ℕ) (F : Frame m) (v : Bag m → ℝ)
    (h : Bag m → Prop) (q p : Slot) (hv : Function.Injective v)
    (sorted : StrictMono (fun s => v (F.S s)))
    (u : up F v q) (d : down F v p) (no : ¬ solution v h) :
    all_moves F v := by
  have sep : ∀ i j : ℕ, i / 64 ≠ j / 64 → rank F v i ≠ rank F v j :=
    rank_sep F v hv
  have base : EfPivot.plane (rank F v) := by
    have r0 : rank F v 8 = v (F.S 0) := rank_original F v 0
    have r1 : rank F v 80 = v (F.S 1) := rank_original F v 1
    have r2 : rank F v 136 = v (F.S 2) := rank_original F v 2
    have r3 : rank F v 200 = v (F.S 3) := rank_original F v 3
    rw [EfPivot.plane, r0, r1, r2, r3]
    exact ⟨sorted (by decide), sorted (by decide), sorted (by decide)⟩
  have up_q : EfPivot.upper (rank F v) q.val := upper F v q u
  have down_p : EfPivot.lower (rank F v) p.val := lower F v p d
  have stay : EfPivot.closed (rank F v) (label F h) 80 200 := by
    have := all_closed F v h no false
    exact this
  have move : q.val = 0 → EfPivot.closed (rank F v) (label F h) 64 216 := by
    intro _
    have := all_closed F v h no true
    exact this
  have sp : EfPivot.spread (rank F v) :=
    ef1_four_pivot_propagation (rank F v) (label F h) q.val p.val sep base up_q down_p stay move
  intro i
  have mem_list : EfBridge.bit (low i) ∈ [1, 2, 4] := by
    fin_cases i <;> decide
  have hsp := sp (EfBridge.bit (low i)) mem_list
  have r8 : rank F v (8 + EfBridge.bit (low i)) = v (insert (F.L i) (F.S 0)) := by
    have := rank_added F v 0 i
    exact this
  have r80 : rank F v (80 + EfBridge.bit (low i)) = v (insert (F.L i) (F.S 1)) := by
    have := rank_added F v 1 i
    exact this
  have r136 : rank F v (136 + EfBridge.bit (low i)) = v (insert (F.L i) (F.S 2)) := by
    have := rank_added F v 2 i
    exact this
  have r200 : rank F v (200 + EfBridge.bit (low i)) = v (insert (F.L i) (F.S 3)) := by
    have := rank_added F v 3 i
    exact this
  have r2 : rank F v 136 = v (F.S 2) := rank_original F v 2
  have r1 : rank F v 80 = v (F.S 1) := rank_original F v 1
  rw [r2, r8, r80, r136, r200, r1] at hsp
  exact hsp
