import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2LocalOfNp
import AFTD.Kb.Tcs.Ks2TileColoring
import AFTD.Kb.Tcs.PairEncode

/-!
# ks2_table_sat_iff

Topic: np_completeness   Node: a36a8b88722e

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Section 4. Direct finite tableau construction from the knowledge base definition of nondeterministic polynomial time.

For any finite local machine with an enumeration of its cell tiles, input x, certificate budget p and update count T, the rectangular tile instance is satisfiable exactly when some certificate of length at most p leads to acceptance at time T from the paired input.
-/

structure KSCell {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) where
  state : m.Q
  top : m.B
  prev : Option m.B
  here : m.B
  next : m.B
  guess : Option Γ

instance ks2_cell_fintype {Γ : Type} [Fintype Γ] (m : KSLocal (Γ ⊕ Unit)) :
    Fintype (KSCell m) := by
  letI : Fintype m.Q := m.qFin
  letI : Fintype m.B := m.bFin
  exact Fintype.ofEquiv (m.Q × m.B × Option m.B × m.B × m.B × Option Γ) {
    toFun := fun ⟨s,t,p,h,d,g⟩ => ⟨s,t,p,h,d,g⟩
    invFun := fun a => (a.state,a.top,a.prev,a.here,a.next,a.guess)
    left_inv := by rintro ⟨s,t,p,h,d,g⟩; rfl
    right_inv := by rintro ⟨s,t,p,h,d,g⟩; rfl }

def ks2_table_width (l p T : ℕ) : ℕ := l + 1 + p + T + 2

def ks2_table_allow {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x : List Γ)
    (p T i : ℕ) (a : KSCell m) : Prop :=
  let w := ks2_table_width x.length p T
  (i % w = 0 → a.prev = none ∧ a.top = a.here) ∧
  (w ≤ i % w + 1 → a.next = m.blank) ∧
  (i < w → a.state = m.start ∧
    (i < x.length → ∀ z, x[i]? = some z → a.here = m.symbol (.inl z)) ∧
    (i = x.length → a.here = m.symbol (.inr ())) ∧
    (x.length < i → a.here = a.guess.elim m.blank (fun z => m.symbol (.inl z))) ∧
    (x.length + 1 + p ≤ i → a.guess = none)) ∧
  (T * w ≤ i → m.accept a.state a.top)

def ks2_table_ok {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (l p T : ℕ)
    (b : Bool) (i : ℕ) (a d : KSCell m) : Prop :=
  let w := ks2_table_width l p T
  if b then
    d.state = m.next a.state a.top ∧ d.here = m.write a.state a.prev a.here a.next
  else i % w + 1 < w →
    d.state = a.state ∧ d.top = a.top ∧ d.prev = some a.here ∧ a.next = d.here ∧
    (i < w → l < i → a.guess = none → d.guess = none)

def ks2_table_valid {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x : List Γ)
    (p T : ℕ) (g : ℕ → ℕ → KSCell m) : Prop :=
  let w := ks2_table_width x.length p T
  (∀ t ≤ T, ∀ j < w, ks2_table_allow m x p T (t*w+j) (g t j)) ∧
  (∀ t ≤ T, ∀ j, j+1 < w →
    ks2_table_ok m x.length p T false (t*w+j) (g t j) (g t (j+1))) ∧
  (∀ t < T, ∀ j < w,
    ks2_table_ok m x.length p T true (t*w+j) (g t j) (g (t+1) j))

theorem ks2_table_reindex {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x : List Γ)
    (p T : ℕ) {q : ℕ} (e : Fin q ≃ KSCell m) :
    let w := ks2_table_width x.length p T
    ks2_tile_sat ((T+1)*w) w (fun i a => ks2_table_allow m x p T i (e a))
      (fun b i a d => ks2_table_ok m x.length p T b i (e a) (e d)) ↔
    ∃ g, ks2_table_valid m x p T g := by
  intro w
  let n := (T+1)*w
  have hw : 0 < w := by dsimp [w,ks2_table_width]; omega
  have hn : 0 < n := by dsimp [n]; positivity
  have bound (t j : ℕ) (ht : t ≤ T) (hj : j < w) : t*w+j < n := by
    have h := Nat.mul_le_mul_right w ht
    dsimp [n]
    rw [Nat.succ_mul]
    omega
  constructor
  · rintro ⟨f,hf,hpair⟩
    let site (t j : ℕ) : Fin n := ⟨(t*w+j)%n,Nat.mod_lt _ hn⟩
    have hs (t j : ℕ) (ht : t ≤ T) (hj : j < w) : (site t j).val = t*w+j :=
      Nat.mod_eq_of_lt (bound t j ht hj)
    refine ⟨fun t j => e (f (site t j)),?_,?_,?_⟩
    · intro t ht j hj
      have h : ks2_table_allow m x p T (site t j).val (e (f (site t j))) := hf _
      rw [hs t j ht hj] at h
      exact h
    · intro t ht j hj
      have h := hpair false (site t j) (site t (j+1)) (by
        rw [hs t (j+1) ht hj,hs t j ht (by omega : j < w)]
        simp [ks2_tile_step,Nat.add_assoc])
      rw [hs t j ht (by omega : j < w)] at h
      exact h
    · intro t ht j hj
      have h := hpair true (site t j) (site (t+1) j) (by
        rw [hs (t+1) j ht hj,hs t j ht.le hj]
        simp [ks2_tile_step,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])
      rw [hs t j ht.le hj] at h
      exact h
  · rintro ⟨g,hu,hh,hv⟩
    let tile (i : ℕ) := g (i/w) (i%w)
    have ht (i : Fin n) : i.val / w ≤ T := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).mpr i.isLt)
    have he (i : Fin n) : i.val / w * w + i.val % w = i.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    refine ⟨fun i => e.symm (tile i.val),?_,?_⟩
    · intro i
      have a := hu (i.val/w) (ht i) (i.val%w) (Nat.mod_lt _ hw)
      rw [he i] at a
      simpa only [Equiv.apply_symm_apply,tile] using a
    · intro b i j hij
      simp only [Equiv.apply_symm_apply,tile]
      cases b with
      | false =>
        change j.val = i.val+1 at hij
        by_cases hj : i.val%w+1 < w
        · have eq : j.val = i.val / w * w + (i.val % w + 1) := by rw [← Nat.add_assoc,he i,hij]
          have hd : j.val/w = i.val/w := by
            rw [eq,Nat.mul_comm,Nat.mul_add_div hw,Nat.div_eq_of_lt hj,Nat.add_zero]
          have hm : j.val%w = i.val%w+1 := by rw [eq,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]
          rw [hd,hm]
          have a := hh (i.val/w) (ht i) (i.val%w) hj
          rw [he i] at a
          exact a
        · intro h
          exact (hj h).elim
      | true =>
        change j.val = i.val+w at hij
        have hd : j.val/w = i.val/w+1 := by rw [hij,Nat.add_div_right _ hw]
        have hm : j.val%w = i.val%w := by rw [hij,Nat.add_mod_right]
        have hj := ht j
        rw [hd] at hj
        rw [hd,hm]
        have a := hv (i.val/w) hj (i.val%w) (Nat.mod_lt _ hw)
        rw [he i] at a
        exact a

theorem ks2_table_blank_tail {A : Type} (m : KSLocal A) (x : List A) (t i : ℕ)
    (hi : x.length+t ≤ i) : (m.tick^[t] (m.init x)).2 i = m.blank := by
  induction t generalizing i with
  | zero =>
    change (x[i]?).elim m.blank m.symbol = _
    rw [List.getElem?_eq_none (by omega : x.length ≤ i)]
    rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [KSLocal.tick,if_neg (by omega : i ≠ 0)]
    rw [ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    exact m.stable _

theorem ks2_table_certificate {Γ : Type} (p : ℕ) (a : ℕ → Option Γ)
    (h : ∀ i, i+1 < p → a i = none → a (i+1) = none) :
    ∃ y : List Γ, y.length ≤ p ∧ ∀ i < p, y[i]? = a i := by
  induction p generalizing a with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ p ih =>
    cases h0 : a 0 with
    | none =>
      refine ⟨[],Nat.zero_le _,?_⟩
      intro i hi
      rw [List.getElem?_nil]
      symm
      induction i with
      | zero => exact h0
      | succ i hi' => exact h i hi (hi' (by omega))
    | some z =>
      obtain ⟨y,hy,hg⟩ := ih (fun i => a (i+1)) (fun i hi => h (i+1) (by omega))
      refine ⟨z::y,by simp [hy],?_⟩
      intro i hi
      cases i with
      | zero => exact h0.symm
      | succ i => exact hg i (by omega)

theorem ks2_table_initial_left {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x y : List Γ)
    (i : ℕ) (hi : i < x.length) (z : Γ) (hz : x[i]? = some z) :
    (m.init (pairEncode x y)).2 i = m.symbol (.inl z) := by
  simp only [KSLocal.init,pairEncode,List.getElem?_append,List.length_append,List.length_map,
    List.length_singleton,if_pos (by omega : i < x.length+1),if_pos hi,List.getElem?_map,hz]
  rfl

theorem ks2_table_initial_mid {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x y : List Γ) :
    (m.init (pairEncode x y)).2 x.length = m.symbol (.inr ()) := by
  simp [KSLocal.init,pairEncode,List.getElem?_append]

theorem ks2_table_initial_right {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x y : List Γ)
    (i : ℕ) (hi : x.length < i) :
    (m.init (pairEncode x y)).2 i =
      (y[i-(x.length+1)]?).elim m.blank (fun z => m.symbol (.inl z)) := by
  change ((pairEncode x y)[i]?).elim m.blank m.symbol = _
  unfold pairEncode
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append,List.length_map,List.length_singleton,List.getElem?_map]
  cases y[i-(x.length+1)]? <;> rfl

def ks2_table_cell {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x y : List Γ)
    (t j : ℕ) : KSCell m :=
  let z := m.tick^[t] (m.init (pairEncode x y))
  ⟨z.1, z.2 0, if j=0 then none else some (z.2 (j-1)), z.2 j, z.2 (j+1),
    y[j-(x.length+1)]?⟩

theorem ks2_table_complete {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x y : List Γ)
    (p T : ℕ) (hy : y.length ≤ p)
    (acc : m.accept (m.tick^[T] (m.init (pairEncode x y))).1
      ((m.tick^[T] (m.init (pairEncode x y))).2 0)) :
    ks2_table_valid m x p T (ks2_table_cell m x y) := by
  let w := ks2_table_width x.length p T
  have init (t j : ℕ) (hi : t*w+j < w) : t=0 := by
    by_contra h
    have h' := Nat.mul_le_mul_right w (show 1 ≤ t by omega)
    rw [one_mul] at h'
    omega
  refine ⟨?_,?_,?_⟩
  · intro t ht j hj
    change j < w at hj
    have col : (t*w+j)%w = j := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      change (t*w+j)%w = 0 at h
      rw [col] at h
      subst j
      exact ⟨rfl,rfl⟩
    · intro h
      change w ≤ (t*w+j)%w+1 at h
      rw [col] at h
      apply ks2_table_blank_tail m (pairEncode x y) t (j+1)
      simp only [pairEncode,List.length_append,List.length_map,List.length_singleton]
      dsimp [w,ks2_table_width] at h
      omega
    · intro hi
      obtain rfl := init t j hi
      simp only [Nat.zero_mul,Nat.zero_add]
      refine ⟨rfl,ks2_table_initial_left m x y j,?_,ks2_table_initial_right m x y j,?_⟩
      · intro eq; subst j; exact ks2_table_initial_mid m x y
      · intro h; exact List.getElem?_eq_none (by omega : y.length ≤ j-(x.length+1))
    · intro h
      change T*w ≤ t*w+j at h
      have eq : t=T := by
        by_contra neg
        have h' := Nat.mul_le_mul_right w (show t+1 ≤ T by omega)
        rw [Nat.succ_mul] at h'
        omega
      subst t
      exact acc
  · intro t _ j _ _
    refine ⟨rfl,rfl,?_,rfl,?_⟩
    · simp [ks2_table_cell]
    · intro hi hj hnone
      obtain rfl := init t j hi
      simp only [Nat.zero_mul,Nat.zero_add] at hj
      change y[j-(x.length+1)]? = none at hnone
      change y[j+1-(x.length+1)]? = none
      simp at hnone ⊢
      omega
  · intro t _ j _
    constructor <;> simp only [ks2_table_cell,Function.iterate_succ_apply',KSLocal.tick]

theorem ks2_table_horizontal {Γ : Type} {m : KSLocal (Γ ⊕ Unit)} {x : List Γ}
    {p T : ℕ} {g : ℕ → ℕ → KSCell m} (h : ks2_table_valid m x p T g)
    (t : ℕ) (ht : t ≤ T) (j : ℕ) (hj : j+1 < ks2_table_width x.length p T) :
    let w := ks2_table_width x.length p T
    (g t (j+1)).state = (g t j).state ∧ (g t (j+1)).top = (g t j).top ∧
    (g t (j+1)).prev = some (g t j).here ∧ (g t j).next = (g t (j+1)).here ∧
    (t*w+j < w → x.length < t*w+j → (g t j).guess = none → (g t (j+1)).guess = none) := by
  have hh := h.2.1 t ht j hj
  simp only [ks2_table_ok,Bool.false_eq_true,if_false,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (show j < ks2_table_width x.length p T by omega)] at hh
  exact hh hj

theorem ks2_table_initial_sound {Γ : Type} {m : KSLocal (Γ ⊕ Unit)} {x : List Γ}
    {p T : ℕ} {g : ℕ → ℕ → KSCell m} (h : ks2_table_valid m x p T g) :
    ∃ y : List Γ, y.length ≤ p ∧ ∀ j < ks2_table_width x.length p T,
      (g 0 j).state = m.start ∧ (g 0 j).here = (m.init (pairEncode x y)).2 j := by
  let w := ks2_table_width x.length p T
  let a : ℕ → Option Γ := fun i => (g 0 (x.length+1+i)).guess
  have suffix (i : ℕ) (hi : i+1 < p) (hn : a i = none) : a (i+1) = none := by
    have hj : x.length+1+i+1 < w := by dsimp [w,ks2_table_width]; omega
    have hh := (ks2_table_horizontal h 0 (Nat.zero_le _) (x.length+1+i) hj).2.2.2.2
    simp only [Nat.zero_mul,Nat.zero_add] at hh
    simpa only [a,Nat.add_assoc] using hh (by omega) (by omega) hn
  obtain ⟨y,hy,ha⟩ := ks2_table_certificate p a suffix
  refine ⟨y,hy,?_⟩
  intro j hj
  have H := h.1 0 (Nat.zero_le _) j hj
  simp only [Nat.zero_mul,Nat.zero_add] at H
  obtain ⟨hs,hl,hm,hr,he⟩ := H.2.2.1 hj
  refine ⟨hs,?_⟩
  rcases lt_trichotomy j x.length with hlt | heq | hgt
  · have hz := List.getElem?_eq_getElem hlt
    exact (hl hlt _ hz).trans (ks2_table_initial_left m x y j hlt _ hz).symm
  · subst j
    exact (hm rfl).trans (ks2_table_initial_mid m x y).symm
  · rw [hr hgt,ks2_table_initial_right m x y j hgt]
    have eq : y[j-(x.length+1)]? = (g 0 j).guess := by
      by_cases hh : j-(x.length+1) < p
      · rw [ha _ hh]
        dsimp only [a]
        rw [Nat.add_sub_of_le hgt]
      · rw [List.getElem?_eq_none (by omega : y.length ≤ j-(x.length+1)),he (by omega)]
    rw [eq]

theorem ks2_table_sound {Γ : Type} {m : KSLocal (Γ ⊕ Unit)} {x : List Γ}
    {p T : ℕ} {g : ℕ → ℕ → KSCell m} (h : ks2_table_valid m x p T g) :
    ∃ y : List Γ, y.length ≤ p ∧ m.accept (m.tick^[T] (m.init (pairEncode x y))).1
      ((m.tick^[T] (m.init (pairEncode x y))).2 0) := by
  let w := ks2_table_width x.length p T
  have hw : 0 < w := by dsimp [w,ks2_table_width]; omega
  have left (t : ℕ) (ht : t ≤ T) :
      (g t 0).prev = none ∧ (g t 0).top = (g t 0).here := by
    apply (h.1 t ht 0 hw).1
    simp
  have top (t : ℕ) (ht : t ≤ T) (j : ℕ) (hj : j < w) :
      (g t j).top = (g t 0).here := by
    induction j with
    | zero => exact (left t ht).2
    | succ j ih => exact (ks2_table_horizontal h t ht j hj).2.1.trans (ih (by omega))
  obtain ⟨y,hy,h0⟩ := ks2_table_initial_sound h
  let z := fun t : ℕ => m.tick^[t] (m.init (pairEncode x y))
  have run (t : ℕ) (ht : t ≤ T) : ∀ j < w, (g t j).state = (z t).1 ∧
      (g t j).here = (z t).2 j := by
    induction t with
    | zero => exact h0
    | succ t ih =>
      intro j hj
      have ht' : t ≤ T := by omega
      have H := ih ht'
      have vt := h.2.2 t ht j hj
      have S : (g (t+1) j).state = m.next (g t j).state (g t j).top := vt.1
      have B : (g (t+1) j).here =
          m.write (g t j).state (g t j).prev (g t j).here (g t j).next := vt.2
      have hp : (g t j).prev = (if j=0 then none else some ((z t).2 (j-1))) := by
        cases j with
        | zero => exact (left t ht').1
        | succ j =>
          rw [(ks2_table_horizontal h t ht' j hj).2.2.1,(H j (by omega)).2]
          rfl
      have hn : (g t j).next = (z t).2 (j+1) := by
        by_cases hlt : j+1 < w
        · exact (ks2_table_horizontal h t ht' j hlt).2.2.2.1.trans (H _ hlt).2
        · have eq : (g t j).next = m.blank := by
            apply (h.1 t ht' j hj).2.1
            rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]
            omega
          rw [eq]
          symm
          apply ks2_table_blank_tail
          simp only [pairEncode,List.length_append,List.length_map,List.length_singleton]
          dsimp [w,ks2_table_width] at hlt
          omega
      have hz : z (t+1) = m.tick (z t) := Function.iterate_succ_apply' _ _ _
      rw [hz,S,B,hp,hn,top t ht' j hj,(H j hj).1,(H j hj).2,(H 0 hw).2]
      exact ⟨rfl,rfl⟩
  have ha := (h.1 T le_rfl 0 hw).2.2.2 (by simp)
  rw [(left T le_rfl).2,(run T le_rfl 0 hw).1,(run T le_rfl 0 hw).2] at ha
  exact ⟨y,hy,ha⟩

theorem ks2_table_sat_iff {Γ : Type} (m : KSLocal (Γ ⊕ Unit)) (x : List Γ)
    (p T : ℕ) {q : ℕ} (e : Fin q ≃ KSCell m) :
    ks2_tile_sat ((T+1)*ks2_table_width x.length p T) (ks2_table_width x.length p T)
      (fun i a => ks2_table_allow m x p T i (e a))
      (fun b i a d => ks2_table_ok m x.length p T b i (e a) (e d)) ↔
    ∃ y : List Γ, y.length ≤ p ∧ m.accept (m.tick^[T] (m.init (pairEncode x y))).1
      ((m.tick^[T] (m.init (pairEncode x y))).2 0) := by
  refine Iff.trans (ks2_table_reindex m x p T e) ?_
  constructor
  · rintro ⟨g,hg⟩
    exact ks2_table_sound hg
  · rintro ⟨y,hy,hacc⟩
    exact ⟨_,ks2_table_complete m x y p T hy hacc⟩
