import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.F

/-!
# op3440_two_tracks_inside

Topic: graphs   Node: 6739ee964007

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2, session 9. If the two tracks have the same color, take that tour. Otherwise, with y as closing edge, choose the arc of the first order between the endpoints of y which contains x. For a directed cyclic numbering use op3440_pinned_tour_layout on the original coloring, or the iterations of the successor from either endpoint until it reaches the other.

In the union of two cyclic successor orders any two specified tracks lie on one simple circuit. Parallel steps count separately and a circuit of two parallel steps is allowed.
-/

open Finset OP3440.Cord OP3440.Trace

lemma op3440_two_tracks_inside_inside_of_fin_cycle {V E : Type*} (I : V → Finset E) (Z : Set E)
    (p : ℕ) [NeZero p] (x : Fin p → V) (e : Fin p → E)
    (hx : Function.Injective x) (he : Function.Injective e)
    (hne : ∀ i : Fin p, x i ≠ x (i + 1))
    (hinc : ∀ i : Fin p, e i ∈ I (x i) ∧ e i ∈ I (x (i + 1)))
    (cover : ∀ z ∈ Z, ∃ i : Fin p, e i = z) :
    inside I Z := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let n := p - 1
  have hn : n + 1 = p := Nat.sub_add_cancel (Nat.succ_le_of_lt hp)
  have hcast_succ : ∀ i : Fin (n + 1),
      Fin.cast hn (i + 1) = (Fin.cast hn i + 1 : Fin p) := by
    intro i; apply Fin.ext; simp [Fin.val_cast, Fin.val_add, hn]
  refine ⟨n, fun i => x (Fin.cast hn i), fun i => e (Fin.cast hn i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hval := congrArg Fin.val (hx hij)
    rw [Fin.val_cast, Fin.val_cast] at hval
    exact Fin.ext hval
  · intro i j hij
    have hval := congrArg Fin.val (he hij)
    rw [Fin.val_cast, Fin.val_cast] at hval
    exact Fin.ext hval
  · intro i
    change x (Fin.cast hn i) ≠ x (Fin.cast hn (i + 1))
    rw [hcast_succ i]; exact hne (Fin.cast hn i)
  · intro i; exact (hinc (Fin.cast hn i)).1
  · intro i
    change e (Fin.cast hn i) ∈ I (x (Fin.cast hn (i + 1)))
    rw [hcast_succ i]; exact (hinc (Fin.cast hn i)).2
  · intro z hz
    obtain ⟨i, hi⟩ := cover z hz
    refine ⟨Fin.cast hn.symm i, ?_⟩
    simp [hi]

lemma op3440_two_tracks_inside_transitive {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (h : Orders s) (d : Bool) :
    ∀ v w : V, ∃ k : ℕ, (s d)^[k] v = w := by
  classical
  intro v w
  set f := s d
  have hf : Function.Injective f := h.inj d
  have hper : v ∈ Function.periodicPts f := hf.mem_periodicPts v
  let p := Function.minimalPeriod f v
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hret : f^[p] v = v := by simp [p, Function.iterate_minimalPeriod]
  let O : Set V := {z | ∃ k : ℕ, f^[k] v = z}
  have hO_fwd : ∀ z, z ∈ O → f z ∈ O := by
    rintro z ⟨k, rfl⟩; exact ⟨k+1, by rw [Function.iterate_succ_apply']⟩
  have hO_bwd : ∀ z, f z ∈ O → z ∈ O := by
    rintro z ⟨k, hk⟩
    cases k with
    | zero =>
      have hp1 : (p - 1).succ = p := Nat.sub_add_cancel (Nat.succ_le_of_lt hp)
      have hcalc : f (f^[p - 1] v) = v := by
        have hh := Function.iterate_succ_apply' f (p - 1) v
        rw [hp1] at hh
        exact hh.symm.trans hret
      have hfeq : f z = f (f^[p - 1] v) := by rw [hcalc]; exact hk.symm
      exact ⟨p - 1, (hf hfeq).symm⟩
    | succ k =>
      rw [Function.iterate_succ_apply'] at hk
      exact ⟨k, hf hk⟩
  let F : V → ZMod 2 := fun z => if z ∈ O then 1 else 0
  have hF : ∀ z, F z = F (f z) := by
    intro z
    by_cases hz : z ∈ O
    · simp [F, hz, hO_fwd z hz]
    · have hzf : f z ∉ O := fun h' => hz (hO_bwd z h')
      simp [F, hz, hzf]
  have hvO : v ∈ O := ⟨0, rfl⟩
  have hEq : F w = F v := h.all d F v (fun z _ => hF z) w
  have hv : F v = 1 := by simp [F, hvO]
  have hwval : F w = 1 := by rw [hEq, hv]
  have hwO : w ∈ O := by
    by_contra hwn; simp [F, hwn] at hwval
  exact hwO

lemma op3440_two_tracks_inside_cyclic_arc {p : ℕ} (hp : 0 < p) (i j : Fin p) (hij : i ≠ j) :
    ∃ r q L : ℕ,
      r < p ∧ q < p ∧ r ≠ q ∧ 0 < L ∧ L < p ∧
      ((r = i.val ∧ q = j.val) ∨ (r = j.val ∧ q = i.val)) ∧
      (r + L) % p = q ∧
      ∃ t : ℕ, t < L ∧ (r + t) % p = 0 := by
  by_cases hi0 : i.val = 0
  · have hj0 : j.val ≠ 0 := by
      intro hj; apply hij; apply Fin.ext; omega
    refine ⟨0, j.val, j.val, ?_⟩
    refine ⟨hp, j.isLt, ?_, ?_, j.isLt, Or.inl ⟨hi0.symm, rfl⟩, ?_, ⟨0, ?_, by simp⟩⟩
    · omega
    · omega
    · simp [Nat.mod_eq_of_lt j.isLt]
    · omega
  · by_cases hj0 : j.val = 0
    · refine ⟨0, i.val, i.val, ?_⟩
      refine ⟨hp, i.isLt, ?_, ?_, i.isLt, Or.inr ⟨hj0.symm, rfl⟩, ?_, ⟨0, ?_, by simp⟩⟩
      · omega
      · omega
      · simp [Nat.mod_eq_of_lt i.isLt]
      · omega
    · by_cases hlt : i.val < j.val
      · let r := j.val; let q := i.val; let L := p - r + q
        have hr : r < p := by simpa [r] using j.isLt
        have hq : q < p := by simpa [q] using i.isLt
        refine ⟨r, q, L, ⟨hr, hq, by omega, by omega, by omega, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩⟩
        · have hsum : r + L = p + q := by simp [L]; omega
          rw [hsum]; simp [Nat.mod_eq_of_lt hq]
        · refine ⟨p - r, by omega, ?_⟩
          have hrt : r + (p - r) = p := by omega
          rw [hrt]; simp
      · have hgt : j.val < i.val := by omega
        let r := i.val; let q := j.val; let L := p - r + q
        have hr : r < p := by simpa [r] using i.isLt
        have hq : q < p := by simpa [q] using j.isLt
        refine ⟨r, q, L, ⟨hr, hq, by omega, by omega, by omega, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩⟩
        · have hsum : r + L = p + q := by simp [L]; omega
          rw [hsum]; simp [Nat.mod_eq_of_lt hq]
        · refine ⟨p - r, by omega, ?_⟩
          have hrt : r + (p - r) = p := by omega
          rw [hrt]; simp

lemma op3440_two_tracks_inside_inside_mono {V E : Type*} (I : V → Finset E) {Z Z' : Set E}
    (hZ : Z ⊆ Z') (h : inside I Z') : inside I Z := by
  rcases h with ⟨n, x, f, hx, hf, hne, h1, h2, hcover⟩
  exact ⟨n, x, f, hx, hf, hne, h1, h2, fun e he => hcover e (hZ he)⟩

lemma op3440_two_tracks_inside_color_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (h : Orders s) (d : Bool) (v : V) :
    inside (stars s) {e : Bool × V | e.1 = d} := by
  classical
  set f := s d
  have hf : Function.Injective f := h.inj d
  have hper : v ∈ Function.periodicPts f := hf.mem_periodicPts v
  let p := Function.minimalPeriod f v
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  haveI : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  let x : Fin p → V := fun i => f^[i.val] v
  let e : Fin p → Bool × V := fun i => (d, x i)
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hi : i.val < p := i.isLt
    have hj : j.val < p := j.isLt
    have hEq := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := v) hi hj hij
    exact Fin.ext hEq
  have hnext : ∀ i : Fin p, x (i + 1) = f (x i) := by
    intro i
    have hval : ((i + 1 : Fin p).val) = (i.val + 1) % p := by simp [Fin.val_add]
    change f^[((i + 1 : Fin p).val)] v = f (f^[i.val] v)
    rw [hval]
    change f^[(i.val + 1) % Function.minimalPeriod f v] v = f (f^[i.val] v)
    rw [Function.iterate_mod_minimalPeriod_eq]
    rw [Function.iterate_succ_apply']
  refine op3440_two_tracks_inside_inside_of_fin_cycle (stars s) {e : Bool × V | e.1 = d}
    p x e hx_inj ?_ ?_ ?_ ?_
  · intro i j hij
    apply hx_inj
    exact congrArg Prod.snd hij
  · intro i
    rw [hnext i]
    exact h.ne d (x i)
  · intro i
    constructor
    · simp [e, x, stars]
    · rw [hnext i]
      simp [e, x, stars, f]
  · intro z hz
    rcases z with ⟨dz, w⟩
    simp only [Set.mem_ofPred_eq] at hz
    have hd : dz = d := hz
    subst dz
    obtain ⟨k, hk⟩ := op3440_two_tracks_inside_transitive s h d v w
    have hkmod : f^[k % p] v = w := by
      rw [← hk]
      exact Function.iterate_mod_minimalPeriod_eq
    refine ⟨⟨k % p, Nat.mod_lt k hp⟩, ?_⟩
    simp [e, x, hkmod]

lemma op3440_two_tracks_inside_diff_color {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (h : Orders s)
    (dx dy : Bool) (hdy : dy ≠ dx) (a b : V) :
    inside (stars s) {((dx, a) : Bool × V), (dy, b)} := by
  classical
  set f := s dx
  have hf : Function.Injective f := h.inj dx
  have hper : a ∈ Function.periodicPts f := hf.mem_periodicPts a
  let p := Function.minimalPeriod f a
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  haveI : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  let base : Fin p → V := fun i => f^[i.val] a
  have hbase_inj : Function.Injective base := by
    intro i j hij
    have hi : i.val < Function.minimalPeriod f a := by simpa [p] using i.isLt
    have hj : j.val < Function.minimalPeriod f a := by simpa [p] using j.isLt
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := a) hi hj hij)
  have hbase_cover : ∀ w : V, ∃ i : Fin p, base i = w := by
    intro w
    obtain ⟨k, hk⟩ := op3440_two_tracks_inside_transitive s h dx a w
    refine ⟨⟨k % p, Nat.mod_lt k hp⟩, ?_⟩
    simp only [base, f, p]
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact hk
  let i : Fin p := Classical.choose (hbase_cover b)
  have hi : base i = b := Classical.choose_spec (hbase_cover b)
  let j : Fin p := Classical.choose (hbase_cover (s dy b))
  have hj : base j = s dy b := Classical.choose_spec (hbase_cover (s dy b))
  have hij : i ≠ j := by
    intro hEq; apply h.ne dy b
    have hh : base i = base j := by rw [hEq]
    rw [hi, hj] at hh; exact hh
  obtain ⟨r, q, L, hr, hq, hrq, hLpos, hLlt, hrqij, hmod_end, tx, htxL, hmod_x⟩ :=
    op3440_two_tracks_inside_cyclic_arc hp i j hij
  let vr : V := f^[r] a
  let vq : V := f^[q] a
  have hv_end : f^[L] vr = vq := by
    calc
      f^[L] vr = f^[L] (f^[r] a) := rfl
      _ = f^[(L + r)] a := (Function.iterate_add_apply f L r a).symm
      _ = f^[(r + L)] a := by rw [Nat.add_comm]
      _ = f^[((r + L) % p)] a := (Function.iterate_mod_minimalPeriod_eq (f := f) (x := a) (n := r + L)).symm
      _ = f^[q] a := by rw [hmod_end]
      _ = vq := rfl
  have hv_x : f^[tx] vr = a := by
    calc
      f^[tx] vr = f^[tx] (f^[r] a) := rfl
      _ = f^[(tx + r)] a := (Function.iterate_add_apply f tx r a).symm
      _ = f^[(r + tx)] a := by rw [Nat.add_comm]
      _ = f^[((r + tx) % p)] a := (Function.iterate_mod_minimalPeriod_eq (f := f) (x := a) (n := r + tx)).symm
      _ = f^[0] a := by rw [hmod_x]
      _ = a := rfl
  have hvr_blue : vr = b ∨ vr = s dy b := by
    rcases hrqij with ⟨hri, _⟩ | ⟨hrj, _⟩
    · left
      have hEqFin : (⟨r, hr⟩ : Fin p) = i := Fin.ext hri
      have hbase_eq : base ⟨r, hr⟩ = b := by rw [hEqFin]; exact hi
      simpa [base, vr] using hbase_eq
    · right
      have hEqFin : (⟨r, hr⟩ : Fin p) = j := Fin.ext hrj
      have hbase_eq : base ⟨r, hr⟩ = s dy b := by rw [hEqFin]; exact hj
      simpa [base, vr] using hbase_eq
  have hvq_blue : vq = b ∨ vq = s dy b := by
    rcases hrqij with ⟨_, hqj⟩ | ⟨_, hqi⟩
    · right
      have hEqFin : (⟨q, hq⟩ : Fin p) = j := Fin.ext hqj
      have hbase_eq : base ⟨q, hq⟩ = s dy b := by rw [hEqFin]; exact hj
      simpa [base, vq] using hbase_eq
    · left
      have hEqFin : (⟨q, hq⟩ : Fin p) = i := Fin.ext hqi
      have hbase_eq : base ⟨q, hq⟩ = b := by rw [hEqFin]; exact hi
      simpa [base, vq] using hbase_eq
  have mem_y : ∀ w : V, (w = b ∨ w = s dy b) → (dy, b) ∈ stars s w := by
    intro w hw
    rcases hw with rfl | rfl
    · simp [stars]
    · simp [stars]
  let u : Fin (L + 1) → V := fun t => f^[t.val] vr
  let ed : Fin (L + 1) → Bool × V := fun t =>
    if t.val < L then (dx, u t) else (dy, b)
  have hu_inj : Function.Injective u := by
    intro t1 t2 ht
    have h1 : t1.val < Function.minimalPeriod f a := by
      have : t1.val ≤ L := Nat.lt_succ_iff.mp t1.isLt
      simpa [p] using lt_of_le_of_lt this hLlt
    have h2 : t2.val < Function.minimalPeriod f a := by
      have : t2.val ≤ L := Nat.lt_succ_iff.mp t2.isLt
      simpa [p] using lt_of_le_of_lt this hLlt
    have hcancel : f^[t1.val] a = f^[t2.val] a := by
      have ht' : f^[t1.val] (f^[r] a) = f^[t2.val] (f^[r] a) := by
        simpa [u, vr] using ht
      have h1' : f^[(t1.val + r)] a = f^[(t2.val + r)] a := by
        simpa [Function.iterate_add_apply] using ht'
      have h2' : f^[(r + t1.val)] a = f^[(r + t2.val)] a := by
        simpa [Nat.add_comm] using h1'
      have h3' : f^[r] (f^[t1.val] a) = f^[r] (f^[t2.val] a) := by
        simpa [Function.iterate_add_apply] using h2'
      exact (hf.iterate r) h3'
    have heq := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := a) h1 h2 hcancel
    exact Fin.ext heq
  have hed_inj : Function.Injective ed := by
    intro t1 t2 ht
    by_cases h1 : t1.val < L <;> by_cases h2 : t2.val < L
    · simp [ed, h1, h2] at ht
      exact hu_inj ht
    · simp [ed, h1, h2] at ht
      exact (hdy ht.1.symm).elim
    · simp [ed, h1, h2] at ht
      exact (hdy ht.1).elim
    · apply Fin.ext
      have ht1 : t1.val = L := by have := t1.isLt; omega
      have ht2 : t2.val = L := by have := t2.isLt; omega
      omega
  have hu_ne_succ : ∀ t : Fin (L + 1), u t ≠ u (t + 1) := by
    intro t hEq
    have ht := hu_inj hEq
    have hval : t.val = (t.val + 1) % (L + 1) := by
      have := congrArg Fin.val ht
      simpa [Fin.val_add] using this
    by_cases hcase : t.val < L
    · have hmod : (t.val + 1) % (L + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hval
      omega
    · have htval : t.val = L := by have := t.isLt; omega
      rw [htval] at hval
      have hzero : L = 0 := by simpa using hval
      omega
  have hnext_val : ∀ t : Fin (L + 1), t.val < L → (t + 1 : Fin (L + 1)).val = t.val + 1 := by
    intro t ht
    have hval : (t + 1 : Fin (L + 1)).val = (t.val + 1) % (L + 1) := by simp [Fin.val_add]
    rw [hval]; exact Nat.mod_eq_of_lt (by omega)
  have hlast_val : ∀ t : Fin (L + 1), ¬ t.val < L → (t + 1 : Fin (L + 1)).val = 0 := by
    intro t ht
    have htval : t.val = L := by have := t.isLt; omega
    have hval : (t + 1 : Fin (L + 1)).val = (t.val + 1) % (L + 1) := by simp [Fin.val_add]
    rw [hval, htval]; simp
  have hinc : ∀ t : Fin (L + 1), ed t ∈ stars s (u t) ∧ ed t ∈ stars s (u (t + 1)) := by
    intro t
    by_cases hlt : t.val < L
    · have he : ed t = (dx, u t) := by simp [ed, hlt]
      have hnextv := hnext_val t hlt
      have hunext : u (t + 1) = f (u t) := by
        simp only [u, hnextv]
        rw [Function.iterate_succ_apply']
      constructor
      · rw [he]; simp [stars]
      · rw [he, hunext]; simp [stars, f]
    · have htval : t.val = L := by have := t.isLt; omega
      have he : ed t = (dy, b) := by simp [ed, hlt]
      have hcur : u t = vq := by simpa [u, htval] using hv_end
      have hnextv := hlast_val t hlt
      have hnext : u (t + 1) = vr := by simpa [u, hnextv]
      constructor
      · rw [he, hcur]; exact mem_y vq hvq_blue
      · rw [he, hnext]; exact mem_y vr hvr_blue
  have cover : ∀ z ∈ ({((dx, a) : Bool × V), (dy, b)} : Set (Bool × V)),
      ∃ t : Fin (L + 1), ed t = z := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · refine ⟨⟨tx, by omega⟩, ?_⟩
      simp [ed, htxL, u, hv_x]
    · refine ⟨⟨L, by omega⟩, ?_⟩
      simp [ed]
  exact op3440_two_tracks_inside_inside_of_fin_cycle (stars s) {((dx, a) : Bool × V), (dy, b)}
    (L + 1) u ed hu_inj hed_inj hu_ne_succ hinc cover

open OP3440.Cord OP3440.Trace in
theorem op3440_two_tracks_inside {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (h : Orders s) (x y : Bool × V) :
    inside (stars s) {x,y} := by
  classical
  by_cases hcol : y.1 = x.1
  · refine op3440_two_tracks_inside_inside_mono (stars s) ?_
      (op3440_two_tracks_inside_color_cycle s h x.1 x.2)
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
    rcases he with rfl | rfl
    · rfl
    · exact hcol
  · have hd := op3440_two_tracks_inside_diff_color s h x.1 y.1 hcol x.2 y.2
    simpa using hd
