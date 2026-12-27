import AFTD.Prelude
import AFTD.Kb.Tcs.HasStrongOrientationOfDiameterLe
import AFTD.Kb.Tcs.DigraphReachWithin
import AFTD.Kb.Tcs.DigraphReachWithinMono
import AFTD.Kb.Tcs.IsGraphOrientation

/-!
# oriented_diameter_hamiltonian_two_regular_le

Topic: graphs   Node: 5dfd4ef00eb9

Provenance: helper lemma. arXiv:2612.40225 Section 3.2

Every finite 2-regular Hamiltonian simple graph G on vertex set V admits a strong orientation of diameter at most card V - 1 (the cyclic orientation of its Hamilton cycle).
-/

/-- A finite 2-regular Hamiltonian simple graph has a strong orientation of diameter at most card V - 1. -/
lemma oriented_diameter_hamiltonian_two_regular_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hHam : G.IsHamiltonian) (hreg : G.IsRegularOfDegree 2) :
    has_strong_orientation_of_diameter_le G (Fintype.card V - 1) := by
  classical
  by_cases hcard1 : Fintype.card V = 1
  · refine ⟨⟨fun _ _ => False⟩, ?_, ?_⟩
    · constructor
      · intro u v
        constructor
        · intro h
          rcases h with h | h
          · exact h.elim
          · exact h.elim
        · intro h
          have hsub : Subsingleton V :=
            Fintype.card_le_one_iff_subsingleton.mp (by omega)
          have : u = v := hsub.elim u v
          subst this
          exact (G.irrefl h).elim
      · intro u v h
        exact h.1
    · intro u v
      have hk : Fintype.card V - 1 = 0 := by omega
      rw [hk]
      have hsub : Subsingleton V :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hsub.elim u v
  · obtain ⟨a, p, hp⟩ := hHam hcard1
    let n := Fintype.card V
    have hn0 : n ≠ 0 := by
      intro h0
      have : Nonempty V := ⟨a⟩
      exact (Fintype.card_ne_zero : Fintype.card V ≠ 0) (by simpa [n] using h0)
    have hn2 : n ≠ 2 := by
      intro h2
      exact SimpleGraph.not_isHamiltonian_of_card_eq_two (by simpa [n] using h2) hHam
    have hn3 : 3 ≤ n := by
      have : 0 < n := Nat.pos_of_ne_zero hn0
      omega
    haveI : NeZero n := ⟨hn0⟩
    let q := p.tail
    have hq : q.IsHamiltonian := hp.isHamiltonian_tail
    have hqlen : q.support.length = n := hq.length_support
    let e0 : Fin q.support.length ≃ V := hq.getVertEquiv
    let e : Fin n ≃ V := (finCongr hqlen.symm).trans e0
    have he_apply (i : Fin n) : e i = p.getVert (i.val + 1) := by
      dsimp [e, e0]
      simp only [SimpleGraph.Walk.IsHamiltonian.getVertEquiv, Equiv.coe_fn_mk,
        Function.comp_apply, finCongr_apply]
      exact SimpleGraph.Walk.getVert_tail (p := p) (n := i.val)
    have hp_len : p.length = n := by simpa [n] using hp.length_eq
    let s : Fin n → Fin n := fun i => i + 1
    have hs_val (i : Fin n) : (s i).val = (i.val + 1) % n := by
      simp [s, Fin.val_add]
    have hsucc_edge (i : Fin n) : G.Adj (e i) (e (s i)) := by
      dsimp [s]
      rw [he_apply i, he_apply (i + 1)]
      have hval : (i + 1).val = (i.val + 1) % n := by simp [Fin.val_add]
      by_cases h : i.val + 1 < n
      · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt h
        have hvali : (i + 1).val = i.val + 1 := by rw [hval, hmod]
        rw [hvali]
        have hlt : i.val + 1 < p.length := by omega
        simpa [Nat.add_assoc] using SimpleGraph.Walk.adj_getVert_succ p hlt
      · have hi_lt : i.val < n := i.isLt
        have hi_eq : i.val + 1 = n := by omega
        have hzero : (i + 1).val = 0 := by
          rw [hval, hi_eq, Nat.mod_self]
        rw [hi_eq, hzero]
        rw [← hp_len]
        rw [SimpleGraph.Walk.getVert_length]
        have h0 := SimpleGraph.Walk.getVert_zero p
        have hadj := SimpleGraph.Walk.adj_getVert_succ p (by omega : 0 < p.length)
        simpa [h0] using hadj
    have hs2_ne (i : Fin n) : s (s i) ≠ i := by
      intro h
      have hval1 : ((1 : Fin n).val) = (1 : ℕ) := by
        rw [show ((1 : Fin n).val) = 1 % n from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [s] at h
      have hv' := congrArg Fin.val h
      simp only [Fin.val_add] at hv'
      rw [hval1] at hv'
      by_cases h1 : i.val + 1 < n
      · have hm1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt h1
        rw [hm1] at hv'
        by_cases h2 : i.val + 1 + 1 < n
        · have hm2 : (i.val + 1 + 1) % n = i.val + 1 + 1 := Nat.mod_eq_of_lt h2
          rw [hm2] at hv'
          omega
        · have heq : i.val + 1 + 1 = n := by
            have := i.isLt; omega
          rw [heq, Nat.mod_self] at hv'
          omega
      · have heq : i.val + 1 = n := by
          have := i.isLt; omega
        rw [heq, Nat.mod_self] at hv'
        have hm : (0 + 1) % n = 1 := by
          rw [zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm] at hv'
        omega
    let P : Fin n → Fin n → Prop := fun i j =>
      j = s i ∨ (j ≠ s i ∧ i ≠ s j ∧ i < j)
    let D : Digraph V := ⟨fun x y => G.Adj x y ∧ P (e.symm x) (e.symm y)⟩
    have hP_or (i j : Fin n) (hij : i ≠ j) : P i j ∨ P j i := by
      dsimp [P]
      by_cases h1 : j = s i
      · left; left; exact h1
      · by_cases h2 : i = s j
        · right; left; exact h2
        · rcases lt_or_gt_of_ne hij with hlt | hgt
          · left; right; exact ⟨h1, h2, hlt⟩
          · right; right; exact ⟨h2, h1, hgt⟩
    have hP_not_both (i j : Fin n) : P i j → ¬ P j i := by
      dsimp [P]
      intro hij hji
      rcases hij with h1 | ⟨h1a, h1b, h1lt⟩
      · rcases hji with h2 | ⟨h2a, h2b, h2lt⟩
        · apply hs2_ne i
          rw [← h1]
          exact h2.symm
        · exact h2b h1
      · rcases hji with h2 | ⟨h2a, h2b, h2lt⟩
        · exact h1b h2
        · omega
    have horient : is_graph_orientation G D := by
      constructor
      · intro u v
        constructor
        · intro h
          rcases h with h | h
          · exact h.1
          · exact h.1.symm
        · intro huv
          have hij : e.symm u ≠ e.symm v := by
            intro heq
            apply huv.ne
            calc
              u = e (e.symm u) := (e.apply_symm_apply u).symm
              _ = e (e.symm v) := by rw [heq]
              _ = v := e.apply_symm_apply v
          rcases hP_or (e.symm u) (e.symm v) hij with hpij | hpji
          · left
            exact ⟨huv, hpij⟩
          · right
            exact ⟨huv.symm, hpji⟩
      · intro u v h
        exact hP_not_both (e.symm u) (e.symm v) h.1.2 h.2.2
    have harc (i : Fin n) : D.Adj (e i) (e (s i)) := by
      refine ⟨hsucc_edge i, ?_⟩
      dsimp [P]
      left
      simp [s]
    have hreach_iter : ∀ m : ℕ, ∀ i : Fin n,
        digraph_reach_within D m (e i) (e (s^[m] i)) := by
      intro m
      induction m with
      | zero =>
          intro i
          simp [digraph_reach_within]
      | succ m ih =>
          intro i
          dsimp [digraph_reach_within]
          right
          refine ⟨e (s i), harc i, ?_⟩
          simpa [Function.iterate_succ_apply] using ih (s i)
    have hs_iter_val : ∀ m : ℕ, ∀ i : Fin n, (s^[m] i).val = (i.val + m) % n := by
      intro m
      induction m with
      | zero =>
          intro i
          simp [Nat.mod_eq_of_lt i.isLt]
      | succ m ih =>
          intro i
          rw [Function.iterate_succ_apply']
          rw [hs_val, ih i]
          rw [Nat.mod_add_mod]
          ring_nf
    have hreach_all : ∀ u v : V,
        digraph_reach_within D (Fintype.card V - 1) u v := by
      intro u v
      let i := e.symm u
      let j := e.symm v
      let m : ℕ := if i.val ≤ j.val then j.val - i.val else n - i.val + j.val
      have hm_le : m ≤ n - 1 := by
        dsimp [m]
        split_ifs with hle
        · have hjlt := j.isLt; omega
        · have hilt := i.isLt; have hjlt := j.isLt
          have hlt : j.val < i.val := by omega
          omega
      have hs_iter_eq : s^[m] i = j := by
        apply Fin.ext
        rw [hs_iter_val]
        dsimp [m]
        split_ifs with hle
        · have hsum : i.val + (j.val - i.val) = j.val := by omega
          rw [hsum, Nat.mod_eq_of_lt j.isLt]
        · have hsum : i.val + (n - i.val + j.val) = n + j.val := by
            have hilt := i.isLt
            have hlt : j.val < i.val := by omega
            omega
          rw [hsum, Nat.add_mod]
          simp [Nat.mod_eq_of_lt j.isLt]
      have hr := hreach_iter m i
      rw [hs_iter_eq] at hr
      have hr' : digraph_reach_within D m u v := by simpa [i, j] using hr
      simpa [n] using digraph_reach_within_mono D hm_le u v hr'
    refine ⟨D, horient, hreach_all⟩
