import AFTD.Prelude

/-!
# prefix_two_sparse_star_grid_descent

Topic: combinatorics   Node: 35bb3517d9fd

Provenance: original. Related work: OP-4561, IN-2963. Compare https://arxiv.org/pdf/2612.08645 conjecture 2 and §6. Star version of the lattice phase idea in the OP-4561 campaign notes (s2865, block_obstruction). Singleton pulses are replaced by odd transfers with a shared center. Experiments 83135 and 83160. Compare the interval parameter in https://arxiv.org/pdf/2202.02217 §4.

Fix a natural number k, an integer K, any set A of nonnegative integer weights and any odd natural b. A star word with d leaves has a finite number of steps, each naming one of the d leaves and a nonnegative integer weight. A trajectory in [0,H] gives the center and every leaf freely chosen integer positions in that interval at times from zero through the final time. At each step the center changes by plus or minus the weight, the named leaf changes by the opposite amount, and all other positions stay fixed. Suppose every star word on k+1 leaves with weights equal to b or twice a member of A admits a trajectory in [0,2K]. Then every star word on k leaves with weights in A admits a trajectory in [0,K−1].
-/

set_option maxHeartbeats 1600000

private def psGridRun {d : ℕ} (B : ℤ) (n : ℕ) (e : ℕ → Fin d) (w : ℕ → ℕ)
    (x : ℕ → ℤ) (y : ℕ → Fin d → ℤ) : Prop :=
  (∀ t ≤ n, (0 ≤ x t ∧ x t ≤ B) ∧ ∀ i, 0 ≤ y t i ∧ y t i ≤ B) ∧
  (∀ t < n, |x (t+1) - x t| = w t ∧
    ∀ i, y (t+1) i - y t i = if e t = i then x t - x (t+1) else 0)

private def psGridForce {d : ℕ} (B : ℤ) (A : ℕ → Prop)
    (R : ℤ → (Fin d → ℤ) → ℤ → (Fin d → ℤ) → Prop) : Prop :=
  ∃ (n : ℕ) (e : ℕ → Fin d) (w : ℕ → ℕ), (∀ t < n, A (w t)) ∧
    ∀ x y, psGridRun B n e w x y → R (x 0) (y 0) (x n) (y n)

private theorem psGridJoin {d : ℕ} {B : ℤ} {A : ℕ → Prop}
    {R S T : ℤ → (Fin d → ℤ) → ℤ → (Fin d → ℤ) → Prop}
    (u : psGridForce B A R) (v : psGridForce B A S)
    (h : ∀ a b c f z g, R a b c f → S c f z g → T a b z g) :
    psGridForce B A T := by
  obtain ⟨n,e,w,hw,hu⟩ := u
  obtain ⟨m,p,q,hq,hv⟩ := v
  refine ⟨n+m,fun t => if t<n then e t else p (t-n),
    fun t => if t<n then w t else q (t-n),?_,?_⟩
  · intro t ht
    dsimp only
    split
    · exact hw _ (by omega)
    exact hq _ (by omega)
  rintro x y ⟨hb,hs⟩
  have l := hu x y ⟨fun t ht => hb t (by omega),by
    intro t ht
    simpa [ht] using hs t (by omega)⟩
  have r := hv (fun t => x (n+t)) (fun t => y (n+t)) ⟨fun t ht => hb _ (by omega),by
    intro t ht
    simpa [Nat.add_assoc] using hs (n+t) (by omega)⟩
  exact h _ _ _ _ _ _ l r

private theorem psGridOdd {d : ℕ} {B : ℤ} {A : ℕ → Prop}
    {r : ℕ} (a : A r) (ha : r%2 = 1) (i : Fin d) :
    psGridForce B A (fun x y z b => z%2 ≠ x%2 ∧ b i%2 ≠ y i%2 ∧
      ∀ j, i ≠ j → b j = y j) := by
  refine ⟨1,fun _ => i,fun _ => r,fun _ _ => a,?_⟩
  intro x y run
  obtain ⟨h,h'⟩ := run.2 0 (by decide)
  norm_num only [Nat.zero_add] at h h'
  have hh := h' i
  rw [if_pos rfl] at hh
  rw [abs_eq_max_neg] at h
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have := h' j
  rw [if_neg hj] at this
  omega

private theorem psGridHalf {d D : ℕ} {K : ℤ} {n : ℕ}
    {e : ℕ → Fin d} {w : ℕ → ℕ} (p : Fin d ↪ Fin D)
    {x : ℕ → ℤ} {y : ℕ → Fin D → ℤ}
    (r : psGridRun (2*K) n (fun t => p (e t)) (fun t => 2*w t) x y) :
    (∀ t ≤ n, x t%2 = x 0%2 ∧ ∀ i, y t i%2 = y 0 i%2) ∧
    (x 0%2 = 1 → (∀ i, y 0 (p i)%2 = 1) →
      psGridRun (K-1) n e w (fun t => x t / 2) (fun t i => y t (p i) / 2)) := by
  have par (t : ℕ) (ht : t ≤ n) : x t%2 = x 0%2 ∧ ∀ i, y t i%2 = y 0 i%2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨hx,hy⟩ := ih (by omega)
      obtain ⟨ha,hb⟩ := r.2 t ht
      push_cast at ha
      rw [abs_eq_max_neg] at ha
      refine ⟨by omega,?_⟩
      intro i
      have a := hb i
      have b := hy i
      split at a <;> omega
  refine ⟨par,?_⟩
  intro u v
  unfold psGridRun
  dsimp only
  constructor
  · intro t ht
    obtain ⟨h,h'⟩ := r.1 t ht
    obtain ⟨f,g⟩ := par t ht
    refine ⟨by omega,?_⟩
    intro i
    have h1 := h' (p i)
    have h2 := g (p i)
    have h3 := v i
    omega
  intro t ht
  obtain ⟨h,h'⟩ := r.2 t ht
  push_cast at h
  rw [abs_eq_max_neg] at h
  have hx := (par _ ht.le).1
  have hx' := (par _ ht).1
  refine ⟨by rw [abs_eq_max_neg]; omega,?_⟩
  intro i
  have hy := (par _ ht.le).2 (p i)
  have hy' := (par _ ht).2 (p i)
  have hh := h' (p i)
  simp only [EmbeddingLike.apply_eq_iff_eq] at hh
  split_ifs at hh ⊢ <;> omega

private theorem psGridSweep {k : ℕ} {B : ℤ} {A : ℕ → Prop}
    {r : ℕ} (a : A r) (ha : r%2 = 1) (s : Finset (Fin k))
    (block : psGridForce B A (fun (_ : ℤ) (y : Fin (k+1) → ℤ) _ b =>
      (∀ i ∈ s, y i.castSucc%2 = b i.castSucc%2) ∧
      ¬ ∀ i ∈ s, y i.castSucc%2 = 1)) :
    psGridForce B A (fun (_ : ℤ) (_ : Fin (k+1) → ℤ) _ _ => False) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨n,e,w,hw,h⟩ := block
    exact ⟨n,e,w,hw,fun x y r => (h x y r).2 (by simp)⟩
  | @insert i s hi ih =>
    apply ih
    have step : psGridForce B A (fun (_ : ℤ) (y : Fin (k+1) → ℤ) _ b =>
        (∀ j ∈ s, y j.castSucc%2 = b j.castSucc%2) ∧
        y i.castSucc%2 ≠ b i.castSucc%2 ∧
        ¬ ∀ j ∈ insert i s, y j.castSucc%2 = 1) := by
      apply psGridJoin block (psGridOdd a ha i.castSucc)
      rintro x y c f z b ⟨g,t⟩ ⟨_,l,e⟩
      refine ⟨?_,?_,t⟩
      · intro j hj
        have hij : i ≠ j := by rintro rfl; exact hi hj
        rw [e j.castSucc (by simpa using hij)]
        exact g j (Finset.mem_insert_of_mem hj)
      rw [g i (Finset.mem_insert_self _ _)]
      exact Ne.symm l
    apply psGridJoin step block
    rintro x y c f z b ⟨g,flip,t⟩ ⟨l,e⟩
    refine ⟨fun j hj => (g j hj).trans (l j (Finset.mem_insert_of_mem hj)),?_⟩
    intro allOdd
    have h : y i.castSucc%2 ≠ 1 := by
      intro he
      apply t
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      exact allOdd j hj
    apply e
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · omega
    exact (g j hj).symm.trans (allOdd j hj)

theorem prefix_two_sparse_star_grid_descent (k : ℕ) (K : ℤ) (A : ℕ → Prop)
    (b : ℕ) (hb : b%2 = 1)
    (h : ∀ (m : ℕ) (f : ℕ → Fin (k+1)) (v : ℕ → ℕ),
      (∀ t < m, v t = b ∨ ∃ a, A a ∧ v t = 2*a) →
      ∃ (x : ℕ → ℤ) (y : ℕ → Fin (k+1) → ℤ),
        (∀ t ≤ m, (0 ≤ x t ∧ x t ≤ 2*K) ∧ ∀ i, 0 ≤ y t i ∧ y t i ≤ 2*K) ∧
        ∀ t < m, |x (t+1) - x t| = v t ∧
          ∀ i, y (t+1) i - y t i = if f t = i then x t - x (t+1) else 0)
    (n : ℕ) (e : ℕ → Fin k) (w : ℕ → ℕ) (hw : ∀ t < n, A (w t)) :
    ∃ (x : ℕ → ℤ) (y : ℕ → Fin k → ℤ),
      (∀ t ≤ n, (0 ≤ x t ∧ x t ≤ K-1) ∧ ∀ i, 0 ≤ y t i ∧ y t i ≤ K-1) ∧
      ∀ t < n, |x (t+1) - x t| = w t ∧
        ∀ i, y (t+1) i - y t i = if e t = i then x t - x (t+1) else 0 := by
  classical
  let U := fun r : ℕ => r = b ∨ ∃ a, A a ∧ r = 2*a
  have u : U b := Or.inl rfl
  by_contra bad
  let p : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩
  have block : psGridForce (2*K) U (fun x (y : Fin (k+1) → ℤ) z b =>
      x%2 = z%2 ∧ (∀ i, y i%2 = b i%2) ∧
      (x%2 = 1 → ¬∀ i : Fin k, y i.castSucc%2 = 1)) := by
    refine ⟨n,fun t => p (e t),fun t => 2*w t,fun t ht => Or.inr ⟨w t,hw t ht,rfl⟩,?_⟩
    intro x y r
    obtain ⟨par,half⟩ := psGridHalf (e := e) (w := w) p r
    refine ⟨(par n le_rfl).1.symm,fun i => ((par n le_rfl).2 i).symm,?_⟩
    exact fun hx hy => bad ⟨_,_,half hx hy⟩
  have step : psGridForce (2*K) U (fun x (y : Fin (k+1) → ℤ) z b =>
      x%2 ≠ z%2 ∧ (∀ i : Fin k, y i.castSucc%2 = b i.castSucc%2) ∧
      (x%2 = 1 → ¬∀ i : Fin k, y i.castSucc%2 = 1)) := by
    apply psGridJoin block (psGridOdd u hb (Fin.last k))
    rintro x y c f z b ⟨h0,g,t⟩ ⟨l,_,r⟩
    refine ⟨by omega,?_,t⟩
    intro i
    rw [r i.castSucc (Fin.castSucc_ne_last i).symm,g]
  have impossible : psGridForce (2*K) U (fun (_ : ℤ) (_ : Fin (k+1) → ℤ) _ _ => False) := by
    apply psGridSweep u hb (Finset.univ : Finset (Fin k))
    apply psGridJoin step block
    rintro x y c f z b ⟨h0,g,t⟩ ⟨_,l,r⟩
    refine ⟨fun i _ => (g i).trans (l _),?_⟩
    intro ho
    by_cases hx : x%2 = 1
    · exact t hx fun i => ho i (Finset.mem_univ i)
    exact r (by omega) fun i => (g i).symm.trans (ho i (Finset.mem_univ i))
  obtain ⟨N,E,W,hW,H⟩ := impossible
  obtain ⟨x,y,r⟩ := h N E W hW
  exact H x y r
