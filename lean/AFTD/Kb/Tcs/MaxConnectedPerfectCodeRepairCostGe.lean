import AFTD.Prelude
import AFTD.Kb.Tcs.MaxConnectedPerfectCodeRepairCost
import AFTD.Kb.Tcs.LeMaxConnectedPerfectCodeRepairCost
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost
import AFTD.Kb.Tcs.PerfectCodeMaxEdgeRepairCost
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostLeMax
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostLe
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# max_connected_perfect_code_repair_cost_ge

Topic: graphs   Node: f3f2a0bb49e9

Provenance: formalization of a published result. Source: arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs), Proposition 54, the lower bound ⌈(2n−1)/3⌉ ≤ M(n); the Lean writes the bound as ⌊(2n+1)/3⌋, the same number.

For every natural number n ≥ 2, (2n+1)/3 (natural-number division, equal to ⌈(2n−1)/3⌉) is at most max_connected_perfect_code_repair_cost n: some connected graph of order n has a perfect code whose maximum edge repair cost is finite and at least ⌈(2n−1)/3⌉.
-/

def in1453b_P (n t a b : ℕ) : Prop :=
  a ≠ b ∧ (a + 1 = b ∨ b + 1 = a ∨ (a = t ∧ b = n - 1) ∨ (b = t ∧ a = n - 1))

def in1453b_Pd (n t u w a b : ℕ) : Prop :=
  in1453b_P n t a b ∧ ¬ ((a = u ∧ b = w) ∨ (a = w ∧ b = u))

def in1453b_G (n t : ℕ) : SimpleGraph (Fin n) where
  Adj a b := in1453b_P n t a.val b.val
  symm := ⟨fun a b h => by unfold in1453b_P at *; omega⟩
  loopless := ⟨fun a h => by unfold in1453b_P at h; omega⟩

lemma in1453b_del (n t : ℕ) (a b : Fin n) : ∀ c x : Fin n,
    ((in1453b_G n t).deleteEdges {s(a, b)}).Adj c x ↔ in1453b_Pd n t a.val b.val c.val x.val := by
  intro c x
  have h : s(c, x) = s(a, b) ↔ ((c.val = a.val ∧ x.val = b.val) ∨ (c.val = b.val ∧ x.val = a.val)) := by
    rw [Sym2.eq_iff]; simp only [Fin.ext_iff]
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, h]
  exact Iff.rfl

lemma in1453b_conn (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    (h : ∀ a b : Fin n, a.val + 1 = b.val → G.Adj a b) : G.Connected := by
  have key : ∀ k (hk : k < n), G.Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (h ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).reachable
  exact { preconnected := fun a b => (key a.val a.isLt).symm.trans (key b.val b.isLt)
          nonempty := ⟨⟨0, hn⟩⟩ }

lemma in1453b_pc_of_nat {n : ℕ} (G : SimpleGraph (Fin n)) (P : ℕ → ℕ → Prop) (Q : ℕ → Prop)
    (hG : ∀ a b : Fin n, G.Adj a b ↔ P a.val b.val)
    (hex : ∀ v, v < n → ∃ c, c < n ∧ Q c ∧ (c = v ∨ P c v))
    (hun : ∀ v c c', v < n → c < n → c' < n → Q c → (c = v ∨ P c v) → Q c' → (c' = v ∨ P c' v) → c = c') :
    is_perfect_code G {x : Fin n | Q x.val} := by
  intro v
  obtain ⟨c, hc, hQ, hcv⟩ := hex v.val v.isLt
  refine ⟨⟨c, hc⟩, ⟨hQ, ?_⟩, ?_⟩
  · rcases hcv with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr ((hG _ _).mpr h)
  · rintro ⟨c', hc'⟩ ⟨hQ', hc'v⟩
    apply Fin.ext
    refine hun v.val c' c v.isLt hc' hc hQ' ?_ hQ hcv
    rcases hc'v with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr ((hG _ _).mp h)

lemma in1453b_nat_of_pc {n : ℕ} (G : SimpleGraph (Fin n)) (P : ℕ → ℕ → Prop) (D : Set (Fin n))
    (hG : ∀ a b : Fin n, G.Adj a b ↔ P a.val b.val) (hD : is_perfect_code G D) :
    (∀ v, v < n → ∃ c, (∃ h : c < n, (⟨c, h⟩ : Fin n) ∈ D) ∧ (c = v ∨ P c v)) ∧
    (∀ v c c', v < n → (∃ h : c < n, (⟨c, h⟩ : Fin n) ∈ D) → (c = v ∨ P c v) →
      (∃ h : c' < n, (⟨c', h⟩ : Fin n) ∈ D) → (c' = v ∨ P c' v) → c = c') := by
  constructor
  · intro v hv
    obtain ⟨c, ⟨hc, hcv⟩, -⟩ := hD ⟨v, hv⟩
    refine ⟨c.val, ⟨c.isLt, hc⟩, ?_⟩
    rcases hcv with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr ((hG _ _).mp h)
  · rintro v c c' hv ⟨hc, hcD⟩ hcv ⟨hc', hc'D⟩ hc'v
    obtain ⟨c0, -, huniq⟩ := hD ⟨v, hv⟩
    have h1 := huniq ⟨c, hc⟩ ⟨hcD, by
      rcases hcv with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ((hG _ _).mpr h)⟩
    have h2 := huniq ⟨c', hc'⟩ ⟨hc'D, by
      rcases hc'v with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ((hG _ _).mpr h)⟩
    exact congrArg Fin.val (h1.trans h2.symm)

lemma in1453b_ex (n : ℕ) (Q : ℕ → Prop) (P : ℕ → ℕ → Prop) (t v : ℕ)
    (h : Q v ∨ (v + 1 < n ∧ Q (v + 1) ∧ P (v + 1) v) ∨ (1 ≤ v ∧ Q (v - 1) ∧ P (v - 1) v) ∨
      (t < n ∧ Q t ∧ P t v) ∨ (1 ≤ n ∧ Q (n - 1) ∧ P (n - 1) v)) (hv : v < n) :
    ∃ c, c < n ∧ Q c ∧ (c = v ∨ P c v) := by
  rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨v, hv, h, Or.inl rfl⟩
  · exact ⟨v + 1, h1, h2, Or.inr h3⟩
  · exact ⟨v - 1, by omega, h2, Or.inr h3⟩
  · exact ⟨t, h1, h2, Or.inr h3⟩
  · exact ⟨n - 1, by omega, h2, Or.inr h3⟩

lemma in1453b_path_facts (n n' : ℕ) (hn' : n' ≤ n) (P : ℕ → ℕ → Prop) (d : ℕ → Prop)
    (hd : ∀ c, d c → c < n)
    (hP1 : ∀ c v, v < n' → c < n → P c v → (c + 1 = v ∨ (v + 1 = c ∧ v + 1 < n')))
    (hP2 : ∀ x, x + 1 < n' → P x (x + 1) ∧ P (x + 1) x)
    (hdom : ∀ v, v < n → ∃ c, d c ∧ (c = v ∨ P c v))
    (hun : ∀ v c c', v < n → d c → (c = v ∨ P c v) → d c' → (c' = v ∨ P c' v) → c = c') :
    (∀ v, v < n' → d v ∨ (1 ≤ v ∧ d (v - 1)) ∨ (v + 1 < n' ∧ d (v + 1))) ∧
    (∀ x y, x < n' → y < n' → d x → d y → x < y → y ≤ x + 2 → False) := by
  constructor
  · intro v hv
    obtain ⟨c, hdc, hcv⟩ := hdom v (by omega)
    rcases hcv with h | h
    · rw [h] at hdc; exact Or.inl hdc
    · rcases hP1 c v hv (hd c hdc) h with h1 | ⟨h1, h2⟩
      · have e : v - 1 = c := by omega
        exact Or.inr (Or.inl ⟨by omega, by rw [e]; exact hdc⟩)
      · exact Or.inr (Or.inr ⟨h2, by rw [h1]; exact hdc⟩)
  · intro x y hx hy hdx hdy hxy hyx
    rcases (by omega : y = x + 1 ∨ y = x + 2) with rfl | rfl
    · have := hun x x (x + 1) (by omega) hdx (Or.inl rfl) hdy (Or.inr (hP2 x hy).2)
      omega
    · have := hun (x + 1) x (x + 2) (by omega) hdx (Or.inr (hP2 x (by omega)).1) hdy
        (Or.inr (hP2 (x + 1) hy).2)
      omega

lemma in1453b_path_code (n' : ℕ) (d : ℕ → Prop)
    (hdom : ∀ v, v < n' → d v ∨ (1 ≤ v ∧ d (v - 1)) ∨ (v + 1 < n' ∧ d (v + 1)))
    (hun : ∀ x y, x < n' → y < n' → d x → d y → x < y → y ≤ x + 2 → False)
    (ρ : ℕ) (hρ : ρ ≤ 1) (hρn : ρ < n') (hd : d ρ) :
    n' % 3 ≠ ρ ∧ ∀ x, x < n' → (d x ↔ x % 3 = ρ) := by
  have chain : ∀ k, 3 * k + ρ < n' → d (3 * k + ρ) := by
    intro k
    induction k with
    | zero => intro _; simpa using hd
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rcases hdom (3 * k + ρ + 2) (by omega) with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact (hun (3 * k + ρ) (3 * k + ρ + 2) (by omega) (by omega) h1 h (by omega) (by omega)).elim
      · have e : 3 * k + ρ + 2 - 1 = 3 * k + ρ + 1 := by omega
        rw [e] at h
        exact (hun (3 * k + ρ) (3 * k + ρ + 1) (by omega) (by omega) h1 h (by omega) (by omega)).elim
      · have e : 3 * (k + 1) + ρ = 3 * k + ρ + 2 + 1 := by omega
        rw [e]; exact h
  have hmem : ∀ x, x < n' → (d x ↔ x % 3 = ρ) := by
    intro x hx
    constructor
    · intro hdx
      by_contra hne
      by_cases hxρ : x < ρ
      · exact hun x ρ hx hρn hdx hd hxρ (by omega)
      · have hy := chain ((x - ρ) / 3) (by omega)
        exact hun (3 * ((x - ρ) / 3) + ρ) x (by omega) hx hy hdx (by omega) (by omega)
    · intro hx3
      have h := chain ((x - ρ) / 3) (by omega)
      have e : 3 * ((x - ρ) / 3) + ρ = x := by omega
      rwa [e] at h
  refine ⟨?_, hmem⟩
  intro hmod
  have hk := chain ((n' - 3 - ρ) / 3) (by omega)
  have e : 3 * ((n' - 3 - ρ) / 3) + ρ = n' - 3 := by omega
  rw [e] at hk
  rcases hdom (n' - 1) (by omega) with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact hun (n' - 3) (n' - 1) (by omega) (by omega) hk h (by omega) (by omega)
  · have e2 : n' - 1 - 1 = n' - 2 := by omega
    rw [e2] at h
    exact hun (n' - 3) (n' - 2) (by omega) (by omega) hk h (by omega) (by omega)
  · omega

lemma in1453b_cost {n : ℕ} (m : ℕ) (C D : Set (Fin n))
    (h : ∀ j, j < m → ∃ hx : 3 * (j / 2) + j % 2 < n,
      ((⟨3 * (j / 2) + j % 2, hx⟩ : Fin n) ∈ C ↔ (⟨3 * (j / 2) + j % 2, hx⟩ : Fin n) ∉ D)) :
    (m : ℕ∞) ≤ (symmDiff C D).encard := by
  let f : Fin m → Fin n := fun j => ⟨3 * (j.val / 2) + j.val % 2, (h j.val j.isLt).choose⟩
  have hinj : Function.Injective f := by
    intro j j' hjj
    have h1 : 3 * (j.val / 2) + j.val % 2 = 3 * (j'.val / 2) + j'.val % 2 := congrArg Fin.val hjj
    apply Fin.ext
    omega
  calc (m : ℕ∞) = (Set.univ : Set (Fin m)).encard := by simp [Set.encard_univ]
    _ = (f '' Set.univ).encard := (hinj.encard_image _).symm
    _ ≤ (symmDiff C D).encard := by
        refine Set.encard_le_encard ?_
        rintro _ ⟨j, -, rfl⟩
        have hs := (h j.val j.isLt).choose_spec
        rw [Set.mem_symmDiff]
        by_cases hC : f j ∈ C
        · exact Or.inl ⟨hC, hs.mp hC⟩
        · refine Or.inr ⟨?_, hC⟩
          by_contra hD
          exact hC (hs.mpr hD)

lemma in1453b_cost2 {n : ℕ} (m rC rD : ℕ) (C D : Set (Fin n)) (hr : rC + rD = 1)
    (hm : ∀ j, j < m → 3 * (j / 2) + j % 2 < n)
    (hC : ∀ x : Fin n, x.val % 3 ≠ 2 → (x ∈ C ↔ x.val % 3 = rC))
    (hD : ∀ j, j < m → ∀ h : 3 * (j / 2) + j % 2 < n,
      ((⟨3 * (j / 2) + j % 2, h⟩ : Fin n) ∈ D ↔ (3 * (j / 2) + j % 2) % 3 = rD)) :
    (m : ℕ∞) ≤ (symmDiff C D).encard := by
  refine in1453b_cost m C D ?_
  intro j hj
  refine ⟨hm j hj, ?_⟩
  have h1 := hC ⟨3 * (j / 2) + j % 2, hm j hj⟩ (by show (3 * (j / 2) + j % 2) % 3 ≠ 2; omega)
  have h2 := hD j hj (hm j hj)
  have h3 : (3 * (j / 2) + j % 2) % 3 = rC ↔ ¬ ((3 * (j / 2) + j % 2) % 3 = rD) := by omega
  exact h1.trans (h3.trans (not_congr h2).symm)

lemma in1453b_dmem {n : ℕ} (D : Set (Fin n)) (x : ℕ) (h : x < n) :
    (⟨x, h⟩ : Fin n) ∈ D ↔ ∃ h' : x < n, (⟨x, h'⟩ : Fin n) ∈ D :=
  ⟨fun hD => ⟨h, hD⟩, fun ⟨_, hD⟩ => hD⟩

lemma in1453b_lb (n m : ℕ) (G : SimpleGraph (Fin n)) (C : Set (Fin n)) (hG : G.Connected)
    (hC : is_perfect_code G C)
    (hfin : ∀ e ∈ G.edgeSet, ∃ D, is_perfect_code (G.deleteEdges {e}) D) (a b : Fin n)
    (he : s(a, b) ∈ G.edgeSet)
    (hlb : ∀ D, is_perfect_code (G.deleteEdges {s(a, b)}) D → (m : ℕ∞) ≤ (symmDiff C D).encard) :
    m ≤ max_connected_perfect_code_repair_cost n := by
  have hR : perfect_code_max_edge_repair_cost G C ≤ (n : ℕ∞) := by
    unfold perfect_code_max_edge_repair_cost
    refine iSup₂_le ?_
    intro e he'
    obtain ⟨D, hD⟩ := hfin e he'
    refine (perfect_code_edge_repair_cost_le G C D e hD).trans ?_
    calc (symmDiff C D).encard ≤ (Set.univ : Set (Fin n)).encard :=
          Set.encard_le_encard (Set.subset_univ _)
      _ = n := by simp [Set.encard_univ]
  have hne : perfect_code_max_edge_repair_cost G C ≠ ⊤ := by
    intro h
    rw [h] at hR
    exact ENat.natCast_ne_top n (top_le_iff.mp hR)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  have h1 : (m : ℕ∞) ≤ perfect_code_edge_repair_cost G C s(a, b) := by
    unfold perfect_code_edge_repair_cost
    exact le_iInf₂ hlb
  have h2 := h1.trans (perfect_code_edge_repair_cost_le_max G C _ he)
  rw [← hk] at h2
  exact (by exact_mod_cast h2 : m ≤ k).trans
    (le_max_connected_perfect_code_repair_cost n k G C hG hC hk.symm)


lemma in1453b_survive {V : Type*} (G : SimpleGraph V) (C : Set V) (hC : is_perfect_code G C)
    (u v : V) (hu : u ∉ C) (hv : v ∉ C) : is_perfect_code (G.deleteEdges {s(u, v)}) C := by
  intro x
  obtain ⟨c, ⟨hcC, hcx⟩, hc⟩ := hC x
  have hcu : c ≠ u := fun h => hu (h ▸ hcC)
  have hcv : c ≠ v := fun h => hv (h ▸ hcC)
  have hadj : (G.deleteEdges {s(u, v)}).Adj c x ↔ G.Adj c x := by
    rw [SimpleGraph.deleteEdges_adj]
    simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff]
    tauto
  refine ⟨c, ⟨hcC, hcx.imp id hadj.mpr⟩, ?_⟩
  rintro c' ⟨hc'C, hc'x⟩
  exact hc c' ⟨hc'C, hc'x.imp id fun h => (SimpleGraph.deleteEdges_adj.mp h).1⟩

lemma in1453b_ex3 (n t i v : ℕ) (Q : ℕ → Prop) (hv : v < n)
    (h : Q v ∨ (v + 1 < n ∧ Q (v + 1) ∧ v ≠ i) ∨ (1 ≤ v ∧ Q (v - 1) ∧ v ≠ i + 1)) :
    ∃ c, c < n ∧ Q c ∧ (c = v ∨ in1453b_Pd n t i (i + 1) c v) := by
  rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨v, hv, h, Or.inl rfl⟩
  · exact ⟨v + 1, h1, h2, Or.inr (by unfold in1453b_Pd in1453b_P; omega)⟩
  · exact ⟨v - 1, by omega, h2, Or.inr (by unfold in1453b_Pd in1453b_P; omega)⟩

lemma in1453b_adj_cases (n t i c v : ℕ) (h : c = v ∨ in1453b_Pd n t i (i + 1) c v) :
    c = v ∨ (c + 1 = v ∧ c ≠ i) ∨ (v + 1 = c ∧ v ≠ i) ∨
      (c = t ∧ v = n - 1 ∧ c ≠ v ∧ ¬ (c = i ∧ v = i + 1) ∧ ¬ (c = i + 1 ∧ v = i)) ∨
      (v = t ∧ c = n - 1 ∧ c ≠ v ∧ ¬ (c = i ∧ v = i + 1) ∧ ¬ (c = i + 1 ∧ v = i)) := by
  unfold in1453b_Pd in1453b_P at h
  omega

lemma in1453b_norm' {n : ℕ} (G : SimpleGraph (Fin n)) (a b u w : Fin n)
    (h : (a.val = u.val ∧ b.val = w.val) ∨ (a.val = w.val ∧ b.val = u.val))
    (key : ∃ D, is_perfect_code (G.deleteEdges {s(u, w)}) D) :
    ∃ D, is_perfect_code (G.deleteEdges {s(a, b)}) D := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : a = u := Fin.ext h1
    obtain rfl : b = w := Fin.ext h2
    exact key
  · obtain rfl : a = w := Fin.ext h1
    obtain rfl : b = u := Fin.ext h2
    rw [Sym2.eq_swap]; exact key

lemma in1453b_F0 (q : ℕ) (hq : 1 ≤ q) : 2 * q ≤ max_connected_perfect_code_repair_cost (3 * q) := by
  have pc : ∀ ρ, ρ < 3 → is_perfect_code (in1453b_G (3 * q) 0) {x | x.val % 3 = ρ} := by
    intro ρ hρ
    refine in1453b_pc_of_nat _ (in1453b_P (3 * q) 0) (fun x => x % 3 = ρ) (fun _ _ => Iff.rfl) ?_ ?_
    · intro v hv
      exact in1453b_ex _ _ _ 0 v (by beta_reduce; unfold in1453b_P; omega) hv
    · intro v c c' hv hc hc' h1 h2 h3 h4
      beta_reduce at h1 h3
      unfold in1453b_P at h2 h4
      omega
  refine in1453b_lb (3 * q) (2 * q) (in1453b_G (3 * q) 0) {x | x.val % 3 = 0} ?_ (pc 0 (by omega)) ?_
    ⟨0, by omega⟩ ⟨3 * q - 1, by omega⟩ ?_ ?_
  · exact in1453b_conn _ (by omega) _ (fun a b h => by
      show in1453b_P _ _ _ _
      unfold in1453b_P; omega)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
    have hab : in1453b_P (3 * q) 0 a.val b.val := he
    have ha := a.isLt
    have hb := b.isLt
    unfold in1453b_P at hab
    obtain ⟨ρ, hρ, h1, h2⟩ : ∃ ρ, ρ < 3 ∧ a.val % 3 ≠ ρ ∧ b.val % 3 ≠ ρ :=
      ⟨3 - a.val % 3 - b.val % 3, by omega⟩
    exact ⟨_, in1453b_survive _ _ (pc ρ hρ) a b h1 h2⟩
  · show in1453b_P (3 * q) 0 0 (3 * q - 1)
    unfold in1453b_P; omega
  · intro D hD
    obtain ⟨hdom, hun⟩ := in1453b_nat_of_pc _ (in1453b_Pd (3 * q) 0 0 (3 * q - 1)) D
      (in1453b_del (3 * q) 0 ⟨0, by omega⟩ ⟨3 * q - 1, by omega⟩) hD
    obtain ⟨pd, pu⟩ := in1453b_path_facts (3 * q) (3 * q) le_rfl _
      (fun c => ∃ h : c < 3 * q, (⟨c, h⟩ : Fin (3 * q)) ∈ D) (fun c ⟨h, _⟩ => h)
      (by intro c v hv hc h; unfold in1453b_Pd in1453b_P at h; omega)
      (by intro x hx; unfold in1453b_Pd in1453b_P; omega) hdom hun
    have hmem : ∀ x, x < 3 * q → ((∃ h : x < 3 * q, (⟨x, h⟩ : Fin (3 * q)) ∈ D) ↔ x % 3 = 1) := by
      rcases pd 0 (by omega) with h | ⟨h, -⟩ | ⟨hlt, h⟩
      · exact ((in1453b_path_code (3 * q) _ pd pu 0 (by omega) (by omega) h).1 (by omega)).elim
      · omega
      · exact (in1453b_path_code (3 * q) _ pd pu 1 (by omega) (by omega) h).2
    refine in1453b_cost2 (2 * q) 0 1 _ D rfl (by intro j hj; omega) (fun x _ => Iff.rfl) ?_
    intro j hj h
    exact (in1453b_dmem D _ h).trans (hmem _ h)

lemma in1453b_F1 (q : ℕ) (hq : 1 ≤ q) :
    2 * q + 1 ≤ max_connected_perfect_code_repair_cost (3 * q + 1) := by
  have pc : is_perfect_code (in1453b_G (3 * q + 1) 1) {x | x.val % 3 = 1} := by
    refine in1453b_pc_of_nat _ (in1453b_P (3 * q + 1) 1) (fun x => x % 3 = 1) (fun _ _ => Iff.rfl) ?_ ?_
    · intro v hv
      exact in1453b_ex _ _ _ 1 v (by beta_reduce; unfold in1453b_P; omega) hv
    · intro v c c' hv hc hc' h1 h2 h3 h4
      beta_reduce at h1 h3
      unfold in1453b_P at h2 h4
      omega
  refine in1453b_lb (3 * q + 1) (2 * q + 1) (in1453b_G (3 * q + 1) 1) {x | x.val % 3 = 1} ?_ pc ?_
    ⟨1, by omega⟩ ⟨3 * q, by omega⟩ ?_ ?_
  · exact in1453b_conn _ (by omega) _ (fun a b h => by
      show in1453b_P _ _ _ _
      unfold in1453b_P; omega)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
    have hab : in1453b_P (3 * q + 1) 1 a.val b.val := he
    have ha := a.isLt
    have hb := b.isLt
    unfold in1453b_P at hab
    by_cases hA : a.val % 3 ≠ 1 ∧ b.val % 3 ≠ 1
    · exact ⟨_, in1453b_survive _ _ pc a b hA.1 hA.2⟩
    by_cases hB : a.val + b.val = 1
    · refine in1453b_norm' _ a b ⟨0, by omega⟩ ⟨1, by omega⟩ (by show _ ∨ _; simp only []; omega) ?_
      clear hab hA hB
      refine ⟨_, in1453b_pc_of_nat _ (in1453b_Pd (3 * q + 1) 1 0 1) (fun x => x % 3 = 1 ∨ x = 0)
        (in1453b_del (3 * q + 1) 1 ⟨0, by omega⟩ ⟨1, by omega⟩) ?_ ?_⟩
      · intro v hv
        exact in1453b_ex _ _ _ 1 v (by beta_reduce; unfold in1453b_Pd in1453b_P; omega) hv
      · intro v c c' hv hc hc' h1 h2 h3 h4
        beta_reduce at h1 h3
        unfold in1453b_Pd in1453b_P at h2 h4
        omega
    by_cases hC : a.val + b.val = 3 * q + 1 ∧ (a.val = 1 ∨ b.val = 1)
    · refine in1453b_norm' _ a b ⟨1, by omega⟩ ⟨3 * q, by omega⟩ (by show _ ∨ _; simp only []; omega) ?_
      clear hab hA hB hC
      refine ⟨_, in1453b_pc_of_nat _ (in1453b_Pd (3 * q + 1) 1 1 (3 * q)) (fun x => x % 3 = 0)
        (in1453b_del (3 * q + 1) 1 ⟨1, by omega⟩ ⟨3 * q, by omega⟩) ?_ ?_⟩
      · intro v hv
        exact in1453b_ex _ _ _ 1 v (by beta_reduce; unfold in1453b_Pd in1453b_P; omega) hv
      · intro v c c' hv hc hc' h1 h2 h3 h4
        beta_reduce at h1 h3
        unfold in1453b_Pd in1453b_P at h2 h4
        omega
    · obtain ⟨i, hi1, hi2, hi3, hi4⟩ : ∃ i, 1 ≤ i ∧ i % 3 ≠ 2 ∧ i + 1 < 3 * q + 1 ∧
          ((a.val = i ∧ b.val = i + 1) ∨ (a.val = i + 1 ∧ b.val = i)) :=
        ⟨min a.val b.val, by omega⟩
      refine in1453b_norm' _ a b ⟨i, by omega⟩ ⟨i + 1, hi3⟩ hi4 ?_
      clear hab hA hB hC hi4
      refine ⟨_, in1453b_pc_of_nat _ (in1453b_Pd (3 * q + 1) 1 i (i + 1))
        (fun x => x = 0 ∨ (3 ≤ x ∧ x ≤ i ∧ x % 3 = 0) ∨ (i + 1 ≤ x ∧ x % 3 = 2))
        (in1453b_del (3 * q + 1) 1 ⟨i, by omega⟩ ⟨i + 1, hi3⟩) ?_ ?_⟩
      · intro v hv
        exact in1453b_ex3 _ 1 i v _ hv (by beta_reduce; omega)
      · intro v c c' hv hc hc' h1 h2 h3 h4
        beta_reduce at h1 h3
        have h2' := in1453b_adj_cases _ _ _ _ _ h2
        have h4' := in1453b_adj_cases _ _ _ _ _ h4
        clear h2 h4
        omega
  · show in1453b_P (3 * q + 1) 1 1 (3 * q)
    unfold in1453b_P; omega
  · intro D hD
    obtain ⟨hdom, hun⟩ := in1453b_nat_of_pc _ (in1453b_Pd (3 * q + 1) 1 1 (3 * q)) D
      (in1453b_del (3 * q + 1) 1 ⟨1, by omega⟩ ⟨3 * q, by omega⟩) hD
    obtain ⟨pd, pu⟩ := in1453b_path_facts (3 * q + 1) (3 * q + 1) le_rfl _
      (fun c => ∃ h : c < 3 * q + 1, (⟨c, h⟩ : Fin (3 * q + 1)) ∈ D) (fun c ⟨h, _⟩ => h)
      (by intro c v hv hc h; unfold in1453b_Pd in1453b_P at h; omega)
      (by intro x hx; unfold in1453b_Pd in1453b_P; omega) hdom hun
    have hmem : ∀ x, x < 3 * q + 1 →
        ((∃ h : x < 3 * q + 1, (⟨x, h⟩ : Fin (3 * q + 1)) ∈ D) ↔ x % 3 = 0) := by
      rcases pd 0 (by omega) with h | ⟨h, -⟩ | ⟨hlt, h⟩
      · exact (in1453b_path_code (3 * q + 1) _ pd pu 0 (by omega) (by omega) h).2
      · omega
      · exact ((in1453b_path_code (3 * q + 1) _ pd pu 1 (by omega) (by omega) h).1 (by omega)).elim
    refine in1453b_cost2 (2 * q + 1) 1 0 _ D rfl (by intro j hj; omega) (fun x _ => Iff.rfl) ?_
    intro j hj h
    exact (in1453b_dmem D _ h).trans (hmem _ h)

lemma in1453b_F2 (q : ℕ) :
    2 * q + 1 ≤ max_connected_perfect_code_repair_cost (3 * q + 2) := by
  refine in1453b_lb (3 * q + 2) (2 * q + 1) (in1453b_G (3 * q + 2) (3 * q)) {x | x.val % 3 = 1} ?_ ?_ ?_
    ⟨3 * q, by omega⟩ ⟨3 * q + 1, by omega⟩ ?_ ?_
  · exact in1453b_conn _ (by omega) _ (fun a b h => by
      show in1453b_P _ _ _ _
      unfold in1453b_P; omega)
  · refine in1453b_pc_of_nat _ (in1453b_P (3 * q + 2) (3 * q)) (fun x => x % 3 = 1)
      (fun _ _ => Iff.rfl) ?_ ?_
    · intro v hv
      exact in1453b_ex _ _ _ 0 v (by beta_reduce; unfold in1453b_P; omega) hv
    · intro v c c' hv hc hc' h1 h2 h3 h4
      beta_reduce at h1 h3
      unfold in1453b_P at h2 h4
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
    have hab : in1453b_P (3 * q + 2) (3 * q) a.val b.val := he
    have ha := a.isLt
    have hb := b.isLt
    unfold in1453b_P at hab
    obtain ⟨i, hi3, hi4⟩ : ∃ i, i + 1 < 3 * q + 2 ∧
        ((a.val = i ∧ b.val = i + 1) ∨ (a.val = i + 1 ∧ b.val = i)) :=
      ⟨min a.val b.val, by omega⟩
    refine in1453b_norm' _ a b ⟨i, by omega⟩ ⟨i + 1, hi3⟩ hi4 ?_
    clear hab hi4
    have mk : ∀ Q : ℕ → Prop,
        (∀ v, v < 3 * q + 2 → Q v ∨ (v + 1 < 3 * q + 2 ∧ Q (v + 1) ∧ v ≠ i) ∨
          (1 ≤ v ∧ Q (v - 1) ∧ v ≠ i + 1)) →
        (∀ v c c', v < 3 * q + 2 → c < 3 * q + 2 → c' < 3 * q + 2 → Q c → Q c' →
          (c = v ∨ (c + 1 = v ∧ c ≠ i) ∨ (v + 1 = c ∧ v ≠ i)) →
          (c' = v ∨ (c' + 1 = v ∧ c' ≠ i) ∨ (v + 1 = c' ∧ v ≠ i)) → c = c') →
        ∃ D, is_perfect_code ((in1453b_G (3 * q + 2) (3 * q)).deleteEdges
          {s((⟨i, by omega⟩ : Fin (3 * q + 2)), ⟨i + 1, hi3⟩)}) D := by
      intro Q h1 h2
      refine ⟨_, in1453b_pc_of_nat _ (in1453b_Pd (3 * q + 2) (3 * q) i (i + 1)) Q
        (in1453b_del (3 * q + 2) (3 * q) ⟨i, by omega⟩ ⟨i + 1, hi3⟩) ?_ ?_⟩
      · intro v hv
        exact in1453b_ex3 _ _ i v Q hv (h1 v hv)
      · intro v c c' hv hc hc' k1 k2 k3 k4
        have k2' := in1453b_adj_cases _ _ _ _ _ k2
        have k4' := in1453b_adj_cases _ _ _ _ _ k4
        clear k2 k4
        exact h2 v c c' hv hc hc' k1 k3 (by omega) (by omega)
    rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with hi | hi | hi
    · refine mk (fun x => (x ≤ i ∧ x % 3 = 0) ∨ (i < x ∧ x % 3 = 1)) ?_ ?_
      · intro v hv; omega
      · intro v c c' hv hc hc' h1 h2 h3 h4; omega
    · refine mk (fun x => (x ≤ i ∧ x % 3 = 1) ∨ (i < x ∧ x % 3 = 0)) ?_ ?_
      · intro v hv; omega
      · intro v c c' hv hc hc' h1 h2 h3 h4; omega
    · refine mk (fun x => x % 3 = 1) ?_ ?_
      · intro v hv; omega
      · intro v c c' hv hc hc' h1 h2 h3 h4; omega
  · show in1453b_P (3 * q + 2) (3 * q) (3 * q) (3 * q + 1)
    unfold in1453b_P; omega
  · intro D hD
    obtain ⟨hdom, hun⟩ := in1453b_nat_of_pc _ (in1453b_Pd (3 * q + 2) (3 * q) (3 * q) (3 * q + 1)) D
      (in1453b_del (3 * q + 2) (3 * q) ⟨3 * q, by omega⟩ ⟨3 * q + 1, by omega⟩) hD
    obtain ⟨pd, pu⟩ := in1453b_path_facts (3 * q + 2) (3 * q + 1) (by omega) _
      (fun c => ∃ h : c < 3 * q + 2, (⟨c, h⟩ : Fin (3 * q + 2)) ∈ D) (fun c ⟨h, _⟩ => h)
      (by intro c v hv hc h; unfold in1453b_Pd in1453b_P at h; omega)
      (by intro x hx; unfold in1453b_Pd in1453b_P; omega) hdom hun
    have hmem : ∀ x, x < 3 * q + 1 →
        ((∃ h : x < 3 * q + 2, (⟨x, h⟩ : Fin (3 * q + 2)) ∈ D) ↔ x % 3 = 0) := by
      rcases pd 0 (by omega) with h | ⟨h, -⟩ | ⟨hlt, h⟩
      · exact (in1453b_path_code (3 * q + 1) _ pd pu 0 (by omega) (by omega) h).2
      · omega
      · exact ((in1453b_path_code (3 * q + 1) _ pd pu 1 (by omega) (by omega) h).1 (by omega)).elim
    refine in1453b_cost2 (2 * q + 1) 1 0 _ D rfl (by intro j hj; omega) (fun x _ => Iff.rfl) ?_
    intro j hj h
    exact (in1453b_dmem D _ h).trans (hmem _ (by omega))

theorem max_connected_perfect_code_repair_cost_ge (n : ℕ) (hn : 2 ≤ n) :
    (2 * n + 1) / 3 ≤ max_connected_perfect_code_repair_cost n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
  rcases hq with rfl | rfl | rfl
  · have e : (2 * (3 * q) + 1) / 3 = 2 * q := by omega
    rw [e]; exact in1453b_F0 q (by omega)
  · have e : (2 * (3 * q + 1) + 1) / 3 = 2 * q + 1 := by omega
    rw [e]; exact in1453b_F1 q (by omega)
  · have e : (2 * (3 * q + 2) + 1) / 3 = 2 * q + 1 := by omega
    rw [e]; exact in1453b_F2 q
