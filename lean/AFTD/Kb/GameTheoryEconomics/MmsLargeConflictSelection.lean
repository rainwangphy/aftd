import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsRobustProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsSparseProtectedChoice
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_large_conflict_selection

Topic: fair_division   Node: 9ba0961b7932

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here from protected losses and forbidden pairs. Compare arXiv:2612.31277 §4 on the unrestricted half question and arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. Example of the incidence conditions in experiment 75609.

For n at least 100000, n agents have n pairwise disjoint classes each on a finite ground set, with monotone self-dual winning rules. Give a symmetric relation of forbidden pairs on labels of different agents. Each label forbids at most ten labels per other agent and the number of ordered forbidden pairs is at most n squared divided by 100000. For each good at most three labels containing the good can be paired with a label of another agent containing it without forming a forbidden pair. Then there is a choice of one class per agent avoiding all forbidden pairs with pairwise disjoint winning sets for the chosen classes.
-/

theorem mms_large_conflict_selection {α : Type} [Fintype α] [DecidableEq α]
    (n : ℕ) (hn : 100000 ≤ n)
    (C : Fin n × Fin n → Finset α) (U : Fin n × Fin n → Finset α → Prop)
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (dual : ∀ l, mms_self_dual (C l) (U l))
    (R : Fin n → Fin n → Fin n → Finset (Fin n))
    (sym : ∀ i j, i ≠ j → ∀ a b, b ∈ R i j a → a ∈ R j i b)
    (small : ∀ i j, i ≠ j → ∀ a, (R i j a).card ≤ 10)
    (cost : 100000*(Finset.univ.filter (fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
      e.1.1 ≠ e.2.1 ∧ e.2.2 ∈ R e.1.1 e.2.1 e.1.2)).card ≤ n*n)
    (thin : ∀ z, ∃ H : Finset (Fin n × Fin n), H.card ≤ 3 ∧
      ∀ i a j b, i ≠ j → z ∈ C (i,a) → z ∈ C (j,b) → b ∉ R i j a → (i,a) ∈ H) :
    ∃ x : Fin n → Fin n, (∀ i j, i ≠ j → x j ∉ R i j (x i)) ∧
      ∃ X : Fin n → Finset α, Pairwise (fun i j => Disjoint (X i) (X j)) ∧
        ∀ i, U (i,x i) (X i) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have cyc : ∀ i, finRotate n (finRotate n i) ≠ i := by
    cases n with
    | zero => omega
    | succ q =>
      intro i e
      have r := coe_finRotate i
      have r' := coe_finRotate (finRotate q.succ i)
      rw [e] at r'
      simp only [Fin.ext_iff,Fin.val_last] at r r'
      split at r <;> split at r' <;> omega
  have pre (h : Fin n) : ∃ i, i ≠ h ∧ finRotate n i = h := by
    obtain ⟨i,e⟩ := (finRotate n).surjective h
    refine ⟨i,fun v => cyc i ?_,e⟩
    rw [show finRotate n i = i from e.trans v.symm,e,v]
  choose H hs core using thin
  let G (z : α) := (H z).filter fun l => z ∈ C l
  have tiny (z) : (G z).card ≤ 3 := (Finset.card_filter_le _ _).trans (hs z)
  have per (z : α) (l) (hl : l ∈ G z) (k) (hk : k ∈ G z) (eq : l.1 = k.1) : l = k := by
    refine Prod.ext eq ?_
    by_contra ne
    have a := (Finset.mem_filter.mp hl).2
    have b := (Finset.mem_filter.mp hk).2
    exact Finset.disjoint_left.mp (sep l.1 ne) a (by rw [eq]; exact b)
  choose give uniq covers using fun z =>
    MmsProtect.offer (finRotate n) (finRotate n).injective cyc (G z) (tiny z) (per z)
  let ok (x : Fin n → Fin n) := ∀ i j, i ≠ j → x j ∉ R i j (x i)
  let X (x : Fin n → Fin n) (i) := Finset.univ.filter fun z => z ∈ C (i,x i) ∧
    (give z x i ∨ ∀ j, j ≠ i → z ∉ C (j,x j))
  have dis (x) : Pairwise fun i j => Disjoint (X x i) (X x j) := by
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro z a b
    obtain ⟨zi,ga⟩ := (Finset.mem_filter.mp a).2
    obtain ⟨zj,gb⟩ := (Finset.mem_filter.mp b).2
    exact ne (uniq _ _ _ _ (ga.resolve_right fun p => p _ ne.symm zj)
      (gb.resolve_right fun p => p _ ne zi))
  by_contra no
  have need (x) : ∃ i, ok x → ¬ U (i,x i) (X x i) := by
    by_cases e : ok x
    · by_contra! h
      exact no ⟨x,e,X x,dis x,fun i => (h i).2⟩
    exact ⟨0,fun a => (e a).elim⟩
  choose f hf using need
  obtain ⟨x,y,hx,hy,i,ex,ey,e,diff⟩ :=
    mms_robust_protected_loss_collision n hn R sym small cost (finRotate n) pre f
  have lost := hf x hx
  have lost' := hf y hy
  rw [ex] at lost
  rw [ey,← e] at lost'
  have h := dual (i,x i)
  have w : U (i,x i) (C (i,x i) \ X x i) := Classical.byContradiction fun a => lost ((h.2 _).mpr a)
  apply lost'
  apply h.1 _ _ _ w
  intro z hz
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hz
  have has : ∃ j, j ≠ i ∧ z ∈ C (j,x j) := by
    by_contra! r
    exact b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,Or.inr r⟩)
  obtain ⟨j,ne,mem⟩ := has
  have memG : (i,x i) ∈ G z := Finset.mem_filter.mpr
    ⟨core z i _ j _ ne.symm a mem (hx _ _ ne.symm),a⟩
  have one := covers z x y i e diff memG
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [←e],Or.inl (one.resolve_left
    (fun hn => b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,Or.inl hn⟩)))⟩
