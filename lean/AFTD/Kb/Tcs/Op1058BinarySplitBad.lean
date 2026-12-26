import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058Split
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered

/-!
# op1058_binary_split_bad

Topic: graphs   Node: 153d655af340

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

The Cartesian product of the two-vertex complete graph and the ordered-pair split graph is not well-covered.
-/

theorem op1058_binary_split_bad :
    ¬ simple_graph_is_well_covered ((⊤ : SimpleGraph (Fin 2)) □ op1058_split) := by
  suffices hs : ∀ s : Finset (Fin 128 × Fin 16384), (∀ x, x ∈ s) →
      ¬ simple_graph_is_well_covered ((⊤ : SimpleGraph (Fin 2)) □ op1058_split) from
    hs Finset.univ Finset.mem_univ
  intro s hfull
  let A := (⊤ : SimpleGraph (Fin 2)) □ op1058_split
  let p : Fin 2 × ((Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384)) := (1, .inl (1,1))
  let q : Fin 2 × ((Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384)) := (0, .inl (0,0))
  let f (b : Bool) (x : Fin 128 × Fin 16384) :
      Fin 2 × ((Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384)) :=
    (if b = true ∧ x.1 = 0 then 1 else 0, .inr x)
  let F (b : Bool) := s.image (f b)
  let T (b : Bool) := insert p (if b then insert q (F b) else F b)
  have mem (b : Bool) (z) :
      z ∈ T b ↔ z = p ∨ (b = true ∧ z = q) ∨ ∃ x, f b x = z := by
    cases b <;> simp [T, F, hfull]
  have ind (b : Bool) : A.IsIndepSet (T b : Set _) := by
    intro z hz w hw _ hadj
    rcases (mem b z).mp hz with rfl | ⟨rfl,rfl⟩ | ⟨x,rfl⟩ <;>
      rcases (mem _ w).mp hw with rfl | ⟨hb,rfl⟩ | ⟨y,rfl⟩ <;>
      simp only [A, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, op1058_split,
        f, p, q, Sum.inr.injEq] at hadj <;> grind
  have maximal (b : Bool) :
      Maximal (fun t : Finset _ => A.IsIndepSet (t : Set _)) (T b) := by
    refine ⟨ind b, ?_⟩
    intro t ht hsub z hz
    have contra (w) (hw : w ∈ T b) (h : A.Adj z w) : z ∈ T b :=
      (ht hz (hsub hw) h.ne h).elim
    rcases z with ⟨r,c | x⟩
    · by_cases hr : r = 1
      · subst r
        by_cases h : c = (1,1)
        · exact (mem _ _).mpr (.inl (by rw [h]))
        exact contra p ((mem _ _).mpr (.inl rfl)) (Or.inr ⟨h,rfl⟩)
      have hr0 : r = 0 := by omega
      subst r
      cases b
      · exact contra (f false (c.1,0))
          ((mem _ _).mpr (.inr (.inr ⟨(c.1,0),rfl⟩))) (Or.inr ⟨Or.inl rfl, rfl⟩)
      · by_cases h : c = (0,0)
        · exact (mem _ _).mpr (.inr (.inl ⟨rfl, by rw [h]⟩))
        exact contra q ((mem _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))) (Or.inr ⟨h,rfl⟩)
    · have hmem : f b x ∈ T b := (mem _ _).mpr (.inr (.inr ⟨_,rfl⟩))
      by_cases hr : r = (f b x).1
      · rw [hr]
        exact hmem
      exact contra (f b x) hmem (Or.inl ⟨hr, rfl⟩)
  have card (b : Bool) : (F b).card = s.card := by
    have hinj : Function.Injective (f b) := by
      intro x y h
      exact Sum.inr.inj (congrArg Prod.snd h)
    exact Finset.card_image_of_injective s hinj
  have hp (b : Bool) : p ∉ F b := by simp [p,F,f]
  have hq : q ∉ F true := by simp [q,F,f]
  have hpq : p ∉ insert q (F true) := by
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨by simp [p,q], hp true⟩
  intro hwc
  have h := hwc (T false) (T true) (maximal false) (maximal true)
  change (insert p (F false)).card = (insert p (insert q (F true))).card at h
  rw [Finset.card_insert_of_notMem (hp _), Finset.card_insert_of_notMem hpq,
    Finset.card_insert_of_notMem hq, card, card] at h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) h
