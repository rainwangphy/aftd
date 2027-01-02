import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxLabeledWalkCycle
import AFTD.Kb.GameTheoryEconomics.EfxEfficientIntersectingObjections
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_efficient_spare_matching

Topic: fair_division   Node: 4ed94d0d5e1e

Provenance: original. Related work: IN-4034, OP-7. Steps 70, 72, 80 and 84, extending the marked exchange in efx_efficient_intersecting_objections. Compare arXiv:2503.01368 Section 5 on fixed extensions, arXiv:2612.45371 Section 4 on partial payments and arXiv:2102.10654 Section 4 on charity. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 102969, 102971 and 102977.

For any real additive values take a disjoint partial allocation X Pareto efficient among disjoint partial allocations with the same multiset of sizes. Let U be any set of unassigned goods and R a nonempty group of agents. If no more than k disjoint ordinary envy edges can be chosen within R, with k positive, there is a single agent j in R such that all but at most k−1 goods in U can each be added to X(j) separately, with every other member of R accepting all one-good deletions. One may always take k to be the larger of one and the floor of half the group size.
-/

set_option maxHeartbeats 1400000
namespace EfxTickets
open Finset EfxRound EfxTwin EfxCollision
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m}
    {U : Bag m} {R H : Finset (Fin n)} {a g : Fin n → Fin m} {p : Equiv.Perm (Fin n)}

lemma distinct_ticket (dis : is_partial_allocation X) (free : ∀ i j, g i ∉ X j)
    (mark : ∀ i, a i ∈ insert (g i) (X i)) (separate : ∀ i j, i ≠ j → a i = g i → a j = g j →
      a (p i) ≠ g (p i) → a (p j) ≠ g (p j) → g (p i) ≠ g (p j))
    (i j) (ne : i ≠ j) (hi : a (p i) ≠ g (p i)) (hj : a (p j) ≠ g (p j))
    (eq : ticket g a p i = ticket g a p j) : False := by
  unfold ticket at eq
  split_ifs at eq with ei ej ej
  · exact separate i j ne ei ej hi hj eq
  · exact free (p i) j (eq.symm ▸ (mem_insert.mp (mark j)).resolve_left ej)
  · exact free (p j) i (eq ▸ (mem_insert.mp (mark i)).resolve_left ei)
  exact disjoint_left.mp (dis i j ne) ((mem_insert.mp (mark i)).resolve_left ei)
    (eq.symm ▸ (mem_insert.mp (mark j)).resolve_left ej : a i ∈ X j)

lemma noExchange (dis : is_partial_allocation X) (opt : FullEff u X univ)
    (free : ∀ i j, g i ∉ X j) (mark : ∀ i, a i ∈ insert (g i) (X i))
    (separate : ∀ i j, i ≠ j → a i = g i → a j = g j →
      a (p i) ≠ g (p i) → a (p j) ≠ g (p j) → g (p i) ≠ g (p j))
    (step : ∀ i, p i ≠ i → i ∈ R ∧ p i ∈ R ∧
      EfxTwin.V (u i) (X i) < EfxTwin.V (u i) ((insert (g (p i)) (X (p i))).erase (a (p i))))
    (z) (mov : p z ≠ z) : False := by
  have skip := avoid dis free mark p
  have old (i) (e : a (p i) = g (p i)) : X (p i) = (X (p i)).erase (a (p i)) := by
    rw [e,erase_eq_of_notMem (free _ _)]
  have ok : is_partial_allocation (give X g a p) := by
    intro i j ne
    have sep := (dis _ _ (p.injective.ne ne)).mono
      (erase_subset (a (p i)) _) (erase_subset (a (p j)) _)
    unfold give
    split_ifs with ei ej ej
    · exact dis _ _ (p.injective.ne ne)
    · rw [old i ei]
      exact disjoint_insert_right.mpr ⟨skip j _,sep⟩
    · rw [old j ej]
      exact disjoint_insert_left.mpr ⟨skip i _,sep⟩
    exact disjoint_insert_left.mpr ⟨fun t => (mem_insert.mp t).elim
      (distinct_ticket dis free mark separate i j ne ei ej) (skip _ _),
        disjoint_insert_right.mpr ⟨skip _ _,sep⟩⟩
  have sz (i) : (give X g a p i).card = (X (p i)).card := by
    unfold give
    split
    · rfl
    next ne =>
      rw [card_insert_of_notMem (skip i (p i))]
      exact card_erase_add_one ((mem_insert.mp (mark _)).resolve_left ne)
  have gain (i) (neq : p i ≠ i) : EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (give X g a p i) := by
    apply (step i neq).2.2.trans_le
    unfold give
    split
    next e => rw [e,erase_insert (free _ _)]
    next ne =>
      have le : u i (g (p i)) ≤ u i (ticket g a p i) := by
        unfold ticket
        split
        · exact le_rfl
        next no =>
          exact opt.cheap dis (fun _ => subset_univ _) (mem_univ _) (free _) i _
            ((mem_insert.mp (mark i)).resolve_left no)
      rw [erase_insert_of_ne (Ne.symm ne)]
      unfold EfxTwin.V additive_valuation
      rw [sum_insert (show g (p i) ∉ (X (p i)).erase (a (p i)) from
        fun t => free _ _ (mem_erase.mp t).2),sum_insert (skip i (p i))]
      exact add_le_add_left le _
  refine (gain z mov).not_ge (opt _ p ok (fun _ => subset_univ _) sz ?_ z)
  intro i
  by_cases e : p i = i
  · unfold give ticket
    rw [e]
    split
    · exact le_rfl
    next ne => rw [insert_erase ((mem_insert.mp (mark _)).resolve_left ne)]
  exact (gain i e).le

lemma conflict (dis : is_partial_allocation X) (free : ∀ i, Disjoint U (X i))
    (opt : FullEff u X univ) (non : R.Nonempty)
    (f : ↥R → ↥R) (ne : ∀ j, f j ≠ j) (b : ↥R → Fin m) (bu : ∀ j, b j ∈ U)
    (x : ↥R → Fin m) (mark : ∀ j, x j ∈ insert (b j) (X j))
    (lt : ∀ j, EfxTwin.V (u (f j)) (X (f j)) <
      EfxTwin.V (u (f j)) ((insert (b j) (X j)).erase (x j)))
    (kind : ∀ j : ↥R, x j = b j ↔ j.val ∈ H)
    (sep : ∀ v w : ↥R, v.val ∉ H → w.val ∉ H → (f v).val ∈ H → (f w).val ∈ H →
      v ≠ w → f v ≠ f w → b v ≠ b w) : False := by
  classical
  let : Nonempty ↥R := non.to_subtype
  let w (i j : ↥R) : ℝ := if i = j then 0 else if f j = i then 1 else -1
  obtain ⟨p,weak,z,strict⟩ := finite_envy_cycle_improvement w
    (fun j => ⟨f j,by simp [w,ne j]⟩)
  let q : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype p
  have qp (i : ↥R) : q i = (p i).val := Equiv.Perm.ofSubtype_apply_of_mem p i.property
  obtain ⟨s,sr⟩ := non
  let g (i) := if h : i ∈ R then b ⟨i,h⟩ else b ⟨s,sr⟩
  let a (i) := if h : i ∈ R then x ⟨i,h⟩ else g i
  have gg (i : ↥R) : g i = b i := by simp [g,i.property]
  have aa (i : ↥R) : a i = x i := by simp [a,i.property]
  have fr (i j) : g i ∉ X j := by
    apply disjoint_left.mp (free j)
    unfold g
    split <;> exact bu _
  have ma (i) : a i ∈ insert (g i) (X i) := by
    by_cases h : i ∈ R
    · simpa [a,g,h] using mark ⟨i,h⟩
    simp [a,h]
  have edge (t : ↥R) (mov : p t ≠ t) : f (p t) = t := by
    by_contra no
    have aux := weak t
    norm_num [w,mov.symm,no] at aux
  have moved (i) (h : a i = g i) (l : a (q i) ≠ g (q i)) :
      ∃ t : ↥R, t.val = i ∧ f (p t) = t ∧ t.val ∈ H ∧ (p t).val ∉ H := by
    have ni : q i ≠ i := fun e => l (by rw [e,h])
    have ir : i ∈ R := by
      by_contra no
      exact ni (Equiv.Perm.ofSubtype_apply_of_not_mem p no)
    let t : ↥R := ⟨i,ir⟩
    have mov : p t ≠ t := fun e => ni ((qp t).trans (congrArg Subtype.val e))
    refine ⟨t,rfl,edge t mov,(kind t).mp ?_,fun e => l ?_⟩
    · rwa [← aa,← gg]
    change a (q t) = g (q t)
    rw [qp,aa,gg]
    exact (kind _).mpr e
  refine noExchange (p:=q) (R:=R) dis opt fr ma ?_ ?_ z ?_
  · intro i j ij ai aj li lj
    obtain ⟨v,rfl,fv,hv,sv⟩ := moved i ai li
    obtain ⟨w,rfl,fw,hw,sw⟩ := moved j aj lj
    rw [qp,qp,gg,gg]
    refine sep _ _ sv sw (by rw [fv];exact hv) (by rw [fw];exact hw)
      (p.injective.ne (fun e => ij (congrArg Subtype.val e))) ?_
    rw [fv,fw]
    exact fun e => ij (congrArg Subtype.val e)
  · intro i ni
    have ir : i ∈ R := by
      by_contra no
      exact ni (Equiv.Perm.ofSubtype_apply_of_not_mem p no)
    let t : ↥R := ⟨i,ir⟩
    have mov : p t ≠ t := fun e => ni ((qp t).trans (congrArg Subtype.val e))
    have win := lt (p t)
    rw [edge t mov] at win
    change i ∈ R ∧ q t ∈ R ∧ EfxTwin.V (u i) (X i) <
      EfxTwin.V (u i) ((insert (g (q t)) (X (q t))).erase (a (q t)))
    rw [qp,gg,aa]
    exact ⟨ir,(p t).property,win⟩
  intro eq
  rw [qp] at eq
  exact strict.ne (congrArg (w z) (Subtype.ext eq).symm)

end EfxTickets
open Finset EfxRound EfxTwin EfxCollision EfxTickets

namespace EfxTickets
open Finset EfxRound EfxTwin
variable {n m k : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m}
    {R H C : Finset (Fin n)} {f : Fin n → Fin n}

def Capped (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (R : Finset (Fin n)) (k : ℕ) :=
  ∀ E : Finset (Fin n × Fin n),
    (∀ e ∈ E, e.1 ∈ R ∧ e.2 ∈ R) →
    (∀ e ∈ E, EfxTwin.V (u e.1) (X e.1) < EfxTwin.V (u e.1) (X e.2)) →
    (∀ e ∈ E, ∀ d ∈ E, e ≠ d → e.1 ≠ d.1 ∧ e.2 ≠ d.2 ∧ e.1 ≠ d.2 ∧ d.1 ≠ e.2) →
    E.card ≤ k

lemma count (cap : Capped u X R k) (sub : C ⊆ R)
    (closed : ∀ i ∈ C, f i ∈ C) (inj : Set.InjOn f ↑C)
    (envy : ∀ i ∈ C, i ∈ H → EfxTwin.V (u (f i)) (X (f i)) < EfxTwin.V (u (f i)) (X i)) :
    (C.filter fun i => i ∉ H ∧ f i ∈ H).card ≤ k := by
  let T := C.filter fun i => i ∉ H ∧ f i ∈ H
  let w i := (f (f i),f i)
  have eq : (T.image w).card = T.card := card_image_of_injOn (fun i hi j hj e =>
    inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 (congrArg Prod.snd e))
  change T.card ≤ k
  rw [← eq]
  apply cap
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have t := closed i (mem_filter.mp hi).1
    exact ⟨sub (closed _ t),sub t⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨ic,_,fh⟩ := mem_filter.mp hi
    exact envy _ (closed _ ic) fh
  intro e he d hd ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  obtain ⟨ic,ih,fi⟩ := mem_filter.mp hi
  obtain ⟨jc,jh,fj⟩ := mem_filter.mp hj
  have fij : f i ≠ f j := fun h => ne (congrArg w (inj ic jc h))
  exact ⟨fun h => fij (inj (closed _ ic) (closed _ jc) h),fij,
    fun h => jh ((show f i = j from inj (closed _ ic) jc h) ▸ fi),
    fun h => ih ((show f j = i from inj (closed _ jc) ic h) ▸ fj)⟩

lemma half (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (R : Finset (Fin n)) :
    Capped u X R (R.card / 2) := by
  intro E sub envy sep
  have fst : (E.image Prod.fst).card = E.card :=
    card_image_of_injOn (fun e he d hd eq => Classical.byContradiction fun ne => (sep e he d hd ne).1 eq)
  have snd : (E.image Prod.snd).card = E.card :=
    card_image_of_injOn (fun e he d hd eq => Classical.byContradiction fun ne => (sep e he d hd ne).2.1 eq)
  have dj : Disjoint (E.image Prod.fst) (E.image Prod.snd) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨d,hd,h⟩ := mem_image.mp hj
    by_cases ne : e = d
    · subst d
      have t := envy e he
      rw [h] at t
      exact lt_irrefl _ t
    exact (sep e he d hd ne).2.2.1 h.symm
  have le : (E.image Prod.fst ∪ E.image Prod.snd).card ≤ R.card :=
    card_le_card (union_subset (image_subset_iff.mpr fun e he => (sub e he).1)
      (image_subset_iff.mpr fun e he => (sub e he).2))
  rw [card_union_of_disjoint dj,fst,snd] at le
  omega

end EfxTickets

open Finset EfxTwin EfxRound EfxTickets

theorem efx_efficient_spare_matching {n m k : ℕ} (u : Fin n → Fin m → ℝ)
    (X : Fin n → Bag m) (U : Bag m) (R : Finset (Fin n))
    (dis : is_partial_allocation X) (free : ∀ i, Disjoint U (X i))
    (opt : FullEff u X univ) (non : R.Nonempty) (pos : 0 < k) (cap : Capped u X R k) :
    ∃ j ∈ R, ∃ D : Bag m, D ⊆ U ∧ D.card < k ∧
      ∀ g ∈ U, g ∉ D → ∀ i ∈ R, i ≠ j → Pass (u i) (X i) (insert g (X j)) := by
  classical
  by_contra! bad
  unfold Pass at bad
  push Not at bad
  let H := R.filter fun v => ∃ w ∈ R, EfxTwin.V (u w) (X w) < EfxTwin.V (u w) (X v)
  let A (v w : Fin n) (g : Fin m) := w ≠ v ∧ g ∈ U ∧
    ∃ x ∈ insert g (X v), EfxTwin.V (u w) (X w) <
      EfxTwin.V (u w) ((insert g (X v)).erase x) ∧ (x = g ↔ v ∈ H)
  have out (v) (vr : v ∈ R) (D : Bag m) (dk : D.card < k) : ∃ w ∈ R, ∃ g ∉ D, A v w g := by
    obtain ⟨g,gu,gd,w,wr,ne,x,xm,lt⟩ := bad v vr (D ∩ U)
      inter_subset_right ((card_le_card inter_subset_left).trans_lt dk)
    have no : g ∉ D := fun t => gd (mem_inter.mpr ⟨t,gu⟩)
    have fr : g ∉ X v := disjoint_left.mp (free v) gu
    by_cases env : v ∈ H
    · obtain ⟨a,ar,win⟩ := (mem_filter.mp env).2
      refine ⟨a,ar,g,no,?_,gu,g,mem_insert_self _ _,?_,by simp [env]⟩
      · exact fun e => win.ne (congrArg (fun i => EfxTwin.V (u a) (X i)) e)
      rwa [erase_insert fr]
    refine ⟨w,wr,g,no,ne,gu,x,xm,lt,?_,fun h => (env h).elim⟩
    rintro rfl
    rw [erase_insert fr] at lt
    exact mem_filter.mpr ⟨vr,w,wr,lt⟩
  obtain ⟨C,f,b,cn,sub,step,inj,alt⟩ := efx_labeled_walk_cycle R H A pos non out
  have ac (i : ↥C) := (step i i.property).2
  let F (i : ↥C) : ↥C := ⟨f i,(step i i.property).1⟩
  have pick (i : ↥C) : ∃ x ∈ insert (b i) (X i), EfxTwin.V (u (F i)) (X (F i)) <
      EfxTwin.V (u (F i)) ((insert (b i) (X i)).erase x) ∧ (x = b i ↔ i.val ∈ H) :=
    (ac i).2.2
  choose x mark win kind using pick
  have envy (i) (ic : i ∈ C) (ih : i ∈ H) :
      EfxTwin.V (u (f i)) (X (f i)) < EfxTwin.V (u (f i)) (X i) := by
    let t : ↥C := ⟨i,ic⟩
    have lt := win t
    rw [(kind t).mpr ih,erase_insert (disjoint_left.mp (free t.val) (ac t).2.1)] at lt
    exact lt
  have size := EfxTickets.count cap sub (fun i hi => (step i hi).1) inj envy
  have distinct := alt.resolve_left size.not_gt
  exact EfxTickets.conflict (H:=H) dis free opt cn F
    (fun i h => (ac i).1 (congrArg Subtype.val h)) (fun i => b i.val) (fun i => (ac i).2.1)
    x mark win kind (fun v w vh wh fv fw ne _ eq => ne (Subtype.ext
      (distinct (mem_filter.mpr ⟨v.property,vh,fv⟩) (mem_filter.mpr ⟨w.property,wh,fw⟩) eq)))
