import AFTD.Prelude
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_flexible_slot

Topic: graphs   Node: 18ad0e699efa

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

Let D,f be a Good selection on positions zero through N. Suppose x,x+1,x+2 lie in that range untouched by D and a,b are different labels. Relabel the cut ends by g so that f identifies exactly the same ends as g after merging a and b. There is a Good selection using old cuts relabelled by g and possibly one cut at x carrying a,b or at x+1 carrying b,a.
-/

open STJoin
open scoped Classical

namespace STFlex

lemma incident {D : ℕ → ℕ → Prop} {N : ℕ} {α : Type} {f : ℕ → α}
    (ok : Good N D f) {u} (hu : Hit D u) :
    ∃ t, D t (t+1) ∧ (u=t ∨ u=t+1) := by
  obtain ⟨v,h⟩ := hu
  rcases (ok.edge h).2.2 with e|e
  · subst v; exact ⟨u,h,.inl rfl⟩
  · subst u; exact ⟨v,ok.sym h,.inr rfl⟩

end STFlex



open STJoin

namespace STFlex

variable {N : ℕ} {α β : Type} {D : ℕ → ℕ → Prop} {f : ℕ → β} {g : ℕ → α}
  {x : ℕ} {a b : α}

def paint (x : ℕ) (a b : α) (g : ℕ → α) (u : ℕ) :=
  if u = x then a else if u = x+1 then b else g u

theorem flex_twice (ok : Good N D f)
    (free : ∀ u, Hit D u → u < x ∨ x+1 < u)
    (ab : a ≠ b)
    (eqv : ∀ u v, Hit D u → Hit D v →
      (f u = f v ↔ g u = g v ∨ (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a)))
    (both : ∃ i j, Hit D i ∧ Hit D j ∧ g i = a ∧ g j = b)
    (u : ℕ) (hu : Hit D u ∨ u = x ∨ u = x+1) :
    {w | (Hit D w ∨ w = x ∨ w = x+1) ∧ paint x a b g w = paint x a b g u}.ncard = 2 := by
  obtain ⟨i, j, hi, hj, gi, gj⟩ := both
  have ij : i ≠ j := fun e => ab (gi.symm.trans ((congrArg g e).trans gj))
  have pair : {w | Hit D w ∧ f w = f i} = {i, j} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ ?_
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact ⟨hi, rfl⟩
      · rw [Set.mem_singleton_iff] at hw
        subst w
        exact ⟨hj, (eqv j i hj hi).mpr (.inr (.inr ⟨gj, gi⟩))⟩
    · rw [ok.twice i hi, Set.ncard_pair ij]
    · exact Set.finite_of_ncard_ne_zero (by rw [ok.twice i hi]; decide)
  have inPair (w : ℕ) (hw : Hit D w) (h : g w = a ∨ g w = b) : w = i ∨ w = j := by
    have fw : f w = f i := by
      apply (eqv w i hw hi).mpr
      rcases h with h | h
      · exact .inl (h.trans gi.symm)
      · exact .inr (.inr ⟨h, gi⟩)
    have hm : w ∈ {z | Hit D z ∧ f z = f i} := ⟨hw, fw⟩
    rw [pair] at hm
    simpa using hm
  have olda (w : ℕ) : (Hit D w ∧ g w = a) ↔ w = i := by
    constructor
    · rintro ⟨hw, h⟩
      exact (inPair w hw (.inl h)).resolve_right fun e =>
        ab (h.symm.trans ((congrArg g e).trans gj))
    · intro he
      subst w
      exact ⟨hi, gi⟩
  have oldb (w : ℕ) : (Hit D w ∧ g w = b) ↔ w = j := by
    constructor
    · rintro ⟨hw, h⟩
      exact (inPair w hw (.inr h)).resolve_left fun e =>
        ab (gi.symm.trans ((congrArg g e.symm).trans h))
    · intro he
      subst w
      exact ⟨hj, gj⟩
  let T (z : α) := {w | (Hit D w ∨ w = x ∨ w = x+1) ∧ paint x a b g w = z}
  have parts (z : α) (w : ℕ) : w ∈ T z ↔ (Hit D w ∧ g w = z) ∨
      (w = x ∧ a = z) ∨ (w = x+1 ∧ b = z) := by
    have old (hw : Hit D w) : paint x a b g w = g w := by
      have := free w hw
      unfold paint
      split_ifs <;> first | rfl | omega
    constructor
    · rintro ⟨hw | hw | hw, h⟩
      · exact .inl ⟨hw, (old hw).symm.trans h⟩
      · rw [paint, if_pos hw] at h
        exact .inr (.inl ⟨hw, h⟩)
      · rw [paint, if_neg (by omega), if_pos hw] at h
        exact .inr (.inr ⟨hw, h⟩)
    · rintro (⟨hw, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩)
      · exact ⟨.inl hw, (old hw).trans h⟩
      · exact ⟨.inr (.inl hw), by rw [paint, if_pos hw, h]⟩
      · exact ⟨.inr (.inr hw), by rw [paint, if_neg (by omega), if_pos hw, h]⟩
  let q := paint x a b g u
  change (T q).ncard = 2
  by_cases ha : q = a
  · have ta : T a = {i, x} := by
      ext w
      rw [parts, olda]
      simp [Ne.symm ab]
    rw [ha, ta]
    exact Set.ncard_pair (by have := free i hi; omega)
  by_cases hb : q = b
  · have tb : T b = {j, x+1} := by
      ext w
      rw [parts, oldb]
      simp [ab]
    rw [hb, tb]
    exact Set.ncard_pair (by have := free j hj; omega)
  have rest (w : ℕ) : w ∈ T q ↔ Hit D w ∧ g w = q := by
    rw [parts]
    simp [Ne.symm ha, Ne.symm hb]
  obtain ⟨hu', gu⟩ := (rest u).mp ⟨hu, rfl⟩
  have tu : T q = {w | Hit D w ∧ f w = f u} := by
    ext w
    rw [rest, Set.mem_ofPred_eq]
    refine and_congr_right fun hw => ?_
    rw [eqv w u hw hu', gu]
    simp [ha, hb]
  rw [tu, ok.twice u hu']

end STFlex

open STJoin
open scoped Classical

namespace STFlex

variable {N x : ℕ} {α β : Type} {D : ℕ → ℕ → Prop} {f : ℕ → β} {g : ℕ → α} {a b : α}

def Reach (N x : ℕ) (D : ℕ → ℕ → Prop) (g : ℕ → α) (a b : α) : Prop :=
  ∀ A : Set ℕ, 0 ∈ A →
    (∀ i < N, ¬ D i (i+1) → i ≠ x → i ≠ x+1 → (i ∈ A ↔ i+1 ∈ A)) →
    (∀ u v, Hit D u → Hit D v → g u = g v → (u ∈ A ↔ v ∈ A)) →
    (∀ u, Hit D u → g u = a → (u ∈ A ↔ x ∈ A)) →
    (∀ u, Hit D u → g u = b → (u ∈ A ↔ x+2 ∈ A)) →
    ∀ u ≤ N, u ≠ x+1 → u ∈ A

theorem either_reach (ok : Good N D f) (bound : x+2 ≤ N)
    (free : ∀ u, Hit D u → u < x ∨ x+2 < u)
    (eqv : ∀ u v, Hit D u → Hit D v →
      (f u = f v ↔ g u = g v ∨ (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a)))
    (both : ∃ i j, Hit D i ∧ Hit D j ∧ g i = a ∧ g j = b) :
    Reach N x D g a b ∨ Reach N x D g b a := by
  have away (u : ℕ) (hu : Hit D u) : u ≠ x+1 := by
    have := free u hu
    omega
  -- Fill the middle position from x and use the old connectivity.
  have full (A : Set ℕ) (zero : 0 ∈ A)
      (step : ∀ i < N, ¬ D i (i+1) → i ≠ x → i ≠ x+1 → (i ∈ A ↔ i+1 ∈ A))
      (same : ∀ u v, Hit D u → Hit D v → g u = g v → (u ∈ A ↔ v ∈ A))
      (merge : ∀ u v, Hit D u → Hit D v → g u = a → g v = b → (u ∈ A ↔ v ∈ A))
      (bridge : x ∈ A ↔ x+2 ∈ A) : ∀ u ≤ N, u ≠ x+1 → u ∈ A := by
    let C : Set ℕ := {i | (if i = x+1 then x else i) ∈ A}
    have off (i : ℕ) (h : i ≠ x+1) : i ∈ C ↔ i ∈ A := by
      simp only [C, Set.mem_ofPred_eq, if_neg h]
    have mid : x+1 ∈ C ↔ x ∈ A := by
      simp [C]
    have walk : ∀ i < N, ¬ D i (i+1) → (i ∈ C ↔ i+1 ∈ C) := by
      intro i hi h
      by_cases e : i = x
      · subst i
        exact (off x (by omega)).trans mid.symm
      by_cases d : i = x+1
      · subst i
        exact mid.trans (bridge.trans (off (x+2) (by omega)).symm)
      exact (off i d).trans ((step i hi h e d).trans (off (i+1) (by omega)).symm)
    have join : ∀ i ∈ C, Hit D i → ∀ j, Hit D j → f i = f j → j ∈ C := by
      intro i ci hi j hj e
      have sameA : i ∈ A ↔ j ∈ A := by
        rcases (eqv i j hi hj).mp e with h|⟨ia,jb⟩|⟨ib,ja⟩
        · exact same i j hi hj h
        · exact merge i j hi hj ia jb
        · exact (merge j i hj hi ja ib).symm
      exact (off j (away j hj)).mpr (sameA.mp ((off i (away i hi)).mp ci))
    intro u hu h
    exact (off u h).mp (ok.connected C ((off 0 (by omega)).mpr zero) walk join u hu)
  by_cases first : Reach N x D g a b
  · exact Or.inl first
  right
  intro B bz bs bg bb ba v hv nv
  by_contra outB
  apply first
  intro A az as' ag aa ab u hu nu
  by_contra outA
  have splitA : ¬ (x ∈ A ↔ x+2 ∈ A) := by
    intro h
    apply outA
    exact full A az as' ag (fun i j hi hj ia jb =>
      (aa i hi ia).trans (h.trans (ab j hj jb).symm)) h u hu nu
  have splitB : ¬ (x ∈ B ↔ x+2 ∈ B) := by
    intro h
    apply outB
    exact full B bz bs bg (fun i j hi hj ia jb =>
      (ba i hi ia).trans (h.symm.trans (bb j hj jb).symm)) h v hv nv
  -- Agreement of the two sets respects all the old joins, even the split one.
  have flip (P Q R S : Prop) (pq : ¬ (P ↔ Q)) (rs : ¬ (R ↔ S)) :
      ((P ↔ R) ↔ (Q ↔ S)) ∧ ((P ↔ S) ↔ (Q ↔ R)) := by
    tauto
  obtain ⟨straight,cross⟩ := flip _ _ _ _ splitA splitB
  let C : Set ℕ := {i | i ∈ A ↔ i ∈ B}
  have agree : ∀ i ≤ N, i ≠ x+1 → (i ∈ A ↔ i ∈ B) := by
    refine full C (iff_of_true az bz) ?_ ?_ ?_ straight
    · intro i hi h e d
      exact iff_congr (as' i hi h e d) (bs i hi h e d)
    · intro i j hi hj e
      exact iff_congr (ag i j hi hj e) (bg i j hi hj e)
    · intro i j hi hj ia jb
      exact (iff_congr (aa i hi ia) (ba i hi ia)).trans
        (cross.trans (iff_congr (ab j hj jb) (bb j hj jb)).symm)
  obtain ⟨i,_,hi,_,ia,_⟩ := both
  have le : i ≤ N := by
    obtain ⟨j,h⟩ := hi
    exact (ok.edge h).1
  exact splitA ((aa i hi ia).symm.trans ((agree i le (away i hi)).trans
    ((ba i hi ia).trans (agree (x+2) bound (by omega)).symm)))

end STFlex

open STJoin
open scoped Classical

namespace STFlex

variable {N x m : ℕ} {α β : Type} {D : ℕ → ℕ → Prop}
  {f : ℕ → β} {g : ℕ → α} {a b : α}

def Bond (D : ℕ → ℕ → Prop) (m u v : ℕ) : Prop :=
  D u v ∨ (u = m ∧ v = m+1) ∨ (u = m+1 ∧ v = m)

lemma bond_iff (u) : Hit (Bond D m) u ↔ Hit D u ∨ u = m ∨ u = m+1 := by
  unfold Hit Bond
  constructor
  · rintro ⟨w,d|d|d⟩
    · exact .inl ⟨w,d⟩
    · exact .inr (.inl d.1)
    · exact .inr (.inr d.1)
  · rintro (⟨v,d⟩|e|e)
    · exact ⟨v,.inl d⟩
    · exact ⟨m+1,.inr (.inl ⟨e,rfl⟩)⟩
    · exact ⟨m,.inr (.inr ⟨e,rfl⟩)⟩

lemma bond_old (free : ∀ u, Hit D u → u < x ∨ x+2 < u) (side : m = x ∨ m = x+1)
    {u} (hu : Hit D u) : paint m a b g u = g u := by
  have := free u hu
  unfold paint
  split_ifs <;> first | rfl | omega

lemma bond_good (ok : Good N D f) (bound : x+2 ≤ N)
    (free : ∀ u, Hit D u → u < x ∨ x+2 < u)
    (ab : a ≠ b)
    (eqv : ∀ u v, Hit D u → Hit D v → (f u = f v ↔ g u = g v ∨
      (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a)))
    (both : ∃ i j, Hit D i ∧ Hit D j ∧ g i = a ∧ g j = b)
    (side : m = x ∨ m = x+1) (reachable : Reach N x D g a b) :
    Good N (Bond D m) (paint m a b g) := by
  refine ⟨?_,?_,?_,⟨m,m+1,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_,?_⟩
  · intro u v h
    exact h.elim (fun d => .inl (ok.sym d)) (fun d => .inr (by omega))
  · intro u v h
    exact h.elim ok.edge (by omega)
  · rintro u v w (h|h) (k|k)
    · exact ok.single h k
    · have := free _ ⟨_,h⟩; omega
    · have := free _ ⟨_,k⟩; omega
    · omega
  · intro u hu
    simp only [bond_iff] at hu ⊢
    exact flex_twice ok (fun v t => by have := free v t; omega) ab eqv both u hu
  · intro A az stay join
    have untouched (v) (hv : v = x ∨ v = x+1) (ne : v ≠ m) : v ∈ A ↔ v+1 ∈ A := by
      apply stay v (by omega)
      rintro (h|h)
      · have := free _ ⟨_,h⟩; omega
      · omega
    have left : m ∈ A ↔ x ∈ A := by
      rcases side with e|e
      · rw [e]
      · rw [e]; exact (untouched _ (Or.inl rfl) (by omega)).symm
    have right : m+1 ∈ A ↔ x+2 ∈ A := by
      rcases side with e|e
      · rw [e]; exact untouched _ (Or.inr rfl) (by omega)
      · rw [e]
    have link {i j} (hi : Hit D i ∨ i = m ∨ i = m+1)
        (hj : Hit D j ∨ j = m ∨ j = m+1)
        (e : paint m a b g i = paint m a b g j) : i ∈ A ↔ j ∈ A :=
      ⟨fun h => join _ h ((bond_iff _).2 hi) _ ((bond_iff _).2 hj) e,
       fun h => join _ h ((bond_iff _).2 hj) _ ((bond_iff _).2 hi) e.symm⟩
    have seen : ∀ i ≤ N, i ≠ x+1 → i ∈ A := by
      apply reachable A az
      · intro i hi d e l
        apply stay i hi
        unfold Bond
        exact fun t => t.elim d (by omega)
      · intro i j hi hj e
        exact link (.inl hi) (.inl hj) (by rw [bond_old free side hi,bond_old free side hj,e])
      · intro i hi e
        exact (link (.inl hi) (.inr (.inl rfl))
          (by rw [bond_old free side hi,e]; simp [paint])).trans left
      · intro i hi e
        exact (link (.inl hi) (.inr (.inr rfl))
          (by rw [bond_old free side hi,e]; simp [paint])).trans right
    intro u hu
    by_cases e : u = x+1
    · rw [e]
      rcases side with e'|e'
      · exact (untouched _ (Or.inr rfl) (by omega)).mpr (seen _ (by omega) (by omega))
      · exact (untouched _ (Or.inl rfl) (by omega)).mp (seen _ (by omega) (by omega))
    · exact seen u hu e

end STFlex

open STFlex

theorem st_flexible_slot {N x : ℕ} {α β : Type} {D : ℕ → ℕ → Prop} {f : ℕ → β}
    {g : ℕ → α} {a b : α}
    (ok : Good N D f) (bound : x+2 ≤ N)
    (free : ∀ u, Hit D u → u < x ∨ x+2 < u) (ab : a ≠ b)
    (eqv : ∀ u v, Hit D u → Hit D v → (f u = f v ↔ g u = g v ∨
      (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a))) :
    ∃ (E : ℕ → ℕ → Prop) (h : ℕ → α), Good N E h ∧ ∀ u, E u (u+1) →
      (D u (u+1) ∧ h u = g u ∧ h (u+1) = g (u+1)) ∨
      (u = x ∧ h u = a ∧ h (u+1) = b) ∨ (u = x+1 ∧ h u = b ∧ h (u+1) = a) := by
  by_cases both : ∃ i j, Hit D i ∧ Hit D j ∧ g i = a ∧ g j = b
  · rcases either_reach ok bound free eqv both with h|h
    · refine ⟨Bond D x,paint x a b g,bond_good ok bound free ab eqv both (.inl rfl) h,?_⟩
      rintro u (d|⟨e,_⟩|d)
      · exact .inl ⟨d,bond_old free (.inl rfl) ⟨_,d⟩,bond_old free (.inl rfl) ⟨_,ok.sym d⟩⟩
      · exact .inr (.inl ⟨e,by simp [e,paint],by simp [e,paint]⟩)
      · omega
    · have rev (u v) (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ g u = g v ∨
          (g u = b ∧ g v = a) ∨ (g u = a ∧ g v = b) := by
        rw [eqv _ _ hu hv]
        exact or_congr Iff.rfl or_comm
      obtain ⟨i,j,hi,hj,ei,ej⟩ := both
      refine ⟨Bond D (x+1),paint (x+1) b a g,bond_good ok bound free ab.symm rev ⟨j,i,hj,hi,ej,ei⟩ (.inr rfl) h,?_⟩
      rintro u (d|⟨e,_⟩|d)
      · exact .inl ⟨d,bond_old free (.inr rfl) ⟨_,d⟩,bond_old free (.inr rfl) ⟨_,ok.sym d⟩⟩
      · exact .inr (.inr ⟨e,by simp [e,paint],by simp [e,paint]⟩)
      · omega
  have eg {u v} (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ g u = g v := by
    rw [eqv _ _ hu hv]
    exact or_iff_left (fun h => both (h.elim (fun e => ⟨u,v,hu,hv,e⟩)
      (fun e => ⟨v,u,hv,hu,e.2,e.1⟩)))
  refine ⟨D,g,⟨ok.sym,ok.edge,ok.single,ok.used,?_,?_⟩,fun _ h => Or.inl ⟨h,rfl,rfl⟩⟩
  · intro u hu
    have h : {w | Hit D w ∧ g w = g u} = {w | Hit D w ∧ f w = f u} := by
      ext w
      exact and_congr_right (fun hw => (eg hw hu).symm)
    rw [h,ok.twice u hu]
  · intro A start step join
    exact ok.connected A start step (fun i m hi j hj e => join i m hi j hj ((eg hi hj).mp e))
