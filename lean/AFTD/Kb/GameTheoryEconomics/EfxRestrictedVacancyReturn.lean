import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_restricted_vacancy_return

Topic: fair_division   Node: f2da638c6c00

Provenance: original. Related work: OP-7, IN-3744. Compare arXiv:2612.45371, Section 3 on jointly vacant bundles. Strengthen efx_failed_completion_free_pair with upper bounds for every member of an arbitrary group that can rotate the omission at old payments, for instance the strict envy reachability set. Campaign pair-cut.md and experiments 98342 and 98345.

For natural numbers n,m let every agent have strictly positive real item values on the m goods and additive bundle values. Let X be a disjoint partial EFX allocation to n agents. Write U(i) for the value of X(i) to i. Assume there is no complete EFX assignment. Fix an agent e with all subset sums distinct, whose payment cannot strictly increase in any disjoint partial EFX allocation that pays every i at least U(i). Fix any set I of agents containing e such that for every t in I other than e there is a permutation p of all agents fixing those outside I and sending t to e, for which e strictly prefers X(p(e)) to X(e) and every i in I other than t values X(p(i)) at least U(i). Then some complete assignment to the n labeled slots with bundles B and some agent a different from e have the following properties. Every i other than e passes the EFX tests in this assignment and receives at least U(i). B(a),B(e) are jointly vacant for a, meaning those two bundles can be placed at a and a different index in a full assignment where all agents except those two pass the EFX tests. Agent a values both B(a) and B(e) strictly above U(a) and values B(e) strictly above all single deletions from every B(j) with j different from e including a. Agent e values each such deletion strictly below U(e). For each j in I other than e, B(j) equals X(j), and a is outside I. For every j different from e whose bundle changes, every t in I values both X(j) and B(j) at most U(t). Each t in I values B(e) at most U(t) and e values it strictly below U(e).
-/

set_option maxHeartbeats 900000

namespace EfxRestricted
open Finset EfxFlow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
variable {e : Fin n} {X : Fin n → Finset (Fin m)}

def protectedRow (u : Fin n → Fin m → ℝ) (e : Fin n) (X : Fin n → Finset (Fin m)) :=
  ∀ Y : Fin n → Finset (Fin m), is_partial_allocation Y →
    (∀ i j, i ≠ j → ∀ g ∈ Y j, EfxFlow.val u i ((Y j).erase g) ≤ EfxFlow.val u i (Y i)) →
    (∀ i, EfxFlow.val u i (X i) ≤ EfxFlow.val u i (Y i)) → EfxFlow.val u e (Y e) ≤ EfxFlow.val u e (X e)

def light (u : Fin n → Fin m → ℝ) (e : Fin n) (X : Fin n → Finset (Fin m))
    (T : Finset (Fin m)) :=
  ∀ g ∈ T, EfxFlow.val u e (T.erase g) < EfxFlow.val u e (X e)

lemma gift (hu : ∀ i g, 0 < u i g) {F D : Finset (Fin m)} (hd : D ⊂ F)
    (bad : ¬ light u e X D) :
    ∃ S : Finset (Fin m), S ⊆ F ∧ EfxFlow.val u e (X e) < EfxFlow.val u e S ∧
      ∀ x ∈ S, light u e X (S.erase x) := by
  classical
  unfold light at bad
  push Not at bad
  obtain ⟨g,hg,hv⟩ := bad
  let pool := F.powerset.filter (fun C => EfxFlow.val u e (X e) ≤ EfxFlow.val u e C)
  have seed : D.erase g ∈ pool := mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans hd.1),hv⟩
  obtain ⟨C,mc,opt⟩ := pool.exists_min_image card ⟨_,seed⟩
  have cf : C ⊆ F := mem_powerset.mp (mem_filter.mp mc).1
  have short : C.card < F.card :=
    lt_of_le_of_lt (opt _ seed) ((card_erase_lt_of_mem hg).trans_le (card_le_card hd.1))
  obtain ⟨y,yf,yc⟩ := exists_of_ssubset (show C ⊂ F from
    ⟨cf,fun rev => short.not_ge (card_le_card rev)⟩)
  have incl : insert y C ⊆ F := insert_subset yf cf
  refine ⟨insert y C,incl,?_,?_⟩
  · apply lt_of_le_of_lt (mem_filter.mp mc).2
    unfold EfxFlow.val additive_valuation
    rw [sum_insert yc]
    exact lt_add_of_pos_left _ (hu e y)
  intro x hx z hz
  have sub : ((insert y C).erase x).erase z ⊆ F :=
    (erase_subset _ _).trans ((erase_subset _ _).trans incl)
  by_contra! large
  have lb := opt _ (mem_filter.mpr ⟨mem_powerset.mpr sub,large⟩)
  have h1 := card_erase_add_one hx
  have h2 := card_erase_add_one hz
  have h3 := card_insert_of_notMem yc
  omega

lemma bound (hp : protectedRow u e X)
    (σ : Fin m → Fin n) (hs : good u e X σ)
    (weak : ∀ j, j ≠ e → ∀ g ∈ bundle_of σ j,
      EfxFlow.val u e ((bundle_of σ j).erase g) ≤ EfxFlow.val u e (X e))
    (S : Finset (Fin m)) (sub : S ⊆ bundle_of σ e)
    (safe : ∀ b, b ≠ e → ∀ x ∈ S, EfxFlow.val u b (S.erase x) ≤ EfxFlow.val u b (bundle_of σ b)) :
    EfxFlow.val u e S ≤ EfxFlow.val u e (X e) := by
  by_contra! rise
  let Y := fun b => if b = e then S else bundle_of σ b
  have ye : Y e = S := if_pos rfl
  have old (b) (hb : b ≠ e) : Y b = bundle_of σ b := if_neg hb
  have inside (b) : Y b ⊆ bundle_of σ b := by
    by_cases be : b = e
    · subst b; rw [ye]; exact sub
    simpa only [old b be] using (Subset.refl (bundle_of σ b))
  have ds : is_partial_allocation Y := by
    intro a b ab
    exact disjoint_left.mpr fun _ ha hb =>
      ab ((mem_filter.mp (inside a ha)).2.symm.trans (mem_filter.mp (inside b hb)).2)
  have gains (b) : EfxFlow.val u b (X b) ≤ EfxFlow.val u b (Y b) := by
    by_cases be : b = e
    · subst b; rw [ye]; exact rise.le
    rw [old b be]; exact (hs b be).1
  apply (not_le_of_gt (show EfxFlow.val u e (X e) < EfxFlow.val u e (Y e) by rw [ye]; exact rise))
  refine hp Y ds ?_ gains
  intro a b ab z hz
  by_cases ae : a = e
  · subst a
    rw [old b ab.symm] at hz ⊢
    exact (weak b ab.symm z hz).trans (gains e)
  rw [old a ae]
  by_cases be : b = e
  · subst b; rw [ye] at hz ⊢; exact safe a ae z hz
  rw [old b be] at hz ⊢
  exact (hs a ae).2 b be z hz

lemma offer (hu : ∀ i g, 0 < u i g) (hp : protectedRow u e X)
    (σ : Fin m → Fin n) (hs : good u e X σ)
    (weak : ∀ j, j ≠ e → ∀ g ∈ bundle_of σ j,
      EfxFlow.val u e ((bundle_of σ j).erase g) ≤ EfxFlow.val u e (X e))
    (no : ¬ ∀ i, i ≠ e → efx_seated u σ i) :
    ∃ T : Finset (Fin m), T ⊂ bundle_of σ e ∧ light u e X T ∧
      ∃ a, a ≠ e ∧ EfxFlow.val u a (bundle_of σ a) < EfxFlow.val u a T := by
  classical
  unfold efx_seated at no
  push Not at no
  obtain ⟨i,hi,j,_,g,hg,h⟩ := no
  have je : j = e := by
    by_contra hn
    exact not_lt_of_ge ((hs i hi).2 _ hn g hg) h
  subst j
  by_cases lit : light u e X ((bundle_of σ e).erase g)
  · exact ⟨_,erase_ssubset hg,lit,i,hi,h⟩
  obtain ⟨S,sub,rise,fine⟩ := gift hu (erase_ssubset hg) lit
  by_contra none
  have safe (b) (hb : b ≠ e) (x) (hx : x ∈ S) :
      EfxFlow.val u b (S.erase x) ≤ EfxFlow.val u b (bundle_of σ b) := by
    by_contra! larger
    exact none ⟨S.erase x,⟨(erase_subset _ _).trans sub,
      fun rev => notMem_erase x _ (rev (sub hx))⟩,fine x hx,b,hb,larger⟩
  exact rise.not_ge (bound hp σ hs weak S sub safe)


variable {I : Finset (Fin n)}
def rotates (u : Fin n → Fin m → ℝ) (e : Fin n) (X : Fin n → Finset (Fin m))
    (I : Finset (Fin n)) :=
  e ∈ I ∧ ∀ t ∈ I, t ≠ e → ∃ p : Equiv.Perm (Fin n), p t = e ∧
    (∀ i, i ∉ I → p i = i) ∧
    EfxFlow.val u e (X e) < EfxFlow.val u e (X (p e)) ∧
    ∀ i ∈ I, i ≠ t → EfxFlow.val u i (X i) ≤ EfxFlow.val u i (X (p i))

def fixed (e : Fin n) (X : Fin n → Finset (Fin m)) (I : Finset (Fin n)) (σ : Fin m → Fin n) :=
  ∀ j ∈ I, j ≠ e → bundle_of σ j = X j

lemma cap (hp : protectedRow u e X) (hi : rotates u e X I)
    (σ : Fin m → Fin n) (hs : good u e X σ)
    (low : ∀ j, j ≠ e → light u e X (bundle_of σ j))
    (hf : fixed e X I σ)
    (S : Finset (Fin m)) (sub : S ⊆ bundle_of σ e)
    (lit : light u e X S)
    (safe : ∀ b, b ≠ e → ∀ x ∈ S, EfxFlow.val u b (S.erase x) ≤ EfxFlow.val u b (bundle_of σ b)) :
    ∀ t ∈ I, EfxFlow.val u t S ≤ EfxFlow.val u t (X t) := by
  intro t ht
  by_cases he : t = e
  · subst t; exact bound hp σ hs (fun j h x hx => (low j h x hx).le) S sub safe
  obtain ⟨p,pt,po,pe,pg⟩ := hi.2 _ ht he
  let Y := fun j => if j = e then S else bundle_of σ j
  have ye : Y e = S := if_pos rfl
  have yo (j) (hj : j ≠ e) : Y j = bundle_of σ j := if_neg hj
  have ys (j) : Y j ⊆ bundle_of σ j := by
    by_cases h : j = e
    · subst j; rw [ye]; exact sub
    rw [yo _ h]
  have yi (j) (hj : j ∈ I) (ne : j ≠ t) : Y (p j) = X (p j) := by
    have hn := p.injective.ne ne
    rw [pt] at hn
    have mem : p j ∈ I := by
      by_contra h
      have eq := p.injective (po _ h)
      exact h (eq.symm ▸ hj)
    rw [yo _ hn,hf _ mem hn]
  by_contra! rise
  have gain (j) : EfxFlow.val u j (X j) ≤ EfxFlow.val u j (Y (p j)) := by
    by_cases eq : j = t
    · subst j; rw [pt,ye]; exact rise.le
    by_cases h : j ∈ I
    · rw [yi _ h eq]; exact pg j h eq
    have ne : j ≠ e := fun heq => h (heq.symm ▸ hi.1)
    rw [po _ h,yo _ ne]
    exact (hs j ne).1
  have reg (i) (ine : i ≠ e) : EfxFlow.val u i (bundle_of σ i) ≤ EfxFlow.val u i (Y (p i)) := by
    by_cases h : i ∈ I
    · rw [hf _ h ine]; exact gain _
    rw [po _ h,yo _ ine]
  have ds : is_partial_allocation (fun j => Y (p j)) := by
    intro i j ij
    exact disjoint_left.mpr fun _ ha hb =>
      ij (p.injective ((mem_filter.mp (ys _ ha)).2.symm.trans (mem_filter.mp (ys _ hb)).2))
  have better : EfxFlow.val u e (X e) < EfxFlow.val u e (Y (p e)) := by
    rw [yi e hi.1 (Ne.symm he)]; exact pe
  apply better.not_ge
  refine hp (fun j => Y (p j)) ds ?_ gain
  intro i j _ x hx
  change x ∈ Y (p j) at hx
  by_cases je : p j = e
  · rw [je,ye] at hx ⊢
    by_cases ie : i = e
    · subst i; exact (lit _ hx).le.trans (gain _)
    exact (safe _ ie _ hx).trans (reg _ ie)
  rw [yo _ je] at hx ⊢
  by_cases ie : i = e
  · subst i; exact (low _ je _ hx).le.trans (gain _)
  exact ((hs _ ie).2 _ je _ hx).trans (reg _ ie)

def still (u : Fin n → Fin m → ℝ) (e : Fin n) (X : Fin n → Finset (Fin m))
    (A B : Finset (Fin m)) :=
  B = A ∨ (EfxFlow.val u e A ≤ EfxFlow.val u e (X e) ∧
    EfxFlow.val u e B ≤ EfxFlow.val u e (X e))

lemma chain {A B C : Finset (Fin m)} (ab : still u e X A B) (bc : still u e X B C) :
    still u e X A C := by
  rcases ab with rfl|h
  · exact bc
  rcases bc with rfl|i
  · exact Or.inr h
  exact Or.inr ⟨h.1,i.2⟩

lemma advance (hrot : rotates u e X I) (hu : ∀ i g, 0 < u i g) (hp : protectedRow u e X)
    (σ : Fin m → Fin n) (hs : good u e X σ)
    (low : ∀ j, j ≠ e → light u e X (bundle_of σ j))
    (hf : fixed e X I σ)
    (no : ¬ ∀ i, i ≠ e → efx_seated u σ i) :
    ∃ ρ, good u e X ρ ∧ pair u e X ρ ∧
      (∀ j, j ≠ e → light u e X (bundle_of ρ j)) ∧
      (∀ i, i ≠ e → EfxFlow.val u i (bundle_of σ i) ≤ EfxFlow.val u i (bundle_of ρ i)) ∧
      fixed e X I ρ ∧
      (∀ i, i ≠ e → ∀ t ∈ I, still u t X (bundle_of σ i) (bundle_of ρ i)) ∧
      ∃ a, a ≠ e ∧ EfxFlow.val u a (bundle_of σ a) < EfxFlow.val u a (bundle_of ρ a) := by
  classical
  obtain ⟨D,dp,lit,i,hi,h⟩ := offer hu hp σ hs
    (fun j hj g hg => (low j hj g hg).le) no
  let wants (T : Finset (Fin m)) := ∃ a, a ≠ e ∧ EfxFlow.val u a (bundle_of σ a) < EfxFlow.val u a T
  let F := D.powerset.filter wants
  obtain ⟨T,ht,opt⟩ := F.exists_min_image card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),i,hi,h⟩⟩
  obtain ⟨sub,a,ha,win⟩ := mem_filter.mp ht
  have td : T ⊆ D := mem_powerset.mp sub
  have proper : T ⊂ bundle_of σ e := ⟨td.trans dp.1,fun rev => dp.2 (rev.trans td)⟩
  have small : light u e X T := by
    intro x hx
    have er : T.erase x ⊆ D.erase x := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,td (mem_erase.mp hy).2⟩
    apply lt_of_le_of_lt _ (lit x (td hx))
    exact sum_le_sum_of_subset_of_nonneg er (fun y _ _ => (hu e y).le)
  have safe (b) (hb : b ≠ e) (x) (hx : x ∈ T) :
      EfxFlow.val u b (T.erase x) ≤ EfxFlow.val u b (bundle_of σ b) := by
    by_contra! larger
    exact not_lt_of_ge (opt (T.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans td),b,hb,larger⟩))
      (card_erase_lt_of_mem hx)
  obtain ⟨ρ,new,strict,same⟩ := give e σ ha proper
  have gain (b) (hb : b ≠ e) : EfxFlow.val u b (bundle_of σ b) ≤ EfxFlow.val u b (bundle_of ρ b) := by
    by_cases h : b = a
    · subst b;rw [new];exact win.le
    rw [same b hb h]
  have cover (b) (hb : b ≠ e) (j) (hj : j ≠ e) (x) (hx : x ∈ bundle_of ρ j) :
      EfxFlow.val u b ((bundle_of ρ j).erase x) ≤ EfxFlow.val u b (bundle_of σ b) := by
    by_cases h : j = a
    · subst j;rw [new] at hx ⊢;exact safe b hb x hx
    rw [same _ hj h] at hx ⊢
    exact (hs b hb).2 _ hj x hx
  have grow : EfxFlow.val u a (bundle_of σ a) < EfxFlow.val u a (bundle_of ρ e) := by
    obtain ⟨k,hk,hn⟩ := exists_of_ssubset strict
    exact sum_lt_sum_of_subset strict.1 hk hn (hu a k) (fun j _ _ => (hu a j).le)
  have keep (j) (hj : j ≠ e) : light u e X (bundle_of ρ j) := by
    by_cases ja : j = a
    · subst j; rw [new]; exact small
    rw [same _ hj ja]; exact low _ hj
  rw [← new] at win
  have good' : good u e X ρ := fun b hb => ⟨(hs b hb).1.trans (gain b hb),
      fun j hj x hx => (cover b hb j hj x hx).trans (gain b hb)⟩
  have upper := cap hp hrot σ hs low hf T proper.1 small safe
  have ao : a ∉ I := by
    intro h
    rw [new,hf a h ha] at win
    exact win.not_ge (upper a h)
  have fix' : fixed e X I ρ := by
    intro j hj h
    have ne : j ≠ a := fun eq => ao (eq ▸ hj)
    rw [same _ h ne,hf _ hj h]
  have changed (j) (hj : j ≠ e) (t) (ht : t ∈ I) :
      still u t X (bundle_of σ j) (bundle_of ρ j) := by
    by_cases ja : j = a
    · subst j
      rw [new]
      refine Or.inr ⟨cap hp hrot ρ good' keep fix' _ strict.1 (low _ ha) ?_ t ht,upper _ ht⟩
      exact fun b hb x hx => ((hs b hb).2 a ha x hx).trans (gain b hb)
    exact Or.inl (same j hj ja)
  exact ⟨ρ,good',
    ⟨a,ha,lt_of_le_of_lt (hs a ha).1 win,lt_of_le_of_lt (hs a ha).1 grow,
      fun j hj x hx => lt_of_le_of_lt (cover a ha j hj x hx) grow⟩,keep,gain,fix',changed,a,ha,win⟩
end EfxRestricted
open EfxRestricted EfxFlow Finset

theorem efx_restricted_vacancy_return {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (X : Fin n → Finset (Fin m))
    (hd : is_partial_allocation X)
    (hs : ∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
      additive_valuation (u i) (X i))
    (hno : ¬ ∃ σ, is_efx_goods u σ)
    (e : Fin n) (hg : Function.Injective (additive_valuation (u e)))
    (I : Finset (Fin n)) (he : e ∈ I)
    (hi : ∀ t ∈ I, t ≠ e → ∃ p : Equiv.Perm (Fin n), p t = e ∧
      (∀ i, i ∉ I → p i = i) ∧
      additive_valuation (u e) (X e) < additive_valuation (u e) (X (p e)) ∧
      ∀ i ∈ I, i ≠ t → additive_valuation (u i) (X i) ≤ additive_valuation (u i) (X (p i)))
    (hp : ∀ Y : Fin n → Finset (Fin m), is_partial_allocation Y →
      (∀ i j, i ≠ j → ∀ g ∈ Y j, additive_valuation (u i) ((Y j).erase g) ≤
        additive_valuation (u i) (Y i)) →
      (∀ i, additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
      additive_valuation (u e) (Y e) ≤ additive_valuation (u e) (X e)) :
    ∃ (σ : Fin m → Fin n) (a : Fin n), a ≠ e ∧
      (∀ i, i ≠ e → efx_seated u σ i ∧
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) ∧
      efx_joint_vacancy u a (bundle_of σ a) (bundle_of σ e) ∧
      additive_valuation (u a) (X a) <
        min (additive_valuation (u a) (bundle_of σ a)) (additive_valuation (u a) (bundle_of σ e)) ∧
      (∀ j, j ≠ e → ∀ g ∈ bundle_of σ j, additive_valuation (u a) ((bundle_of σ j).erase g) <
        additive_valuation (u a) (bundle_of σ e)) ∧
      (∀ j, j ≠ e → ∀ g ∈ bundle_of σ j, additive_valuation (u e) ((bundle_of σ j).erase g) <
        additive_valuation (u e) (X e)) ∧
      (∀ j ∈ I, j ≠ e → bundle_of σ j = X j) ∧ a ∉ I ∧
      (∀ j, j ≠ e → ∀ t ∈ I, bundle_of σ j = X j ∨
        (additive_valuation (u t) (X j) ≤ additive_valuation (u t) (X t) ∧
        additive_valuation (u t) (bundle_of σ j) ≤ additive_valuation (u t) (X t))) ∧
      (∀ t ∈ I, additive_valuation (u t) (bundle_of σ e) ≤ additive_valuation (u t) (X t)) ∧
      additive_valuation (u e) (bundle_of σ e) < additive_valuation (u e) (X e) := by
  classical
  have rot : rotates u e X I := ⟨he,hi⟩
  obtain ⟨σ₀,sub,old⟩ := begin_seating e X hd
  have good0 : EfxFlow.good u e X σ₀ := by
    intro i hi
    rw [old _ hi]
    refine ⟨le_rfl,fun j hj => ?_⟩
    rw [old _ hj]
    by_cases h : i = j
    · subst j
      intro g hg
      unfold EfxFlow.val
      rw [additive_valuation_erase_of_mem _ _ _ hg]
      exact sub_le_self _ (hu i g).le
    exact hs i j h
  have fail0 : ¬ ∀ i, i ≠ e → efx_seated u σ₀ i := by
    intro done
    apply hno
    refine ⟨σ₀,fun i => ?_⟩
    by_cases hi : i = e
    · subst i
      intro j hj g hmem
      rw [old _ (Ne.symm hj)] at hmem ⊢
      exact (hs e j hj g hmem).trans
        (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => (hu e y).le))
    exact done i hi
  have weak0 (j) (hj : j ≠ e) (g) (hmem : g ∈ bundle_of σ₀ j) :
      EfxFlow.val u e ((bundle_of σ₀ j).erase g) ≤ EfxFlow.val u e (X e) := by
    rw [old _ hj] at hmem ⊢
    exact hs e j hj.symm g hmem
  have pos : 0 < EfxFlow.val u e (X e) := by
    obtain ⟨T,_,lit,i,_,win⟩ := offer hu hp σ₀ good0 weak0 fail0
    have nt : T.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at win
      have zero : 0 ≤ EfxFlow.val u i (bundle_of σ₀ i) := sum_nonneg (fun g _ => (hu i g).le)
      exact not_lt_of_ge zero (by simpa [EfxFlow.val,additive_valuation] using win)
    obtain ⟨x,hx⟩ := nt
    exact lt_of_le_of_lt (sum_nonneg (fun y _ => (hu e y).le)) (lit x hx)
  have low0 (j) (hj : j ≠ e) : light u e X (bundle_of σ₀ j) := by
    intro x hx
    refine lt_of_le_of_ne (weak0 j hj x hx) ?_
    intro eq
    have same : (bundle_of σ₀ j).erase x = X e := hg eq
    have ne : (X e).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at pos
      simp [EfxFlow.val,additive_valuation] at pos
    obtain ⟨y,hy⟩ := ne
    have hyj := (mem_erase.mp (show y ∈ (bundle_of σ₀ j).erase x from same.symm ▸ hy)).2
    rw [old j hj] at hyj
    exact disjoint_left.mp (hd e j hj.symm) hy hyj
  let F := univ.filter (fun σ : Fin m → Fin n =>
    EfxFlow.good u e X σ ∧ (σ = σ₀ ∨ EfxFlow.pair u e X σ) ∧
      (∀ j, j ≠ e → light u e X (bundle_of σ j)) ∧
      EfxRestricted.fixed e X I σ ∧
      ∀ j, j ≠ e → ∀ t ∈ I, still u t X (X j) (bundle_of σ j))
  obtain ⟨σ,hσ,opt⟩ := F.exists_max_image
    (fun σ => ∑ i ∈ univ.erase e, EfxFlow.val u i (bundle_of σ i))
    ⟨σ₀,mem_filter.mpr ⟨mem_univ _,good0,Or.inl rfl,low0,fun j _ h => old j h,fun j h _ _ => Or.inl (old j h)⟩⟩
  obtain ⟨good,hor,low,fixI,frozen⟩ := (mem_filter.mp hσ).2
  have done : ∀ i, i ≠ e → efx_seated u σ i := by
    by_contra h
    obtain ⟨ρ,hρ,hh,keep,ge,fixR,ch,a,ha,lt⟩ := EfxRestricted.advance rot hu hp σ good low fixI h
    apply (not_lt_of_ge (opt ρ (mem_filter.mpr ⟨mem_univ _,hρ,Or.inr hh,keep,fixR,fun j h t ht => chain (frozen _ h t ht) (ch _ h t ht)⟩)))
    exact sum_lt_sum (fun i hi => ge i (mem_erase.mp hi).1)
      ⟨a,mem_erase.mpr ⟨ha,mem_univ _⟩,lt⟩
  rcases hor with rfl|⟨a,ha,la,le,strict⟩
  · exact (fail0 done).elim
  have lt : additive_valuation (u e) (bundle_of σ e) < additive_valuation (u e) (X e) := by
    by_contra! ge
    apply hno
    refine ⟨σ,fun i => ?_⟩
    by_cases ie : i = e
    · subst i
      intro j hj x hx
      exact (low j hj.symm x hx).le.trans ge
    exact done i ie
  have safe (b) (hb : b ≠ e) := done b hb e hb
  have small : light u e X (bundle_of σ e) := by
    intro x hx
    apply lt_of_le_of_lt _ lt
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun y _ _ => (hu e y).le)
  have out : a ∉ I := by
    intro h
    rw [fixI a h ha] at la
    exact lt_irrefl _ la
  refine ⟨σ,a,ha,fun i hi => ⟨done _ hi,(good i hi).1⟩,
    ⟨σ,e,Ne.symm ha,rfl,rfl,fun i _ hi => done i hi⟩,lt_min la le,strict,low,fixI,out,frozen,
    EfxRestricted.cap hp rot σ good low fixI _ (Subset.refl _) small safe,lt⟩
