import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailureForcesRegularGain
import AFTD.Kb.GameTheoryEconomics.EfxFailureForcesOutsideObjection
import AFTD.Kb.GameTheoryEconomics.EfxTwoHelperReserveCut
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentClosedVacancy
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated

/-!
# efx_failure_forces_marked_crossings

Topic: fair_division   Node: feed934544c7

Provenance: original. Related work: OP-7, IN-3824. Largest-deletion cycles at fixed omission, extending the payment comparisons of efx_failure_forces_free_pair_cycle. See state/campaigns/efx_additive_exists_of_five_le/marked.md and experiments 98805, 98817, 98831. Compare the joint vacancies of arXiv:2612.45371 and the exchange cycles of arXiv:2102.10654.

Suppose positive additive item values for n agents and m goods have distinct subset sums within each row, and no complete EFX assignment exists. Fix an omitted agent e. Write B for the bundles in a complete assignment. A row accepts a bundle if it covers all single deletions from every bundle, including its own. There is a finite nonempty family F of assignments with the following properties. Everyone except e accepts her seat, someone strictly prefers the vacancy B(e) to her own seat and no permutation seats everyone acceptably. There is a nonempty cycle C of agents other than e, with successor permutation π fixing all agents off C. For each i on C some deletion from B(π(i)) attains her largest deletion and i rejects the seats of all agents who accept the vacancy. For every such cycle, choose any a strictly preferring B(e), any h on the cycle, and any good x of B(π(h)) whose deletion attains the largest deletion for h. Put z equal to the smaller of a's value of the vacancy and a's own payment plus a's value of x. Some assignment in F gives a at least z, h at least her value of B(π(h)) minus her value of x, and each remaining agent i other than e at least her value of B(π(i)). For each real l from a's initial payment inclusive to z exclusive, there is also an assignment in F with a on such a cycle. There a earns more than l, values every deletion at most l and values both the vacancy and every seat of an agent strictly preferring the vacancy below l.
-/

set_option maxHeartbeats 650000
namespace EfxMarked
open Finset EfxTwin EfxReserveCut EfxVacancyMark
variable {m n : ℕ}
abbrev State (n m : ℕ) := Fin m → Fin n
abbrev pay (u : Fin n → Fin m → ℝ) (σ : State n m) (i) := Row u i (X σ i)
def Likes (u : Fin n → Fin m → ℝ) (e : Fin n) (σ : State n m) (i) :=
  pay u σ i < Row u i (X σ e)
def Live (u : Fin n → Fin m → ℝ) (e : Fin n) (σ : State n m) :=
  Miss u σ e ∧ ∃ i, Likes u e σ i
def Cycle (u : Fin n → Fin m → ℝ) (e : Fin n) (σ : State n m)
    (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :=
  C.Nonempty ∧ e ∉ C ∧ (∀ i, i ∉ C → π i = i) ∧
  (∀ i ∈ C, π i ∈ C ∧ Peak u σ i (π i) ∧
    ∀ j, Good u σ j (X σ e) → ¬ Good u σ i (X σ j)) ∧
  ∀ L : Finset (Fin n), L.Nonempty → L ⊆ C → (∀ i ∈ L, π i ∈ L) → L = C
variable {u : Fin n → Fin m → ℝ} {σ : State n m} {e a h : Fin n}
  {C : Finset (Fin n)} {π : Equiv.Perm (Fin n)}

lemma trap (no : ¬ ∃ ρ, is_efx_goods u ρ) (s : Miss u σ e) :
    ∃ S : Finset (Fin n), e ∈ S ∧
      (∀ i ∈ S, ∀ j, Good u σ i (X σ j) → j ∈ S) ∧
      ∀ i ∈ S, ¬ Good u σ i (X σ e) := by
  classical
  by_contra bad
  have perf := finite_assignment_closed_vacancy
    (fun i j => Good u σ i (X σ j)) e s (by
      intro S he hs
      by_contra w
      refine bad ⟨S,he,?_,fun i hi hi' => w ⟨i,hi,hi'⟩⟩
      intro i hi j hj
      by_cases je : j = e
      · exact je.symm ▸ he
      exact hs i hi j je hj)
  obtain ⟨p,hp⟩ := perf
  apply no
  refine ⟨fun x => p.symm (σ x),?_⟩
  intro i j _
  rw [bundle_of_permute_agents,bundle_of_permute_agents]
  exact hp i (p j)

lemma cycle (hu : ∀ i x, 0 < u i x) (no : ¬ ∃ ρ, is_efx_goods u ρ)
    (s : Miss u σ e) : ∃ C π, Cycle u e σ C π := by
  classical
  obtain ⟨S,he,closed,refuse⟩ := trap no s
  let P (L : Finset (Fin n)) := L.Nonempty ∧ L ⊆ S ∧
    ∀ i ∈ L, ∃ j ∈ L, j ≠ e ∧ Peak u σ i j
  let F := S.powerset.filter P
  have hS : S ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),⟨e,he⟩,Subset.refl _,?_⟩
    intro i hi
    obtain ⟨j,je,w⟩ := best hu (refuse i hi)
    exact ⟨j,closed i hi j (peakGood hu w),je,w⟩
  obtain ⟨L,l,mini⟩ := F.exists_min_image Finset.card ⟨S,hS⟩
  obtain ⟨ne,sub,h⟩ := (mem_filter.mp l).2
  choose! f hf hf' hf'' using h
  have whole (A : Finset (Fin n)) (an : A.Nonempty) (al : A ⊆ L)
      (ac : ∀ i ∈ A, f i ∈ A) : A = L := by
    have aS := al.trans sub
    exact eq_of_subset_of_card_le al (mini A (mem_filter.mpr ⟨mem_powerset.mpr aS,
      an,aS,fun i hi => ⟨f i,ac i hi,hf' i (al hi),hf'' i (al hi)⟩⟩))
  have ls : L.image f ⊆ L := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hf i hi
  have onto := whole (L.image f) (ne.image _) ls (fun i hi => mem_image_of_mem _ (ls hi))
  let g (i : Fin n) := if i ∈ L then f i else i
  have gs : Function.Surjective g := by
    intro j
    by_cases hj : j ∈ L
    · obtain ⟨i,hi,w⟩ := mem_image.mp (show j ∈ L.image f from onto.symm ▸ hj)
      exact ⟨i,(if_pos hi).trans w⟩
    · exact ⟨j,if_neg hj⟩
  let p := Equiv.ofBijective g (Finite.surjective_iff_bijective.mp gs)
  have pe (i) (hi : i ∈ L) : p i = f i := if_pos hi
  refine ⟨L,p,ne,?_,fun i hi => if_neg hi,?_,?_⟩
  · intro el
    obtain ⟨i,hi,w⟩ := mem_image.mp (show e ∈ L.image f from onto.symm ▸ el)
    exact hf' i hi w
  · intro i hi
    rw [pe i hi]
    exact ⟨hf i hi,hf'' i hi,fun j hj hj' => refuse j (closed i (sub hi) j hj') hj⟩
  · exact fun A an al ac => whole A an al (fun i hi => (pe i (al hi)) ▸ ac i hi)

lemma likesGood (s : Miss u σ e) (w : Likes u e σ a) :
    a ≠ e ∧ Good u σ a (X σ e) := by
  have ne : a ≠ e := by rintro rfl; exact lt_irrefl _ w
  exact ⟨ne,fun j x hx => (s a ne j x hx).trans w.le⟩

lemma disjoint_cycle (s : Miss u σ e) (w : Likes u e σ a) (c : Cycle u e σ C π) :
    a ∉ C := by
  obtain ⟨ae,g⟩ := likesGood s w
  exact fun ha => (c.2.2.2.1 a ha).2.2 a g (s a ae)

lemma order (inj : ∀ i, Function.Injective (Row u i)) (s : Miss u σ e)
    (ae : a ≠ e) (can : Good u σ a (X σ e))
    (pos : 0 < pay u σ a) :
    ∃ ρ, Live u e ρ ∧ pay u ρ a = min (pay u σ a) (Row u a (X σ e)) ∧
      ∀ i, i ≠ e → i ≠ a → X ρ i = X σ i := by
  have diff : pay u σ a ≠ Row u a (X σ e) := by
    intro eq
    have z : X σ a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact disjoint_left.mp (sep σ ae) hx (inj a eq ▸ hx)
    unfold pay at pos
    rw [z] at pos
    simp [Row,EfxTwin.V,additive_valuation] at pos
  rcases diff.lt_or_gt with lt|lt
  · exact ⟨σ,⟨s,a,lt⟩,(min_eq_left lt.le).symm,fun _ _ _ => rfl⟩
  let p := Equiv.swap e a
  let ρ := fun x => p.symm (σ x)
  have be : X ρ e = X σ a := by simp only [X,ρ,bundle_of_permute_agents,p,Equiv.swap_apply_left]
  have ba : X ρ a = X σ e := by simp only [X,ρ,bundle_of_permute_agents,p,Equiv.swap_apply_right]
  have same (i) (ie : i ≠ e) (ia : i ≠ a) : X ρ i = X σ i := by
    simp only [X,ρ,p,bundle_of_permute_agents,Equiv.swap_apply_of_ne_of_ne ie ia]
  refine ⟨ρ,⟨?_,a,?_⟩,?_,same⟩
  · intro i ie j
    have t : X ρ j = X σ (p j) := bundle_of_permute_agents σ p j
    rw [t]
    by_cases ia : i = a
    · subst i; rw [ba]; exact can _
    rw [same i ie ia]; exact s i ie _
  · unfold Likes pay
    rw [ba,be]; exact lt
  · unfold pay
    rw [ba,min_eq_right lt.le]

lemma init (hu : ∀ i x, 0 < u i x) (inj : ∀ i, Function.Injective (Row u i))
    (no : ¬ ∃ ρ, is_efx_goods u ρ) (e : Fin n) : ∃ σ, Live u e σ := by
  obtain ⟨T,a,ae,seats,_,hi,pass⟩ := efx_failed_completion_free_pair u hu (fun _ => ∅)
    (by intro i j _; simp) (by simp) (fun ⟨σ,h,_⟩ => no ⟨σ,h⟩) e
  have s : Miss u T e := by
    intro i ie j
    by_cases ij : i = j
    · subst j; exact pass_le (hu i) le_rfl
    exact (seats i ie).1 j ij
  have can : Good u T a (X T e) := by
    intro j
    by_cases je : j = e
    · subst j; exact pass_le (hu a) le_rfl
    exact fun x hx => (pass j je x hx).le
  have pos : 0 < pay u T a := by
    simpa [additive_valuation,pay,Row,EfxTwin.V,X] using (lt_min_iff.mp hi).1
  obtain ⟨ρ,l,_⟩ := order inj s ae can pos
  exact ⟨ρ,l⟩

lemma nonneg (hu : ∀ i x, 0 < u i x) (i) (B : Bag m) : 0 ≤ Row u i B :=
  sum_nonneg (fun x _ => (hu i x).le)

lemma fill (hu : ∀ i x, 0 < u i x) (inj : ∀ i, Function.Injective (Row u i))
    (g : EfxFlow.good u e (X σ) σ) (ae : a ≠ e) (pos : 0 < pay u σ a)
    (can : ∀ j, j ≠ e → Pass (u a) (X σ e) (X σ j)) :
    ∃ ρ, Live u e ρ ∧ min (pay u σ a) (Row u a (X σ e)) ≤ pay u ρ a ∧
      ∀ i, i ≠ e → i ≠ a → pay u σ i ≤ pay u ρ i := by
  by_cases ok : Miss u σ e
  · have h : Good u σ a (X σ e) := by
      intro j
      by_cases je : j = e
      · subst j; exact pass_le (hu a) le_rfl
      exact can j je
    obtain ⟨ρ,l,ha,stay⟩ := order inj ok ae h pos
    refine ⟨ρ,l,ha.ge,fun i ie ia => ?_⟩
    unfold pay; rw [stay i ie ia]
  obtain ⟨T,mT,gT,b,be,bhi,bei,alt⟩ := EfxReserveGain.settle hu e _ _ g ok
  have accept : Good u T b (X T e) := by
    intro j
    by_cases je : j = e
    · subst j; exact pass_le (hu b) le_rfl
    exact fun x hx => (alt j je x hx).le
  obtain ⟨ρ,l,hb,stay⟩ := order inj mT be accept ((nonneg hu b _).trans_lt bhi)
  have inc (i) (ie : i ≠ e) : pay u σ i ≤ pay u ρ i := by
    by_cases ib : i = b
    · subst i; rw [hb]; exact le_min bhi.le bei.le
    unfold pay
    rw [stay i ie ib]; exact (gT i ie).1
  exact ⟨ρ,l,(min_le_left _ _).trans (inc a ae),fun i ie _ => inc i ie⟩

def Bid (u : Fin n → Fin m → ℝ) (e : Fin n) (σ : State n m)
    (a h : Fin n) (π : Equiv.Perm (Fin n)) (x : Fin m) (ρ : State n m) :=
  min (Row u a (X σ e)) (pay u σ a + u a x) ≤ pay u ρ a ∧
  Row u h (X σ (π h)) - u h x ≤ pay u ρ h ∧
  ∀ i, i ≠ e → i ≠ a → i ≠ h → Row u i (X σ (π i)) ≤ pay u ρ i

lemma advance (hu : ∀ i x, 0 < u i x) (inj : ∀ i, Function.Injective (Row u i))
    (s : Miss u σ e) (c : Cycle u e σ C π) (w : Likes u e σ a)
    (hc : h ∈ C) {x} (hx : x ∈ X σ (π h)) (big : Good u σ h ((X σ (π h)).erase x)) :
    ∃ ρ, Live u e ρ ∧ Bid u e σ a h π x ρ := by
  have ae := (likesGood s w).1
  have ac := disjoint_cycle s w c
  have he : h ≠ e := fun z => c.2.1 (z ▸ hc)
  have ha : h ≠ a := fun z => ac (z ▸ hc)
  have fixed := c.2.2.1
  let p := (Equiv.swap e a).trans π
  let τ := fun x => p.symm (σ x)
  have t (i) : X τ i = X σ (p i) := bundle_of_permute_agents σ p i
  have te : X τ e = X σ a := by rw [t]; simp [p,fixed a ac]
  have ta : X τ a = X σ e := by rw [t]; simp [p,fixed e c.2.1]
  have other (i) (ie : i ≠ e) (ia : i ≠ a) : X τ i = X σ (π i) := by
    rw [t]; simp [p,Equiv.swap_apply_of_ne_of_ne ie ia]
  have ht : x ∈ X τ h := by rw [other h he ha]; exact hx
  have fresh := disjoint_left.mp (sep τ he) ht
  obtain ⟨ν,ne,nh,ni⟩ := recut he.symm (Split.move ⟨sep τ he.symm,rfl⟩ ht)
  have nv : X ν e = insert x (X σ a) := by rw [ne,te]
  have na : X ν a = X σ e := by rw [ni a ae ha.symm,ta]
  have hh : X ν h = (X σ (π h)).erase x := by rw [nh,other h he ha]
  have nn (i) (ie : i ≠ e) (ia : i ≠ a) (ih : i ≠ h) : X ν i = X σ (π i) := by
    rw [ni i ie ih,other i ie ia]
  have subs (j) (je : j ≠ e) : X ν j ⊆ X σ (p j) := by
    rw [← t]
    by_cases jh : j = h
    · subst j; rw [nh]; exact erase_subset _ _
    rw [ni j je jh]
  have paid (i) (ie : i ≠ e) : Good u σ i (X ν i) := by
    by_cases ia : i = a
    · subst i; rw [na]; exact (likesGood s w).2
    by_cases ih : i = h
    · subst i; rw [hh]; exact big
    rw [nn i ie ia ih]
    by_cases ic : i ∈ C
    · exact peakGood hu (c.2.2.2.1 i ic).2.1
    rw [fixed i ic]; exact s i ie
  have g : EfxFlow.good u e (X ν) ν :=
    fun i ie => ⟨le_rfl, fun j je => pass_shrink (hu i) (paid i ie (p j)) (Subset.refl _) (subs j je)⟩
  have can (j) (je : j ≠ e) : Pass (u a) (X ν e) (X ν j) := by
    rw [nv]
    exact pass_shrink (hu a) (s a ae (p j)) (subset_insert _ _) (subs j je)
  have pos : 0 < pay u ν a := by
    unfold pay; rw [na]; exact (nonneg hu a _).trans_lt w
  obtain ⟨ρ,l,mn,r⟩ := fill hu inj g ae pos can
  have eq : Row u a (X ν e) = pay u σ a + u a x := by
    rw [nv]
    rw [te] at fresh
    exact (sum_insert fresh).trans (add_comm _ _)
  refine ⟨ρ,l,?_,?_,?_⟩
  · unfold pay at mn
    rw [na,eq] at mn
    exact mn
  · have b := r h he ha
    unfold pay at b
    rw [hh] at b
    exact (additive_valuation_erase_of_mem (u h) _ _ hx).ge.trans b
  · intro i ie ia ih
    have b := r i ie ia
    unfold pay at b
    rw [nn i ie ia ih] at b
    exact b

def Edge (u : Fin n → Fin m → ℝ) (e : Fin n) (σ ρ : State n m) :=
  Live u e ρ ∧ ∃ C π, Cycle u e σ C π ∧
    ∃ a, Likes u e σ a ∧ ∃ h ∈ C, ∃ x ∈ X σ (π h),
      Good u σ h ((X σ (π h)).erase x) ∧ Bid u e σ a h π x ρ

def Stable (u : Fin n → Fin m → ℝ) (e : Fin n) (F : Finset (State n m)) :=
  F.Nonempty ∧ (∀ σ ∈ F, Live u e σ) ∧ ∀ σ ∈ F, ∀ ρ, Edge u e σ ρ → ρ ∈ F

lemma sink (hu : ∀ i x, 0 < u i x) (inj : ∀ i, Function.Injective (Row u i))
    (no : ¬ ∃ ρ, is_efx_goods u ρ) (e : Fin n) :
    ∃ F, Stable u e F ∧ ∀ G, Stable u e G → F.card ≤ G.card := by
  classical
  let D := univ.filter (Stable u e)
  let A := univ.filter (Live u e)
  obtain ⟨σ,s⟩ := init hu inj no e
  have t : Stable u e A := ⟨⟨σ,mem_filter.mpr ⟨mem_univ _,s⟩⟩,
    fun _ h => (mem_filter.mp h).2,fun _ _ _ h => mem_filter.mpr ⟨mem_univ _,h.1⟩⟩
  obtain ⟨F,m,b⟩ := D.exists_min_image card ⟨A,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  exact ⟨F,(mem_filter.mp m).2,fun G g => b G (mem_filter.mpr ⟨mem_univ _,g⟩)⟩

variable {F : Finset (State n m)}
lemma crossing (cl : Stable u e F) (mn : ∀ G, Stable u e G → F.card ≤ G.card)
    {l : ℝ} {ρ : State n m} (s : σ ∈ F) (lo : pay u σ a ≤ l)
    (r : ρ ∈ F) (hi : l < pay u ρ a) :
    ∃ Y ∈ F, ∃ Z ∈ F, Edge u e Y Z ∧ l < pay u Y a ∧ pay u Z a ≤ l := by
  classical
  let G := F.filter fun T => l < pay u T a
  by_contra no
  have t : Stable u e G := by
    refine ⟨⟨ρ,mem_filter.mpr ⟨r,hi⟩⟩,fun _ h => cl.2.1 _ (mem_filter.mp h).1,?_⟩
    intro Y h Z yz
    obtain ⟨yf,hy⟩ := mem_filter.mp h
    have zf := cl.2.2 Y yf Z yz
    exact mem_filter.mpr ⟨zf,lt_of_not_ge (fun hz => no ⟨Y,yf,Z,zf,yz,hy,hz⟩)⟩
  have sub : G ⊂ F := ⟨filter_subset _ _,fun h => lo.not_gt (mem_filter.mp (h s)).2⟩
  exact (mn G t).not_gt (card_lt_card sub)

lemma gain (hu : ∀ i x, 0 < u i x) {x} {ρ : State n m}
    (w : Likes u e σ a) (b : Bid u e σ a h π x ρ) : pay u σ a < pay u ρ a :=
  (lt_min w (lt_add_of_pos_right _ (hu a x))).trans_le b.1

lemma loss (hu : ∀ i x, 0 < u i x) {Y Z : State n m} {l : ℝ}
    (ae : a ≠ e) (s : Live u e Y) (d : Edge u e Y Z) (hi : l < pay u Y a)
    (lo : pay u Z a ≤ l) :
    ∃ C π, Cycle u e Y C π ∧ a ∈ C ∧
      (∀ j x, x ∈ X Y j → Row u a ((X Y j).erase x) ≤ l) ∧
      (∀ b, Likes u e Y b → max (Row u a (X Y b)) (Row u a (X Y e)) < l) := by
  obtain ⟨_,L,p,c,b,w,k,hk,y,hy,mx,payB⟩ := d
  have ab : a ≠ b := by
    rintro rfl
    exact (lo.trans hi.le).not_gt (gain hu w payB)
  have nn (ak : a ≠ k) : Row u a (X Y (p a)) ≤ l :=
    (payB.2.2 a ae ab ak).trans lo
  have ac : a ∈ L := by
    by_contra bad
    have q := nn (fun t => bad (t.symm ▸ hk))
    rw [c.2.2.1 a bad] at q
    exact hi.not_ge q
  have au (j x) (hx : x ∈ X Y j) : Row u a ((X Y j).erase x) ≤ l := by
    by_cases ak : a = k
    · subst k
      refine (mx j x hx).trans (?_ : Row u a ((X Y (p a)).erase y) ≤ l)
      exact (additive_valuation_erase_of_mem (u a) _ y hy).le.trans
        (payB.2.1.trans lo)
    exact ((peakGood hu (c.2.2.2.1 a ac).2.1) j x hx).trans (nn ak)
  have low (j) (h : ¬ Good u Y a (X Y j)) : Row u a (X Y j) < l := by
    by_contra! ge
    exact h (fun i x hx => (au i x hx).trans ge)
  have re : ¬ Good u Y a (X Y e) :=
    fun t => (c.2.2.2.1 a ac).2.2 a t (s.1 a ae)
  exact ⟨L,p,c,ac,au,fun i iw => max_lt
    (low i ((c.2.2.2.1 a ac).2.2 i (likesGood s.1 iw).2)) (low e re)⟩

lemma no_perm (no : ¬ ∃ ρ, is_efx_goods u ρ) (σ : State n m) :
    ¬ ∃ π : Equiv.Perm (Fin n), ∀ i, Good u σ i (X σ (π i)) := by
  rintro ⟨p,hp⟩
  apply no
  refine ⟨fun x => p.symm (σ x),?_⟩
  intro i j _
  rw [bundle_of_permute_agents,bundle_of_permute_agents]
  exact hp i (p j)
end EfxMarked

open Finset EfxMarked EfxReserveCut EfxVacancyMark

theorem efx_failure_forces_marked_crossings {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 < u i x)
    (inj : ∀ i, Function.Injective (additive_valuation (u i)))
    (no : ¬ ∃ ρ, is_efx_goods u ρ) (e : Fin n) :
    let v := fun i => additive_valuation (u i)
    let ok := fun (σ : Fin m → Fin n) i A =>
      ∀ j x, x ∈ bundle_of σ j → v i ((bundle_of σ j).erase x) ≤ v i A
    let want := fun (σ : Fin m → Fin n) i => v i (bundle_of σ i) < v i (bundle_of σ e)
    let cycleOn := fun (σ : Fin m → Fin n) (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) =>
      let B := bundle_of σ
      C.Nonempty ∧ e ∉ C ∧ (∀ i, i ∉ C → π i = i) ∧
      (∀ i ∈ C, π i ∈ C ∧ (∃ x ∈ B (π i), ok σ i ((B (π i)).erase x)) ∧
        ∀ j, ok σ j (B e) → ¬ ok σ i (B j)) ∧
      ∀ L : Finset (Fin n), L.Nonempty → L ⊆ C → (∀ i ∈ L, π i ∈ L) → L = C
    ∃ F : Finset (Fin m → Fin n), F.Nonempty ∧ ∀ σ ∈ F,
      let B := bundle_of σ
      (∀ i, i ≠ e → ok σ i (B i)) ∧ (∃ i, want σ i) ∧
      (¬ ∃ p : Equiv.Perm (Fin n), ∀ i, ok σ i (B (p i))) ∧
      (∃ C π, cycleOn σ C π) ∧
      ∀ C π, cycleOn σ C π → ∀ a, want σ a → ∀ h ∈ C, ∀ x ∈ B (π h),
        ok σ h ((B (π h)).erase x) →
        let z := min (v a (B e)) (v a (B a) + u a x)
        (∃ ρ ∈ F, z ≤ v a (bundle_of ρ a) ∧
          v h (B (π h)) - u h x ≤ v h (bundle_of ρ h) ∧
          ∀ i, i ≠ e → i ≠ a → i ≠ h → v i (B (π i)) ≤ v i (bundle_of ρ i)) ∧
        ∀ l : ℝ, v a (B a) ≤ l → l < z →
          ∃ Y ∈ F, ∃ L p, cycleOn Y L p ∧ a ∈ L ∧
            l < v a (bundle_of Y a) ∧
            (∀ j y, y ∈ bundle_of Y j → v a ((bundle_of Y j).erase y) ≤ l) ∧
            ∀ b, want Y b → max (v a (bundle_of Y b)) (v a (bundle_of Y e)) < l := by
  obtain ⟨F,s,mn⟩ := EfxMarked.sink hu inj no e
  refine ⟨F,s.1,?_⟩
  intro σ sf
  have l := s.2.1 σ sf
  refine ⟨l.1,l.2,no_perm no σ,cycle hu no l.1,?_⟩
  intro C π c a w h hc x hx top
  obtain ⟨ρ,live,bid⟩ := EfxMarked.advance hu inj l.1 c w hc hx top
  have r := s.2.2 σ sf ρ ⟨live,C,π,c,a,w,h,hc,x,hx,top,bid⟩
  refine ⟨⟨ρ,r,bid⟩,?_⟩
  intro z lo hi
  obtain ⟨Y,y,Z,_,d,high,low⟩ := EfxMarked.crossing s mn (a := a) sf lo r (hi.trans_le bid.1)
  obtain ⟨L,p,cp,ac,au,bb⟩ := EfxMarked.loss hu (likesGood l.1 w).1 (s.2.1 Y y) d high low
  exact ⟨Y,y,L,p,cp,ac,high,au,bb⟩
