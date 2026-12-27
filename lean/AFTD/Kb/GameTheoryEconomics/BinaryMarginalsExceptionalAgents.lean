import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.HasBinaryMarginals
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BinaryMarginalsEf1UnitSubsidies
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# binary_marginals_exceptional_agents

Topic: fair_division   Node: 5d75535239b7

Provenance: original. Related work: OP-4563. Adapt the zero-price rotation from partial_efx_envy_freeable_few_leftovers and the binary marginal argument from binary_marginals_ef1_unit_subsidies. The one-exception conclusion overlaps binary_marginals_one_arbitrary_ef1_unit_subsidies. Related to arXiv:2201.07419 Section 5 and arXiv:2610.14994 Section 5. Experiment 83370.

Let n be a positive number of agents and m a natural number of goods. Suppose valuations are monotone and nonnegative with zero value for the empty bundle. Let E be a nonempty subset of the agents and assume every agent outside E has all marginal values zero or one. Let D be any nonnegative upper bound on every marginal of every agent. There exist pairwise disjoint bundles, one per agent, leaving strictly fewer than |E| goods unassigned, and subsidies in [0,D] eliminating all envy among the bundle and subsidy pairs. For each nonempty bundle a single good can be removed so that every agent values the remainder no more than its own bundle, ignoring subsidies. If |E| = 1 these same bundles form a complete allocation that is both EF1 and envy-freeable.
-/

set_option maxHeartbeats 1800000
namespace ExceptionalMarket
open Finset
variable {n m : ℕ}
abbrev Profile (n m : ℕ) := Fin n → Finset (Fin m) → ℝ
abbrev Menu (n m : ℕ) := Fin n → Finset (Fin m)
structure Legal (v : Profile n m) (B : Menu n m) (u : Fin n → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  low : ∀ i, u i ≤ v i (B i)
  clears : ∀ i j, v i (B j) - u i ≤ v j (B j) - u j
  hide : ∀ j, (B j).Nonempty → ∃ g ∈ B j, ∀ i, v i ((B j).erase g) ≤ u i

variable {v : Profile n m} {B : Menu n m} {u : Fin n → ℝ}
lemma normalize (init : ∃ u, Legal v B u) :
    ∃ u, Legal v B u ∧ ∃ r : Fin n → ℕ, ∀ j, ¬ v j (B j) = u j →
      ∃ i, v i (B j) - u i = v j (B j) - u j ∧ r i < r j := by
  classical
  obtain ⟨w,h⟩ := init
  let C := fun i : Fin n => ({i} : Finset (Fin n))
  let f := fun (i : Fin n) (S : Finset (Fin n)) =>
    if S = ∅ then w i else ∑ j ∈ S, v i (B j)
  have e (i j) : f i (C j) = v i (B j) := by simp [f,C]
  have lower (i j) (g) (hg : g ∈ C j) : f i ((C j).erase g) = w i := by
    have eq : g = j := mem_singleton.mp hg
    simp [C,f,eq]
  have ok : Charity.OK f C w := by
    refine ⟨h.nn,fun i => (h.low i).trans (e i i).ge,?_,?_⟩
    · intro i j
      rw [e,e]
      linarith only [h.clears i j]
    exact fun i j g hg => (lower i j g hg).le
  obtain ⟨u,good,esc⟩ := Charity.bestNet f C ⟨w,ok⟩
  have inc (i) : w i ≤ u i :=
    (lower i i i (mem_singleton_self _)).ge.trans (good.2.2.2 i i i (mem_singleton_self _))
  refine ⟨u,⟨good.1,fun i => (good.2.1 i).trans (e i i).le,?_,?_⟩,?_⟩
  · intro i j
    have c := good.2.2.1 i j
    rw [e,e] at c
    linarith only [c]
  · intro j hj
    obtain ⟨g,hg,low⟩ := h.hide j hj
    exact ⟨g,hg,fun i => (low i).trans (inc i)⟩
  obtain ⟨r,down⟩ := Charity.rank (fun j => f j (C j) = u j)
    (fun j i => f i (C j) = u i + (f j (C j) - u j)) esc
  refine ⟨r,?_⟩
  intro j hj
  obtain ⟨i,eq,lt⟩ := down j (by rw [e]; exact hj)
  rw [e,e] at eq
  exact ⟨i,by linarith only [eq],lt⟩

def Offer (v : Profile n m) (B : Menu n m) (u : Fin n → ℝ)
    (j : Fin n) (g : Fin m) (i : Fin n) :=
  u i ≤ v i (insert g (B j)) ∧
  (∀ k, v k (insert g (B j)) - u k ≤ v i (insert g (B j)) - u i) ∧
  (v i (B j) ≠ u i → u i < v i (insert g (B j)))

lemma offer (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (j) (hj : v j (B j) = u j) (g : Fin m) : ∃ i, Offer v B u j g i := by
  classical
  have a := hj.ge.trans ((hv j).2.2 _ _ (subset_insert g (B j)))
  obtain ⟨b,_,best⟩ := exists_max_image univ (fun i => v i (insert g (B j)) - u i)
    ⟨j,mem_univ _⟩
  by_cases lt : u b < v b (insert g (B j))
  · exact ⟨b,lt.le,fun i => best i (mem_univ _),fun _ => lt⟩
  exact ⟨j,a,fun i => (best i (mem_univ _)).trans
    ((sub_nonpos.mpr (not_lt.mp lt)).trans (sub_nonneg.mpr a)),fun h => (h hj).elim⟩

def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z
lemma Whole.sub {x y : ℝ} (a : Whole x) (b : Whole y) : Whole (x-y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i-j,by simp⟩
lemma introw {w : Finset (Fin m) → ℝ} (hz : w ∅ = 0) (h : has_binary_marginals w)
    (S) : Whole (w S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [hz]⟩
  | @insert g S hg ih =>
    obtain ⟨z,e⟩ := ih
    rcases h S g hg with f|f
    · exact ⟨z,f.trans e⟩
    exact ⟨z+1,by simp [f,e]⟩

lemma old_tight (ok : Legal v B u) {i j} {g}
    (hj : v j (B j) = u j) (hg : g ∉ B j)
    (off : Offer v B u j g i) (bi : has_binary_marginals (v i))
    (h0 : v i ∅ = 0) (ui : Whole (u i)) : v i (B j) = u i := by
  by_contra bad
  have strict := off.2.2 bad
  have lt : v i (B j) < u i :=
    lt_of_le_of_ne (by linarith only [ok.clears i j,hj]) bad
  obtain ⟨a,ha⟩ := introw h0 bi (B j)
  obtain ⟨b,hb⟩ := ui
  have less : a < b := by rw [ha,hb] at lt; exact_mod_cast lt
  have gap : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
  rcases bi (B j) g hg with e|e <;> linarith only [strict,e,gap,ha,hb]

lemma labels (h : Fin n → Fin n) :
    ∃ L : Fin n → Finset (Fin n), (∀ j, L (h j) = L j) ∧ ∀ j, h j = j → L j = {j} := by
  classical
  let L := fun i => univ.filter fun j => h j = j ∧ ∃ k : ℕ, h^[k] i = j
  refine ⟨L,?_,?_⟩
  · intro i
    ext j
    simp only [L,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨fix,k,e⟩
      exact ⟨fix,k+1,(Function.iterate_succ_apply _ _ _).trans e⟩
    rintro ⟨fix,k,e⟩
    refine ⟨fix,k,?_⟩
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',e,fix]
  · intro i eq
    ext j
    simp only [L,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨_,k,e⟩
      exact e.symm.trans (Function.iterate_fixed eq k)
    rintro rfl
    exact ⟨eq,0,rfl⟩

lemma trace_labels (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    {E : Finset (Fin n)} (regular : ∀ i, i ∉ E → has_binary_marginals (v i))
    (h : Fin n → Fin n) (r : Fin n → ℕ)
    (down : ∀ j, ¬ v j (B j) = u j →
      v (h j) (B j) - u (h j) = v j (B j) - u j ∧ r (h j) < r j)
    {L : Fin n → Finset (Fin n)} (lh : ∀ j, L (h j) = L j)
    (i) (outside : L i ∉ E.image L) : Whole (u i) := by
  suffices ∀ t : ℕ, ∀ k, r k ≤ t → L k ∉ E.image L → Whole (u k) from this _ i le_rfl outside
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro k bound miss
    have wk := introw (hv k).1 (regular k (fun he => miss (mem_image_of_mem L he))) (B k)
    by_cases e : v k (B k) = u k
    · rw [← e]; exact wk
    obtain ⟨eq,d⟩ := down k e
    have nxt : L (h k) ∉ E.image L := by rw [lh]; exact miss
    have ue := ih _ (d.trans_le bound) (h k) le_rfl nxt
    have we := introw (hv (h k)).1 (regular _ (fun he => nxt (mem_image_of_mem L he))) (B k)
    have w := wk.sub (we.sub ue)
    rwa [eq,sub_sub_cancel] at w

lemma cut (π : Equiv.Perm (Fin n)) (P : Fin n → Prop)
    (next : ∀ j, P j → P (π j)) (j) (e : P (π j)) : P j := by
  classical
  let S := univ.filter P
  have sub : S.image π ⊆ S := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_filter.mpr ⟨mem_univ _,next i (mem_filter.mp hi).2⟩
  have eq : S.image π = S := eq_of_subset_of_card_le sub
    (card_image_of_injective S π.injective).ge
  have mem : π j ∈ S.image π := by rw [eq]; exact mem_filter.mpr ⟨mem_univ _,e⟩
  obtain ⟨i,hi,ee⟩ := mem_image.mp mem
  exact π.injective ee ▸ (mem_filter.mp hi).2

lemma rotation (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    {E : Finset (Fin n)} (ne : E.Nonempty)
    (regular : ∀ i, i ∉ E → has_binary_marginals (v i))
    (ok : Legal v B u) (r : Fin n → ℕ)
    (down : ∀ j, ¬ v j (B j) = u j →
      ∃ i, v i (B j) - u i = v j (B j) - u j ∧ r i < r j)
    (enough : E.card ≤ (Charity.pool B).card) :
    ∃ (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (g : Fin n → Fin m), S.Nonempty ∧
      (∀ j ∈ S, g j ∈ Charity.pool B ∧ v j (B j) = u j ∧ Offer v B u j (g j) (π j)) ∧
      (∀ j ∈ S, ∀ k ∈ S, g j = g k → j = k) ∧
      ∀ j, j ∉ S → v (π j) (B j) - u (π j) = v j (B j) - u j := by
  classical
  let P := Charity.pool B
  obtain ⟨a,ha⟩ := card_pos.mp ((card_pos.mpr ne).trans_le enough)
  let Z := fun j => v j (B j) = u j
  let T := fun j => ∃ g ∈ P, ∃ i, Offer v B u j g i ∧ v i (B j) = u i
  let F := fun j => Z j ∧ ¬ T j
  have pick (j) : ∃ (i : Fin n) (g : Fin m),
      (F j → i = j) ∧
      (¬ Z j → v i (B j) - u i = v j (B j) - u j ∧ r i < r j) ∧
      (Z j → T j → g ∈ P ∧ Offer v B u j g i ∧ v i (B j) = u i) := by
    by_cases z : Z j
    · by_cases t : T j
      · obtain ⟨g,hg,i,o,e⟩ := t
        exact ⟨i,g,fun f => (f.2 ⟨g,hg,i,o,e⟩).elim,fun l => (l z).elim,fun _ _ => ⟨hg,o,e⟩⟩
      exact ⟨j,a,fun _ => rfl,fun l => (l z).elim,fun _ l => (t l).elim⟩
    obtain ⟨i,e,l⟩ := down j z
    exact ⟨i,a,fun f => (z f.1).elim,fun _ => ⟨e,l⟩,fun t => (z t).elim⟩
  choose h init fixed desc valid using pick
  obtain ⟨L,lh,lfix⟩ := labels h
  let R := E.image L
  have size : Fintype.card R ≤ Fintype.card P := by
    simpa using (show R.card ≤ P.card from card_image_le.trans enough)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let d := fun j => if l : L j ∈ R then (e ⟨L j,l⟩).val else a
  have dp (j) : d j ∈ P := by unfold d; split; exact (e _).property; exact ha
  have forced (j) : ∃ i, (F j → Offer v B u j (d j) i ∧ L i ∈ R) ∧ (¬ F j → i = h j) := by
    by_cases fj : F j
    · obtain ⟨i,o⟩ := offer hv j fj.1 (d j)
      refine ⟨i,fun _ => ⟨o,?_⟩,fun no => (no fj).elim⟩
      by_contra miss
      have bi := regular i (fun hi => miss (mem_image_of_mem L hi))
      have ui := trace_labels hv regular h r desc lh i miss
      have free := disjoint_left.mp (Charity.apart_pool B j) (dp j)
      exact fj.2 ⟨d j,dp j,i,o,old_tight ok fj.1 free o bi (hv i).1 ui⟩
    exact ⟨h j,fun t => (fj t).elim,fun _ => rfl⟩
  choose f special same using forced
  have decrease (j) (z : ¬ Z j) : r (f j) < r j := by
    rw [same j (fun t => z t.1)]; exact (desc j z).2
  obtain ⟨s,π,⟨b,bs,bz⟩,hit,miss⟩ := Charity.rotate hn Z r f decrease
  have flow (j) (l : L j ∈ R) : L (π j) ∈ R := by
    by_cases js : j ∈ s
    · rw [hit j js]
      by_cases fj : F j
      · exact (special j fj).2
      rwa [same j fj,lh]
    rwa [miss j js]
  have attrib (j) (js : j ∈ s) (fj : F j) : L j ∈ R := by
    apply cut π (fun k => L k ∈ R) flow
    rw [hit j js]; exact (special j fj).2
  have unchanged (j) (no : ¬(j ∈ s ∧ F j)) :
      v (π j) (B j) - u (π j) = v j (B j) - u j := by
    by_cases js : j ∈ s
    · have nf : ¬ F j := fun hi => no ⟨js,hi⟩
      rw [hit j js,same j nf]
      by_cases z : Z j
      · have t : T j := by by_contra l; exact nf ⟨z,l⟩
        rw [(valid j z t).2.2,show v j (B j) = u j from z,sub_self,sub_self]
      exact (desc j z).1
    rw [miss j js]
  by_cases some : (s.filter F).Nonempty
  · refine ⟨π,s.filter F,d,some,?_,?_,fun j nj => unchanged j (fun h => nj (mem_filter.mpr h))⟩
    · intro j hj
      obtain ⟨js,fj⟩ := mem_filter.mp hj
      rw [hit j js]
      exact ⟨dp j,fj.1,(special j fj).1⟩
    intro j hj k hk eq
    obtain ⟨js,fj⟩ := mem_filter.mp hj
    obtain ⟨ks,fk⟩ := mem_filter.mp hk
    have jR := attrib j js fj
    have kR := attrib k ks fk
    simp only [d,dif_pos jR,dif_pos kR] at eq
    have el : L j = L k := congrArg Subtype.val (e.injective (Subtype.ext eq))
    rw [lfix j (fixed j fj),lfix k (fixed k fk)] at el
    exact singleton_inj.mp el
  have none (j) : ¬(j ∈ s ∧ F j) := fun y => some ⟨j,mem_filter.mpr y⟩
  have tb : T b := by by_contra l; exact none b ⟨bs,bz,l⟩
  refine ⟨π,{b},init,singleton_nonempty _,?_,?_,fun j _ => unchanged j (none j)⟩
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    rw [hit _ bs,same _ (fun f => none _ ⟨bs,f⟩)]
    exact ⟨(valid _ bz tb).1,bz,(valid _ bz tb).2.1⟩
  · intro j hj k hk _
    exact (mem_singleton.mp hj).trans (mem_singleton.mp hk).symm

lemma attain (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    {E : Finset (Fin n)} (ne : E.Nonempty)
    (regular : ∀ i, i ∉ E → has_binary_marginals (v i)) :
    ∃ B : Menu n m, Charity.Apart B ∧ (Charity.pool B).card < E.card ∧ ∃ u, Legal v B u := by
  classical
  let F := univ.filter fun D : Menu n m => Charity.Apart D ∧ ∃ u, Legal v D u
  have empty : (fun _ => ∅) ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,fun _ _ _ => by simp,fun _ => 0,fun _ => le_rfl,
      fun i => (hv i).1.ge,fun i j => ?_,fun j => ?_⟩
    · simp [(hv i).1,(hv j).1]
    · simp
  obtain ⟨B,hB,minB⟩ := exists_min_image F (fun B => (Charity.pool B).card) ⟨_,empty⟩
  obtain ⟨apart,legal⟩ := (mem_filter.mp hB).2
  refine ⟨B,apart,?_,legal⟩
  by_contra! many
  obtain ⟨u,ok,r,down⟩ := normalize legal
  obtain ⟨π,S,g,active,win,inj,same⟩ := rotation hn hv ne regular ok r down many
  let D := fun j => if j ∈ S then insert (g j) (B j) else B j
  let C := fun i => D (π.symm i)
  have cp (j) : C (π j) = D j := by simp [C]
  have plus (j) (js : j ∈ S) : C (π j) = insert (g j) (B j) := by simp [cp,D,js]
  have rest (j) (js : j ∉ S) : C (π j) = B j := by simp [cp,D,js]
  have free (j) (js : j ∈ S) (k) : g j ∉ B k :=
    disjoint_left.mp (Charity.apart_pool B k) (win j js).1
  have test (j x) : x ∈ C (π j) ↔ (x = g j ∧ j ∈ S) ∨ x ∈ B j := by
    by_cases js : j ∈ S <;> simp [cp,D,js]
  have dc : Charity.Apart C := by
    intro i j ij
    obtain ⟨a,rfl⟩ := π.surjective i
    obtain ⟨b,rfl⟩ := π.surjective j
    have ab : a ≠ b := fun eq => ij (congrArg π eq)
    refine disjoint_left.mpr ?_
    intro x hx hy
    rcases (test a x).mp hx with ⟨eq,as'⟩|ha
    · rcases (test b x).mp hy with ⟨e,bs⟩|hb
      · exact ab (inj a as' b bs (eq.symm.trans e))
      exact free a as' b (eq ▸ hb)
    rcases (test b x).mp hy with ⟨eq,bs⟩|hb
    · exact free b bs a (eq ▸ ha)
    exact disjoint_left.mp (apart a b ab) ha hb
  have good : Legal v C u := by
    refine ⟨ok.nn,?_,?_,?_⟩
    · intro k
      obtain ⟨j,rfl⟩ := π.surjective k
      by_cases js : j ∈ S
      · rw [plus j js]; exact (win j js).2.2.1
      rw [rest j js]
      exact sub_nonneg.mp ((sub_nonneg.mpr (ok.low j)).trans (same j js).ge)
    · intro i k
      obtain ⟨j,rfl⟩ := π.surjective k
      by_cases js : j ∈ S
      · rw [plus j js]; exact (win j js).2.2.2.1 i
      rw [rest j js,same j js]
      exact ok.clears i j
    · intro k
      obtain ⟨j,rfl⟩ := π.surjective k
      by_cases js : j ∈ S
      · rw [plus j js]
        intro _
        refine ⟨g j,mem_insert_self _ _,fun i => ?_⟩
        rw [erase_insert (free j js j)]
        linarith only [ok.clears i j,(win j js).2.1]
      rw [rest j js]
      exact ok.hide j
  have strict : Charity.pool C ⊂ Charity.pool B := by
    constructor
    · intro x hx
      refine mem_compl.mpr ?_
      intro a
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp a
      exact disjoint_left.mp (Charity.apart_pool C (π i)) hx ((test i _).mpr (Or.inr hi))
    intro back
    obtain ⟨j,js⟩ := active
    exact disjoint_left.mp (Charity.apart_pool C (π j)) (back (win j js).1)
      ((test j _).mpr (.inl ⟨rfl,js⟩))
  exact (card_lt_card strict).not_ge (minB C (mem_filter.mpr ⟨mem_univ _,dc,u,good⟩))

end ExceptionalMarket

open ExceptionalMarket Finset

theorem binary_marginals_exceptional_agents {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (E : Finset (Fin n)) (ne : E.Nonempty)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (regular : ∀ i, i ∉ E → has_binary_marginals (v i))
    (D : ℝ) (dn : 0 ≤ D)
    (cap : ∀ i S g, g ∉ S → v i (insert g S) ≤ v i S + D) :
    ∃ (B : Fin n → Finset (Fin m)) (p : Fin n → ℝ),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ((univ.biUnion B)ᶜ).card < E.card ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ D) ∧
      (∀ i j, v i (B j) + p j ≤ v i (B i) + p i) ∧
      (∀ j, (B j).Nonempty → ∃ g ∈ B j, ∀ i, v i ((B j).erase g) ≤ v i (B i)) ∧
      (E.card = 1 → ∃ A : Fin m → Fin n, (∀ i, allocation_bundle A i = B i) ∧
        allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A) := by
  classical
  obtain ⟨B,d,few,u,ok⟩ := ExceptionalMarket.attain hn hv ne regular
  let p := fun i => D - (v i (B i) - u i)
  have bound (j) : 0 ≤ p j ∧ p j ≤ D := by
    unfold p
    refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (sub_nonneg.mpr (ok.low j))⟩
    rcases (B j).eq_empty_or_nonempty with e|b
    · rw [e,(hv j).1]; linarith only [ok.nn j,dn]
    obtain ⟨g,hg,h⟩ := ok.hide j b
    have lim := cap j ((B j).erase g) g (notMem_erase _ _)
    rw [insert_erase hg] at lim
    linarith only [lim,h j]
  have paid (i j) : v i (B j) + p j ≤ v i (B i) + p i := by
    unfold p
    linarith only [ok.clears i j]
  have hide (j) (b : (B j).Nonempty) : ∃ g ∈ B j, ∀ i, v i ((B j).erase g) ≤ v i (B i) := by
    obtain ⟨g,hg,h⟩ := ok.hide j b
    exact ⟨g,hg,fun i => (h i).trans (ok.low i)⟩
  refine ⟨B,p,d,few,bound,paid,hide,?_⟩
  intro one
  have all (x : Fin m) : ∃ i, x ∈ B i := by
    have h : x ∉ Charity.pool B := fun h =>
      (not_lt.mpr (show E.card ≤ (Charity.pool B).card by
        rw [one]; exact card_pos.mpr ⟨x,h⟩)) few
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (not_not.mp (fun a => h (mem_compl.mpr a)))
    exact ⟨i,hi⟩
  choose A hA using all
  have fiber (i) : allocation_bundle A i = B i := by
    ext x
    constructor
    · intro h; exact (mem_filter.mp h).2 ▸ hA x
    intro hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra ne
    exact disjoint_left.mp (d _ _ ne) (hA x) hx
  refine ⟨A,fiber,?_,p,fun i => (bound i).1,?_⟩
  · intro i j
    rw [fiber,fiber]
    rcases (B j).eq_empty_or_nonempty with e|b
    · left; rw [e]; exact (hv i).2.2 _ _ (empty_subset _)
    obtain ⟨g,hg,h⟩ := hide j b
    exact Or.inr ⟨g,hg,h i⟩
  · intro i j
    rw [fiber,fiber]; exact paid i j
