import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare
import AFTD.Kb.GameTheoryEconomics.SubmodularNoEf1EnvyFreeableAllPopulations
import AFTD.Kb.GameTheoryEconomics.ExistsSubmodularInstanceNoEf1EnvyFreeableAllocationWithBobwLottery
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# three_agent_four_goods_marginal_spread_threshold

Topic: fair_division   Node: 551ace3569da

Provenance: original. Related work: OP-4563. Quantitative analysis of the obstruction in arXiv:2610.14994 Theorem 5.1. Experiments 85012, 85268 and 85330. Uses the supporting payment argument of subsidy_iff_duplicate_welfare and the finite permutation check for the example from that paper.

Three agents with normalized monotone nonnegative real valuations on four goods admit a complete EF1 and envy-freeable allocation if at least one of the agents has at most three distinct singleton values. For three agents and four goods with normalized monotone nonnegative valuations that take integer values on singletons and pairs, either a complete EF1 and envy-freeable allocation exists or there are distinct agents j,k and distinct goods x,g for which adding g to the singleton x gains at least nine more for k than for j. The bound is sharp. Three agents on four goods can have monotone nonnegative, normalized, integer-valued submodular valuations and strictly positive marginal gains, with no allocation both EF1 and envy-freeable. For each fixed bundle and each absent good the gains from adding that good differ by at most nine between any two agents, and nine is attained.
-/

section
set_option maxHeartbeats 1800000

namespace NineSpread

/-- The common cardinality increments are 40, 30, 15 and 1.
Each vector lists the three values in agent order. -/
def val (i : Fin 3) (S : Finset (Fin 4)) : ℤ :=
  if 3 ∈ S then
    if 2 ∈ S then
      if 1 ∈ S then
        if 0 ∈ S then 86 else 85
      else if 0 ∈ S then 85 else (![70, 76, 70] : Fin 3 → ℤ) i
    else
      if 1 ∈ S then
        if 0 ∈ S then 85 else (![76, 70, 70] : Fin 3 → ℤ) i
      else if 0 ∈ S then (![70, 70, 76] : Fin 3 → ℤ) i else 41
  else
    if 2 ∈ S then
      if 1 ∈ S then
        if 0 ∈ S then 85 else (![70, 70, 71] : Fin 3 → ℤ) i
      else if 0 ∈ S then (![71, 70, 70] : Fin 3 → ℤ) i else (![45, 42, 40] : Fin 3 → ℤ) i
    else
      if 1 ∈ S then
        if 0 ∈ S then (![70, 71, 70] : Fin 3 → ℤ) i else (![42, 40, 45] : Fin 3 → ℤ) i
      else if 0 ∈ S then (![40, 45, 42] : Fin 3 → ℤ) i else 0

lemma mono : ∀ i (S T : Finset (Fin 4)), S ⊆ T → val i S ≤ val i T := by
  decide +kernel

lemma submod : ∀ i (S T : Finset (Fin 4)),
    val i (S ∪ T) + val i (S ∩ T) ≤ val i S + val i T := by
  decide +kernel

lemma positive : ∀ i (S : Finset (Fin 4)) g, g ∉ S →
    0 < val i (insert g S) - val i S := by
  decide +kernel

lemma spread : ∀ i j (S : Finset (Fin 4)) g, g ∉ S →
    |(val i (insert g S) - val i S) - (val j (insert g S) - val j S)| ≤ 9 := by
  decide +kernel

/-- Each EF1 allocation admits a strict welfare improvement by reassigning
its existing bundles. -/
lemma key : ∀ A : Fin 4 → Fin 3,
    ¬ (∀ i j, val i (allocation_bundle A j) ≤ val i (allocation_bundle A i) ∨
        ∃ g ∈ allocation_bundle A j, val i ((allocation_bundle A j).erase g) ≤
          val i (allocation_bundle A i)) ∨
    ∃ σ ∈ ef1_efable_cex_perms, ∑ i, val i (allocation_bundle A i) <
      ∑ i, val i (allocation_bundle A (σ i)) := by
  decide +kernel

end NineSpread

theorem marginal_spread_nine_no_ef1_subsidies :
    ∃ v : Fin 3 → Finset (Fin 4) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) ∧
      (∀ i S T, v i (S ∪ T) + v i (S ∩ T) ≤ v i S + v i T) ∧
      (∀ i S, ∃ z : ℤ, v i S = (z : ℝ)) ∧
      (∀ i S g, g ∉ S → 0 < v i (insert g S) - v i S) ∧
      (∀ i j S g, g ∉ S →
        |(v i (insert g S) - v i S) - (v j (insert g S) - v j S)| ≤ 9) ∧
      (∃ i j S g, g ∉ S ∧
        |(v i (insert g S) - v i S) - (v j (insert g S) - v j S)| = 9) ∧
      ∀ A, ¬ (allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A) := by
  refine ⟨fun i S => (NineSpread.val i S : ℝ), ?_, ?_,
    fun i S => ⟨NineSpread.val i S, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    have zero : NineSpread.val i ∅ = 0 := by revert i; decide
    refine ⟨by simp [zero], by simp [zero], ?_⟩
    intro S T h
    dsimp only
    exact_mod_cast NineSpread.mono i S T h
  · intro i S T
    dsimp only
    exact_mod_cast NineSpread.submod i S T
  · intro i S g hg
    dsimp only
    exact_mod_cast NineSpread.positive i S g hg
  · intro i j S g hg
    dsimp only
    exact_mod_cast NineSpread.spread i j S g hg
  · refine ⟨2, 1, {0}, 3, by decide, ?_⟩
    have e : |(NineSpread.val 2 (insert 3 {0}) - NineSpread.val 2 {0}) -
        (NineSpread.val 1 (insert 3 {0}) - NineSpread.val 1 {0})| = 9 := by decide
    dsimp only
    exact_mod_cast e
  · rintro A ⟨ef, free⟩
    rcases NineSpread.key A with h | ⟨σ, _, gain⟩
    · simp only [allocation_is_ef1, Int.cast_le] at ef
      exact h ef
    exact ef1_efable_cex_not_envy_freeable_of_perm _ A σ (by exact_mod_cast gain) free
end

section
open Finset
set_option maxHeartbeats 900000

namespace NineGap

abbrev Row := Fin 3
abbrev Good := Fin 4
abbrev Profile := Row → Finset Good → ℝ

def Win (v : Profile) : Prop :=
  ∃ A : Good → Row, allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A

def Tri (i j k : Row) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

variable {v : Profile} {x y : Good} {i j k : Row}

lemma Tri.full (d : Tri i j k) : ({i,j,k} : Finset Row) = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [Row,d.1,d.2.1,d.2.2]

lemma Tri.cases (d : Tri i j k) (a : Row) : a = i ∨ a = j ∨ a = k := by
  have h := mem_univ a
  rw [← d.full] at h
  simpa using h

lemma Tri.sum (d : Tri i j k) (u : Row → ℝ) : u i + u j + u k = ∑ a, u a := by
  rw [← d.full, sum_insert (by simp [d.1,d.2.1]), sum_insert (by simp [d.2.2]),
    sum_singleton, add_assoc]

lemma Tri.rot (d : Tri i j k) : Tri j k i := ⟨d.2.2,d.1.symm,d.2.1.symm⟩
lemma Tri.flip (d : Tri i j k) : Tri i k j := ⟨d.2.1,d.1,d.2.2.symm⟩

def pair (x y : Good) : Finset Good := ({x,y} : Finset Good)ᶜ

lemma inPair (a b c : Good) : a ∈ pair b c ↔ a ≠ b ∧ a ≠ c := by
  simp [pair,not_or]

lemma size (h : x ≠ y) : (pair x y).card = 2 := by
  simp [pair,card_compl,h,Good]

def Safe (v : Profile) (x y : Good) (a : Row) (s : Good) : Prop :=
  ∃ g ∈ pair x y, v a {g} ≤ v a {s}

lemma deleteOne (h : x ≠ y) {a : Row} {s : Good} (hs : Safe v x y a s) :
    ∃ g ∈ pair x y, v a ((pair x y).erase g) ≤ v a {s} := by
  obtain ⟨p,q,pq,hp⟩ := card_eq_two.mp (size h)
  obtain ⟨g,hg,le⟩ := hs
  rw [hp] at hg ⊢
  rcases mem_insert.mp hg with e|e
  · subst g
    exact ⟨q,by simp,by rw [erase_insert_of_ne pq]; simpa using le⟩
  · have e' := mem_singleton.mp e
    subst g
    exact ⟨p,by simp,by rw [erase_insert (by simp [pq])]; exact le⟩

-- A row attaining its utility bound at the assigned bundle demands it.
lemma supported (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (h : x ≠ y) (d : Tri i j k) (sx : Safe v x y i x) (sy : Safe v x y j y)
    (p q t : ℝ) (u : Row → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (up : ∀ a, v a {x} + p ≤ u a) (uq : ∀ a, v a {y} + q ≤ u a)
    (ut : ∀ a, v a (pair x y) + t ≤ u a)
    (ep : v i {x} + p = u i) (eq : v j {y} + q = u j)
    (et : v k (pair x y) + t = u k) : Win v := by
  let A (g : Good) := if g = x then i else if g = y then j else k
  have ax : allocation_bundle A i = {x} := by
    ext g
    by_cases a : g = x <;> by_cases b : g = y <;>
      simp [allocation_bundle,A,a,b,d.1.symm,d.2.1.symm,h,h.symm]
  have ay : allocation_bundle A j = {y} := by
    ext g
    by_cases a : g = x <;> by_cases b : g = y <;>
      simp [allocation_bundle,A,a,b,d.1,d.2.2.symm,h,h.symm]
  have ak : allocation_bundle A k = pair x y := by
    ext g
    rw [inPair]
    by_cases a : g = x <;> by_cases b : g = y <;>
      simp [allocation_bundle,A,a,b,d.2.1,d.2.2,h,h.symm]
  refine ⟨A,?_,?_⟩
  · intro a b
    have base := (hv a).2.2 ∅ (allocation_bundle A a) (empty_subset _)
    rcases d.cases b with eb|eb|eb
    · rw [eb,ax]
      exact Or.inr ⟨x,mem_singleton_self _,by simpa using base⟩
    · rw [eb,ay]
      exact Or.inr ⟨y,mem_singleton_self _,by simpa using base⟩
    · rw [eb,ak]
      rcases d.cases a with e|e|e
      · rw [e,ax]
        exact Or.inr (deleteOne h sx)
      · rw [e,ay]
        exact Or.inr (deleteOne h sy)
      · rw [e,ak]
        exact Or.inl le_rfl
  · let s (a : Row) := if a = i then p else if a = j then q else t
    have si : s i = p := by simp [s]
    have sj : s j = q := by simp [s,d.1.symm]
    have sk : s k = t := by simp [s,d.2.1.symm,d.2.2.symm]
    have tight (a) : v a (allocation_bundle A a) + s a = u a := by
      rcases d.cases a with e|e|e
      · rw [e,ax,si,ep]
      · rw [e,ay,sj,eq]
      · rw [e,ak,sk,et]
    refine ⟨s,fun a => by unfold s; split_ifs <;> assumption,?_⟩
    intro a b
    rw [tight a]
    rcases d.cases b with e|e|e
    · rw [e,ax,si]
      exact up a
    · rw [e,ay,sj]
      exact uq a
    · rw [e,ak,sk]
      exact ut a

structure Opt (v : Profile) (x y : Good) (i j k : Row) : Prop where
  tri : Tri i j k
  best : ∀ a b c, Tri a b c →
    v a {x} + v b {y} + v c (pair x y) ≤ v i {x} + v j {y} + v k (pair x y)
  strict : ∀ a b c, Tri a b c → Safe v x y a x → Safe v x y b y →
    v a {x} + v b {y} + v c (pair x y) < v i {x} + v j {y} + v k (pair x y)

lemma Opt.bad (o : Opt v x y i j k) (sx : Safe v x y i x) (sy : Safe v x y j y) :
    False := (lt_irrefl _) (o.strict i j k o.tri sx sy)

lemma Opt.symm (o : Opt v x y i j k) : Opt v y x j i k := by
  have e : pair y x = pair x y := by unfold pair; rw [pair_comm]
  refine ⟨⟨o.tri.1.symm,o.tri.2.2,o.tri.2.1⟩,?_,?_⟩
  · intro a b c d
    rw [e]
    linarith only [o.best b a c ⟨d.1.symm,d.2.2,d.2.1⟩]
  · intro a b c d sa sb
    unfold Safe at sa sb
    rw [e] at sa sb ⊢
    linarith only [o.strict b a c ⟨d.1.symm,d.2.2,d.2.1⟩ sb sa]

def Block (v : Profile) : Prop :=
  ∀ x y, x ≠ y → ∃ i j k, Opt v x y i j k

lemma blocked (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (fail : ¬ Win v) : Block v := by
  classical
  intro x y h
  let B : Row → Finset Good := ![{x},{y},pair x y]
  let w := fun a b => v a (B b)
  let W := fun d : Row → Row => ∑ a, w a (d a)
  obtain ⟨d,_,hd⟩ := exists_max_image univ W ⟨id,mem_univ _⟩
  obtain ⟨π,p,hp,he⟩ := (subsidy_iff_duplicate_welfare w (W d - W id)).mpr (by
    intro _ _ g _
    refine ⟨Equiv.refl _,?_⟩
    change W g ≤ W id + (W d - W id)
    linarith only [hd g (mem_univ _)])
  let i := π.symm 0
  let j := π.symm 1
  let k := π.symm 2
  let u := fun a => w a (π a) + p a
  have tri : Tri i j k :=
    ⟨π.symm.injective.ne (by decide),π.symm.injective.ne (by decide),
      π.symm.injective.ne (by decide)⟩
  have wi : ∀ a, v a {x} + p i ≤ u a := by
    intro a
    simpa [i,u,w,B] using he a i
  have wj : ∀ a, v a {y} + p j ≤ u a := by
    intro a
    simpa [j,u,w,B] using he a j
  have wk : ∀ a, v a (pair x y) + p k ≤ u a := by
    intro a
    simpa [k,u,w,B] using he a k
  have total (a b c) (t : Tri a b c) :
      u a + u b + u c = v i {x} + v j {y} + v k (pair x y) + (p i + p j + p k) := by
    rw [t.sum,← tri.sum]
    have ei : u i = v i {x} + p i := by simp [u,w,i,B]
    have ej : u j = v j {y} + p j := by simp [u,w,j,B]
    have ek : u k = v k (pair x y) + p k := by simp [u,w,k,B]
    rw [ei,ej,ek]
    ring
  refine ⟨i,j,k,tri,?_,?_⟩
  · intro a b c t
    linarith only [wi a,wj b,wk c,total a b c t]
  · intro a b c t sx sy
    by_contra! ge
    have tot := total a b c t
    apply fail
    refine supported hv h t sx sy (p i) (p j) (p k) u (hp i).1 (hp j).1 (hp k).1
      wi wj wk ?_ ?_ ?_ <;> linarith only [wi a,wj b,wk c,tot,ge]

-- The three chosen worst goods have to be distinct. Otherwise the two
-- singletons can both be chosen outside their image.
structure Floor (v : Profile) (b : Row → Good) (s : Good) : Prop where
  low : ∀ i g, v i {b i} ≤ v i {g}
  inj : Function.Injective b
  out : ∀ i, b i ≠ s

lemma bottoms (h : Block v) : ∃ b s, Floor v b s := by
  classical
  choose b hb low using fun i : Row =>
    exists_min_image univ (fun g : Good => v i {g}) univ_nonempty
  let T := univ.image b
  have few : Tᶜ.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra xy
    obtain ⟨a,c,d,o⟩ := h x y xy
    have safe (i : Row) (g : Good) : Safe v x y i g := by
      have hi : b i ∈ T := mem_image_of_mem b (mem_univ _)
      refine ⟨b i,(inPair _ _ _).mpr ⟨?_,?_⟩,low i g (mem_univ _)⟩
      · exact fun e => mem_compl.mp hx (e ▸ hi)
      · exact fun e => mem_compl.mp hy (e ▸ hi)
    exact o.bad (safe _ _) (safe _ _)
  have ub : T.card ≤ 3 := card_image_le.trans (by simp [Row])
  have c : Tᶜ.card = 4 - T.card := by rw [card_compl,Fintype.card_fin]
  have ct : (univ.image b).card = (univ : Finset Row).card := by
    change T.card = _
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨s,hs⟩ := card_eq_one.mp (show Tᶜ.card = 1 by omega)
  have sm : s ∉ T := mem_compl.mp (by rw [hs]; exact mem_singleton_self _)
  refine ⟨b,s,fun i g => low i g (mem_univ _),?_,?_⟩
  · exact fun i j e => (card_image_iff.mp ct) (mem_univ i) (mem_univ j) e
  · intro i e
    exact sm (e ▸ (show b i ∈ T from mem_image_of_mem _ (mem_univ _)))

variable {b : Row → Good} {s : Good}

-- A weakly low off-diagonal good would force a strictly lower one in
-- another row, measuring values relative to s.
lemma high (h : Block v) (f : Floor v b s) :
    ∀ i j, i ≠ j → v i {s} < v i {b j} := by
  classical
  let S := univ.filter fun a : Row => ∃ l, a ≠ l ∧ v a {b l} ≤ v a {s}
  intro a l ne
  by_contra! le
  obtain ⟨i,hi,minimal⟩ := exists_min_image S (fun r => v r {b r} - v r {s})
    ⟨a,mem_filter.mpr ⟨mem_univ _,l,ne,le⟩⟩
  obtain ⟨j,ij,bad⟩ := (mem_filter.mp hi).2
  obtain ⟨x,y,z,o⟩ := h (b i) s (f.out i)
  have safe (r : Row) (ri : r ≠ i) (g : Good) : Safe v (b i) s r g :=
    ⟨b r,(inPair _ _ _).mpr ⟨f.inj.ne ri,f.out _⟩,f.low r g⟩
  have si : Safe v (b i) s i s :=
    ⟨b j,(inPair _ _ _).mpr ⟨f.inj.ne ij.symm,f.out _⟩,bad⟩
  have sy : Safe v (b i) s y s := by
    by_cases e : y = i
    · rwa [e]
    exact safe y e s
  have ex : x = i := by
    by_contra e
    exact o.bad (safe x e _) sy
  subst x
  have yi := o.tri.1.symm
  have improve := o.strict y i z ⟨yi,o.tri.2.2,o.tri.2.1⟩ (safe y yi _) si
  have ys : y ∈ S := mem_filter.mpr ⟨mem_univ _,i,yi,
    by linarith only [improve,f.low i s]⟩
  have m : v i {b i} - v i {s} ≤ v y {b y} - v y {s} := minimal y ys
  linarith only [m,improve,f.low y (b i)]

-- For the pair {s,b i}, write i → j when j receives its worst good,
-- i receives b k, and k receives the pair.
structure Arrow (v : Profile) (b : Row → Good) (s : Good) (i j k : Row) : Prop where
  bottom : v j {b j} < v j {s}
  swap : v i {b j} + v j {b k} < v i {b k} + v j {b j}
  trade : v k {b j} + v j {s,b i} < v j {b j} + v k {s,b i}

def High (v : Profile) (b : Row → Good) (s : Good) : Prop :=
  ∀ i j, i ≠ j → v i {s} < v i {b j}

lemma force (f : Floor v b s) (hi : High v b s) (d : Tri i j k)
    {a c : Row} (o : Opt v (b j) (b k) j a c) : Arrow v b s i j k := by
  have sm : s ∈ pair (b j) (b k) := (inPair _ _ _).mpr ⟨(f.out _).symm,(f.out _).symm⟩
  have im : b i ∈ pair (b j) (b k) := (inPair _ _ _).mpr ⟨f.inj.ne d.1,f.inj.ne d.2.1⟩
  have ep : pair (b j) (b k) = {s,b i} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset sm (singleton_subset_iff.mpr im))
    rw [size (f.inj.ne d.2.2)]
    simp [(f.out i).symm]
  have ak : a ≠ k := by
    intro e
    subst a
    have swap := o.best k j c ⟨o.tri.1.symm,o.tri.2.2,o.tri.2.1⟩
    linarith only [swap,f.low j s,f.low k s,hi j k d.2.2,hi k j d.2.2.symm]
  have ai : a = i :=
    (d.cases a).resolve_right (fun e => e.elim o.tri.1.symm ak)
  subst a
  have ck : c = k :=
    ((d.cases c).resolve_left o.tri.2.2.symm).resolve_left o.tri.2.1.symm
  subst c
  have safe (r t : Row) (rt : r ≠ t) : Safe v (b j) (b k) r (b t) :=
    ⟨s,sm,(hi r t rt).le⟩
  refine ⟨?_,?_,?_⟩
  · by_contra! le
    exact o.bad ⟨s,sm,le⟩ (safe i k d.2.1)
  · have swap := o.strict i j k d (safe i j d.1) (safe j k d.2.2)
    linarith only [swap]
  · have trade := o.strict k i j d.rot.rot (safe k j d.2.2.symm) (safe i k d.2.1)
    rw [ep] at trade
    linarith only [trade]

lemma orient (h : Block v) (f : Floor v b s) (hi : High v b s)
    (d : Tri i j k) : Arrow v b s i j k ∨ Arrow v b s i k j := by
  obtain ⟨a,c,t,o⟩ := h (b j) (b k) (f.inj.ne d.2.2)
  by_cases e : a = j
  · subst a
    exact Or.inl (force f hi d o)
  by_cases e' : c = k
  · subst c
    exact Or.inr (force f hi d.flip o.symm)
  have sm : s ∈ pair (b j) (b k) := (inPair _ _ _).mpr ⟨(f.out _).symm,(f.out _).symm⟩
  exact False.elim (o.bad ⟨s,sm,(hi a j e).le⟩ ⟨s,sm,(hi c k e').le⟩)

lemma advance (h : Block v) (f : Floor v b s) (hi : High v b s)
    (d : Tri i j k) (a : Arrow v b s i j k) : Arrow v b s j k i := by
  rcases orient h f hi d.rot with ok|rev
  · exact ok
  -- Two opposite arrows would each demand a strictly larger gap.
  exfalso
  linarith only [a.swap,rev.swap,f.low i (b j),f.low j (b i)]

def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ)

lemma Whole.add {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m+n,by rw [Int.cast_add]⟩

lemma Whole.step {x y : ℝ} (hx : Whole x) (hy : Whole y) (h : x < y) : x + 1 ≤ y := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  have mn : m < n := by exact_mod_cast h
  exact_mod_cast (show m + 1 ≤ n by omega)

def Integral (v : Profile) : Prop :=
  ∀ i (S : Finset Good), S.card ≤ 2 → Whole (v i S)

lemma gap (hi : High v b s) (hz : Integral v) (d : Tri i j k)
    (a : Arrow v b s i j k) : v i {b j} + 3 ≤ v i {b k} := by
  have one (r g) : Whole (v r {g}) := hz _ _ (by simp)
  have h1 := (one j (b j)).step (one j s) a.bottom
  have h2 := (one j s).step (one j (b k)) (hi j k d.2.2)
  have h3 := ((one i (b j)).add (one j (b k))).step
    ((one i (b k)).add (one j (b j))) a.swap
  linarith only [h1,h2,h3]

lemma nine (h : Block v) (f : Floor v b s) (hi : High v b s) (hz : Integral v)
    (d : Tri i j k) (a : Arrow v b s i j k) :
    v j {s,b i} - v j {b i} + 9 ≤ v k {s,b i} - v k {b i} := by
  have a' := advance h f hi d a
  have a'' := advance h f hi d.rot a'
  have one (r g) : Whole (v r {g}) := hz _ _ (by simp)
  have two (r) : Whole (v r {s,b i}) := hz _ _
    ((card_insert_le _ _).trans (by simp))
  have h1 := (one j (b j)).step (one j s) a.bottom
  have h2 := (one j s).step (one j (b k)) (hi j k d.2.2)
  have h3 := ((one k (b j)).add (two j)).step ((one j (b j)).add (two k)) a.trade
  linarith only [h1,h2,h3,gap hi hz d.rot a',gap hi hz d.rot.rot a'']

end NineGap

open NineGap
theorem three_agent_four_goods_marginal_spread_nine
    (v : Fin 3 → Finset (Fin 4) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (hz : ∀ i (S : Finset (Fin 4)), S.card ≤ 2 → ∃ z : ℤ, v i S = (z : ℝ)) :
    (∃ A : Fin 4 → Fin 3, allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A) ∨
      ∃ (j k : Fin 3) (x g : Fin 4), j ≠ k ∧ x ≠ g ∧
        v j {g,x} - v j {x} + 9 ≤ v k {g,x} - v k {x} := by
  by_cases win : Win v
  · exact Or.inl win
  right
  have h := blocked (v := v) hv win
  obtain ⟨b,s,f⟩ := bottoms h
  have hi : High v b s := high h f
  have d : Tri 0 1 2 := by unfold Tri; decide
  rcases orient h f hi d with a|a
  · exact ⟨1,2,b 0,s,d.2.2,f.out _,nine h f hi hz d a⟩
  · exact ⟨2,1,b 0,s,d.2.2.symm,f.out _,nine h f hi hz d.flip a⟩
end

section
open Finset NineGap

theorem three_agent_four_goods_singleton_tie
    (v : Fin 3 → Finset (Fin 4) → ℝ) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (t : Fin 3) (tie : (univ.image fun x : Fin 4 => v t {x}).card ≤ 3) :
    ∃ A : Fin 4 → Fin 3, allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A := by
  classical
  by_contra lose
  have h := blocked (v := v) hv lose
  obtain ⟨b,s,f⟩ := bottoms h
  have hi : High v b s := high h f
  obtain ⟨j,k,d⟩ := (show ∀ i : Row, ∃ j k, Tri i j k by unfold Tri Row; decide) t
  have many (a c : Row) (p : Tri t a c) (o : Arrow v b s t a c) : False := by
    have r := advance h f hi p o
    have bot := (advance h f hi p.rot r).bottom
    have mid := hi t a p.1
    have top : v t {b a} < v t {b c} := by linarith only [o.swap,f.low a (b c)]
    let V := univ.image (fun x : Fin 4 => v t {x})
    have sub : ({v t {b t}, v t {s}, v t {b a}, v t {b c}} : Finset ℝ) ⊆ V := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _),
        mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
    have bound := (card_le_card sub).trans tie
    simp [bot.ne,mid.ne,top.ne,(bot.trans mid).ne,(mid.trans top).ne,
      (bot.trans (mid.trans top)).ne] at bound
  exact (orient h f hi d).elim (many _ _ d) (many _ _ d.flip)
end

theorem three_agent_four_goods_marginal_spread_threshold :
    (∀ (v : Fin 3 → Finset (Fin 4) → ℝ),
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) →
      ∀ t, (Finset.univ.image fun x : Fin 4 => v t {x}).card ≤ 3 →
      ∃ A : Fin 4 → Fin 3, allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A) ∧
    (∀ (v : Fin 3 → Finset (Fin 4) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (hz : ∀ i (S : Finset (Fin 4)), S.card ≤ 2 → ∃ z : ℤ, v i S = (z : ℝ)),
    (∃ A : Fin 4 → Fin 3, allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A) ∨
      ∃ (j k : Fin 3) (x g : Fin 4), j ≠ k ∧ x ≠ g ∧
        v j {g,x} - v j {x} + 9 ≤ v k {g,x} - v k {x}) ∧
    (∃ v : Fin 3 → Finset (Fin 4) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) ∧
      (∀ i S T, v i (S ∪ T) + v i (S ∩ T) ≤ v i S + v i T) ∧
      (∀ i S, ∃ z : ℤ, v i S = (z : ℝ)) ∧
      (∀ i S g, g ∉ S → 0 < v i (insert g S) - v i S) ∧
      (∀ i j S g, g ∉ S →
        |(v i (insert g S) - v i S) - (v j (insert g S) - v j S)| ≤ 9) ∧
      (∃ i j S g, g ∉ S ∧
        |(v i (insert g S) - v i S) - (v j (insert g S) - v j S)| = 9) ∧
      ∀ A, ¬ (allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A)) := by
  exact ⟨three_agent_four_goods_singleton_tie,
    three_agent_four_goods_marginal_spread_nine,marginal_spread_nine_no_ef1_subsidies⟩
