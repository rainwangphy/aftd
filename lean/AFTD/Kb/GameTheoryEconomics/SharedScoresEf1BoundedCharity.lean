import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BinaryMarginalsExceptionalTypes
import AFTD.Kb.GameTheoryEconomics.BinaryMarginalsExceptionalAgents
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# shared_scores_ef1_bounded_charity

Topic: fair_division   Node: 4505b157d1e3

Provenance: original. Related work: OP-4563. Generalize the market normalization in binary_marginals_exceptional_types to translated scores that need only account for nonintegral values or large drops. Compare arXiv:2201.07419 Section 5 and arXiv:2610.14994 Section 5. Experiments 85236 and 85247.

Consider a positive number n of agents, m goods and normalized monotone nonnegative real valuations v. Let D be any nonnegative upper bound on every marginal gain. Let k be positive. Take k real scores of bundles. Each agent has a real offset for each score, and every score plus its offset is at most that agent’s valuation at every bundle. At each bundle for each agent, assume either that the value equals one of the scores plus its offset, or that the value is integral and exceeds the value after any single deletion by at most one. There exist pairwise disjoint bundles leaving fewer than k goods unallocated, with subsidies between zero and D eliminating all envy. From each nonempty bundle one good can be removed so every agent values the remainder at most as much as its own bundle without payments.
-/

section
open Finset

namespace CommonBid

lemma centers {n k : ℕ} (hk : 0 < k) (R : Fin n → Fin n → Prop)
    (z : Fin n → Prop) (r : Fin n → ℕ) (b : Fin k → Fin n)
    (down : ∀ j, ¬ z j → ∃ i, R j i ∧ r i < r j) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S.card ≤ k ∧ (∀ j ∈ S, z j) ∧
      (∀ j ∈ S, ∀ i, R j i → Relation.ReflTransGen R i j) ∧
      (∀ l, ∃ j ∈ S, Relation.ReflTransGen R (b l) j) := by
  classical
  let reach (x : Fin n) := univ.filter (Relation.ReflTransGen R x)
  have mem (x y : Fin n) : y ∈ reach x ↔ Relation.ReflTransGen R x y :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have ne (x : Fin n) : (reach x).Nonempty := ⟨x,(mem x x).mpr .refl⟩
  have pick (l : Fin k) : ∃ j, z j ∧
      (∀ i, R j i → Relation.ReflTransGen R i j) ∧ Relation.ReflTransGen R (b l) j := by
    -- Choose a minimal reachable set, then a vertex of least rank in it.
    obtain ⟨x,hx,small⟩ :=
      exists_min_image (reach (b l)) (fun i => (reach i).card) (ne (b l))
    obtain ⟨j,hj,low⟩ := exists_min_image (reach x) r (ne x)
    have bx := (mem (b l) x).mp hx
    have xj := (mem x j).mp hj
    refine ⟨j,?_,?_,bx.trans xj⟩
    · by_contra h
      obtain ⟨i,ji,lt⟩ := down j h
      exact (not_le_of_gt lt) (low i ((mem x i).mpr (xj.tail ji)))
    · intro i ji
      have xi := xj.tail ji
      have sub : reach i ⊆ reach x := by
        intro y hy
        exact (mem x y).mpr (xi.trans ((mem i y).mp hy))
      have eq := eq_of_subset_of_card_le sub
        (small i ((mem (b l) i).mpr (bx.trans xi)))
      apply (mem i j).mp
      rw [eq]
      exact hj
  choose f hz back path using pick
  refine ⟨univ.image f,⟨f ⟨0,hk⟩,mem_image_of_mem f (mem_univ _)⟩,
    card_image_le.trans (by simp),?_,?_,?_⟩
  · intro j hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    exact hz l
  · intro j hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    exact back l
  · intro l
    exact ⟨f l,mem_image_of_mem f (mem_univ _),path l⟩

end CommonBid
end

section
open Finset
namespace CommonBid

/-- A nonempty subset of the prescribed moves can be completed to a permutation
using only edges of R and fixed points. -/
lemma multi {n : ℕ} (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) (sn : S.Nonempty)
    (f : Fin n → Fin n) (hf : ∀ i ∈ S, ∃ j ∈ S, Relation.ReflTransGen R (f i) j) :
    ∃ (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)), T.Nonempty ∧ T ⊆ S ∧
      (∀ i ∈ T, π i = f i) ∧ ∀ i, i ∉ T → π i = i ∨ R i (π i) := by
  classical
  obtain ⟨a, ha⟩ := sn
  have hn : 0 < n := (Nat.zero_le a.val).trans_lt a.isLt
  let W (i : Fin n) := ∃ j ∈ S, Relation.ReflTransGen R i j
  -- Allow vertices outside W to jump into W. Such moves cannot occur on a cycle.
  let E (i j : Fin n) := W j ∧ (W i → R i j)
  have escape (X : Finset (Fin n)) (non : X.Nonempty) (out : ∀ i ∈ X, i ∉ S) :
      ∃ i ∈ X, ∃ j, j ∉ X ∧ E i j := by
    obtain ⟨i, hi⟩ := non
    by_cases wi : W i
    · obtain ⟨j, hj, path⟩ := wi
      by_contra bad
      have outside : i ∉ X := by
        refine Relation.ReflTransGen.head_induction_on (motive := fun k _ => k ∉ X)
          path (fun h => out j h hj) ?_
        intro l k edge rest ih hl
        exact bad ⟨l, hl, k, ih, ⟨j, hj, rest⟩, fun _ => edge⟩
      exact outside hi
    exact ⟨i, hi, a, fun h => out a h ha, ⟨a, ha, Relation.ReflTransGen.refl⟩,
      fun h => (wi h).elim⟩
  obtain ⟨r, hr⟩ := Charity.rank (fun i => i ∈ S) E escape
  have pick (i : Fin n) : ∃ j, W j ∧ (i ∈ S → j = f i) ∧
      (i ∉ S → r j < r i ∧ (W i → R i j)) := by
    by_cases hi : i ∈ S
    · exact ⟨f i, hf i hi, fun _ => rfl, fun h => (h hi).elim⟩
    obtain ⟨j, ⟨wj, edge⟩, lt⟩ := hr i hi
    exact ⟨j, wj, fun h => (hi h).elim, fun _ => ⟨lt, edge⟩⟩
  choose g hg using pick
  obtain ⟨C, π, ⟨b, bc, bs⟩, act, fixed⟩ := Charity.rotate hn (fun i => i ∈ S) r g
    (fun i hi => ((hg i).2.2 hi).1)
  have hit (i) (hi : i ∈ C) : W (π i) := by
    rw [act i hi]
    exact (hg i).1
  have closed (i) (wi : W i) : W (π i) := by
    by_cases hi : i ∈ C
    · exact hit i hi
    rw [fixed i hi]
    exact wi
  refine ⟨π, C ∩ S, ⟨b, mem_inter.mpr ⟨bc, bs⟩⟩, inter_subset_right, ?_, ?_⟩
  · intro i hi
    obtain ⟨ic, ins⟩ := mem_inter.mp hi
    exact (act i ic).trans ((hg i).2.1 ins)
  intro i hi
  by_cases ic : i ∈ C
  · have ns : i ∉ S := fun h => hi (mem_inter.mpr ⟨ic, h⟩)
    have wi := ExceptionalMarket.cut π W closed i (hit i ic)
    right
    rw [act i ic]
    exact ((hg i).2.2 ns).2 wi
  exact Or.inl (fixed i ic)

end CommonBid
end

section
open Finset ExceptionalMarket

namespace CommonBid

/-- As in TypeMarket.attain, minimize the residual pool. Any rotation of
distinct new goods that preserves legality strictly decreases its size. -/
lemma partialMenu {n m k : ℕ} (v : ExceptionalMarket.Profile n m)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (rot : ∀ (B : ExceptionalMarket.Menu n m) (u : Fin n → ℝ), Legal v B u →
      ∀ (r : Fin n → ℕ), (∀ j, ¬ v j (B j) = u j →
        ∃ i, v i (B j) - u i = v j (B j) - u j ∧ r i < r j) →
      k ≤ (Charity.pool B).card →
      ∃ (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (g : Fin n → Fin m),
        S.Nonempty ∧
        (∀ j ∈ S, g j ∈ Charity.pool B ∧ v j (B j) = u j ∧ Offer v B u j (g j) (π j)) ∧
        (∀ j ∈ S, ∀ l ∈ S, g j = g l → j = l) ∧
        ∀ j, j ∉ S → v (π j) (B j) - u (π j) = v j (B j) - u j) :
    ∃ B : ExceptionalMarket.Menu n m, Charity.Apart B ∧ (Charity.pool B).card < k ∧
      ∃ u, Legal v B u := by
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
  obtain ⟨u,ok,r,down⟩ := ExceptionalMarket.normalize legal
  obtain ⟨π,S,g,active,win,inj,same⟩ := rot B u ok r down many
  let D := fun j => if j ∈ S then insert (g j) (B j) else B j
  let C := fun i => D (π.symm i)
  have cp (j) : C (π j) = D j := by simp [C]
  have plus (j) (js : j ∈ S) : C (π j) = insert (g j) (B j) := by simp [cp,D,js]
  have rest (j) (js : j ∉ S) : C (π j) = B j := by simp [cp,D,js]
  have free (j) (js : j ∈ S) (l) : g j ∉ B l :=
    disjoint_left.mp (Charity.apart_pool B l) (win j js).1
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
    · intro l
      obtain ⟨j,rfl⟩ := π.surjective l
      by_cases js : j ∈ S
      · rw [plus j js]; exact (win j js).2.2.1
      rw [rest j js]
      exact sub_nonneg.mp ((sub_nonneg.mpr (ok.low j)).trans (same j js).ge)
    · intro i l
      obtain ⟨j,rfl⟩ := π.surjective l
      by_cases js : j ∈ S
      · rw [plus j js]; exact (win j js).2.2.2.1 i
      rw [rest j js,same j js]
      exact ok.clears i j
    · intro l
      obtain ⟨j,rfl⟩ := π.surjective l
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

/-- Convert a legal menu with empty pool to an allocation and bounded subsidies.
The same removable good works for every observer of a nonempty bundle. -/
lemma complete {n m : ℕ} (v : ExceptionalMarket.Profile n m) (hn : 0 < n)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (h : ∃ B : ExceptionalMarket.Menu n m, Charity.Apart B ∧ Charity.pool B = ∅ ∧
      ∃ u, Legal v B u)
    (D : ℝ) (hD : 0 ≤ D)
    (bd : ∀ i S g, g ∉ S → v i (insert g S) ≤ v i S + D) :
    ∃ (A : Fin m → Fin n) (p : Fin n → ℝ),
      allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ D) ∧
      (∀ i j, v i (allocation_bundle A j) + p j ≤ v i (allocation_bundle A i) + p i) ∧
      ∀ j, (allocation_bundle A j).Nonempty → ∃ g ∈ allocation_bundle A j,
        ∀ i, v i ((allocation_bundle A j).erase g) ≤ v i (allocation_bundle A i) := by
  classical
  obtain ⟨B, apart, full, u, ok⟩ := h
  let p := fun i => D - (v i (B i) - u i)
  have bound (j) : 0 ≤ p j ∧ p j ≤ D := by
    unfold p
    refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (sub_nonneg.mpr (ok.low j))⟩
    rcases (B j).eq_empty_or_nonempty with e | b
    · rw [e, (hv j).1]
      linarith only [ok.nn j, hD]
    obtain ⟨g, hg, low⟩ := ok.hide j b
    have lim := bd j ((B j).erase g) g (notMem_erase _ _)
    rw [insert_erase hg] at lim
    linarith only [lim, low j]
  have paid (i j) : v i (B j) + p j ≤ v i (B i) + p i := by
    unfold p
    linarith only [ok.clears i j]
  have hide (j) (b : (B j).Nonempty) : ∃ g ∈ B j, ∀ i, v i ((B j).erase g) ≤ v i (B i) := by
    obtain ⟨g, hg, low⟩ := ok.hide j b
    exact ⟨g, hg, fun i => (low i).trans (ok.low i)⟩
  have all (x : Fin m) : ∃ i, x ∈ B i := by
    have out : x ∉ Charity.pool B := by simp [full]
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (not_not.mp (fun a => out (mem_compl.mpr a)))
    exact ⟨i, hi⟩
  choose A hA using all
  have fiber (i) : allocation_bundle A i = B i := by
    ext x
    constructor
    · intro hx
      exact (mem_filter.mp hx).2 ▸ hA x
    intro hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra ne
    exact disjoint_left.mp (apart _ _ ne) (hA x) hx
  have paidA (i j) :
      v i (allocation_bundle A j) + p j ≤ v i (allocation_bundle A i) + p i := by
    rw [fiber, fiber]
    exact paid i j
  refine ⟨A, p, ?_, ⟨p, fun i => (bound i).1, paidA⟩, bound, paidA, ?_⟩
  · intro i j
    rw [fiber, fiber]
    rcases (B j).eq_empty_or_nonempty with e | b
    · left
      rw [e]
      exact (hv i).2.2 _ _ (empty_subset _)
    obtain ⟨g, hg, low⟩ := hide j b
    exact Or.inr ⟨g, hg, low i⟩
  · simp only [fiber]
    exact hide

end CommonBid
end

section
open Finset ExceptionalMarket
set_option maxHeartbeats 1800000

namespace CommonBid
variable {n m k : ℕ}

lemma menu (hn : 0 < n) (hk : 0 < k)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (F : Fin k → Finset (Fin m) → ℝ) (a : Fin n → Fin k → ℝ)
    (low : ∀ i l X, a i l + F l X ≤ v i X)
    (split : ∀ i X, ((∃ z : ℤ, v i X = z) ∧
       ∀ g ∈ X, v i X ≤ v i (X.erase g) + 1) ∨ ∃ l, v i X = a i l + F l X) :
    ∃ B : ExceptionalMarket.Menu n m, Charity.Apart B ∧ (Charity.pool B).card < k ∧
      ∃ u, Legal v B u := by
  classical
  apply partialMenu v hv
  intro B u ok r down enough
  let R (j i) := v i (B j) - u i = v j (B j) - u j
  let Z (j) := v j (B j) = u j
  choose b _hb best using fun l : Fin k =>
    exists_max_image univ (fun i => a i l - u i) ⟨⟨0,hn⟩,mem_univ _⟩
  have leader (i l X) (e : v i X = a i l + F l X) :
      v i X - u i ≤ v (b l) X - u (b l) := by
    linarith only [e,low (b l) l X,best l i (mem_univ _)]
  let reaches (i) := ∃ l, Relation.ReflTransGen R i (b l)
  have regular (j i) (ji : R j i) (out : ¬ reaches j) : Whole (v i (B j)) := by
    rcases split i (B j) with h|⟨l,e⟩
    · exact h.1
    have pass : R j (b l) := (ok.clears (b l) j).antisymm
      (le_trans (show v j (B j) - u j ≤ v i (B j) - u i from Eq.ge ji) (leader i l _ e))
    exact (out ⟨l,Relation.ReflTransGen.single pass⟩).elim
  -- Away from every representative the old net utilities are integral.
  have whole (i) (out : ¬ reaches i) : Whole (u i) := by
    suffices ∀ d, ∀ j, r j ≤ d → ¬ reaches j → Whole (u j) from this _ _ le_rfl out
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j bound hj
      have own := regular j j rfl hj
      by_cases e : v j (B j) = u j
      · rwa [← e]
      obtain ⟨p,eq,lt⟩ := down j e
      have hp : ¬ reaches p := by
        rintro ⟨l,h⟩
        exact hj ⟨l,Relation.ReflTransGen.head eq h⟩
      have up := ih _ (lt.trans_le bound) p le_rfl hp
      have w := own.sub ((regular j p eq hj).sub up)
      rwa [eq,sub_sub_cancel] at w
  obtain ⟨S,non,size,zero,back,target⟩ := centers hk R Z r b down
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥S) ≤ Fintype.card (↥(Charity.pool B)) by simpa using size.trans enough)
  obtain ⟨x,hx⟩ := non
  let slot (j) : ↥S := if h : j ∈ S then ⟨j,h⟩ else ⟨x,hx⟩
  let g (j) := (e (slot j)).val
  have gp (j) : g j ∈ Charity.pool B := (e (slot j)).property
  -- Prefer the representative in any shared-score tie on a strict new bid.
  have supply (j) : ∃ i, j ∈ S → Offer v B u j (g j) i ∧
      (v i (B j) = u i ∨ reaches i) := by
    by_cases hj : j ∈ S
    · obtain ⟨i,o⟩ := offer hv j (zero j hj) (g j)
      have old : v j (B j) = u j := zero j hj
      by_cases ne : v i (B j) = u i
      · exact ⟨i,fun _ => ⟨o,Or.inl ne⟩⟩
      have pos := o.2.2 ne
      have strict : v i (B j) < u i :=
        lt_of_le_of_ne (by linarith only [old,ok.clears i j]) ne
      by_cases w : reaches i
      · exact ⟨i,fun _ => ⟨o,Or.inr w⟩⟩
      rcases split i (insert (g j) (B j)) with ⟨⟨y,hy⟩,lim⟩|⟨l,eq⟩
      · obtain ⟨z,hz⟩ := whole i w
        have less : z < y := by rw [hz,hy] at pos; exact_mod_cast pos
        have gap : (z:ℝ)+1 ≤ y := by exact_mod_cast (show z+1 ≤ y by omega)
        have cap := lim (g j) (mem_insert_self _ _)
        rw [erase_insert (disjoint_left.mp (Charity.apart_pool B j) (gp j))] at cap
        exfalso
        linarith only [gap,hz,hy,cap,strict]
      have cmp := leader i l _ eq
      have lt : u (b l) < v (b l) (insert (g j) (B j)) := by linarith only [pos,cmp]
      exact ⟨b l,fun _ => ⟨⟨lt.le,fun p => (o.2.1 p).trans cmp,fun _ => lt⟩,
        Or.inr ⟨l,Relation.ReflTransGen.refl⟩⟩⟩
    exact ⟨j,fun h' => (hj h').elim⟩
  choose f good using supply
  have reach (j) (hj : j ∈ S) : ∃ p ∈ S, Relation.ReflTransGen R (f j) p := by
    rcases (good j hj).2 with h|⟨l,hl⟩
    · have old : v j (B j) = u j := zero j hj
      exact ⟨j,hj,back j hj _ (by unfold R; rw [h,old,sub_self,sub_self])⟩
    obtain ⟨p,hp,walk⟩ := target l
    exact ⟨p,hp,hl.trans walk⟩
  obtain ⟨π,T,active,sub,act,same⟩ := multi R S ⟨x,hx⟩ f reach
  refine ⟨π,T,g,active,?_,?_,?_⟩
  · intro j hj
    rw [act j hj]
    exact ⟨gp _,zero j (sub hj),(good j (sub hj)).1⟩
  · intro i hi j hj he
    have eq : slot i = slot j := e.injective (Subtype.ext he)
    simpa [slot,sub hi,sub hj] using congrArg Subtype.val eq
  intro j hj
  rcases same j hj with h|h
  · rw [h]
  exact h

end CommonBid
end

open Finset
set_option maxHeartbeats 1200000

theorem shared_scores_ef1_bounded_charity {n m k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (F : Fin k → Finset (Fin m) → ℝ) (a : Fin n → Fin k → ℝ)
    (low : ∀ i l X, a i l + F l X ≤ v i X)
    (split : ∀ i X, ((∃ z : ℤ, v i X = z) ∧
       ∀ g ∈ X, v i X ≤ v i (X.erase g) + 1) ∨ ∃ l, v i X = a i l + F l X)
    (D : ℝ) (hD : 0 ≤ D)
    (bd : ∀ i S g, g ∉ S → v i (insert g S) ≤ v i S + D) :
    ∃ (B : Fin n → Finset (Fin m)) (p : Fin n → ℝ),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ((univ.biUnion B)ᶜ).card < k ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ D) ∧
      (∀ i j, v i (B j) + p j ≤ v i (B i) + p i) ∧
      ∀ j, (B j).Nonempty → ∃ g ∈ B j, ∀ i, v i ((B j).erase g) ≤ v i (B i) := by
  classical
  obtain ⟨B,apart,few,u,ok⟩ := CommonBid.menu hn hk v hv F a low split
  let p := fun i => D - (v i (B i) - u i)
  refine ⟨B,p,apart,few,?_,?_,?_⟩
  · intro j
    unfold p
    refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (sub_nonneg.mpr (ok.low j))⟩
    rcases (B j).eq_empty_or_nonempty with e | b
    · rw [e, (hv j).1]
      linarith only [ok.nn j, hD]
    obtain ⟨g, hg, low'⟩ := ok.hide j b
    have lim := bd j ((B j).erase g) g (notMem_erase _ _)
    rw [insert_erase hg] at lim
    linarith only [lim, low' j]
  · intro i j
    unfold p
    linarith only [ok.clears i j]
  intro j b
  obtain ⟨g,hg,h⟩ := ok.hide j b
  exact ⟨g,hg,fun i => (h i).trans (ok.low i)⟩
