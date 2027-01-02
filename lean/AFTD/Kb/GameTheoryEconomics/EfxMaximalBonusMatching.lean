import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxCarriedWalkCycle
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxEfficientSpareMatching
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxLabeledWalkCycle

/-!
# efx_maximal_bonus_matching

Topic: fair_division   Node: 3907eb456143

Provenance: helper lemma. OP-7, IN-4034. Steps 72, 80–84 and efx_efficient_spare_matching. Fixed extensions in arXiv:2503.01368 §5, charity in arXiv:2102.10654 §4, price comparisons in https://hexagonmath.org/pdf/2612.00534v1#page=13 and https://hexagonmath.org/pdf/2612.11073v1#page=3. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103132 and 103137.

Suppose nonnegative utilities, disjoint partial EFX, efficiency for the multiset of bundle sizes and each spare covering every envy gap. Take a feasible extension with at most one bonus per agent, locally maximizing the sum of the recipients’ bonus utilities and the number of bonuses against changing the bonus of just one agent. Suppose someone got no bonus. For any positive k bounding the number of disjoint original envy edges among agents without a bonus, fewer than k spare goods remain.
-/

set_option maxHeartbeats 1400000
namespace EfxRelay
open Finset EfxTwin EfxRound EfxOffer EfxTickets
variable {m n k : ℕ} {u : Fin n → Fin m → ℝ} {X B : Fin n → Bag m} {U : Bag m}

def EmptySeats (B : Fin n → Bag m) := univ.filter fun i => B i = ∅
def Leftover (U : Bag m) (B : Fin n → Bag m) := U.filter fun g => ∀ i, g ∉ B i

def Will (u : Fin n → Fin m → ℝ) (B : Fin n → Bag m) (i : Fin n) (g : Fin m) :=
  ∀ a ∈ B i, u i a < u i g

def Maximal (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U : Bag m) (B : Fin n → Bag m) :=
  ∀ C, Fits u X U C → (∃ v, ∀ i, i ≠ v → C i = B i) → ∑ i, merit u C i ≤ ∑ i, merit u B i

def Covers (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U : Bag m) :=
  ∀ i j, ∀ a ∈ U, EfxTwin.V (u i) (X j) ≤ EfxTwin.V (u i) (X i) + u i a

lemma denied (hu : ∀ i g, 0 ≤ u i g) (free : ∀ i, Disjoint U (X i))
    (r : Fits u X U B) (top : Maximal u X U B)
    (s : Fin n) (g : Fin m) (gl : g ∈ Leftover U B) (want : Will u B s g) :
    ∃ i, i ≠ s ∧ ¬ Pass (u i) (X i ∪ B i) (insert g (X s)) := by
  classical
  by_contra! yes
  obtain ⟨gu,none⟩ := mem_filter.mp gl
  obtain ⟨db,sb,cb,old⟩ := r
  let C := fun i => if i = s then ({g} : Finset (Fin m)) else B i
  have cs : C s = {g} := if_pos rfl
  have rest (i) (ne : i ≠ s) : C i = B i := if_neg ne
  have gain : additive_valuation (u s) (B s) ≤ u s g ∧ merit u B s < merit u C s := by
    unfold merit additive_valuation
    rw [cs,sum_singleton,card_singleton]
    by_cases e : B s = ∅
    · rw [e,sum_empty,card_empty]
      push_cast
      exact ⟨hu _ _,by linarith [hu s g]⟩
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    have sz := cb s
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (B s).card = 1 by omega)
    have lt : u s x < u s g := want x (by simp [hx])
    rw [hx,sum_singleton,card_singleton]
    exact ⟨lt.le,by linarith⟩
  have sub (i) : C i ⊆ U := by
    by_cases e : i = s
    · rw [e,cs]; exact singleton_subset_iff.mpr gu
    rw [rest i e]; exact sb _
  have total (i) (Z : Fin n → Finset (Fin m)) (sz : ∀ j, Z j ⊆ U) :
      additive_valuation (u i) (X i ∪ Z i) = additive_valuation (u i) (X i) + additive_valuation (u i) (Z i) :=
    sum_union ((free i).mono_left (sz i)).symm
  have up (i) : additive_valuation (u i) (X i ∪ B i) ≤ additive_valuation (u i) (X i ∪ C i) := by
    by_cases e : i = s
    · subst i
      rw [total _ _ sb,total _ _ sub,cs]
      exact add_le_add le_rfl (by simpa only [additive_valuation,sum_singleton] using gain.1)
    rw [rest i e]
  have better : ∑ i, merit u B i < ∑ i, merit u C i := by
    refine sum_lt_sum (fun i _ => ?_) ⟨s,mem_univ _,gain.2⟩
    by_cases e : i = s
    · rw [e]; exact gain.2.le
    unfold merit
    rw [rest i e]
  refine better.not_ge (top C ⟨?_,sub,?_,?_⟩ ⟨s,rest⟩)
  · intro i j ij
    by_cases e : i = s
    · subst i
      rw [cs,rest j ij.symm]
      exact disjoint_singleton_left.mpr (none _)
    rw [rest i e]
    by_cases f : j = s
    · subst j
      rw [cs]
      exact disjoint_singleton_right.mpr (none _)
    rw [rest j f]
    exact db _ _ ij
  · intro i
    by_cases e : i = s
    · rw [e,cs,card_singleton]
    rw [rest i e]
    exact cb i
  intro i j ne
  by_cases js : j = s
  · subst j
    rw [cs,union_comm (X s),singleton_union]
    rw [rest i ne]
    exact yes i ne
  rw [rest j js]
  exact fun x hx => (old i j ne _ hx).trans (up i)

lemma noPrice (free : ∀ i, Disjoint U (X i)) (r : Fits u X U B)
    (prices : Covers u X U) {v w : Fin n}
    (env : EfxTwin.V (u w) (X w ∪ B w) < EfxTwin.V (u w) (X v)) :
    v ≠ w → B v = ∅ ∧ B w = ∅ := by
  intro ne
  constructor
  · by_contra nn
    obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr nn
    obtain ⟨g,e⟩ := card_eq_one.mp (show (B v).card = 1 from
      le_antisymm (r.2.2.1 v) (card_pos.mpr ⟨b,hb⟩))
    have q := r.2.2.2 w v ne.symm g (mem_union_right _ (by rw [e];simp))
    rw [e,union_comm (X v),singleton_union,erase_insert
      (disjoint_left.mp (free v) (r.2.1 v (by rw [e];simp)))] at q
    exact env.not_ge q
  by_contra nn
  obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr nn
  obtain ⟨g,e⟩ := card_eq_one.mp (show (B w).card = 1 from
    le_antisymm (r.2.2.1 w) (card_pos.mpr ⟨b,hb⟩))
  have z := prices w v g (r.2.1 w (by rw [e];simp))
  have q : EfxTwin.V (u w) (X w ∪ B w) = EfxTwin.V (u w) (X w) + u w g := by
    unfold EfxTwin.V additive_valuation
    rw [sum_union ((free w).mono_left (r.2.1 w)).symm,e,sum_singleton]
  exact env.not_ge (z.trans q.ge)

lemma relay (free : ∀ i, Disjoint U (X i))
    (r : Fits u X U B) (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    {v w : Fin n} (ne : w ≠ v) {g : Fin m} (gl : g ∈ Leftover U B)
    {x} (hx : x ∈ X v)
    (no : EfxTwin.V (u w) (X w ∪ B w) <
      EfxTwin.V (u w) ((insert g (X v)).erase x)) : Will u B w g := by
  have gn := disjoint_left.mp (free v) (mem_filter.mp gl).1
  rw [erase_insert_of_ne (show g ≠ x from fun e => gn (e.symm ▸ hx))] at no
  intro a ha
  have e : B w = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha,fun b hb =>
    card_le_one.mp (r.2.2.1 w) _ hb _ ha⟩
  have l : EfxTwin.V (u w) (X w ∪ B w) = EfxTwin.V (u w) (X w) + u w a := by
    unfold EfxTwin.V additive_valuation
    rw [sum_union ((free w).mono_left (r.2.1 w)).symm,e,sum_singleton]
  have h : EfxTwin.V (u w) (insert g ((X v).erase x)) =
      u w g + EfxTwin.V (u w) ((X v).erase x) :=
    sum_insert (fun t => gn (mem_erase.mp t).2)
  rw [l,h] at no
  linarith only [no, fair w v ne x hx]

lemma pricedCount {R C H : Finset (Fin n)} {f : Fin n → Fin n} (cap : Capped u X R k) (sub : ∀ i ∈ C, i ∈ H → f i ∈ R ∧ i ∈ R)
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
    obtain ⟨ic,_,fh⟩ := mem_filter.mp hi
    exact sub _ (closed i ic) fh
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

end EfxRelay
open Finset EfxTwin EfxOffer EfxRound EfxTickets EfxRelay

theorem efx_maximal_bonus_matching {n m k : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Bag m) (U : Bag m)
    (dis : is_partial_allocation X) (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (free : ∀ i, Disjoint U (X i)) (opt : FullEff u X univ)
    (prices : Covers u X U) (B : Fin n → Bag m) (r : Fits u X U B)
    (top : EfxRelay.Maximal u X U B) (ne : (EmptySeats B).Nonempty)
    (pos : 0 < k) (cap : Capped u X (EmptySeats B) k) :
    (Leftover U B).card < k := by
  classical
  by_contra! many
  let H := univ.filter fun v => ∃ w, w ≠ v ∧
    EfxTwin.V (u w) (X w ∪ B w) < EfxTwin.V (u w) (X v)
  let A (v w : Fin n) (g : Fin m) := w ≠ v ∧ g ∈ U ∧
    ∃ x ∈ insert g (X v), EfxTwin.V (u w) (X w ∪ B w) <
      EfxTwin.V (u w) ((insert g (X v)).erase x) ∧ (x = g ↔ v ∈ H)
  have noBonus (v) (hv : v ∈ H) : B v = ∅ := by
    obtain ⟨w,wn,lt⟩ := (mem_filter.mp hv).2
    exact (noPrice free r prices lt wn.symm).1
  have reset (v) (_ : v ∈ univ) (hv : v ∈ H) (g) (_ : g ∈ Leftover U B) :
      Will u B v g := by simp [Will,noBonus v hv]
  obtain ⟨v0,mv⟩ := ne
  have base : ∃ v ∈ univ, ∀ g ∈ Leftover U B, Will u B v g :=
    ⟨v0,mem_univ _,fun g _ => by simp [Will,(mem_filter.mp mv).2]⟩
  have out (v) (_ : v ∈ univ) (g) (gl : g ∈ Leftover U B) (want : Will u B v g) :
      ∃ w ∈ univ, A v w g ∧ Will u B w g := by
    have gu := (mem_filter.mp gl).1
    have fr := disjoint_left.mp (free v) gu
    by_cases env : v ∈ H
    · obtain ⟨a,an,win⟩ := (mem_filter.mp env).2
      have emp := (noPrice free r prices win an.symm).2
      refine ⟨a,mem_univ _,⟨an,gu,g,mem_insert_self _ _,?_,by simp [env]⟩,by simp [Will,emp]⟩
      rwa [erase_insert fr]
    obtain ⟨w,wn,bad⟩ := denied hu free r top v g gl want
    unfold Pass at bad
    push Not at bad
    obtain ⟨x,hx,lt⟩ := bad
    have xg : x ≠ g := by
      rintro rfl
      rw [erase_insert fr] at lt
      exact env (mem_filter.mpr ⟨mem_univ _,w,wn,lt⟩)
    refine ⟨w,mem_univ _,⟨wn,gu,x,hx,lt,by simp [xg,env]⟩,?_⟩
    exact relay free r fair wn gl ((mem_insert.mp hx).resolve_left xg) lt
  obtain ⟨C,f,b,cn,_,step,inj,alt⟩ :=
    efx_carried_walk_cycle univ H (Leftover U B) (Will u B) A pos many base reset out
  have ac (i : ↥C) := (step i i.property).2
  let F (i : ↥C) : ↥C := ⟨f i,(step i i.property).1⟩
  have pick (i : ↥C) : ∃ x ∈ insert (b i) (X i), EfxTwin.V (u (F i)) (X (F i) ∪ B (F i)) <
      EfxTwin.V (u (F i)) ((insert (b i) (X i)).erase x) ∧ (x = b i ↔ i.val ∈ H) :=
    (ac i).2.2
  choose x mark win kind using pick
  have better (i : ↥C) : EfxTwin.V (u (F i)) (X (F i)) <
      EfxTwin.V (u (F i)) ((insert (b i) (X i)).erase (x i)) := by
    refine lt_of_le_of_lt ?_ (win i)
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun y _ _ => hu _ _)
  have strict (i) (ic : i ∈ C) (ih : i ∈ H) :
      EfxTwin.V (u (f i)) (X (f i) ∪ B (f i)) < EfxTwin.V (u (f i)) (X i) := by
    let t : ↥C := ⟨i,ic⟩
    have lt := win t
    rw [(kind t).mpr ih,erase_insert (disjoint_left.mp (free t.val) (ac t).2.1)] at lt
    exact lt
  have sub (i) (ic : i ∈ C) (ih : i ∈ H) : f i ∈ EmptySeats B ∧ i ∈ EmptySeats B := by
    obtain ⟨li,lf⟩ := noPrice free r prices (strict i ic ih) (step i ic).2.1.symm
    exact ⟨mem_filter.mpr ⟨mem_univ _,lf⟩,mem_filter.mpr ⟨mem_univ _,li⟩⟩
  have envy (i) (ic : i ∈ C) (ih : i ∈ H) :
      EfxTwin.V (u (f i)) (X (f i)) < EfxTwin.V (u (f i)) (X i) := by
    have z := strict i ic ih
    rwa [(mem_filter.mp (sub i ic ih).1).2,union_empty] at z
  have size := pricedCount cap sub (fun i hi => (step i hi).1) inj envy
  have distinct := alt.resolve_left size.not_gt
  exact EfxTickets.conflict (H:=H) dis free opt cn F
    (fun i h => (ac i).1 (congrArg Subtype.val h)) (fun i => b i.val) (fun i => (ac i).2.1)
    x mark better kind (fun v w vh wh fv fw ne _ eq => ne (Subtype.ext
      (distinct (mem_filter.mpr ⟨v.property,vh,fv⟩) (mem_filter.mpr ⟨w.property,wh,fw⟩) eq)))
