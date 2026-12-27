import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MonotoneGoodsOneDollarSubsidySwitchFamily
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# monotone_goods_one_dollar_subsidy_two_short_cut

Topic: fair_division   Node: 568a4137079d

Provenance: helper lemma. OP-4525, IN-2862. Three-color sufficient condition for the two-short method. Transfer rule developed from the eight-good deletion bottleneck.

Fix a good x and a distinguished agent z. All other agents have nonnegative monotone valuations starting at zero with marginal increases at most one. Color goods with colors 0,1,2, with at most one mark per color. At least n−3 goods other than x have color zero. Allow pairs of different colors, except pairs of two marked goods of nonzero colors. In each known row, the allowed pairs avoiding x differ in value by at most one and are worth at most one more than x. Suppose a partition exists with two distinct singleton labels holding x and y and all remaining labels holding allowed pairs. When y has nonzero color, every marked endpoint on a pair of two nonzero colors must have the same color as y. Then there exists a complete allocation with envy-eliminating nonnegative subsidies of at most one per agent.
-/

set_option maxHeartbeats 2000000
namespace SubsidyCut

variable {m : ℕ} (C : Fin m → Fin 3) (M : Fin m → Prop)

def ok (u v : Fin m) : Prop :=
  C u ≠ C v ∧ (C u ≠ 0 → C v ≠ 0 → M u → ¬ M v)

def fits (y u v : Fin m) : Prop :=
  ok C M u v ∧ (C y ≠ 0 → C u ≠ 0 → C v ≠ 0 →
    (M u → C u = C y) ∧ (M v → C v = C y))

theorem pivot (y u v : Fin m) (R : Fin m → Prop)
    (h : fits C M y u v)
    (hr : ∀ r, R r → M r ∧ r ≠ y ∧ C r ≠ 0 ∧ (C y ≠ 0 → C r = C y))
    (hs : C u ≠ 0 → C v ≠ 0 → ∀ r s, R r → R s → C r = C s)
    (uniq : ∀ r s, M r → M s → C r = C s → r = s) :
    ∃ p q : Fin m, ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) ∧
      fits C M q p y ∧ (C q ≠ 0 → ∀ r, R r → C r = C q) := by
  have uv : C u ≠ C v := h.1.1
  let good := fun p q => fits C M q p y ∧ (C q ≠ 0 → ∀ r, R r → C r = C q)
  -- If the hole and the outgoing endpoint have the same color, keep the other endpoint.
  have same (p q : Fin m) (pq : C p ≠ C q) (eq : C y = C q)
      (mark : C y ≠ 0 → C p ≠ 0 → C q ≠ 0 → M p → C p = C y) : good p q := by
    have py : C p ≠ C y := fun e => pq (e.trans eq)
    have nz : C y ≠ 0 ↔ C q ≠ 0 := by rw [eq]
    refine ⟨⟨⟨py, ?_⟩, ?_⟩, ?_⟩
    · intro hp hy mp _
      exact py (mark hy hp (nz.mp hy) mp)
    · intro hq hp hy
      exact ⟨fun mp => (mark hy hp hq mp).trans eq, fun _ => eq⟩
    · intro hq r rr
      exact ((hr r rr).2.2.2 (nz.mpr hq)).trans eq
  by_cases yu : C y = C u
  · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩,
      same v u (Ne.symm uv) yu (fun hy hv hu => (h.2 hy hu hv).2)⟩
  by_cases yv : C y = C v
  · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩,
      same u v uv yv (fun hy hu hv => (h.2 hy hu hv).1)⟩
  have plain (p q : Fin m) (py : C p ≠ C y) (zero : C p = 0 ∨ C y = 0) :
      fits C M q p y := by
    refine ⟨⟨py, ?_⟩, ?_⟩
    · intro hp hy
      exact False.elim (zero.elim hp hy)
    · intro _ hp hy
      exact False.elim (zero.elim hp hy)
  -- All three colors are distinct. With a color-zero hole, the other marks
  -- determine which of the two colors can be left free.
  by_cases hy : C y = 0
  · have hu : C u ≠ 0 := fun e => yu (hy.trans e.symm)
    have hv : C v ≠ 0 := fun e => yv (hy.trans e.symm)
    by_cases bad : ∃ r, R r ∧ C r ≠ C v
    · obtain ⟨r, rr, rv⟩ := bad
      have rn := (hr r rr).2.2.1
      have ru : C r = C u := by omega
      exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, plain v u (Ne.symm yv) (Or.inr hy),
        fun _ s rs => (hs hu hv s r rs rr).trans ru⟩
    · refine ⟨u, v, Or.inl ⟨rfl, rfl⟩, plain u v (Ne.symm yu) (Or.inr hy), ?_⟩
      intro _ r rr
      by_contra rv
      exact bad ⟨r, rr, rv⟩
  -- When a mark survives, its color excludes a marked hole by uniqueness.
  -- Otherwise keep the zero endpoint, which also works if the hole is marked.
  have zeroSide (p q : Fin m) (hp : C p = 0) (py : C p ≠ C y) (qy : C q ≠ C y) :
      good p q ∨ good q p := by
    by_cases ex : ∃ r, R r
    · obtain ⟨r, rr⟩ := ex
      obtain ⟨mr, ne, _, col⟩ := hr r rr
      have ny : ¬ M y := fun my => ne (uniq r y mr my (col hy))
      right
      refine ⟨⟨⟨qy, fun _ _ _ => ny⟩, ?_⟩, ?_⟩
      · intro hn
        exact False.elim (hn hp)
      · intro hn
        exact False.elim (hn hp)
    · exact Or.inl ⟨plain p q py (Or.inl hp), fun _ r rr => False.elim (ex ⟨r, rr⟩)⟩
  have cases' : good u v ∨ good v u := by
    have hz : C u = 0 ∨ C v = 0 := by omega
    rcases hz with hu | hv
    · exact zeroSide u v hu (Ne.symm yu) (Ne.symm yv)
    · exact (zeroSide v u hv (Ne.symm yv) (Ne.symm yu)).symm
  rcases cases' with huv | hvu
  · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, huv⟩
  · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, hvu⟩

end SubsidyCut

namespace SubsidyCut
open Finset

lemma budget {m n : ℕ} (C : Fin m → Fin 3) (x : Fin m) (σ : Fin m → Fin n)
    (k a : Fin n) (y : Fin m) (_hka : k ≠ a)
    (hk : bundle_of σ k = {x}) (ha : bundle_of σ a = {y})
    (hh : n ≤ (Finset.univ.filter fun t => t ≠ x ∧ C t = 0).card + 3)
    (hp : ∀ j, j ≠ k → j ≠ a → ∃ u v, bundle_of σ j = {u,v} ∧ C u ≠ C v)
    (b : Fin n) (hb : b ≠ k) (_hba : b ≠ a)
    (hi : ∀ t ∈ bundle_of σ b, C t ≠ 0) :
    ∀ j, j ≠ k → j ≠ a → j ≠ b → (∀ t ∈ bundle_of σ j, C t ≠ 0) →
    ∀ l, l ≠ k → l ≠ a → l ≠ b → (∀ t ∈ bundle_of σ l, C t ≠ 0) → j = l := by
  intro j hjk hja hjb hj l hlk hla hlb hl
  by_contra hjl
  let S := univ.filter fun t => t ≠ x ∧ C t = 0
  change n ≤ S.card + 3 at hh
  have own (t : Fin m) (r : Fin n) (e : σ t = r) : t ∈ bundle_of σ r :=
    mem_filter.mpr ⟨mem_univ _, e⟩
  have avoid (t : Fin m) (ht : t ∈ S) : σ t ≠ k := by
    intro e
    have ht' := own t k e
    rw [hk, mem_singleton] at ht'
    exact (mem_filter.mp ht).2.1 ht'
  have inj : Set.InjOn σ (↑S : Set (Fin m)) := by
    intro u hu v hv e
    change u ∈ S at hu
    change v ∈ S at hv
    have hu' := own u (σ u) rfl
    have hv' := own v (σ u) e.symm
    by_cases h : σ u = a
    · rw [h, ha, mem_singleton] at hu' hv'
      exact hu'.trans hv'.symm
    obtain ⟨p,q,hpq,hne⟩ := hp (σ u) (avoid u hu) h
    have hc : C u = C v := (mem_filter.mp hu).2.2.trans (mem_filter.mp hv).2.2.symm
    rw [hpq, mem_insert, mem_singleton] at hu' hv'
    rcases hu' with hup | huq <;> rcases hv' with hvp | hvq
    · exact hup.trans hvp.symm
    · exact (hne (by rw [← hup, ← hvq]; exact hc)).elim
    · exact (hne (by rw [← hvp, ← huq]; exact hc.symm)).elim
    · exact huq.trans hvq.symm
  have miss (r : Fin n) (hr : ∀ t ∈ bundle_of σ r, C t ≠ 0) : r ∉ S.image σ := by
    intro h
    obtain ⟨t,ht,e⟩ := mem_image.mp h
    exact hr t (own t r e) (mem_filter.mp ht).2.2
  have mk : k ∉ S.image σ := by
    intro h
    obtain ⟨t,ht,e⟩ := mem_image.mp h
    exact avoid t ht e
  have mb : b ∉ insert k (S.image σ) := by simp [hb, miss b hi]
  have mj : j ∉ insert b (insert k (S.image σ)) := by simp [hjb, hjk, miss j hj]
  have ml : l ∉ insert j (insert b (insert k (S.image σ))) := by
    simp [Ne.symm hjl, hlb, hlk, miss l hl]
  have bound := card_le_univ (insert l (insert j (insert b (insert k (S.image σ)))))
  rw [card_insert_of_notMem ml, card_insert_of_notMem mj, card_insert_of_notMem mb,
    card_insert_of_notMem mk, card_image_of_injOn inj, Fintype.card_fin] at bound
  omega

end SubsidyCut
namespace SubsidyCut
open Finset
variable {m n : ℕ} (C : Fin m → Fin 3) (M : Fin m → Prop) (x : Fin m) (k : Fin n)

def state (σ : Fin m → Fin n) (a : Fin n) : Prop :=
  k ≠ a ∧ bundle_of σ k = {x} ∧ ∃ y, bundle_of σ a = {y} ∧
    ∀ j, j ≠ k → j ≠ a → ∃ u v, bundle_of σ j = {u,v} ∧ fits C M y u v

lemma transfer (uniq : ∀ r s, M r → M s → C r = C s → r = s)
    (hh : n ≤ (Finset.univ.filter fun t => t ≠ x ∧ C t = 0).card + 3)
    (σ : Fin m → Fin n) (a : Fin n) (h : state C M x k σ a)
    (b : Fin n) (hb : b ≠ k) (hba : b ≠ a) :
    ∃ e, σ e = b ∧ state C M x k (Function.update σ e a) b := by
  classical
  obtain ⟨hka,hk,y,ha,hp⟩ := h
  obtain ⟨u,v,hbuv,fit⟩ := hp b hb hba
  have hy : σ y = a := (mem_filter.mp (show y ∈ bundle_of σ a by simp [ha])).2
  let R := fun r => ∃ j, j ≠ k ∧ j ≠ a ∧ j ≠ b ∧
    (∀ t ∈ bundle_of σ j, C t ≠ 0) ∧ r ∈ bundle_of σ j ∧ M r
  have hr : ∀ r, R r → M r ∧ r ≠ y ∧ C r ≠ 0 ∧ (C y ≠ 0 → C r = C y) := by
    rintro r ⟨j,jk,ja,_,h0,hj,hm⟩
    have hjr : σ r = j := (mem_filter.mp hj).2
    refine ⟨hm,fun eq => ja (hjr.symm.trans ((congrArg σ eq).trans hy)), h0 r hj,?_⟩
    intro cy
    obtain ⟨p,q,pq,f⟩ := hp j jk ja
    obtain ⟨f1,f2⟩ := f.2 cy (h0 p (by simp [pq])) (h0 q (by simp [pq]))
    rw [pq,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact f1 hm
    · exact f2 hm
  have hs : C u ≠ 0 → C v ≠ 0 → ∀ r s, R r → R s → C r = C s := by
    rintro hu hv r s ⟨j,jk,ja,jb,j0,hj,mr⟩ ⟨l,lk,la,lb,l0,hl,ms⟩
    have diff : ∀ i, i ≠ k → i ≠ a → ∃ p q, bundle_of σ i = {p,q} ∧ C p ≠ C q := by
      intro i ik ia
      obtain ⟨p,q,pq,f⟩ := hp i ik ia
      exact ⟨p,q,pq,f.1.1⟩
    have inside : ∀ t ∈ bundle_of σ b, C t ≠ 0 := by
      simp only [hbuv,mem_insert,mem_singleton]
      rintro t (rfl|rfl) <;> assumption
    have eq := budget C x σ k a y hka hk ha hh diff b hb hba inside j jk ja jb j0 l lk la lb l0
    subst l
    obtain ⟨p,q,pq,f⟩ := hp j jk ja
    have inc := f.1.2 (j0 p (by simp [pq])) (j0 q (by simp [pq]))
    rw [pq,mem_insert,mem_singleton] at hj hl
    rcases hj with rfl|rfl <;> rcases hl with eq|eq <;> subst s
    · rfl
    · exact (inc mr ms).elim
    · exact (inc ms mr).elim
    · rfl
  obtain ⟨p,q,mv,newfit,allow⟩ := pivot C M y u v R fit hr hs uniq
  have pair : bundle_of σ b = {p,q} ∧ C p ≠ C q := by
    rw [hbuv]
    rcases mv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,fit.1.1⟩
    · exact ⟨Finset.pair_comm _ _,fit.1.1.symm⟩
  have hpq : p ≠ q := fun h => pair.2 (congrArg C h)
  have he : σ p = b := (mem_filter.mp (show p ∈ bundle_of σ b by simp [pair.1])).2
  let τ := Function.update σ p a
  have same (j : Fin n) (jb : j ≠ b) (ja : j ≠ a) : bundle_of τ j = bundle_of σ j := by
    ext t
    by_cases eq : t = p <;> simp [τ,bundle_of,eq,he,jb.symm,ja.symm]
  have aa : bundle_of τ a = {p,y} := by
    rw [← ha]
    ext t
    by_cases eq : t = p <;> simp [τ,bundle_of,eq]
  have bb : bundle_of τ b = {q} := by
    have old : bundle_of τ b = (bundle_of σ b).erase p := by
      ext t
      by_cases eq : t = p <;> simp [τ,bundle_of,eq,hba.symm]
    rw [old,pair.1]
    simp [hpq]
  refine ⟨p,he,hb.symm,(same k hb.symm hka).trans hk,q,bb,?_⟩
  intro j jk jb
  by_cases ja : j = a
  · subst j
    exact ⟨p,y,aa,newfit⟩
  obtain ⟨s,t,st,f⟩ := hp j jk ja
  refine ⟨s,t,(same j jb ja).trans st,f.1,?_⟩
  intro cq cs ct
  have ht : ∀ r ∈ bundle_of σ j, C r ≠ 0 := by
    simp only [st,mem_insert,mem_singleton]
    rintro r (rfl|rfl) <;> assumption
  exact ⟨fun ms => allow cq s ⟨j,jk,ja,jb,ht,by simp [st],ms⟩,
    fun mt => allow cq t ⟨j,jk,ja,jb,ht,by simp [st],mt⟩⟩
end SubsidyCut

theorem monotone_goods_one_dollar_subsidy_two_short_cut {m n : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (hv : ∀ i, i ≠ z → is_monotone_valuation (v i) ∧ v i ∅ = 0 ∧
      ∀ (S : Finset (Fin m)) e, v i (insert e S) - v i S ≤ 1)
    (x : Fin m) (C : Fin m → Fin 3) (M : Fin m → Prop)
    (uniq : ∀ r s, M r → M s → C r = C s → r = s)
    (hh : n ≤ (Finset.univ.filter fun t => t ≠ x ∧ C t = 0).card + 3) :
    let allowed := fun u w => C u ≠ C w ∧ (C u ≠ 0 → C w ≠ 0 → M u → ¬ M w)
    (∀ i, i ≠ z → ∀ u w, u ≠ x → w ≠ x → allowed u w →
      v i {u,w} ≤ v i {x} + 1 ∧
      ∀ r s, r ≠ x → s ≠ x → allowed r s → v i {u,w} ≤ v i {r,s} + 1) →
    (∃ (σ : Fin m → Fin n) (k a : Fin n) (y : Fin m), k ≠ a ∧
      bundle_of σ k = {x} ∧ bundle_of σ a = {y} ∧
      ∀ j, j ≠ k → j ≠ a → ∃ u w, bundle_of σ j = {u,w} ∧ allowed u w ∧
        (C y ≠ 0 → C u ≠ 0 → C w ≠ 0 →
          (M u → C u = C y) ∧ (M w → C w = C y))) →
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ),
      is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
  intro allowed hvalues start
  obtain ⟨σ₀,k,a₀,y₀,hka₀,hk₀,ha₀,other⟩ := start
  have init : SubsidyCut.state C M x k σ₀ a₀ := ⟨hka₀,hk₀,y₀,ha₀,other⟩
  apply monotone_goods_one_dollar_subsidy_switch_family v z (fun i hi => (hv i hi).2.2)
    (SubsidyCut.state C M x k) ⟨σ₀,a₀,init⟩
  rintro σ a st b c ⟨i,hi,risk⟩
  obtain ⟨hka,hk,y,ha,hp⟩ := (show SubsidyCut.state C M x k σ a from st)
  have one (t : Fin m) : v i {t} ≤ v i (bundle_of σ c) + 1 := by
    have step := (hv i hi).2.2 ∅ t
    rw [show insert t (∅ : Finset (Fin m)) = {t} by simp] at step
    have low := (hv i hi).1.2 ∅ (bundle_of σ c) (Finset.empty_subset _)
    linarith only [step,low]
  have bk : b ≠ k := by
    rintro rfl
    rw [hk] at risk
    exact (not_lt.mpr (one x)) risk
  have ba : b ≠ a := by
    rintro rfl
    rw [ha] at risk
    exact (not_lt.mpr (one y)) risk
  have outside (j : Fin n) (jk : j ≠ k) (u w : Fin m) (e : bundle_of σ j = {u,w}) :
      u ≠ x ∧ w ≠ x := by
    have s : σ x = k := (Finset.mem_filter.mp (show x ∈ bundle_of σ k by simp [hk])).2
    have no : x ∉ bundle_of σ j := fun h => jk ((Finset.mem_filter.mp h).2.symm.trans s)
    rw [e] at no
    exact ⟨fun h => no (by simp [h]),fun h => no (by simp [h])⟩
  obtain ⟨u,w,buw,f⟩ := hp b bk ba
  have out := outside b bk u w buw
  have val := hvalues i hi u w out.1 out.2 f.1
  rw [buw] at risk
  have ca : c = a := by
    by_contra n
    by_cases ck : c = k
    · rw [ck,hk] at risk
      exact (not_lt.mpr val.1) risk
    obtain ⟨r,s,crs,g⟩ := hp c ck n
    have out' := outside c ck r s crs
    rw [crs] at risk
    exact (not_lt.mpr (val.2 r s out'.1 out'.2 g.1)) risk
  exact ⟨fun j _ => by rw [ca],SubsidyCut.transfer C M x k uniq hh σ a st b bk ba⟩
