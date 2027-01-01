import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwoHelperReserveCut
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_failure_forces_outside_objection

Topic: fair_division   Node: d27f6848e354

Provenance: helper lemma. OP-7, IN-3744. Necessary obstruction for efx_nonsingleton_holder_slack and efx_singleton_holder_slack after decreasing the specified column. Extend the maximization in finite_matching_marked_collision and restrict the cut in efx_two_helper_reserve_cut. See pair-cut.md and controls 98073, 98075.

Consider strictly positive additive values, no complete EFX allocation, and a set T contained in some vacant slot when all but one agent are EFX-seated. There is an inclusion-maximal vacancy A containing T in a matching of this kind. The omitted p and an agent q seated at Z both reject A and both attain their maximum over all single deletions on Z. Choose any goods x and y of Z realizing these maxima for p and q respectively. If all remaining agents at their original bundles cover all deletions from both A+x and A+y, then each choice of cutter h among p,q with its corresponding removed good z admits a partition P,Q of A union Z with the following properties. P contains D=Z minus z, Q contains z, the cutter values the extra portion P minus D below z, both parts cover all original deletions for h and are EFX against each other for h, and some agent outside p,q at her original payment objects to a deletion from P.
-/

set_option maxHeartbeats 800000
namespace EfxVacancyMark
open Finset EfxTwin EfxReserveCut
variable {m n : ℕ}
variable {u : Fin n → Fin m → ℝ} {p q : Fin n} {σ : Fin m → Fin n}

def Miss (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (p : Fin n) :=
  ∀ i, i ≠ p → Good u σ i (X σ i)
def Peak (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (i j : Fin n) :=
  ∃ x ∈ X σ j, Good u σ i ((X σ j).erase x)

lemma best (hu : ∀ i x, 0 < u i x) {i : Fin n} (bad : ¬ Good u σ i (X σ p)) :
    ∃ j, j ≠ p ∧ Peak u σ i j := by
  classical
  unfold Good Pass at bad
  push Not at bad
  obtain ⟨a,x,hx,h⟩ := bad
  let F := univ.filter (fun z : Fin n × Fin m => z.2 ∈ X σ z.1)
  obtain ⟨⟨j,y⟩,hy,maxi⟩ := F.exists_max_image (fun z => Row u i ((X σ z.1).erase z.2))
    ⟨(a,x),mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have top : Good u σ i ((X σ j).erase y) :=
    fun b z hz => maxi (b,z) (mem_filter.mpr ⟨mem_univ _,hz⟩)
  refine ⟨j,?_,y,(mem_filter.mp hy).2,top⟩
  intro e
  subst j
  exact h.not_ge ((top a x hx).trans ((sm (hu i)).monotone (erase_subset _ _)))

lemma peakGood (hu : ∀ i x, 0 < u i x) {i j : Fin n} (h : Peak u σ i j) :
    Good u σ i (X σ j) := by
  obtain ⟨x,_,t⟩ := h
  exact fun b y hy => (t b y hy).trans ((sm (hu i)).monotone (erase_subset _ _))

lemma turn (miss : Miss u σ p) (v : Good u σ p (X σ q)) :
    Miss u (fun x => (Equiv.swap p q).symm (σ x)) q := by
  intro i iq j
  unfold X
  rw [bundle_of_permute_agents,bundle_of_permute_agents]
  by_cases ip : i = p
  · rw [ip,Equiv.swap_apply_left]
    exact v _
  rw [Equiv.swap_apply_of_ne_of_ne ip iq]
  exact miss i ip _

lemma liftPeak (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : Peak u σ i (π j)) :
    Peak u (fun x => π.symm (σ x)) i j := by
  obtain ⟨x,hx,mx⟩ := h
  unfold Peak X
  rw [bundle_of_permute_agents]
  refine ⟨x,hx,?_⟩
  intro l
  unfold X
  rw [bundle_of_permute_agents]
  exact mx _

lemma reject (no : ¬ ∃ ρ, is_efx_goods u ρ) (e : Miss u σ p) :
    ¬ Good u σ p (X σ p) := by
  intro a
  apply no
  refine ⟨σ,?_⟩
  intro i j _
  by_cases ip : i = p
  · subst i; exact a j
  exact e i ip j

def TopVac (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (p : Fin n) :=
  ∀ ρ h, Miss u ρ h → X σ p ⊆ X ρ h → (X ρ h).card ≤ (X σ p).card

lemma collision (hu : ∀ i x, 0 < u i x) (no : ¬ ∃ ρ, is_efx_goods u ρ)
    {T : Bag m} (ex : ∃ ρ h, Miss u ρ h ∧ T ⊆ X ρ h) :
    ∃ (σ : Fin m → Fin n) (p q : Fin n), p ≠ q ∧ Miss u σ p ∧ T ⊆ X σ p ∧ TopVac u σ p ∧
      Peak u σ p q ∧ Peak u σ q q ∧ ¬ Good u σ p (X σ p) ∧ ¬ Good u σ q (X σ p) := by
  classical
  obtain ⟨ρ,h,e⟩ := ex
  let F := univ.filter (fun z : (Fin m → Fin n) × Fin n => Miss u z.1 z.2 ∧ T ⊆ X z.1 z.2)
  obtain ⟨⟨ν,a⟩,ha,m⟩ := F.exists_max_image (fun z => (X z.1 z.2).card)
    ⟨(ρ,h),mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨es,ts⟩ := (mem_filter.mp ha).2
  have ma : TopVac u ν a := fun τ k w s => m (τ,k) (mem_filter.mpr ⟨mem_univ _,w,ts.trans s⟩)
  let G := (univ : Finset (Fin n)).powerset.filter fun M =>
    ∃ τ b, Miss u τ b ∧ T ⊆ X τ b ∧ TopVac u τ b ∧ ∀ i ∈ M, i ≠ b ∧ Peak u τ i i
  obtain ⟨M,hm,hmax⟩ := G.exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),ν,a,es,ts,ma,by simp⟩⟩
  obtain ⟨σ,p,t,ss,v,w⟩ := (mem_filter.mp hm).2
  obtain ⟨q,qp,c⟩ := best hu (reject no t)
  have y := turn t (peakGood hu c)
  let π := Equiv.swap p q
  let τ := fun x => π.symm (σ x)
  have eq : X τ q = X σ p := (bundle_of_permute_agents σ π q).trans
    (by rw [show π q = p from Equiv.swap_apply_right _ _])
  refine ⟨σ,p,q,qp.symm,t,ss,v,c,?_,reject no t,?_⟩
  · by_contra bad
    have nq : q ∉ M := fun z => bad (w _ z).2
    have np : p ∉ M := fun z => (w _ z).1 rfl
    have add : insert p M ∈ G := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),τ,q,y,eq.symm ▸ ss,?_,?_⟩
      · intro ρ i g
        rw [eq]
        exact v ρ i g
      · intro i hi
        rcases mem_insert.mp hi with rfl|z
        · refine ⟨qp.symm,liftPeak π ?_⟩
          simpa only [π,Equiv.swap_apply_left] using c
        · have iq : i ≠ q := fun l => nq (l ▸ z)
          refine ⟨iq,liftPeak π ?_⟩
          rw [show π i = i from Equiv.swap_apply_of_ne_of_ne (w i z).1 iq]
          exact (w i z).2
    exact (card_lt_card (ssubset_insert np)).not_ge (hmax _ add)
  · intro b
    apply reject no y
    change Good u τ q (X τ q)
    rw [eq]
    intro j
    unfold X τ
    rw [bundle_of_permute_agents]
    exact b _

lemma falls {j : Fin n}
    (bad : ¬ Good u σ j (X σ p)) {B : Bag m} (g : Good u σ j B) :
    Row u j (X σ p) < Row u j B := by
  by_contra! t
  exact bad fun k x hx => (g k x hx).trans t

def Clear (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (p q : Fin n) (Y : Bag m) :=
  ∀ i, i ≠ p → i ≠ q → Pass (u i) (X σ i) Y

lemma enlarge (pq : p ≠ q) (hu : ∀ i x, 0 < u i x)
    (miss : Miss u σ p) (top : TopVac u σ p)
    (j : Fin n) (hj : j = p ∨ j = q) (x) (hx : x ∈ X σ q)
    (d : Good u σ j ((X σ q).erase x)) (safe : Clear u σ p q (insert x (X σ p))) :
    Row u j ((X σ q).erase x) < Row u j (insert x (X σ p)) := by
  by_contra! t
  obtain ⟨ρ,a,b,c⟩ := recut pq (Split.move ⟨sep σ pq,rfl⟩ hx)
  have z : Good u ρ j (X ρ q) := by
    intro l
    rw [b]
    by_cases lp : l = p
    · rw [lp,a]; exact pass_le (hu j) t
    by_cases lq : l = q
    · rw [lq,b]; exact pass_le (hu j) le_rfl
    rw [c _ lp lq]; exact d l
  have reg (i) (ip : i ≠ p) (iq : i ≠ q) : Good u ρ i (X ρ i) := by
    intro l
    rw [c _ ip iq]
    by_cases lp : l = p
    · rw [lp,a]; exact safe i ip iq
    by_cases lq : l = q
    · rw [lq,b]; exact pass_shrink (hu i) (miss i ip q) (Subset.refl _) (erase_subset _ _)
    rw [c _ lp lq]; exact miss i ip l
  have grow : (X σ p).card < (X ρ p).card := by
    rw [a]
    exact card_lt_card (ssubset_insert (disjoint_left.mp (sep σ pq).symm hx))
  rcases hj with hj|hj
  · subst j
    let π := Equiv.swap p q
    let ν := fun x => π.symm (ρ x)
    have n : Miss u ν q := by
      intro i iq l
      unfold X ν
      rw [bundle_of_permute_agents,bundle_of_permute_agents]
      by_cases e : i = p
      · rw [e,show π p = q from Equiv.swap_apply_left _ _]; exact z _
      rw [show π i = i from Equiv.swap_apply_of_ne_of_ne e iq]; exact reg i e iq _
    have r := top ν q n
    unfold X ν at r
    rw [bundle_of_permute_agents,show π q = p from Equiv.swap_apply_right _ _] at r
    exact grow.not_ge (r (by change X σ p ⊆ X ρ p; rw [a]; exact subset_insert _ _))
  · subst j
    apply grow.not_ge
    apply top ρ p _ (by rw [a]; exact subset_insert _ _)
    intro i ip
    by_cases e : i = q
    · subst i; exact z
    exact reg i ip e

lemma restricted {A Z : Bag m} {f : Fin m → ℝ} {x}
    (pos : ∀ y, 0 < f y) (ds : Disjoint A Z) (hx : x ∈ Z)
    (cheap : Pass f (Z.erase x) Z)
    (lo : EfxTwin.V f A < EfxTwin.V f (Z.erase x)) (hi : EfxTwin.V f (Z.erase x) < EfxTwin.V f (insert x A)) :
    ∃ P Q, Split (A ∪ Z) P Q ∧ Z.erase x ⊆ P ∧ x ∈ Q ∧
      EfxTwin.V f (Z.erase x) ≤ EfxTwin.V f P ∧ EfxTwin.V f (Z.erase x) ≤ EfxTwin.V f Q ∧
      Pass f P Q ∧ Pass f Q P ∧ EfxTwin.V f (P \ (Z.erase x)) < f x := by
  classical
  let D := Z.erase x
  let d := EfxTwin.V f D
  let F := univ.filter fun z : Bag m × Bag m => Split (A ∪ Z) z.1 z.2 ∧ D ⊆ z.1 ∧ x ∈ z.2
  have init : Split (A ∪ Z) D (insert x A) := (Split.move ⟨ds,rfl⟩ hx).rev
  have ne : (D, insert x A) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,init,Subset.refl _,mem_insert_self _ _⟩
  obtain ⟨⟨P,Q⟩,hP,opt⟩ := F.exists_max_image (fun z => min (EfxTwin.V f z.1) (EfxTwin.V f z.2))
    ⟨_,ne⟩
  have bd (R T) (t : Split (A ∪ Z) R T) (sub : D ⊆ R) (xt : x ∈ T) :
      min (EfxTwin.V f R) (EfxTwin.V f T) ≤ min (EfxTwin.V f P) (EfxTwin.V f Q) :=
    opt (R,T) (mem_filter.mpr ⟨mem_univ _,t,sub,xt⟩)
  have h : d ≤ min (EfxTwin.V f P) (EfxTwin.V f Q) :=
    (le_min le_rfl hi.le).trans (bd D _ init (Subset.refl _) (mem_insert_self _ _))
  have hp : d ≤ EfxTwin.V f P := h.trans (min_le_left _ _)
  have hq : d ≤ EfxTwin.V f Q := h.trans (min_le_right _ _)
  obtain ⟨cut,sub,xq⟩ : Split (A ∪ Z) P Q ∧ D ⊆ P ∧ x ∈ Q := (mem_filter.mp hP).2
  have total : EfxTwin.V f P + EfxTwin.V f Q = d + EfxTwin.V f A + f x := by
    rw [cut.sum,← init.sum]
    have ax : EfxTwin.V f (insert x A) = f x + EfxTwin.V f A :=
      sum_insert (disjoint_left.mp ds.symm hx)
    rw [ax]
    unfold d
    ring
  change EfxTwin.V f A < d at lo
  refine ⟨P,Q,cut,sub,xq,hp,hq,?_,?_,?_⟩
  · intro y hy
    by_cases eq : y = x
    · subst y
      unfold EfxTwin.V at hp hq total lo ⊢
      rw [additive_valuation_erase_of_mem _ _ _ hy]
      linarith
    by_contra! larger
    have gain : EfxTwin.V f P < EfxTwin.V f (insert y P) := sm pos (ssubset_insert (disjoint_left.mp cut.1.symm hy))
    exact (lt_min gain larger).not_ge ((bd _ _ (cut.move hy)
      (sub.trans (subset_insert _ _)) (mem_erase.mpr ⟨Ne.symm eq,xq⟩)).trans (min_le_left _ _))
  · intro y hy
    by_cases yd : y ∈ D
    · have z : y ∈ Z := (mem_erase.mp yd).2
      have le := cheap y z
      unfold EfxTwin.V at le
      rw [additive_valuation_erase_of_mem _ _ _ z,additive_valuation_erase_of_mem _ _ _ hx] at le
      unfold EfxTwin.V at hp hq total lo ⊢
      rw [additive_valuation_erase_of_mem _ _ _ hy]
      linarith
    by_contra! larger
    have gain : EfxTwin.V f Q < EfxTwin.V f (insert y Q) := sm pos (ssubset_insert (disjoint_left.mp cut.1 hy))
    exact (lt_min larger gain).not_ge ((bd _ _ (cut.rev.move hy).rev
      (subset_erase.mpr ⟨sub,yd⟩) (mem_insert_of_mem xq)).trans (min_le_right _ _))
  · have s : EfxTwin.V f (P \ D) + EfxTwin.V f D = EfxTwin.V f P := sum_sdiff sub
    change EfxTwin.V f (P \ D) + d = EfxTwin.V f P at s
    change EfxTwin.V f (P \ D) < f x
    linarith

def Blocked (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (p q h : Fin n) (x : Fin m) :=
  ∃ P Q, Split (X σ p ∪ X σ q) P Q ∧ (X σ q).erase x ⊆ P ∧ x ∈ Q ∧
    Row u h (P \ (X σ q).erase x) < u h x ∧
    Good u σ h P ∧ Good u σ h Q ∧ Pass (u h) P Q ∧ Pass (u h) Q P ∧
    ¬ Clear u σ p q P

lemma block (pq : p ≠ q) (hu : ∀ i x, 0 < u i x) (no : ¬ ∃ ρ, is_efx_goods u ρ)
    (t : Miss u σ p) {h k : Fin n} (alt : h = p ∧ k = q ∨ h = q ∧ k = p)
    (bad : ¬ Good u σ h (X σ p))
    {x y : Fin m} (hx : x ∈ X σ q) (hy : y ∈ X σ q)
    (gx : Good u σ h ((X σ q).erase x)) (gy : Good u σ k ((X σ q).erase y))
    (sx : Clear u σ p q (insert x (X σ p)))
    (ax : Row u h ((X σ q).erase x) < Row u h (insert x (X σ p)))
    (ay : Row u k ((X σ q).erase y) < Row u k (insert y (X σ p))) :
    Blocked u σ p q h x := by
  obtain ⟨P,Q,d,sub,xq,l,r,f,g,z⟩ :=
    restricted (hu h) (sep σ pq) hx (gx q) (falls bad gx) ax
  have a : Good u σ h P := fun i t ht => (gx i t ht).trans l
  have b : Good u σ h Q := fun i t ht => (gx i t ht).trans r
  refine ⟨P,Q,d,sub,xq,z,a,b,f,g,?_⟩
  intro cp
  have cq : Clear u σ p q Q := by
    have s : Q ⊆ insert x (X σ p) := by
      intro y hy
      have v : y ∈ X σ p ∪ X σ q := by rw [← d.2]; exact mem_union_right _ hy
      by_cases e : y = x
      · exact mem_insert.mpr (Or.inl e)
      refine mem_insert_of_mem ?_
      exact (mem_union.mp v).resolve_right (fun j =>
        disjoint_left.mp d.1 (sub (mem_erase.mpr ⟨e,j⟩)) hy)
    exact fun i ip iq => pass_shrink (hu i) (sx i ip iq) (Subset.refl _) s
  have total : 2 * Row u k ((X σ q).erase y) < Row u k P + Row u k Q := by
    have c : Split (X σ p ∪ X σ q) (insert y (X σ p)) ((X σ q).erase y) :=
      Split.move ⟨sep σ pq,rfl⟩ hy
    have v : Row u k P + Row u k Q =
        Row u k (insert y (X σ p)) + Row u k ((X σ q).erase y) :=
      (d.sum _).trans (c.sum _).symm
    linarith
  have endgame {L R : Bag m} (e : Split (X σ p ∪ X σ q) L R)
      (cl : Clear u σ p q L) (cr : Clear u σ p q R)
      (hl : Good u σ h L) (fl : Pass (u h) L R)
      (kr : Row u k L ≤ Row u k R) (sk : Row u k ((X σ q).erase y) < Row u k R) :
      False := by
    have th : Takes u σ p q h L R := ⟨fl,fun i _ _ => hl i⟩
    have tk : Takes u σ p q k R L := ⟨pass_le (hu k) kr,fun i _ _ x hx => (gy i x hx).trans sk.le⟩
    have win {C D} (cut : Split (X σ p ∪ X σ q) C D)
        (c1 : Clear u σ p q C) (c2 : Clear u σ p q D)
        (u1 : Takes u σ p q p C D) (u2 : Takes u σ p q q D C) : False := by
      obtain ⟨ρ,v,w,r⟩ := recut pq cut
      apply no
      refine ⟨ρ,?_⟩
      intro i j ij
      change Pass (u i) (X ρ i) (X ρ j)
      by_cases ip : i = p
      · subst i
        rw [v]
        by_cases jq : j = q
        · rw [jq,w]; exact u1.1
        rw [r _ ij.symm jq]; exact u1.2 _ ij.symm jq
      by_cases iq : i = q
      · subst i
        rw [w]
        by_cases jp : j = p
        · rw [jp,v]; exact u2.1
        rw [r _ jp ij.symm]; exact u2.2 _ jp ij.symm
      rw [r _ ip iq]
      by_cases jp : j = p
      · rw [jp,v]; exact c1 i ip iq
      by_cases jq : j = q
      · rw [jq,w]; exact c2 i ip iq
      rw [r _ jp jq]; exact t i ip j
    rcases alt with ⟨l,r⟩|⟨l,r⟩
    · subst h; subst k; exact win e cl cr th tk
    · subst h; subst k; exact win e.rev cr cl tk th
  rcases le_total (Row u k P) (Row u k Q) with cost|cost
  · exact endgame d cp cq a f cost (by linarith)
  · exact endgame d.rev cq cp b g cost (by linarith)

end EfxVacancyMark

theorem efx_failure_forces_outside_objection {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 < u i x) (T : Finset (Fin m))
    (start : ∃ ρ h, T ⊆ bundle_of ρ h ∧ ∀ i, i ≠ h → efx_seated u ρ i)
    (no : ¬ ∃ ρ, is_efx_goods u ρ) :
    let v := fun i => additive_valuation (u i)
    let pass := fun i (U W : Finset (Fin m)) => ∀ x ∈ W, v i (W.erase x) ≤ v i U
    ∃ (σ : Fin m → Fin n) (p q : Fin n),
      let X := bundle_of σ
      let A := X p
      let Z := X q
      let good := fun i U => ∀ j, pass i U (X j)
      let clear := fun Y => ∀ i, i ≠ p → i ≠ q → pass i (X i) Y
      let block := fun h x => ∃ P Q, Disjoint P Q ∧ P ∪ Q = A ∪ Z ∧
        Z.erase x ⊆ P ∧ x ∈ Q ∧ v h (P \ (Z.erase x)) < u h x ∧
        good h P ∧ good h Q ∧ pass h P Q ∧ pass h Q P ∧ ¬ clear P
      p ≠ q ∧ T ⊆ A ∧ (∀ i, i ≠ p → efx_seated u σ i) ∧
      (∀ ρ h, (∀ i, i ≠ h → efx_seated u ρ i) → A ⊆ bundle_of ρ h →
        (bundle_of ρ h).card ≤ A.card) ∧
      ¬ good p A ∧ ¬ good q A ∧
      (∃ x ∈ Z, good p (Z.erase x)) ∧ (∃ y ∈ Z, good q (Z.erase y)) ∧
      ∀ x ∈ Z, ∀ y ∈ Z, good p (Z.erase x) → good q (Z.erase y) →
        clear (insert x A) → clear (insert y A) → block p x ∧ block q y := by
  have miss (ρ h) (a : ∀ i, i ≠ h → efx_seated u ρ i) : EfxVacancyMark.Miss u ρ h := by
    intro i ih j
    by_cases ij : i = j
    · subst j; exact EfxTwin.pass_le (hu i) le_rfl
    exact a i ih j ij
  obtain ⟨ρ,h,s,c⟩ := start
  obtain ⟨σ,p,q,pq,t,ss,w,d,e,bp,bq⟩ :=
    EfxVacancyMark.collision hu no (T := T) ⟨ρ,h,miss _ _ c,s⟩
  refine ⟨σ,p,q,pq,ss,fun i ip j _ => t i ip j,
    fun ν l z => w ν l (miss ν l z),bp,bq,d,e,?_⟩
  intro x hx y hy dx dy a b
  have ax := EfxVacancyMark.enlarge pq hu t w p (Or.inl rfl) x hx dx a
  have ay := EfxVacancyMark.enlarge pq hu t w q (Or.inr rfl) y hy dy b
  have r (i z) (k : EfxVacancyMark.Blocked u σ p q i z) :
      ∃ P Q, Disjoint P Q ∧ P ∪ Q = bundle_of σ p ∪ bundle_of σ q ∧
        (bundle_of σ q).erase z ⊆ P ∧ z ∈ Q ∧
        EfxReserveCut.Row u i (P \ (bundle_of σ q).erase z) < u i z ∧
        EfxReserveCut.Good u σ i P ∧ EfxReserveCut.Good u σ i Q ∧
        EfxTwin.Pass (u i) P Q ∧ EfxTwin.Pass (u i) Q P ∧ ¬ EfxVacancyMark.Clear u σ p q P := by
    obtain ⟨P,Q,⟨d1,d2⟩,z⟩ := k
    exact ⟨P,Q,d1,d2,z⟩
  exact ⟨r p x (EfxVacancyMark.block pq hu no t (Or.inl ⟨rfl,rfl⟩) bp hx hy dx dy a ax ay),
    r q y (EfxVacancyMark.block pq hu no t (Or.inr ⟨rfl,rfl⟩) bq hy hx dy dx b ay ax)⟩
