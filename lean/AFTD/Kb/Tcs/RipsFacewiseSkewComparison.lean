import AFTD.Prelude
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.Tcs.HypercubeRipsTopBoundaryRestrict
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rips_facewise_skew_comparison

Topic: combinatorics   Node: 62e978a835e0

Provenance: helper lemma. Proposed here, OP-4251. Single coefficient specialization in the exterior representation of the double link. See state/campaigns/hypercube_rips_top_parity_basis/comparison.md.

Let X be a reflexive symmetric relation contained in another such relation Y on a finite ordered vertex set. For each Y-clique W failing to be an X-clique, suppose the maximum lengths of close-skew systems in X restricted to W and in the Y-link of W sum to less than N. The systems have mutually compatible pivots and each witness is incompatible with its own pivot and compatible with every earlier pivot. For N≥1, over every field a chain on (N+1)-vertex Y-cliques whose boundary is supported on X-cliques has a chain on (N+1)-vertex X-cliques with the same boundary.
-/

open scoped Classical
namespace RipsCompare
noncomputable section
open Finset RipsGate
variable {V U : Type*} [Fintype V] [LinearOrder V] [Fintype U] [LinearOrder U]
variable {K : Type*} [Field K]
abbrev Cx (V : Type*) := Finset V → Prop

def su (C : Cx U) (m : ℕ) (z : Finset U → K) : Prop :=
  ∀ s, z s ≠ 0 → C s ∧ s.card = m
def downward (C : Cx U) : Prop := ∀ ⦃s t⦄, C t → s ⊆ t → C s
def ac (K : Type*) [Field K] (d : ℕ) (C : Cx U) : Prop :=
  ∀ m, d < m → ∀ z : Finset U → K, su C m z → simplicial_boundary z = 0 →
    ∃ g, su C (m+1) g ∧ simplicial_boundary g = z
def del (C : Cx U) (x : U) : Cx U := fun F => C F ∧ x ∉ F
def lk (C : Cx U) (x : U) : Cx U := fun F => C (insert x F) ∧ x ∉ F

def face (E : V → V → Prop) (F : Finset V) : Prop := ∀ x ∈ F, ∀ y ∈ F, E x y
def cap (E : V → V → Prop) (U : Finset V) (d : ℕ) : Prop :=
  ∀ (k : ℕ) (v w : Fin k → V),
    (∀ i, v i ∈ U ∧ w i ∈ U) → (∀ i j, E (v i) (v j)) →
    (∀ i, ¬ E (w i) (v i)) → (∀ i j, j < i → E (w i) (v j)) → k ≤ d

def comp (X Y : V → V → Prop) (N : ℕ) : Prop :=
  ∀ W, face Y W → ¬face X W →
    ∃ a b : ℕ, a + b < N ∧ cap X W a ∧
      cap Y ((univ \ W).filter (fun x => ∀ y ∈ W, Y x y)) b
abbrev Tags (V : Type*) := V ⊕ Finset V
variable [LinearOrder (Tags V)]
def verts (s : Finset (Tags V)) : Finset V := s.toLeft
def marks (s : Finset (Tags V)) : Finset (Finset V) := s.toRight
def nested (C : Finset (Finset V)) : Prop := ∀ F ∈ C, ∀ G ∈ C, F ⊆ G ∨ G ⊆ F
def band (X Y : V → V → Prop) (W : Finset V) : Cx (Tags V) :=
  fun s => (verts s ⊆ W ∧ face X (verts s)) ∧ nested (marks s) ∧
    ∀ T ∈ marks s, W ⊂ T ∧ face Y T
def pure (E : V → V → Prop) : Cx (Tags V) :=
  fun s => face E (verts s) ∧ marks s = ∅

lemma minus (a b : Finset U → K) :
    simplicial_boundary (a - b) = simplicial_boundary a - simplicial_boundary b := by
  funext s
  simp only [simplicial_boundary,Pi.sub_apply,mul_sub]
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl (by intros; split <;> simp)

private theorem boundaryFacet (v : U) (c : Finset U → K) (s : Finset U) (hv : v ∉ s) :
    simplicial_boundary (cone v c) s = c s := by
  unfold simplicial_boundary
  rw [Finset.sum_eq_single v]
  · simp only [cone,hv, if_true,mem_insert_self,Finset.erase_insert hv]
    change sgn K v s * (sgn K v s * c s) = c s
    rw [← mul_assoc,signSq,one_mul]
  · intro w _ hw
    simp [cone,Ne.symm hw,hv]
  · simp

private theorem bd_off {v : U} {c : Finset U → K}
    (hc : ∀ t, v ∉ t → c t = 0) (h : simplicial_boundary c = 0) : c = 0 := by
  ext s
  by_cases hv : v ∈ s
  · apply cut_inj v c s hv
    have hz := congrFun h (s.erase v)
    unfold simplicial_boundary at hz
    rw [sum_eq_single v] at hz
    · exact hz
    · intro w _ hw
      rw [hc _ (by simp [Ne.symm hw])]
      simp
    · simp
  · exact hc s hv


lemma fillCone (v : U) (c : Finset U → K) (hc : simplicial_boundary c = 0) :
    simplicial_boundary (cone v c) = c := by
  apply sub_eq_zero.mp
  apply bd_off (v := v)
  · intro s hs
    simp [boundaryFacet _ _ _ hs]
  · rw [minus,hc,sub_zero]
    exact funext (simplicial_boundary_boundary _)

lemma cone_supp {C D : Cx U} {m : ℕ} {c : Finset U → K} {v : U}
    (hc : su C m c) (hl : ∀ s, C s → D (insert v s)) : su D (m+1) (cone v c) := by
  intro s hs
  have hvs : v ∈ s := by by_contra h; simp [cone,h] at hs
  have hn : c (s.erase v) ≠ 0 := by intro h; simp [cone,h] at hs
  obtain ⟨h1,h2⟩ := hc _ hn
  rw [← insert_erase hvs]
  exact ⟨hl _ h1, by rw [card_insert_of_notMem (notMem_erase _ _),h2]⟩

lemma coneCycle (K : Type*) [Field K] {C : Cx U} (v : U) (h : ∀ s, C s → C (insert v s))
    (m : ℕ) (z : Finset U → K) (hz : su C m z) (hb : simplicial_boundary z = 0) :
    ∃ g, su C (m+1) g ∧ simplicial_boundary g = z :=
  ⟨cone v z,cone_supp hz h,fillCone _ _ hb⟩

lemma bd_supp {C : Cx U} {m : ℕ} {c : Finset U → K}
    (hd : downward C) (hc : su C (m+1) c) : su C m (simplicial_boundary c) := by
  intro s hs
  obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  by_cases hv' : v ∈ s
  · simp [hv'] at hv
  have hn : c (insert v s) ≠ 0 := by intro h; simp [h] at hv
  obtain ⟨h1,h2⟩ := hc _ hn
  rw [Finset.card_insert_of_notMem hv'] at h2
  exact ⟨hd h1 (Finset.subset_insert _ _), by omega⟩

lemma ac_empty (K : Type*) [Field K] {C : Cx U} {d : ℕ}
    (h : ∀ s, C s → s = ∅) : ac K d C := by
  intro m hlt z hz hb
  have eq : z = 0 := by
    funext s
    change z s = 0
    by_contra hn
    obtain ⟨ha,hm⟩ := hz s hn
    rw [h s ha,card_empty] at hm
    omega
  exact ⟨z,by rw [eq]; intro s hs; simp at hs,hb.trans eq.symm⟩

lemma ac_cone (K : Type*) [Field K] {C : Cx U} {d : ℕ}
    (v : U) (_hc : downward C) (h : ∀ s, C s → C (insert v s)) : ac K d C := by
  intro m _ z hz hb
  exact coneCycle K v h m z hz hb

lemma reduceAway {C : Cx U} {N : ℕ} (v : U) (hc : downward C)
    (hl : ∀ z : Finset U → K, su (lk C v) N z → simplicial_boundary z = 0 →
      ∃ g, su (lk C v) (N+1) g ∧ simplicial_boundary g = z)
    (c : Finset U → K) (hs : su C (N+1) c)
    (hb : ∀ s, simplicial_boundary c s ≠ 0 → v ∉ s) :
    ∃ b, su C (N+2) b ∧ su (del C v) (N+1) (c + simplicial_boundary b) := by
  have sz : su (lk C v) N (cut v c) := by
    intro s h
    by_cases hv : v ∈ s
    · simp [cut,hv] at h
    obtain ⟨h1,h2⟩ := hs (insert v s) (by intro h';simp [cut,h'] at h)
    rw [card_insert_of_notMem hv] at h2
    exact ⟨⟨h1,hv⟩,by omega⟩
  have z : simplicial_boundary (cut v c) = 0 := by
    funext s
    have h0 : simplicial_boundary c (insert v s) = 0 :=
      Classical.byContradiction fun h => hb _ h (mem_insert_self v s)
    rw [bd_cut]
    simp [cut,h0]
  obtain ⟨u,hu,heu⟩ := hl _ sz z
  have hh : su C (N+2) (cone v u) := cone_supp hu (fun _ h => h.1)
  refine ⟨cone v u,hh,?_⟩
  have he : cut v (c + simplicial_boundary (cone v u)) = 0 := by
    funext s
    have eq := bd_cut v (cone v u) s
    rw [cut_cone _ _ (fun t ht => by by_contra h; exact (hu t h).1.2 ht),heu] at eq
    change cut v (c + simplicial_boundary (cone v u)) s = 0
    rw [show cut v (c + simplicial_boundary (cone v u)) s =
      cut v c s + cut v (simplicial_boundary (cone v u)) s by
        simp only [cut,Pi.add_apply,mul_add]; split <;> simp]
    rw [eq,neg_add_cancel]
  intro s h
  have aux : C s ∧ s.card = N+1 := by
    by_cases h' : c s = 0
    · exact bd_supp hc hh s (by simpa [h'] using h)
    · exact hs s h'
  exact ⟨⟨aux.1,fun hv => h (cut_inj _ _ _ hv (congrFun he _))⟩,aux.2⟩

lemma trim {C : Cx U} {N : ℕ} (v : U) (hc : downward C)
    (hl : ∀ z : Finset U → K, su (lk C v) N z → simplicial_boundary z = 0 →
      ∃ g, su (lk C v) (N+1) g ∧ simplicial_boundary g = z)
    (c : Finset U → K) (hs : su C (N+1) c)
    (hb : ∀ s, simplicial_boundary c s ≠ 0 → v ∉ s) :
    ∃ g, su (del C v) (N+1) g ∧ simplicial_boundary g = simplicial_boundary c := by
  obtain ⟨b,_,h⟩ := reduceAway v hc hl c hs hb
  refine ⟨_,h,?_⟩
  rw [bd_add,show simplicial_boundary (simplicial_boundary b) = 0 from
    funext (simplicial_boundary_boundary _),add_zero]

lemma ac_del (K : Type*) [Field K] {C : Cx U} {d : ℕ}
    (v : U) (hc : downward C) (hd : ac K d (del C v))
    (hl : ∀ m, d < m+1 → ∀ z : Finset U → K, su (lk C v) m z →
      simplicial_boundary z = 0 → ∃ g, su (lk C v) (m+1) g ∧ simplicial_boundary g = z) :
    ac K d C := by
  intro m hm c hs hz
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨b,hb,he⟩ := reduceAway v hc (hl m hm) c hs (by rw [hz]; simp)
    obtain ⟨g,hg,eq⟩ := hd (m+1) hm _ he (by
      rw [bd_add,hz,zero_add]
      exact funext (simplicial_boundary_boundary _))
    refine ⟨g - b,?_,?_⟩
    · intro s h
      by_cases h' : g s = 0
      · exact hb s (by intro hh; simp [h',hh] at h)
      · exact ⟨(hg s h').1.1,(hg s h').2⟩
    · rw [minus,eq,add_sub_cancel_right]

lemma replaceBad {C D : Cx U} {N : ℕ} (v : U) (bad : Finset U → Prop)
    (ret : ∀ s, C s → ¬bad s → D s)
    (new : ∀ t, C t → bad t → ∀ s ⊆ t, ¬bad s → D (insert v s))
    (up : ∀ s, bad s → ∀ t, s ⊆ t → bad t)
    (c : Finset U → K) (hs : su C (N+1) c)
    (hb : ∀ s, simplicial_boundary c s ≠ 0 → ¬bad s) :
    ∃ g, su D (N+1) g ∧ simplicial_boundary g = simplicial_boundary c := by
  let u := fun s => if bad s then c s else 0
  have he (s) (hs' : bad s) : simplicial_boundary u s = simplicial_boundary c s := by
    apply Finset.sum_congr rfl
    intro w _
    simp [u,up s hs' _ (Finset.subset_insert w s)]
  have ss : su D (N+1) (cone v (simplicial_boundary u)) := by
    let A := fun s => (¬bad s) ∧ ∃ t, C t ∧ bad t ∧ s ⊆ t
    have su' : su A N (simplicial_boundary u) := by
      intro s h
      obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      by_cases hw' : w ∈ s
      · simp [hw'] at hw
      have hn : u (insert w s) ≠ 0 := by intro h'; simp [h'] at hw
      have hh : bad (insert w s) := by by_contra h'; simp [u,h'] at hn
      obtain ⟨h1,h2⟩ := hs (insert w s) (by simpa [u,hh] using hn)
      rw [card_insert_of_notMem hw'] at h2
      refine ⟨⟨?_,_,h1,hh,Finset.subset_insert _ _⟩,by omega⟩
      intro h'
      exact hb s (by rwa [← he s h']) h'
    apply cone_supp su'
    rintro s ⟨hs',t,ht,hb',hsub⟩
    exact new t ht hb' s hsub hs'
  refine ⟨(c - u) + cone v (simplicial_boundary u),?_,?_⟩
  · intro s h
    by_cases hc : (c-u) s = 0
    · exact ss s (by simpa [hc] using h)
    have hf : ¬bad s := by intro h'; simp [u,h'] at hc
    obtain ⟨h1,h2⟩ := hs s (by simpa [u,hf] using hc)
    exact ⟨ret _ h1 hf,h2⟩
  · rw [bd_add,minus,fillCone _ _ (funext (simplicial_boundary_boundary _)),sub_add_cancel]

section BandProof

-- Match the equality test used by the generic simplicial chain operations.
attribute [local instance 1150] LinearOrder.toDecidableEq

private noncomputable def bdNbr (E : V → V → Prop) (A : Finset V) (x : V) : Finset V :=
  (A.erase x).filter (fun y => E y x)

private lemma bdNbr_lt {E : V → V → Prop} {A : Finset V} {x : V} (hx : x ∈ A) :
    bdNbr E A x ⊂ A :=
  Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hx)

private lemma bdCapSub {E : V → V → Prop} {A B : Finset V} {d : ℕ}
    (h : cap E A d) (hs : B ⊆ A) : cap E B d :=
  fun k v w hm => h k v w (fun i => ⟨hs (hm i).1,hs (hm i).2⟩)

private lemma bdPay {E : V → V → Prop} (hr : ∀ v, E v v)
    (hs : ∀ v w, E v w → E w v) {A : Finset V} {x y : V} {d : ℕ}
    (h : cap E A d) (hx : x ∈ A) (hy : y ∈ A) (hf : ¬ E y x) :
    1 ≤ d ∧ cap E (bdNbr E A x) (d-1) := by
  have aux (k : ℕ) (v w : Fin k → V)
      (hm : ∀ i, v i ∈ bdNbr E A x ∧ w i ∈ bdNbr E A x)
      (hc : ∀ i j, E (v i) (v j)) (hd : ∀ i, ¬ E (w i) (v i))
      (hp : ∀ i j, j < i → E (w i) (v j)) : k+1 ≤ d := by
    refine h (k+1) (Fin.cons (α := fun _ => V) x v)
      (Fin.cons (α := fun _ => V) y w) ?_ ?_ ?_ ?_
    · intro i
      refine Fin.cases ⟨hx,hy⟩ (fun j => ?_) i
      exact ⟨mem_of_mem_erase (mem_filter.mp (hm j).1).1,
        mem_of_mem_erase (mem_filter.mp (hm j).2).1⟩
    · intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro j
        refine Fin.cases (hr x) (fun b => ?_) j
        exact hs _ _ (mem_filter.mp (hm b).1).2
      · intro j
        refine Fin.cases ?_ (fun b => hc a b) j
        exact (mem_filter.mp (hm a).1).2
    · intro i
      exact Fin.cases hf (fun j => hd j) i
    · intro i
      refine Fin.cases (by simp) (fun a => ?_) i
      intro j
      refine Fin.cases ?_ (fun b hba => hp a b (Fin.succ_lt_succ_iff.mp hba)) j
      intro _
      exact (mem_filter.mp (hm a).2).2
  refine ⟨aux 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i),?_⟩
  intro k v w hm hc hd hp
  have := aux k v w hm hc hd hp
  omega

private lemma bdFaceIns {E : V → V → Prop} (hr : ∀ v, E v v)
    (hs : ∀ u v, E u v → E v u) {x : V} {T : Finset V}
    (ht : face E T) (hc : ∀ y ∈ T, E y x) : face E (insert x T) := by
  intro y hy z hz
  rcases mem_insert.mp hy with rfl|hy0 <;> rcases mem_insert.mp hz with rfl|hz
  · exact hr _
  · exact hs _ _ (hc _ hz)
  · exact hc _ hy0
  · exact ht _ hy0 _ hz

private lemma bdNestIns {M : Finset (Finset V)} {T : Finset V}
    (hn : nested M) (hc : ∀ S ∈ M, T ⊆ S ∨ S ⊆ T) : nested (insert T M) := by
  intro S hS H hH
  rcases mem_insert.mp hS with rfl|hS0 <;> rcases mem_insert.mp hH with rfl|hH
  · exact Or.inl (Finset.Subset.refl _)
  · exact hc _ hH
  · exact (hc _ hS0).symm
  · exact hn _ hS0 _ hH

private def bdSD (M : Finset (Finset V)) : Cx (Tags V) :=
  fun s => verts s = ∅ ∧ nested (marks s) ∧ marks s ⊆ M

private lemma bdSD_down (M : Finset (Finset V)) : downward (bdSD M) := by
  intro s t ht h
  have hv : verts s ⊆ verts t := toLeft_subset_toLeft h
  have hm : marks s ⊆ marks t := toRight_subset_toRight h
  rw [ht.1] at hv
  exact ⟨Finset.Subset.antisymm hv (empty_subset _),fun S hS T hT =>
    ht.2.1 _ (hm hS) _ (hm hT),hm.trans ht.2.2⟩

private lemma bdRightVerts (s : Finset (Tags V)) (T : Finset V) :
    verts (insert (Sum.inr T) s) = verts s := by
  ext y
  simp [verts]

private lemma bdRightMarks (s : Finset (Tags V)) (T : Finset V) :
    marks (insert (Sum.inr T) s) = insert T (marks s) := by
  ext y
  simp [marks]

private lemma bdSD_ins {M : Finset (Finset V)} {T : Finset V} {s : Finset (Tags V)}
    (ht : T ∈ M) (h : bdSD M s) (hc : ∀ S ∈ marks s, T ⊆ S ∨ S ⊆ T) :
    bdSD M (insert (Sum.inr T) s) := by
  unfold bdSD
  rw [bdRightVerts,bdRightMarks]
  exact ⟨h.1,bdNestIns h.2.1 hc,insert_subset ht h.2.2⟩

private lemma bdSD_del (M : Finset (Finset V)) (T : Finset V) :
    del (bdSD M) (.inr T) = bdSD (M.erase T) := by
  funext s
  apply propext
  simp only [del, bdSD, subset_erase, marks, mem_toRight, and_assoc]

/-- Remove markers in increasing order of f. At each removal another marker
in G is comparable with all remaining neighbors, so the link is a cone. -/
private lemma bdPrune (K : Type*) [Field K] {M G : Finset (Finset V)} {d : ℕ}
    (f : Finset V → ℕ) (hg : ac K d (bdSD G)) (hgm : G ⊆ M)
    (step : ∀ T ∈ M, T ∉ G → ∃ H ∈ G, ∀ S ∈ M, (S ∈ G ∨ f T ≤ f S) →
      (T ⊆ S ∨ S ⊆ T) → (H ⊆ S ∨ S ⊆ H)) : ac K d (bdSD M) := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases hmg : M ⊆ G
    · rw [Finset.Subset.antisymm hmg hgm]
      exact hg
    have hne : (M \ G).Nonempty := by
      obtain ⟨T,hT,hn⟩ := Finset.not_subset.mp hmg
      exact ⟨T,mem_sdiff.mpr ⟨hT,hn⟩⟩
    obtain ⟨T,hT,hmin⟩ := exists_min_image _ f hne
    obtain ⟨ht,htg⟩ := mem_sdiff.mp hT
    obtain ⟨H,hh,hcomp⟩ := step T ht htg
    have hne' : T ≠ H := fun e => htg (e.symm ▸ hh)
    refine ac_del K (Sum.inr T) (bdSD_down M) ?_ ?_
    · rw [bdSD_del]
      apply ih _ (erase_ssubset ht) (subset_erase.mpr ⟨hgm,htg⟩)
      intro A ha hag
      obtain ⟨B,hb,hb'⟩ := step A (mem_of_mem_erase ha) hag
      exact ⟨B,hb,fun S hS => hb' S (mem_of_mem_erase hS)⟩
    · intro m _
      refine coneCycle K (C := lk (bdSD M) (Sum.inr T)) (Sum.inr H) ?_ m
      intro s hs
      refine ⟨?_,?_⟩
      · rw [insert_comm]
        apply bdSD_ins (hgm hh) hs.1
        intro S hS
        have hm : S ∈ M := hs.1.2.2 hS
        have ht' : T ∈ marks (insert (Sum.inr T) s) := by simp [marks]
        refine hcomp S hm ?_ (hs.1.2.1 T ht' S hS)
        by_cases hsg : S ∈ G
        · exact Or.inl hsg
        · exact Or.inr (hmin S (mem_sdiff.mpr ⟨hm,hsg⟩))
      · intro he
        rcases mem_insert.mp he with he|he
        · exact hne' (Sum.inr.inj he)
        · exact hs.2 he

private noncomputable def bdAllowed (E : V → V → Prop) (W A : Finset V) : Finset (Finset V) :=
  univ.filter (fun T => W ⊂ T ∧ face E T ∧ ∀ z ∈ T, z ∉ W → z ∈ A)

private lemma bdAllowed_iff {E : V → V → Prop} {W A T : Finset V} :
    T ∈ bdAllowed E W A ↔ W ⊂ T ∧ face E T ∧ ∀ z ∈ T, z ∉ W → z ∈ A := by
  simp only [bdAllowed,mem_filter,mem_univ,true_and]

private lemma bdExtra {W T : Finset V} {x : V} (h : W ⊂ T)
    (hs : T ⊆ insert x W) : T = insert x W := by
  obtain ⟨a,ha,hn⟩ := (ssubset_iff_of_subset h.1).mp h
  have he : a = x := (mem_insert.mp (hs ha)).resolve_right hn
  subst a
  exact Finset.Subset.antisymm hs (insert_subset ha h.1)

private lemma bdAllowed_first {E : V → V → Prop} (hr : ∀ v, E v v)
    (hs : ∀ u v, E u v → E v u) {W A : Finset V} (hw : face E W)
    (ha : ∀ x ∈ A, x ∉ W ∧ ∀ y ∈ W, E x y) {x : V} (hx : x ∈ A) :
    insert x W ∈ bdAllowed E W A := by
  apply bdAllowed_iff.mpr
  refine ⟨ssubset_insert (ha x hx).1,bdFaceIns hr hs hw
    (fun y hy => hs _ _ ((ha x hx).2 y hy)),?_⟩
  intro z hz hn
  rcases mem_insert.mp hz with rfl|hz
  · exact hx
  · contradiction

private lemma bdAllowed_above {E : V → V → Prop} {W A T : Finset V} {x : V}
    (hx : x ∈ A) :
    T ∈ bdAllowed E (insert x W) (bdNbr E A x) ↔
    T ∈ bdAllowed E W A ∧ insert x W ⊂ T := by
  simp only [bdAllowed_iff]
  constructor
  · rintro ⟨ht,hf,hm⟩
    refine ⟨⟨Finset.ssubset_of_subset_of_ssubset (subset_insert _ _) ht,hf,?_⟩,ht⟩
    intro z hz hz'
    by_cases he : z = x
    · exact he.symm ▸ hx
    · exact mem_of_mem_erase (mem_filter.mp (hm z hz (by simp [he,hz']))).1
  · rintro ⟨⟨_,hf,hm⟩,ht⟩
    refine ⟨ht,hf,?_⟩
    intro z hz hnz
    have hzx : z ≠ x := fun he => hnz (mem_insert.mpr (Or.inl he))
    have hzw : z ∉ W := fun hw => hnz (mem_insert_of_mem hw)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hzx,hm z hz hzw⟩,hf z hz x (ht.1 (mem_insert_self _ _))⟩

private lemma bdSD_link {E : V → V → Prop} {W A : Finset V} {x : V}
    (hx : x ∈ A) (ht : insert x W ∈ bdAllowed E W A) :
    lk (bdSD (bdAllowed E W A)) (.inr (insert x W)) =
      bdSD (bdAllowed E (insert x W) (bdNbr E A x)) := by
  funext s
  apply propext
  constructor
  · rintro ⟨hs,hnot⟩
    have hdel := bdSD_down _ hs (subset_insert _ s)
    refine ⟨hdel.1,hdel.2.1,?_⟩
    intro T hT
    have hm := hdel.2.2 hT
    have hne : T ≠ insert x W := by
      intro he
      subst T
      exact hnot (mem_toRight.mp hT)
    have hn' : ¬ T ⊆ insert x W := fun he =>
      hne (bdExtra (bdAllowed_iff.mp hm).1 he)
    have h1 : insert x W ∈ marks (insert (Sum.inr (insert x W)) s) :=
      mem_toRight.mpr (mem_insert_self _ _)
    have h2 : T ∈ marks (insert (Sum.inr (insert x W)) s) :=
      mem_toRight.mpr (mem_insert_of_mem (mem_toRight.mp hT))
    exact (bdAllowed_above hx).mpr ⟨hm, (hs.2.1 _ h1 _ h2).resolve_right hn', hn'⟩
  · intro hs
    have hs' (T) (hT : T ∈ marks s) :=
      (bdAllowed_above hx).mp (hs.2.2 hT)
    refine ⟨bdSD_ins ht ⟨hs.1,hs.2.1,fun T hT => (hs' T hT).1⟩
      (fun T hT => Or.inl (hs' T hT).2.1),?_⟩
    intro he
    exact (hs' _ (mem_toRight.mpr he)).2.2 (Finset.Subset.refl _)

private lemma bdAllowed_erase {E : V → V → Prop} {W A T : Finset V} {x : V}
    (hn : x ∉ W) :
    T ∈ bdAllowed E W (A.erase x) ↔ T ∈ bdAllowed E W A ∧ x ∉ T := by
  simp only [bdAllowed_iff]
  constructor
  · rintro ⟨ht,hf,hm⟩
    refine ⟨⟨ht,hf,fun z hz h => mem_of_mem_erase (hm z hz h)⟩,?_⟩
    exact fun ht' => (notMem_erase x A) (hm x ht' hn)
  · rintro ⟨⟨ht,hf,hm⟩,hn'⟩
    exact ⟨ht,hf,fun z hz h => mem_erase.mpr ⟨fun he => hn' (he ▸ hz),hm z hz h⟩⟩

private lemma bdSD_rest (K : Type*) [Field K] {E : V → V → Prop}
    {W A : Finset V} {x : V} {d : ℕ} (hn : x ∉ W)
    (h : ac K d (bdSD (bdAllowed E W (A.erase x)))) :
    ac K d (bdSD ((bdAllowed E W A).erase (insert x W))) := by
  apply bdPrune K Finset.card h
  · intro S hS
    obtain ⟨hs,hx⟩ := (bdAllowed_erase hn).mp hS
    exact mem_erase.mpr ⟨by rintro rfl; exact hx (mem_insert_self _ _),hs⟩
  · intro T ht hnT
    obtain ⟨hne,hm⟩ := mem_erase.mp ht
    have hx : x ∈ T := by
      by_contra hx
      exact hnT ((bdAllowed_erase hn).mpr ⟨hm,hx⟩)
    obtain ⟨htw,hf,ha⟩ := bdAllowed_iff.mp hm
    have hsub : W ⊂ T.erase x := by
      refine ⟨subset_erase.mpr ⟨htw.1,hn⟩,?_⟩
      intro hh
      apply hne
      rw [← insert_erase hx]
      exact Finset.Subset.antisymm (insert_subset_insert _ hh)
        (insert_subset_insert _ (subset_erase.mpr ⟨htw.1,hn⟩))
    have he : T.erase x ∈ bdAllowed E W (A.erase x) := by
      apply bdAllowed_iff.mpr
      refine ⟨hsub,fun y hy z hz => hf _ (mem_of_mem_erase hy) _ (mem_of_mem_erase hz),?_⟩
      intro z hz hzw
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1,ha z (mem_of_mem_erase hz) hzw⟩
    refine ⟨T.erase x,he,?_⟩
    intro S _ hp hc
    rcases hc with hts|hst
    · exact Or.inl ((erase_subset _ _).trans hts)
    rcases hp with hs|hs
    · exact Or.inr (subset_erase.mpr ⟨hst,((bdAllowed_erase hn).mp hs).2⟩)
    · have heq : S = T := eq_of_subset_of_card_le hst hs
      subst S
      exact Or.inl (erase_subset _ _)

private lemma bdSD_universal (K : Type*) [Field K] {E : V → V → Prop}
    (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    {W A : Finset V} (hw : face E W) (ha : ∀ x ∈ A, x ∉ W ∧ ∀ y ∈ W, E x y)
    {x : V} (hx : x ∈ A) (hu : ∀ y ∈ A, E y x) (d : ℕ) :
    ac K d (bdSD (bdAllowed E W A)) := by
  let G := (bdAllowed E W A).filter (fun S => x ∈ S)
  have hg : ac K d (bdSD G) := by
    have ht : insert x W ∈ G :=
      mem_filter.mpr ⟨bdAllowed_first hr hs hw ha hx,mem_insert_self _ _⟩
    apply ac_cone K (Sum.inr (insert x W)) (bdSD_down G)
    intro s h
    apply bdSD_ins ht h
    intro S hS
    obtain ⟨hm,hxS⟩ := mem_filter.mp (h.2.2 hS)
    exact Or.inl (insert_subset hxS (bdAllowed_iff.mp hm).1.1)
  apply bdPrune K (fun T => Fintype.card V - T.card) hg (filter_subset _ _)
  intro T ht _
  have hti : insert x T ∈ G := by
    refine mem_filter.mpr ⟨bdAllowed_iff.mpr ?_,mem_insert_self _ _⟩
    obtain ⟨htw,hf,hm⟩ := bdAllowed_iff.mp ht
    refine ⟨⟨htw.1.trans (subset_insert _ _),fun h => htw.2 ((subset_insert x T).trans h)⟩,
      bdFaceIns hr hs hf ?_,?_⟩
    · intro z hz
      by_cases hzw : z ∈ W
      · exact hs _ _ ((ha _ hx).2 z hzw)
      · exact hu _ (hm z hz hzw)
    · intro z hz hn
      rcases mem_insert.mp hz with rfl|hz
      · exact hx
      · exact hm z hz hn
  refine ⟨insert x T,hti,?_⟩
  intro S _ hp hc
  rcases hc with hts|hst
  · rcases hp with hsg|hsz
    · exact Or.inl (insert_subset (mem_filter.mp hsg).2 hts)
    · have hst : S.card ≤ T.card := by
        have := Finset.card_le_univ S
        omega
      have heq := eq_of_subset_of_card_le hts hst
      subst S
      exact Or.inr (subset_insert _ _)
  · exact Or.inr (hst.trans (subset_insert _ _))

private lemma bdSD_fill (K : Type*) [Field K] {E : V → V → Prop}
    (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (A W : Finset V) (d : ℕ) (hw : face E W)
    (ha : ∀ x ∈ A, x ∉ W ∧ ∀ y ∈ W, E x y) (hd : cap E A d) :
    ac K d (bdSD (bdAllowed E W A)) := by
  induction A using Finset.strongInductionOn generalizing W d with
  | _ A ih =>
    by_cases he : A = ∅
    · apply ac_empty K
      intro s h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro (v|T) ht
      · have hv : v ∈ verts s := mem_toLeft.mpr ht
        rw [h.1] at hv
        exact notMem_empty _ hv
      · obtain ⟨htw,_,hm⟩ := bdAllowed_iff.mp (h.2.2 (mem_toRight.mpr ht))
        obtain ⟨z,hz,hzw⟩ := (ssubset_iff_of_subset htw.1).mp htw
        have hz' := hm z hz hzw
        rw [he] at hz'
        exact notMem_empty _ hz'
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    by_cases hu : ∀ y ∈ A, E y x
    · exact bdSD_universal K hr hs hw ha hx hu d
    push Not at hu
    obtain ⟨y,hy,hf⟩ := hu
    obtain ⟨hpos,hcap⟩ := bdPay hr hs hd hx hy hf
    have hn := (ha x hx).1
    have ht := bdAllowed_first hr hs hw ha hx
    refine ac_del K (Sum.inr (insert x W)) (bdSD_down (bdAllowed E W A)) ?_ ?_
    · rw [bdSD_del]
      exact bdSD_rest K hn (ih _ (erase_ssubset hx) W d hw
        (fun z hz => ha _ (mem_of_mem_erase hz)) (bdCapSub hd (erase_subset _ _)))
    · rw [bdSD_link hx ht]
      have ha' : ∀ z ∈ bdNbr E A x, z ∉ insert x W ∧ ∀ t ∈ insert x W, E z t := by
        intro z hz
        obtain ⟨hz',hzx⟩ := mem_filter.mp hz
        obtain ⟨hne,hza⟩ := mem_erase.mp hz'
        refine ⟨by simp [hne,(ha z hza).1],?_⟩
        intro t ht'
        rcases mem_insert.mp ht' with rfl|ht'
        · exact hzx
        · exact (ha z hza).2 t ht'
      have hc := ih _ (bdNbr_lt (E := E) hx) (insert x W) (d-1)
        (bdAllowed_iff.mp ht).2.1 ha' hcap
      intro m hm
      exact hc m (by omega)

private def bdMix (E : V → V → Prop) (A : Finset V) (M : Finset (Finset V)) :
    Cx (Tags V) := fun s =>
  (verts s ⊆ A ∧ face E (verts s)) ∧ nested (marks s) ∧ marks s ⊆ M

private lemma bdMix_down (E : V → V → Prop) (A : Finset V) (M : Finset (Finset V)) :
    downward (bdMix E A M) := by
  intro s t ht h
  have hv : verts s ⊆ verts t := toLeft_subset_toLeft h
  have hm : marks s ⊆ marks t := toRight_subset_toRight h
  exact ⟨⟨hv.trans ht.1.1,fun x hx y hy => ht.1.2 _ (hv hx) _ (hv hy)⟩,
    fun S hS T hT => ht.2.1 _ (hm hS) _ (hm hT),hm.trans ht.2.2⟩

private lemma bdMix_del (E : V → V → Prop) (A : Finset V) (M : Finset (Finset V)) (x : V) :
    del (bdMix E A M) (.inl x) = bdMix E (A.erase x) M := by
  funext s
  apply propext
  constructor
  · rintro ⟨⟨⟨ha,hf⟩,hn,hm⟩,hx⟩
    exact ⟨⟨subset_erase.mpr ⟨ha,fun h => hx (mem_toLeft.mp h)⟩,hf⟩,hn,hm⟩
  · rintro ⟨⟨ha,hf⟩,hn,hm⟩
    obtain ⟨ha,hx⟩ := subset_erase.mp ha
    exact ⟨⟨⟨ha,hf⟩,hn,hm⟩,fun h => hx (mem_toLeft.mpr h)⟩

private lemma bdLeftVerts (s : Finset (Tags V)) (x : V) :
    verts (insert (.inl x) s) = insert x (verts s) := by
  ext y
  simp [verts]

private lemma bdLeftMarks (s : Finset (Tags V)) (x : V) :
    marks (insert (.inl x) s) = marks s := by
  ext y
  simp [marks]

private lemma bdMix_ins {E : V → V → Prop} (hr : ∀ v, E v v)
    (hs : ∀ u v, E u v → E v u) {A : Finset V} {M : Finset (Finset V)}
    {x : V} (hx : x ∈ A) {s : Finset (Tags V)} (h : bdMix E A M s)
    (hc : ∀ y ∈ verts s, E y x) : bdMix E A M (insert (.inl x) s) := by
  unfold bdMix
  rw [bdLeftVerts,bdLeftMarks]
  exact ⟨⟨insert_subset hx h.1.1,bdFaceIns hr hs h.1.2 hc⟩,h.2⟩

private lemma bdMix_link {E : V → V → Prop} (hr : ∀ v, E v v)
    (hs : ∀ u v, E u v → E v u) (M : Finset (Finset V))
    {A : Finset V} {x : V} (hx : x ∈ A) :
    lk (bdMix E A M) (.inl x) = bdMix E (bdNbr E A x) M := by
  funext s
  apply propext
  constructor
  · rintro ⟨h,hx'⟩
    have hd := bdMix_down _ _ _ h (subset_insert _ s)
    have hf := h.1.2
    rw [bdLeftVerts] at hf
    refine ⟨⟨?_,hd.1.2⟩,hd.2⟩
    intro z hz
    have hne : z ≠ x := by
      intro he
      subst z
      exact hx' (mem_toLeft.mp hz)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hd.1.1 hz⟩,
      hf z (mem_insert_of_mem hz) x (mem_insert_self _ _)⟩
  · intro h
    have hsub : verts s ⊆ A := h.1.1.trans (bdNbr_lt (E := E) hx).1
    refine ⟨bdMix_ins hr hs hx ⟨⟨hsub,h.1.2⟩,h.2⟩
      (fun y hy => (mem_filter.mp (h.1.1 hy)).2),?_⟩
    intro he
    exact (notMem_erase x A) (mem_filter.mp (h.1.1 (mem_toLeft.mpr he))).1

private lemma bdMix_fill (K : Type*) [Field K] {E : V → V → Prop}
    (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    {M : Finset (Finset V)} {b : ℕ} (hm : ac K b (bdSD M))
    (A : Finset V) (a : ℕ) (ha : cap E A a) : ac K (a+b) (bdMix E A M) := by
  induction A using Finset.strongInductionOn generalizing a with
  | _ A ih =>
    by_cases he : A = ∅
    · have heq : bdMix E A M = bdSD M := by
        funext s
        apply propext
        constructor
        · intro h
          have hv := h.1.1
          rw [he] at hv
          exact ⟨Finset.Subset.antisymm hv (empty_subset _),h.2⟩
        · intro h
          refine ⟨?_,h.2⟩
          rw [h.1]
          exact ⟨empty_subset _,fun x hx => False.elim (notMem_empty x hx)⟩
      rw [heq]
      intro m hl
      exact hm m (by omega)
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    by_cases hu : ∀ y ∈ A, E y x
    · apply ac_cone K (Sum.inl x) (bdMix_down E A M)
      intro s h
      exact bdMix_ins hr hs hx h (fun y hy => hu _ (h.1.1 hy))
    push Not at hu
    obtain ⟨y,hy,hf⟩ := hu
    obtain ⟨hp,hcap⟩ := bdPay hr hs ha hx hy hf
    refine ac_del K (Sum.inl x) (bdMix_down E A M) ?_ ?_
    · rw [bdMix_del]
      exact ih _ (erase_ssubset hx) a (bdCapSub ha (erase_subset _ _))
    · rw [bdMix_link hr hs M hx]
      have hc := ih _ (bdNbr_lt (E := E) hx) (a-1) hcap
      intro m hl
      exact hc m (by omega)

theorem band_fill (K : Type*) [Field K] {X Y : V → V → Prop}
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hys : ∀ u v, Y u v → Y v u) (hxy : ∀ u v, X u v → Y u v)
    (W : Finset V) (hw : face Y W) {a b : ℕ} (ha : cap X W a)
    (hb : cap Y ((univ \ W).filter (fun x => ∀ y ∈ W, Y x y)) b) :
    ac K (a+b) (band X Y W) := by
  let A := (univ \ W).filter (fun x => ∀ y ∈ W, Y x y)
  have heq : band X Y W = bdMix X W (bdAllowed Y W A) := by
    funext s
    apply propext
    constructor
    · intro h
      refine ⟨h.1,h.2.1,?_⟩
      intro T hT
      obtain ⟨ht,hf⟩ := h.2.2 T hT
      apply bdAllowed_iff.mpr
      refine ⟨ht,hf,?_⟩
      intro z hz hn
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,fun y hy => hf z hz y (ht.1 hy)⟩
    · intro h
      refine ⟨h.1,h.2.1,?_⟩
      intro T hT
      obtain ⟨ht,hf,_⟩ := bdAllowed_iff.mp (h.2.2 hT)
      exact ⟨ht,hf⟩
  rw [heq]
  refine bdMix_fill K hx hxs ?_ W a ha
  refine bdSD_fill K (fun v => hxy _ _ (hx v)) hys A W b hw ?_ hb
  intro x hx'
  obtain ⟨hxw,hy⟩ := mem_filter.mp hx'
  exact ⟨(mem_sdiff.mp hxw).2,hy⟩

end BandProof

-- Use the same equality test for tags as the generic chain operations.
attribute [local instance 1150] LinearOrder.toDecidableEq

namespace PassAux

private lemma face_sub {E : V → V → Prop} {A B : Finset V}
    (h : A ⊆ B) (hf : face E B) : face E A :=
  fun x hx y hy => hf x (h hx) y (h hy)

private lemma verts_mark (s : Finset (Tags V)) (W : Finset V) :
    verts (insert (Sum.inr W) s) = verts s := by
  ext x
  simp [verts]

private lemma marks_mark (s : Finset (Tags V)) (W : Finset V) :
    marks (insert (Sum.inr W) s) = insert W (marks s) := by
  ext T
  simp [marks]

private lemma nest_add {A : Finset (Finset V)} {W : Finset V}
    (ha : nested A) (hw : ∀ T ∈ A, W ⊆ T) : nested (insert W A) := by
  intro F hF G hG
  rcases mem_insert.mp hF with rfl | hF0
  · rcases mem_insert.mp hG with rfl | hG
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inl (hw _ hG)
  · rcases mem_insert.mp hG with rfl | hG
    · exact Or.inr (hw _ hF0)
    · exact ha _ hF0 _ hG

private def staged (E : V → V → Prop) (A : Finset (Finset V)) : Cx (Tags V) :=
  fun s => face E (verts s) ∧ nested (marks s) ∧
    ∀ T ∈ marks s, T ∈ A ∧ verts s ⊆ T

private lemma staged_down (E : V → V → Prop) (A : Finset (Finset V)) :
    downward (staged E A) := by
  intro s t ht hst
  have hv : verts s ⊆ verts t := Finset.toLeft_subset_toLeft hst
  have hm : marks s ⊆ marks t := Finset.toRight_subset_toRight hst
  refine ⟨face_sub hv ht.1, ?_, ?_⟩
  · exact fun F hF G hG => ht.2.1 F (hm hF) G (hm hG)
  · intro T hT
    obtain ⟨ha,hvT⟩ := ht.2.2 T (hm hT)
    exact ⟨ha,hv.trans hvT⟩

private def front (Y : V → V → Prop) (A : Finset (Finset V)) : Cx (Tags V) :=
  fun s => staged Y A s ∧ ∀ W ∈ A, ¬ W ⊆ verts s

private def upper (Y : V → V → Prop) (A : Finset (Finset V)) : Prop :=
  ∀ W ∈ A, ∀ T : Finset V, W ⊂ T → face Y T → T ∈ A

private lemma upper_erase {Y : V → V → Prop} {A : Finset (Finset V)} {W : Finset V}
    (hu : upper Y A) (hm : ∀ T ∈ A, W.card ≤ T.card) :
    upper Y (A.erase W) := by
  intro T hT F htf hf
  have ht := (mem_erase.mp hT).2
  refine mem_erase.mpr ⟨?_,hu T ht F htf hf⟩
  intro he
  subst F
  exact (Nat.not_lt_of_ge (hm T ht)) (Finset.card_lt_card htf)

private lemma retain_face {Y : V → V → Prop} {A : Finset (Finset V)} {W : Finset V}
    {s : Finset (Tags V)} (hs : front Y A s) (hn : ¬ W ⊆ verts s) :
    front Y (insert W A) s := by
  refine ⟨⟨hs.1.1, hs.1.2.1, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨ha,hv⟩ := hs.1.2.2 T hT
    exact ⟨mem_insert_of_mem ha,hv⟩
  · intro T hT
    rcases mem_insert.mp hT with rfl | hT
    · exact hn
    · exact hs.2 T hT

private lemma mark_face {Y : V → V → Prop} {A : Finset (Finset V)} {W : Finset V}
    (hmax : ∀ T : Finset V, W ⊂ T → face Y T → T ∈ A)
    {t s : Finset (Tags V)} (ht : front Y A t) (hw : W ⊆ verts t)
    (hst : s ⊆ t) (hn : ¬ W ⊆ verts s) :
    front Y (insert W A) (insert (Sum.inr W) s) := by
  have hs := staged_down Y A ht.1 hst
  have hv : verts s ⊆ verts t := Finset.toLeft_subset_toLeft hst
  have hm : marks s ⊆ marks t := Finset.toRight_subset_toRight hst
  have hwT : ∀ T ∈ marks s, W ⊆ T :=
    fun T hT => hw.trans (ht.1.2.2 T (hm hT)).2
  have hsub : verts t ⊆ W := by
    by_contra hn'
    exact ht.2 (verts t) (hmax _ ⟨hw,hn'⟩ ht.1.1) (Finset.Subset.refl _)
  unfold front staged
  rw [verts_mark, marks_mark]
  refine ⟨⟨hs.1, nest_add hs.2.1 hwT, ?_⟩, ?_⟩
  · intro T hT
    rcases mem_insert.mp hT with hTW | hT
    · subst T
      exact ⟨mem_insert_self _ _, hv.trans hsub⟩
    · obtain ⟨ha,hvT⟩ := hs.2.2 T hT
      exact ⟨mem_insert_of_mem ha,hvT⟩
  · intro T hT
    rcases mem_insert.mp hT with hTW | hT
    · subst T
      exact hn
    · exact fun hVT => ht.2 T hT (hVT.trans hv)

private lemma pass_forward {X Y : V → V → Prop} {N : ℕ}
    (c : Finset (Tags V) → K) (hs : su (pure Y) (N+1) c)
    (hb : ∀ s, simplicial_boundary c s ≠ 0 → pure X s) (A : Finset (Finset V)) :
    (∀ W ∈ A, ¬ face X W) → upper Y A →
    ∃ d, su (front Y A) (N+1) d ∧ simplicial_boundary d = simplicial_boundary c := by
  refine Finset.strongInductionOn A ?_
  intro S ih hS hu
  by_cases hne : S.Nonempty
  · obtain ⟨W,hw,hmin⟩ := Finset.exists_min_image S Finset.card hne
    obtain ⟨d,hd,hbd⟩ := ih (S.erase W) (Finset.erase_ssubset hw)
      (fun T hT => hS T (mem_erase.mp hT).2) (upper_erase hu hmin)
    have hmax : ∀ T : Finset V, W ⊂ T → face Y T → T ∈ S.erase W := by
      intro T hwt ht
      refine mem_erase.mpr ⟨?_,hu W hw T hwt ht⟩
      intro he
      subst T
      exact hwt.2 (Finset.Subset.refl _)
    have hclean : ∀ s, simplicial_boundary d s ≠ 0 → ¬ W ⊆ verts s := by
      rw [hbd]
      intro s hn hsub
      exact hS W hw (face_sub hsub (hb s hn).1)
    obtain ⟨g,hg,hbg⟩ := replaceBad (C := front Y (S.erase W))
      (D := front Y (insert W (S.erase W))) (N := N)
      (Sum.inr W) (fun s => W ⊆ verts s)
      (fun _ ht hn => retain_face ht hn)
      (fun _ ht hwt _ hst hn => mark_face hmax ht hwt hst hn)
      (fun _ hws _ hst => hws.trans (Finset.toLeft_subset_toLeft hst)) d hd hclean
    rw [Finset.insert_erase hw] at hg
    exact ⟨g,hg,hbg.trans hbd⟩
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst S
    refine ⟨c,?_,rfl⟩
    intro s hn
    obtain ⟨⟨hy,hm⟩,hc⟩ := hs s hn
    refine ⟨⟨⟨hy,?_,?_⟩,?_⟩,hc⟩
    · simp [hm,nested]
    · simp [hm]
    · simp

private lemma link_eq {X Y : V → V → Prop} {S : Finset (Finset V)} {W : Finset V}
    (hS : ∀ T ∈ S, face Y T) (hu : upper Y S) (hw : W ∈ S)
    (hmin : ∀ T ∈ S, W.card ≤ T.card) :
    lk (staged X S) (Sum.inr W) = band X Y W := by
  funext s
  apply propext
  unfold lk staged band
  rw [verts_mark, marks_mark]
  constructor
  · rintro ⟨⟨hx,hn,ha⟩,ho⟩
    refine ⟨⟨(ha W (mem_insert_self _ _)).2,hx⟩,?_,?_⟩
    · exact fun F hF G hG => hn F (mem_insert_of_mem hF) G (mem_insert_of_mem hG)
    · intro T hT
      have ht := (ha T (mem_insert_of_mem hT)).1
      have hnot : ¬ T ⊆ W := by
        intro htw
        have hlt : T ⊂ W := by
          refine ⟨htw,?_⟩
          intro hwt
          have he := Finset.Subset.antisymm htw hwt
          subst T
          exact ho (Finset.mem_toRight.mp hT)
        exact (Nat.not_lt_of_ge (hmin T ht)) (Finset.card_lt_card hlt)
      exact ⟨⟨(hn W (mem_insert_self _ _) T (mem_insert_of_mem hT)).resolve_right hnot,
        hnot⟩,hS T ht⟩
  · rintro ⟨⟨hv,hx⟩,hn,ha⟩
    refine ⟨⟨hx,nest_add hn (fun T ht => (ha T ht).1.1),?_⟩,?_⟩
    · intro T hT
      rcases mem_insert.mp hT with hTW | hT
      · subst T
        exact ⟨hw,hv⟩
      · obtain ⟨hs,hy⟩ := ha T hT
        exact ⟨hu W hw T hs hy,hv.trans hs.1⟩
    · intro hmem
      exact (ha W (Finset.mem_toRight.mpr hmem)).1.2 (Finset.Subset.refl _)

private lemma pass_backward {X Y : V → V → Prop} {N : ℕ}
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hys : ∀ u v, Y u v → Y v u) (hxy : ∀ u v, X u v → Y u v)
    (h : comp X Y N) (A : Finset (Finset V)) :
    (∀ W ∈ A, face Y W ∧ ¬ face X W) → upper Y A →
    ∀ c : Finset (Tags V) → K, su (staged X A) (N+1) c →
    (∀ s, simplicial_boundary c s ≠ 0 → pure X s) →
    ∃ g, su (pure X) (N+1) g ∧ simplicial_boundary g = simplicial_boundary c := by
  refine Finset.strongInductionOn A ?_
  intro S ih hS hu c hs hb
  by_cases hne : S.Nonempty
  · obtain ⟨W,hw,hmin⟩ := Finset.exists_min_image S Finset.card hne
    obtain ⟨hy,hnx⟩ := hS W hw
    obtain ⟨a,b,hab,ha,hb'⟩ := h W hy hnx
    have hl : ac K (a+b) (lk (staged X S) (Sum.inr W)) := by
      rw [link_eq (X := X) (fun T ht => (hS T ht).1) hu hw hmin]
      exact band_fill K hx hxs hys hxy W hy ha hb'
    have hclean : ∀ s, simplicial_boundary c s ≠ 0 → Sum.inr W ∉ s := by
      intro s hn hm
      have hmem : W ∈ marks s := Finset.mem_toRight.mpr hm
      rw [(hb s hn).2] at hmem
      exact Finset.notMem_empty _ hmem
    obtain ⟨d,hd,hbd⟩ := trim (N := N) (Sum.inr W) (staged_down X S)
      (hl N hab) c hs hclean
    have hs' : su (staged X (S.erase W)) (N+1) d := by
      intro s hn
      obtain ⟨⟨⟨hf,hchain,hm⟩,ho⟩,hc⟩ := hd s hn
      refine ⟨⟨hf,hchain,?_⟩,hc⟩
      intro T hT
      obtain ⟨ht,hv⟩ := hm T hT
      refine ⟨mem_erase.mpr ⟨?_,ht⟩,hv⟩
      intro he
      subst T
      exact ho (Finset.mem_toRight.mp hT)
    obtain ⟨g,hg,hbg⟩ := ih (S.erase W) (Finset.erase_ssubset hw)
      (fun T hT => hS T (mem_erase.mp hT).2) (upper_erase hu hmin) d hs'
      (by rw [hbd]; exact hb)
    exact ⟨g,hg,hbg.trans hbd⟩
  · refine ⟨c,?_,rfl⟩
    intro s hn
    obtain ⟨⟨hf,_,hm⟩,hc⟩ := hs s hn
    refine ⟨⟨hf,Finset.eq_empty_of_forall_notMem ?_⟩,hc⟩
    exact fun T hT => hne ⟨T,(hm T hT).1⟩

end PassAux

theorem pass {X Y : V → V → Prop} {N : ℕ} (hN : 1 ≤ N)
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hys : ∀ u v, Y u v → Y v u) (hxy : ∀ u v, X u v → Y u v)
    (h : comp X Y N) (c : Finset (Tags V) → K) (hs : su (pure Y) (N+1) c)
    (hb : ∀ s, simplicial_boundary c s ≠ 0 → pure X s) :
    ∃ g, su (pure X) (N+1) g ∧ simplicial_boundary g = simplicial_boundary c := by
  let S : Finset (Finset V) := univ.filter (fun W => face Y W ∧ ¬ face X W)
  have hS : ∀ W ∈ S, face Y W ∧ ¬ face X W :=
    fun _ hw => (mem_filter.mp hw).2
  have hu : PassAux.upper Y S := by
    intro W hw T hwt ht
    exact mem_filter.mpr ⟨mem_univ _,ht,fun hf => (hS W hw).2 (PassAux.face_sub hwt.1 hf)⟩
  obtain ⟨d,hd,hbd⟩ := PassAux.pass_forward c hs hb S (fun W hw => (hS W hw).2) hu
  have hs' : su (PassAux.staged X S) (N+1) d := by
    intro s hn
    obtain ⟨⟨⟨hy,hchain,hm⟩,ho⟩,hc⟩ := hd s hn
    refine ⟨⟨?_,hchain,hm⟩,hc⟩
    by_contra hnx
    exact ho (verts s) (mem_filter.mpr ⟨mem_univ _,hy,hnx⟩) (Finset.Subset.refl _)
  obtain ⟨g,hg,hbg⟩ := PassAux.pass_backward hx hxs hys hxy h S hS hu d hs'
    (by rw [hbd]; exact hb)
  exact ⟨g,hg,hbg.trans hbd⟩

/- An order-preserving inclusion does not change the incidence signs.
   The extra vertices have zero contribution for a chain supported in its range. -/
private lemma cmp_map_boundary {A B : Type*} [Fintype A] [LinearOrder A]
    [Fintype B] [DecidableEq B] [LinearOrder B]
    (e : A ↪ B) (he : ∀ x y, e x < e y ↔ x < y)
    (d : Finset B → K) (hd : ∀ s, d s ≠ 0 → s ⊆ (univ : Finset A).map e)
    (F : Finset A) :
    simplicial_boundary d (F.map e) =
      simplicial_boundary (fun G => d (G.map e)) F := by
  unfold simplicial_boundary
  have sub : (univ : Finset A).map e ⊆ (univ : Finset B) := subset_univ _
  rw [← Finset.sum_subset sub, Finset.sum_map]
  · refine Finset.sum_congr rfl ?_
    intro x _
    have hc : ((F.map e).filter (· < e x)).card = (F.filter (· < x)).card := by
      rw [Finset.filter_map, Finset.card_map]
      apply congrArg Finset.card
      exact Finset.filter_congr (fun y _ => he y x)
    simp only [Finset.mem_map', hc, Finset.map_insert]
  · intro y _ hy
    have hz : d (insert y (F.map e)) = 0 := by
      by_contra hn
      exact hy (hd _ hn (Finset.mem_insert_self _ _))
    simp [hz]

private lemma cmp_pass_pure {X Y : V → V → Prop} {N : ℕ}
    (hord : ∀ x y : V, @LT.lt (Tags V) (inferInstance : LinearOrder (Tags V)).toLT
      (Sum.inl x) (Sum.inl y) ↔ x < y)
    (hN : 1 ≤ N)
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hys : ∀ u v, Y u v → Y v u) (hxy : ∀ u v, X u v → Y u v)
    (h : comp X Y N) (c : Finset V → K)
    (hs : ∀ F, c F ≠ 0 → face Y F ∧ F.card = N + 1)
    (hb : ∀ F, simplicial_boundary c F ≠ 0 → face X F) :
    ∃ g : Finset V → K, (∀ F, g F ≠ 0 → face X F ∧ F.card = N + 1) ∧
      simplicial_boundary g = simplicial_boundary c := by
  let e : V ↪ Tags V := Function.Embedding.inl
  have heq : ∀ s : Finset (Tags V), marks s = ∅ → s = (verts s).map e := by
    intro s hm
    dsimp only [e]
    rw [← Finset.disjSum_empty, Finset.eq_disjSum_iff]
    exact ⟨rfl, hm⟩
  have he : ∀ F : Finset V, verts (F.map e) = F ∧ marks (F.map e) = ∅ := by
    intro F
    dsimp only [e]
    rw [← Finset.disjSum_empty]
    exact ⟨Finset.toLeft_disjSum, Finset.toRight_disjSum⟩
  have hmap : ∀ d : Finset (Tags V) → K, (∀ s, d s ≠ 0 → marks s = ∅) →
      ∀ F : Finset V, simplicial_boundary d (F.map e) =
        simplicial_boundary (fun G => d (G.map e)) F := by
    intro d hd F
    refine cmp_map_boundary e hord d ?_ F
    intro s hn
    rw [heq s (hd s hn)]
    exact Finset.map_subset_map.mpr (subset_univ _)
  let d : Finset (Tags V) → K := fun s => if marks s = ∅ then c (verts s) else 0
  have hd : ∀ s, d s ≠ 0 → marks s = ∅ := by
    intro s hs'
    by_contra h'
    exact hs' (if_neg h')
  have hback : (fun F : Finset V => d (F.map e)) = c := by
    funext F
    dsimp only [d]
    rw [if_pos (he F).2, (he F).1]
  have hds : su (pure Y) (N + 1) d := by
    intro s hn
    have hm := hd s hn
    have hv : c (verts s) ≠ 0 := by simpa only [d, if_pos hm] using hn
    obtain ⟨hy, hsize⟩ := hs (verts s) hv
    refine ⟨⟨hy, hm⟩, ?_⟩
    rw [heq s hm, Finset.card_map]
    exact hsize
  have hdb : ∀ s, simplicial_boundary d s ≠ 0 → pure X s := by
    intro s hn
    have hm : marks s = ∅ := by
      by_contra h'
      apply hn
      unfold simplicial_boundary
      refine Finset.sum_eq_zero ?_
      intro v _
      have hz : d (insert v s) = 0 := by
        by_contra hne
        apply h'
        exact Finset.subset_empty.mp
          ((Finset.toRight_subset_toRight (Finset.subset_insert v s)).trans
            (hd _ hne).subset)
      simp [hz]
    refine ⟨hb (verts s) ?_, hm⟩
    rw [heq s hm, hmap d hd, hback] at hn
    exact hn
  obtain ⟨g, hg, hgb⟩ := pass hN hx hxs hys hxy h d hds hdb
  refine ⟨fun F => g (F.map e), ?_, ?_⟩
  · intro F hn
    obtain ⟨⟨hf, _⟩, hc⟩ := hg (F.map e) hn
    rw [(he F).1] at hf
    rw [Finset.card_map] at hc
    exact ⟨hf, hc⟩
  · funext F
    have hg' : ∀ s, g s ≠ 0 → marks s = ∅ := fun s hn => (hg s hn).1.2
    rw [← hmap g hg' F, hgb, hmap d hd F, hback]

end
end RipsCompare

open RipsCompare in
open scoped Classical in
theorem rips_facewise_skew_comparison {V : Type*} [Fintype V] [LinearOrder V]
    (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (X Y : V → V → Prop)
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hys : ∀ u v, Y u v → Y v u) (hxy : ∀ u v, X u v → Y u v) :
    let face := fun (E : V → V → Prop) (F : Finset V) => ∀ x ∈ F, ∀ y ∈ F, E x y
    let cap := fun (E : V → V → Prop) (U : Finset V) (d : ℕ) =>
      ∀ (k : ℕ) (v w : Fin k → V),
        (∀ i, v i ∈ U ∧ w i ∈ U) → (∀ i j, E (v i) (v j)) →
        (∀ i, ¬ E (w i) (v i)) → (∀ i j, j < i → E (w i) (v j)) → k ≤ d
    (∀ W, face Y W → ¬face X W →
      ∃ a b : ℕ, a + b < N ∧ cap X W a ∧
        cap Y ((Finset.univ \ W).filter (fun x => ∀ y ∈ W, Y x y)) b) →
    ∀ c : Finset V → K,
      (∀ F, c F ≠ 0 → face Y F ∧ F.card = N + 1) →
      (∀ F, simplicial_boundary c F ≠ 0 → face X F) →
      ∃ g : Finset V → K, (∀ F, g F ≠ 0 → face X F ∧ F.card = N + 1) ∧
        simplicial_boundary g = simplicial_boundary c := by
  let ro : LinearOrder (Finset V) :=
    LinearOrder.lift' (Fintype.equivFin (Finset V)) (Fintype.equivFin (Finset V)).injective
  letI lo : LinearOrder (Tags V) :=
    @Sum.Lex.linearOrder V (Finset V) (inferInstance : LinearOrder V) ro
  have hord : ∀ x y : V, @LT.lt (Tags V) lo.toLT (Sum.inl x) (Sum.inl y) ↔ x < y :=
    fun x y => @Sum.Lex.inl_lt_inl_iff V (Finset V) _ ro.toLT x y
  intro face cap h c hs hb
  exact cmp_pass_pure hord hN hx hxs hys hxy h c hs hb
