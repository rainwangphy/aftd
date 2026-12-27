import AFTD.Prelude
import AFTD.Kb.Tcs.RipsFacewiseSkewComparison
import AFTD.Kb.Tcs.HypercubeRipsTopBoundaryRestrict
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rips_signed_cut_detection

Topic: combinatorics   Node: 2f110fd315b7

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/specialization.md.

In a flag complex on U, let S be a set of vertices. Suppose deletion of S has vanishing homology in dimensions at least N−1 and the common link of any two distinct vertices of S has skew cap at most N−2. An (N−1)-cycle bounds if its signed cut at each vertex of S bounds in the full corresponding vertex link.
-/

section
open scoped Classical
namespace RipsCompare
noncomputable section
open Finset RipsGate
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {V : Type*} [Fintype V] [LinearOrder V] {K : Type*} [Field K]
variable {E : V → V → Prop} {U A S : Finset V} {x y : V} {N d : ℕ}

def indFlag (E : V → V → Prop) (U : Finset V) : Cx V :=
  fun s => s ⊆ U ∧ face E s

def nb (E : V → V → Prop) (U : Finset V) (x : V) : Finset V :=
  (U.erase x).filter (fun y => E y x)

lemma nb_mem {z : V} : z ∈ nb E U x ↔ (z ≠ x ∧ z ∈ U) ∧ E z x := by
  simp only [nb, mem_filter, mem_erase]

lemma nb_sub (x : V) (h : A ⊆ U) : nb E A x ⊆ nb E U x := by
  intro z hz
  obtain ⟨⟨hne,ha⟩,he⟩ := nb_mem.mp hz
  exact nb_mem.mpr ⟨⟨hne,h ha⟩,he⟩

lemma nb_lt (hx : x ∈ U) : nb E U x ⊂ U :=
  Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hx)

lemma cap_sub (h : cap E U d) (ha : A ⊆ U) : cap E A d :=
  fun k v w hm => h k v w (fun i => ⟨ha (hm i).1,ha (hm i).2⟩)

lemma cap_pay (hr : ∀ v, E v v) (hs : ∀ v w, E v w → E w v)
    (h : cap E U d) (hx : x ∈ U) (hy : y ∈ U) (hf : ¬ E y x) :
    1 ≤ d ∧ cap E (nb E U x) (d-1) := by
  have aux (k : ℕ) (v w : Fin k → V)
      (hm : ∀ i, v i ∈ nb E U x ∧ w i ∈ nb E U x)
      (hc : ∀ i j, E (v i) (v j)) (hd : ∀ i, ¬ E (w i) (v i))
      (hp : ∀ i j, j < i → E (w i) (v j)) : k+1 ≤ d := by
    refine h (k+1) (Fin.cons (α := fun _ => V) x v)
      (Fin.cons (α := fun _ => V) y w) ?_ ?_ ?_ ?_
    · intro i
      refine Fin.cases ⟨hx,hy⟩ (fun j => ?_) i
      exact ⟨(nb_mem.mp (hm j).1).1.2,(nb_mem.mp (hm j).2).1.2⟩
    · intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro j
        refine Fin.cases (hr x) (fun b => ?_) j
        exact hs _ _ (nb_mem.mp (hm b).1).2
      · intro j
        refine Fin.cases ?_ (fun b => hc a b) j
        exact (nb_mem.mp (hm a).1).2
    · intro i
      exact Fin.cases hf (fun j => hd j) i
    · intro i
      refine Fin.cases (by simp) (fun a => ?_) i
      intro j
      refine Fin.cases ?_ (fun b hba => hp a b (Fin.succ_lt_succ_iff.mp hba)) j
      intro _
      exact (nb_mem.mp (hm a).2).2
  refine ⟨aux 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i),?_⟩
  intro k v w hm hc hd hp
  have := aux k v w hm hc hd hp
  omega

lemma indFlag_down (E : V → V → Prop) (U : Finset V) : downward (indFlag E U) := by
  intro s t h hs
  exact ⟨hs.trans h.1, fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

lemma indFlag_del (E : V → V → Prop) (U : Finset V) (x : V) :
    del (indFlag E U) x = indFlag E (U.erase x) := by
  funext s
  apply propext
  simp only [del, indFlag, subset_erase]
  tauto

lemma indFlag_ins (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hx : x ∈ U) {s : Finset V} (hf : indFlag E U s)
    (hc : ∀ y ∈ s, E y x) : indFlag E U (insert x s) := by
  refine ⟨insert_subset hx hf.1,?_⟩
  intro y hy z hz
  rcases mem_insert.mp hy with rfl|hy0 <;> rcases mem_insert.mp hz with rfl|hz
  · exact hr _
  · exact hs _ _ (hc _ hz)
  · exact hc _ hy0
  · exact hf.2 _ hy0 _ hz

lemma indFlag_lk (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hx : x ∈ U) : lk (indFlag E U) x = indFlag E (nb E U x) := by
  funext s
  apply propext
  constructor
  · rintro ⟨hf,hn⟩
    have hd := indFlag_down _ _ hf (subset_insert _ s)
    refine ⟨?_,hd.2⟩
    intro z hz
    refine nb_mem.mpr ⟨⟨?_,hd.1 hz⟩,hf.2 z (mem_insert_of_mem hz) _ (mem_insert_self _ _)⟩
    rintro rfl
    exact hn hz
  · intro hf
    have hsub : s ⊆ U := hf.1.trans (nb_lt (E := E) hx).1
    refine ⟨indFlag_ins hr hs hx ⟨hsub,hf.2⟩ (fun y hy => (nb_mem.mp (hf.1 hy)).2),?_⟩
    intro he
    exact (nb_mem.mp (hf.1 he)).1.1 rfl

lemma ac_flag_cone (K : Type*) [Field K] (hr : ∀ v, E v v)
    (hs : ∀ u v, E u v → E v u) (hx : x ∈ U) (hu : ∀ y ∈ U, E y x) :
    ac K d (indFlag E U) := by
  apply ac_cone K x (indFlag_down E U)
  intro s hf
  exact indFlag_ins hr hs hx hf (fun y hy => hu _ (hf.1 hy))

lemma ac_flag (K : Type*) [Field K] (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (ha : cap E U d) : ac K d (indFlag E U) := by
  induction U using Finset.strongInductionOn generalizing d with
  | _ U ih =>
    by_cases he : U = ∅
    · apply ac_empty K
      intro s hf
      exact Finset.subset_empty.mp (he ▸ hf.1)
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    by_cases hu : ∀ y ∈ U, E y x
    · exact ac_flag_cone K hr hs hx hu
    push Not at hu
    obtain ⟨y,hy,hf⟩ := hu
    obtain ⟨hp,hcap⟩ := cap_pay hr hs ha hx hy hf
    refine ac_del K x (indFlag_down E U) ?_ ?_
    · rw [indFlag_del]
      exact ih _ (erase_ssubset hx) (d := d) (cap_sub ha (erase_subset _ _))
    · rw [indFlag_lk hr hs hx]
      have hc := ih _ (nb_lt (E := E) hx) (d := d-1) hcap
      intro m hl
      exact hc m (by omega)

lemma su_flag_mono (h : A ⊆ U) {c : Finset V → K}
    (hc : su (indFlag E A) N c) : su (indFlag E U) N c := by
  intro s hn
  obtain ⟨⟨ha,hf⟩,hm⟩ := hc s hn
  exact ⟨⟨ha.trans h,hf⟩,hm⟩

lemma su_sub {C : Cx V} {a b : Finset V → K} (ha : su C N a)
    (hb : su C N b) : su C N (a-b) := by
  intro s hn
  by_cases h : a s = 0
  · exact hb s (by intro hh; simp [h,hh] at hn)
  · exact ha s h

lemma su_cut_flag (x : V) {c : Finset V → K}
    (hc : su (indFlag E U) (N+1) c) : su (indFlag E (nb E U x)) N (cut x c) := by
  intro s hs
  by_cases hv : x ∈ s
  · simp [cut,hv] at hs
  have hn : c (insert x s) ≠ 0 := by intro h; simp [cut,h] at hs
  obtain ⟨⟨h1,h3⟩,h2⟩ := hc _ hn
  rw [card_insert_of_notMem hv] at h2
  have hi := Finset.subset_insert x s
  refine ⟨⟨?_,fun y hy z hz => h3 y (hi hy) z (hi hz)⟩,by omega⟩
  intro y hy
  exact nb_mem.mpr ⟨⟨by rintro rfl; contradiction,h1 (hi hy)⟩,h3 y (hi hy) _ (mem_insert_self _ _)⟩

/-- Restrict a filling when every omitted vertex has small link in the larger graph. -/
theorem induced_trim (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u) (hN : 1 ≤ N)
    (hl : ∀ v ∈ U, v ∉ A → cap E (nb E U v) (N-1))
    (c : Finset V → K) (hc : su (indFlag E U) (N+1) c)
    (hz : ∀ s, simplicial_boundary c s ≠ 0 → s ⊆ A) :
    ∃ g, su (indFlag E A) (N+1) g ∧ simplicial_boundary g = simplicial_boundary c := by
  induction U using Finset.strongInductionOn generalizing c with
  | _ U ih =>
    by_cases sub : U ⊆ A
    · exact ⟨c,su_flag_mono sub hc,rfl⟩
    obtain ⟨v,hv,ho⟩ := Finset.not_subset.mp sub
    have acv : ac K (N-1) (lk (indFlag E U) v) := by
      rw [indFlag_lk hr hs hv]
      exact ac_flag K hr hs (hl v hv ho)
    obtain ⟨b,hb,he⟩ := trim v (indFlag_down E U) (acv N (by omega)) c hc
      (fun s hn hmem => ho (hz s hn hmem))
    rw [indFlag_del] at hb
    obtain ⟨g,hg,hge⟩ := ih _ (erase_ssubset hv) (fun x hx hxo =>
      cap_sub (hl x (mem_of_mem_erase hx) hxo) (nb_sub x (erase_subset _ _))) b hb
      (by rw [he]; exact hz)
    exact ⟨g,hg,hge.trans he⟩

lemma cut_add (x : V) (c b : Finset V → K) :
    cut x (c+b) = cut x c + cut x b := by
  funext s
  simp only [cut,Pi.add_apply,mul_add]
  split <;> simp

lemma cut_cycle (x : V) {c : Finset V → K} (hz : simplicial_boundary c = 0) :
    simplicial_boundary (cut x c) = 0 := by
  funext s
  rw [bd_cut,hz]
  simp [cut]

lemma cut_filling (x : V) {c b : Finset V → K} (hb : su (indFlag E U) (N+1) b)
    (he : simplicial_boundary b = c) :
    ∃ g, su (indFlag E (nb E U x)) N g ∧ simplicial_boundary g = cut x c := by
  refine ⟨-cut x b,?_,?_⟩
  · intro s hn
    exact su_cut_flag x hb s (by simpa using hn)
  · rw [← zero_sub,minus,show simplicial_boundary (0 : Finset V → K) = 0 by
      funext s; simp [simplicial_boundary],zero_sub]
    funext s
    rw [Pi.neg_apply,bd_cut,he,neg_neg]

lemma remove_cut (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hx : x ∈ U) {c f : Finset V → K} (hc : su (indFlag E U) N c)
    (hf : su (indFlag E (nb E U x)) N f) (he : simplicial_boundary f = cut x c) :
    ∃ b, su (indFlag E U) (N+1) b ∧
      su (indFlag E (U.erase x)) N (c + simplicial_boundary b) := by
  rw [← indFlag_lk hr hs hx] at hf
  have hb : su (indFlag E U) (N+1) (cone x f) := cone_supp hf (fun _ h => h.1)
  refine ⟨cone x f,hb,?_⟩
  have hz : cut x (c + simplicial_boundary (cone x f)) = 0 := by
    rw [cut_add]
    funext s
    have eq := bd_cut x (cone x f) s
    rw [cut_cone _ _ (fun t ht => by by_contra h; exact (hf t h).1.2 ht),he] at eq
    change (cut x c + cut x (simplicial_boundary (cone x f))) s = 0
    rw [Pi.add_apply,eq,neg_add_cancel]
  rw [← indFlag_del]
  intro s h
  have aux : indFlag E U s ∧ s.card = N := by
    by_cases h' : c s = 0
    · exact bd_supp (indFlag_down E U) hb s (by simpa [h'] using h)
    · exact hc s h'
  exact ⟨⟨aux.1,fun hv => h (cut_inj _ _ _ hv (congrFun hz _))⟩,aux.2⟩

/-- Joint detection by all cuts on a side. The cut at each vertex can initially be
filled in its full link. As the side is deleted, the double-link bound allows these
fillings to be restricted to the surviving vertices. -/
theorem signed_cut_detection (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hN : 2 ≤ N) (hS : S ⊆ U)
    (hcap : ∀ y ∈ S, ∀ x ∈ S, y ≠ x → cap E (nb E (nb E U y) x) (N-2))
    (hac : ac K (N-1) (indFlag E (U \ S)))
    (c : Finset V → K) (hc : su (indFlag E U) N c) (hz : simplicial_boundary c = 0)
    (hcut : ∀ y ∈ S, ∃ f, su (indFlag E (nb E U y)) N f ∧ simplicial_boundary f = cut y c) :
    ∃ g, su (indFlag E U) (N+1) g ∧ simplicial_boundary g = c := by
  induction S using Finset.induction_on generalizing U c with
  | empty =>
    rw [Finset.sdiff_empty] at hac
    exact hac N (by omega) c hc hz
  | @insert x S hx ih =>
    have hxU : x ∈ U := hS (mem_insert_self _ _)
    have hsub : S ⊆ U.erase x := subset_erase.mpr ⟨(subset_insert _ _).trans hS,hx⟩
    have hcap' : ∀ y ∈ S, ∀ z ∈ S, y ≠ z →
        cap E (nb E (nb E (U.erase x) y) z) (N-2) := by
      intro y hy z hz' hne
      exact cap_sub (hcap y (mem_insert_of_mem hy) z (mem_insert_of_mem hz') hne)
        (nb_sub z (nb_sub y (erase_subset _ _)))
    have hdiff : U \ insert x S = U.erase x \ S := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [hdiff] at hac
    obtain ⟨f,hf,he⟩ := hcut x (mem_insert_self _ _)
    obtain ⟨b,hb,hcorr⟩ := remove_cut hr hs hxU hc hf he
    have hcyc : simplicial_boundary (c + simplicial_boundary b) = 0 := by
      rw [bd_add,hz,zero_add]
      exact funext (simplicial_boundary_boundary _)
    have hcut' : ∀ y ∈ S, ∃ f, su (indFlag E (nb E (U.erase x) y)) N f ∧
        simplicial_boundary f = cut y (c + simplicial_boundary b) := by
      intro y hy
      obtain ⟨a,ha,hea⟩ := hcut y (mem_insert_of_mem hy)
      have hsupp := su_sub ha (su_cut_flag y hb)
      have heq : simplicial_boundary (a - cut y b) = cut y (c + simplicial_boundary b) := by
        rw [minus,hea,cut_add]
        funext s
        rw [Pi.sub_apply,Pi.add_apply,bd_cut,sub_neg_eq_add]
      have hl : ∀ z ∈ nb E U y, z ∉ nb E (U.erase x) y →
          cap E (nb E (nb E U y) z) (N-1-1) := by
        intro z hz' hzo
        have hzx : z = x := by
          by_contra hne
          obtain ⟨⟨hzy,hzu⟩,hzy'⟩ := nb_mem.mp hz'
          exact hzo (nb_mem.mpr ⟨⟨hzy,mem_erase.mpr ⟨hne,hzu⟩⟩,hzy'⟩)
        subst z
        rw [show N-1-1 = N-2 by omega]
        exact hcap y (mem_insert_of_mem hy) x (mem_insert_self _ _) (fun e => hx (e ▸ hy))
      have hsupp' : su (indFlag E (nb E U y)) (N-1+1) (a - cut y b) := by
        rwa [show N-1+1 = N by omega]
      have hsubc : su (indFlag E (U.erase x)) (N-1+1) (c + simplicial_boundary b) := by
        rwa [show N-1+1 = N by omega]
      obtain ⟨g,hg,hge⟩ := induced_trim hr hs (N := N-1) (by omega) hl _ hsupp'
        (by rw [heq]; exact fun s hn => (su_cut_flag y hsubc s hn).1.1)
      rw [show N-1+1 = N by omega] at hg
      exact ⟨g,hg,hge.trans heq⟩
    obtain ⟨g,hg,hge⟩ := ih (U := U.erase x) hsub hcap' hac _ hcorr hcyc hcut'
    exact ⟨g-b,su_sub (su_flag_mono (erase_subset _ _) hg) hb,
      by rw [minus,hge,add_sub_cancel_right]⟩

private def maskOutside (E : V → V → Prop) (U : Finset V) (x y : V) : Prop :=
  x = y ∨ (x ∈ U ∧ y ∈ U ∧ E x y)

private lemma maskOutside_symm (hs : ∀ u v, E u v → E v u) :
    ∀ u v, maskOutside E U u v → maskOutside E U v u := by
  rintro u v (h|⟨hu,hv,he⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨hv,hu,hs u v he⟩

private lemma unmask (hr : ∀ v, E v v) (h : maskOutside E U x y) : E x y := by
  rcases h with rfl|h
  · exact hr _
  · exact h.2.2

private lemma maskOutside_cap (hr : ∀ v, E v v) (ha : cap E A d) (hu : A ⊆ U) :
    cap (maskOutside E U) A d := by
  intro k v w hm hc hd hp
  refine ha k v w hm (fun i j => unmask hr (hc i j)) ?_
    (fun i j h => unmask hr (hp i j h))
  exact fun i h => hd i (Or.inr ⟨hu (hm i).2,hu (hm i).1,h⟩)

private lemma maskOutside_face (hf : indFlag E U A) : face (maskOutside E U) A :=
  fun x hx y hy => Or.inr ⟨hf.1 hx,hf.1 hy,hf.2 _ hx _ hy⟩

private lemma maskOutside_sub (hf : face (maskOutside E U) A) (hm : 1 < A.card) :
    A ⊆ U := by
  intro x hx
  obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_ne hm x
  exact ((hf y hy x hx).resolve_left hyx).2.1

/-- Version of facewise comparison on an arbitrary induced vertex set. -/
theorem induced_compare (hN : 1 ≤ N) {X Y : V → V → Prop}
    (hx : ∀ v, X v v) (hxs : ∀ u v, X u v → X v u)
    (hys : ∀ u v, Y u v → Y v u) (hxy : ∀ u ∈ U, ∀ v ∈ U, X u v → Y u v)
    (hy : ∀ v, Y v v)
    (hcomp : ∀ W ⊆ U, face Y W → ¬ face X W →
      ∃ a b : ℕ, a + b < N ∧ cap X W a ∧
        cap Y ((U \ W).filter (fun x => ∀ y ∈ W, Y x y)) b)
    (c : Finset V → K) (hc : su (indFlag Y U) (N+1) c)
    (hz : ∀ s, simplicial_boundary c s ≠ 0 → face X s) :
    ∃ g, su (indFlag X U) (N+1) g ∧ simplicial_boundary g = simplicial_boundary c := by
  have hh : ∀ u v, maskOutside X U u v → maskOutside Y U u v := by
    rintro u v (h|⟨hu,hv,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hu,hv,hxy u hu v hv he⟩
  have hp : comp (maskOutside X U) (maskOutside Y U) N := by
    intro W hw hn
    have hm : 1 < W.card := by
      by_contra ht
      apply hn
      intro u hu v hv
      apply Or.inl
      by_contra h
      exact ht (Finset.one_lt_card.mpr ⟨u,hu,v,hv,h⟩)
    have hu := maskOutside_sub hw hm
    obtain ⟨a,b,hab,ha,hb⟩ := hcomp W hu (fun u h v h' => unmask hy (hw u h v h'))
      (fun hf => hn (maskOutside_face ⟨hu,hf⟩))
    refine ⟨a,b,hab,maskOutside_cap hx ha hu,?_⟩
    apply cap_sub (maskOutside_cap hy hb ((filter_subset _ _).trans Finset.sdiff_subset))
    intro x h
    obtain ⟨hxw,hface⟩ := mem_filter.mp h
    have hnot := (mem_sdiff.mp hxw).2
    obtain ⟨y,hy',_⟩ := Finset.exists_mem_ne hm x
    have hxu := ((hface y hy').resolve_left (fun he => hnot (he.symm ▸ hy'))).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxu,hnot⟩,fun z hz' => unmask hy (hface z hz')⟩
  have hc' : su (face (maskOutside Y U)) (N+1) c :=
    fun s hn => ⟨maskOutside_face (hc s hn).1,(hc s hn).2⟩
  have hz' : ∀ s, simplicial_boundary c s ≠ 0 → face (maskOutside X U) s :=
    fun s hn => maskOutside_face ⟨(bd_supp (indFlag_down Y U) hc s hn).1.1,hz s hn⟩
  obtain ⟨g,hg,hge⟩ := rips_facewise_skew_comparison K N hN (maskOutside X U)
    (maskOutside Y U) (fun _ => Or.inl rfl) (maskOutside_symm hxs)
    (maskOutside_symm hys) hh hp c hc' hz'
  refine ⟨g,?_,hge⟩
  intro s hn
  obtain ⟨hf,hm⟩ := hg s hn
  exact ⟨⟨maskOutside_sub hf (by omega),fun u h v h' => unmask hx (hf u h v h')⟩,hm⟩

end
end RipsCompare
end

section
open scoped Classical
namespace RipsCompare
noncomputable section
open Finset
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {E X Y : V → V → Prop} {U T A B : Finset V} {x y : V} {a b : ℕ}

/-- Any selected subsequence retains the triangular tests in the same order. -/
lemma cap_subseq {k : ℕ} (v w : Fin k → V) (hc : ∀ i j, E (v i) (v j))
    (hd : ∀ i, ¬ E (w i) (v i)) (hp : ∀ i j, j < i → E (w i) (v j))
    (ha : cap E A a) (I : Finset (Fin k)) (hm : ∀ i ∈ I, v i ∈ A ∧ w i ∈ A) :
    I.card ≤ a := by
  let e : Fin I.card ↪o Fin k := I.orderEmbOfFin rfl
  exact ha I.card (fun i => v (e i)) (fun i => w (e i))
    (fun i => hm (e i) (I.orderEmbOfFin_mem rfl i)) (fun i j => hc (e i) (e j))
    (fun i => hd (e i)) (fun i j h => hp (e i) (e j) (e.strictMono h))

/-- A forbidden diagonal in a join stays in one factor. Separate the indices by
the location of the pivot. The two subsequences use their own skew budgets. -/
lemma cap_join (hs : ∀ u v, E u v → E v u) (ha : cap E A a) (hb : cap E B b)
    (hj : ∀ u ∈ A, ∀ v ∈ B, E u v) (hu : U ⊆ A ∪ B) : cap E U (a+b) := by
  intro k v w hm hc hd hp
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun i => v i ∈ A)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have h₁ : ((univ : Finset (Fin k)).filter (fun i => v i ∈ A)).card ≤ a := by
    apply cap_subseq v w hc hd hp ha
    intro i hi
    have hva := (mem_filter.mp hi).2
    refine ⟨hva,?_⟩
    exact (mem_union.mp (hu (hm i).2)).resolve_right
      (fun hwb => hd i (hs _ _ (hj _ hva _ hwb)))
  have h₂ : ((univ : Finset (Fin k)).filter (fun i => v i ∉ A)).card ≤ b := by
    apply cap_subseq v w hc hd hp hb
    intro i hi
    have hvb := (mem_union.mp (hu (hm i).1)).resolve_left (mem_filter.mp hi).2
    refine ⟨hvb,?_⟩
    exact (mem_union.mp (hu (hm i).2)).resolve_left (fun hwa => hd i (hj _ hwa _ hvb))
  exact hsplit ▸ Nat.add_le_add h₁ h₂

lemma cap_join_sdiff (hs : ∀ u v, E u v → E v u)
    (ha : cap E T a) (hb : cap E (U \ T) b)
    (hj : ∀ u ∈ T, ∀ v ∈ U \ T, E u v) : cap E U (a+b) := by
  apply cap_join hs ha hb hj
  intro x hx
  by_cases ht : x ∈ T
  · exact mem_union.mpr (Or.inl ht)
  · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx,ht⟩))

lemma cap_nb_sdiff (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hb : cap E (U \ T) b) (hy : y ∈ U \ T) (hx : x ∈ U \ T) (hf : ¬ E x y) :
    1 ≤ b ∧ cap E (nb E U y \ T) (b-1) := by
  have heq : nb E U y \ T = nb E (U \ T) y := by
    ext z
    simp only [mem_sdiff,nb_mem]
    tauto
  rw [heq]
  exact cap_pay hr hs hb hy hx hf

/-- A cut outside the distinguished factor preserves it and pays from the outside
budget. The witness need only be specified as an ambient vertex. -/
lemma cap_join_cut (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (ht : T ⊆ U) (hj : ∀ u ∈ T, ∀ v ∈ U \ T, E u v)
    (hb : cap E (U \ T) b) (hy : y ∈ U \ T) (hx : x ∈ U) (hf : ¬ E x y) :
    T ⊆ nb E U y ∧ 1 ≤ b ∧ cap E (nb E U y \ T) (b-1) := by
  have hxo := mem_sdiff.mpr ⟨hx,fun ht' : x ∈ T => hf (hj _ ht' _ hy)⟩
  refine ⟨?_,cap_nb_sdiff hr hs hb hy hxo hf⟩
  intro z hz
  exact nb_mem.mpr ⟨⟨fun he => (mem_sdiff.mp hy).2 (he ▸ hz),ht hz⟩,hj _ hz _ hy⟩

/-- Transfer a local facewise comparison to a join with an unchanged outside
factor. A new clique can only have old nonedges inside the distinguished factor.
The link pays the full outside budget plus the local link budget. -/
theorem comp_join (hxs : ∀ u v, X u v → X v u) (hys : ∀ u v, Y u v → Y v u)
    (hxy : ∀ u v, X u v → Y u v)
    (_ht : T ⊆ U) (hj : ∀ u ∈ T, ∀ v ∈ U \ T, X u v)
    (hout : ∀ u ∈ U \ T, ∀ v ∈ U \ T, Y u v → X u v)
    (hb : cap Y (U \ T) b)
    (hcomp : ∀ W ⊆ T, face Y W → ¬ face X W →
      ∃ d e : ℕ, d + e < a ∧ cap X W d ∧
        cap Y ((T \ W).filter (fun x => ∀ y ∈ W, Y x y)) e) :
    ∀ W ⊆ U, face Y W → ¬ face X W →
      ∃ d e : ℕ, d + e < a+b ∧ cap X W d ∧
        cap Y ((U \ W).filter (fun x => ∀ y ∈ W, Y x y)) e := by
  intro W hw hy hn
  have hbad : ∀ u ∈ W, ∀ v ∈ W, ¬ X u v → u ∈ T ∧ v ∈ T := by
    intro u hu v hv hf
    by_cases hu' : u ∈ T
    · refine ⟨hu',?_⟩
      exact Classical.byContradiction (fun hv' => hf (hj _ hu' _ (mem_sdiff.mpr ⟨hw hv,hv'⟩)))
    have huo : u ∈ U \ T := mem_sdiff.mpr ⟨hw hu,hu'⟩
    by_cases hv' : v ∈ T
    · exact False.elim (hf (hxs _ _ (hj _ hv' _ huo)))
    exact False.elim (hf (hout _ huo _ (mem_sdiff.mpr ⟨hw hv,hv'⟩) (hy u hu v hv)))
  have hyt : face Y (W ∩ T) :=
    fun u hu v hv => hy u (mem_inter.mp hu).1 v (mem_inter.mp hv).1
  have hnt : ¬ face X (W ∩ T) := by
    intro h
    apply hn
    intro u hu v hv
    by_contra hf
    obtain ⟨hu',hv'⟩ := hbad u hu v hv hf
    exact hf (h u (mem_inter.mpr ⟨hu,hu'⟩) v (mem_inter.mpr ⟨hv,hv'⟩))
  obtain ⟨d,e,hde,hd,he⟩ := hcomp (W ∩ T) (fun _ h => (mem_inter.mp h).2) hyt hnt
  refine ⟨d,e+b,by omega,?_,?_⟩
  · intro k v w hm hc hdiag hp
    refine hd k v w ?_ hc hdiag hp
    intro i
    obtain ⟨hw',hv'⟩ := hbad _ (hm i).2 _ (hm i).1 (hdiag i)
    exact ⟨mem_inter.mpr ⟨(hm i).1,hv'⟩,mem_inter.mpr ⟨(hm i).2,hw'⟩⟩
  · apply cap_join hys he hb
    · intro u hu v hv
      have hut := (mem_sdiff.mp (mem_filter.mp hu).1).1
      exact hxy u v (hj u hut v hv)
    · intro u hu
      obtain ⟨hum,huy⟩ := mem_filter.mp hu
      obtain ⟨huu,hnu⟩ := mem_sdiff.mp hum
      by_cases hut : u ∈ T
      · apply mem_union.mpr
        refine Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hut,?_⟩,?_⟩)
        · exact fun h => hnu (mem_inter.mp h).1
        · exact fun v hv => huy v (mem_inter.mp hv).1
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨huu,hut⟩))

end
end RipsCompare
end

open RipsCompare RipsGate in
open scoped Classical in
theorem rips_signed_cut_detection {V : Type*} [Fintype V] [LinearOrder V] {K : Type*} [Field K]
    {E : V → V → Prop} {U S : Finset V} {N : ℕ}
    (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hN : 2 ≤ N) (hS : S ⊆ U)
    (hcap : ∀ y ∈ S, ∀ x ∈ S, y ≠ x → cap E (nb E (nb E U y) x) (N-2))
    (hac : ac K (N-1) (indFlag E (U \ S)))
    (c : Finset V → K) (hc : su (indFlag E U) N c) (hz : simplicial_boundary c = 0)
    (hcut : ∀ y ∈ S, ∃ f, su (indFlag E (nb E U y)) N f ∧ simplicial_boundary f = cut y c) :
    ∃ g, su (indFlag E U) (N+1) g ∧ simplicial_boundary g = c := by
  exact RipsCompare.signed_cut_detection hr hs hN hS hcap hac c hc hz hcut
