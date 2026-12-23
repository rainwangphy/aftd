import AFTD.Prelude

/-!
# two_list_coloring_of_regular_patches

Topic: graphs   Node: 8da0aa731e07

Provenance: helper lemma. Helper for OP-3007, IN-1653. A variant of the representative and orientation arguments in arXiv:2612.04413, Lemma 13, with an explicit local hypothesis in the regular case and a direct proof of the list lifting step.

Let F be a finite family of sets of cardinality r>0 on a finite type, with each vertex in at most r sets. Suppose every nonempty subfamily with all its used vertices of degree r has the following property. One can two-color a subset S meeting at least one member so that every member touching S already contains two differently colored points of S. Then for any lists of at least two natural numbers, there is a coloring from the lists with no monochromatic member of F.
-/

open Finset SimpleGraph
namespace FiveChain
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
set_option maxHeartbeats 800000

def Mixed (A : Finset V) (c : V → Prop) := ∃ x ∈ A, ∃ y ∈ A, c x ≠ c y

def Degree (F : Finset (Finset V)) (x : V) := (F.filter (x ∈ ·)).card

omit [Fintype V] in
private lemma count (H : Finset (Finset V)) (uniform : ∀ E ∈ H, E.card = r) :
    H.card*r = ∑ x ∈ H.biUnion id, Degree H x := by
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=H) (t:=H.biUnion id) (fun (E : Finset V) (x : V) => x ∈ E)
  change (∑ E ∈ H, ((H.biUnion id).filter (· ∈ E)).card) = _ at eq
  have h (E) (e : E ∈ H) : (H.biUnion id).filter (· ∈ E) = E := by
    ext x
    exact mem_filter.trans ⟨And.right,fun hx => ⟨mem_biUnion.mpr ⟨E,e,hx⟩,hx⟩⟩
  rw [← show (∑ _E ∈ H, r) = H.card*r by simp]
  exact (sum_congr rfl fun E e => by rw [h E e,uniform E e]).trans eq

omit [Fintype V] in
private lemma matching (F : Finset (Finset V)) (hr : 0 < r)
    (unif : ∀ E ∈ F, E.card = r) (deg : ∀ x, Degree F x ≤ r) :
    ∃ f : ↥F → V, Function.Injective f ∧ ∀ E, f E ∈ E.val := by
  apply (all_card_le_biUnion_card_iff_exists_injective (fun E : ↥F => E.val)).mp
  intro S
  let H := S.image Subtype.val
  have sub : H ⊆ F := by
    intro E he
    obtain ⟨e,_,rfl⟩ := mem_image.mp he
    exact e.property
  have le (x) (_ : x ∈ H.biUnion id) : Degree H x ≤ r :=
    (card_le_card (filter_subset_filter _ sub)).trans (deg x)
  have h := (count H (fun E e => unif E (sub e))).trans_le (sum_le_sum le)
  have equ : H.biUnion id = S.biUnion (fun E => E.val) := by
    ext x
    simp [H,mem_biUnion]
  rw [equ,sum_const,smul_eq_mul] at h
  simp only [H,card_image_of_injective _ Subtype.val_injective] at h
  exact Nat.le_of_mul_le_mul_right h hr

-- Any nonconstant two-coloring suffices in the presence of distinct representatives.
omit [Fintype V] [DecidableEq V] in
private lemma liftLists (F : Finset (Finset V)) (f : ↥F → V) (inj : Function.Injective f)
    (mem : ∀ E, f E ∈ E.val) (c : V → Prop) (mix : ∀ E ∈ F, Mixed E c)
    (L : V → Finset ℕ) (sz : ∀ x, 2 ≤ (L x).card) :
    ∃ d : V → ℕ, (∀ x, d x ∈ L x) ∧ ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, d x ≠ d y := by
  classical
  have pick (E : ↥F) : ∃ y ∈ E.val, c (f E) ≠ c y := by
    obtain ⟨x,hx,y,hy,n⟩ := mix _ E.property
    by_cases e : c (f E) = c x
    · exact ⟨y,hy,e.symm ▸ n⟩
    exact ⟨x,hx,e⟩
  choose g mg diff using pick
  have pair (x : V) : ∃ a ∈ L x, ∃ b ∈ L x, a < b := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (sz x)
    rcases ne.lt_or_gt with h|h
    · exact ⟨a,ha,b,hb,h⟩
    exact ⟨b,hb,a,ha,h⟩
  choose l hl u hu lt using pair
  let a := fun x => if c x then l x else u x
  let b := fun x => if c x then u x else l x
  let T : (V → Prop) →o (V → Prop) :=
    ⟨fun z x => ∃ E, f E=x ∧ (a x = a (g E) ∨ a x = b (g E) ∧ z (g E)),
     by
      rintro z w h x ⟨E,e,dis⟩
      exact ⟨E,e,dis.imp_right (fun q => ⟨q.1,h _ q.2⟩)⟩⟩
  let z := T.lfp
  have fixed (E) : z (f E) ↔ a (f E) = a (g E) ∨ a (f E) = b (g E) ∧ z (g E) := by
    have h : T z (f E) = z (f E) := congrFun T.map_lfp _
    rw [← h]
    constructor
    · rintro ⟨D,eq,d⟩
      rwa [inj eq] at d
    exact fun d => ⟨E,rfl,d⟩
  let d := fun x => if z x then b x else a x
  refine ⟨d, fun x => ?_, fun E e => ?_⟩
  · dsimp [d,b,a]
    split_ifs <;> first | exact hl x | exact hu x
  let i : ↥F := ⟨E,e⟩
  refine ⟨f i,mem i,g i,mg i,?_⟩
  have H := fixed i
  have N := diff i
  have X := lt (f i)
  have Y := lt (g i)
  dsimp [d,a,b] at H ⊢
  grind

-- Isolate one or more constraints together with every constraint they touch.
def Patch (F : Finset (Finset V)) : Prop :=
  ∃ S : Finset V, ∃ c : V → Prop, (∃ E ∈ F, ∃ x ∈ E, x ∈ S) ∧
    ∀ E ∈ F, (∃ x ∈ E, x ∈ S) → ∃ x ∈ E, x ∈ S ∧ ∃ y ∈ E, y ∈ S ∧ c x ≠ c y

private lemma spare (F : Finset (Finset V)) (f : ↥F → V)
    (inj : Function.Injective f) (mem : ∀ E, f E ∈ E.val)
    (v : V) (hv : v ∈ F.biUnion id) (free : ∀ E, f E ≠ v) : Patch F := by
  classical
  let ok := fun S : Finset V => v ∈ S ∧ ∃ c : V → Prop,
     ∀ E, f E ∈ S → ∃ y ∈ E.val, y ∈ S ∧ c (f E) ≠ c y
  have ne : (univ.filter ok).Nonempty := by
    exact ⟨{v},mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,fun _ => True,
      fun E h => (free E (mem_singleton.mp h)).elim⟩⟩
  obtain ⟨S,s,maxS⟩ := exists_max_image _ card ne
  obtain ⟨vs,c,hc⟩ := (mem_filter.mp s).2
  obtain ⟨A,ha,va⟩ := mem_biUnion.mp hv
  refine ⟨S,c,⟨A,ha,v,va,vs⟩,?_⟩
  rintro E e ⟨x,hx,sx⟩
  let i : ↥F := ⟨E,e⟩
  by_cases h : f i ∈ S
  · exact ⟨f i,mem i,h,hc i h⟩
  let b := fun y => if y ∈ S then c y else ¬c x
  have good : ok (insert (f i) S) := by
    refine ⟨mem_insert_of_mem vs,b,?_⟩
    intro j hj
    rcases mem_insert.mp hj with eq|sj
    · have eq' := inj eq
      subst j
      refine ⟨x,hx,mem_insert_of_mem sx,?_⟩
      simp [b,h,sx]
    obtain ⟨y,hy,sy,ny⟩ := hc j sj
    exact ⟨y,hy,mem_insert_of_mem sy,by simpa [b,sj,sy] using ny⟩
  have q := maxS _ (mem_filter.mpr ⟨mem_univ _,good⟩)
  rw [card_insert_of_notMem h] at q
  omega

private lemma ordinary (F : Finset (Finset V)) (hr : 0 < r)
    (unif : ∀ E ∈ F, E.card = r) (deg : ∀ x, Degree F x ≤ r)
    (reg : ∀ H ⊆ F, H.Nonempty → (∀ x ∈ H.biUnion id, Degree H x = r) → Patch H) :
    ∃ c, ∀ E ∈ F, Mixed E c := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with eq|ne
    · exact ⟨fun _ => True,by simp [eq]⟩
    obtain ⟨f,inj,mem⟩ := matching F hr unif deg
    have patch : Patch F := by
      by_cases sur : ∀ v ∈ F.biUnion id, ∃ E, f E = v
      · apply reg F (by rfl) ne
        refine (sum_eq_sum_iff_of_le (s:=F.biUnion id) (fun x _ => deg x)).mp ?_
        have h : (F.biUnion id).card ≤ F.card := by
          have s : F.biUnion id ⊆ univ.image f := fun v hv => by simpa using sur v hv
          simpa using (card_le_card s).trans card_image_le
        rw [← count F unif,sum_const,smul_eq_mul]
        exact le_antisymm (by
          have t := sum_le_sum (s:=F.biUnion id) (fun x _ => deg x)
          rwa [← count F unif,sum_const,smul_eq_mul] at t) (Nat.mul_le_mul_right _ h)
      push Not at sur
      obtain ⟨v,hv,no⟩ := sur
      exact spare F f inj mem v hv no
    obtain ⟨S,c,⟨A,ha,x,hx,sx⟩,paint⟩ := patch
    let H := F.filter (fun E => ¬∃ x ∈ E, x ∈ S)
    have sub : H ⊆ F := filter_subset _ _
    have strict : H ⊂ F := ⟨sub,fun bad => (mem_filter.mp (bad ha)).2 ⟨x,hx,sx⟩⟩
    obtain ⟨b,hb⟩ := ih H strict (fun E h => unif E (sub h))
      (fun v => (card_le_card (filter_subset_filter _ sub)).trans (deg v))
      (fun K k => reg K (k.trans sub))
    refine ⟨fun v => if v ∈ S then c v else b v,?_⟩
    intro E e
    by_cases h : ∃ v ∈ E, v ∈ S
    · obtain ⟨u,hu,su,v,hv,sv,d⟩ := paint E e h
      exact ⟨u,hu,v,hv,by simpa [su,sv] using d⟩
    obtain ⟨u,hu,v,hv,d⟩ := hb E (mem_filter.mpr ⟨e,h⟩)
    have ns : ∀ v ∈ E, v ∉ S := fun v hv sv => h ⟨v,hv,sv⟩
    exact ⟨u,hu,v,hv,by simpa [ns u hu,ns v hv] using d⟩

end FiveChain
open FiveChain

theorem two_list_coloring_of_regular_patches {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (F : Finset (Finset V)) (hr : 0 < r)
    (unif : ∀ E ∈ F, E.card = r) (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ r)
    (reg : ∀ H ⊆ F, H.Nonempty → (∀ x ∈ H.biUnion id, (H.filter (x ∈ ·)).card = r) →
      ∃ S : Finset V, ∃ c : V → Prop, (∃ E ∈ H, ∃ x ∈ E, x ∈ S) ∧
       ∀ E ∈ H, (∃ x ∈ E, x ∈ S) → ∃ x ∈ E, x ∈ S ∧ ∃ y ∈ E, y ∈ S ∧ c x ≠ c y)
    (L : V → Finset ℕ) (sz : ∀ x, 2 ≤ (L x).card) :
    ∃ d : V → ℕ, (∀ x, d x ∈ L x) ∧ ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, d x ≠ d y := by
  obtain ⟨f,inj,mem⟩ := FiveChain.matching F hr unif deg
  obtain ⟨c,mc⟩ := FiveChain.ordinary F hr unif deg reg
  exact FiveChain.liftLists F f inj mem c mc L sz
