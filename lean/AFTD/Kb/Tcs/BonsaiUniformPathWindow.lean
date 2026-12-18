import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiStretchSeriesRead
import AFTD.Kb.Tcs.BonsaiGridDiagonalInjective
import AFTD.Kb.Tcs.BonsaiGridPoleRecovery
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# bonsai_uniform_path_window

Topic: combinatorics   Node: fbd0e679cf2a

Provenance: original. Related work: OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Separation of rooted trees expanded by uniform paths. Experiment 66982.

Let n,M,N be naturals with n=M times N and M strictly greater than N times (N+1). Let A and B be inclusive rooted ancestor orders on Fin n. For each order assume that whenever the number of inclusive ancestors of a vertex r is not divisible by M, some vertex t has inclusive descendant set exactly the proper descendants of r. If the hook moments agree at all orders m with 0<m≤n then some permutation of Fin n preserves and reflects the ancestor orders.
-/

namespace BonsaiStretch
open Finset BonsaiCrown BonsaiSeries BonsaiBoxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
local notation "W" => PowerSeries (Polynomial ℝ)
variable {n M : ℕ} {A B : Fin n → Fin n → Prop}
local notation "F" => Finset (Fin n)
variable {U V : Finset (Fin n)} {r : Fin n}
def tiled (A : Fin n → Fin n → Prop) (M : ℕ) :=
  ∀ r, ¬ M ∣ (upper A r).card → ∃ t, (lower A r).erase r = lower A t
def start (A : Fin n → Fin n → Prop) (M : ℕ) (U : F) :=
  (∀ x ∈ U, ∀ y, A x y → y ∈ U) ∧
  ∀ r ∈ U, (∀ x ∈ U, A x r → x=r) → M ∣ (upper A r).card - 1
inductive Chain (A : Fin n → Fin n → Prop) (V : F) : ℕ → F → Prop
  | nil : Chain A V 0 V
  | next {j : ℕ} {U : F} (r : Fin n) (nr : r ∉ U) (h : ∀ y ∈ U, A r y)
      (t : Chain A V j U) : Chain A V (j+1) (insert r U)

lemma shift (ha : is_bonsai_ancestor_order A) (t : Fin n)
    (h : t ∈ (lower A r).erase r)
    (m : ∀ z ∈ (lower A r).erase r, A z t → z=t) :
    (upper A t).card = (upper A r).card+1 := by
  obtain ⟨ne,b⟩ := mem_erase.mp h
  have relat := lo.mp b
  have n : t ∉ upper A r := fun k => ne (ha.2.1 _ _ (up.mp k) relat)
  have q : upper A t = insert t (upper A r) := by
    ext z
    rw [up,mem_insert,up]
    constructor
    · intro g
      rcases ha.2.2.2.2 z r t g relat with e|e
      · exact .inr e
      by_cases c : z=r
      · subst z; exact .inr (ha.1 _)
      exact .inl (m z (mem_erase.mpr ⟨c,lo.mpr e⟩) g)
    rintro (e|e)
    · subst z; exact ha.1 _
    exact ha.2.2.1 _ _ _ e relat
  rw [q,card_insert_of_notMem n]

lemma tailStart (ha : is_bonsai_ancestor_order A) (d : M ∣ (upper A r).card) :
    start A M ((lower A r).erase r) := by
  constructor
  · intro x hx y h
    obtain ⟨ne,b⟩ := mem_erase.mp hx
    have v := lo.mp b
    refine mem_erase.mpr ⟨?_,lo.mpr (ha.2.2.1 _ _ _ v h)⟩
    rintro rfl
    exact ne (ha.2.1 _ _ h v)
  intro t h m
  rwa [shift ha t h m,Nat.add_sub_cancel]

lemma strip (ha : is_bonsai_ancestor_order A) (tile : tiled A M)
    (r : Fin n) (d : M ∣ (upper A r).card-1) (hm : 0<M) :
    ∃ V, start A M V ∧ Chain A V M (lower A r) := by
  have ht : 0 < (upper A r).card := card_pos.mpr ⟨r,up.mpr (ha.1 _)⟩
  let c := (upper A r).card-1
  have mc : M ∣ c := d
  suffices ∀ j < M, ∀ z, (upper A z).card+j=c+M →
      ∃ V, start A M V ∧ Chain A V (j+1) (lower A z) by
    have a := this (M-1) (by omega) r (by unfold c; omega)
    rwa [Nat.sub_add_cancel hm] at a
  intro j
  induction j with
  | zero =>
    intro _ z e
    have dv : M ∣ (upper A z).card := by
      rw [Nat.add_zero] at e
      rw [e]; exact dvd_add mc dvd_rfl
    refine ⟨_,tailStart ha dv,?_⟩
    have h := Chain.next z (notMem_erase z (lower A z))
      (fun _ hy => lo.mp (mem_erase.mp hy).2) (Chain.nil (A:=A))
    rwa [insert_erase (lo.mpr (ha.1 _))] at h
  | succ j ih =>
    intro l z e
    have nd : ¬ M ∣ (upper A z).card := by
      intro b
      have u : M ∣ (upper A z).card+(j+1) := e.symm ▸ dvd_add mc dvd_rfl
      exact l.not_ge (Nat.le_of_dvd (Nat.succ_pos j) ((Nat.dvd_add_right b).mp u))
    obtain ⟨t,h⟩ := tile z nd
    have u : t ∈ (lower A z).erase z := h.symm ▸ lo.mpr (ha.1 _)
    have o : (upper A t).card = (upper A z).card+1 :=
      shift ha t u (fun x hx a => ha.2.1 x t a (lo.mp (h ▸ hx)))
    obtain ⟨V,v,chain⟩ := ih (by omega) t (by omega)
    rw [←h] at chain
    have step := Chain.next z (notMem_erase z (lower A z))
      (fun _ hy => lo.mp (mem_erase.mp hy).2) chain
    rw [insert_erase (lo.mpr (ha.1 _))] at step
    exact ⟨V,v,step⟩

lemma Chain.card {j : ℕ} (t : Chain A V j U) : U.card = j+V.card := by
  induction t with
  | nil => simp
  | next r nr _ _ ih => rw [card_insert_of_notMem nr,ih]; omega
lemma Chain.sub {j : ℕ} (t : Chain A V j U) : V ⊆ U := by
  induction t with
  | nil => exact Subset.refl _
  | next r _ _ _ ih => exact fun _ hx => mem_insert_of_mem (ih hx)

lemma Chain.eq (ha : is_bonsai_ancestor_order A) {j : ℕ} (t : Chain A V j U)
    {D : W} (h : links (hooks A V) D) :
    form A U - ratio = (x*y)^j * (form A V - ratio) ∧
    ∃ E, links (hooks A U) E ∧ E+form A U-1 = x^j*(D+form A V-1) := by
  induction t with
  | nil => exact ⟨by simp,D,h,by simp⟩
  | @next j U r nr top t ih =>
    obtain ⟨p,E,l,u⟩ := ih
    obtain ⟨a,b⟩ := attach ha r nr top
    constructor
    · rw [a,pow_succ',mul_assoc (x*y) ((x*y)^j),←p]
      linear_combination fixed
    refine ⟨1-(1-x+x*y*form A U)+x*(E+form A U-1),?_,?_⟩
    · rw [b,show (1-x+x*y*form A U)-1+x*hooks A U =
          ((1-x+x*y*form A U)+x*hooks A U)-1 by ring]
      have d := l.push (P:=form A U)
      intro i hi
      rw [d i hi,map_sub,map_sub,PowerSeries.coeff_one,PowerSeries.coeff_one]
      simp [hi.ne']
    rw [a,pow_succ',mul_assoc x (x^j),←u]
    ring

lemma Chain.root (ha : is_bonsai_ancestor_order A) (t : Chain A V M U)
    {N : ℕ} (v : certified M N (form A V) (hooks A V)) :
    rooted M (N+1) (form A U) (hooks A U) := by
  obtain ⟨a,D,h,b⟩ := v
  obtain ⟨p,E,l,u⟩ := t.eq ha h
  exact ⟨by rw [p]; exact topShift _ _ a,E,l,by
    rw [u]
    rw [add_sub_assoc]
    exact vertical (b.add (a.smaller le_rfl (fun _ _ _ => trivial)))⟩


lemma partition (ha : is_bonsai_ancestor_order A) (u : start A M U) (h : U.Nonempty) :
    ∃ r ∈ U, lower A r ⊆ U ∧ M ∣ (upper A r).card - 1 ∧
      start A M (U \ lower A r) ∧ apart A (lower A r) (U \ lower A r) := by
  obtain ⟨r,hr,l⟩ := exists_min_image U (fun z => (upper A z).card) h
  have top (x) (hx : x ∈ U) (b : A x r) : x=r := by
    by_contra ne
    have sub : upper A x ⊂ upper A r := by
      refine ⟨fun _ hy => up.mpr (ha.2.2.1 _ _ _ (up.mp hy) b),?_⟩
      exact fun t => ne (ha.2.1 _ _ b (up.mp (t (up.mpr (ha.1 _)))))
    exact (l x hx).not_gt (card_lt_card sub)
  have d : apart A (lower A r) (U \ lower A r) := by
    intro x hx y hy
    obtain ⟨v,t⟩ := mem_sdiff.mp hy
    have e := lo.mp hx
    refine ⟨fun b => t (lo.mpr (ha.2.2.1 _ _ _ e b)),fun b => ?_⟩
    rcases ha.2.2.2.2 y r x b e with a|a
    · exact t (lo.mpr (by rw [top y v a]; exact ha.1 _))
    exact t (lo.mpr a)
  refine ⟨r,hr,fun _ hx => u.1 _ hr _ (lo.mp hx),u.2 r hr top,⟨?_,?_⟩,d⟩
  · intro x hx y a
    exact mem_sdiff.mpr ⟨u.1 x (mem_sdiff.mp hx).1 y a,fun e => (d y e x hx).2 a⟩
  intro z hz m
  refine u.2 z (mem_sdiff.mp hz).1 ?_
  intro x hx a
  exact m x (mem_sdiff.mpr ⟨hx,fun e => (d x e z hz).1 a⟩) a

lemma build (ha : is_bonsai_ancestor_order A) (tile : tiled A M) (hm : 0<M)
    (U : F) (u : start A M U) :
    ∃ N, U.card = M*N ∧ certified M N (form A U) (hooks A U) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|h
    · refine ⟨0,by simp,?_⟩
      simpa [form,hooks,summand,term,BonsaiBoundedRoot.hull] using BonsaiBoxes.empty M
    obtain ⟨r,hr,b,d,w,a⟩ := partition ha u h
    obtain ⟨V,v,t⟩ := strip ha tile r d hm
    have le := card_le_card b
    have lt : V ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨t.sub.trans b,fun e => by
      have := t.card
      rw [e] at this
      omega⟩
    obtain ⟨N,sz,bu⟩ := ih V lt v
    have ls : U \ lower A r ⊂ U := ⟨sdiff_subset,fun p =>
      (mem_sdiff.mp (p hr)).2 (lo.mpr (ha.1 _))⟩
    obtain ⟨K,sk,bw⟩ := ih _ ls w
    have c := t.root ha bu
    have dj : Disjoint (lower A r) (U \ lower A r) :=
      disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hz).2 hy
    have q := card_union_of_disjoint dj
    obtain ⟨p,y⟩ := splitForm a dj
    rw [union_sdiff_of_subset b] at p y q
    refine ⟨N+1+K,?_,?_⟩
    · rw [q,t.card,sk,sz]; ring
    rw [p,y]
    exact BonsaiBoxes.union c.cert bw

lemma whole (ha : is_bonsai_ancestor_order A) (tile : tiled A M) (hm : 0<M)
    {N : ℕ} (size : n=M*N) :
    rooted M N (form A univ) (hooks A univ) := by
  obtain ⟨r,hr⟩ := ha.2.2.2.1
  have e : upper A r = {r} := by
    ext x
    rw [up,mem_singleton]
    exact ⟨fun t => ha.2.1 _ _ t (hr _),by rintro rfl; exact ha.1 _⟩
  obtain ⟨V,v,t⟩ := strip ha tile r (by simp [e]) hm
  obtain ⟨k,s,c⟩ := build ha tile hm V v
  have l : lower A r = univ := by ext; simp [hr]
  have eq := t.card
  rw [l,card_univ,Fintype.card_fin,s,size] at eq
  have d : N=k+1 := Nat.eq_of_mul_eq_mul_left hm (by rw [Nat.mul_succ]; omega)
  rw [←l,d]
  exact t.root ha c

lemma convertTile (A : Fin n → Fin n → Prop) (M : ℕ)
    (u : ∀ r, ¬ M ∣ {z | A z r}.ncard → ∃ t, {z | A r z ∧ z≠r} = {z | A t z}) : tiled A M := by
  intro r h
  have c : {z | A z r}.ncard = (upper A r).card := by
    rw [←Set.ncard_coe_finset]; congr 1; ext; simp
  obtain ⟨t,e⟩ := u r (by rwa [c])
  refine ⟨t,?_⟩
  ext x
  rw [mem_erase,lo,lo,and_comm]
  exact Set.ext_iff.mp e x
end
end BonsaiStretch

theorem bonsai_uniform_path_window {n M N : ℕ} (size : n=M*N) (large : N*(N+1)<M)
    (A B : Fin n → Fin n → Prop) (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (u : ∀ r, ¬ M ∣ {z | A z r}.ncard → ∃ t, {z | A r z ∧ z≠r} = {z | A t z})
    (v : ∀ r, ¬ M ∣ {z | B z r}.ncard → ∃ t, {z | B r z ∧ z≠r} = {z | B t z})
    (h : ∀ m : ℕ, 0 < m → m ≤ n → bonsai_hook_moment A m = bonsai_hook_moment B m) :
    ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  have hm : 0 < M := by omega
  have r := BonsaiStretch.whole ha (BonsaiStretch.convertTile A M u) hm size
  have s := BonsaiStretch.whole hb (BonsaiStretch.convertTile B M v) hm size
  exact BonsaiStretch.reconstruct ha hb (BonsaiBoxes.fixRoot large r s (BonsaiStretch.hookEq h))
