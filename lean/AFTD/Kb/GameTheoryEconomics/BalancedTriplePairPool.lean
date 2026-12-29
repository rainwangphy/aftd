import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_pair_pool

Topic: fair_division   Node: 26c67f72e5bf

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. For the residual thresholds in balanced_triple_core_single_bad. Strengthens the witness alternative of balanced_triple_pivot_dichotomy by fixing pairs independently of the pool element. See experiment 91169 and the campaign note pool.md.

Let n, s and r be natural numbers with r < n. On any finite ground set of size 3n+s let H be a predicate on subsets. Suppose every family of disjoint triples satisfying H has at most r members. Then there exist a pool of s+n−r elements and n disjoint pairs outside the pool. For each of the pairs, adjoining a pool element yields a triple satisfying H for at most one choice of that element.
-/

open Finset Pivot3290
set_option maxHeartbeats 1300000
namespace PairPool3369
variable {α : Type} [DecidableEq α]
variable {H : Finset α → Prop} {U Z V T e f p : Finset α} {M A : Family α}
variable {a b u v : α} {k : ℕ}

def quiet (H : Finset α → Prop) (Z p : Finset α) :=
  ∀ x ∈ Z, ∀ y ∈ Z, H (insert x p) → H (insert y p) → x = y

def fits (H : Finset α → Prop) (Z V : Finset α) (k : ℕ) :=
  ∃ P : Family α, P.card = k ∧ apart P ∧
    ∀ p ∈ P, p.card = 2 ∧ p ⊆ V ∧ Disjoint p Z ∧ quiet H Z p

lemma empty : fits H Z V 0 := ⟨∅, rfl, by simp [apart], by simp⟩

lemma enlarge (h : fits H Z V k) (le : V ⊆ T) : fits H Z T k := by
  obtain ⟨P, c, ap, hp⟩ := h
  refine ⟨P, c, ap, fun p h => ?_⟩
  obtain ⟨a,b,d,q⟩ := hp p h
  exact ⟨a,b.trans le,d,q⟩

lemma add (h : fits H Z V k) (c : p.card = 2) (off : Disjoint p V)
    (out : Disjoint p Z) (ok : quiet H Z p) (s : p ⊆ T) (le : V ⊆ T) :
    fits H Z T (k+1) := by
  obtain ⟨P, size, ap, hp⟩ := h
  have sep : ∀ q ∈ P, Disjoint p q := fun q hq => off.mono_right (hp q hq).2.1
  have new : p ∉ P := by
    intro h
    have eq := (disjoint_self_iff_empty p).mp (sep p h)
    simp [eq] at c
  refine ⟨insert p P, by rw [card_insert_of_notMem new, size], ?_, ?_⟩
  · intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | hxP
    · exact sep _ ((mem_insert.mp hy).resolve_left ne.symm)
    rcases mem_insert.mp hy with rfl | hy
    · exact (sep _ hxP).symm
    exact ap x hxP y hy ne
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨c, s, out, ok⟩
    obtain ⟨a,b,d,g⟩ := hp q hq
    exact ⟨a,b.trans le,d,g⟩

lemma fromU (hm : optimal H U M) (tu : T ⊆ U) (zu : Z ⊆ U)
    (off : Disjoint T Z) (sz : T.card = 2*k) : fits H Z T k := by
  induction k generalizing T with
  | zero => exact empty
  | succ k ih =>
    obtain ⟨p,pt,cp⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    have h : fits H Z (T \ p) k := ih (sdiff_subset.trans tu) (off.mono_left sdiff_subset)
      (by rw [card_sdiff_of_subset pt]; omega)
    refine add h cp disjoint_sdiff (off.mono_left pt) ?_ pt sdiff_subset
    intro x hx _ _ high _
    have out : x ∉ p := disjoint_right.mp off hx ∘ @pt x
    exact (lowU hm (insert_subset (zu hx) (pt.trans tu))
      (by rw [card_insert_of_notMem out,cp]) high).elim

def soft (H : Finset α → Prop) (U e : Finset α) :=
  ∃ a ∈ e, quiet H U (e.erase a)

lemma fill (hm : optimal H U M) (sub : A ⊆ M) (zu : Z ⊆ U) (tu : T ⊆ U)
    (all : ∀ e ∈ A, soft H Z e) (h : fits H Z T k) :
    fits H Z (A.biUnion id ∪ T) (A.card+k) := by
  induction A using Finset.induction_on with
  | empty => simpa using h
  | @insert e A fresh ih =>
    have he := sub (mem_insert_self e A)
    have sa := (subset_insert e A).trans sub
    obtain ⟨a,ha,q⟩ := all e (mem_insert_self e A)
    have eu := (hm.1 e he).2.2
    rw [biUnion_insert, card_insert_of_notMem fresh, Nat.add_right_comm]
    change fits H Z (e ∪ A.biUnion id ∪ T) _
    rw [union_assoc]
    apply add (ih sa fun b hb => all b (mem_insert_of_mem hb))
      (p := e.erase a) _ _ _ q
    · exact (erase_subset ..).trans subset_union_left
    · exact subset_union_right
    · rw [card_erase_of_mem ha,(hm.1 e he).1]
    · exact (disjoint_union_right.mpr ⟨away hm he sa fresh,eu.mono_right tu⟩).mono_left
        (erase_subset ..)
    · exact (eu.mono_right zu).mono_left (erase_subset ..)

lemma tips (no : ¬soft H U e) (ha : a ∈ e) (z : α) :
    ∃ x ∈ U, H (insert x (e.erase a)) ∧ x ≠ z := by
  by_contra! h
  exact no ⟨a,ha,fun x hx y hy h1 h2 => (h x hx h1).trans (h y hy h2).symm⟩

lemma across (hm : optimal H U M) (he : e ∈ M) (hf : f ∈ M)
    (ne : e ≠ f) (ha : a ∈ e) (hb : b ∈ f)
    (en : ¬soft H U e) (fn : ¬soft H Z f) (zu : Z ⊆ U)
    (hu : u ∈ U) (uz : u ∉ Z) (high : H (insert u (e.erase a))) :
    ∀ z ∈ U, ({a,b,z} : Finset α).card = 3 ∧ ¬ H {a,b,z} := by
  intro z hz
  obtain ⟨d, du, w, wu, dz, wz, dw, hA, hB⟩ :
      ∃ d ∈ U, ∃ w ∈ U, d ≠ z ∧ w ≠ z ∧ d ≠ w ∧
        H (insert d (e.erase a)) ∧ H (insert w (f.erase b)) := by
    by_cases h : u = z
    · subst z
      obtain ⟨d,du,hA,dz⟩ := tips en ha u
      obtain ⟨w,wz,hB,wd⟩ := tips fn hb d
      exact ⟨d,du,w,zu wz,dz,by grind only,wd.symm,hA,hB⟩
    obtain ⟨w,wz,hB,wd⟩ := tips fn hb z
    exact ⟨u,hu,w,zu wz,h,wd,by grind only,high,hB⟩
  have ca := pmCard (hm.1 e he).1 ha (disjoint_right.mp (hm.1 e he).2.2 du)
  have cb := pmCard (hm.1 f hf).1 hb (disjoint_right.mp (hm.1 f hf).2.2 wu)
  have ef := hm.2.1 e he f hf ne
  have eu := (hm.1 e he).2.2
  have fu := (hm.1 f hf).2.2
  have af : a ∉ f := disjoint_left.mp ef ha
  have be : b ∉ e := disjoint_right.mp ef hb
  have de : d ∉ e := disjoint_right.mp eu du
  have df : d ∉ f := disjoint_right.mp fu du
  have we : w ∉ e := disjoint_right.mp eu wu
  have wf : w ∉ f := disjoint_right.mp fu wu
  have ze : z ∉ e := disjoint_right.mp eu hz
  have zf : z ∉ f := disjoint_right.mp fu hz
  have cc : ({a,b,z} : Finset α).card = 3 := by
    exact card_eq_three.mpr ⟨a,b,z, by grind only, by grind only, by grind only, rfl⟩
  refine ⟨cc, augTwo hm he hf ne ?_ ?_ ?_ ca cb cc ?_ ?_ ?_ hA hB⟩
  · intro p hp
    simp only [mem_insert, mem_erase, mem_union] at hp ⊢
    grind only
  · intro p hp
    simp only [mem_insert, mem_erase, mem_union] at hp ⊢
    grind only
  · intro p hp
    simp only [mem_insert, mem_singleton, mem_union] at hp ⊢
    grind only
  · refine disjoint_left.mpr ?_
    intro p hp hq
    have hpq : p ∈ e → p ∉ f := fun h => disjoint_left.mp ef h
    simp only [mem_insert, mem_erase] at hp hq
    grind only
  · refine disjoint_left.mpr ?_
    intro p hp hq
    simp only [mem_insert, mem_erase, mem_singleton] at hp hq
    grind only
  · refine disjoint_left.mpr ?_
    intro p hp hq
    simp only [mem_insert, mem_erase, mem_singleton] at hp hq
    grind only

lemma lone (hm : optimal H U M) (he : e ∈ M) (no : ¬soft H U e)
    (hb : b ∈ e) (hu : u ∈ U) (zu : Z ⊆ U) (uz : u ∉ Z) : quiet H Z {b,u} := by
  obtain ⟨d,du,hA,dn⟩ := tips no hb u
  suffices one : ∀ z ∈ Z, H (insert z {b,u}) → z = d from
    fun x hx y hy h1 h2 => (one x hx h1).trans (one y hy h2).symm
  intro z zZ high
  by_contra zd
  have hz := zu zZ
  have uns : u ≠ z := fun eq => uz (eq.symm ▸ zZ)
  have ca := pmCard (hm.1 e he).1 hb (disjoint_right.mp (hm.1 e he).2.2 du)
  have eu := (hm.1 e he).2.2
  have ue : u ∉ e := disjoint_right.mp eu hu
  have ze : z ∉ e := disjoint_right.mp eu hz
  have de : d ∉ e := disjoint_right.mp eu du
  have cb : (insert z ({b,u} : Finset α)).card = 3 :=
    card_eq_three.mpr ⟨z,b,u, by grind only, uns.symm, by grind only, rfl⟩
  refine augOne hm he ?_ ?_ ca cb ?_ hA high
  · intro p hp
    simp only [mem_insert, mem_erase, mem_union] at hp ⊢
    grind only
  · intro p hp
    simp only [mem_insert, mem_singleton, mem_union] at hp ⊢
    grind only
  · refine disjoint_left.mpr ?_
    intro p hp hq
    simp only [mem_insert, mem_erase, mem_singleton] at hp hq
    grind only

lemma two (h : fits H Z V k)
    (ha : a ∈ e) (hb : b ∈ e) (ab : a ≠ b) (hu : u ∈ f) (hv : v ∈ f) (uv : u ≠ v)
    (ef : Disjoint e f) (old : Disjoint (e ∪ f) V) (out : Disjoint (e ∪ f) Z)
    (qa : quiet H Z {a,u}) (qb : quiet H Z {b,v})
    (le : e ∪ f ∪ V ⊆ T) : fits H Z T (k+2) := by
  have au : a ≠ u := fun eq => disjoint_left.mp ef ha (eq.symm ▸ hu)
  have bv : b ≠ v := fun eq => disjoint_left.mp ef hb (eq.symm ▸ hv)
  have av : a ≠ v := fun eq => disjoint_left.mp ef ha (eq.symm ▸ hv)
  have bu : b ≠ u := fun eq => disjoint_left.mp ef hb (eq.symm ▸ hu)
  have sub1 : ({a,u} : Finset α) ⊆ e ∪ f :=
    insert_subset (mem_union_left _ ha) (singleton_subset_iff.mpr (mem_union_right _ hu))
  have sub2 : ({b,v} : Finset α) ⊆ e ∪ f :=
    insert_subset (mem_union_left _ hb) (singleton_subset_iff.mpr (mem_union_right _ hv))
  have sa := sub1.trans (subset_union_left (s₂ := V))
  have sb := sub2.trans (subset_union_left (s₂ := V))
  have first := add h (card_pair au) (old.mono_left sub1) (out.mono_left sub1) qa
    (subset_union_left (s₂ := V)) subset_union_right
  apply add first (card_pair bv) _ (out.mono_left sub2) qb (sb.trans le)
    (union_subset (sa.trans le) (subset_union_right.trans le))
  exact disjoint_union_right.mpr ⟨by simp [ab,bu.symm,av,uv],old.mono_left sub2⟩

lemma crossQuiet (hm : optimal H U M) (he : e ∈ M) (hf : f ∈ M)
    (ne : e ≠ f) (ha : a ∈ e) (hb : b ∈ f)
    (en : ¬soft H U e) (fn : ¬soft H V f) (vu : V ⊆ U)
    (hu : u ∈ U) (uz : u ∉ V) (high : H (insert u (e.erase a)))
    (zu : Z ⊆ U) : quiet H Z {a,b} := by
  intro z hz _ _ high' _
  have bad := (across hm he hf ne ha hb en fn vu hu uz high z (zu hz)).2
  rw [show insert z ({a,b} : Finset α) = {a,b,z} by ext; simp; tauto] at high'
  exact (bad high').elim

lemma parts (hm : optimal H U M) (sub : A ⊆ M) (s t : ℕ)
    (len : U.card = 2*(t+1)+s) :
    ∃ Z ⊆ U, Z.card = s ∧ fits H Z (A.biUnion id ∪ U) (A.card+(t+1)) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases cuttable : ∃ e ∈ A, ¬soft H U e
    · obtain ⟨e,he,no⟩ := cuttable
      have em := sub he
      have eu := (hm.1 e em).2.2
      have sa := (erase_subset e A).trans sub
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < e.card by rw [(hm.1 e em).1]; decide)
      obtain ⟨u,hu,high,_⟩ := tips no ha a
      obtain ⟨v,hv,high',ne'⟩ := tips no hb u
      let W := U \ {u,v}
      have wu : W ⊆ U := sdiff_subset
      have uw : u ∉ W := by simp [W]
      have vw : v ∉ W := by simp [W]
      have pair : ({u,v} : Finset α) ⊆ U := insert_subset hu (singleton_subset_iff.mpr hv)
      by_cases mix : ∃ f ∈ A.erase e, ¬soft H W f
      · obtain ⟨f,hf,bad⟩ := mix
        have fm := sa hf
        have ne := (mem_erase.mp hf).1.symm
        obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp (show 1 < f.card by rw [(hm.1 f fm).1]; decide)
        let B := (A.erase e).erase f
        have small : B ⊂ A := (erase_ssubset hf).trans (erase_ssubset he)
        have subB := small.1.trans sub
        obtain ⟨Z,zu,cz,p⟩ := ih B small subB
        refine ⟨Z,zu,cz,?_⟩
        have ce := card_erase_add_one he
        have cf : B.card + 1 = (A.erase e).card := card_erase_add_one hf
        have off : e ∉ B := fun h => notMem_erase e A (mem_of_mem_erase h)
        have du := disjoint_union_left.mpr ⟨eu,(hm.1 f fm).2.2⟩
        rw [show A.card+(t+1) = B.card+(t+1)+2 by omega]
        refine two p ha hb ab hc hd cd (hm.2.1 e em f fm ne) ?_ (du.mono_right zu)
          (crossQuiet hm em fm ne ha hc no bad wu hu uw high zu)
          (crossQuiet hm em fm ne hb hd no bad wu hv vw high' zu) ?_
        · exact disjoint_union_right.mpr ⟨disjoint_union_left.mpr
            ⟨away hm em subB off,away hm fm subB (notMem_erase _ _)⟩,du⟩
        · rw [cut he,cut hf]; simp only [union_assoc,B]; exact Subset.refl _
      · push Not at mix
        have cw : W.card = 2*t+s := by
          unfold W
          rw [card_sdiff_of_subset pair,card_pair ne'.symm]
          omega
        obtain ⟨Z,zw,cz⟩ := exists_subset_card_eq (show s ≤ W.card by omega)
        have zu := zw.trans wu
        have tu : W \ Z ⊆ U := sdiff_subset.trans wu
        have p := fill hm sa zu tu (fun f h => by
          obtain ⟨x,hx,q⟩ := mix f h
          exact ⟨x,hx,fun a ha b hb => q a (zw ha) b (zw hb)⟩)
          (fromU (k := t) hm tu zu disjoint_sdiff.symm (by rw [card_sdiff_of_subset zw]; omega))
        have ce := card_erase_add_one he
        have pw : Disjoint ({u,v} : Finset α) W := disjoint_sdiff
        have off := away hm em sa (notMem_erase _ _)
        refine ⟨Z,zu,cz,?_⟩
        rw [show A.card+(t+1) = (A.erase e).card+t+2 by omega]
        refine two p ha hb ab (mem_insert_self u ({v} : Finset α))
          (show v ∈ ({u,v} : Finset α) by simp) ne'.symm (eu.mono_right pair) ?_
          (disjoint_union_left.mpr ⟨eu.mono_right zu,pw.mono_right zw⟩)
          (lone hm em no ha hu zu (fun h => uw (zw h))) (lone hm em no hb hv zu (fun h => vw (zw h))) ?_
        · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨off,eu.mono_right tu⟩,
            disjoint_union_right.mpr ⟨(remaining hm sa).symm.mono_left pair,pw.mono_right sdiff_subset⟩⟩
        · rw [cut he]
          intro x hx
          have h1 : x ∈ ({u,v} : Finset α) → x ∈ U := fun h => pair h
          have h2 : x ∈ W \ Z → x ∈ U := fun h => tu h
          simp only [mem_union] at hx ⊢
          tauto
    · push Not at cuttable
      obtain ⟨Z,zu,cz⟩ := exists_subset_card_eq (show s ≤ U.card by omega)
      have tu : U \ Z ⊆ U := sdiff_subset
      have p := fill hm sub zu tu (fun e h => by
        obtain ⟨a,ha,q⟩ := cuttable e h
        exact ⟨a,ha,fun x hx y hy => q x (zu hx) y (zu hy)⟩)
        (fromU (k := t+1) hm tu zu disjoint_sdiff.symm (by rw [card_sdiff_of_subset zu]; omega))
      exact ⟨Z,zu,cz,enlarge p (union_subset_union (Subset.refl _) tu)⟩

end PairPool3369

theorem balanced_triple_pair_pool {α : Type} [Fintype α] [DecidableEq α]
    (n s r : ℕ) (len : Fintype.card α = 3*n+s) (lt : r < n)
    (H : Finset α → Prop)
    (bound : ∀ M : Finset (Finset α),
      (∀ e ∈ M, e.card = 3 ∧ H e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ r) :
    ∃ Z : Finset α, Z.card = s+(n-r) ∧
    ∃ P : Finset (Finset α), P.card = n ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) ∧
      ∀ p ∈ P, p.card = 2 ∧ Disjoint p Z ∧
        ∀ x ∈ Z, ∀ y ∈ Z, H (insert x p) → H (insert y p) → x = y := by
  classical
  let F := (univ : Finset (Family α)).filter fun B =>
     (∀ a ∈ B, a.card = 3 ∧ H a) ∧ apart B
  have non : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [apart]⟩⟩
  obtain ⟨M,mem,mx⟩ := exists_max_image F card non
  obtain ⟨high,sep⟩ := (mem_filter.mp mem).2
  have lim := bound M high sep
  let U := (M.biUnion id)ᶜ
  have hm : optimal H U M := by
    refine ⟨?_,sep,fun N a b => mx N (mem_filter.mpr ⟨mem_univ _,a,b⟩)⟩
    intro e he
    exact ⟨(high e he).1,(high e he).2,disjoint_left.mpr (fun x hx xu =>
      mem_compl.mp xu (mem_biUnion.mpr ⟨e,he,hx⟩))⟩
  have lu : U.card = 2*(n-M.card-1+1)+(s+(n-M.card)) := by
    unfold U
    rw [card_compl,len,size_tiles high sep]
    omega
  obtain ⟨W,_,cw,P,cp,ap,p⟩ := PairPool3369.parts hm (Subset.refl _) _ _ lu
  obtain ⟨Z,zw,cz⟩ := exists_subset_card_eq (show s+(n-r) ≤ W.card by omega)
  refine ⟨Z,cz,P,by omega,ap,?_⟩
  intro a ha
  obtain ⟨ca,_,da,qa⟩ := p a ha
  exact ⟨ca,da.mono_right zw,fun x hx y hy => qa x (zw hx) y (zw hy)⟩
