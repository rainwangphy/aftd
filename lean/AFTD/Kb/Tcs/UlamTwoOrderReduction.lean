import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_two_order_reduction

Topic: combinatorics   Node: 5c60333c7f85

Provenance: helper lemma. IN-3898, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6. Helper for ulam_anticode_conjecture. Conditional reduction from asymptotic two-order coverage in the fixed t problem. Uses ulam_cross_extension_deficit and the projection method of ulam_shared_supports. See state/campaigns/ulam_anticode_conjecture/extension.md.

Fix an integer t ≥ 3. Suppose that for each natural k there exists some n ≥ k such that every family on n labels of Ulam diameter at most n−t and size at least n descending n−t has two prescribed orders, possibly identical, on the same t labels which cover a subfamily G with k times the number of omitted members at most n descending n−t. Then for every m ≥ t every family on m labels of diameter at most m−t and size at least m descending m−t equals one full order cylinder on t labels.
-/

set_option maxHeartbeats 1200000
namespace ULiftGap
open Finset UBound
open scoped Classical
variable {n m t : ℕ}

private lemma two {P : Fam n} {V : Pool n} (ht : 3 ≤ t) (vt : V.card = t)
    (tn : t < n) (anti : Anti P (n-t)) (big : n.descFactorial (n-t) ≤ P.card)
    (a b : Word n) (ub : ∀ f ∈ P, Same f a V ∨ Same f b V) :
    ∃ c : Word n, ∀ f ∈ P, Same f c V := by
  by_cases ha : ∀ f ∈ P, Same f a V
  · exact ⟨a,ha⟩
  by_cases hb : ∀ f ∈ P, Same f b V
  · exact ⟨b,hb⟩
  push Not at ha hb
  obtain ⟨f,hf,fa⟩ := ha
  obtain ⟨g,hg,gb⟩ := hb
  have bad : V.card < UBound.dist a b V + t := by
    by_contra! h
    obtain ⟨D,_,ds,sm⟩ := deletion a b V
    have empty : D = ∅ := card_eq_zero.mp (by omega)
    rw [empty,sdiff_empty] at sm
    exact gb (((ub g hg).resolve_right gb).trans sm)
  let A := P.filter fun z => Same z a V
  let B := P \ A
  have ag : g ∈ A := mem_filter.mpr ⟨hg,(ub g hg).resolve_right gb⟩
  have bf : f ∈ B := mem_sdiff.mpr ⟨hf,fun h => fa (mem_filter.mp h).2⟩
  have e := ulam_cross_extension_deficit V ht vt.ge a b bad A B ⟨g,ag⟩ ⟨f,bf⟩
    (fun _ h => (mem_filter.mp h).2) (by
      intro z hz
      obtain ⟨inP,out⟩ := mem_sdiff.mp hz
      exact (ub z inP).resolve_left fun zz => out (mem_filter.mpr ⟨inP,zz⟩))
    (fun _ u _ v => by
      have co := anti _ (mem_filter.mp u).1 _ (mem_sdiff.mp v).1
      omega)
  have sub : A ⊆ P := filter_subset _ _
  have Bs : B.card = P.card - A.card := card_sdiff_of_subset sub
  have hA := card_le_card sub
  have pow : 2 ≤ (t-1)^(n-t) :=
    (show 2 ≤ t-1 by omega).trans (Nat.le_self_pow (by omega) _)
  rw [vt] at e
  omega

-- A symbol that can be placed at every position cannot be in a fixed comparison.
private lemma old {Y V : Pool n} (v2 : 2 ≤ V.card) (c f : Word n)
    (fixed : ∀ g, Same g f Y → Same g c V) : V ⊆ Y := by
  intro x xv
  by_contra missing
  obtain ⟨z,zv,zx⟩ := exists_mem_ne (show 1 < V.card by omega) x
  let D := cylinder f {x}
  have can (i : Fin n) : ∃ g : Word n, Same g c V ∧ pos g x = i.val := by
    have inj : Set.InjOn (fun g : Word n => g.symm x) ↑D := by
      intro a ha b hb e
      refine fill a b {x} ((mem_cylinder.mp ha).trans (mem_cylinder.mp hb).symm) ?_
      intro y hy
      rw [mem_singleton.mp hy]
      exact congrArg Fin.val e
    have eq : D.image (fun g => g.symm x) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn inj,card_univ,Fintype.card_fin]
      simp [D,card_cylinder]
    obtain ⟨g,hg,eg⟩ := mem_image.mp (eq.symm ▸ mem_univ i :
      i ∈ D.image (fun g => g.symm x))
    refine ⟨g,fixed _ ((mem_cylinder.mp hg).mono ?_),congrArg Fin.val eg⟩
    intro y hy
    exact mem_sdiff.mpr ⟨mem_univ _,fun u => missing (mem_singleton.mp u ▸ hy)⟩
  have np : 0 < n := Nat.zero_lt_of_lt x.isLt
  obtain ⟨l,sl,el⟩ := can ⟨0,np⟩
  obtain ⟨r,sr,er⟩ := can ⟨n-1,by omega⟩
  change pos l x = 0 at el
  change pos r x = n-1 at er
  have ne : pos l z ≠ pos l x := fun eq => zx (pos_inj l eq)
  have h := (sl.trans sr.symm x xv z zv).mp (by omega)
  have lt : pos r z < n := (r.symm z).isLt
  omega

private lemma fact {k : ℕ} (kn : k ≤ n) :
    k.factorial * n.descFactorial (n-k) = n.factorial := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le n k)
  rwa [show n-(n-k) = k by omega] at h

-- The full inverse image of a finite family, with all free letters.
private lemma lift (F : Fam m) (mn : m ≤ n) (tm : t ≤ m)
    (anti : Anti F (m-t)) (big : m.descFactorial (m-t) ≤ F.card) :
    ∃ (P : Fam n) (Y : Pool n), Y.card = m ∧ Anti P (n-t) ∧ n.descFactorial (n-t) ≤ P.card ∧
      (∀ f ∈ P, ∀ g, Same g f Y → g ∈ P) ∧
      (∀ V : Pool n, V ⊆ Y → V.card = t → ∀ c : Word n, (∀ f ∈ P, Same f c V) →
        ∃ (Q : Pool m) (v : Word m), Q.card = m-t ∧ F = cylinder v Q) := by
  obtain ⟨Y,_,ym⟩ := exists_subset_card_eq
    (show m ≤ (univ : Pool n).card by simpa using mn)
  obtain ⟨u,e,inside,rel,metric,cap,onto⟩ := ULocal.project Y ym
  have full : univ.image e = Y := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => inside i) ?_
    rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin,ym]
  let P := univ.filter fun g : Word n => u g ∈ F
  have mem (g : Word n) : g ∈ P ↔ u g ∈ F := by simp [P]
  refine ⟨P,Y,ym,?_,?_,?_,?_⟩
  · intro a ha b hb
    have d := dist_of_lcs (anti _ ((mem a).mp ha) _ ((mem b).mp hb))
    rw [metric] at d
    obtain ⟨D,_,ds,ord⟩ := deletion a b Y
    have proj := UBound.dist_le (U:= (univ \ Y) ∪ D) (S:=univ)
      (ord.mono (by intro i hi; simp only [mem_sdiff,mem_univ,mem_union] at hi ⊢; tauto))
    have sz := card_union_le (univ \ Y) D
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ym] at sz
    rw [dist_univ] at proj
    omega
  · let R : Fam n := univ \ P
    have sub : R.image u ⊆ univ \ F := by
      intro y hy
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      exact mem_sdiff.mpr ⟨mem_univ _,fun v => (mem_sdiff.mp hg).2 ((mem g).mpr v)⟩
    have h := (cap R R (Subset.refl _)).trans
      (Nat.mul_le_mul_left (n.descFactorial (n-m)) (card_le_card sub))
    have mult : n.descFactorial (n-t) = n.descFactorial (n-m)*m.descFactorial (m-t) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos t)
      rw [fact (tm.trans mn),mul_left_comm,fact tm,mul_comm,fact mn]
    unfold R at h
    rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),
      Nat.mul_sub] at h
    simp only [card_univ,Word,Fintype.card_perm,Fintype.card_fin] at h
    have total := fact mn
    rw [Nat.mul_comm m.factorial] at total
    have gain := (Nat.mul_le_mul_left (n.descFactorial (n-m)) big)
    rw [← mult] at gain
    have top := card_le_univ F
    simp only [Word,Fintype.card_perm,Fintype.card_fin] at top
    have feas := Nat.mul_le_mul_left (n.descFactorial (n-m)) top
    omega
  · intro f hf g gf
    have same : Same (u g) (u f) univ := (rel g f _).mpr (by rwa [full])
    have eq := fill (u g) (u f) ∅ (by simpa using same) (by simp)
    rwa [mem,eq,← mem]
  · intro V vy vt c hc
    let W := univ.filter fun i => e i ∈ V
    have iw : W.image e = V := by
      refine Subset.antisymm (image_subset_iff.mpr fun i h => (mem_filter.mp h).2) ?_
      intro z hz
      have hy := vy hz
      rw [← full] at hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hz⟩)
    have wc : W.card = t := by rw [← card_image_of_injective W e.injective,iw,vt]
    have size : (univ \ W).card = m-t := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,wc]
    refine ⟨_,u c,size,eq_of_subset_of_card_le ?_ (by rwa [card_cylinder,size])⟩
    intro f hf
    obtain ⟨g,rfl⟩ := onto f
    have sm := (rel g c W).mpr (by rw [iw]; exact hc g ((mem g).mpr hf))
    exact mem_cylinder.mpr (by simpa using sm)

end ULiftGap

open ULiftGap UBound Finset

theorem ulam_two_order_reduction {t : ℕ} (ht : 3 ≤ t)
    (cover : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ ∀ F : Fam n, Anti F (n-t) →
      n.descFactorial (n-t) ≤ F.card →
      ∃ (V : Pool n) (a b : Word n) (G : Fam n), V.card = t ∧ G ⊆ F ∧
        (∀ f ∈ G, Same f a V ∨ Same f b V) ∧ k*(F.card-G.card) ≤ n.descFactorial (n-t)) :
    ∀ m : ℕ, t ≤ m → ∀ F : Fam m, Anti F (m-t) → m.descFactorial (m-t) ≤ F.card →
      ∃ (Q : Pool m) (v : Word m), Q.card = m-t ∧ F = cylinder v Q := by
  classical
  intro m tm F anti big
  let k := (m+t).factorial + m + 1
  obtain ⟨n,kn,h⟩ := cover k
  have high : m < k := by unfold k; omega
  have mn := high.trans_le kn
  obtain ⟨P,Y,ym,ant,large,closed,done⟩ := ULiftGap.lift F mn.le tm anti big
  obtain ⟨V,a,b,G,vt,gp,both,small⟩ := h P ant large
  have allP (f : Word n) (hf : f ∈ P) : Same f a V ∨ Same f b V := by
    by_contra miss
    let S := Y ∪ V
    let C := cylinder f (univ \ S)
    have sub : C ⊆ P \ G := by
      intro g hg
      have sm : Same g f S := by simpa using mem_cylinder.mp hg
      refine mem_sdiff.mpr ⟨closed f hf g (sm.mono subset_union_left),?_⟩
      intro gG
      have pair : Same f g V := sm.symm.mono subset_union_right
      exact miss ((both g gG).imp pair.trans pair.trans)
    have cmp := card_le_card sub
    unfold C at cmp
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_sdiff_of_subset gp] at cmp
    have eq := ULiftGap.fact (show S.card ≤ n by simpa using card_le_univ S)
    have sk : S.card.factorial < k := by
      have bound : S.card ≤ m+t := by
        simpa [ym,vt] using card_union_le Y V
      exact (Nat.factorial_le bound).trans_lt (by unfold k; omega)
    have no := (Nat.mul_lt_mul_of_pos_right sk
      (Nat.descFactorial_pos.mpr (Nat.sub_le n S.card))).trans_le
        ((Nat.mul_le_mul_left k cmp).trans small)
    rw [eq] at no
    have eq' := ULiftGap.fact (tm.trans mn.le)
    have up := Nat.le_mul_of_pos_left (n.descFactorial (n-t)) (Nat.factorial_pos t)
    omega
  obtain ⟨c,fixed⟩ := ULiftGap.two ht vt (by omega) ant large a b allP
  obtain ⟨f,hf⟩ := card_pos.mp ((Nat.descFactorial_pos.mpr (Nat.sub_le n t)).trans_le large)
  exact done V (ULiftGap.old (by omega) c f fun g sm => fixed g (closed f hf g sm)) vt c fixed
