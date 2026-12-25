import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_private_two_packings

Topic: fair_division   Node: d190f8a56d8a

Provenance: helper lemma. Private label preselection for OP-4106 IN-2732, motivated by the discrete reduction of arXiv:2612.31277 and the two-allocation argument of arXiv:2502.05141. See state/campaigns/subadditive_half_mms/session9.md. The intermediate questions are original.

Let ι be a finite set of fixed players, let α be the goods type and τ the test index type, with decidable equality on all three types. Each x has a finite class C x, a monotone self-dual rule W x on C x, a private win P x inside C x disjoint from all other fixed classes, and a Boolean color c x such that distinct classes of the same color are disjoint. A guest has a region p disjoint from every P x, a winning private part Q missing p and all C x, and a monotone self-dual rule Z on p ∪ Q. Take a family D of finite tests, one omitted player r, and two trials (i,b,H) and (j,d,K). Assume D i and D j are disjoint, H misses D j, K misses D i, and H and K are disjoint if b=d. Suppose both trials are possible, with independent witnesses. A trial (t,s,A) is possible if A is contained in p, Z wins on A together with Q outside D t, and there exist families of broad pools U and protected portions L indexed by fixed players satisfying the following for each x different from r. The pool U x lies inside C x, L x lies inside U x, L x avoids A, U x avoids A when c x=s, and L x meets p only inside D t. There exist wins F false and F true for x inside U x. Write h for the Boolean which is true exactly when c x=s. The win F v for v different from h is contained in L x. The intersection of F false with D t lies in L x and is disjoint from F true. Additionally for all distinct x,y both different from r, L x and U y are disjoint. Then for some t in τ there are two allocations S,T indexed by Option ι such that all fixed players at indices some x and the guest at none win in both, sets at distinct indices in each allocation are disjoint, and the intersection of D t with the occupied union in S is disjoint from the occupied union in T.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 1800
namespace MmsTurn
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]
variable [Fintype ι] {B : Board ι β α} {a : β} {x y r : ι}
variable {D : τ → Finset α} {i j : τ} {b d : Bool} {M S : Finset ι}
variable {U L V R : ι → Finset α} {H K I J : Finset α}

-- Each trial has its own broad pools U and protected portions L.
structure Pack (B : Board ι β α) (a : β) (M : Finset ι) (b : Bool) (H I : Finset α)
    (U L : ι → Finset α) : Prop where
  tiny : H ⊆ B.p a
  guest : B.Z a (H ∪ (B.Q a \ I))
  sub : ∀ x ∈ M, U x ⊆ B.C x
  low : ∀ x ∈ M, L x ⊆ U x
  sep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint (L x) (U y)
  out : ∀ x ∈ M, Disjoint (L x) H
  side : ∀ x ∈ M, B.c x = b → Disjoint (U x) H
  trim : ∀ x ∈ M, L x ∩ B.p a ⊆ I
  play : ∀ x ∈ M, choices (B.W x) (U x) (L x) I (decide (B.c x = b))

def gift (L : ι → Finset α) (S : Finset ι) (x : ι) := (S.erase x).biUnion L

def spare (B : Board ι β α) (M : Finset ι) (b : Bool) (H I : Finset α)
    (L R : ι → Finset α) (S : Finset ι) (x : ι) :=
  (B.C x \ (gift L S x ∪ (if B.c x = b then H else ∅))) \ (I \ gift R (M \ S) x)

def accepts (B : Board ι β α) (M : Finset ι) (b : Bool) (H I : Finset α)
    (L R : ι → Finset α) (S : Finset ι) :=
  ∀ x, x ∉ S → B.W x (spare B M b H I L R S x)

lemma twoColors {z : α} {w : ι} (h : z ∈ B.C x) (k : z ∈ B.C y) (m : z ∈ B.C w)
    (n : y ≠ x) (l : w ≠ x) : y = w := by
  by_contra d
  have hn : B.c y ≠ B.c x := fun q => disjoint_left.mp (B.paint _ _ n q) k h
  have hl : B.c w ≠ B.c x := fun q => disjoint_left.mp (B.paint _ _ l q) m h
  have eq : B.c y = B.c w := (show ∀ a b c : Bool, a ≠ b → c ≠ b → a = c by decide) _ _ _ hn hl
  exact disjoint_left.mp (B.paint _ _ d eq) k m

lemma swap (p : Pack B a M b H I U L) (q : Pack B a M d K J V R)
    (z : M = univ.erase r) (ij : Disjoint I J) (hj : Disjoint H J)
    (ki : Disjoint K I) (diff : b = d → Disjoint H K) :
    ∃ S ⊆ M, accepts B M b H I L R S ∨ accepts B M d K J R L S := by
  let F := M.powerset.filter (fun S => ∀ x ∈ M \ S, B.W x (spare B M b H I L R S x))
  have full : M ∈ F := by simp [F]; grind
  obtain ⟨S,u,m⟩ := exists_min_image F card ⟨_,full⟩
  obtain ⟨s,t⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  by_cases h : accepts B M b H I L R S
  · exact ⟨S,sub,Or.inl h⟩
  refine ⟨M \ S,sdiff_subset,Or.inr ?_⟩
  intro x n
  have lose : ¬ B.W x (spare B M b H I L R S x) := by
    intro w
    by_cases a1 : x ∈ S
    · apply (card_lt_card (erase_ssubset a1)).not_ge
      apply m
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),?_⟩
      intro y hy
      have win : B.W y (spare B M b H I L R S y) := by
        by_cases zz : y = x
        · exact zz.symm ▸ w
        exact t y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
          fun v => (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨zz,v⟩)⟩)
      apply (B.dual y).1 _ _ _ win
      exact sdiff_subset_sdiff (sdiff_subset_sdiff Subset.rfl
        (union_subset_union (biUnion_subset_biUnion_of_subset_left _
          (erase_subset_erase _ (erase_subset x S))) Subset.rfl))
        (sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left _
          (erase_subset_erase _ (sdiff_subset_sdiff Subset.rfl (erase_subset x S)))))
    have eq : x = r := by simp [z,a1] at n; exact n
    apply h
    intro y v
    by_cases e : y = x
    · exact e.symm ▸ w
    exact t y (mem_sdiff.mpr ⟨by simpa [z,eq] using e,v⟩)
  have free : Disjoint (B.C x ∩ gift L S x) (gift R (M \ S) x) := by
    refine disjoint_left.mpr ?_
    intro w k g
    obtain ⟨u,s0,us⟩ := mem_biUnion.mp (mem_inter.mp k).2
    obtain ⟨v,t0,vt⟩ := mem_biUnion.mp g
    obtain ⟨ux,su⟩ := mem_erase.mp s0
    obtain ⟨vx,sv⟩ := mem_erase.mp t0
    obtain ⟨mv,ns⟩ := mem_sdiff.mp sv
    have eq := twoColors (B:=B) (mem_inter.mp k).1
      (p.sub _ (sub su) (p.low _ (sub su) us)) (q.sub _ mv (q.low _ mv vt)) ux vx
    exact ns (eq ▸ su)
  have l : Disjoint (gift L S x) K := by
    refine disjoint_left.mpr ?_
    intro w k g
    obtain ⟨u,s0,us⟩ := mem_biUnion.mp k
    exact disjoint_left.mp ki g (p.trim _ (sub (mem_erase.mp s0).2) (mem_inter.mpr ⟨us,q.tiny g⟩))
  have h0 : Disjoint (gift R (M \ S) x) H := by
    refine disjoint_left.mpr ?_
    intro w k g
    obtain ⟨u,s0,us⟩ := mem_biUnion.mp k
    exact disjoint_left.mp hj g (q.trim _ (mem_sdiff.mp (mem_erase.mp s0).2).1
      (mem_inter.mpr ⟨us,p.tiny g⟩))
  apply (B.dual x).1 _ _ _ (reduce (B.dual x) lose)
  unfold spare
  rw [sdiff_sdiff_self_left,inter_eq_right.mpr sub]
  simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff,mem_union] at free l h0 ij hj ki diff ⊢
  split_ifs <;> grind

lemma run (p : Pack B a M b H (D i) U L) (q : Pack B a M d K (D j) V R)
    (ij : Disjoint (D i) (D j)) (s : S ⊆ M) (ok : accepts B M b H (D i) L R S) :
    works B a D := by
  let c := fun x => decide (B.c x = b)
  let O := spare B M b H (D i) L R S
  let hi := fun x => if x ∈ S then U x else O x ∪ B.P x
  let lo := fun x => if x ∈ S then L x else (O x ∩ D i) ∪ B.P x
  have owns (x) : O x ⊆ B.C x := sdiff_subset.trans sdiff_subset
  have sub (x) : hi x ⊆ B.C x := by
    unfold hi
    split
    · next u => exact p.sub _ (s u)
    exact union_subset (owns _) (B.own x).1
  have trace (x) {z} (m : z ∈ O x ∩ D i) :
      ∃ y ∈ M, y ≠ x ∧ y ∉ S ∧ z ∈ R y := by
    obtain ⟨u,v⟩ := mem_inter.mp m
    have k : z ∈ gift R (M \ S) x :=
      Classical.byContradiction fun h => (mem_sdiff.mp u).2 (mem_sdiff.mpr ⟨v,h⟩)
    obtain ⟨y,t,f⟩ := mem_biUnion.mp k
    obtain ⟨n,g⟩ := mem_erase.mp t
    exact ⟨y,(mem_sdiff.mp g).1,n,(mem_sdiff.mp g).2,f⟩
  have avail (x) : choices (B.W x) (hi x) (lo x) (D i) (c x) := by
    unfold hi lo
    by_cases t : x ∈ S
    · rw [if_pos t,if_pos t]; exact p.play _ (s t)
    rw [if_neg t,if_neg t]
    have dis : Disjoint (O x ∩ D i) (B.P x) := by
      refine disjoint_left.mpr ?_
      intro z k l
      obtain ⟨y,g,n,_,v⟩ := trace x k
      exact disjoint_left.mp (B.apart n.symm) l (q.sub _ g (q.low _ g v))
    refine ⟨fun u => if u = c x then O x else B.P x,?_,?_,?_,?_,?_⟩
    · intro u; dsimp only; split
      · exact ok x t
      exact (B.own x).2
    · intro u; dsimp only; split
      · exact subset_union_left
      exact subset_union_right
    · intro u n; simp only [if_neg n]; exact subset_union_right
    · dsimp only; split
      · exact subset_union_left
      exact inter_subset_left.trans subset_union_right
    cases cc : c x <;>
      simp only [disjoint_left,mem_inter,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at dis ⊢ <;> grind
  have fixed : Pairwise fun x y => Disjoint (lo x) (hi y) := by
    intro x y n
    have priv := (B.apart n).mono_right (sub y)
    unfold lo
    by_cases t : x ∈ S
    · rw [if_pos t]
      unfold hi
      split
      · next ty => exact p.sep _ (s t) _ (s ty) n
      refine disjoint_union_right.mpr ⟨?_,(B.apart n.symm).symm.mono_left
        ((p.low _ (s t)).trans (p.sub _ (s t)))⟩
      refine disjoint_left.mpr ?_
      intro z m u
      exact (mem_sdiff.mp (mem_sdiff.mp u).1).2 (mem_union_left _
        (mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨n,t⟩,m⟩))
    rw [if_neg t]
    refine disjoint_union_left.mpr ⟨?_,priv⟩
    refine disjoint_left.mpr ?_
    intro z m u
    obtain ⟨v,k,l,g,w⟩ := trace x m
    have eq := twoColors (B:=B) (owns x (mem_inter.mp m).1) (sub y u)
      (q.sub _ k (q.low _ k w)) n.symm l
    subst v
    simp only [hi,if_neg g] at u
    rcases mem_union.mp u with o|o
    · obtain ⟨a0,h0,n0,_,z0⟩ := trace y (mem_inter.mpr ⟨o,(mem_inter.mp m).2⟩)
      exact disjoint_left.mp (q.sep _ h0 _ k n0) z0 (q.low _ k w)
    exact disjoint_left.mp (B.apart n.symm) o (owns _ (mem_inter.mp m).1)
  have ag : choices (B.Z a) (H ∪ B.Q a) (B.Q a) (D i) true := by
    have h := (B.pq a).mono_left p.tiny
    refine single (B.ready a) p.guest subset_union_right
      (union_subset_union Subset.rfl sdiff_subset) ?_ (by simp)
    simp only [disjoint_left,mem_sdiff,mem_inter,mem_union] at h ⊢
    grind
  refine finish B i hi lo c _ true avail ag fixed ?_ ?_ sub ?_
  · intro x y n e
    have t : ∀ x y z : Bool, decide (x = z) = decide (y = z) → x = y := by decide
    exact (B.paint _ _ n (t _ _ _ e)).mono (sub _) (sub _)
  · intro x
    have w : lo x ⊆ hi x := by
      unfold lo hi
      split
      · next t => exact p.low _ (s t)
      exact union_subset_union inter_subset_left Subset.rfl
    refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left (w.trans (sub _))⟩
    unfold lo
    split
    · next t => exact p.out _ (s t)
    refine disjoint_union_left.mpr ⟨?_,(B.stay a x).symm.mono_right p.tiny⟩
    refine disjoint_left.mpr ?_
    intro z m v
    obtain ⟨y,k,_,_,u⟩ := trace x m
    exact disjoint_left.mp ij (mem_inter.mp m).2 (q.trim _ k (mem_inter.mpr ⟨u,p.tiny v⟩))
  intro x hx
  have h : B.c x = b := of_decide_eq_true hx
  refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left (sub _)⟩
  unfold hi
  split
  · next t => exact p.side _ (s t) h
  refine disjoint_union_left.mpr ⟨?_,(B.stay a x).symm.mono_right p.tiny⟩
  refine disjoint_left.mpr ?_
  intro z m v
  exact (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_union_right _ (by simpa only [if_pos h] using v))

lemma transfer (p : Pack B a M b H (D i) U L) (q : Pack B a M d K (D j) V R)
    (z : M = univ.erase r) (ij : Disjoint (D i) (D j)) (hj : Disjoint H (D j))
    (ki : Disjoint K (D i)) (diff : b = d → Disjoint H K) : works B a D := by
  obtain ⟨S,s,w⟩ := swap p q z ij hj ki diff
  exact w.elim (run p q ij s) (run q p ij.symm s)
end
end MmsTurn

theorem mms_private_two_packings {ι α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq τ] [Fintype ι]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p Q : Finset α) (Z : Finset α → Prop) (D : τ → Finset α)
    (r : ι) (i j : τ) (b d : Bool) (H K : Finset α) :
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (∀ x, Disjoint p (P x)) → Disjoint p Q →
    (∀ x, Disjoint Q (C x)) → mms_self_dual (p ∪ Q) Z → Z Q →
    Disjoint (D i) (D j) → Disjoint H (D j) → Disjoint K (D i) →
    (b = d → Disjoint H K) →
    let possible := fun (t : τ) (s : Bool) (A : Finset α) =>
      A ⊆ p ∧ Z (A ∪ (Q \ D t)) ∧
      ∃ U L : ι → Finset α,
        (∀ x, x ≠ r → U x ⊆ C x ∧ L x ⊆ U x ∧ Disjoint (L x) A ∧
          (c x = s → Disjoint (U x) A) ∧ L x ∩ p ⊆ D t ∧
          ∃ F : Bool → Finset α, (∀ v, W x (F v)) ∧ (∀ v, F v ⊆ U x) ∧
            (∀ v, v ≠ decide (c x = s) → F v ⊆ L x) ∧ F false ∩ D t ⊆ L x ∧
            Disjoint (F false ∩ D t) (F true)) ∧
        ∀ x, x ≠ r → ∀ y, y ≠ r → x ≠ y → Disjoint (L x) (U y)
    possible i b H → possible j d K →
    ∃ (t : τ) (S T : Option ι → Finset α),
      (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z (S none) ∧ Z (T none) ∧
      (Pairwise fun x y => Disjoint (S x) (S y)) ∧
      (Pairwise fun x y => Disjoint (T x) (T y)) ∧
      Disjoint ((Finset.univ.biUnion S) ∩ D t) (Finset.univ.biUnion T) := by
  classical
  intro dual own apart paint stay pq free guest ready ij hj ki diff possible h k
  let B : MmsPins.Board ι Unit α :=
    ⟨C,P,W,c,fun _ => p,fun _ => ∅,fun _ => Q,fun _ => Z,dual,own,apart,paint,
     fun _ _ n => (n (Subsingleton.elim _ _)).elim,fun _ => stay,fun _ => pq,
     fun _ => free,fun _ => guest,fun _ => ready⟩
  let M := Finset.univ.erase r
  have pack (t s A) (hyp : possible t s A) :
      ∃ U L, MmsTurn.Pack B () M s A (D t) U L := by
    obtain ⟨tiny,w,U,L,g,z⟩ := hyp
    have n (x) (v : x ∈ M) := (Finset.mem_erase.mp v).1
    refine ⟨U,L,tiny,w,fun x v => (g x (n x v)).1,fun x v => (g x (n x v)).2.1,
      fun x u y v => z x (n x u) y (n y v),fun x v => (g x (n x v)).2.2.1,
      fun x v => (g x (n x v)).2.2.2.1,fun x v => (g x (n x v)).2.2.2.2.1,
      fun x v => (g x (n x v)).2.2.2.2.2⟩
  obtain ⟨_,_,l⟩ := pack _ _ _ h
  obtain ⟨_,_,o⟩ := pack _ _ _ k
  exact MmsTurn.transfer (D:=D) (i:=i) (j:=j) (r:=r) l o rfl ij hj ki diff
