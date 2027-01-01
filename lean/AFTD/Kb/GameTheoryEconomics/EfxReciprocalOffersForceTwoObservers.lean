import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionTriangle
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentClosedVacancy
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_reciprocal_offers_force_two_observers

Topic: fair_division   Node: 90e3a45dd165

Provenance: original. Related work: OP-7, IN-3744. Compare arXiv:2002.05119 Section 4, arXiv:2102.10654 on champion transfers and arXiv:2410.13580 Section 4. Extend the local pair argument of efx_failed_completion_triangle to locate two different blockers with a restriction on both envy paths. Experiments 98386, 98387, 98400, 98403 and 98413. See the campaign note pair-cut.md.

For n agents and m goods with nonnegative additive real item values, write u_i(S) for the bundle value to i. Let X be a partial allocation with pairwise disjoint bundles. Write c_i for u_i(X(i)). Assume that for all distinct i,j and every item x in X(j), the value to i of X(j) with x removed is at most c_i. Say that S is safe if every row values each deletion of one item from S at most its c_i. Suppose no disjoint partial allocation using only safe bundles pays every i at least c_i and any i strictly more. Take distinct p,q whose seats are unenvied, meaning both seats are worth at most c_i to every i. Let g be an unassigned good. Suppose safe T and U both contain g with T contained in X(p) plus g and U contained in X(q) plus g. Suppose q values T strictly above c_q and p values U strictly above c_p. Then there are distinct agents a,b both outside {p,q}, sets of agents P,Q and sets of goods A,B with all the following properties. P contains p but excludes a. Q contains q but excludes b. Either Q excludes a or P excludes b. Each S among P,Q is closed in the following sense. For any i in S and any j different from both p and q with u_i(X(j)) at least c_i, j belongs to S. A is a proper subset of the union of X(p) minus T with U minus g. B is a proper subset of the union of X(q) minus U with T minus g. A and B are disjoint and safe, each with at least two goods. Agent a values A strictly above c_a, and b values B strictly above c_b. Finally c_a plus u_a(T) is strictly less than u_a(X(p)) plus u_a(U), and c_b plus u_b(U) is strictly less than u_b(X(q)) plus u_b(T).
-/

set_option maxHeartbeats 900000
namespace EfxReciprocal
open EfxLocal Finset
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {p q : Fin n} {g : Fin m}

def exitClosed (u : Fin n → Fin m → ℝ) (X : Table n m) (p q : Fin n) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, j ≠ p → j ≠ q → v u i (X i) ≤ v u i (X j) → j ∈ S

noncomputable def seen (u : Fin n → Fin m → ℝ) (X : Table n m) (p q : Fin n) := by
  classical
  exact univ.filter fun i => ∀ S : Finset (Fin n), p ∈ S → exitClosed u X p q S → i ∈ S

lemma reach {i} : i ∈ seen u X p q ↔
    ∀ S : Finset (Fin n), p ∈ S → exitClosed u X p q S → i ∈ S := by
  classical
  simp only [seen,mem_filter,mem_univ,true_and]

lemma root : p ∈ seen u X p q := reach.mpr fun _ mem _ => mem

lemma other (ne : p ≠ q) : q ∉ seen u X p q := by
  intro h
  apply notMem_erase q univ
  exact reach.mp h (univ.erase q) (mem_erase.mpr ⟨ne,mem_univ _⟩)
    fun _ _ _ _ hq _ => mem_erase.mpr ⟨hq,mem_univ _⟩

lemma closed : exitClosed u X p q (seen u X p q) := by
  intro i hi j jp jq h
  exact reach.mpr fun S hp hs => hs i (reach.mp hi S hp hs) j jp jq h

lemma rev {S} (h : exitClosed u X p q S) : exitClosed u X q p S :=
  fun i hi j jq jp => h i hi j jp jq

lemma unite {B C} (b : exitClosed u X p q B) (c : exitClosed u X p q C) :
    exitClosed u X p q (B ∪ C) := by
  intro i hi j jp jq h
  exact mem_union.mpr ((mem_union.mp hi).imp (fun hi => b _ hi _ jp jq h)
    (fun hi => c _ hi _ jp jq h))

def imp (u : Fin n → Fin m → ℝ) (X : Table n m) :=
  ∃ Y : Table n m, is_partial_allocation Y ∧ (∀ j, ok u X (Y j)) ∧
    (∀ i, v u i (X i) ≤ v u i (Y i)) ∧ ∃ i, v u i (X i) < v u i (Y i)

lemma lone (hx : valid u X) (hg : free X g) {T}
    (sub : T ⊆ insert g (X p)) (fit : ok u X T)
    (lt : v u p (X p) < v u p T) : imp u X := by
  let Y := Function.update X p T
  have atI : Y p = T := Function.update_self _ _ _
  have eq (j) (hj : j ≠ p) : Y j = X j := Function.update_of_ne hj _ _
  have dis (j) (hj : j ≠ p) : Disjoint T (X j) := by
    apply disjoint_left.mpr
    intro h ht hxj
    rcases mem_insert.mp (sub ht) with rfl|hh
    · exact hg j hxj
    exact disjoint_left.mp (hx.1 _ _ (Ne.symm hj)) hh hxj
  refine ⟨Y,?_,?_,?_,p,by rwa [atI]⟩
  · intro j k ne
    by_cases hj : j = p
    · subst j;rw [atI,eq _ (Ne.symm ne)];exact dis k (Ne.symm ne)
    rw [eq _ hj]
    by_cases hk : k = p
    · subst k;rw [atI]; exact (dis j hj).symm
    rw [eq _ hk];exact hx.1 _ _ ne
  · intro j
    by_cases h : j = p
    · subst j; rw [atI]; exact fit
    rw [eq _ h]; exact hx.2 _
  intro j
  by_cases h : j = p
  · subst j; rw [atI]; exact lt.le
  rw [eq _ h]

lemma path (ne : p ≠ q) {B : Finset (Fin n)}
    (out : p ∉ B) (guard : exitClosed u X p q B)
    {a} (ha : a ∈ seen u X p q) (ao : a ∉ B)
    (Y : Table n m) (target : v u a (X a) < v u a (Y p))
    (stay : ∀ i, i ≠ p → i ≠ q → Y i = X i) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ i, i ∉ seen u X p q \ B → π i = i) ∧
      (∀ i ∈ seen u X p q \ B, v u i (X i) ≤ v u i (Y (π i))) ∧
      ∃ i ∈ seen u X p q \ B, v u i (X i) < v u i (Y (π i)) := by
  classical
  let L := seen u X p q \ B
  have mem : p ∈ L := mem_sdiff.mpr ⟨root,out⟩
  have miss : q ∉ L := fun h => other ne (mem_sdiff.mp h).1
  let R (i j : Fin n) := (i ∉ L → j = i) ∧
    (i ∈ L → v u i (X i) ≤ v u i (Y j)) ∧
    (j = p → v u i (X i) < v u i (Y j))
  have diag (i) (ip : i ≠ p) : R i i := by
    refine ⟨fun _ => rfl,fun hi => ?_,fun h => (ip h).elim⟩
    rw [stay i ip (fun h => miss (h ▸ hi))]
  have hall : ∀ S : Finset (Fin n), p ∈ S →
      (∀ i ∈ S, ∀ j, j ≠ p → R i j → j ∈ S) → ∃ i ∈ S, R i p := by
    intro S ps sc
    have stop : exitClosed u X p q ((S ∩ seen u X p q) ∪ B) := by
      intro i hi j jp jq le
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨si,hi⟩ := mem_inter.mp hi
        by_cases ib : i ∈ B
        · exact mem_union_right _ (guard i ib j jp jq le)
        have il : i ∈ L := mem_sdiff.mpr ⟨hi,ib⟩
        have rij : R i j := ⟨fun hn => (hn il).elim,fun _ => by rwa [stay _ jp jq],
            fun h => (jp h).elim⟩
        exact mem_union_left _ (mem_inter.mpr ⟨sc i si j jp rij,closed i hi j jp jq le⟩)
      exact mem_union_right _ (guard i hi j jp jq le)
    have ah := reach.mp ha _ (mem_union_left _ (mem_inter.mpr ⟨ps,root⟩)) stop
    have al : a ∈ L := mem_sdiff.mpr ⟨ha,ao⟩
    exact ⟨a,(mem_inter.mp ((mem_union.mp ah).resolve_right ao)).1,
      fun hn => (hn al).elim,fun _ => target.le,fun _ => target⟩
  obtain ⟨π,okπ⟩ := finite_assignment_closed_vacancy R p diag hall
  obtain ⟨i,hi⟩ := π.surjective p
  have il : i ∈ L := by
    by_contra no
    have eq : p = i := hi.symm.trans ((okπ i).1 no)
    exact no (eq ▸ mem)
  exact ⟨π,fun j => (okπ j).1,fun j => (okπ j).2.1,i,il,(okπ i).2.2 hi⟩

lemma both (hx : valid u X) (hg : free X g) (ne : p ≠ q)
    {A B : Finset (Fin m)} (hA : A ⊆ insert g (X p ∪ X q)) (hB : B ⊆ insert g (X p ∪ X q))
    (ds : Disjoint A B) (oa : ok u X A) (ob : ok u X B)
    {a b} (ha : a ∈ seen u X p q) (hb : b ∈ seen u X q p) (bo : b ∉ seen u X p q)
    (wa : v u a (X a) < v u a A) (wb : v u b (X b) < v u b B) :
    imp u X := by
  classical
  let Y := fun i => if i = p then A else if i = q then B else X i
  have yp : Y p = A := if_pos rfl
  have yq : Y q = B := by simp [Y,ne.symm]
  have stay (i) (ip : i ≠ p) (iq : i ≠ q) : Y i = X i := by simp [Y,ip,iq]
  have fit (i) : ok u X (Y i) := by
    by_cases ip : i = p
    · subst i; rw [yp];exact oa
    by_cases iq : i = q
    · subst i; rw [yq];exact ob
    rw [stay _ ip iq];exact hx.2 _
  have old (i) (ip : i ≠ p) (iq : i ≠ q) : Disjoint (insert g (X p ∪ X q)) (Y i) := by
    rw [stay _ ip iq]
    exact disjoint_insert_left.mpr ⟨hg i,disjoint_union_left.mpr
      ⟨hx.1 p i ip.symm,hx.1 q i iq.symm⟩⟩
  have hd : is_partial_allocation Y := by
    intro i j ij
    by_cases ip : i = p
    · subst i; rw [yp]
      by_cases jq : j = q
      · subst j; rw [yq]; exact ds
      exact (old _ ij.symm jq).mono_left hA
    by_cases iq : i = q
    · subst i; rw [yq]
      by_cases jp : j = p
      · subst j; rw [yp]; exact ds.symm
      exact (old _ jp ij.symm).mono_left hB
    by_cases jp : j = p
    · subst j; rw [yp]; exact ((old _ ip iq).mono_left hA).symm
    by_cases jq : j = q
    · subst j; rw [yq]; exact ((old _ ip iq).mono_left hB).symm
    rw [stay _ ip iq,stay _ jp jq]; exact hx.1 _ _ ij
  let P := seen u X p q
  let Q := seen u X q p
  have pm : p ∈ P := root
  have qm : q ∈ Q := root
  have qo : q ∉ P := other ne
  obtain ⟨π,hπ,gπ,i,hi,win⟩ := path ne (notMem_empty p)
    (u:=u) (X:=X) (fun _ hi => (notMem_empty _ hi).elim) ha (notMem_empty _)
    Y (by rwa [yp]) stay
  obtain ⟨τ,hτ,gτ,_⟩ := path ne.symm qo (rev closed) hb bo Y (by rwa [yq])
    (fun j jq jp => stay _ jp jq)
  have fp (j) (h : j ∉ P) : π j = j := hπ j (fun hx => h (mem_sdiff.mp hx).1)
  have fq (j) (h : j ∈ P) : τ j = j := hτ j (fun hx => (mem_sdiff.mp hx).2 h)
  let z := τ.trans π
  have atP (j) (h : j ∈ P) : z j = π j := by simp [z,fq j h]
  have atQ (j) (h : j ∉ P) : z j = τ j := by
    have hn : τ j ∉ P := fun h' => h (τ.injective (fq _ h') ▸ h')
    exact fp _ hn
  refine ⟨fun j => Y (z j), fun j k jk => hd _ _ (z.injective.ne jk),
    fun _ => fit _,?_,i,?_⟩
  · intro j
    change v u j (X j) ≤ v u j (Y (z j))
    by_cases h : j ∈ P
    · rw [atP _ h];exact gπ j (mem_sdiff.mpr ⟨h,notMem_empty _⟩)
    rw [atQ _ h]
    by_cases t : j ∈ Q
    · exact gτ j (mem_sdiff.mpr ⟨t,h⟩)
    rw [hτ _ (fun mem => t (mem_sdiff.mp mem).1),
      stay j (fun eq => h (eq.symm ▸ pm)) (fun eq => t (eq.symm ▸ qm))]
  change v u i (X i) < v u i (Y (z i))
  rwa [atP _ (mem_sdiff.mp hi).1]

lemma nextTo (hx : valid u X) (ne : p ≠ q)
    {T U : Finset (Fin m)} (ht : T ⊆ insert g (X p)) (hu : U ⊆ insert g (X q)) :
    Disjoint ((X p \ T) ∪ U.erase g) T := by
  refine disjoint_union_left.mpr ⟨Finset.sdiff_disjoint,disjoint_left.mpr ?_⟩
  intro x h t
  have xq := (mem_insert.mp (hu (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  have xp := (mem_insert.mp (ht t)).resolve_left (mem_erase.mp h).1
  exact disjoint_left.mp (hx.1 _ _ ne) xp xq


lemma large (hu : ∀ i g, 0 ≤ u i g) {A : Finset (Fin m)} {i : Fin n}
    (hp : v u i (X p) ≤ v u i (X i)) (hq : v u i (X q) ≤ v u i (X i))
    (sub : A ⊆ X p ∪ X q) (win : v u i (X i) < v u i A) : 1 < A.card := by
  have missP : ¬ A ⊆ X p := fun h => win.not_ge ((EfxLocal.mono u hu i h).trans hp)
  have missQ : ¬ A ⊆ X q := fun h => win.not_ge ((EfxLocal.mono u hu i h).trans hq)
  obtain ⟨x,xa,xp⟩ := not_subset.mp missP
  obtain ⟨y,ya,yq⟩ := not_subset.mp missQ
  refine one_lt_card.mpr ⟨x,xa,y,ya,?_⟩
  rintro rfl
  exact (mem_union.mp (sub xa)).elim xp yq

end EfxReciprocal
open Finset EfxLocal EfxReciprocal

theorem efx_reciprocal_offers_force_two_observers {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g)
    (X : Fin n → Finset (Fin m)) (hd : is_partial_allocation X)
    (hs : ∀ i j, i ≠ j → ∀ x ∈ X j, additive_valuation (u i) ((X j).erase x) ≤
      additive_valuation (u i) (X i))
    (p q : Fin n) (ne : p ≠ q)
    (hp : ∀ i, additive_valuation (u i) (X p) ≤ additive_valuation (u i) (X i))
    (hq : ∀ i, additive_valuation (u i) (X q) ≤ additive_valuation (u i) (X i))
    (hmax : ∀ Y : Fin n → Finset (Fin m), is_partial_allocation Y →
      (∀ i j, ∀ x ∈ Y j, additive_valuation (u i) ((Y j).erase x) ≤ additive_valuation (u i) (X i)) →
      (∀ i, additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
      ∀ i, additive_valuation (u i) (Y i) ≤ additive_valuation (u i) (X i))
    (g : Fin m) (hg : ∀ i, g ∉ X i)
    (T U : Finset (Fin m)) (ht : T ⊆ insert g (X p)) (hU : U ⊆ insert g (X q))
    (gt : g ∈ T) (gU : g ∈ U)
    (st : ∀ i, ∀ x ∈ T, additive_valuation (u i) (T.erase x) ≤ additive_valuation (u i) (X i))
    (sU : ∀ i, ∀ x ∈ U, additive_valuation (u i) (U.erase x) ≤ additive_valuation (u i) (X i))
    (wt : additive_valuation (u q) (X q) < additive_valuation (u q) T)
    (wU : additive_valuation (u p) (X p) < additive_valuation (u p) U) :
    ∃ (a b : Fin n) (P Q : Finset (Fin n)) (A B : Finset (Fin m)),
      a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧
      p ∈ P ∧ q ∈ Q ∧ a ∉ P ∧ b ∉ Q ∧ (a ∉ Q ∨ b ∉ P) ∧
      (∀ S ∈ ({P,Q} : Finset (Finset (Fin n))), ∀ i ∈ S, ∀ j, j ≠ p → j ≠ q →
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (X j) → j ∈ S) ∧
      A ⊂ (X p \ T) ∪ U.erase g ∧ B ⊂ (X q \ U) ∪ T.erase g ∧
      1 < A.card ∧ 1 < B.card ∧ Disjoint A B ∧
      (∀ D ∈ ({A,B} : Finset (Finset (Fin m))), ∀ i, ∀ x ∈ D,
        additive_valuation (u i) (D.erase x) ≤ additive_valuation (u i) (X i)) ∧
      additive_valuation (u a) (X a) < additive_valuation (u a) A ∧
      additive_valuation (u b) (X b) < additive_valuation (u b) B ∧
      additive_valuation (u a) (X a) + additive_valuation (u a) T <
        additive_valuation (u a) (X p) + additive_valuation (u a) U ∧
      additive_valuation (u b) (X b) + additive_valuation (u b) U <
        additive_valuation (u b) (X q) + additive_valuation (u b) T := by
  have valid : EfxLocal.valid u X := by
    refine ⟨hd,fun j i x hx => ?_⟩
    by_cases h : i = j
    · subst j
      unfold EfxLocal.v
      rw [additive_valuation_erase_of_mem _ _ _ hx]
      exact sub_le_self _ (hu _ _)
    exact hs _ _ h _ hx
  classical
  have no : ¬ EfxReciprocal.imp u X := by
    rintro ⟨Y,ds,ok,gain,i,lt⟩
    exact lt.not_ge (hmax Y ds (fun i j => ok j i) gain i)
  by_cases it : v u p (X p) < v u p T
  · exact (no (lone valid hg ht st it)).elim
  by_cases ju : v u q (X q) < v u q U
  · exact (no (lone valid hg hU sU ju)).elim
  let P := (X p \ T) ∪ U.erase g
  let Q := (X q \ U) ∪ T.erase g
  obtain ⟨sp,ep⟩ := exchange u X ne valid hg ht hU gt gU
  obtain ⟨sq,eq⟩ := exchange u X ne.symm valid hg hU ht gU gt
  have rp : v u p (X p) < v u p P := by dsimp [P]; linarith [ep p]
  have rq : v u q (X q) < v u q Q := by dsimp [Q]; linarith [eq q]
  obtain ⟨A,aa,⟨a,aw⟩,oa⟩ := minimal u X (D:=P) ⟨p,rp⟩
  obtain ⟨B,bb,⟨b,bw⟩,ob⟩ := minimal u X (D:=Q) ⟨q,rq⟩
  have xa : A ⊆ insert g (X p ∪ X q) := (aa.trans sp).trans (subset_insert _ _)
  have xb : B ⊆ insert g (X q ∪ X p) := (bb.trans sq).trans (subset_insert _ _)
  have ap' : A ⊂ P := by
    refine ⟨aa,fun sub => ?_⟩
    have ri := rp.trans_le (EfxLocal.mono u hu p sub)
    exact no (both valid hg ne xa (ht.trans (insert_subset_insert _ subset_union_left))
      ((nextTo valid ne ht hU).mono_left aa) oa st EfxReciprocal.root EfxReciprocal.root (other ne) ri wt)
  have bq' : B ⊂ Q := by
    refine ⟨bb,fun sub => ?_⟩
    have ri := rq.trans_le (EfxLocal.mono u hu q sub)
    exact no (both valid hg ne.symm xb (hU.trans (insert_subset_insert _ subset_union_left))
      ((nextTo valid ne.symm hU ht).mono_left bb) ob sU EfxReciprocal.root EfxReciprocal.root (other ne.symm) ri wU)
  by_cases ah : a ∈ seen u X p q
  · exfalso; apply no; exact both valid hg ne xa (ht.trans (insert_subset_insert _ subset_union_left))
      ((nextTo valid ne ht hU).mono_left aa) oa st ah root (other ne) aw wt
  by_cases bh : b ∈ seen u X q p
  · exfalso; apply no; exact both valid hg ne.symm xb (hU.trans (insert_subset_insert _ subset_union_left))
      ((nextTo valid ne.symm hU ht).mono_left bb) ob sU bh root (other ne.symm) bw wU
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x h1 h2
    rcases mem_union.mp h1 with h1|h1 <;> rcases mem_union.mp h2 with h2|h2
    · exact disjoint_left.mp (valid.1 _ _ ne) (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
    · exact (mem_sdiff.mp h1).2 (mem_erase.mp h2).2
    · exact (mem_sdiff.mp h2).2 (mem_erase.mp h1).2
    have xi := (mem_insert.mp (ht (mem_erase.mp h2).2)).resolve_left (mem_erase.mp h2).1
    have xj := (mem_insert.mp (hU (mem_erase.mp h1).2)).resolve_left (mem_erase.mp h1).1
    exact disjoint_left.mp (valid.1 _ _ ne) xi xj
  rw [union_comm] at xb
  have outside : a ∉ seen u X q p ∨ b ∉ seen u X p q := by
    by_contra! h
    exact no (both valid hg ne xb xa (dis.mono aa bb).symm ob oa h.2 h.1 ah bw aw)
  have aa' : v u a (X a) + v u a T < v u a (X p) + v u a U := by
    rw [← ep a]
    exact add_lt_add_of_lt_of_le (aw.trans_le (EfxLocal.mono u hu a aa)) le_rfl
  have bb' : v u b (X b) + v u b U < v u b (X q) + v u b T := by
    rw [← eq b]
    exact add_lt_add_of_lt_of_le (bw.trans_le (EfxLocal.mono u hu b bb)) le_rfl
  have ap : a ≠ p := fun h => ah (h.symm ▸ EfxReciprocal.root)
  have bq : b ≠ q := fun h => bh (h.symm ▸ EfxReciprocal.root)
  have au : v u a T < v u a U := by
    have h : v u a (X p) ≤ v u a (X a) := hp a
    linarith
  have bt : v u b U < v u b T := by
    have h : v u b (X q) ≤ v u b (X b) := hq b
    linarith
  have ab : a ≠ b := by rintro rfl; exact au.not_ge bt.le
  have aq : a ≠ q := by
    intro h
    have w : v u q (X q) < v u q T := wt
    subst a; exact ju (w.trans au)
  have bp : b ≠ p := by
    intro h
    have w : v u p (X p) < v u p U := wU
    subst b; exact it (w.trans bt)
  refine ⟨a,b,seen u X p q,seen u X q p,A,B,ab,ap,aq,bp,bq,EfxReciprocal.root,
    EfxReciprocal.root,ah,bh,outside,?_,ap',bq',
    EfxReciprocal.large hu (hp a) (hq a) (aa.trans sp) aw,
    EfxReciprocal.large hu (hq b) (hp b) (bb.trans sq) bw,
    dis.mono aa bb,?_,aw,bw,aa',bb'⟩
  · intro S h
    rcases mem_insert.mp h with rfl|h
    · exact EfxReciprocal.closed
    rw [mem_singleton.mp h]
    exact EfxReciprocal.rev EfxReciprocal.closed
  intro D h
  rcases mem_insert.mp h with rfl|h
  · exact oa
  rw [mem_singleton.mp h]; exact ob
