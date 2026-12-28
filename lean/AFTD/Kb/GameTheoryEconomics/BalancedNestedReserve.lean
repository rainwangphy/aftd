import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_nested_reserve

Topic: fair_division   Node: 41e1ef9613a9

Provenance: original. Related work: IN-3145, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. The paper handles identical valuations and prime powers. Compare the secretive agent setting in arXiv:1811.10859. Uses the boundary and balanced exchange in balanced_ef_one_one_binary.

For n positive and m arbitrary, fix any subset I of the n agents and a predicate on item subsets for each agent. For indices i ≤ j in I, require that every set passing i also passes j. There exist a complete allocation with sizes differing by at most one and a fixed deletion of at most one item from each slot. For every set L of slots with |L| + |I| ≤ n there is a permutation of the n slots giving each i in I a slot outside L. Each such agent can delete at most one item of its assigned slot so its predicate holds on the remainder whenever it holds on any slot after that slot’s fixed deletion.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
open Finset BDel

namespace NestedReserve

variable {n m : ℕ} (p : Fin n → Finset (Fin m) → Prop)

def rankTo (E : Finset (Fin n)) (i : Fin n) : ℕ :=
  (E.filter fun j => j ≤ i).card

def Room (k : ℕ) (E : Finset (Fin n)) (σ : Fin m → Fin n) : Prop :=
  balanced σ ∧ ∀ i ∈ E, k + rankTo E i ≤ (edges p σ i).card

def Final (I E : Finset (Fin n)) : Prop :=
  E ⊆ I ∧ ∀ d ∈ I \ E, ∀ i ∈ E, d < i

lemma extend {I E : Finset (Fin n)} (fin : Final I E) {d : Fin n} (hd : d ∈ I \ E)
    (last : ∀ j ∈ I \ E, j ≤ d) : Final I (insert d E) := by
  refine ⟨insert_subset (mem_sdiff.mp hd).1 fin.1,?_⟩
  intro i hi j hj
  obtain ⟨ii,ie⟩ := mem_sdiff.mp hi
  have h : i ∈ I \ E := mem_sdiff.mpr ⟨ii,fun w => ie (mem_insert_of_mem w)⟩
  rcases mem_insert.mp hj with rfl | he
  · exact lt_of_le_of_ne (last i h) (fun e => ie (mem_insert.mpr (Or.inl e)))
  exact fin.2 i h j he

lemma final_max (I : Finset (Fin n)) (hn : 0 < n) (k : ℕ) :
    ∃ E, Final I E ∧ (∃ σ, Room p k E σ) ∧
      ∀ F, Final I F → (∃ σ, Room p k F σ) → F.card ≤ E.card := by
  classical
  obtain ⟨σ,b⟩ := start hn m
  let S := univ.filter fun E => Final I E ∧ ∃ τ, Room p k E τ
  have em : ∅ ∈ S := mem_filter.mpr ⟨mem_univ _,⟨empty_subset _,by simp⟩,σ,b,by simp⟩
  obtain ⟨E,hE,mx⟩ := exists_max_image S card ⟨∅,em⟩
  obtain ⟨he,fe⟩ := (mem_filter.mp hE).2
  exact ⟨E,he,fe,fun F h e => mx F (mem_filter.mpr ⟨mem_univ _,h,e⟩)⟩

lemma best {E : Finset (Fin n)} {k : ℕ} (able : ∃ σ, Room p k E σ) (d : Fin n) :
    ∃ σ, Room p k E σ ∧ (∀ τ, Room p k E τ →
      (edges p τ d).card ≤ (edges p σ d).card) ∧
      ∀ τ, Room p k E τ → (edges p τ d).card = (edges p σ d).card →
      (hot p σ {d}).card ≤ (hot p τ {d}).card := by
  classical
  obtain ⟨σ,h⟩ := able
  let W := univ.filter (Room p k E)
  obtain ⟨x,hx,mx⟩ := exists_max_image W (fun a => (edges p a d).card)
    ⟨σ,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let V := W.filter fun a => (edges p a d).card = (edges p x d).card
  obtain ⟨y,hy,my⟩ := exists_min_image V (fun a => (hot p a {d}).card)
    ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨yw,e⟩ := mem_filter.mp hy
  refine ⟨y,(mem_filter.mp yw).2,fun a ha => ?_,fun a ha he => ?_⟩
  · exact (mx a (mem_filter.mpr ⟨mem_univ _,ha⟩)).trans e.ge
  exact my a (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,he.trans e⟩)

lemma slack {I E : Finset (Fin n)} {σ : Fin m → Fin n} {d : Fin n} {k : ℕ}
    (ki : k + I.card = n) (fin : Final I E) (hd : d ∈ I \ E)
    (ok : Room p k E σ) (nx : ¬ Room p k (insert d E) σ)
    (mon : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → ∀ X, p i X → p j X) :
    ∃ f, f ∉ edges p σ d ∧ ∀ i ∈ E, f ∈ edges p σ i →
      k + rankTo E i < (edges p σ i).card := by
  classical
  let W := (insert d E).filter fun j => (edges p σ j).card ≤ k + rankTo E j
  have ne : W.Nonempty := by
    by_contra emp
    apply nx
    refine ⟨ok.1,fun i hi => ?_⟩
    have strict : k + rankTo E i < (edges p σ i).card :=
      lt_of_not_ge (fun hu => emp ⟨i,mem_filter.mpr ⟨hi,hu⟩⟩)
    have sub : ((insert d E).filter fun j => j ≤ i) ⊆ insert d (E.filter fun j => j ≤ i) := by
      intro j hj
      obtain ⟨h,g⟩ := mem_filter.mp hj
      exact mem_insert.mpr ((mem_insert.mp h).imp_right fun je => mem_filter.mpr ⟨je,g⟩)
    have c := (card_le_card sub).trans (card_insert_le _ _)
    unfold rankTo at *
    omega
  let j := W.max' ne
  obtain ⟨hj,bound⟩ := mem_filter.mp (show j ∈ W from max'_mem W ne)
  have ji : j ∈ I := insert_subset (mem_sdiff.mp hd).1 fin.1 hj
  have dj : d ≤ j := by
    rcases mem_insert.mp hj with e|he
    · exact e.ge
    exact (fin.2 d hd j he).le
  have small : (edges p σ j).card < (univ : Finset (Fin n)).card := by
    have s : E.card < I.card := card_lt_card
      ⟨fin.1,fun q => (mem_sdiff.mp hd).2 (q (mem_sdiff.mp hd).1)⟩
    have r : rankTo E j ≤ E.card := card_le_card (filter_subset _ _)
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card small
  have miss (i) (ii : i ∈ I) (ij : i ≤ j) (fi : f ∈ edges p σ i) : False := by
    obtain ⟨C,hC,yes⟩ := (mem_edges p).mp fi
    exact hf ((mem_edges p).mpr ⟨C,hC,mon i ii j ji ij C yes⟩)
  refine ⟨f,miss d (mem_sdiff.mp hd).1 dj,fun i ie fi => ?_⟩
  apply lt_of_not_ge
  intro bad
  exact miss i (fin.1 ie) (le_max' W i (mem_filter.mpr ⟨mem_insert_of_mem ie,bad⟩)) fi

lemma count_change (U V : Finset (Fin n)) (f : Fin n)
    (keep : ∀ i ∈ U, i ≠ f → i ∈ V) :
    U.card ≤ V.card + 1 ∧ (f ∉ U → U.card ≤ V.card) := by
  have sub : U ⊆ insert f V := by
    intro i hi
    by_cases eq : i = f
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert_of_mem (keep i hi eq)
  exact ⟨(card_le_card sub).trans (card_insert_le _ _),fun no =>
    card_le_card (fun i hi => keep i hi (fun e => no (e ▸ hi)))⟩

lemma cleared (I : Finset (Fin n)) (hn : 0 < n) (k : ℕ) (ki : k + I.card = n)
    (mon : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → ∀ X, p i X → p j X) :
    ∃ E σ, Final I E ∧ Room p k E σ ∧
      ∀ a, ∃ C, near (bundle_of σ a) C ∧ ∀ i ∈ I \ E, ¬p i C := by
  classical
  obtain ⟨E,fin,yes,mx⟩ := final_max p I hn k
  by_cases h : (I \ E).Nonempty
  case neg =>
    obtain ⟨σ,ok⟩ := yes
    exact ⟨E,σ,fin,ok,fun a => ⟨_,self_near _,fun i hi => (h ⟨i,hi⟩).elim⟩⟩
  let d := (I \ E).max' h
  have hd : d ∈ I \ E := max'_mem _ _
  have di := (mem_sdiff.mp hd).1
  have last : ∀ i ∈ I \ E, i ≤ d := fun i hi => le_max' _ i hi
  obtain ⟨σ,ok,many,few⟩ := best p yes d
  have nx : ¬ Room p k (insert d E) σ := by
    intro q
    have r := mx _ (extend fin hd last) ⟨σ,q⟩
    rw [card_insert_of_notMem (mem_sdiff.mp hd).2] at r
    omega
  obtain ⟨f,hf,spare⟩ := slack p ki fin hd ok nx mon
  refine ⟨E,σ,fin,ok,fun a => ?_⟩
  by_cases cool : ∃ C, near (bundle_of σ a) C ∧ ¬p d C
  · obtain ⟨C,hC,no⟩ := cool
    exact ⟨C,hC,fun i hi pi => no (mon i (mem_sdiff.mp hi).1 d di (last i hi) C pi)⟩
  have high : ∀ C, near (bundle_of σ a) C → p d C := fun C z =>
    Classical.byContradiction fun lo => cool ⟨C,z,lo⟩
  have af : a ≠ f := fun e => hf (e ▸ (mem_edges p).mpr
    ⟨_,self_near (bundle_of σ a),high _ (self_near _)⟩)
  obtain ⟨X,hx,sz,⟨A,hA,pa⟩,⟨C,hC,pc⟩⟩ := boundary (bundle_of σ a)
    (bundle_of σ f) (p d) (ok.1 a f) (ok.1 f a) high
    (fun Z w pv => hf ((mem_edges p).mpr ⟨Z,w,pv⟩))
  obtain ⟨τ,tx,off,size⟩ := rearrange σ af X hx sz
  have keep (i) (ii : i ∈ I) (le : d ≤ i) (j) (old : j ∈ edges p σ i)
      (jf : j ≠ f) : j ∈ edges p τ i := by
    rw [mem_edges]
    by_cases ja : j = a
    · rw [ja,tx]
      exact ⟨A,hA,mon d di i ii le A pa⟩
    rw [off _ ja jf]
    exact (mem_edges p).mp old
  have room : Room p k E τ := by
    refine ⟨fun i j => by rw [size,size];exact ok.1 i j,fun i ie => ?_⟩
    have c := count_change _ _ f (keep i (fin.1 ie) (fin.2 d hd i ie).le)
    by_cases fi : f ∈ edges p σ i
    · have st := spare i ie fi
      omega
    exact (ok.2 i ie).trans (c.2 fi)
  have sub : edges p σ d ⊆ edges p τ d :=
    fun j hj => keep d di le_rfl j hj (fun e => hf (e ▸ hj))
  have eq := eq_of_subset_of_card_le sub (many τ room)
  have lo := few τ room (congrArg card eq.symm)
  have cold : a ∉ hot p τ {d} := by
    intro z
    have hz := (mem_hot p).mp z
    rw [tx] at hz
    obtain ⟨i,hi,pv⟩ := hz C hC
    exact pc (mem_singleton.mp hi ▸ pv)
  have old : a ∈ hot p σ {d} :=
    (mem_hot p).mpr fun Z z => ⟨d,mem_singleton_self _,high Z z⟩
  apply False.elim
  apply not_lt_of_ge lo
  apply card_lt_card
  refine ⟨?_,fun sub => cold (sub old)⟩
  intro j hj
  have ja : j ≠ a := fun e => cold (e ▸ hj)
  have jf : j ≠ f := by
    intro e
    subst j
    obtain ⟨i,hi,yes⟩ := (mem_hot p).mp hj _ (self_near _)
    have hit : f ∈ edges p τ d := (mem_edges p).mpr
      ⟨_,self_near _,mem_singleton.mp hi ▸ yes⟩
    exact hf (eq.symm ▸ hit)
  rw [mem_hot] at hj ⊢
  rw [off j ja jf] at hj
  exact hj

lemma match_away {k : ℕ} {I E : Finset (Fin n)} {σ : Fin m → Fin n}
    (fin : Final I E) (ok : Room p k E σ) (L : Finset (Fin n))
    (lk : L.card ≤ k) (li : L.card + I.card ≤ n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i ∈ I, e i ∉ L ∧ (i ∈ E → e i ∈ edges p σ i) := by
  classical
  let w (i : Fin n) : Finset (Fin n) :=
    if i ∈ E then edges p σ i \ L else if i ∈ I then univ \ L else univ
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion w).card := by
    by_cases si : S ⊆ I
    case neg =>
      obtain ⟨i,his,no⟩ := not_subset.mp si
      have ne : i ∉ E := fun h => no (fin.1 h)
      apply card_le_card
      exact fun j _ => mem_biUnion.mpr ⟨i,his,by simp [w,ne,no]⟩
    by_cases se : S ⊆ E
    case neg =>
      obtain ⟨i,his,no⟩ := not_subset.mp se
      have u : univ \ L ⊆ S.biUnion w :=
        fun j hj => mem_biUnion.mpr ⟨i,his,by simpa [w,no,si his] using hj⟩
      have c := card_le_card u
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at c
      have := card_le_card si
      omega
    by_cases hs : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
      exact Nat.zero_le _
    let i := S.max' hs
    have his : i ∈ S := max'_mem S hs
    have r : S.card ≤ rankTo E i := card_le_card
      (fun j hj => mem_filter.mpr ⟨se hj,le_max' S j hj⟩)
    have u : edges p σ i \ L ⊆ S.biUnion w :=
      fun j hj => mem_biUnion.mpr ⟨i,his,by simpa [w,se his] using hj⟩
    have c := card_le_card u
    have a := card_sdiff_add_card_inter (edges p σ i) L
    have b : (edges p σ i ∩ L).card ≤ L.card := card_le_card inter_subset_right
    have := ok.2 i (se his)
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective w).mp hall
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e,fun i ii => ?_⟩
  have h : e i ∈ w i := hf i
  by_cases ie : i ∈ E
  · simp only [w,if_pos ie,mem_sdiff] at h
    exact ⟨h.2,fun _ => h.1⟩
  simp only [w,if_neg ie,if_pos ii,mem_sdiff] at h
  exact ⟨h.2,fun w => (ie w).elim⟩
end NestedReserve

open NestedReserve

theorem balanced_nested_reserve {n m : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (p : Fin n → Finset (Fin m) → Prop)
    (nested : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → ∀ X, p i X → p j X) :
    ∃ (σ : Fin m → Fin n) (Y : Fin n → Finset (Fin m)),
      (∀ a b, (bundle_of σ a).card ≤ (bundle_of σ b).card + 1) ∧
      (∀ j, Y j ⊆ bundle_of σ j ∧ (Y j).card ≤ 1) ∧
      ∀ L : Finset (Fin n), L.card + I.card ≤ n →
        ∃ e : Equiv.Perm (Fin n), ∀ i ∈ I, e i ∉ L ∧
          ∃ X ⊆ bundle_of σ (e i), X.card ≤ 1 ∧
            ∀ j, p i (bundle_of σ j \ Y j) → p i (bundle_of σ (e i) \ X) := by
  classical
  let k := n - I.card
  have ki : k + I.card = n := Nat.sub_add_cancel (by simpa using card_le_univ I)
  obtain ⟨E,σ,fin,ok,low⟩ := cleared p I hn k ki nested
  choose B bnear negative using low
  refine ⟨σ,fun j => bundle_of σ j \ B j,ok.1,
    fun j => ⟨sdiff_subset,(bnear j).2⟩,fun L li => ?_⟩
  obtain ⟨e,he⟩ := match_away p fin ok L (by omega) li
  refine ⟨e,fun i ii => ⟨(he i ii).1,?_⟩⟩
  by_cases ie : i ∈ E
  · obtain ⟨A,hA,pa⟩ := (mem_edges p).mp ((he i ii).2 ie)
    refine ⟨_,sdiff_subset,hA.2,fun j _ => ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self hA.1]
  refine ⟨∅,empty_subset _,by simp,fun j pos => ?_⟩
  rw [Finset.sdiff_sdiff_eq_self (bnear j).1] at pos
  exact (negative j i (mem_sdiff.mpr ⟨ii,ie⟩) pos).elim
