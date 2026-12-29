import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTriangleProposals
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# balanced_ef_one_one_pairs_triples

Topic: fair_division   Node: d635c6845ede

Provenance: original. Related work: IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See the campaign note proposals.md and experiment 89771. Theorems 2 and 3 treat identical valuations or prime-power population sizes. Extend the proposal construction for triples to unequal sizes by restricting the allowed family. Web rechecked 29 December 2026.

For all natural numbers n and m with 2*n < m and m ≤ 3*n, and every profile of arbitrary real-valued set functions on m items, one per agent, there is a complete allocation to the n agents giving each at least two and at most three items. For each ordered pair i,j of agents there are subsets X of the bundle of i and Y of the bundle of j, each containing at most one item, such that i values its own bundle with X removed at least as highly as the bundle of j with Y removed.
-/

open Finset Prop3290
set_option maxHeartbeats 1600000
namespace Pad3290
variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {Z R : Finset B} {C W : Rows A B} {v : A → Finset B → ℝ} {F : B → Prop}

def thin (Z T : Finset B) := (T ∩ Z).card ≤ 1

def twins (Z : Finset B) (v : A → Finset B → ℝ) :=
  ∀ i S, Disjoint S Z → ∀ d ∈ Z, ∀ e ∈ Z, v i (insert d S) = v i (insert e S)

def accepts (Z : Finset B) (v : A → Finset B → ℝ) (C W : Rows A B) (j : A) (d : B) :=
  thin Z (insert d (C j)) ∧ safeAt v W (insert d (C j))

lemma realSpare {S : Finset B} {x : B} (sm : thin Z S) (hx : x ∉ Z) : thin Z (insert x S) := by
  have eq : insert x S ∩ Z = S ∩ Z := by
    ext z
    simp only [mem_inter,mem_insert]
    exact ⟨fun h => ⟨h.1.resolve_left (fun eq => hx (eq ▸ h.2)),h.2⟩,
      fun h => ⟨.inr h.1,h.2⟩⟩
  unfold thin
  rwa [eq]

lemma realRow {S : Finset B} (dis : Disjoint S Z) (x) : thin Z (insert x S) := by
  have sub : insert x S ∩ Z ⊆ ({x} : Finset B) := by
    intro z hz
    obtain ⟨zs,zz⟩ := mem_inter.mp hz
    exact mem_singleton.mpr ((mem_insert.mp zs).resolve_right
      (fun m => disjoint_left.mp dis m zz))
  exact (card_le_card sub).trans (card_singleton x).le

omit [DecidableEq A] in
lemma coverOne (fin : Finish (thin Z) v C W F)
    (small : ∀ j, thin Z (C j)) (same : twins Z v) (real : ∃ k, Disjoint (C k) Z)
    (d) (fd : free C d) : ∃ j, accepts Z v C W j d := by
  obtain ⟨i,j,x,a,y,b,ci,cj,fx,fy,ab,T,ot,at',bt⟩ := fin.last
  have f := fin.spare _ fd
  have firstChoice (k) (z) (mem : z ∈ C k) (fz : F z) (ok : thin Z (insert d (C k))) :
      ∃ l, accepts Z v C W l d :=
    ⟨k,ok,fin.boundary _ d f (fd _) ok (.inl ⟨z,mem,fz⟩)⟩
  have xm : x ∈ C i := by simp [ci]
  have ym : y ∈ C j := by simp [cj]
  by_cases dz : d ∈ Z
  · obtain ⟨k,hk⟩ := real
    have useTwin (l) (z) (mem : z ∈ C l) (fz : F z) (zz : z ∈ Z) :
        ∃ l, accepts Z v C W l d := by
      refine ⟨k,realRow hk d,?_⟩
      by_cases ne : insert d (C k) = W k
      · have zk : z ∉ C k := fun h => disjoint_left.mp hk h zz
        have other : insert z (C k) ≠ W k := by
          intro h
          have dm : d ∈ insert z (C k) := by rw [h,← ne]; simp
          exact fd l (((mem_insert.mp dm).resolve_right (fd k)).symm ▸ mem)
        intro r
        rw [same r _ hk d dz z zz]
        exact fin.boundary _ z fz zk (realRow hk z) (.inr other) r
      exact fin.boundary _ d f (fd _) (realRow hk d) (.inr ne)
    by_cases xz : x ∈ Z
    · exact useTwin i x xm fx xz
    by_cases yz : y ∈ Z
    · exact useTwin j y ym fy yz
    by_cases az : a ∈ Z
    · have bz : b ∉ Z := fun bz => ab (card_le_one.mp ot a (mem_inter.mpr ⟨at',az⟩)
        b (mem_inter.mpr ⟨bt,bz⟩))
      exact firstChoice j y ym fy (realRow (by simp [cj,disjoint_insert_left,yz,bz]) d)
    exact firstChoice i x xm fx (realRow (by simp [ci,disjoint_insert_left,xz,az]) d)
  exact firstChoice i x xm fx (realSpare (small i) dz)

omit [DecidableEq A] in
lemma markedBound (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (out : ∀ d ∈ R, free C d)
    (S : Finset A) (touched : ∀ i ∈ S, ¬Disjoint (C i) Z) :
    S.card ≤ (Z \ R).card := by
  let H := fun i => C i ∩ Z
  have sub : S.biUnion H ⊆ Z \ R := by
    intro z hz
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hz
    obtain ⟨zi,zz⟩ := mem_inter.mp hm
    exact mem_sdiff.mpr ⟨zz,fun h => out z h i zi⟩
  have sep' (i) (_ : i ∈ S) (j) (_ : j ∈ S) (ij : i ≠ j) : Disjoint (H i) (H j) :=
    (sep i j ij).mono (inter_subset_left) (inter_subset_left)
  have ge (i) (hi : i ∈ S) : 1 ≤ (H i).card := by
    apply one_le_card.mpr
    by_contra h
    apply touched i hi
    exact disjoint_left.mpr (fun z zi zz => h ⟨z,mem_inter.mpr ⟨zi,zz⟩⟩)
  have cnt := card_le_card sub
  rw [card_biUnion sep'] at cnt
  exact le_trans (by simpa using sum_le_sum ge : S.card ≤ ∑ i ∈ S, (H i).card) cnt

omit [DecidableEq A] in
lemma almost (fin : Finish (thin Z) v C W F) {j : A} {D : Finset B}
    (sub : ∀ d ∈ R, free C d) (ok : ∀ d ∈ R, thin Z (insert d (C j)))
    (inc : ∀ d ∈ R, accepts Z v C W j d → d ∈ D) : R.card ≤ D.card + 1 := by
  have bound : (R \ D).card ≤ 1 := by
    have exception (d) (hd : d ∈ R \ D) : insert d (C j) = W j := by
      obtain ⟨dr,dd⟩ := mem_sdiff.mp hd
      by_contra ne
      have fd := sub d dr
      exact dd (inc d dr ⟨ok d dr,fin.boundary _ d (fin.spare _ fd) (fd j) (ok d dr) (.inr ne)⟩)
    apply card_le_one.mpr
    intro d hd e he
    have hm : d ∈ insert e (C j) := by rw [exception e he,← exception d hd]; simp
    exact (mem_insert.mp hm).resolve_right (sub d (mem_sdiff.mp hd).1 j)
  have := card_le_card_sdiff_add_card (s := R) (t := D)
  omega

variable [Fintype A] [Fintype B]
omit [Fintype B] in
lemma complete (fin : Finish (thin Z) v C W F)
    (small : ∀ j, thin Z (C j)) (same : twins Z v)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (out : ∀ d ∈ R, free C d)
    (num : R.card = Fintype.card A) (few : Z.card < Fintype.card A) :
    ∃ f : A → B, Function.Injective f ∧ ∀ i, f i ∈ R ∧ accepts Z v C W i (f i) := by
  classical
  let D := fun j => R.filter (accepts Z v C W j)
  have real : ∃ k, Disjoint (C k) Z := by
    by_contra! h
    have le := (markedBound sep out univ (fun k _ => h k)).trans
      (card_le_card (sdiff_subset : Z \ R ⊆ Z))
    rw [card_univ] at le
    exact few.not_ge le
  have hall (S : Finset A) : S.card ≤ (S.biUnion D).card := by
    have inc (i) (hi : i ∈ S) (d) (dr : d ∈ R) (h : accepts Z v C W i d) :
        d ∈ S.biUnion D := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨dr,h⟩⟩
    by_cases all : S = univ
    · have sub : R ⊆ S.biUnion D := by
        intro d hd
        obtain ⟨j,hj⟩ := coverOne fin small same real d (out d hd)
        exact inc j (by rw [all]; simp) d hd hj
      exact le_trans (by rw [all,card_univ,num]) (card_le_card sub)
    have less : S.card < Fintype.card A := by
      simpa using card_lt_card (ssubset_univ_iff.mpr all)
    by_cases yes : ∃ j ∈ S, Disjoint (C j) Z
    · obtain ⟨j,hj,h⟩ := yes
      have le := almost fin out (fun d _ => realRow h d) (inc j hj)
      omega
    push Not at yes
    have sm := markedBound sep out S yes
    rcases S.eq_empty_or_nonempty with em | ⟨j,hj⟩
    · simp [em]
    have le := almost (R := R \ Z) (j := j) (D := S.biUnion D) fin
      (fun d hd => out _ (mem_sdiff.mp hd).1)
      (fun d hd => realSpare (small j) (mem_sdiff.mp hd).2)
      (fun d hd => inc j hj d (mem_sdiff.mp hd).1)
    have a := card_sdiff_add_card Z R
    have b := card_sdiff_add_card R Z
    rw [union_comm] at a
    omega
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective D).mp hall
  exact ⟨f,inj,fun i => mem_filter.mp (hf i)⟩

lemma extend [Nonempty A] (size : Fintype.card B = 3 * Fintype.card A)
    (few : Z.card < Fintype.card A) (same : twins Z v) :
    ∃ C W T : Rows A B,
      (∀ i, (C i).card = 2 ∧ C i ⊆ W i ∧ (W i).card = 3 ∧ C i ⊆ T i ∧
        (T i).card = 3 ∧ thin Z (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ x, ∃ i, x ∈ T i) ∧ ∀ i j, v i (T j) ≤ v i (W i) := by
  classical
  have ample (S : Finset B) (small : S.card ≤ 2 * (Fintype.card A - 1)) :
      ∃ R : Finset B, thin Z R ∧ R.card = 3 ∧ Disjoint R S := by
    have cnt : 3 ≤ (Z ∪ S)ᶜ.card := by
      rw [card_compl,size]
      have := card_union_le Z S
      omega
    obtain ⟨R,sub,sz⟩ := exists_subset_card_eq cnt
    have rz : Disjoint R Z := disjoint_left.mpr (fun _ h z =>
      mem_compl.mp (sub h) (mem_union_left _ z))
    refine ⟨R,?_,sz,disjoint_left.mpr (fun _ h s => mem_compl.mp (sub h) (mem_union_right _ s))⟩
    simp [thin,disjoint_iff_inter_eq_empty.mp rz]
  obtain ⟨C,W,st,all,F,fin⟩ := Prop3290.full v ample
  have each (j) : (C j).card = 2 ∧ C j ⊆ W j ∧ (W j).card = 3 ∧ thin Z (C j) := by
    obtain ⟨sz,e,off,eq,o⟩ := (st.1.rows j).resolve_left (all j)
    have sub : C j ⊆ W j := by rw [eq]; exact subset_insert ..
    exact ⟨sz,sub,by rw [eq,card_insert_of_notMem off,sz],
      (card_le_card (inter_subset_inter sub (Subset.refl Z))).trans o⟩
  let R := (univ.biUnion C)ᶜ
  have fr (d) (hd : d ∈ R) : free C d :=
    fun l hl => mem_compl.mp hd (mem_biUnion.mpr ⟨l,mem_univ _,hl⟩)
  have num : R.card = Fintype.card A := by
    unfold R
    rw [card_compl,size,card_biUnion (fun i _ j _ ne => st.1.apart i j ne)]
    simp only [fun j => (each j).1,sum_const,card_univ,smul_eq_mul]
    omega
  obtain ⟨f,inj,hf⟩ := complete fin (fun j => (each j).2.2.2) same st.1.apart fr num few
  let T := fun i => insert (f i) (C i)
  have off (i j) : f i ∉ C j := fr _ (hf i).1 j
  have cards (i) : (T i).card = 3 := by
    unfold T; rw [card_insert_of_notMem (off i i),(each i).1]
  have sep (i j) (ne : i ≠ j) : Disjoint (T i) (T j) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hx with rfl|xi <;> rcases mem_insert.mp hy with h|xj
    · exact ne (inj h)
    · exact off i j xj
    · exact off j i (h ▸ xi)
    · exact disjoint_left.mp (st.1.apart i j ne) xi xj
  have cov : univ.biUnion T = univ := by
    apply eq_univ_of_card
    rw [card_biUnion (fun i _ j _ ne => sep i j ne),size]
    simp [cards,Nat.mul_comm]
  refine ⟨C,W,T,fun i => ⟨(each i).1,(each i).2.1,(each i).2.2.1,subset_insert ..,
    cards i,(hf i).2.1⟩,sep,?_,fun i j => (hf j).2.2 i⟩
  intro x
  have mem : x ∈ univ.biUnion T := by rw [cov]; simp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp mem
  exact ⟨i,hi⟩
end Pad3290

namespace Real3290
open Pad3290
variable {m r n : ℕ}
abbrev Ground (m r : ℕ) := Fin m ⊕ Fin r
def dummy (m r : ℕ) : Finset (Ground m r) := univ.map Function.Embedding.inr
def real (S : Finset (Ground m r)) := univ.filter fun x : Fin m => Sum.inl x ∈ S

lemma memReal {S : Finset (Ground m r)} {x : Fin m} :
    x ∈ real S ↔ Sum.inl x ∈ S := by simp [real]

lemma countDummy (m r : ℕ) : (dummy m r).card = r := by simp [dummy]

lemma notDummy (r : ℕ) (x : Fin m) : Sum.inl x ∉ dummy m r := by
  simp [dummy,Function.Embedding.inr]

lemma countReal (S : Finset (Ground m r)) :
    (real S).card = S.card - (S ∩ dummy m r).card := by
  have eq : (real S).map Function.Embedding.inl = S \ dummy m r := by
    ext x
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact mem_sdiff.mpr ⟨memReal.mp ha,notDummy r a⟩
    intro h
    rcases x with a|b
    · exact mem_map.mpr ⟨a,memReal.mpr (mem_sdiff.mp h).1,rfl⟩
    exact False.elim ((mem_sdiff.mp h).2 (mem_map.mpr ⟨b,mem_univ _,rfl⟩))
  rw [← card_map (f := Function.Embedding.inl (β := Fin r)) (s := real S),eq,
    card_sdiff,inter_comm]

lemma project {C T : Finset (Ground m r)} (sub : C ⊆ T) (c : C.card = 2) (t : T.card = 3) :
    real C ⊆ real T ∧ (real T \ real C).card ≤ 1 := by
  have eq : real T \ real C = real (T \ C) := by
    ext; simp [memReal]
  refine ⟨fun _ h => memReal.mpr (sub (memReal.mp h)),?_⟩
  rw [eq,countReal,card_sdiff_of_subset sub,c,t]
  omega

lemma unpadInsert (S : Finset (Ground m r)) {d} (dd : d ∈ dummy m r) :
    real (insert d S) = real S := by
  ext x
  have ne : Sum.inl x ≠ d := fun e => notDummy r x (e.symm ▸ dd)
  simp [memReal,ne]

lemma floorExists (u : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    ∃ t : ℝ, (∀ Y ⊆ S, (S \ Y).card ≤ 1 → t ≤ u Y) ∧
      ∃ Y ⊆ S, (S \ Y).card ≤ 1 ∧ t = u Y := by
  let D := S.powerset.filter (fun Y => (S \ Y).card ≤ 1)
  obtain ⟨Y,hy,mn⟩ := exists_min_image D u ⟨S,by simp [D]⟩
  obtain ⟨ys,yd⟩ := mem_filter.mp hy
  exact ⟨u Y,fun X xs xd => mn X (mem_filter.mpr ⟨mem_powerset.mpr xs,xd⟩),
    Y,mem_powerset.mp ys,yd,rfl⟩

lemma solution {T : Fin n → Finset (Ground m r)}
    (sep : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (cov : ∀ x, ∃ i, x ∈ T i) :
    ∃ σ : Fin m → Fin n, ∀ i, bundle_of σ i = real (T i) := by
  choose f hf using cov
  refine ⟨fun x => f (Sum.inl x),fun i => ?_⟩
  ext z
  simp only [bundle_of,mem_filter,mem_univ,true_and,memReal]
  exact ⟨fun e => e ▸ hf (Sum.inl z),
    fun h => Classical.byContradiction fun ne => disjoint_left.mp (sep _ i ne) (hf _) h⟩
end Real3290

open Real3290 Pad3290

theorem balanced_ef_one_one_pairs_triples (n m : ℕ) (lo : 2*n < m) (hi : m ≤ 3*n)
    (u : Fin n → Finset (Fin m) → ℝ) :
    ∃ σ : Fin m → Fin n,
      (∀ i, 2 ≤ (bundle_of σ i).card ∧ (bundle_of σ i).card ≤ 3) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        u i (bundle_of σ j \ Y) ≤ u i (bundle_of σ i \ X) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let r := 3*n-m
  choose w hw using fun i S => Real3290.floorExists (u i) S
  let v := fun i (T : Finset (Ground m r)) => w i (real T)
  have same : twins (dummy m r) v := by
    intro i S _ d dd e de
    unfold v
    rw [unpadInsert S dd,unpadInsert S de]
  have size : Fintype.card (Ground m r) = 3 * Fintype.card (Fin n) := by
    simp [Ground,r]; omega
  have few : (dummy m r).card < Fintype.card (Fin n) := by
    rw [countDummy,Fintype.card_fin]
    unfold r; omega
  obtain ⟨C,W,T,h,sep,cov,safe⟩ := Pad3290.extend size few same
  obtain ⟨σ,eq⟩ := Real3290.solution sep cov
  refine ⟨σ,?_,?_⟩
  · intro i
    rw [eq,countReal,(h i).2.2.2.2.1]
    have small : (T i ∩ dummy m r).card ≤ 1 := (h i).2.2.2.2.2
    omega
  intro i j
  rw [eq,eq]
  obtain ⟨cs,cw,ws,ct,ts,_⟩ := h i
  obtain ⟨sub,le⟩ := project ct cs ts
  obtain ⟨sub',le'⟩ := project cw cs ws
  obtain ⟨Y,ys,yd,wY⟩ := (hw i (real (T j))).2
  refine ⟨real (T i) \ real (C i),sdiff_subset,real (T j) \ Y,sdiff_subset,le,yd,?_⟩
  rw [Finset.sdiff_sdiff_eq_self ys,Finset.sdiff_sdiff_eq_self sub,← wY]
  exact (safe i j).trans ((hw i (real (W i))).1 _ sub' le')
