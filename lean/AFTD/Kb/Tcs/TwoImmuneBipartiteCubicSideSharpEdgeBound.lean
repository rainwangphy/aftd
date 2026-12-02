import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.C

/-!
# two_immune_bipartite_cubic_side_sharp_edge_bound

Topic: graphs   Node: efb1b2db46a7

Provenance: original. Related work: Original partial result on Question 1 of arXiv:2611.26556. https://arxiv.org/html/2611.26556v1. A cubic vertex is a three-element hyperedge on the opposite side. The graph class includes both sharp families of the source when the centers of the one-vertex sum are on its opposite side.

A finite 2-immune bipartite graph on at least five vertices satisfies 7|E| ≥ 15(|V|−1) whenever every vertex in one fixed part has degree three. The degrees in the opposite part are arbitrary.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneReserve2092
variable {H L : Type*} [DecidableEq H] [DecidableEq L]
def coloring (C : Finset H) (N : H → Finset L) : Prop :=
  ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧
    (∀ i ∈ C, i ∈ R → ((N i).filter (fun e => e ∉ B)).card ≤ 2) ∧
    ∀ i ∈ C, i ∉ R → ((N i).filter (fun e => e ∈ B)).card ≤ 2

theorem reserve (C : Finset H) (N : H → Finset L) (q : H → ℕ)
    (hall : ∀ S ⊆ C, ∑ i ∈ S, q i ≤ (S.biUnion N).card) :
    ∃ P : H → Finset L, (∀ i ∈ C, P i ⊆ N i ∧ (P i).card=q i) ∧
      ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (P i) (P j) := by
  classical
  let T := (i : ↥C) × Fin (q i.val)
  let row : T → H := fun t => t.1.val
  let number : T → ℕ := fun t => t.2.val
  have uniq {x y : T} (e : row x=row y) (k : number x=number y) : x=y := by
    rcases x with ⟨⟨x,hx⟩,⟨j,hj⟩⟩
    rcases y with ⟨⟨y,hy⟩,⟨l,hl⟩⟩
    change x=y at e; change j=l at k; subst y; subst l; rfl
  have upper (B : Finset T) (i : H) : (B.filter (fun t => row t=i)).card ≤ q i := by
    let F := B.filter (fun t => row t=i)
    have inj : Set.InjOn number (F : Set T) := by
      intro x hx y hy h
      exact uniq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h
    have sub : F.image number ⊆ Finset.range (q i) := by
      intro k hk; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hk
      have hi := (Finset.mem_filter.mp ht).2
      apply Finset.mem_range.mpr
      change number t < q i
      rw [← hi]
      exact t.2.isLt
    have l := Finset.card_le_card sub
    rwa [Finset.card_image_of_injOn inj,Finset.card_range] at l
  have condition (B : Finset T) : B.card ≤ (B.biUnion (fun t => N (row t))).card := by
    let S := B.image row
    have sc : S ⊆ C := by
      intro i hi; obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi; exact t.1.property
    have low := Finset.sum_le_sum (s := S) (fun i _ => upper B i)
    have eq := Finset.card_eq_sum_card_image row B
    change B.card = ∑ i ∈ S, (B.filter (fun t => row t=i)).card at eq
    have u : S.biUnion N = B.biUnion (fun t => N (row t)) := by ext l; simp [S]
    rw [← u,eq]
    exact low.trans (hall S sc)
  obtain ⟨g,gin,gmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun t : T => N (row t))).mp condition
  let P (i : H) := (Finset.univ.filter (fun t : T => row t=i)).image g
  refine ⟨P,?_,?_⟩
  · intro i hi
    constructor
    · intro l hl; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hl
      exact (Finset.mem_filter.mp ht).2 ▸ gmem t
    · dsimp [P]; rw [Finset.card_image_of_injective _ gin]
      apply Nat.le_antisymm (upper _ i)
      let make : Fin (q i) → T := fun j => ⟨⟨i,hi⟩,j⟩
      have inj : Function.Injective make := by
        intro x y h; exact Fin.ext (congrArg number h)
      have sub : Finset.univ.image make ⊆ Finset.univ.filter (fun t : T => row t=i) := by
        intro z hz; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz; simp [make,row]
      simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hj
    have xy := gin (ex.trans ey.symm)
    exact ne (((Finset.mem_filter.mp hx).2.symm.trans (congrArg row xy)).trans (Finset.mem_filter.mp hy).2)

def allowance (a b : H) (cap : ℕ) (i : H) := if i=a ∨ i=b then cap else 5
def quotaAt (N : H → Finset L) (a b : H) (cap : ℕ) (i : H) := (N i).card - allowance a b cap i
abbrev quota (N : H → Finset L) (a b i : H) := quotaAt N a b 2 i

def pinned (C : Finset H) (N : H → Finset L) (a b : H) (cap : ℕ) : Prop :=
  ∃ (R : Set H) (B : Set L), a ∈ R ∧ b ∉ R ∧
    (∀ i ∈ C, i ∈ R → ((N i).filter (fun e => e ∉ B)).card ≤ if i=a ∨ i=b then cap else 2) ∧
    ∀ i ∈ C, i ∉ R → ((N i).filter (fun e => e ∈ B)).card ≤ if i=a ∨ i=b then cap else 2

theorem pinned_reserved (C : Finset H) (N P : H → Finset L) (a b : H) (cap : ℕ) (ab : a ≠ b) (owned : ∀ i ∈ C, P i ⊆ N i ∧ (P i).card=quotaAt N a b cap i)
    (dis : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (P i) (P j)) : pinned C N a b cap := by
  classical
  let Q := fun i => N i \ P i
  let paint (R : Set H) : Set L := {e | ∃ i ∈ C, i ∈ R ∧ e ∈ P i}
  let vote (R : Set H) (i : H) := 3 ≤ ((Q i).filter (fun e => e ∈ paint R)).card
  let F : Set H →o Set H := {
    toFun := fun R => {i | i=a ∨ (i ≠ b ∧ vote R i)}
    monotone' := by
      intro R R' sub i hi
      rcases hi with eq | ⟨ib,yes⟩
      · exact Or.inl eq
      · refine Or.inr ⟨ib,yes.trans (Finset.card_le_card ?_)⟩
        intro e he
        obtain ⟨eq,j,jc,jr,ep⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨eq,j,jc,sub jr,ep⟩ }
  let R := F.lfp
  let B := paint R
  have fixed (i : H) : i ∈ R ↔ i=a ∨ (i ≠ b ∧ vote R i) := by
    change i ∈ R ↔ i ∈ F R
    rw [show F R=R from F.map_lfp]
  have same {i : H} (ic : i ∈ C) {l : L} (lp : l ∈ P i) : l ∈ B ↔ i ∈ R := by
    constructor
    · rintro ⟨j,jc,jr,jp⟩
      by_contra h
      have ne : i ≠ j := fun ij => h (by simpa only [ij] using jr)
      exact Finset.disjoint_left.mp (dis i ic j jc ne) lp jp
    · exact fun ir => ⟨i,ic,ir,lp⟩
  have size (i : H) (ic : i ∈ C) : (Q i).card ≤ if i=a ∨ i=b then cap else 5 := by
    have x := Finset.card_sdiff_add_card_eq_card (owned i ic).1
    have y := (owned i ic).2
    change (Q i).card+_=_ at x; unfold quotaAt allowance at y; omega
  refine ⟨R,B,(fixed a).mpr (Or.inl rfl),(fun h => ?_),?_,?_⟩
  · rcases (fixed b).mp h with e|⟨ne,_⟩
    · exact ab e.symm
    · exact ne rfl
  · intro i ic ir
    have sub : (N i).filter (fun e => e ∉ B) ⊆ (Q i).filter (fun e => e ∉ B) := by
      intro e he; obtain ⟨en,eb⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨en,fun ep => eb ((same ic ep).mpr ir)⟩,eb⟩
    have l := Finset.card_le_card sub
    have limit := size i ic
    by_cases h : i=a ∨ i=b
    · rw [if_pos h] at limit ⊢
      have ans : ((N i).filter (fun e => e ∉ B)).card ≤ cap := l.trans ((Finset.card_filter_le _ _).trans limit)
      convert ans using 3 <;> apply Subsingleton.elim
    · rw [if_neg h] at limit ⊢
      have votes := (((fixed i).mp ir).resolve_left (fun e => h (Or.inl e))).2
      change 3 ≤ ((Q i).filter (fun e => e ∈ B)).card at votes
      have split := Finset.card_filter_add_card_filter_not (s := Q i) (p := fun e => e ∈ B)
      have ans : ((N i).filter (fun e => e ∉ B)).card ≤ 2 := by omega
      convert ans using 3 <;> apply Subsingleton.elim
  · intro i ic ir
    have sub : (N i).filter (fun e => e ∈ B) ⊆ (Q i).filter (fun e => e ∈ B) := by
      intro e he; obtain ⟨en,eb⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨en,fun ep => ir ((same ic ep).mp eb)⟩,eb⟩
    have l := Finset.card_le_card sub
    have limit := size i ic
    by_cases h : i=a ∨ i=b
    · rw [if_pos h] at limit ⊢
      have ans : ((N i).filter (fun e => e ∈ B)).card ≤ cap := l.trans ((Finset.card_filter_le _ _).trans limit)
      convert ans using 3 <;> apply Subsingleton.elim
    · rw [if_neg h]
      have no : ¬vote R i := fun v => ir ((fixed i).mpr (Or.inr ⟨fun e => h (Or.inr e),v⟩))
      change ¬3 ≤ ((Q i).filter (fun e => e ∈ B)).card at no
      have ans : ((N i).filter (fun e => e ∈ B)).card ≤ 2 := by omega
      convert ans using 3 <;> apply Subsingleton.elim

theorem color_reserved (C : Finset H) (N P : H → Finset L) (a b : H) (ha : a ∈ C)
    (hb : b ∈ C) (ab : a ≠ b) (owned : ∀ i ∈ C, P i ⊆ N i ∧ (P i).card=quota N a b i)
    (dis : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (P i) (P j)) : coloring C N := by
  obtain ⟨R,B,ar,br,yes,no⟩ := pinned_reserved C N P a b 2 ab owned dis
  exact ⟨R,B,⟨a,ha,ar⟩,⟨b,hb,br⟩,by simpa using yes,by simpa using no⟩

def sparse (S : Finset H) (N : H → Finset L) :=
  (∑ i ∈ S,(N i).card) < (S.biUnion N).card + 5*(S.card-1)

theorem sparse_hall (C : Finset H) (N : H → Finset L) (a b : H)
    (localBound : ∀ E ⊆ C, 2 ≤ E.card → sparse E N) (S : Finset H) (sc : S ⊆ C) :
    ∑ i ∈ S, quota N a b i ≤ (S.biUnion N).card := by
  classical
  let D := S.filter (fun i => 0 < quota N a b i)
  have ds : D ⊆ S := Finset.filter_subset _ _
  have eq : (∑ i ∈ D, quota N a b i) = ∑ i ∈ S, quota N a b i := by
    apply Finset.sum_subset ds
    intro i hi hn
    by_contra! hz; exact hn (Finset.mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero hz⟩)
  have sub : D.biUnion N ⊆ S.biUnion N := by
    intro l hl; obtain ⟨i,ih,li⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨i,ds ih,li⟩
  rw [← eq]
  apply le_trans _ (Finset.card_le_card sub)
  by_cases few : D.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with z|o
    · have emp := Finset.card_eq_zero.mp z
      rw [emp]; simp
    · obtain ⟨i,di⟩ := Finset.card_eq_one.mp o
      rw [di]; simp [quota,quotaAt,allowance]
  · have h := localBound D (ds.trans sc) (by omega)
    unfold sparse at h
    have e (i : H) (hi : i ∈ D) : quota N a b i + 5 =
        (N i).card + (if i=a ∨ i=b then 3 else 0 : ℕ) := by
      have p := (Finset.mem_filter.mp hi).2
      change 0 < quota N a b i at p
      by_cases pin : i=a ∨ i=b <;> simp [quota,quotaAt,allowance,pin] at p ⊢ <;> omega
    have sm := Finset.sum_congr (s₁ := D) rfl e
    have ds2 : D.filter (fun i => i=a ∨ i=b) ⊆ {a,b} := by
      intro i hi; simpa using (Finset.mem_filter.mp hi).2
    have bnd := (Finset.card_le_card ds2).trans (Finset.card_insert_le a {b})
    simp only [Finset.card_singleton] at bnd
    have extra : (∑ i ∈ D, (if i=a ∨ i=b then 3 else 0 : ℕ)) = (D.filter (fun i => i=a ∨ i=b)).card*3 := by
      simp [← Finset.sum_filter]
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sm
    rw [extra] at sm
    omega

theorem sparse_many (C : Finset H) (N : H → Finset L) (lt : sparse C N) : 2 ≤ C.card := by
  classical
  by_contra! small
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : C.card ≤ 1) with z|o
  · have e := Finset.card_eq_zero.mp z; simp [sparse,e] at lt
  · obtain ⟨i,e⟩ := Finset.card_eq_one.mp o; simp [sparse,e] at lt

theorem contract_color (C S : Finset H) (N : H → Finset L) (sc : S ⊆ C) (p : H) (ps : p ∈ S)
    (col : coloring (insert p (C \ S)) (fun i => if i=p then S.biUnion N else N i)) : coloring C N := by
  classical
  obtain ⟨R,B,red,blue,yes,no⟩ := col
  let m := fun i => if i ∈ S then p else i
  let R' := {i | m i ∈ R}
  have unchanged (i : H) (hi : i ∈ insert p (C \ S)) : m i=i ∧ i ∈ C := by
    rcases Finset.mem_insert.mp hi with rfl|h
    · simp [m,ps,sc ps]
    · obtain ⟨ic,is'⟩ := Finset.mem_sdiff.mp h
      simp [m,is',ic]
  have prop (i : H) (ic : i ∈ C) : m i ∈ insert p (C \ S) ∧
      N i ⊆ (if m i=p then S.biUnion N else N (m i)) := by
    by_cases is' : i ∈ S
    · simp only [m,is',if_true,Finset.mem_insert_self,true_and]
      exact fun l hl => Finset.mem_biUnion.mpr ⟨i,is',hl⟩
    · have ne : i ≠ p := fun eq => is' (by simpa only [eq] using ps)
      simp [m,is',ne,ic]
  obtain ⟨r,hr,rr⟩ := red; obtain ⟨b,hb,br⟩ := blue
  refine ⟨R',B,⟨r,(unchanged r hr).2,?_⟩,⟨b,(unchanged b hb).2,?_⟩,?_,?_⟩
  · change m r ∈ R; rwa [(unchanged r hr).1]
  · change m b ∉ R; rwa [(unchanged b hb).1]
  · intro i ic h
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (prop i ic).2)).trans (yes _ (prop i ic).1 h)
  · intro i ic h
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (prop i ic).2)).trans (no _ (prop i ic).1 h)

theorem abstract_cut (C : Finset H) (N : H → Finset L) (lt : sparse C N) : coloring C N := by
  classical
  suffices go : ∀ k, ∀ C : Finset H, C.card=k → ∀ N : H → Finset L, sparse C N → coloring C N from
    go _ C rfl N lt
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro C ck N under
    by_cases each : ∀ S ⊆ C, 2 ≤ S.card → sparse S N
    · have many := sparse_many C N under
      obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
      obtain ⟨P,hp,dis⟩ := reserve C N (quota N a b) (sparse_hall C N a b each)
      exact color_reserved C N P a b ha hb ab hp dis
    · push Not at each
      obtain ⟨S,sc,sm,dense⟩ := each
      obtain ⟨p,ps⟩ := Finset.card_pos.mp (by omega : 0<S.card)
      let C' := insert p (C \ S)
      let N' := fun i => if i=p then S.biUnion N else N i
      have nots : p ∉ C \ S := fun h => (Finset.mem_sdiff.mp h).2 ps
      have card : C'.card = (C \ S).card+1 := Finset.card_insert_of_notMem nots
      have split := Finset.card_sdiff_add_card_eq_card sc
      have less : C'.card < k := by omega
      have sums : (∑ i ∈ C \ S,(N i).card)+(∑ i ∈ S,(N i).card)=∑ i ∈ C,(N i).card :=
        Finset.sum_sdiff sc
      have lower : (∑ i ∈ C',(N' i).card) = (S.biUnion N).card+∑ i ∈ C \ S,(N i).card := by
        dsimp only [C']; rw [Finset.sum_insert nots]
        congr 1
        · simp [N']
        · apply Finset.sum_congr rfl; intro i hi
          have ne : i ≠ p := fun eq => (Finset.mem_sdiff.mp hi).2 (by simpa only [eq] using ps)
          simp [N',ne]
      have union : C'.biUnion N' = C.biUnion N := by
        ext l; constructor
        · intro hl; obtain ⟨i,ic,li⟩ := Finset.mem_biUnion.mp hl
          by_cases ip : i=p
          · have v : l ∈ S.biUnion N := by simpa [N',ip] using li
            obtain ⟨j,js,lj⟩ := Finset.mem_biUnion.mp v; exact Finset.mem_biUnion.mpr ⟨j,sc js,lj⟩
          · obtain ⟨ic,_⟩ := Finset.mem_sdiff.mp ((Finset.mem_insert.mp ic).resolve_left ip)
            exact Finset.mem_biUnion.mpr ⟨i,ic,by simpa [N',ip] using li⟩
        · intro hl; obtain ⟨i,ic,li⟩ := Finset.mem_biUnion.mp hl
          by_cases is' : i ∈ S
          · refine Finset.mem_biUnion.mpr ⟨p,Finset.mem_insert_self _ _,?_⟩
            simpa [N'] using (Finset.mem_biUnion.mpr ⟨i,is',li⟩ : l ∈ S.biUnion N)
          · have ip : i ≠ p := fun eq => is' (by simpa only [eq] using ps)
            exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ic,is'⟩),by simpa [N',ip] using li⟩
      have u : sparse C' N' := by
        unfold sparse at *
        rw [lower,union]; omega
      exact contract_color C S N sc p ps (ih _ less C' rfl N' u)
end ImmuneReserve2092
namespace ImmuneReserve2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem graph_cut (G : SimpleGraph V) (L : Finset V)
    (bip : G.IsBipartiteWith (L : Set V) ((Lᶜ : Finset V) : Set V))
    (cubic : ∀ u ∈ L, G.degree u=3)
    (col : coloring Lᶜ (fun i => G.neighborFinset i)) : graph_has_d_cut G 2 := by
  classical
  obtain ⟨R,B,⟨r,rh,rr⟩,⟨b,bh,br⟩,red,blue⟩ := col
  let N := fun i => G.neighborFinset i
  have sym {u v : V} (h : u ∈ N v) : v ∈ N u := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have low {u : V} (hu : u ∈ L) : N u ⊆ Lᶜ := fun _ h => bip.mem_of_mem_adj hu ((G.mem_neighborFinset _ _).mp h)
  have high {u : V} (hu : u ∈ Lᶜ) : N u ⊆ L := fun _ h => bip.mem_of_mem_adj' hu ((G.mem_neighborFinset _ _).mp h).symm
  let happy := fun u : V => (∀ i ∈ N u, i ∈ R) ∨ (u ∈ B ∧ ∃ i ∈ N u, i ∈ R)
  let S := Finset.univ.filter (fun u => if u ∈ L then happy u else u ∈ R)
  have lo {u : V} (hu : u ∈ L) : u ∈ S ↔ happy u := by simp [S,hu]
  have hi {u : V} (hu : u ∈ Lᶜ) : u ∈ S ↔ u ∈ R := by simp [S,Finset.mem_compl.mp hu]
  have circ {u : V} (hu : u ∈ L) : (N u).card=3 := (G.card_neighborFinset_eq_degree u).trans (cubic u hu)
  have bound {u : V} (hu : u ∈ L) (T : Finset V) {v : V} (vn : v ∈ N u) (no : v ∉ T) :
      (N u ∩ T).card ≤ 2 := by
    have strict : N u ∩ T ⊂ N u := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left,fun eq => no (Finset.mem_inter.mp (eq.symm ▸ vn : v ∈ N u ∩ T)).2⟩
    have lt := Finset.card_lt_card strict; have c := circ hu; omega
  refine ⟨S,⟨r,(hi rh).mpr rr⟩,⟨b,Finset.mem_compl.mpr (fun h => br ((hi bh).mp h))⟩,?_,?_⟩
  · intro u us
    by_cases ul : u ∈ L
    · have good := (lo ul).mp us
      have hit : ∃ v ∈ N u, v ∈ R := by
        rcases good with all|⟨_,w⟩
        · obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [circ ul]; decide : 0 < (N u).card)
          exact ⟨v,hv,all v hv⟩
        · exact w
      obtain ⟨v,vn,vr⟩ := hit
      have vs := (hi (low ul vn)).mpr vr
      have eq : N u \ S = N u ∩ Sᶜ := by ext x; simp
      rw [show G.neighborFinset u=N u from rfl,eq]
      exact bound ul Sᶜ vn (fun h => (Finset.mem_compl.mp h) vs)
    · have uh := Finset.mem_compl.mpr ul
      have ur := (hi uh).mp us
      apply le_trans _ (red u uh ur)
      apply Finset.card_le_card; intro v hv
      obtain ⟨vn,vs⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_filter.mpr ⟨vn,fun vb => vs ((lo (high uh vn)).mpr (Or.inr ⟨vb,u,sym vn,ur⟩))⟩
  · intro u usc
    have us := Finset.mem_compl.mp usc
    by_cases ul : u ∈ L
    · have fail : ¬ ∀ i ∈ N u, i ∈ R := fun h => us ((lo ul).mpr (Or.inl h))
      push Not at fail
      obtain ⟨v,vn,vr⟩ := fail
      exact bound ul S vn (fun h => vr ((hi (low ul vn)).mp h))
    · have uh := Finset.mem_compl.mpr ul
      have ur : u ∉ R := fun h => us ((hi uh).mpr h)
      apply le_trans _ (blue u uh ur)
      apply Finset.card_le_card; intro v hv
      obtain ⟨vn,vs⟩ := Finset.mem_inter.mp hv
      rcases (lo (high uh vn)).mp vs with all|⟨vb,_⟩
      · exact False.elim (ur (all u (sym vn)))
      · exact Finset.mem_filter.mpr ⟨vn,vb⟩

theorem partition_necessary (G : SimpleGraph V) (L : Finset V)
    (bip : G.IsBipartiteWith (L : Set V) ((Lᶜ : Finset V) : Set V))
    (deg : ∀ u ∈ L, G.degree u=3) (imm : graph_is_d_immune G 2) (f : V → V) :
    (Lᶜ.biUnion (fun i => G.neighborFinset i)).card + 5*((Lᶜ.image f).card-1) ≤
      ∑ j ∈ Lᶜ.image f, ((Lᶜ.filter (fun i => f i=j)).biUnion (fun i => G.neighborFinset i)).card := by
  classical
  let H := Lᶜ
  let U := fun j => (H.filter (fun i => f i=j)).biUnion (fun i => G.neighborFinset i)
  have sub {i : V} (ih : i ∈ H) : G.neighborFinset i ⊆ U (f i) := by
    intro l hl; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨ih,rfl⟩,hl⟩
  have eq : (H.image f).biUnion U = H.biUnion (fun i => G.neighborFinset i) := by
    ext l; constructor
    · intro hl; obtain ⟨j,_,jl⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨i,ih,il⟩ := Finset.mem_biUnion.mp jl
      exact Finset.mem_biUnion.mpr ⟨i,(Finset.mem_filter.mp ih).1,il⟩
    · intro hl; obtain ⟨i,ih,il⟩ := Finset.mem_biUnion.mp hl
      exact Finset.mem_biUnion.mpr ⟨f i,Finset.mem_image_of_mem f ih,sub ih il⟩
  by_contra! bad
  have lt : sparse (H.image f) U := by unfold sparse; rw [eq]; exact bad
  obtain ⟨R,B,⟨r,hr,rr⟩,⟨b,hb,br⟩,yes,no⟩ := abstract_cut (H.image f) U lt
  obtain ⟨i,ih,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨j,jh,rfl⟩ := Finset.mem_image.mp hb
  apply imm; apply graph_cut G L bip deg
  refine ⟨f ⁻¹' R,B,⟨i,ih,rr⟩,⟨j,jh,br⟩,?_,?_⟩
  · intro u uh ur
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (sub uh))).trans
      (yes (f u) (Finset.mem_image_of_mem f uh) ur)
  · intro u uh ur
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (sub uh))).trans
      (no (f u) (Finset.mem_image_of_mem f uh) ur)
end ImmuneReserve2092
end

open scoped Classical in
/-- The conjectured sharp density bound holds for bipartite graphs with a cubic side. -/
theorem two_immune_bipartite_cubic_side_sharp_edge_bound
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (bip : G.IsBipartiteWith (P : Set V) ((Pᶜ : Finset V) : Set V))
    (cubic : ∀ u ∈ P, G.degree u=3) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  have ml := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges bip
  have mh := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bip
  rw [Finset.sum_congr rfl cubic] at ml
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at ml
  have counts := Finset.card_add_card_compl P
  have all : Pᶜ.biUnion (fun i => G.neighborFinset i) = P := by
    ext l; constructor
    · intro hl; obtain ⟨i,ih,li⟩ := Finset.mem_biUnion.mp hl
      exact bip.mem_of_mem_adj' ih ((G.mem_neighborFinset _ _).mp li).symm
    · intro lp
      have e : (G.neighborFinset l).card=3 := (G.card_neighborFinset_eq_degree l).trans (cubic l lp)
      obtain ⟨i,il⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset l).card)
      have adj := (G.mem_neighborFinset _ _).mp il
      exact Finset.mem_biUnion.mpr ⟨i,bip.mem_of_mem_adj lp adj,(G.mem_neighborFinset _ _).mpr adj.symm⟩
  have q := ImmuneReserve2092.partition_necessary G P bip cubic imm id
  simp only [Finset.image_id,all] at q
  have row (i : V) (ih : i ∈ Pᶜ) :
      ((Pᶜ.filter (fun x => id x=i)).biUnion (fun i => G.neighborFinset i)).card = G.degree i := by
    have single : Pᶜ.filter (fun x => id x=i) = {i} := by
      ext x; simp only [Finset.mem_filter,Finset.mem_singleton,id_eq]
      exact ⟨And.right,fun e => ⟨by simpa only [e] using ih,e⟩⟩
    rw [single,Finset.singleton_biUnion,G.card_neighborFinset_eq_degree]
  rw [Finset.sum_congr rfl row,mh] at q
  by_contra! fail
  omega
