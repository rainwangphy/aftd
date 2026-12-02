import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.TwoImmuneBipartiteCubicSideSharpEdgeBound
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.C

/-!
# two_immune_sharp_edge_bound_at_most_one_edge_between_noncubic_vertices

Topic: graphs   Node: 4f0285f9463e

Provenance: original. Related work: Original extension of the cubic-side incidence argument for arXiv:2611.26556 Question 1, permitting a direct edge between centers.

A finite simple 2-immune graph on at least five vertices satisfies 7|E| ≥ 15(|V|−1) if at most one edge joins two vertices whose degrees differ from three.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneOne2092
open ImmuneReserve2092
variable {H L : Type*} [DecidableEq H] [DecidableEq L]
def penalty (R : Set H) (a b i : H) : ℕ := if (i=a ∨ i=b) ∧ ¬(a ∈ R ↔ b ∈ R) then 1 else 0
def live (S : Finset H) (a b : H) : ℕ := if a ≠ b ∧ a ∈ S ∧ b ∈ S then 2 else 0
def budget (S : Finset H) (N : H → Finset L) (a b : H) :=
  (∑ i ∈ S, (N i).card) + live S a b < (S.biUnion N).card + 5*(S.card-1)
def errors (N : H → Finset L) (R : Set H) (B : Set L) (i : H) :=
  ((N i).filter (fun l => ¬(l ∈ B ↔ i ∈ R))).card
def feasible (C : Finset H) (N : H → Finset L) (a b : H) : Prop :=
  ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧
    ∀ i ∈ C, errors N R B i + penalty R a b i ≤ 2

theorem equal (C : Finset H) (N : H → Finset L) (a : H) (col : coloring C N) : feasible C N a a := by
  classical
  obtain ⟨R,B,r,b,h1,h2⟩ := col
  refine ⟨R,B,r,b,?_⟩
  intro i ic
  by_cases ir : i ∈ R
  · simpa [errors,penalty,ir] using h1 i ic ir
  · simpa [errors,penalty,ir] using h2 i ic ir

theorem hall (C : Finset H) (N : H → Finset L) (a b : H) (ab : a ≠ b)
    (loc : ∀ S ⊆ C, 2 ≤ S.card → budget S N a b) (S : Finset H) (sc : S ⊆ C) :
    ∑ i ∈ S, quotaAt N a b 1 i ≤ (S.biUnion N).card := by
  classical
  let q := quotaAt N a b 1
  let D := S.filter (fun i => 0 < q i)
  have ds : D ⊆ S := Finset.filter_subset _ _
  have eq : (∑ i ∈ D,q i) = ∑ i ∈ S,q i := by
    apply Finset.sum_subset ds; intro i hi hn
    by_contra! e; exact hn (Finset.mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero e⟩)
  change ∑ i ∈ S,q i ≤ _
  rw [← eq]
  have sub : D.biUnion N ⊆ S.biUnion N := by
    intro l hl; obtain ⟨i,j,k⟩ := Finset.mem_biUnion.mp hl; exact Finset.mem_biUnion.mpr ⟨i,ds j,k⟩
  apply le_trans _ (Finset.card_le_card sub)
  by_cases few : D.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with z|o
    · have e := Finset.card_eq_zero.mp z; simp [e]
    · obtain ⟨i,e⟩ := Finset.card_eq_one.mp o; simp [e,q,quotaAt,allowance]
  · have less := loc D (ds.trans sc) (by omega)
    unfold budget at less
    have e (i : H) (hi : i ∈ D) : q i + 5 = (N i).card + (if i=a ∨ i=b then 4 else 0 : ℕ) := by
      have pos := (Finset.mem_filter.mp hi).2
      change 0 < q i at pos
      by_cases pin : i=a ∨ i=b <;> simp [q,quotaAt,allowance,pin] at pos ⊢ <;> omega
    have sm := Finset.sum_congr (s₁ := D) rfl e
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sm
    let X := D.filter (fun i => i=a ∨ i=b)
    have extra : (∑ i ∈ D,(if i=a ∨ i=b then 4 else 0 : ℕ)) = X.card*4 := by simp [X,← Finset.sum_filter]
    rw [extra] at sm
    have sub2 : X ⊆ {a,b} := fun i hi => by simpa using (Finset.mem_filter.mp hi).2
    have two := (Finset.card_le_card sub2).trans (Finset.card_insert_le a {b})
    simp only [Finset.card_singleton] at two
    by_cases both : a ∈ D ∧ b ∈ D
    · have val : live D a b = 2 := by simp [live,ab,both.1,both.2]
      omega
    · have one : X.card ≤ 1 := by
        apply Finset.card_le_one.mpr; intro i hi j hj
        obtain ⟨id,ie⟩ := Finset.mem_filter.mp hi; obtain ⟨jd,je⟩ := Finset.mem_filter.mp hj
        rcases ie with rfl|rfl <;> rcases je with rfl|rfl <;> tauto
      omega

theorem local_feasible (C : Finset H) (N : H → Finset L) (a b : H) (ac : a ∈ C) (bc : b ∈ C)
    (ab : a ≠ b) (loc : ∀ S ⊆ C, 2 ≤ S.card → budget S N a b) : feasible C N a b := by
  obtain ⟨P,own,dis⟩ := reserve C N (quotaAt N a b 1) (hall C N a b ab loc)
  obtain ⟨R,B,ar,br,yes,no⟩ := pinned_reserved C N P a b 1 ab own dis
  refine ⟨R,B,⟨a,ac,ar⟩,⟨b,bc,br⟩,?_⟩
  intro i ic
  by_cases ir : i ∈ R
  · have h := yes i ic ir
    by_cases ep : i=a ∨ i=b <;> simp [errors,penalty,ir,ar,br,ep] at h ⊢ <;> omega
  · have h := no i ic ir
    by_cases ep : i=a ∨ i=b <;> simp [errors,penalty,ir,ar,br,ep] at h ⊢ <;> omega

def imageLabel (S : Finset H) (p i : H) := if i ∈ S then p else i

theorem lift (C S : Finset H) (N : H → Finset L) (sc : S ⊆ C) (p : H) (ps : p ∈ S)
    (a b : H) (col : feasible (insert p (C \ S)) (fun i => if i=p then S.biUnion N else N i)
      (imageLabel S p a) (imageLabel S p b)) : feasible C N a b := by
  classical
  obtain ⟨R,B,red,blue,bound⟩ := col
  let m := imageLabel S p
  let R' := {i | m i ∈ R}
  have unchanged (i : H) (hi : i ∈ insert p (C \ S)) : m i=i ∧ i ∈ C := by
    rcases Finset.mem_insert.mp hi with rfl|h
    · simp [m,imageLabel,ps,sc ps]
    · obtain ⟨ic,is'⟩ := Finset.mem_sdiff.mp h; simp [m,imageLabel,is',ic]
  have prop (i : H) (ic : i ∈ C) : m i ∈ insert p (C \ S) ∧
      N i ⊆ (if m i=p then S.biUnion N else N (m i)) := by
    by_cases h : i ∈ S
    · simp only [m,imageLabel,h,if_true,Finset.mem_insert_self,true_and]
      exact fun l hl => Finset.mem_biUnion.mpr ⟨i,h,hl⟩
    · have ne : i ≠ p := fun eq => h (by simpa only [eq] using ps)
      simp [m,imageLabel,h,ne,ic]
  obtain ⟨r,hr,rr⟩ := red; obtain ⟨d,hd,dr⟩ := blue
  refine ⟨R',B,⟨r,(unchanged r hr).2,?_⟩,⟨d,(unchanged d hd).2,?_⟩,?_⟩
  · change m r ∈ R; rwa [(unchanged r hr).1]
  · change m d ∉ R; rwa [(unchanged d hd).1]
  · intro i ic
    have l := bound (m i) (prop i ic).1
    have e : errors N R' B i ≤ errors (fun j => if j=p then S.biUnion N else N j) R B (m i) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (prop i ic).2)
    have pay : penalty R' a b i ≤ penalty R (m a) (m b) (m i) := by
      unfold penalty
      split_ifs with e h h
      all_goals try decide
      exfalso; apply h
      refine ⟨e.1.imp (congrArg m) (congrArg m),e.2⟩
    exact (Nat.add_le_add e pay).trans l

theorem single_cut (C : Finset H) (N : H → Finset L) (a b : H) (ac : a ∈ C) (bc : b ∈ C)
    (under : budget C N a b) : feasible C N a b := by
  classical
  suffices go : ∀ k, ∀ C : Finset H, C.card=k → ∀ (N : H → Finset L) (a b : H),
      a ∈ C → b ∈ C → budget C N a b → feasible C N a b from go _ C rfl N a b ac bc under
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro C ck N a b ac bc under
    by_cases ab : a=b
    · subst b
      apply equal C N a
      apply abstract_cut
      simpa [sparse,budget,live] using under
    have cost : live C a b=2 := by simp [live,ab,ac,bc]
    by_cases each : ∀ S ⊆ C, 2 ≤ S.card → budget S N a b
    · exact local_feasible C N a b ac bc ab each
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
      let m := imageLabel S p
      have keep (i : H) (ic : i ∈ C) : m i ∈ C' := by
        by_cases ins : i ∈ S <;> simp [m,imageLabel,ins,C',ic]
      have conservation : live C' (m a) (m b) + live S a b = 2 := by
        by_cases aa : a ∈ S <;> by_cases bb : b ∈ S
        · simp [m,imageLabel,live,aa,bb,ab]
        · have pb : p ≠ b := fun h => bb (by simpa only [h] using ps)
          have ne : m a ≠ m b := by simpa [m,imageLabel,aa,bb] using pb
          simp [live,ne,keep a ac,keep b bc,aa,bb,ab]
        · have ap : a ≠ p := fun h => aa (by simpa only [h] using ps)
          have ne : m a ≠ m b := by simpa [m,imageLabel,aa,bb] using ap
          simp [live,ne,keep a ac,keep b bc,aa,bb,ab]
        · have ne : m a ≠ m b := by simpa [m,imageLabel,aa,bb] using ab
          simp [live,ne,keep a ac,keep b bc,aa,bb,ab]
      have u : budget C' N' (m a) (m b) := by
        unfold budget at *
        rw [lower,union]; omega
      exact lift C S N sc p ps a b (ih _ less C' rfl N' (m a) (m b) (keep a ac) (keep b bc) u)
end ImmuneOne2092

namespace ImmuneOne2092
open ImmuneMixed2092
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
set_option maxHeartbeats 1000000 in
theorem graphwise (G : SimpleGraph V) (P : Finset V) (low : ∀ i ∈ P, G.neighborFinset i ⊆ Pᶜ)
    (cub : ∀ i ∈ P, G.degree i=3) (imm : graph_is_d_immune G 2)
    (hn : 5 ≤ Fintype.card V) (a b : V) (ab : a ≠ b) (ah : a ∈ Pᶜ) (bh : b ∈ Pᶜ)
    (only : (G.between (Pᶜ : Finset V) (Pᶜ : Finset V)).edgeFinset = {s(a,b)}) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  let H := Pᶜ
  let T := G.between (P : Set V) (H : Set V)
  let K := G.between (H : Set V) (H : Set V)
  have ih {i : V} : i ∈ H ↔ i ∉ P := Finset.mem_compl
  have bip : T.IsBipartiteWith (P : Set V) (H : Set V) := by
    apply G.between_isBipartiteWith; exact Set.disjoint_left.mpr (fun _ h t => (ih.mp t) h)
  change K.edgeFinset={s(a,b)} at only
  have km : K.edgeFinset.card=1 := by rw [only]; simp
  have m := (ImmuneMixed2092.direct_count G P low cub imm).2
  change 3*P.card+K.edgeFinset.card=G.edgeFinset.card at m
  have di (i : V) (ip : i ∈ P) : T.degree i=3 := by
    have eq : T.neighborFinset i = G.neighborFinset i := by
      ext j; simp only [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.1,fun h => ⟨h,Or.inl ⟨ip,low i ip ((G.mem_neighborFinset _ _).mpr h)⟩⟩⟩
    rw [← T.card_neighborFinset_eq_degree,eq,G.card_neighborFinset_eq_degree,cub i ip]
  have ml := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges bip
  have mh := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bip
  rw [Finset.sum_congr rfl di] at ml; simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at ml
  have union : H.biUnion (fun i => T.neighborFinset i)=P := by
    ext l; constructor
    · intro hl; obtain ⟨i,iH,il⟩ := Finset.mem_biUnion.mp hl; exact bip.mem_of_mem_adj' iH ((T.mem_neighborFinset _ _).mp il).symm
    · intro lp
      have c := (T.card_neighborFinset_eq_degree l).trans (di l lp)
      obtain ⟨i,li⟩ := Finset.card_pos.mp (by omega : 0<(T.neighborFinset l).card)
      have h := (T.mem_neighborFinset _ _).mp li; exact Finset.mem_biUnion.mpr ⟨i,bip.mem_of_mem_adj lp h,(T.mem_neighborFinset _ _).mpr h.symm⟩
  have sizes := Finset.card_add_card_compl P
  by_contra! bad
  have u : budget H (fun i => T.neighborFinset i) a b := by
    unfold budget; simp_rw [SimpleGraph.card_neighborFinset_eq_degree]; rw [mh,union]
    have dc : live H a b=2 := by simp [live,ab,ah,bh,H]
    rw [dc]; change _ < P.card+5*(Pᶜ.card-1); omega
  obtain ⟨R,B,⟨r,rh,rr⟩,⟨z,zh,zr⟩,cap⟩ := single_cut H _ a b ah bh u
  let S : Set V := {i | if i ∈ P then i ∈ B else i ∈ R}
  have hh {i : V} (h : i ∈ H) : i ∈ S ↔ i ∈ R := by simp [S,ih.mp h]
  apply imm; apply repaired_cut G P low (fun i ip => (cub i ip).le) S
  · exact ⟨r,rh,(hh rh).mpr rr⟩
  · exact ⟨z,zh,fun zs => zr ((hh zh).mp zs)⟩
  · intro i iH
    let X := (G.neighborFinset i).filter (fun j => j ∈ H ∧ ¬(j ∈ R ↔ i ∈ R))
    let Y := (T.neighborFinset i).filter (fun l => ¬(l ∈ B ↔ i ∈ R))
    have pair {j : V} (jX : j ∈ X) : (i=a ∧ j=b ∨ i=b ∧ j=a) ∧ ¬(j ∈ R ↔ i ∈ R) := by
      obtain ⟨jn,jh,ne⟩ := Finset.mem_filter.mp jX
      have adj : K.Adj i j := ⟨(G.mem_neighborFinset _ _).mp jn,Or.inl ⟨iH,jh⟩⟩
      have mem : s(i,j) ∈ K.edgeFinset := by simpa using adj
      rw [only,Finset.mem_singleton] at mem
      refine ⟨?_,ne⟩
      simpa only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] using mem
    have xle : X.card ≤ penalty R a b i := by
      by_cases xp : X.Nonempty
      · obtain ⟨j,jX⟩ := xp
        have h := pair jX
        have used : (i=a ∨ i=b) ∧ ¬(a ∈ R ↔ b ∈ R) := by
          rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
        simp only [penalty,used,if_true]
        apply Finset.card_le_one.mpr; intro v hv w hw
        rcases (pair hv).1 with h1|h1 <;> rcases (pair hw).1 with h2|h2 <;> grind
      · simp [Finset.not_nonempty_iff_eq_empty.mp xp]
    have sub : opp (G.neighborFinset i) S i ⊆ Y ∪ X := by
      intro j hj; obtain ⟨jn,os⟩ := (mem_opp _ S i j).mp hj
      by_cases jp : j ∈ P
      · apply Finset.mem_union_left; apply Finset.mem_filter.mpr
        refine ⟨(T.mem_neighborFinset _ _).mpr ⟨(G.mem_neighborFinset _ _).mp jn,Or.inr ⟨iH,jp⟩⟩,?_⟩
        exact fun e => os ((show j ∈ S ↔ j ∈ B by simp [S,jp]).trans (e.trans (hh iH).symm))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨jn,ih.mpr jp,fun e => os ((hh (ih.mpr jp)).trans (e.trans (hh iH).symm))⟩)
    have t := (Finset.card_le_card sub).trans (Finset.card_union_le Y X)
    have h := cap i iH
    change Y.card+penalty R a b i ≤ 2 at h
    omega
end ImmuneOne2092
end

open scoped Classical in
/-- The sharp edge bound extends to one ordinary edge among the noncubic centers. -/
theorem two_immune_sharp_edge_bound_at_most_one_edge_between_noncubic_vertices
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (few : (G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3}).edgeFinset.card ≤ 1) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  let P := Finset.univ.filter (fun i : V => G.degree i=3)
  let K := G.between (Pᶜ : Finset V) (Pᶜ : Finset V)
  letI : DecidableRel K.Adj := fun x y => Classical.propDecidable (K.Adj x y)
  have eq : (↑(Pᶜ : Finset V) : Set V) = {i | G.degree i ≠ 3} := by ext i; simp [P]
  have small : K.edgeFinset.card ≤ 1 := by
    have eqg : K = G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3} := by
      dsimp only [K]; rw [eq]
    have edges : K.edgeFinset = (G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3}).edgeFinset := by
      ext e; simp only [SimpleGraph.mem_edgeFinset]; rw [eqg]
    rw [edges]; exact few
  have cub (i : V) (ip : i ∈ P) := (Finset.mem_filter.mp ip).2
  have low (i : V) (ip : i ∈ P) : G.neighborFinset i ⊆ Pᶜ := by
    intro j jn; apply Finset.mem_compl.mpr; intro jp
    have h := two_immune_edge_high_degree_endpoint G imm ((G.mem_neighborFinset _ _).mp jn)
    have x := cub i ip; have y := cub j jp; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with zero|one
  · obtain ⟨b,c⟩ := ImmuneMixed2092.direct_count G P low cub imm
    change 5*(Pᶜ.card-1) ≤ 2*P.card+3*K.edgeFinset.card at b
    change 3*P.card+K.edgeFinset.card=G.edgeFinset.card at c
    have sizes := Finset.card_add_card_compl P
    by_cases h : Pᶜ.card=0
    · obtain ⟨i,ip⟩ := Finset.card_pos.mp (by omega : 0<P.card)
      have cc := (G.card_neighborFinset_eq_degree i).trans (cub i ip)
      have ll := Finset.card_le_card (low i ip); omega
    · omega
  · obtain ⟨e,only⟩ := Finset.card_eq_one.mp one
    have mem : e ∈ K.edgeFinset := by rw [only]; exact Finset.mem_singleton_self _
    induction e using Sym2.inductionOn with
    | _ a b =>
      have adj : K.Adj a b := by simpa using mem
      obtain ⟨ah,bh⟩ := adj.2.elim id id
      exact ImmuneOne2092.graphwise G P low cub imm hn a b adj.ne ah bh only
