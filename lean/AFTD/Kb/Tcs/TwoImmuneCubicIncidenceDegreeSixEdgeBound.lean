import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneCubicIncidenceLargeSideSixRegular
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_immune_cubic_incidence_degree_six_edge_bound

Topic: graphs   Node: 80b013cbe87b

Provenance: helper lemma. OP-2092, Question 1 of https://arxiv.org/html/2611.26556v1; campaign IN-1384.

Every finite 2-immune bipartite graph on at least five vertices having all vertices of one part cubic and all vertices of the other of degree at most six satisfies 7|E| ≥ 15(|V|−1).
-/

open Finset
open scoped Classical
namespace ImmuneQuartet2092
variable {V : Type*} [DecidableEq V]
theorem third {S : Finset V} (sc : S.card = 3) (a b : V) :
    ∃ z ∈ S, z ≠ a ∧ z ≠ b := by
  have bad : ¬ S ⊆ {a,b} := by
    intro sub; have l := Finset.card_le_card sub; have := Finset.card_insert_le a ({b}:Finset V)
    simp only [Finset.card_singleton] at *; omega
  obtain ⟨z,zs,h⟩ := Finset.not_subset.mp bad
  exact ⟨z,zs,by simpa using h⟩

theorem neigh_eq {S : Finset V} (sc : S.card = 3) {a b c : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : S = {a,b,c} := by
  exact Eq.symm (Finset.eq_of_subset_of_card_le (show ({a,b,c}:Finset V) ⊆ S from Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)))
    (by simp [sc,ab,ac,bc]))

theorem closed {H : Finset V} (S : V → Finset V)
    (within : ∀ u ∈ H, S u ⊆ H) (loop : ∀ u ∈ H, u ∉ S u)
    (sym : ∀ u ∈ H, ∀ v ∈ H, v ∈ S u ↔ u ∈ S v) (deg : ∀ v ∈ H, (S v).card = 3)
    (wedge : ∀ v ∈ H, ∀ a ∈ S v, ∀ b ∈ S v, ∀ c ∈ S v, a ≠ b → a ≠ c → b ≠ c →
      b ∈ S a ∨ c ∈ S a)
    {v : V} (vh : v ∈ H) : ∀ x ∈ insert v (S v), S x ⊆ insert v (S v) := by
  classical
  have clique {x y : V} (xs : x ∈ S v) (ys : y ∈ S v) (xy : x ≠ y) : y ∈ S x := by
    by_contra miss
    obtain ⟨z,zs,zx,zy⟩ := third (deg v vh) x y
    have xh := within v vh xs
    have yh := within v vh ys
    have zh := within v vh zs
    have vx := (sym v vh x xh).mp xs
    have vy := (sym v vh y yh).mp ys
    have vz := (sym v vh z zh).mp zs
    have zxs := (wedge v vh x xs y ys z zs xy zx.symm zy.symm).resolve_left miss
    have zys := (wedge v vh y ys x xs z zs xy.symm zy.symm zx.symm).resolve_left (fun h => miss ((sym y yh x xh).mp h))
    have xzs := (sym x xh z zh).mp zxs
    have yzs := (sym y yh z zh).mp zys
    have xv : x ≠ v := fun h => loop v vh (h ▸ xs)
    have yv : y ≠ v := fun h => loop v vh (h ▸ ys)
    have zv : z ≠ v := fun h => loop v vh (h ▸ zs)
    have nv := neigh_eq (deg v vh) xs ys zs xy zx.symm zy.symm
    have nz := neigh_eq (deg z zh) vz xzs yzs xv.symm yv.symm xy
    obtain ⟨t,tx,tv,tz⟩ := third (deg x xh) v z
    have th := within x xh tx
    have tnx : t ≠ x := fun h => loop x xh (h ▸ tx)
    have tny : t ≠ y := fun h => miss (h ▸ tx)
    have tnv : t ∉ S v := by simp [nv,tnx,tny,tz]
    have tnz : t ∉ S z := by simp [nz,tv,tnx,tny]
    rcases wedge x xh t tx v vx z zxs tv tz zv.symm with vt|zt
    · exact tnv ((sym t th v vh).mp vt)
    · exact tnz ((sym t th z zh).mp zt)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|xs
  · exact Finset.subset_insert _ _
  · have xh := within v vh xs
    let K := insert v (S v)
    have xv : x ≠ v := fun h => loop v vh (h ▸ xs)
    have sub : K.erase x ⊆ S x := by
      intro y hy
      obtain ⟨yx,yk⟩ := Finset.mem_erase.mp hy
      rcases Finset.mem_insert.mp yk with eq|ys
      · subst y; exact (sym v vh x xh).mp xs
      · exact clique xs ys yx.symm
    have kc : K.card = 4 := by simp [K,loop v vh,deg v vh]
    have eq : K.erase x = S x := Finset.eq_of_subset_of_card_le sub (by
      rw [deg x xh,Finset.card_erase_of_mem (Finset.mem_insert_of_mem xs : x ∈ K),kc])
    exact eq ▸ Finset.erase_subset x K
end ImmuneQuartet2092

open Finset
open scoped Classical
noncomputable section
namespace ImmuneIncidence2092.Frame
variable {V : Type*} [Fintype V] [DecidableEq V] (p : Frame V)
abbrev strong (v : V) := (p.H.erase v).filter (fun w => 3 ≤ p.code v w)
theorem strong_spec {u v : V} : v ∈ p.strong u ↔ v ≠ u ∧ v ∈ p.H ∧ 3 ≤ p.code u v := by
  simp only [strong,Finset.mem_filter,Finset.mem_erase,and_assoc]
theorem code_sym (u v : V) : p.code u v = p.code v u := by unfold code common; rw [Finset.inter_comm]
theorem strong_sym {u v : V} (uh : u ∈ p.H) (vh : v ∈ p.H) : v ∈ p.strong u ↔ u ∈ p.strong v := by
  rw [p.strong_spec,p.strong_spec,p.code_sym]; grind
theorem hot {v : V} : p.strong v ⊆ p.H.erase v := Finset.filter_subset _ _
theorem local_link (many : 4 ≤ p.H.card) {v : V} (vh : v ∈ p.H) :
    (p.strong v).card = 3 ∧ 11 ≤ ∑ w ∈ p.strong v, p.code v w ∧
      ∀ a ∈ p.strong v, ∀ b ∈ p.strong v, a ≠ b → 0 < p.code a b := by
  classical
  have degree := (p.G.card_neighborFinset_eq_degree v).trans (p.high6 many vh)
  have mass := p.common_mass vh
  rw [degree] at mass
  have bounds (i : V) (h : i ∈ p.strong v) : p.code v i ≤ 4 :=
    p.no_five_common many vh (p.strong_spec.mp h).2.1 (p.strong_spec.mp h).1.symm
  have hsum : (∑ w ∈ p.strong v, p.code v w) ≤ 12 :=
    (Finset.sum_le_sum_of_subset (f := p.code v) p.hot).trans (by omega)
  have covered (D : Finset V) (ds : D ⊆ p.N v) (dc : D.card = 2) :
      ∃ i ∈ p.strong v, 3 ≤ (p.common v i \ D).card := by
    let B := p.N v \ D
    have bc : B.card = 4 := by rw [Finset.card_sdiff_of_subset ds,degree,dc]
    have bn : B ⊆ p.N v := Finset.sdiff_subset
    have witness : ∃ i ∈ p.H, i ≠ v ∧ 3 ≤ (p.N i ∩ B).card := by
      by_contra! fail
      apply p.no_shore (C := {v}) (B := B) (Finset.singleton_subset_iff.mpr vh) (bn.trans (p.highAdj vh))
        (Finset.singleton_nonempty v) (by simp; omega)
      · intro u hu; have eq := Finset.mem_singleton.mp hu; subst u
        rw [Finset.card_sdiff_of_subset bn,degree,bc]
      · intro u uh uv; have ne : u ≠ v := by simpa using uv
        have := fail u uh ne; omega
      · intro j jb
        exact ⟨v,Finset.mem_inter.mpr ⟨(p.sym j v).mp (bn jb),by simp⟩⟩
      · exact p.small_full (by simp)
    obtain ⟨i,ih,iv,large⟩ := witness
    have eq : p.N i ∩ B = p.common v i \ D := by ext j; simp [common,B]; tauto
    rw [eq] at large
    exact ⟨i,p.strong_spec.mpr ⟨iv,ih,large.trans (Finset.card_le_card Finset.sdiff_subset)⟩,large⟩
  obtain ⟨sc,sm,joint⟩ := ImmuneCover2092.six_cover (p.N v) (p.strong v) (p.common v) degree
    (fun _ _ => Finset.inter_subset_left) (fun _ h => (p.strong_spec.mp h).2.2) bounds hsum covered
  refine ⟨sc,sm,?_⟩
  intro a ha b hb ab
  obtain ⟨j,hj⟩ := joint a ha b hb ab
  obtain ⟨aj,bj⟩ := Finset.mem_inter.mp hj
  exact Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp aj).2,(Finset.mem_inter.mp bj).2⟩⟩

theorem one_weak (many : 4 ≤ p.H.card) {v : V} (vh : v ∈ p.H) {a b : V}
    (ah : a ∈ p.H) (bh : b ∈ p.H) (av : a ≠ v) (bv : b ≠ v)
    (aw : a ∉ p.strong v) (bw : b ∉ p.strong v) (ap : 0 < p.code v a) (bp : 0 < p.code v b) :
    a = b := by
  classical
  by_contra ne
  let R := p.H.erase v \ p.strong v
  have sub : ({a,b}:Finset V) ⊆ R := by
    have ar : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨av,ah⟩,aw⟩
    have br : b ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨bv,bh⟩,bw⟩
    exact Finset.insert_subset ar (Finset.singleton_subset_iff.mpr br)
  have l := Finset.sum_le_sum_of_subset (f := p.code v) sub
  simp [ne] at l
  have e := Finset.sum_sdiff (f := p.code v) (p.hot (v := v))
  have m := p.common_mass vh
  have d : (p.N v).card = 6 := (p.G.card_neighborFinset_eq_degree v).trans (p.high6 many vh)
  have sm := (p.local_link many vh).2.1
  change (∑ u ∈ R, p.code v u) + _ = _ at e
  omega
end ImmuneIncidence2092.Frame
end

open Finset
open scoped Classical
noncomputable section
namespace ImmuneIncidence2092.Frame
variable {V : Type*} [Fintype V] [DecidableEq V] (p : Frame V)

theorem at_most_four (many : 4 ≤ p.H.card) : p.H.card ≤ 4 := by
  classical
  by_contra! large
  have lnk (v : V) (vh : v ∈ p.H) := p.local_link many vh
  have within (u : V) (_ : u ∈ p.H) : p.strong u ⊆ p.H := fun _ h => (p.strong_spec.mp h).2.1
  have loop (u : V) (_ : u ∈ p.H) : u ∉ p.strong u := fun h => (p.strong_spec.mp h).1 rfl
  have wedge (v : V) (vh : v ∈ p.H) (a : V) (av : a ∈ p.strong v) (b : V) (bv : b ∈ p.strong v)
      (c : V) (cv : c ∈ p.strong v) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      b ∈ p.strong a ∨ c ∈ p.strong a := by
    by_contra! h
    exact bc (p.one_weak many (within v vh av) (within v vh bv) (within v vh cv)
      ab.symm ac.symm h.1 h.2 ((lnk v vh).2.2 a av b bv ab) ((lnk v vh).2.2 a av c cv ac))
  obtain ⟨v,vh⟩ := Finset.card_pos.mp (by omega : 0 < p.H.card)
  let K := insert v (p.strong v)
  have kh : K ⊆ p.H := Finset.insert_subset vh (within v vh)
  have close : ∀ x ∈ K, p.strong x ⊆ K :=
    ImmuneQuartet2092.closed p.strong within loop (fun u uh w wh => p.strong_sym uh wh)
      (fun u uh => (lnk u uh).1) wedge vh
  have kc : K.card = 4 := by simp [K,loop v vh,(lnk v vh).1]
  apply p.closed_shore kh (Finset.insert_nonempty _ _) (by omega)
  intro u uk
  suffices sub : p.N u ⊆ p.internal K by simp [Finset.sdiff_eq_empty_iff_subset.mpr sub]
  intro j ju
  have jl := p.highAdj (kh uk) ju
  have un := (p.sym j u).mp ju
  refine Finset.mem_filter.mpr ⟨jl,?_⟩
  intro y yn
  by_contra yout
  have yh := p.lowAdj jl yn
  have yu : y ≠ u := fun eq => yout (eq ▸ uk)
  have miss : y ∉ p.strong u := fun h => yout (close u uk h)
  have d := (p.G.card_neighborFinset_eq_degree j).trans (p.cubic j jl)
  obtain ⟨z,zn,zu,zy⟩ := ImmuneQuartet2092.third d u y
  have zh := p.lowAdj jl zn
  have co (x w : V) (xn : x ∈ p.N j) (wn : w ∈ p.N j) : 0 < p.code x w := by
    exact Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr ⟨(p.sym j x).mpr xn,(p.sym j w).mpr wn⟩⟩
  have zus : z ∈ p.strong u := by
    by_contra fail
    exact zy.symm (p.one_weak many (kh uk) yh zh yu zu miss fail (co _ _ un yn) (co _ _ un zn))
  have zk := close u uk zus
  have uy : u ∉ p.strong y := fun h => miss ((p.strong_sym yh (kh uk)).mp h)
  have zys : z ∈ p.strong y := by
    by_contra fail
    exact zu.symm (p.one_weak many yh (kh uk) zh yu.symm zy uy fail (co _ _ yn un) (co _ _ yn zn))
  exact yout (close z zk ((p.strong_sym yh zh).mp zys))

end ImmuneIncidence2092.Frame
end

open scoped Classical in
theorem two_immune_cubic_incidence_degree_six_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (immune : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (P : Finset V) (bip : G.IsBipartiteWith (P : Set V) ((Pᶜ : Finset V) : Set V))
    (cubic : ∀ u ∈ P, G.degree u = 3) (cap : ∀ v ∈ Pᶜ, G.degree v ≤ 6) :
    15 * (Fintype.card V - 1) ≤ 7 * G.edgeFinset.card := by
  classical
  let p : ImmuneIncidence2092.Frame V := ⟨G,P,bip,immune,hn,cubic,cap⟩
  have mp := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges bip
  rw [Finset.sum_congr rfl cubic] at mp
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at mp
  have mh := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bip
  have card := Finset.card_add_card_compl P
  by_cases many : 4 ≤ p.H.card
  · have four := p.at_most_four many
    have six (x : V) (h : x ∈ Pᶜ) : G.degree x = 6 := p.high6 many h
    rw [Finset.sum_congr rfl six] at mh
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at mh
    change 4 ≤ Pᶜ.card at many
    change Pᶜ.card ≤ 4 at four
    omega
  · have five (x : V) (hx : x ∈ Pᶜ) : 5 ≤ G.degree x := p.high5 hx
    have l := Finset.sum_le_sum five
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at l
    change ¬ 4 ≤ Pᶜ.card at many
    omega
