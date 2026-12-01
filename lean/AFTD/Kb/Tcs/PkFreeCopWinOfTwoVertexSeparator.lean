import AFTD.Prelude
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.Supp
import AFTD.Kb.Tcs.G

/-!
# pk_free_cop_win_of_two_vertex_separator

Topic: graphs   Node: 241d9536504f

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least five, k minus three cops win on a connected graph with no induced k-vertex path whenever deleting two distinct vertices disconnects the remaining vertices.
-/

namespace Op606Region

theorem component {V : Type*} (G : SimpleGraph V) (S : Set V) (r : V) (hr : r∈S) :
    ∃ D : Set V, r∈D ∧ D⊆S ∧ (G.induce D).Preconnected ∧
      ∀ x∈D, ∀ z, G.Adj x z → z∉D → z∉S := by
  let K := (G.induce S).connectedComponentMk ⟨r,hr⟩
  let D := Subtype.val '' K.supp
  refine ⟨D,⟨⟨r,hr⟩,rfl,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨u,_,rfl⟩; exact u.property
  · let hom : K.toSimpleGraph →g G.induce D := {
      toFun := fun x => ⟨x.val.val,x.val,x.property,rfl⟩
      map_rel' := fun h => h }
    rintro ⟨_,u,hu,rfl⟩ ⟨_,v,hv,rfl⟩
    exact (K.reachable_toSimpleGraph hu hv).map hom
  · rintro _ ⟨u,hu,rfl⟩ z e nz hz
    have adj : (G.induce S).Adj u ⟨z,hz⟩ := e
    exact nz ⟨⟨z,hz⟩,K.mem_supp_of_adj_mem_supp hu adj,rfl⟩

theorem exit_exists {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (D : Set V)
    {r v : V} (hr : r∈D) (hv : v∉D) : ∃ a∉D, ∃ x∈D, G.Adj x a := by
  let path := (hc r v).some
  induction path with
  | nil => exact (hv hr).elim
  | @cons x y _ e _ ih =>
    by_cases hy : y∈D
    · exact ih hy hv
    · exact ⟨y,hy,x,hr,e⟩

def pair {V : Type*} {G : SimpleGraph V} (a b : V) (edge : G.Adj a b) : SimpleGraph.pathGraph 2 ↪g G where
  toFun := ![a,b]
  inj' := by
    have ne := edge.ne
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  map_rel_iff' := by
    have ba := edge.symm
    intro i j
    change G.Adj (![a,b] i) (![a,b] j) ↔ _
    fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]

def triple {V : Type*} {G : SimpleGraph V} (a b c : V) (ab : G.Adj a b) (bc : G.Adj b c)
    (ne : a≠c) (ac : ¬G.Adj a c) : SimpleGraph.pathGraph 3 ↪g G :=
  Op606Train.grow (pair b c bc) a (by intro i; fin_cases i; exact ab.ne; exact ne)
    (by
      intro i
      change G.Adj a (![b,c] i) ↔ i=0
      fin_cases i <;> simp [ab,ac])

def covers {V : Type*} (G : SimpleGraph V) (a z : V) : Prop := a=z ∨ G.Adj a z

end Op606Region

namespace Op606Separator

def closed {V : Type*} (G : SimpleGraph V) (S D : Set V) :=
  ∀ x∈D, ∀ z, G.Adj x z → z∉D → z∉S

theorem parts {V : Type*} (G : SimpleGraph V) (S : Set V) (cut : ¬(G.induce S).Preconnected)
    (r : V) (hr : r∈S) :
    ∃ D E : Set V, r∈D ∧ E.Nonempty ∧ D⊆S ∧ E⊆S ∧ (G.induce D).Preconnected ∧
      (G.induce E).Preconnected ∧ closed G S D ∧ closed G S E ∧
      ∀ x∈D, ∀ y∈E, x≠y ∧ ¬G.Adj x y := by
  classical
  obtain ⟨D,dr,subD,connD,noD⟩ := Op606Region.component G S r hr
  have rest : ∃ t∈S, t∉D := by
    by_contra! full
    have eq := Set.Subset.antisymm subD full
    exact cut (eq ▸ connD)
  obtain ⟨t,ts,td⟩ := rest
  obtain ⟨E,te,subE,connE,noE⟩ := Op606Region.component G (S\D) t ⟨ts,td⟩
  have sep (x) (hx : x∈D) (y) (hy : y∈E) : x≠y ∧ ¬G.Adj x y :=
    ⟨fun eq => (subE hy).2 (eq ▸ hx),fun e => noD x hx y e (subE hy).2 (subE hy).1⟩
  refine ⟨D,E,dr,⟨t,te⟩,subD,fun _ h => (subE h).1,connD,connE,noD,?_,sep⟩
  intro x hx z e nz zs
  apply noE x hx z e nz
  exact ⟨zs,fun zd => (sep z zd x hx).2 e.symm⟩

theorem cut_vertex {V : Type*} (G : SimpleGraph V) (hc : G.Connected) {k : ℕ} (hk : 5≤k)
    (hp : IsPkFree G k) (v : V) (cut : ¬(G.induce {z | z≠v}).Preconnected) :
    HasCopWinStrategy G (k-3) := by
  let C (_ : Fin (k-3)) := v
  let i : Fin (k-3) := ⟨0,by omega⟩
  refine ⟨C,fun r => ?_⟩
  by_cases hr : r=v
  · exact .capture _ _ ⟨i,hr.symm⟩
  obtain ⟨D,E,rd,⟨t,te⟩,subD,subE,conn,_,bd,be,sep⟩ := parts G _ cut r hr
  have touching (T : Set V) (x) (hx : x∈T) (sub : T⊆{z | z≠v}) (bd : closed G {z | z≠v} T) :
      ∃ y∈T, G.Adj v y := by
    obtain ⟨a,na,y,hy,e⟩ := Op606Region.exit_exists hc T hx (show v∉T from fun h => sub h rfl)
    have av : a=v := by by_contra bad; exact bd y hy a e na bad
    exact ⟨y,hy,av ▸ e.symm⟩
  obtain ⟨u,ue,vu⟩ := touching E t te subE be
  let P := Op606Region.pair v u vu
  apply cop_win_from_guarded_region_with_induced_prefix G hp P D conn C Finset.univ ⟨i,Finset.mem_univ _⟩ _ _ _ _ _ _ r rd
  · simp; omega
  · intro _ _; rfl
  · intro x hx j
    fin_cases j
    · exact subD hx
    · exact (sep x hx u ue).1
  · intro x hx j hn
    fin_cases j
    · exact (hn rfl).elim
    · exact (sep x hx u ue).2
  · exact touching D r rd subD bd
  · intro x hx z e nz
    exact ⟨i,.inl (Classical.not_not.mp (bd x hx z e nz)).symm⟩

theorem full {V : Type*} {G : SimpleGraph V} {a b : V} (ab : a≠b)
    (pre : (G.induce {z | z≠b}).Preconnected) (T : Set V) (non : T.Nonempty)
    (sub : T⊆{z | z≠a ∧ z≠b}) (bound : closed G {z | z≠a ∧ z≠b} T) : ∃ y∈T, G.Adj a y := by
  obtain ⟨t,ht⟩ := non
  let H := G.induce {z | z≠b}
  let U : Set {z : V | z≠b} := {z | z.val∈T}
  let aa : {z : V | z≠b} := ⟨a,ab⟩
  let tt : {z : V | z≠b} := ⟨t,(sub ht).2⟩
  have conn : H.Connected := {preconnected := pre, nonempty := ⟨aa⟩}
  obtain ⟨u,nu,z,hz,e⟩ := Op606Region.exit_exists conn U (r := tt) (v := aa) ht (fun h => (sub h).1 rfl)
  have ua : u.val=a := by by_contra bad; exact bound z.val hz u.val e nu ⟨bad,u.property⟩
  exact ⟨z.val,hz,ua ▸ (show G.Adj u.val z.val from e.symm)⟩

end Op606Separator

theorem pk_free_cop_win_of_two_vertex_separator {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    {k : ℕ} (hk : 5≤k) (hp : IsPkFree G k) (a b : V) (ab : a≠b)
    (cut : ¬(G.induce {z | z≠a ∧ z≠b}).Preconnected) : HasCopWinStrategy G (k-3) := by
  classical
  by_cases pre : ∀ v : V, (G.induce {z | z≠v}).Preconnected
  swap
  · push_neg at pre
    obtain ⟨v,hv⟩ := pre
    exact Op606Separator.cut_vertex G hc hk hp v hv
  let keep : Fin (k-3) := ⟨0,by omega⟩
  let free : Fin (k-3) := ⟨1,by omega⟩
  have diff : free≠keep := fun eq => by have h := congrArg Fin.val eq; change 1=0 at h; omega
  let M := Finset.univ.erase keep
  have fm : free∈M := Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩
  have nk : keep∉M := Finset.notMem_erase _ _
  let C (i : Fin (k-3)) := if i=keep then b else a
  have cb : C keep=b := if_pos rfl
  have ca : C free=a := if_neg diff
  refine ⟨C,fun r => ?_⟩
  by_cases cap : Op606Region.covers G a r ∨ Op606Region.covers G b r
  · exact Op606Rotation.covered_win (cap.elim (fun h => ⟨free,ca ▸ h⟩) (fun h => ⟨keep,cb ▸ h⟩))
  have notA : ¬Op606Region.covers G a r := fun h => cap (.inl h)
  have notB : ¬Op606Region.covers G b r := fun h => cap (.inr h)
  let S := {z | z≠a ∧ z≠b}
  have rs : r∈S := ⟨fun e => notA (.inl e.symm),fun e => notB (.inl e.symm)⟩
  obtain ⟨D,E,rd,neE,subD,subE,connD,connE,bd,be,sep⟩ := Op606Separator.parts G S cut r rs
  have sides (T : Set V) (ne : T.Nonempty) (st : T⊆S) (bt : Op606Separator.closed G S T) :
      (∃ x∈T, G.Adj a x) ∧ (∃ x∈T, G.Adj b x) := by
    refine ⟨Op606Separator.full ab (pre b) T ne st bt,?_⟩
    apply Op606Separator.full ab.symm (pre a) T ne
    · exact fun x hx => ⟨(st hx).2,(st hx).1⟩
    · exact fun x hx z e nz h => bt x hx z e nz ⟨h.2,h.1⟩
  obtain ⟨meetA,_⟩ := sides D ⟨r,rd⟩ subD bd
  obtain ⟨⟨s,es,as⟩,⟨t,et,bt⟩⟩ := sides E neE subE be
  have outside (x) (hx : x∈D) (z) (e : G.Adj x z) (nz : z∉D) : z=a ∨ z=b := by
    by_contra! hn
    exact bd x hx z e nz hn
  by_cases adjacent : G.Adj a b
  · let P := Op606Region.pair a s as
    let A (_ : Fin (k-3)) := a
    have border (x) (hx : x∈D) (z) (e : G.Adj x z) (nz : z∉D) : Op606Region.covers G a z := by
      rcases outside x hx z e nz with rfl|rfl
      · exact .inl rfl
      · exact .inr adjacent
    have win : ∀ z∈D, CopsCanWinFrom G (k-3) A z := by
      apply cop_win_from_guarded_region_with_induced_prefix G hp P D connD A Finset.univ ⟨free,Finset.mem_univ _⟩
      · simp; omega
      · intro _ _; rfl
      · intro x hx j
        fin_cases j
        · exact (subD hx).1
        · exact (sep x hx s es).1
      · intro x hx j hn
        fin_cases j
        · exact (hn rfl).elim
        · exact (sep x hx s es).2
      · exact meetA
      · exact fun x hx z e nz => ⟨free,border x hx z e nz⟩
    apply CopsCanWinFrom.step _ _ A
    · intro i
      by_cases h : i=keep
      · exact .inr (by simpa [A,C,h] using adjacent.symm)
      · exact .inl (by simp [A,C,h])
    · intro z mv
      by_cases zd : z∈D
      · exact win z zd
      · exact Op606Rotation.covered_win ⟨free,border r rd z (mv.resolve_left (fun e => zd (e ▸ rd))) zd⟩
  · let U : Set V := {z | z∈D ∧ ¬G.Adj b z}
    obtain ⟨R,rr,subR,connR,br⟩ := Op606Region.component G U r ⟨rd,fun e => notB (.inr e)⟩
    let Gate (z : V) := z∉R ∧ ∃ x∈R, G.Adj x z
    have kind (z) (hz : Gate z) : z=a ∨ G.Adj b z := by
      obtain ⟨nz,x,hx,e⟩ := hz
      by_cases zd : z∈D
      · exact .inr (by by_contra bad; exact br x hx z e nz ⟨zd,bad⟩)
      · rcases outside x (subR hx).1 z e zd with h|h
        · exact .inl h
        · exact ((subR hx).2 (h ▸ e.symm)).elim
    have antiE (x) (hx : x∈R) (y) (hy : y∈E) : ¬Op606Region.covers G y x :=
      fun h => h.elim (fun eq => (sep x (subR hx).1 y hy).1 eq.symm)
        (fun e => (sep x (subR hx).1 y hy).2 e.symm)
    have antiB (x) (hx : x∈R) : ¬Op606Region.covers G b x :=
      fun h => h.elim (fun eq => (subD (subR hx).1).2 eq.symm) (subR hx).2
    have run (z u v : V) (gz : Gate z) (zu : G.Adj z u) (uv : G.Adj u v) (zv : z≠v)
        (non : ¬G.Adj z v) (anti : ∀ x∈R, ¬Op606Region.covers G u x ∧ ¬Op606Region.covers G v x)
        (attach : z=a ∨ ∀ y, Gate y → G.Adj b y) : CopsCanWinFrom G (k-3) C r := by
      let P := Op606Region.triple z u v zu uv zv non
      apply cop_win_of_guard_handoff_to_induced_prefix G hc hp P R connR C M ⟨free,fm⟩ _ _ _ _ _ _ r rr
      · have card := Finset.card_erase_of_mem (Finset.mem_univ keep)
        simp only [Finset.card_univ,Fintype.card_fin] at card
        dsimp [M]; omega
      · intro x hx j
        fin_cases j
        · change x≠z; exact fun eq => gz.1 (eq ▸ hx)
        · exact fun eq => (anti x hx).1 (.inl eq.symm)
        · exact fun eq => (anti x hx).2 (.inl eq.symm)
      · intro x hx j hn
        fin_cases j
        · exact (hn rfl).elim
        · exact fun e => (anti x hx).1 (.inr e.symm)
        · exact fun e => (anti x hx).2 (.inr e.symm)
      · obtain ⟨x,hx,e⟩ := gz.2; exact ⟨x,hx,e.symm⟩
      · intro x hx y e ny
        have gy : Gate y := ⟨ny,x,hx,e⟩
        rcases attach with za|all
        · rcases kind y gy with ya|by'
          · exact .inr (.inl (za.trans ya.symm))
          · exact .inl ⟨keep,nk,.inr (cb ▸ by')⟩
        · exact .inl ⟨keep,nk,.inr (cb ▸ all y gy)⟩
      · rcases attach with za|all
        · refine .inr ⟨free,fm,.inl (za.trans ca.symm),?_⟩
          intro x hx y e ny
          rcases kind y ⟨ny,x,hx,e⟩ with ya|by'
          · exact ⟨free,.inr rfl,.inl (ca.trans ya.symm)⟩
          · exact ⟨keep,.inl nk,.inr (cb ▸ by')⟩
        · exact .inl (fun x hx y e ny => ⟨keep,nk,.inr (cb ▸ all y ⟨ny,x,hx,e⟩)⟩)
    by_cases ga : Gate a
    · by_cases all : ∀ x∈E, G.Adj a x
      · exact run a t b ga (all t et) bt.symm ab adjacent (fun x hx => ⟨antiE x hx t et,antiB x hx⟩) (.inl rfl)
      · push_neg at all
        obtain ⟨v,ev,nav⟩ := all
        let p := (connE ⟨s,es⟩ ⟨v,ev⟩).some
        rcases Op606Train.scan G E a p nav with ⟨u,y,au,uy,_⟩|⟨no,_⟩
        · exact run a u.val y.val ga au uy (subE y.property.1).1.symm y.property.2
            (fun x hx => ⟨antiE x hx u.val u.property,antiE x hx y.val y.property.1⟩) (.inl rfl)
        · exact (no as).elim
    · have all (y) (gy : Gate y) : G.Adj b y := (kind y gy).resolve_left (fun eq => ga (eq ▸ gy))
      obtain ⟨z,nz,x,hx,e⟩ := Op606Region.exit_exists hc R rr (show b∉R from fun h => antiB b h (.inl rfl))
      have gz : Gate z := ⟨nz,x,hx,e⟩
      have zd : z∈D := by
        by_contra bad
        rcases outside x (subR hx).1 z e bad with h|h
        · exact ga (h ▸ gz)
        · exact (subR hx).2 (h ▸ e.symm)
      exact run z b t gz (all z gz).symm bt (sep z zd t et).1 (sep z zd t et).2
        (fun y hy => ⟨antiB y hy,antiE y hy t et⟩) (.inr all)
