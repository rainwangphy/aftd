import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeCopWinOfCliqueSeparator
import AFTD.Kb.Tcs.PkFreeCopWinOfTwoVertexSeparator
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_cop_win_of_almost_simplicial_vertex

Topic: graphs   Node: 18cbe81877fb

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least five, k minus three cops win on a connected graph with no induced k-vertex path if the neighbors of some vertex other than one specified neighbor form a clique. This includes a vertex of degree two and a vertex of degree three incident with a triangle.
-/

theorem pk_free_cop_win_of_almost_simplicial_vertex {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    {k : ℕ} (hk : 5≤k) (hp : IsPkFree G k) (w c : V) (wc : G.Adj w c)
    (cl : ∀ x y, G.Adj w x → G.Adj w y → x≠c → y≠c → x=y ∨ G.Adj x y) :
    HasCopWinStrategy G (k-3) := by
  classical
  by_contra lose
  apply lose
  let keep : Fin (k-3) := ⟨0,by omega⟩
  let b : Fin (k-3) := ⟨1,by omega⟩
  have diff : b≠keep := fun eq => by have h := congrArg Fin.val eq; change 1=0 at h; omega
  let M := Finset.univ.erase keep
  have bm : b∈M := Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩
  have nk : keep∉M := Finset.notMem_erase _ _
  let C (i : Fin (k-3)) := if i=keep then c else w
  have ck : C keep=c := if_pos rfl
  have cb : C b=w := if_neg diff
  let S := {x | ¬Op606Region.covers G w x ∧ ¬Op606Region.covers G c x}
  refine ⟨C,fun r => ?_⟩
  by_cases rs : r∈S
  · obtain ⟨D,hr,inside,conn,closed⟩ := Op606Region.component G S r rs
    let Gate (z : V) := z∉D ∧ ∃ x∈D, G.Adj x z
    have edgeSide (z) (gz : Gate z) : G.Adj c z ∨ G.Adj w z := by
      obtain ⟨nz,x,hx,e⟩ := gz
      have no := closed x hx z e nz
      by_contra! h
      apply no
      exact ⟨fun s => s.elim (fun he => (inside hx).1 (.inr (he ▸ e.symm))) h.2,
        fun s => s.elim (fun he => (inside hx).2 (.inr (he ▸ e.symm))) h.1⟩
    have eqW (z) (gz : Gate z) : z≠w := by
      obtain ⟨_,x,hx,e⟩ := gz
      exact fun eq => (inside hx).1 (.inr (eq ▸ e.symm))
    have eqC (z) (gz : Gate z) : z≠c := by
      obtain ⟨_,x,hx,e⟩ := gz
      exact fun eq => (inside hx).2 (.inr (eq ▸ e.symm))
    have choose :
        ∃ a u v, Gate a ∧ (u=w ∧ v=c ∨ u=c ∧ v=w) ∧
          G.Adj a u ∧ G.Adj u v ∧ a≠v ∧ ¬G.Adj a v ∧
          (∀ z, Gate z → G.Adj c z ∨ Op606Region.covers G a z) ∧
          ((∀ z, Gate z → G.Adj c z) ∨ G.Adj w a) := by
      by_cases priv : ∃ a, Gate a ∧ G.Adj w a ∧ ¬G.Adj c a
      · obtain ⟨a,ga,wa,privC⟩ := priv
        refine ⟨a,w,c,ga,.inl ⟨rfl,rfl⟩,wa.symm,wc,eqC a ga,fun h => privC h.symm,?_,.inr wa⟩
        intro z gz
        exact (edgeSide z gz).imp_right (fun wz => cl a z wa wz (eqC a ga) (eqC z gz))
      · have cc (z) (gz : Gate z) : G.Adj c z := by
          by_contra no
          exact priv ⟨z,gz,(edgeSide z gz).resolve_left no,no⟩
        by_cases other : ∃ z, Gate z ∧ ¬G.Adj w z
        · obtain ⟨a,ga,wa⟩ := other
          exact ⟨a,c,w,ga,.inr ⟨rfl,rfl⟩,(cc a ga).symm,wc.symm,eqW a ga,
            fun h => wa h.symm,fun z gz => .inl (cc z gz),.inl cc⟩
        · let K := {z | G.Adj w z ∧ z≠c}
          have clique : G.IsClique K := by
            intro x hx y hy ne
            exact (cl x y hx.1 hy.1 hx.2 hy.2).resolve_left ne
          have kg (z) (gz : Gate z) : z∈K :=
            ⟨by by_contra bad; exact other ⟨z,gz,bad⟩,eqC z gz⟩
          have cut : ¬(G.induce Kᶜ).Preconnected := by
            intro pre
            let ww : ↥(Kᶜ) := ⟨w,fun h => G.loopless.irrefl _ h.1⟩
            let rr : ↥(Kᶜ) := ⟨r,fun h => (inside hr).1 (.inr h.1)⟩
            let sub : Set ↥(Kᶜ) := {x | x.val∈D}
            have hc' : (G.induce Kᶜ).Connected := {preconnected := pre, nonempty := ⟨ww⟩}
            obtain ⟨z,nz,x,hx,e⟩ := Op606Region.exit_exists hc' sub (r:=rr) (v:=ww) hr
              (fun h => (inside h).1 (.inl rfl))
            exact z.property (kg z.val ⟨nz,x.val,hx,e⟩)
          exact (lose (pk_free_cop_win_of_clique_separator G hc hk hp K clique cut)).elim
    obtain ⟨a,u,v,ga,ends,au,uv,av,non,after,before⟩ := choose
    let P := Op606Region.triple a u v au uv av non
    have away (x) (hx : x∈D) : (¬Op606Region.covers G u x) ∧ ¬Op606Region.covers G v x := by
      rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact inside hx
      · exact ⟨(inside hx).2,(inside hx).1⟩
    apply cop_win_of_guard_handoff_to_induced_prefix G hc hp P D conn C M ⟨b,bm⟩ _ _ _ _ _ _ r hr
    · have card := Finset.card_erase_of_mem (Finset.mem_univ keep)
      simp only [Finset.card_univ,Fintype.card_fin] at card
      dsimp [M]; omega
    · intro x hx j
      fin_cases j
      · change x≠a; exact fun eq => ga.1 (eq ▸ hx)
      · exact fun eq => (away x hx).1 (.inl eq.symm)
      · exact fun eq => (away x hx).2 (.inl eq.symm)
    · intro x hx j hn
      fin_cases j
      · exact (hn rfl).elim
      · exact fun e => (away x hx).1 (.inr e.symm)
      · exact fun e => (away x hx).2 (.inr e.symm)
    · obtain ⟨x,hx,e⟩ := ga.2; exact ⟨x,hx,e.symm⟩
    · intro x hx z e nz
      exact (after z ⟨nz,x,hx,e⟩).imp_left (fun cz => ⟨keep,nk,.inr (ck ▸ cz)⟩)
    · rcases before with all|wa
      · exact .inl (fun x hx z e nz => ⟨keep,nk,.inr (ck ▸ all z ⟨nz,x,hx,e⟩)⟩)
      · refine .inr ⟨b,bm,.inr (cb ▸ wa),?_⟩
        intro x hx z e nz
        exact (edgeSide z ⟨nz,x,hx,e⟩).elim
          (fun cz => ⟨keep,.inl nk,.inr (ck ▸ cz)⟩) (fun wz => ⟨b,.inr rfl,.inr (cb ▸ wz)⟩)
  · have cov : Op606Region.covers G w r ∨ Op606Region.covers G c r := by
      by_contra! hn
      exact rs hn
    exact Op606Rotation.covered_win (cov.elim (fun h => ⟨b,cb ▸ h⟩) (fun h => ⟨keep,ck ▸ h⟩))
