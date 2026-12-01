import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeCopWinOfTwoVertexSeparator
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_cop_win_of_clique_separator

Topic: graphs   Node: def7ef7f78b3

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least five, a connected graph with no induced k-vertex path and a separating clique admits a winning strategy with k minus three cops. The clique can have any size.
-/

theorem pk_free_cop_win_of_clique_separator {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    {k : ℕ} (hk : 5≤k) (hp : IsPkFree G k) (K : Set V) (clique : G.IsClique K)
    (sep : ¬(G.induce Kᶜ).Preconnected) : HasCopWinStrategy G (k-3) := by
  classical
  have non : K.Nonempty := by
    by_contra! no
    apply sep
    intro x y
    let hom : G →g G.induce Kᶜ := { toFun := fun z => ⟨z,by simp [no]⟩,map_rel' := fun h => h }
    exact (hc x.val y.val).map hom
  obtain ⟨w,kw⟩ := non
  let i : Fin (k-3) := ⟨0,by omega⟩
  let C (_ : Fin (k-3)) := w
  have cover (u) (hu : u∈K) (y) (hy : y∈K) : Op606Region.covers G u y :=
    (eq_or_ne u y).imp_right (clique hu hy)
  refine ⟨C,fun r => ?_⟩
  by_cases kr : r∈K
  · exact Op606Rotation.covered_win ⟨i,cover w kw r kr⟩
  obtain ⟨D,E,rd,⟨e,he⟩,subD,subE,conn,_,bd,be,apart⟩ := Op606Separator.parts G Kᶜ sep r kr
  have touch (T : Set V) (s) (hs : s∈T) (st : T⊆Kᶜ) (bt : Op606Separator.closed G Kᶜ T) :
      ∃ a∈K, ∃ x∈T, G.Adj a x := by
    obtain ⟨a,na,x,hx,edge⟩ := Op606Region.exit_exists hc T hs (show w∉T from fun h => st h kw)
    exact ⟨a,Classical.not_not.mp (bt x hx a edge na),x,hx,edge.symm⟩
  obtain ⟨a,ak,u,edge,meet,absent⟩ : ∃ a∈K, ∃ u, G.Adj a u ∧ (∃ x∈D, G.Adj a x) ∧
      ∀ x∈D, x≠u ∧ ¬G.Adj x u := by
    by_cases full : ∀ a∈K, ∃ x∈D, G.Adj a x
    · obtain ⟨a,ak,u,ue,au⟩ := touch E e he subE be
      exact ⟨a,ak,u,au,full a ak,fun x hx => apart x hx u ue⟩
    · push_neg at full
      obtain ⟨u,uk,no⟩ := full
      obtain ⟨a,ak,x,xd,ax⟩ := touch D r rd subD bd
      have ne : a≠u := fun eq => no x xd (eq ▸ ax)
      exact ⟨a,ak,u,clique ak uk ne,⟨x,xd,ax⟩,
        fun y hy => ⟨fun eq => subD hy (eq ▸ uk),fun adj => no y hy adj.symm⟩⟩
  let P := Op606Region.pair a u edge
  let A (_ : Fin (k-3)) := a
  have border (x) (hx : x∈D) (z) (e : G.Adj x z) (nz : z∉D) :=
    cover a ak z (Classical.not_not.mp (bd x hx z e nz))
  have win : ∀ z∈D, CopsCanWinFrom G (k-3) A z := by
    apply cop_win_from_guarded_region_with_induced_prefix G hp P D conn A Finset.univ ⟨i,Finset.mem_univ _⟩
    · simp; omega
    · intro _ _; rfl
    · intro x hx j
      fin_cases j
      · exact fun eq => subD hx (eq ▸ ak)
      · exact (absent x hx).1
    · intro x hx j hn
      fin_cases j
      · exact (hn rfl).elim
      · exact (absent x hx).2
    · exact meet
    · exact fun x hx z e nz => ⟨i,border x hx z e nz⟩
  apply CopsCanWinFrom.step _ _ A (fun _ => (cover w kw a ak).imp_left Eq.symm)
  intro z mv
  by_cases hz : z∈D
  · exact win z hz
  · exact Op606Rotation.covered_win ⟨i,border r rd z (mv.resolve_left (fun e => hz (e ▸ rd))) hz⟩
