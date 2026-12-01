import AFTD.Prelude
import AFTD.Kb.Tcs.CopWinOfCollapsingDominatedRobberRegion
import AFTD.Kb.Tcs.PkFreeCopWinOfTwoVertexSeparator
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_minimal_cop_counterexample_antineighborhood_preconnected

Topic: graphs   Node: b14614fe3fa3

Provenance: helper lemma. OP-606, arXiv:2610.36290. Compare the k=5 structural claim (4) in arXiv:2301.13175.

In an induced-subgraph-minimal connected counterexample to the k minus three cop bound, the vertices outside every closed neighborhood induce a preconnected graph, for every k at least five.
-/

theorem pk_free_minimal_cop_counterexample_antineighborhood_preconnected {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : ℕ} (hk : 5≤k) (hp : IsPkFree G k) (lose : ¬HasCopWinStrategy G (k-3))
    (minimal : ∀ T : Set V, T≠Set.univ → (G.induce T).Connected → HasCopWinStrategy (G.induce T) (k-3))
    (v : V) : (G.induce {z | ¬Op606Region.covers G v z}).Preconnected := by
  classical
  by_contra cut
  apply lose
  let S := {z | ¬Op606Region.covers G v z}
  let C (_ : Fin (k-3)) := v
  let keep : Fin (k-3) := ⟨0,by omega⟩
  let free : Fin (k-3) := ⟨1,by omega⟩
  have diff : free≠keep := fun eq => by have h:=congrArg Fin.val eq; change 1=0 at h; omega
  let M := Finset.univ.erase keep
  have fm : free∈M := Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩
  have nk : keep∉M := Finset.notMem_erase _ _
  refine ⟨C,fun r => ?_⟩
  by_cases sr : r∈S
  swap
  · exact Op606Rotation.covered_win ⟨keep,Classical.not_not.mp sr⟩
  obtain ⟨D,E,rd,ne,subD,subE,connD,connE,bd,be,sep⟩ := Op606Separator.parts G S cut r sr
  have nv : v∉S := fun hn => hn (.inl rfl)
  have border (T : Set V) (st : T⊆S) (bt : Op606Separator.closed G S T) (x) (hx : x∈T) (z)
      (e : G.Adj x z) (nz : z∉T) : G.Adj v z := by
    have cov : Op606Region.covers G v z := Classical.not_not.mp (bt x hx z e nz)
    exact cov.resolve_left (fun eq => st hx (.inr (eq ▸ e.symm)))
  have touch (T : Set V) (st : T⊆S) (bt : Op606Separator.closed G S T) (n : T.Nonempty) :
      ∃ b, G.Adj v b ∧ ∃ x∈T, G.Adj b x := by
    obtain ⟨z,hz⟩ := n
    obtain ⟨b,nb,x,hx,e⟩ := Op606Region.exit_exists hc T hz (fun h => nv (st h))
    exact ⟨b,border T st bt x hx b e nb,x,hx,e.symm⟩
  have mixed (b : V) : ∃ y∈E, ¬G.Adj b y := by
    by_contra! covers
    have red := cop_win_of_collapsing_dominated_robber_region G hc (by omega : 2≤k-3) E v (fun h => nv (subE h))
      (fun x hx z e nz => .inr (border E subE be x hx z e nz)) ⟨b,fun x hx => .inr (covers x hx)⟩
    have proper : Eᶜ≠Set.univ := by
      obtain ⟨x,hx⟩ := ne
      intro eq
      have : x∈Eᶜ := eq ▸ Set.mem_univ x
      exact this hx
    exact lose (red.2 (minimal Eᶜ proper red.1))
  let absent (y : V) := ∀ x∈D, ¬Op606Region.covers G y x
  have antiE (y) (hy : y∈E) : absent y := fun x hx h =>
    h.elim (fun eq => (sep x hx y hy).1 eq.symm) (fun e => (sep x hx y hy).2 e.symm)
  have antiV : absent v := fun _ hx => subD hx
  have prefix_of_both (b) (vb : G.Adj v b) (xb : ∃ x∈E, G.Adj b x) :
      ∃ u t, G.Adj b u ∧ G.Adj u t ∧ b≠t ∧ ¬G.Adj b t ∧ absent u ∧ absent t := by
    obtain ⟨x,xe,bx⟩ := xb
    obtain ⟨y,ye,by'⟩ := mixed b
    rcases Op606Train.scan G E b (connE ⟨x,xe⟩ ⟨y,ye⟩).some by' with ⟨u,t,bu,ut,_⟩|⟨no,_⟩
    · exact ⟨u.val,t.val,bu,ut,fun eq => subE t.property.1 (.inr (eq ▸ vb)),
          t.property.2,antiE u.val u.property,antiE t.val t.property.1⟩
    · exact (no bx).elim
  obtain ⟨b,vb,hitD⟩ := touch D subD bd ⟨r,rd⟩
  obtain ⟨c,vc,hitE⟩ := touch E subE be ne
  have cert : ∃ a u t, G.Adj v a ∧ (∃ x∈D, G.Adj a x) ∧ G.Adj a u ∧ G.Adj u t ∧ a≠t ∧
      ¬G.Adj a t ∧ absent u ∧ absent t := by
    by_cases bE : ∃ y∈E, G.Adj b y
    · obtain ⟨u,t,h⟩ := prefix_of_both b vb bE
      exact ⟨b,u,t,vb,hitD,h⟩
    by_cases cD : ∃ x∈D, G.Adj c x
    · obtain ⟨u,t,h⟩ := prefix_of_both c vc hitE
      exact ⟨c,u,t,vc,cD,h⟩
    have ac : absent c := by
      intro x hx h
      exact h.elim (fun eq => subD hx (.inr (eq ▸ vc))) (fun e => cD ⟨x,hx,e⟩)
    obtain ⟨y,ye,cy⟩ := hitE
    by_cases bc : G.Adj b c
    · exact ⟨b,c,y,vb,hitD,bc,cy,fun eq => subE ye (.inr (eq ▸ vb)),
        fun e => bE ⟨y,ye,e⟩,ac,antiE y ye⟩
    · exact ⟨b,v,c,vb,hitD,vb.symm,vc,fun eq => cD (eq ▸ hitD),bc,antiV,ac⟩
  obtain ⟨a,u,t,va,hit,au,ut,at',non,antiU,antiT⟩ := cert
  let P := Op606Region.triple a u t au ut at' non
  apply cop_win_of_guard_handoff_to_induced_prefix G hc hp P D connD C M ⟨free,fm⟩ _ _ _ _ _ _ r rd
  · have card := Finset.card_erase_of_mem (Finset.mem_univ keep)
    simp only [Finset.card_univ,Fintype.card_fin] at card
    dsimp [M]; omega
  · intro x hx j
    fin_cases j
    · exact fun eq => subD hx (.inr (eq ▸ va))
    · exact fun eq => antiU x hx (.inl eq.symm)
    · exact fun eq => antiT x hx (.inl eq.symm)
  · intro x hx j hn
    fin_cases j
    · exact (hn rfl).elim
    · exact fun e => antiU x hx (.inr e.symm)
    · exact fun e => antiT x hx (.inr e.symm)
  · exact hit
  · exact fun x hx z e nz => .inl ⟨keep,nk,.inr (border D subD bd x hx z e nz)⟩
  · exact .inl (fun x hx z e nz => ⟨keep,nk,.inr (border D subD bd x hx z e nz)⟩)
