import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_hole_singleton_deep_robber_antipodal_exits

Topic: graphs   Node: 1ebc84def97d

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For an induced six-cycle in a connected graph without an induced six-vertex path, put three cops on three consecutive sites. They can capture an exterior robber if every neighbor of the robber has as its cycle neighbors exactly two opposite cycle sites. Each antipodal pair may occur arbitrarily many times and edges among the exits are unrestricted.
-/

namespace Op606Pure

def base (a : Fin 3) : Fin 6 := ⟨a.val,by have:=a.isLt; omega⟩
def grp (s : Fin 6) : Fin 3 := ⟨s.val%3,by omega⟩

theorem facts :
    (∀ i j : Fin 6, (i-j).val ≤ 3 → (j-i).val ≤ 3 → grp i=grp j) ∧
    (∀ a : Fin 3, grp (base a)=a ∧ grp (3+base a)=a) ∧
    (∀ (a : Fin 3) (i : Fin 6), ((i-base a).val ≤ 3 ∧ (i-(3+base a)).val ≤ 3 → grp i=a) ∧
        (grp i=a → i=base a ∨ i=3+base a)) ∧
    (∀ a c : Fin 3, a≠c → ∃ s t : Fin 6, grp s=c ∧ grp t=c ∧ ¬(SimpleGraph.cycleGraph 6).Adj s t ∧
        ¬(SimpleGraph.cycleGraph 6).Adj s (base a) ∧ (SimpleGraph.cycleGraph 6).Adj t (base a)) ∧
    (∀ a b : Fin 3, a≠b → ∃ s : Fin 6, (grp (3+s)=a ∧ grp (5+s)=b) ∨ (grp (3+s)=b ∧ grp (5+s)=a)) := by decide

set_option synthInstance.maxSize 4096 in
theorem forbid {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (u : Fin 6 → V)
    (rel : ∀ i j, G.Adj (u i) (u j) ↔ (SimpleGraph.pathGraph 6).Adj i j) : False := by
  apply hp
  refine ⟨{toFun:=u,inj':=?_,map_rel_iff':=fun {i j} => rel i j}⟩
  have unique : ∀ i j : Fin 6, (∀ t, (SimpleGraph.pathGraph 6).Adj i t ↔ (SimpleGraph.pathGraph 6).Adj j t) → i=j := by
    simp only [SimpleGraph.pathGraph_adj]
    decide
  intro i j eq
  exact unique i j (fun t => (rel i t).symm.trans (eq ▸ rel j t))

set_option maxHeartbeats 1000000 in
theorem path6 {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (a b c d e f : V)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f)
    (ac : ¬G.Adj a c) (ad : ¬G.Adj a d) (ae : ¬G.Adj a e) (af : ¬G.Adj a f)
    (bd : ¬G.Adj b d) (be : ¬G.Adj b e) (bf : ¬G.Adj b f)
    (ce : ¬G.Adj c e) (cf : ¬G.Adj c f) (df : ¬G.Adj d f) : False := by
  apply forbid G hp ![a,b,c,d,e,f]
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj,G.adj_comm]

def signature {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (a : Fin 3) (p : V) :=
  ∀ i, G.Adj p (f i) ↔ grp i=a

theorem forces {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    {a b c : Fin 3} (ab : a≠b) (ca : c≠a) (cb : c≠b) {p q z : V}
    (pa : signature f a p) (qb : signature f b q) (zc : signature f c z) (pq : G.Adj p q) :
    G.Adj p z ∨ G.Adj q z := by
  by_contra! non
  obtain ⟨pz,qz⟩:=non
  obtain ⟨s,t,sc,tc,nst,nsa,ta⟩:=facts.2.2.2.1 a c (Ne.symm ca)
  have ga := (facts.2.1 a).1
  have nst' : ¬G.Adj (f s) (f t) := fun e => nst (f.map_rel_iff.mp e)
  have nsa' : ¬G.Adj (f s) (f (base a)) := fun e => nsa (f.map_rel_iff.mp e)
  have ta' : G.Adj (f t) (f (base a)) := f.map_rel_iff.mpr ta
  have miss {j h : Fin 3} {v : V} (sv : signature f j v) (i : Fin 6) (gi : grp i=h) (ne : h≠j) :
      ¬G.Adj v (f i) := fun e => ne (gi.symm.trans ((sv i).mp e))
  have zs := (zc s).mpr sc
  have zt := (zc t).mpr tc
  have ap := (pa _).mpr ga
  exact path6 G hp (f s) z (f t) (f (base a)) p q zs.symm zt ta' ap.symm pq
    nst' nsa' (fun e => miss pa s sc ca e.symm) (fun e => miss qb s sc cb e.symm)
    (miss zc _ ga (Ne.symm ca)) (fun e => pz e.symm) (fun e => qz e.symm)
    (fun e => miss pa t tc ca e.symm) (fun e => miss qb t tc cb e.symm) (fun e => miss qb _ ga ab e.symm)

theorem finish {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    {a b c : Fin 3} (ab : a≠b) (ca : c≠a) (cb : c≠b) {r p q s z : V}
    (far : ∀ i, ¬G.Adj r (f i)) (pa : signature f a p) (qa : signature f a q) (sb : signature f b s)
    (rp : G.Adj r p) (rq : G.Adj r q) (rs : G.Adj r s) (pq : ¬G.Adj p q) (ps : ¬G.Adj p s)
    (qs : ¬G.Adj q s) (qz : G.Adj q z) : G.Adj p z ∨ G.Adj s z ∨ G.Adj r z := by
  by_contra! miss
  obtain ⟨pz,sz,rz⟩:=miss
  -- Take the two antipodal sites in group b, and a site of group c adjacent to just the first.
  obtain ⟨v,u,vb,ub,vu,vw,uw⟩:=facts.2.2.2.1 c b cb
  let w := base c
  have wc : grp w=c := (facts.2.1 c).1
  have uv' : ¬G.Adj (f v) (f u) := fun e => vu (f.map_rel_iff.mp e)
  have vw' : ¬G.Adj (f v) (f w) := fun e => vw (f.map_rel_iff.mp e)
  have uw' : G.Adj (f u) (f w) := f.map_rel_iff.mpr uw
  have su := (sb u).mpr ub
  have sv := (sb v).mpr vb
  have sw : ¬G.Adj s (f w) := fun e => cb (wc.symm.trans ((sb w).mp e))
  have absent {j : Fin 6} (h : grp j≠a) : ¬G.Adj p (f j) ∧ ¬G.Adj q (f j) :=
    ⟨fun e => h ((pa j).mp e),fun e => h ((qa j).mp e)⟩
  obtain ⟨pu,qu⟩:=absent (j:=u) (fun e => ab (e.symm.trans ub))
  obtain ⟨pv,qv⟩:=absent (j:=v) (fun e => ab (e.symm.trans vb))
  obtain ⟨pw,qw⟩:=absent (j:=w) (fun e => ca (wc.symm.trans e))
  have ru:=far u; have rv:=far v; have rw':=far w
  have rev {x y : V} (h : ¬G.Adj x y) : ¬G.Adj y x := fun e => h e.symm
  by_cases wz : G.Adj (f w) z
  · by_cases vz : G.Adj (f v) z
    · apply path6 G hp (f w) z (f v) s r p <;> first | assumption | apply G.adj_symm; assumption | apply rev; assumption
    · apply path6 G hp (f w) z q r s (f v) <;> first | assumption | apply G.adj_symm; assumption | apply rev; assumption
  · by_cases uz : G.Adj (f u) z
    · apply path6 G hp (f w) (f u) z q r p <;> first | assumption | apply G.adj_symm; assumption | apply rev; assumption
    · apply path6 G hp (f w) (f u) s r q z <;> first | assumption | apply G.adj_symm; assumption | apply rev; assumption

end Op606Pure

theorem pk_free_six_hole_singleton_deep_robber_antipodal_exits {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (pure : ∀ z, G.Adj r z → ∃ a : Fin 3, Op606Pure.signature f a z) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  classical
  have single (z) (h : G.Adj r z) : ∃ i, G.Adj z (f i) := by
    obtain ⟨a,ha⟩:=pure z h; exact ⟨Op606Pure.base a,(ha _).mpr (Op606Pure.facts.2.1 a).1⟩
  by_contra lose
  have supply (i : Fin 3) : ∃ x,G.Adj r x ∧ Op606Pure.signature f i x := by
    obtain ⟨p,_,hp',_,_,_⟩:=Op606GateCount.two G hc (by decide) hp f r far single lose (Op606Pure.base i)
    obtain ⟨j,hj⟩:=pure p hp'.1
    have e : i=j := (Op606Pure.facts.2.1 i).1.symm.trans ((hj _).mp hp'.2.1)
    exact ⟨p,hp'.1,e ▸ hj⟩
  choose H edge sig using supply
  have legal (F : Fin 3 → V) (sf : ∀ i, Op606Pure.signature f i (F i)) (i : Fin 3) :
      F i=Op606Rotation.block f i ∨ G.Adj (Op606Rotation.block f i) (F i) := by
    right; apply G.adj_symm
    have eq : (⟨i.val+3,by have:=i.isLt; omega⟩ : Fin 6)=3+Op606Pure.base i := by fin_cases i <;> decide
    change G.Adj _ (f _); rw [eq]; exact (sf i _).mpr (Op606Pure.facts.2.1 i).2
  have three (i : Fin 3) : ∃ j k : Fin 3, i≠j ∧ i≠k ∧ j≠k := by decide +revert
  have ind : ∃ M : Fin 3 → V, (∀ i, G.Adj r (M i)) ∧ (∀ i, Op606Pure.signature f i (M i)) ∧
      ∀ i j, i≠j → ¬G.Adj (M i) (M j) := by
    have moved : ∃ q, (q=r ∨ G.Adj r q) ∧ ¬Op606Train.covered G H q := by
      by_contra! no; exact lose (.step _ _ H (legal H sig) (fun q h => Op606Rotation.covered_win (no q h)))
    obtain ⟨q,mq,free⟩:=moved
    have rq:=mq.resolve_left (fun eq => free ⟨0,.inr (eq ▸ (edge 0).symm)⟩)
    obtain ⟨a,qa⟩:=pure q rq
    have miss (i) : ¬G.Adj (H i) q := fun e => free ⟨i,.inr e⟩
    let M:=Function.update H a q
    have ma : M a=q := Function.update_self ..
    have other (i) (ne : i≠a) : M i=H i := Function.update_of_ne ne _ _
    refine ⟨M,fun i => ?_,fun i => ?_,fun i j ij => ?_⟩
    · by_cases h : i=a
      · rw [h,ma]; exact rq
      · rw [other i h]; exact edge i
    · by_cases h : i=a
      · rw [h,ma]; exact qa
      · rw [other i h]; exact sig i
    · by_cases ia : i=a
      · rw [ia,ma,other j (fun e => ij (ia.trans e.symm))]; exact fun e => miss j e.symm
      by_cases ja : j=a
      · rw [ja,ma,other i ia]; exact miss i
      rw [other i ia,other j ja]
      intro e
      exact (Op606Pure.forces G hp f ij (Ne.symm ia) (Ne.symm ja) (sig i) (sig j) qa e).elim (miss i) (miss j)
  obtain ⟨M,rm,sm,nm⟩:=ind
  apply lose
  apply CopsCanWinFrom.step _ _ M (legal M sm)
  intro q mq
  by_cases caught : Op606Train.covered G M q
  · exact Op606Rotation.covered_win caught
  have rq:=mq.resolve_left (fun eq => caught ⟨0,.inr (eq ▸ (rm 0).symm)⟩)
  obtain ⟨a,qa⟩:=pure q rq
  obtain ⟨b,c,ab,ac,bc⟩:=three a
  let N:=Function.update M c r
  have rr : N c=r := Function.update_self ..
  have aa : N a=M a := Function.update_of_ne ac _ _
  have bb : N b=M b := Function.update_of_ne bc _ _
  apply CopsCanWinFrom.step _ _ N
  · intro i; by_cases ic : i=c
    · subst i; exact .inr (by rw [rr]; exact (rm c).symm)
    · exact .inl (Function.update_of_ne ic _ _)
  intro z mv; apply Op606Rotation.covered_win
  rcases mv with stay|qz
  · exact ⟨c,.inr (by rw [rr,stay]; exact rq)⟩
  have missing (i) : ¬G.Adj (M i) q := fun e => caught ⟨i,.inr e⟩
  rcases Op606Pure.finish G hp f ab (Ne.symm ac) (Ne.symm bc) (fun i => (far i).2) (sm a) qa (sm b)
      (rm _) rq (rm _) (missing _) (nm a b ab) (fun e => missing b e.symm) qz with h|h|h
  · exact ⟨a,.inr (aa ▸ h)⟩
  · exact ⟨b,.inr (bb ▸ h)⟩
  · exact ⟨c,.inr (rr ▸ h)⟩
