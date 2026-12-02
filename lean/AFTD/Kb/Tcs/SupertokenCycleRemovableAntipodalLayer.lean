import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.CyclicTwoStreamCapacityDeficitBound
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency
import AFTD.Kb.Tcs.SupertokenGraphSimultaneousCyclicUnitShift
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# supertoken_cycle_removable_antipodal_layer

Topic: graphs   Node: e3ffef88d5c9

Provenance: original. Related work: Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

Let m, k and s be natural numbers, m at least one and k strictly less than (2m+1)(s+1). Let x and y be configurations of k labelled tokens on the cycle on Fin (2m+1), with capacity s+1. Suppose (2m+1)(s+1)−k plus the number of labels whose base cycle distance between x and y is different from m is strictly less than s+1. There exists a set T of retained labels with |T|+(2m+1)=k. Exactly one discarded label occupies each site in x, and exactly one occupies each site in y. All the discarded labels move by the same cyclic displacement, either +m for all of them or −m for all of them, and each has base cycle distance m. Listing T in increasing label order gives configurations a and b with capacity s and coordinates obtained by restricting x and y to that list. For every walk from a to b in the capacity-s graph there exists a walk from x to y in the capacity-(s+1) graph with length exactly (2m+1)m plus the length of that reduced walk.
-/

open SimpleGraph Finset Fin.CommRing
namespace TokenCyclePeel
variable {k n s : ℕ} [NeZero n]
private abbrev C := TokenCycleBalanced.C
private abbrev ix (T : Finset (Fin k)) := T.orderEmbOfFin rfl
private theorem subCount (T : Finset (Fin k)) (x : Fin k→Fin n) (v : Fin n) :
    TokenCycleBalanced.pop univ (fun i => x (ix T i)) v = TokenCycleBalanced.pop T x v := by
  classical
  let F := univ.filter fun i => x (ix T i)=v
  have e : F.map (ix T).toEmbedding=T.filter (fun i => x i=v) := by
    ext j
    constructor
    · intro hj; obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨T.orderEmbOfFin_mem rfl i,(mem_filter.mp hi).2⟩
    · intro hj
      let i := (T.orderIsoOfFin rfl).symm ⟨j,(mem_filter.mp hj).1⟩
      have eq : ix T i=j := by simp [ix,i,←Finset.coe_orderIsoOfFin_apply]
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_filter.mp hj).2⟩,eq⟩
  exact (card_map _).symm.trans (congrArg card e)

private def fill (T : Finset (Fin k)) (y : Fin k→Fin n) (u : Fin T.card→Fin n) (i : Fin k) :=
  if h : i∈T then u ((T.orderIsoOfFin rfl).symm ⟨i,h⟩) else y i
private theorem onIx (T : Finset (Fin k)) (y : Fin k→Fin n) (u : Fin T.card→Fin n) (i : Fin T.card) :
    fill T y u (ix T i)=u i := by simp [fill,ix,←Finset.coe_orderIsoOfFin_apply]
private theorem fullCount (T : Finset (Fin k)) (y : Fin k→Fin n) (u : Fin T.card→Fin n) (v : Fin n) :
    TokenCycleBalanced.pop univ (fill T y u) v =
      TokenCycleBalanced.pop univ u v+TokenCycleBalanced.pop (univ\T) y v := by
  rw [←TokenCycleBalanced.splitPop univ T (subset_univ T),←subCount T]
  simp only [onIx]
  apply congrArg (_ + ·)
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_sdiff,mem_univ,true_and]
  by_cases h : i∈T <;> simp [fill,h]
private def liftHom (G : SimpleGraph (Fin n)) (T : Finset (Fin k)) (y : Fin k→Fin n)
    (once : ∀v,TokenCycleBalanced.pop (univ\T) y v=1) :
    supertoken_graph G T.card s →g supertoken_graph G k (s+1) where
  toFun u := ⟨fill T y u.val,fun v => by
    have e := fullCount T y u.val v; rw [once] at e
    have cap : TokenCycleBalanced.pop univ u.val v ≤ s := u.property v
    change TokenCycleBalanced.pop univ (fill T y u.val) v ≤ s+1
    omega⟩
  map_rel' := by
    rintro x z ⟨i,adj,rest⟩
    refine ⟨ix T i,by simpa [onIx] using adj,?_⟩
    intro j ne
    by_cases hj : j∈T
    · let l := (T.orderIsoOfFin rfl).symm ⟨j,hj⟩
      have eq : ix T l=j := by simp [ix,l,←Finset.coe_orderIsoOfFin_apply]
      have li : l≠i := fun h => ne (eq.symm.trans (congrArg (ix T) h))
      change fill T y x.val j=fill T y z.val j
      simpa [fill,hj,l] using rest l li
    · simp [fill,hj]
private theorem rotate {n k s : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : k < n*s)
    (x : C n k s) (L : Finset (Fin k)) (sg : Fin n)
    (direction : sg=1 ∨ sg= -1) (once : ∀v,TokenCycleBalanced.pop L x.val v=1) (m : ℕ) :
    ∃ z : C n k s, (∀i, z.val i=if i∈L then x.val i+(m:Fin n)*sg else x.val i) ∧
      ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x z, p.length=m*L.card := by
  classical
  induction m with
  | zero => exact ⟨x,by simp, .nil,by simp⟩
  | succ m ih =>
    obtain ⟨t,pos,p,hp⟩ := ih
    have remain (v : Fin n) : TokenCycleBalanced.pop L t.val v=1 := by
      rw [TokenCycleLayers.transport L x.val t.val ((m:Fin n)*sg) (fun i hi => by simp [pos i,hi])]
      exact once _
    let next := TokenCycleBalanced.mv L (·+sg) t.val
    have e (v : Fin n) : TokenCycleBalanced.pop univ next v=TokenCycleBalanced.pop univ t.val v := by
      have h := TokenCycleBalanced.shifted univ L (subset_univ _) (·+sg) (·-sg)
        (fun _ _ => eq_sub_iff_add_eq.symm) t.val v
      simpa [remain,next] using h
    let u : C n k s := ⟨next,fun v => (e v).le.trans (t.property v)⟩
    have step : ∃ q : (supertoken_graph (cycleGraph n) k s).Walk t u, q.length=L.card := by
      rcases direction with d|d
      · apply TokenCycleBalanced.stepP hn hk t u L
        simp [u,next,d]
      · apply TokenCycleBalanced.stepM hn hk t u L
        simp [u,next,d,sub_eq_add_neg]
    obtain ⟨q,hq⟩ := step
    refine ⟨u,?_,p.append q,by simp [hp,hq,Nat.succ_mul]⟩
    intro i
    by_cases hi : i∈L <;> simp [u,next,TokenCycleBalanced.mv,hi,pos i,Nat.cast_succ,add_mul,add_assoc]
end TokenCyclePeel
namespace TokenCyclePeel
private theorem existsLane {m k s : ℕ} (hm : 1 ≤ m) (hk : k < (2*m+1)*s)
    (x y : C (2*m+1) k s)
    (budget : ((2*m+1)*s-k)+(univ.filter fun i =>
      (cycleGraph (2*m+1)).dist (x.val i) (y.val i)≠m).card < s) :
    ∃ (L : Finset (Fin k)) (sg : Fin (2*m+1)), (sg=1 ∨ sg= -1) ∧
      (∀v,TokenCycleBalanced.pop L x.val v=1) ∧
      ∀ i∈L, (cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m ∧
        y.val i=x.val i+(m:Fin (2*m+1))*sg := by
  classical
  let E := univ.filter fun i => (cycleGraph (2*m+1)).dist (x.val i) (y.val i)≠m
  let F := univ \ E
  let A := F.filter fun i => y.val i=x.val i+(m:Fin (2*m+1))
  let B := F \ A
  let P := TokenCycleBalanced.pop A x.val
  let Q := TokenCycleBalanced.pop B x.val
  have sa : A⊆F := filter_subset _ _
  have fb (i : Fin k) (hi : i∈F) : (cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m := by
    simpa [F,E] using hi
  have pos (i : Fin k) (hi : i∈A) := (mem_filter.mp hi).2
  have neg (i : Fin k) (hi : i∈B) : y.val i=x.val i-(m:Fin (2*m+1)) := by
    obtain ⟨hf,na⟩ := mem_sdiff.mp hi
    have e := (odd_cycle_farthest_vertices_and_adjacency m hm _ _).2.2.mp (fb i hf)
    have c : (⟨m,by omega⟩ : Fin (2*m+1))=(m:Fin (2*m+1)) :=
      Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
    rw [c] at e
    rcases e with a|a
    · exact (na (mem_filter.mpr ⟨hf,a⟩)).elim
    · simpa [sub_eq_add_neg,TokenCycleBalanced.oddshift,add_assoc] using a
  have cap (z : C (2*m+1) k s) (v) : TokenCycleBalanced.pop F z.val v ≤ s :=
    (card_le_card (filter_subset_filter _ (subset_univ F))).trans (z.property v)
  have row (v) : P v+Q v ≤ s := (TokenCycleBalanced.splitPop F A sa x.val v) ▸ cap x v
  have col (v : Fin (2*m+1)) : P (v+1)+Q v ≤ s := by
    let w := v+(m:Fin (2*m+1))+1
    have e := (TokenCycleBalanced.splitPop F A sa y.val w).le.trans (cap y w)
    have e1 : w-m=v+1 := by dsimp [w]; abel
    have e2 : w-(-(m:Fin (2*m+1)))=v := by dsimp [w]; have := TokenCycleBalanced.oddshift m; linear_combination -this
    rw [TokenCycleLayers.transport A _ _ _ pos,TokenCycleLayers.transport B _ _ (-(m:Fin (2*m+1)))
      (fun i h => by simpa [sub_eq_add_neg] using neg i h),e1,e2] at e
    exact e
  obtain ⟨u,_,hu⟩ := exists_min_image (univ : Finset (Fin (2*m+1))) P univ_nonempty
  obtain ⟨w,_,hw⟩ := exists_min_image (univ : Finset (Fin (2*m+1))) Q univ_nonempty
  have ct : ∑v,(P v+Q v)=F.card := by
    simp_rw [show ∀v,P v+Q v=TokenCycleBalanced.pop F x.val v from fun v => TokenCycleBalanced.splitPop F A sa _ _]
    exact TokenCycleLayers.sumPop F x.val
  have holes : (∑v,(s-(P v+Q v)))+F.card=(2*m+1)*s := by
    rw [←ct,←sum_add_distrib]
    simp only [fun v => Nat.sub_add_cancel (row v),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_cast
  have ec : F.card+E.card=k := by simpa [F] using card_sdiff_add_card_eq_card (subset_univ E)
  have h := cyclic_two_stream_capacity_deficit_bound P Q row col u w
  change (2*m+1)*s-k+E.card < s at budget
  by_cases pu : 0 < P u
  · obtain ⟨L,sl,cl,-⟩ := TokenCycleBalanced.select A x.val (fun _ => 0) (fun _ => 1)
      (fun v => pu.trans_le (hu v (mem_univ _)))
    exact ⟨L,1,Or.inl rfl,cl,fun i hi => ⟨fb i (sa (sl hi)),by simpa using pos i (sl hi)⟩⟩
  · have qw : 0 < Q w := by omega
    obtain ⟨L,sl,cl,-⟩ := TokenCycleBalanced.select B x.val (fun _ => 0) (fun _ => 1)
      (fun v => qw.trans_le (hw v (mem_univ _)))
    exact ⟨L,-1,Or.inr rfl,cl,fun i hi => ⟨fb i (mem_sdiff.mp (sl hi)).1,by simpa [sub_eq_add_neg] using neg i (sl hi)⟩⟩
end TokenCyclePeel

theorem supertoken_cycle_removable_antipodal_layer (m k s : ℕ) (hm : 1 ≤ m) (hk : k < (2*m+1)*(s+1))
    (x y : {g : Fin k → Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ s+1})
    (budget : ((2*m+1)*(s+1)-k)+(Finset.univ.filter fun i =>
      (SimpleGraph.cycleGraph (2*m+1)).dist (x.val i) (y.val i)≠m).card < s+1) :
    ∃ T : Finset (Fin k), T.card+(2*m+1)=k ∧
      (∀ v, ((Finset.univ \ T).filter fun i => x.val i=v).card=1 ∧
        ((Finset.univ \ T).filter fun i => y.val i=v).card=1) ∧
      ((∀ i∉T,y.val i=x.val i+(m:Fin (2*m+1))) ∨
        (∀ i∉T,y.val i=x.val i-(m:Fin (2*m+1)))) ∧
      (∀ i∉T, (SimpleGraph.cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m) ∧
      ∃ a b : {g : Fin T.card→Fin (2*m+1) // ∀v, (Finset.univ.filter fun i => g i=v).card ≤ s},
        (∀ j, a.val j=x.val (T.orderEmbOfFin rfl j) ∧ b.val j=y.val (T.orderEmbOfFin rfl j)) ∧
        ∀ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) T.card s).Walk a b,
          ∃ q : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k (s+1)).Walk x y,
            q.length=(2*m+1)*m+p.length := by
  classical
  obtain ⟨L,sg,sign,cx,goal⟩ := TokenCyclePeel.existsLane hm hk x y budget
  let T := univ \ L
  have cc : univ\T=L := by ext i; simp [T]
  have lc : L.card=2*m+1 := by rw [←TokenCycleLayers.sumPop L x.val]; simp [cx]
  have cy (v) : TokenCycleBalanced.pop L y.val v=1 := by
    rw [TokenCycleLayers.transport L _ _ _ (fun i h => (goal i h).2),cx]
  have cap (z : TokenCyclePeel.C (2*m+1) k (s+1))
      (one : ∀v,TokenCycleBalanced.pop L z.val v=1) (v : Fin (2*m+1)) :
      TokenCycleBalanced.pop univ (fun j => z.val (TokenCyclePeel.ix T j)) v ≤ s := by
    rw [TokenCyclePeel.subCount]
    have e := TokenCycleBalanced.splitPop univ L (subset_univ L) z.val v
    rw [one] at e
    have cap : TokenCycleBalanced.pop univ z.val v ≤ s+1 := z.property v
    change TokenCycleBalanced.pop T z.val v ≤ s
    change 1+TokenCycleBalanced.pop T z.val v=TokenCycleBalanced.pop univ z.val v at e
    omega
  let a : TokenCyclePeel.C (2*m+1) T.card s := ⟨fun j => x.val (TokenCyclePeel.ix T j),cap x cx⟩
  let b : TokenCyclePeel.C (2*m+1) T.card s := ⟨fun j => y.val (TokenCyclePeel.ix T j),cap y cy⟩
  have one (v : Fin (2*m+1)) :
      ((univ \ T).filter fun i => x.val i=v).card=1 ∧ ((univ \ T).filter fun i => y.val i=v).card=1 := by
    rw [cc]
    exact ⟨cx v,cy v⟩
  have direction : (∀ i∉T,y.val i=x.val i+(m:Fin (2*m+1))) ∨
      (∀ i∉T,y.val i=x.val i-(m:Fin (2*m+1))) := by
    rcases sign with h|h
    · left; intro i hi
      simpa [h] using (goal i (by simpa [T] using hi)).2
    · right; intro i hi
      simpa [h,sub_eq_add_neg] using (goal i (by simpa [T] using hi)).2
  refine ⟨T,by simpa [T,←lc] using card_sdiff_add_card_eq_card (subset_univ L),
    one,direction,
    fun i h => (goal i (by simpa [T] using h)).1,a,b,by simp [a,b,TokenCyclePeel.ix],?_⟩
  intro p
  obtain ⟨z,hz,j,jl⟩ := TokenCyclePeel.rotate (by omega) hk x L sg sign cx m
  let g := TokenCyclePeel.liftHom (s:=s) (cycleGraph (2*m+1)) T y.val (fun v => by rw [cc]; exact cy v)
  have A : g a=z := Subtype.ext (funext fun i => by
    change TokenCyclePeel.fill T y.val a.val i=z.val i
    by_cases hi : i∈T
    · have il := (mem_sdiff.mp hi).2
      simp [TokenCyclePeel.fill,hi,a,TokenCyclePeel.ix,←Finset.coe_orderIsoOfFin_apply,hz i,il]
    · have il : i∈L := by simpa [T] using hi
      simp [TokenCyclePeel.fill,hi,hz i,il,(goal i il).2])
  have B : g b=y := Subtype.ext (funext fun i => by
    change TokenCyclePeel.fill T y.val b.val i=y.val i
    by_cases hi : i∈T <;> simp [TokenCyclePeel.fill,hi,b,TokenCyclePeel.ix,←Finset.coe_orderIsoOfFin_apply])
  exact ⟨j.append ((p.map g).copy A B),by simp [jl,lc,Nat.mul_comm]⟩
