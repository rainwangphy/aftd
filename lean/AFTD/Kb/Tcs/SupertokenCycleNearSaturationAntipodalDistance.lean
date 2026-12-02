import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.CyclicTwoStreamCapacityDeficitBound
import AFTD.Kb.Tcs.SupertokenGraphWalkCoordinateLowerBound
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.F
import AFTD.Kb.GameTheoryEconomics.Deficit
import AFTD.Kb.Tcs.V

/-!
# supertoken_cycle_near_saturation_antipodal_distance

Topic: graphs   Node: 1955f7e61220

Provenance: original. Related work: Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

For every choice of natural numbers m, k and s with m at least one, s at least two, k strictly less than (2m+1)s, and 2((2m+1)s−k) at most s, consider the cycle graph on Fin (2m+1). Let x and y be any two configurations of k distinct labels with at most s labels per site. If each label is at base cycle distance exactly m from its target, then the graph distance between x and y in the capacity-s supertoken graph on that cycle is exactly k times m.
-/

open SimpleGraph Finset Fin.CommRing
namespace TokenHalf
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
    (a : ℕ) (outside : ∀v,TokenCycleBalanced.pop (univ\T) y v+a ≤ s) :
    supertoken_graph G T.card a →g supertoken_graph G k s where
  toFun u := ⟨fill T y u.val,fun v => by
    have e := fullCount T y u.val v
    have h := outside v
    have cap : TokenCycleBalanced.pop univ u.val v ≤ a := u.property v
    change TokenCycleBalanced.pop univ (fill T y u.val) v ≤ s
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
    (direction : sg=1 ∨ sg= -1) (c : ℕ) (once : ∀v,TokenCycleBalanced.pop L x.val v=c) (m : ℕ) :
    ∃ z : C n k s, (∀i, z.val i=if i∈L then x.val i+(m:Fin n)*sg else x.val i) ∧
      ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x z, p.length=m*L.card := by
  classical
  induction m with
  | zero => exact ⟨x,by simp, .nil,by simp⟩
  | succ m ih =>
    obtain ⟨t,pos,p,hp⟩ := ih
    have remain (v : Fin n) : TokenCycleBalanced.pop L t.val v=c := by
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
open TokenCycleBalanced (pop splitPop)
private theorem picked (T U : Finset (Fin k)) (sub : U⊆T) (z : Fin k→Fin n) (v : Fin n) :
    pop (univ.filter fun j => ix T j∈U) (fun j => z (ix T j)) v=pop U z v := by
  classical
  let F := (univ.filter fun j => ix T j∈U).filter fun j => z (ix T j)=v
  have eq : F.map (ix T).toEmbedding=U.filter fun i => z i=v := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
    · intro hi
      let j := (T.orderIsoOfFin rfl).symm ⟨i,sub (mem_filter.mp hi).1⟩
      have h : ix T j=i := by simp [j,ix,←Finset.coe_orderIsoOfFin_apply]
      exact mem_map.mpr ⟨j,by simpa [F,h] using hi,h⟩
  exact (card_map _).symm.trans (congrArg card eq)
private theorem saturated (T : Finset (Fin k)) (z : Fin k→Fin n) (a : ℕ)
    (cap : ∀ v,pop T z v ≤ a) (full : n*a ≤ T.card) (v : Fin n) : pop T z v=a := by
  by_contra ne
  have h : (∑ u,pop T z u) < ∑ u : Fin n,a := sum_lt_sum (fun u _ => cap u)
    ⟨v,mem_univ _,lt_of_le_of_ne (cap v) ne⟩
  rw [TokenCycleLayers.sumPop] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have less : T.card < n*a := by exact_mod_cast h
  omega
private theorem part {m k s a : ℕ} (hm : 1 ≤ m) (hk : k < (2*m+1)*s) (x z : C (2*m+1) k s)
    (T U : Finset (Fin k)) (sub : U⊆T) (sx : ∀v,pop T x.val v ≤ a) (sz : ∀v,pop T z.val v ≤ a)
    (out : ∀v,pop (univ\T) x.val v+a ≤ s) (fixed : ∀i∉T,z.val i=x.val i)
    (pos : ∀i∈U,z.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀i∈T\U,z.val i=x.val i-(m:Fin (2*m+1)))
    (plenty : ∀v,a ≤ 2*pop U x.val v) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k s).Walk x z,p.length=T.card*m := by
  classical
  by_cases spare : T.card < (2*m+1)*a
  · let x1 : C (2*m+1) T.card a := ⟨fun j => x.val (ix T j),fun v => (subCount T x.val v).le.trans (sx v)⟩
    let z1 : C (2*m+1) T.card a := ⟨fun j => z.val (ix T j),fun v => (subCount T z.val v).le.trans (sz v)⟩
    let F := univ.filter fun j => ix T j∈U
    have ct (v) : pop F x1.val v=pop U x.val v := picked T U sub x.val v
    have cc (v) := (splitPop univ F (subset_univ F) x1.val v).le.trans (x1.property v)
    obtain ⟨p,hp⟩ := supertoken_cycle_balanced_antipodal_routing m T.card a a hm spare x1 z1 F
      (fun j hj => pos _ (mem_filter.mp hj).2) (fun j hj => neg _ (mem_sdiff.mpr ⟨T.orderEmbOfFin_mem rfl j,by simpa [F] using hj⟩))
      (fun v => by
        have bound := cc v
        have v0 := plenty v; have v1 := plenty (v+1)
        change pop F x1.val v ≤ a ∧ a ≤ pop F x1.val v+pop F x1.val (v+1)
        simp only [ct] at bound ⊢; omega)
      (fun v => by
        have h := cc v; have t := plenty v
        rw [ct] at h
        change pop (univ\F) x1.val v < a
        by_cases zero : a=0
        · simp [zero] at spare
        · omega)
    let g := liftHom (cycleGraph (2*m+1)) T x.val a out
    have left : g x1=x := Subtype.ext (funext fun i => by
      change fill T x.val x1.val i=x.val i
      by_cases hi : i∈T
      · simp [fill,hi,x1,ix,←Finset.coe_orderIsoOfFin_apply]
      · simp [fill,hi])
    have right : g z1=z := Subtype.ext (funext fun i => by
      change fill T x.val z1.val i=z.val i
      by_cases hi : i∈T
      · simp [fill,hi,z1,ix,←Finset.coe_orderIsoOfFin_apply]
      · simp [fill,hi,fixed i hi])
    exact ⟨(p.map g).copy left right,by simpa using hp⟩
  · let D := T\U
    have row (v) : pop U x.val v+pop D x.val v=a :=
      (splitPop T U sub x.val v).trans (saturated T x.val a sx (by omega) v)
    have col (v : Fin (2*m+1)) : pop U x.val (v+1)+pop D x.val v=a := by
      let w := v+(m:Fin (2*m+1))+1
      have e := (splitPop T U sub z.val w).trans (saturated T z.val a sz (by omega) w)
      have e1 : w-m=v+1 := by dsimp [w]; abel
      have e2 : w-(-(m:Fin (2*m+1)))=v := by dsimp [w]; have := TokenCycleBalanced.oddshift m; linear_combination -this
      rw [TokenCycleLayers.transport U _ _ _ pos,TokenCycleLayers.transport D _ _ (-(m:Fin (2*m+1)))
        (fun i hi => by simpa [sub_eq_add_neg] using neg i hi),e1,e2] at e
      exact e
    have pu (v) : pop U x.val v=pop U x.val 0 := TokenCycleBalanced.cycPlus (fun t => pop U x.val t=pop U x.val 0) (by
      intro w h; have := row w; have := col w; omega) ⟨0,rfl⟩ v
    have pd (v) : pop D x.val v=pop D x.val 0 := by have := row v; have := row 0; have := pu v; omega
    obtain ⟨u,hu,p,hp⟩ := rotate (by omega) hk x U 1 (Or.inl rfl) _ pu m
    have ud (v) : pop D u.val v=pop D x.val 0 := by
      have same : ∀ i∈D,u.val i=x.val i := by intro i hi; simp [hu i,(mem_sdiff.mp hi).2]
      rw [show pop D u.val v=pop D x.val v by
        apply congrArg card; ext i; by_cases h : i∈D <;> simp [h,same i]]
      exact pd v
    obtain ⟨w,hw,q,hq⟩ := rotate (by omega) hk u D (-1) (Or.inr rfl) _ ud m
    have ew : w=z := Subtype.ext (funext fun i => by
      by_cases h : i∈U
      · have nd : i∉D := fun t => (mem_sdiff.mp t).2 h
        simp [hw i,nd,hu i,h,pos i h]
      · by_cases t : i∈T
        · have d : i∈D := mem_sdiff.mpr ⟨t,h⟩
          simp [hw i,d,hu i,h,neg i d,sub_eq_add_neg]
        · have d : i∉D := fun a => t (mem_sdiff.mp a).1
          simp [hw i,d,hu i,h,fixed i t])
    subst w
    refine ⟨p.append q,?_⟩
    rw [Walk.length_append,hp,hq,←Nat.mul_add]
    have e := card_sdiff_add_card_eq_card sub
    rw [show U.card+D.card=T.card by dsimp [D]; omega,Nat.mul_comm]
private theorem pop_congr (T : Finset (Fin k)) (f g : Fin k→Fin n) (agree : ∀i∈T,f i=g i) (v : Fin n) :
    pop T f v=pop T g v := by
  apply congrArg Finset.card
  ext i
  by_cases h : i∈T
  · simp [h,agree i h]
  · simp [h]
variable {m k s : ℕ}
theorem denseHalf (hm : 1 ≤ m) (hk : k < (2*m+1)*s) (hr : 2*((2*m+1)*s-k) ≤ s)
    (x y : C (2*m+1) k s) (A : Finset (Fin k))
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1))) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k s).Walk x y, p.length=k*m := by
  classical
  let B := univ \ A
  let P := pop A x.val
  let Q := pop B x.val
  have split (v : Fin (2*m+1)) : P v+Q v=pop univ x.val v := splitPop univ A (subset_univ _) _ _
  have row (v : Fin (2*m+1)) : P v+Q v ≤ s := (split v) ▸ x.property v
  have col (v : Fin (2*m+1)) : P (v+1)+Q v ≤ s := by
    obtain ⟨a,b⟩ := TokenCycleBalanced.counts_at_goal x y A pos neg v
    change pop A x.val _+pop B x.val _ ≤ s
    rw [←a,←b,splitPop univ A (subset_univ _)]
    exact y.property _
  obtain ⟨u,_,hu⟩ := exists_min_image (univ : Finset (Fin (2*m+1))) P univ_nonempty
  obtain ⟨w,_,hw⟩ := exists_min_image (univ : Finset (Fin (2*m+1))) Q univ_nonempty
  have pu (v) := hu v (mem_univ v)
  have qw (v) := hw v (mem_univ v)
  have total : ∑ v, (P v+Q v)=k := by
    simp_rw [split]
    simp only [pop,card_filter]
    rw [sum_comm]; simp
  have budget : (∑ v, (s-(P v+Q v)))+k=(2*m+1)*s := by
    rw [←total,←sum_add_distrib]
    have e (v : Fin (2*m+1)) : s-(P v+Q v)+(P v+Q v)=s := Nat.sub_add_cancel (row v)
    simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_cast
  have deficit := cyclic_two_stream_capacity_deficit_bound P Q row col u w
  let a := min (2*P u) (s-Q w)
  let b := s-a
  have mrow := row u
  have qw0 := qw u
  have sizes : a+b=s ∧ P u ≤ a ∧ a ≤ 2*P u ∧ Q w ≤ b ∧ b ≤ 2*Q w := by
    dsimp [a,b]; omega
  obtain ⟨U,us,uc,_⟩ := TokenCycleBalanced.select A x.val (fun _ => 0) (fun v => min (P v) a)
    (fun v => min_le_left _ _)
  obtain ⟨V,vs,vc,_⟩ := TokenCycleBalanced.select B x.val (fun _ => 0) (fun v => Q v-b)
    (fun v => Nat.sub_le _ _)
  let T := U∪V
  let W := univ\T
  let R := B\V
  have dis (i) (iv : i∈V) : i∉U := fun iu => (mem_sdiff.mp (vs iv)).2 (us iu)
  have ut : U⊆T := subset_union_left
  have vt : T\U=V := by
    ext i; constructor
    · intro h; exact (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
    · intro h; exact mem_sdiff.mpr ⟨mem_union_right _ h,dis i h⟩
  have rwsub : R⊆W := by
    intro i hi
    obtain ⟨ib,iv⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun t => (mem_union.mp t).elim (fun h => (mem_sdiff.mp ib).2 (us h)) iv⟩
  have wa (i : Fin k) (hi : i∈W\R) : i∈A := by
    by_contra na
    have nt := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,na⟩,fun iv => nt (mem_union_right U iv)⟩)
  have bounds (z : C (2*m+1) k s)
      (cutU : ∀ v,pop U z.val v=min (pop A z.val v) a)
      (cutV : ∀ v,pop V z.val v=pop B z.val v-b)
      (minU : ∀ v,P u ≤ pop A z.val v) (minV : ∀ v,Q w ≤ pop B z.val v)
      (v : Fin (2*m+1)) :
      pop T z.val v ≤ a ∧ pop W z.val v ≤ b ∧ a ≤ 2*pop U z.val v ∧ b ≤ 2*pop R z.val v := by
    have t := splitPop T U ut z.val v
    rw [vt] at t
    have e := splitPop univ T (subset_univ _) z.val v
    have f := splitPop univ A (subset_univ _) z.val v
    have g := splitPop B V vs z.val v
    change pop T z.val v+pop W z.val v=_ at e
    change pop A z.val v+pop B z.val v=_ at f
    change pop V z.val v+pop R z.val v=_ at g
    have cap : pop univ z.val v ≤ s := z.property v
    have cu := cutU v; have cv := cutV v; have lu := minU v; have lv := minV v
    omega
  have bx := bounds x uc vc pu qw
  have av (i) (h : i∈B) : y.val i=x.val i+(-(m:Fin (2*m+1))) := by
    simpa [sub_eq_add_neg] using neg i (mem_sdiff.mp h).2
  have pc (v) := TokenCycleLayers.transport A x.val y.val (m:Fin (2*m+1)) pos v
  have qc (v) := TokenCycleLayers.transport B x.val y.val (-(m:Fin (2*m+1))) av v
  have by' := bounds y (fun v => by
    rw [TokenCycleLayers.transport U _ _ _ (fun i h => pos i (us h)),pc,uc])
    (fun v => by rw [TokenCycleLayers.transport V _ _ _ (fun i h => av i (vs h)),qc,vc])
    (fun v => by rw [pc]; exact pu _) (fun v => by rw [qc]; exact qw _)
  let f (i : Fin k) := if i∈T then y.val i else x.val i
  have ft (i : Fin k) (hi : i∈T) : f i=y.val i := by simp [f,hi]
  have fw (i : Fin k) (hi : i∈W) : f i=x.val i := by simp [f,(mem_sdiff.mp hi).2]
  have tm (v) := pop_congr T f y.val ft v
  have wm (v) := pop_congr W f x.val fw v
  let z : C (2*m+1) k s := ⟨f,fun v => by
    have e := splitPop univ T (subset_univ _) f v
    change pop T f v+pop W f v=pop univ f v at e
    rw [tm,wm] at e
    have b1 := by' v; have b2 := bx v
    change pop univ f v ≤ s
    omega⟩
  obtain ⟨p,hp⟩ := part hm hk x z T U ut (fun v => (bx v).1) (fun v => (tm v).le.trans (by' v).1)
    (fun v => by have h := (bx v).2.1; change pop W x.val v+a ≤ s; omega)
    (fun i h => fw i (mem_sdiff.mpr ⟨mem_univ _,h⟩))
    (fun i h => (ft i (ut h)).trans (pos i (us h))) (fun i h => by
      have hv : i∈V := vt ▸ h
      exact (ft i (mem_sdiff.mp h).1).trans (neg i (mem_sdiff.mp (vs hv)).2))
    (fun v => (bx v).2.2.1)
  have wc : univ\W=T := by ext i; simp [W]
  obtain ⟨q,hq⟩ := part hm hk y z W R rwsub (fun v => (by' v).2.1) (fun v => (wm v).le.trans (bx v).2.1)
    (fun v => by rw [wc]; have h := (by' v).1; omega)
    (fun i h => ft i (by simpa [W] using h)) (fun i h => by
      rw [show z.val i=x.val i from fw i (rwsub h),neg i (mem_sdiff.mp (mem_sdiff.mp h).1).2,sub_add_cancel])
    (fun i h => by rw [show z.val i=x.val i from fw i (mem_sdiff.mp h).1,pos i (wa i h),add_sub_cancel_right])
    (fun v => (by' v).2.2.2)
  refine ⟨p.append q.reverse,?_⟩
  rw [Walk.length_append,Walk.length_reverse,hp,hq,←Nat.add_mul]
  have t := card_sdiff_add_card_eq_card (subset_univ T)
  simp only [card_univ,Fintype.card_fin] at t
  rw [show T.card+W.card=k by dsimp [W]; omega]
end TokenHalf

theorem supertoken_cycle_near_saturation_antipodal_distance (m k s : ℕ) (hm : 1 ≤ m) (hs : 2 ≤ s)
    (hk : k < (2*m+1)*s) (near : 2*((2*m+1)*s-k) ≤ s)
    (x y : {g : Fin k → Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ s})
    (far : ∀ i, (SimpleGraph.cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m) :
    (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k s).dist x y=k*m := by
  classical
  let A := univ.filter (fun i => y.val i=x.val i+(m:Fin (2*m+1)))
  have pos (i : Fin k) (ia : i∈A) := (mem_filter.mp ia).2
  have neg (i : Fin k) (na : i∉A) : y.val i=x.val i-(m:Fin (2*m+1)) := by
    have e := (odd_cycle_farthest_vertices_and_adjacency m hm (x.val i) (y.val i)).2.2.mp (far i)
    have c : (⟨m,by omega⟩ : Fin (2*m+1))=(m:Fin (2*m+1)) :=
      Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
    rw [c] at e
    rcases e with a|a
    · exact False.elim (na (mem_filter.mpr ⟨mem_univ _,a⟩))
    · simpa [sub_eq_add_neg,TokenCycleBalanced.oddshift,add_assoc] using a
  obtain ⟨p,hp⟩ := TokenHalf.denseHalf hm hk near x y A pos neg
  have upper := SimpleGraph.dist_le p
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have lower := supertoken_graph_walk_coordinate_lower_bound (cycleGraph (2*m+1)) (by
    exact cycleGraph_connected) q
  simp only [far,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  norm_cast at lower
  omega
