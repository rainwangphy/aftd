import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenCycleNearSaturationAntipodalDistance
import AFTD.Kb.Tcs.SupertokenWalkForgetLastTokens
import AFTD.Kb.Tcs.SupertokenGraphSimultaneousCyclicUnitShift
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.M
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# supertoken_cycle_capacity_two_antipodal_upper_bound

Topic: graphs   Node: ea965e0c9777

Provenance: original. Related work: Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

Let m and k be natural numbers with m at least one and k strictly less than 2(2m+1). On the cycle graph on Fin (2m+1), let x and y be configurations of k distinguishable labels, each site containing at most two labels. Suppose that for every label its two sites have cycle distance exactly m. There exists a walk from x to y in the capacity-two supertoken graph of length at most k times m plus floor(k/4) if k is at most 4m, and of length at most k times m if k is greater than 4m.
-/

open SimpleGraph Finset Fin.CommRing
namespace TokenCycleLayers
variable {n k s m : ℕ} [NeZero n]
private abbrev C := TokenCycleBalanced.C
private abbrev thin (A : Finset (Fin k)) (x : Fin k→Fin n) :=
  ∀ v, TokenCycleBalanced.pop A x v ≤ 1
private theorem addPop (I J : Finset (Fin k)) (x : Fin k→Fin n) (v : Fin n) (d : Disjoint I J) :
    TokenCycleBalanced.pop (I ∪ J) x v = TokenCycleBalanced.pop I x v+TokenCycleBalanced.pop J x v := by
  classical
  rw [TokenCycleBalanced.pop,filter_union,card_union_of_disjoint]
  exact d.mono (filter_subset _ _) (filter_subset _ _)

private theorem parts (m k : ℕ) (x y : C (2*m+1) k 2) (A : Finset (Fin k))
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1))) :
    ∃ L : Finset (Fin k), thin L x.val ∧ thin L y.val ∧
      thin (univ \ L) x.val ∧ thin (univ \ L) y.val := by
  classical
  let B := univ \ A
  let P := TokenCycleBalanced.pop A x.val
  let Q := TokenCycleBalanced.pop B x.val
  obtain ⟨U,uA,cU,-⟩ := TokenCycleBalanced.select A x.val (fun _ => 0)
    (fun v => min (P v) 1) (fun v => min_le_left _ _)
  obtain ⟨W,wB,cW,-⟩ := TokenCycleBalanced.select B x.val (fun _ => 0)
    (fun v => min (Q v) 1) (fun v => min_le_left _ _)
  let L := U ∪ (B \ W)
  let R := (A \ U) ∪ W
  have compl : univ \ L = R := by
    ext i
    have hU : i∈U → i∈A := fun h => uA h
    have hW : i∈W → i∉A := fun h => (mem_sdiff.mp (wB h)).2
    simp only [L,R,B,mem_sdiff,mem_union,mem_univ,true_and]
    tauto
  have d1 : Disjoint U (B \ W) := disjoint_left.mpr fun i iu ib =>
    (mem_sdiff.mp (mem_sdiff.mp ib).1).2 (uA iu)
  have d2 : Disjoint (A \ U) W := disjoint_left.mpr fun i ia iw =>
    (mem_sdiff.mp (wB iw)).2 (mem_sdiff.mp ia).1
  have vu (v) := TokenCycleBalanced.splitPop A U uA x.val v
  have vw (v) := TokenCycleBalanced.splitPop B W wB x.val v
  have num {p q a b c d : ℕ} (h : p+q ≤ 2) (ha : a=min p 1) (hb : b=min q 1)
      (hc : a+c=p) (hd : b+d=q) : a+d ≤ 1 ∧ c+b ≤ 1 := by omega
  have row (v) : P v+Q v ≤ 2 :=
    (TokenCycleBalanced.splitPop univ A (subset_univ _) x.val v) ▸ x.property v
  have col (v w : Fin (2*m+1)) (h : w=v+1) : P w+Q v ≤ 2 := by
    subst w
    obtain ⟨hp,hq⟩ := TokenCycleBalanced.counts_at_goal x y A pos neg v
    change TokenCycleBalanced.pop A x.val _ + TokenCycleBalanced.pop B x.val _ ≤ 2
    rw [←hp,←hq,TokenCycleBalanced.splitPop univ A (subset_univ _)]
    exact y.property _
  have start (v) : TokenCycleBalanced.pop L x.val v ≤ 1 ∧ TokenCycleBalanced.pop R x.val v ≤ 1 := by
    rw [show L=U∪(B \ W) from rfl,show R=(A \ U)∪W from rfl,addPop _ _ _ _ d1,addPop _ _ _ _ d2]
    exact num (row v) (cU v) (cW v) (vu v) (vw v)
  have finish (v : Fin (2*m+1)) : TokenCycleBalanced.pop L y.val v ≤ 1 ∧ TokenCycleBalanced.pop R y.val v ≤ 1 := by
    let b : Fin (2*m+1) := -(m:Fin (2*m+1))
    have back (i : Fin k) (ib : i∈B) : y.val i=x.val i+b := by
      simpa [b,sub_eq_add_neg] using neg i (mem_sdiff.mp ib).2
    have ee : v-(m:Fin (2*m+1))=(v-b)+1 := by
      have := TokenCycleBalanced.oddshift m
      dsimp [b]
      linear_combination this
    rw [show L=U∪(B \ W) from rfl,show R=(A \ U)∪W from rfl,addPop _ _ _ _ d1,addPop _ _ _ _ d2,
      transport U _ _ _ (fun i hi => pos i (uA hi)),
      transport (B \ W) _ _ _ (fun i hi => back i (mem_sdiff.mp hi).1),
      transport (A \ U) _ _ _ (fun i hi => pos i (mem_sdiff.mp hi).1),
      transport W _ _ _ (fun i hi => back i (wB hi))]
    exact num (col _ _ ee) (cU _) (cW _) (vu _) (vw _)
  exact ⟨L,fun v => (start v).1,fun v => (finish v).1,compl ▸ (fun v => (start v).2),
    compl ▸ (fun v => (finish v).2)⟩

end TokenCycleLayers

open Finset SimpleGraph Fin.CommRing
namespace TokenCycleLayers
variable {n k s m : ℕ} [NeZero n]
private def ghosts (D : Finset (Fin n)) (i : Fin D.card) : Fin n := (D.orderIsoOfFin rfl i).val
private theorem ghostPop (D : Finset (Fin n)) (v : Fin n) :
    TokenCycleBalanced.pop univ (ghosts D) v = if v∈D then 1 else 0 := by
  classical
  by_cases hv : v∈D
  · let j := (D.orderIsoOfFin rfl).symm ⟨v,hv⟩
    have h (i : Fin D.card) : ghosts D i=v ↔ i=j := by
      constructor
      · intro e; apply (D.orderIsoOfFin rfl).injective
        simpa [j] using (show D.orderIsoOfFin rfl i=⟨v,hv⟩ from Subtype.ext e)
      · rintro rfl; simp [j,ghosts]
    simp [TokenCycleBalanced.pop,h,hv,filter_eq',filter_eq]
  · have h (i : Fin D.card) : ghosts D i≠v := fun e => hv (e ▸ (D.orderIsoOfFin rfl i).property)
    simp [TokenCycleBalanced.pop,h,hv,filter_eq',filter_eq]

private theorem augPop {d : ℕ} (x : Fin k→Fin n) (g : Fin d→Fin n) (v : Fin n) :
    TokenCycleBalanced.pop univ (Fin.addCases x g) v =
      TokenCycleBalanced.pop univ x v+TokenCycleBalanced.pop univ g v := by
  simp only [TokenCycleBalanced.pop,card_filter]
  rw [Fin.sum_univ_add]; simp

private theorem carrier (m k : ℕ) (hm : 1 ≤ m) (hk : k < (2*m+1)*2) (x y : C (2*m+1) k 2)
    (A L : Finset (Fin k))
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (lX : thin L x.val) (mX : thin (univ \ L) x.val) (mY : thin (univ \ L) y.val)
    (short : (univ \ L).card < 2*m+1) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y,
      p.length ≤ k*m+(L \ A).card := by
  classical
  let M := univ \ L
  let D := univ.filter fun v => TokenCycleBalanced.pop L x.val v=0
  let d := D.card
  let g : Fin d→Fin (2*m+1) := ghosts D
  let g' (i : Fin d) := g i+(m:Fin (2*m+1))
  let t (i : Fin k) := if i∈L then x.val i+(m:Fin (2*m+1)) else y.val i
  have cover (v : Fin (2*m+1)) : TokenCycleBalanced.pop L x.val v+TokenCycleBalanced.pop univ g v=1 := by
    rw [show g=ghosts D from rfl,ghostPop]
    have atMost := lX v
    by_cases none : TokenCycleBalanced.pop L x.val v=0
    · have vd : v∈D := mem_filter.mpr ⟨mem_univ _,none⟩
      rw [if_pos vd,none]
    · have vd : v∉D := fun hv => none (mem_filter.mp hv).2
      rw [if_neg vd,add_zero]
      exact le_antisymm atMost (by omega)
  have size : k+d < (2*m+1)*2 := by
    have e := calc
      L.card+d = ∑ v, (TokenCycleBalanced.pop L x.val v+TokenCycleBalanced.pop univ g v) := by
        rw [sum_add_distrib,sumPop,sumPop,card_univ,Fintype.card_fin]
      _ = 2*m+1 := by simp [cover]
    have f := card_sdiff_add_card_eq_card (subset_univ L)
    simp only [card_univ,Fintype.card_fin] at f
    omega
  have Ltarget (v : Fin (2*m+1)) : TokenCycleBalanced.pop L t v=
      TokenCycleBalanced.pop L x.val (v-(m:Fin (2*m+1))) :=
    transport L _ _ _ (fun i hi => by simp [t,hi]) v
  have Mtarget (v : Fin (2*m+1)) : TokenCycleBalanced.pop M t v=TokenCycleBalanced.pop M y.val v := by
    apply congrArg Finset.card; ext i
    by_cases hi : i∈M
    · have h := (mem_sdiff.mp hi).2; simp [hi,t,h]
    · simp [hi]
  have dtarget (v : Fin (2*m+1)) : TokenCycleBalanced.pop univ g' v=
      TokenCycleBalanced.pop univ g (v-(m:Fin (2*m+1))) := transport _ _ _ _ (by simp [g']) v
  let X : C (2*m+1) (k+d) 2 := ⟨Fin.addCases x.val g,fun v => by
    rw [show (univ.filter fun i => Fin.addCases x.val g i=v).card=_ from augPop x.val g v,
      ←TokenCycleBalanced.splitPop univ L (subset_univ _) x.val v]
    have := cover v; have := mX v; omega⟩
  have finCap (v : Fin (2*m+1)) : TokenCycleBalanced.pop univ (Fin.addCases t g') v ≤ 2 := by
    rw [augPop,←TokenCycleBalanced.splitPop univ L (subset_univ _) t v,Ltarget,Mtarget,dtarget]
    have a := cover (v-(m:Fin (2*m+1))); have b : TokenCycleBalanced.pop M y.val v ≤ 1 := mY v
    change TokenCycleBalanced.pop L x.val _+TokenCycleBalanced.pop M y.val _+_ ≤ 2; omega
  let Y : C (2*m+1) (k+d) 2 := ⟨Fin.addCases t g',finCap⟩
  let z : C (2*m+1) k 2 := ⟨t,fun v => by have e := finCap v; rw [augPop] at e; exact (Nat.le_add_right _ _).trans e⟩
  let S := univ.filter (Fin.addCases (fun i => i∈A ∨ i∈L) (fun _ : Fin d => True))
  have real (i : Fin k) : Fin.castAdd d i∈S ↔ i∈A ∨ i∈L := by simp [S]
  have ghost (j : Fin d) : Fin.natAdd k j∈S := by simp [S]
  have source (v : Fin (2*m+1)) : 1 ≤ TokenCycleBalanced.pop S X.val v := by
    let U := univ.filter fun i => i∈A ∨ i∈L
    have sub : L⊆U := fun i h => mem_filter.mpr ⟨mem_univ _,Or.inr h⟩
    have inc := card_le_card (filter_subset_filter (fun i => x.val i=v) sub)
    have e : TokenCycleBalanced.pop S X.val v =
        TokenCycleBalanced.pop U x.val v+TokenCycleBalanced.pop univ g v := by
      simp only [TokenCycleBalanced.pop,S,U,filter_filter,card_filter,Fin.sum_univ_add,X,
        Fin.addCases_left,Fin.addCases_right,true_and]
    rw [e]
    change TokenCycleBalanced.pop L x.val v ≤ TokenCycleBalanced.pop U x.val v at inc
    have := cover v
    omega
  have bound (v : Fin (2*m+1)) : TokenCycleBalanced.pop S X.val v ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (X.property v)
  have pk (v : Fin (2*m+1)) : TokenCycleBalanced.pop (univ \ S) X.val v < 2 := by
    have e := TokenCycleBalanced.splitPop univ S (subset_univ _) X.val v
    have cap : TokenCycleBalanced.pop univ X.val v ≤ 2 := X.property v; have := source v; omega
  obtain ⟨w,len⟩ := TokenCycleBalanced.balanced hm size X Y S 2 (by
    intro i hi
    induction i using Fin.addCases with
    | left l =>
      rcases (real l).mp hi with la|ll
      · by_cases h : l∈L <;> simp [Y,X,t,h,pos l la]
      · simp [Y,X,t,ll]
    | right l => simp [Y,X,g']) (by
    intro i ni
    induction i using Fin.addCases with
    | left l =>
      have h := mt (real l).mpr ni
      simp only [not_or] at h
      simp [Y,X,t,h.2,neg l h.1]
    | right l => exact (ni (ghost l)).elim) (fun v => ⟨bound v,by
      have := source v; have := source (v+1); omega⟩) pk
  obtain ⟨q,hq⟩ := supertoken_walk_forget_last_tokens (cycleGraph (2*m+1)) cycleGraph_connected x z X Y
    (by simp [X]) (by simp [Y,z]) w
  have far (i : Fin d) : (cycleGraph (2*m+1)).dist (X.val (Fin.natAdd k i)) (Y.val (Fin.natAdd k i))=m := by
    apply (odd_cycle_farthest_vertices_and_adjacency m hm _ _).2.2.mpr
    left
    have c : (⟨m,by omega⟩ : Fin (2*m+1))=(m:Fin (2*m+1)) :=
      Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
    simp [X,Y,g',c]
  simp only [far,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,len,Nat.add_mul] at hq
  norm_cast at hq
  obtain ⟨r,hr⟩ := TokenCycleBalanced.stepP (by omega) hk z y (L \ A) (by
    funext i
    by_cases ll : i∈L <;> by_cases aa : i∈A <;> simp [TokenCycleBalanced.mv,z,t,ll,aa]
    all_goals first | exact pos i aa | simpa [sub_eq_add_neg,TokenCycleBalanced.oddshift,add_assoc] using neg i aa)
  refine ⟨q.append r,?_⟩
  rw [Walk.length_append,hr]; omega
end TokenCycleLayers

open Finset SimpleGraph Fin.CommRing
namespace TokenCycleLayers
private theorem thin_card {k n : ℕ} [NeZero n] (L : Finset (Fin k)) (x : Fin k→Fin n) (h : thin L x) :
    L.card ≤ n := by
  rw [←sumPop L x]
  simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => h v)
private theorem fullSites {k n : ℕ} [NeZero n] (L : Finset (Fin k)) (x : Fin k→Fin n)
    (h : thin L x) (full : L.card=n) (v : Fin n) : TokenCycleBalanced.pop L x v=1 := by
  have sum := sumPop L x
  by_contra ne
  have strict := sum_lt_sum (s := (univ : Finset (Fin n)))
    (g := fun _ => (1:ℕ)) (fun u _ => h u) ⟨v,mem_univ _,lt_of_le_of_ne (h v) ne⟩
  simp [sum,full] at strict
private theorem uniform (m k : ℕ) (x y : C (2*m+1) k 2) (A L : Finset (Fin k))
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (sx : thin L x.val) (sy : thin L y.val) (full : L.card=2*m+1) :
    L⊆A ∨ Disjoint L A := by
  classical
  let U := L∩A
  let D := L \ U
  let P := TokenCycleBalanced.pop U x.val
  let Q := TokenCycleBalanced.pop D x.val
  have sub : U⊆L := inter_subset_left
  have row (v) : P v+Q v=1 :=
    (TokenCycleBalanced.splitPop L U sub x.val v).trans (fullSites L x.val sx full v)
  have col (v : Fin (2*m+1)) : P (v+1)+Q v=1 := by
    let w := v+(m:Fin (2*m+1))+1
    have e := (TokenCycleBalanced.splitPop L U sub y.val w).trans (fullSites L y.val sy full w)
    have a : w-m=v+1 := by dsimp [w]; abel
    have b : w-(-(m:Fin (2*m+1)))=v := by
      dsimp [w]
      have := TokenCycleBalanced.oddshift m
      linear_combination -this
    rw [transport U _ _ _ (fun i h => pos i (mem_inter.mp h).2),
      transport D _ _ (-(m:Fin (2*m+1))) (fun i h => by
        have nd : i∉A := fun a => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,a⟩)
        simpa [sub_eq_add_neg] using neg i nd),a,b] at e
    exact e
  have cst (v) : P v=P 0 := TokenCycleBalanced.cycPlus (fun u => P u=P 0) (by
    intro u hu
    have := row u; have := col u; omega) ⟨0,rfl⟩ v
  by_cases empty : P 0=0
  · right
    apply Finset.disjoint_left.mpr
    intro i il ia
    have inF : i∈U.filter (fun j => x.val j=x.val i) := mem_filter.mpr ⟨mem_inter.mpr ⟨il,ia⟩,rfl⟩
    have h : 0 < P (x.val i) := card_pos.mpr ⟨i,inF⟩
    rw [cst,empty] at h
    omega
  · left
    intro i il
    by_contra na
    have inF : i∈D.filter (fun j => x.val j=x.val i) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨il,fun a => na (mem_inter.mp a).2⟩,rfl⟩
    have h : 0 < Q (x.val i) := card_pos.mpr ⟨i,inF⟩
    have := row (x.val i); have := cst (x.val i)
    omega
private theorem eitherDir (m k : ℕ) (hm : 1 ≤ m) (hk : k < (2*m+1)*2) (x y : C (2*m+1) k 2)
    (A L : Finset (Fin k)) (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (lx : thin L x.val) (ly : thin L y.val) (mx : thin (univ \ L) x.val) (my : thin (univ \ L) y.val)
    (sh : (univ \ L).card < 2*m+1) (fee : ℕ) (ok : (L\A).card ≤ fee ∨ (L∩A).card ≤ fee) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y, p.length ≤ k*m+fee := by
  classical
  rcases ok with h|h
  · obtain ⟨p,hp⟩ := carrier m k hm hk x y A L pos neg lx mx my sh
    exact ⟨p,by omega⟩
  · let B := univ \ A
    obtain ⟨p,hp⟩ := carrier m k hm hk y x B L (fun i hi => by rw [neg i (mem_sdiff.mp hi).2,sub_add_cancel])
      (fun i ni => by have ia : i∈A := by simpa [B] using ni
                      rw [pos i ia,add_sub_cancel_right]) ly my mx sh
    have eq : L\B=L∩A := by ext i; simp [B]
    rw [eq] at hp
    exact ⟨p.reverse,by rw [Walk.length_reverse]; omega⟩
private theorem capTwo (m k : ℕ) (hm : 1 ≤ m) (hk : k < (2*m+1)*2) (x y : C (2*m+1) k 2)
    (A : Finset (Fin k)) (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1))) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y,
       p.length ≤ k*m+(if k ≤ 4*m then k/4 else 0) := by
  classical
  by_cases sparse : k ≤ 4*m
  · rw [if_pos sparse]
    obtain ⟨L,lx,ly,mx,my⟩ := parts m k x y A pos neg
    have cheap (S : Finset (Fin k)) (h : 2*S.card ≤ k) : (S\A).card ≤ k/4 ∨ (S∩A).card ≤ k/4 := by
      have e := card_sdiff_add_card_inter S A
      omega
    have layer (S : Finset (Fin k)) (sx : thin S x.val) (sy : thin S y.val)
        (tx : thin (univ\S) x.val) (ty : thin (univ\S) y.val) (h : S.card ≤ (univ\S).card) :
        ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y,p.length ≤ k*m+k/4 := by
      let T := univ \ S
      have count := card_sdiff_add_card_eq_card (subset_univ S)
      simp only [card_univ,Fintype.card_fin] at count
      have bound := thin_card T x.val tx
      by_cases full : T.card=2*m+1
      · have eq : univ\T=S := by ext i; simp [T]
        have sh : (univ\T).card < 2*m+1 := by rw [eq]; dsimp [T] at full; omega
        have u := uniform m k x y A T pos neg tx ty full
        apply eitherDir m k hm hk x y A T pos neg tx ty (eq ▸ sx) (eq ▸ sy) sh
        rcases u with incl|dis
        · left; simp [sdiff_eq_empty_iff_subset.mpr incl]
        · right; simp [disjoint_iff_inter_eq_empty.mp dis]
      · apply eitherDir m k hm hk x y A S pos neg sx sy tx ty (lt_of_le_of_ne bound full) _ (cheap _ (by omega))
    by_cases lc : L.card ≤ (univ\L).card
    · exact layer L lx ly mx my lc
    · let R := univ\L
      have cc : univ\R=L := by ext i; simp [R]
      exact layer R mx my (cc ▸ lx) (cc ▸ ly) (by rw [cc]; dsimp [R]; omega)
  · rw [if_neg sparse,add_zero]
    obtain ⟨p,hp⟩ := TokenHalf.denseHalf hm hk (by omega) x y A pos neg
    exact ⟨p,hp.le⟩
end TokenCycleLayers

theorem supertoken_cycle_capacity_two_antipodal_upper_bound (m k : ℕ) (hm : 1 ≤ m) (hk : k < (2*m+1)*2)
    (x y : {g : Fin k → Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ 2})
    (far : ∀ i, (SimpleGraph.cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x y,
      p.length ≤ k*m+(if k ≤ 4*m then k/4 else 0) := by
  classical
  let A := univ.filter (fun i => y.val i=x.val i+(m:Fin (2*m+1)))
  apply TokenCycleLayers.capTwo m k hm hk x y A (fun i h => (mem_filter.mp h).2)
  intro i na
  have e := (odd_cycle_farthest_vertices_and_adjacency m hm _ _).2.2.mp (far i)
  have c : (⟨m,by omega⟩ : Fin (2*m+1))=(m:Fin (2*m+1)) :=
    Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
  rw [c] at e
  rcases e with a|a
  · exact False.elim (na (mem_filter.mpr ⟨mem_univ _,a⟩))
  · simpa [sub_eq_add_neg,TokenCycleBalanced.oddshift,add_assoc] using a
