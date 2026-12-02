import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleAnonymousDirectedWalkLift
import AFTD.Kb.Tcs.CycleDirectedEdgeQuotasFromEndpointCounts
import AFTD.Kb.Tcs.SupertokenCycleReverseEvenOffsetMeeting
import AFTD.Kb.Tcs.SupertokenCycleSparseDirectionExcessWalk
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.C

/-!
# supertoken_cycle_one_short_sparse_direction_geodesic

Topic: graphs   Node: 8de8c40f6f76

Provenance: helper lemma. Sparse-direction branch of the single-vacancy, one-short reduction for Conjecture 4.5 of arXiv:2611.06275.

On a capacity-two odd cycle with one vacancy and one displacement one edge short of antipodal, if one shortest direction has distinct sources and distinct targets, every prescribed displacement can be realized along a geodesic of total length km−1.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced SparseCycleSchedule SparseCycleTerminal
namespace SparseCycleFlat
variable {n k s : ℕ} [NeZero n]

theorem move_pos (hn : 2 ≤ n) (A : Finset (Fin k)) (x : C n k s) (u : Fin n)
    (hole : Hole x u) (park : ∀ v, pop (univ \ A) x.val v<s) (d : ℕ) :
    ∃ y : C n k s, Trace A x y d 0 ∧ Hole y (u-(d:Fin n)) ∧ ∀ i∉A, y.val i=x.val i := by
  classical
  induction d with
  | zero => exact ⟨x,Trace.nil x,by simpa using hole,by simp⟩
  | succ d ih =>
    obtain ⟨w,tr,hw,ws⟩ := ih
    let v := u-(d:Fin n)-1
    have ne : v≠u-(d:Fin n) := by
      intro eq
      have e : (1:Fin n)=0 := by dsimp [v] at eq; linear_combination -eq
      have := congrArg Fin.val e; rw [TokenCycleFIFO.oneVal hn,Fin.val_zero] at this; omega
    have cap := hw v
    rw [if_neg ne,Nat.add_zero] at cap
    have same : pop (univ \ A) w.val v=pop (univ \ A) x.val v := by
      apply congrArg Finset.card; ext i; by_cases ia : i∈A <;> simp [ia,ws]
    have split := splitPop univ A (subset_univ _) w.val v
    have av := park v
    have live : 0<pop A w.val v := by omega
    obtain ⟨i,hi⟩ := card_pos.mp live
    obtain ⟨ia,iv⟩ := mem_filter.mp hi
    obtain ⟨z,zval,hz,tt⟩ := into_hole A w _ hw i (by simp [dest,ia,iv,v])
    refine ⟨z,by simpa [ia] using append tr tt,?_,?_⟩
    · convert hz using 1; rw [iv]; simp [v,Nat.cast_succ]; abel
    · intro j ja; rw [zval,Function.update_of_ne (show j≠i by intro eq; exact ja (eq ▸ ia)),ws j ja]

theorem full (A : Finset (Fin k)) (x : Fin k→Fin n) (L : ℕ) (cap : ∀ v, pop A x v≤L)
    (size : A.card=n*L) : ∀ v,pop A x v=L := by
  have total : (∑ v, pop A x v)=∑ _ : Fin n,L := by simp [TokenCycleLayers.sumPop,size]
  intro v
  exact (sum_eq_sum_iff_of_le (fun v (_ : v∈(univ:Finset (Fin n))) => cap v)).mp total v (mem_univ v)

theorem gap (A : Finset (Fin k)) (x : Fin k→Fin n) (L : ℕ) (cap : ∀ v, pop A x v≤L)
    (size : A.card+1=n*L) : ∃ u, ∀ v,pop A x v+(if v=u then 1 else 0)=L := by
  classical
  have low : ∃ h, pop A x h<L := by
    by_contra! none
    have bad : n*L ≤ A.card := calc
      n*L = ∑ _ : Fin n, L := by simp
      _ ≤ ∑ v, pop A x v := sum_le_sum (fun v _ => none v)
      _ = A.card := TokenCycleLayers.sumPop A x
    omega
  obtain ⟨h,low⟩ := low
  let f (v : Fin n) := pop A x v+(if v=h then 1 else 0)
  have ub : ∀ v∈univ,f v≤L := by
    intro v _; by_cases hit : v=h
    · subst v; simp [f]; omega
    · simpa [f,hit] using cap v
  have sum' : (∑ v, f v)=∑ _ : Fin n, L := by simp [f,sum_add_distrib,TokenCycleLayers.sumPop,size]
  exact ⟨h,fun v => (sum_eq_sum_iff_of_le ub).mp sum' v (mem_univ v)⟩

theorem massA (A : Finset (Fin k)) (x : Fin k→Fin n) :
    (∑ i∈A, x i)=∑ w, (pop A x w:Fin n)*w := by
  rw [←Finset.sum_fiberwise A x (fun i => x i)]
  apply sum_congr rfl; intro w _
  calc
    _ = ∑ _i ∈ A.filter (fun i => x i=w), w := by apply sum_congr rfl; intro i hi; exact (mem_filter.mp hi).2
    _ = _ := by simp [pop,nsmul_eq_mul]

theorem missing_mass (A : Finset (Fin k)) (x : Fin k→Fin n) (L : ℕ) (u : Fin n)
    (hole : ∀ v,pop A x v+(if v=u then 1 else 0)=L) :
    (∑ i∈A,x i)+u=∑ w : Fin n, (L:Fin n)*w := by
  have one : (∑ w : Fin n, (if w=u then (1:Fin n) else 0)*w)=u := by simp
  rw [massA A x,←one,←sum_add_distrib]
  apply sum_congr rfl; intro w _
  rw [←add_mul]
  have eq := congrArg (fun a : ℕ => (a:Fin n)) (hole w)
  by_cases hit : w=u <;> simpa [hit] using congrArg (·*w) eq

theorem delta (A : Finset (Fin k)) (x y : Fin k→Fin n) (d : Fin k→ℕ)
    (p : ∀ i∈A,y i=x i+(d i:Fin n)) :
    (∑ i∈A,y i)=(∑ i∈A,x i)+((∑ i∈A,d i:ℕ):Fin n) := by
  rw [sum_congr rfl p,sum_add_distrib]; push_cast; rfl

theorem still_count (A : Finset (Fin k)) {x y : Fin k→Fin n} (st : ∀ i∈A,y i=x i)
    (v) : pop A y v=pop A x v := by
  apply congrArg Finset.card; ext i; by_cases ia : i∈A <;> simp [ia,st]

theorem dense (hn : 2 ≤ n) (A : Finset (Fin k)) (L : ℕ) (hL : 0<L) (ls : L<s)
    (x y : C n k s) (u : Fin n) (hole : Hole x u) (p q : ℕ)
    (capX : ∀ v,pop A x.val v≤L) (capY : ∀ v,pop A y.val v≤L)
    (signed : (∑ i∈A,y.val i)=(∑ i∈A,x.val i)+(p:Fin n))
    (size : A.card=n*L ∨ (A.card+1=n*L ∧ n-1≤q)) :
    ∃ z : C n k s, Trace A x z p q ∧ ∀ v,pop A z.val v=pop A y.val v := by
  classical
  rcases size with fullSize|⟨oneSize,enough⟩
  · have fx := full A x.val L capX fullSize
    have fy := full A y.val L capY fullSize
    have pc : (p:Fin n)=0 := by
      rw [massA A x.val,massA A y.val] at signed
      simp only [fx,fy] at signed
      exact (by simpa using (show (∑ w : Fin n, (L:Fin n)*w)+(p:Fin n)=(∑ w : Fin n, (L:Fin n)*w)+0 by simpa using signed.symm) |> add_left_cancel)
    obtain ⟨w,tr,wh,ws⟩ := move_hole hn A x u hole (fun v => lt_of_le_of_lt (capX v) ls) q
    have pw (v) : pop A w.val v=L := (still_count A ws v).trans (fx v)
    let h := u+(q:Fin n)
    have bw (v) : pop (univ \ A) w.val v + (if v=h then 1 else 0)+L=s := by
      have eq := splitPop univ A (subset_univ _) w.val v
      have ho := wh v; rw [pw] at eq; change _ + (if v=h then 1 else 0)=s at ho; omega
    obtain ⟨z,tail,zh,zs⟩ := move_pos hn A w h wh (fun v => by have := bw v; omega) p
    simp only [pc,sub_zero] at zh
    refine ⟨z,by simpa using append tr tail,?_⟩
    intro v
    have fixed := still_count (univ \ A) (fun i hi => zs i (mem_sdiff.mp hi).2) v
    have eq := splitPop univ A (subset_univ _) z.val v
    have eq' := bw v; have ho := zh v
    rw [fy]; omega
  · obtain ⟨v,xh⟩ := gap A x.val L capX oneSize
    obtain ⟨j,yh⟩ := gap A y.val L capY oneSize
    let d := (v-u).val
    have dn : d≤q := by have := (v-u).isLt; dsimp [d]; omega
    obtain ⟨w,tr,wh,ws⟩ := move_hole hn A x u hole (fun v => lt_of_le_of_lt (capX v) ls) d
    have hv : u+(d:Fin n)=v := by simp [d]
    rw [hv] at wh
    have bw (i) : pop (univ \ A) w.val i+L=s := by
      have eq := splitPop univ A (subset_univ _) w.val i
      have a := xh i; have b := wh i; rw [still_count A ws i] at eq; omega
    obtain ⟨z,tt,zh,zs⟩ := move_pos hn A w v wh (fun i => by have := bw i; omega) p
    have matchHole : v-(p:Fin n)=j := by
      have a := missing_mass A x.val L v xh
      have b := missing_mass A y.val L j yh
      rw [signed] at b; linear_combination a-b
    rw [matchHole] at zh
    have zz (i) : pop A z.val i=pop A y.val i := by
      have b := bw i; have a := zh i; have c := yh i
      have eq := splitPop univ A (subset_univ _) z.val i
      rw [still_count (univ \ A) (fun s hs => zs s (mem_sdiff.mp hs).2) i] at eq
      omega
    obtain ⟨zz',last,_,st⟩ := move_hole hn A z j zh (fun i => by rw [zz]; exact (capY i).trans_lt ls) (q-d)
    have complete := append (append tr tt) last
    refine ⟨zz',by simpa [Nat.add_sub_of_le dn] using complete,?_⟩
    intro i; exact (still_count A st i).trans (zz i)

end SparseCycleFlat
open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace OneShortSparse
variable {n k : ℕ} [NeZero n]

theorem cost (m : ℕ) (hm : 1 ≤ m) (e : Fin k) (A : Finset (Fin k)) :
    (∑ i∈A, (m-(if i=e then 1 else 0)))+(if e∈A then 1 else 0)=A.card*m := by
  classical
  have each (i : Fin k) : (m-(if i=e then 1 else 0))+(if i=e then 1 else 0)=m := by split <;> omega
  have eq := sum_congr (s₁:=A) rfl (fun i _ => each i)
  simpa [sum_add_distrib] using eq

theorem oriented (m k : ℕ) (hm : 2 ≤ m) (vac : k+1=2*(2*m+1))
    (x y : C (2*m+1) k 2) (A : Finset (Fin k)) (e : Fin k)
    (r : Fin k→ℕ) (rate : ∀ i,r i=if i=e then 1 else 0)
    (pos : ∀ i∈A,y.val i=x.val i+((m-r i:ℕ):Fin (2*m+1)))
    (neg : ∀ i∉A,y.val i=x.val i-((m-r i:ℕ):Fin (2*m+1)))
    (src : ∀ i∈A, ∀ j∈A,x.val i=x.val j → i=j)
    (dst : ∀ i∈A, ∀ j∈A,y.val i=y.val j → i=j) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y,p.length+1=k*m := by
  classical
  let n := 2*m+1
  have cap {w : Fin k→Fin (2*m+1)} (inj : ∀ i∈A, ∀ j∈A, w i=w j → i=j) (v) : pop A w v≤1 := by
    apply card_le_one.mpr; intro i hi j hj
    obtain ⟨ia,iv⟩ := mem_filter.mp hi; obtain ⟨ja,jv⟩ := mem_filter.mp hj
    exact inj i ia j ja (iv.trans jv.symm)
  have count : A.card≤n := by
    have z := sum_le_sum (fun v (_ : v∈(univ:Finset (Fin (2*m+1)))) => cap src v)
    simpa [TokenCycleLayers.sumPop,n] using z
  have small (i) : r i≤1 := by rw [rate]; split <;> decide
  have age (i) : r i ≤ m := (small i).trans (by omega)
  have ord (i j : Fin k) (_ : i∈A ↔ j∈A) (ne : x.val i≠x.val j) :
      r j ≤ r i+((if i∈A then x.val j else -x.val j)-(if i∈A then x.val i else -x.val i)).val := by
    have dl : (x.val j-x.val i).val≠0 := fun eq => ne.symm (sub_eq_zero.mp (Fin.ext eq))
    have dr : (-x.val j-(-x.val i)).val≠0 := fun eq => ne.symm (neg_injective (sub_eq_zero.mp (Fin.ext eq)))
    have := small j; split <;> omega
  have cA := cost m (by omega) e A
  have cB := cost m (by omega) e (univ \ A)
  have cU := cost m (by omega) e univ
  have bc := card_sdiff_add_card_eq_card (subset_univ A)
  simp only [card_univ,Fintype.card_fin] at bc
  let p := ∑ i∈A,(m-r i)
  let q := ∑ i∈univ \ A,(m-r i)
  have pa : p+(if e∈A then 1 else 0)=A.card*m := by simpa [p,rate] using cA
  have qb : q+(if e∈univ \ A then 1 else 0)=(univ \ A).card*m := by simpa [q,rate] using cB
  obtain ⟨u,hole⟩ := SparseCycleTerminal.vacancy x (by omega)
  have path : ∃ w : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y,w.length=∑ i,(m-r i) := by
    by_cases few : A.card+2≤n
    · apply supertoken_cycle_sparse_direction_excess_walk (2*m+1) k 2 m 1 (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) A (by simp; dsimp [n] at few; omega) r age x y u hole (cap src) (cap dst) ord pos neg
      refine ⟨3*m-1,?_,?_⟩
      · change p+(3*m-1)≤q
        have d : A.card+3≤(univ \ A).card := by dsimp only [n] at few; omega
        have mul := Nat.mul_le_mul_right m d
        rw [Nat.add_mul] at mul
        have ind : (if e∈univ \ A then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
        omega
      · intro i ia live; have := (x.val i-u).isLt; omega
    · have hsz : A.card=(2*m+1)*1 ∨ (A.card+1=(2*m+1)*1 ∧ (2*m+1)-1≤q) := by
        dsimp only [n] at count few
        by_cases eq : A.card=2*m+1
        · left; simpa
        · right
          have ac : A.card+1=2*m+1 := by omega
          have sz : (univ \ A).card=2*m+1 := by omega
          have lower := Nat.mul_le_mul_left (2*m+1) (by omega : 1 ≤ m)
          rw [sz] at qb
          have ind : (if e∈univ \ A then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
          exact ⟨by simpa using ac,by omega⟩
      obtain ⟨z,route,finish⟩ := SparseCycleFlat.dense (by omega) A 1 (by decide) (by decide) x y u hole p q
        (cap src) (cap dst) (SparseCycleFlat.delta A x.val y.val (fun i => m-r i) pos) hsz
      exact SparseCycleTerminal.lift (by omega) (by omega) (by omega) m (by omega) r age x y z ord pos neg route finish
  obtain ⟨w,len⟩ := path
  refine ⟨w,?_⟩; rw [len]
  simpa [rate] using cU
end OneShortSparse

theorem supertoken_cycle_one_short_sparse_direction_geodesic (m k : ℕ) (hm : 2 ≤ m) (vac : k+1=2*(2*m+1))
    (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ 2})
    (e : Fin k) (d : Fin k→Bool)
    (goal : ∀ i,
      let t : Fin (2*m+1) := ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
      y.val i=if d i then x.val i+t else x.val i-t)
    (sparse : ∃ b : Bool, (∀ i j,d i=b → d j=b → x.val i=x.val j → i=j) ∧
      ∀ i j,d i=b → d j=b → y.val i=y.val j → i=j) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x y, p.length+1=k*m := by
  classical
  obtain ⟨b,bx,by'⟩ := sparse
  let A := univ.filter (fun i => d i=b)
  let frame (z : C (2*m+1) k 2) := if b then z else BoundaryIntervalSymmetry.mirror 0 z
  let r (i : Fin k) : ℕ := if i=e then 1 else 0
  have site (z : C (2*m+1) k 2) (i : Fin k) : (frame z).val i=if b then z.val i else -z.val i := by
    cases b <;> simp [frame,BoundaryIntervalSymmetry.mirror]
  have dir (i) : m-r i=(if i=e then m-1 else m) := by by_cases h : i=e <;> simp [r,h]
  have inj (w : C (2*m+1) k 2) (spec : ∀ i j, d i=b → d j=b → w.val i=w.val j → i=j) :
      ∀ i∈A, ∀ j∈A, (frame w).val i=(frame w).val j → i=j := by
    intro i ia j ja eq
    apply spec i j (mem_filter.mp ia).2 (mem_filter.mp ja).2
    rw [site,site] at eq; cases b <;> simpa using eq
  obtain ⟨p,hp⟩ := OneShortSparse.oriented m k hm vac (frame x) (frame y) A e r (by simp [r])
    (by
      intro i ia; have same := (mem_filter.mp ia).2
      rw [site,site,dir,goal i,same]; cases b <;> simp <;> abel)
    (by
      intro i ia; have dif : d i≠b := by simpa [A] using ia
      rw [site,site,dir,goal i]; cases b <;> cases h : d i <;> simp [h] at dif ⊢ <;> abel)
    (inj x bx) (inj y by')
  cases eq : b
  · let hom := BoundaryIntervalSymmetry.hom (n:=2*m+1) (k:=k) (s:=2) (by omega) 0
    have back (w) : hom (frame w)=w := by
      change BoundaryIntervalSymmetry.mirror 0 (frame w)=w
      simp [frame,eq,BoundaryIntervalSymmetry.twice]
    exact ⟨(p.map hom).copy (back x) (back y),by simpa using hp⟩
  · have back (w) : frame w=w := by simp [frame,eq]
    exact ⟨p.copy (back x) (back y),by simpa using hp⟩
