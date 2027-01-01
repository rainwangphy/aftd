import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumGate
import AFTD.Kb.Tcs.LongHoleUnblockedEveryGapCharged
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
import AFTD.Kb.Tcs.LongHoleUnblockedCrossingCapsTouch
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPans
import AFTD.Kb.Tcs.LongHoleUnblockedCycleReplacement
import AFTD.Kb.Tcs.LongHoleUnblockedFailureForcesAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesOppositeBranches
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeAsteroidalTriple
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeLosingComponents
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPrivateSquarePairs
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_unblocked_forces_pan_or_prism

Topic: graphs   Node: dd2823d0eb39

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a connected finite graph with c at least three and no hole of length at least c+4, suppose c cops lose and there is no blocked full path. Then a cycle of length c+3 has a pendant vertex in the induced subgraph or there is an induced prism with path lengths c, one and one.
-/

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 2100000

theorem gain {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {H S : Set V} {u y a b x : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3)) (nf : ¬prism G c)
    (h : Rim G c H (front a p) u b) (rm : Room G p S (c-1)) (hy : y∈S)
    (cu : LongHoleUp.covers G c p S u) (ya : G.Adj y a) (yb : G.Adj y b)
    (sx : x∈safe G p (c-1)) (xu : G.Adj x u) (xb : ¬near G x b)
    (l : bad G (front u (fun i => p (i+1))) y c c) :
    ∃ v, G.Adj y v ∧ ¬near G v u ∧ G.Adj v (p 1) ∧ ¬near G v b ∧ ¬near G x v ∧
      ∀ i, 2 ≤ i → i ≤ c-1 → ¬near G v (p i) := by
  let t := front b (LongHoleRoom.back (front a p) c)
  let q := front u t
  have hq := (h.reverse.shift pc).shift pc
  have site (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : q (c-i+1) = p i := by
    rw [show c-i+1 = (c-i-1)+1+1 by omega]
    change front a p (c-(c-i-1)) = p i
    rw [show c-(c-i-1)=i+1 by omega]; rfl
  have endq : q c = p 1 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ c by omega)] using site 1 (by omega) (by omega)
  have endt : t c=p 0 := by
    have step (i : ℕ) : t (i+1)=front a p (c-i) := rfl
    have w := step (c-1)
    rw [show c-1+1=c by omega,show c-(c-1)=1 by omega] at w
    exact w
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have initial : bad G q y c 1 := by
    have eq : (fun i => LongHoleRoom.roster c 1 q (σ i)) =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      change q (pos 1 (f i).val) = front u (fun j => p (j+1)) (pos c i.val)
      simp only [pos, if_pos i.isLt]
      by_cases z : i.val=0
      · simp [f,z,q,front]
      have fi : (f i).val = c-i.val := if_neg z
      rw [fi,if_neg (by omega),site i.val (by omega) (by omega)]
      rw [show i.val=i.val-1+1 by omega]; rfl
    intro win
    have w := Op606Triangle.reindex σ win
    rw [eq] at w
    exact l w
  obtain ⟨v,e,k,off⟩ := align hq.path.walk (le_refl c) initial
  have miss (i : ℕ) (hi : i<c) : ¬near G v (q i) := off i hi.le hi.ne
  have vu : ¬near G v u := miss 0 (by omega)
  have vb : ¬near G v b := miss 1 (by omega)
  have yv : G.Adj y v := (e.resolve_left (fun eq => vb (.inr (eq.symm ▸ yb)))).symm
  have tail (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ c-1) : ¬near G v (p i) := by
    rw [← site i (by omega) hi]
    exact miss (c-i+1) (by omega)
  have v1 : G.Adj v (p 1) := by
    by_contra no
    have rest (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : ¬near G v (p i) := by
      by_cases z : i=1
      · subst i
        exact fun w => no (w.resolve_left (fun eq =>
          rm.outside hy 1 (by omega) (.inr (eq ▸ yv))))
      exact tail i (by omega) hi
    have zero : ¬near G v (p 0) := by
      intro hit
      have g : gate G p (c-1) v :=
        ⟨hit.resolve_left (fun eq => rm.outside hy 0 (by omega) (.inr (eq ▸ yv))),rest⟩
      exact vu (.inr (cu v g ⟨y,hy,yv.symm⟩))
    have sv : v∈safe G t c := by
      rintro (_|i) hi
      · exact vb
      change ¬near G v (front a p (c-i))
      rw [show c-i=c-1-i+1 by omega]
      change ¬near G v (p (c-1-i))
      by_cases z : c-1-i=0
      · rwa [z]
      exact rest _ (by omega) (by omega)
    have hy' := LongHoleUp.center h (rm.outside hy) ya yb
    have va := LongHolePlain.fill pc np (hy'.reverse.shift pc) sv yv
    exact vu (.inr (LongHolePlain.fill pc np (h.reverse.shift pc).reverse
      (fun i _ => sv (c-i) (by omega)) va.symm))
  refine ⟨v,yv,vu,v1,vb,?_,tail⟩
  intro hit
  have xv := hit.resolve_left (fun eq => vu (.inr (eq ▸ xu)))
  have gx : gate G q c x := by
    refine ⟨xu,?_⟩
    rintro (_|(_|i)) lo hi
    · omega
    · exact xb
    change ¬near G x (front a p (c-i))
    rw [show c-i=c-i-1+1 by omega]
    exact sx (c-i-1) (by omega)
  have vc : G.Adj v (q c) := by rw [endq]; exact v1
  have alt : Rim G c (sites q x v c) q x v :=
    ⟨hq.path,gx,vc,miss,xv,fun _ => Iff.rfl⟩
  have sv : v∈safe G q (c-1) := fun i hi => miss i (by omega)
  obtain ⟨z,_,ez,sz,_,_⟩ := LongHoleBeyond.gap pc (fun w => un w.1) alt.path sv k
  have zv : G.Adj z v := ez.resolve_left (fun eq => sz c le_rfl (.inr (eq.symm ▸ vc)))
  have zx := LongHolePlain.fill pc np alt.reverse (fun i _ => sz (c-i) (by omega)) zv.symm
  have xt : G.Adj x (t c) := meet pc hh np nf hq alt sz zx.symm
  rw [endt] at xt
  exact sx 0 (by omega) (.inr xt)

end LongHolePlain

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 2000000

theorem seek {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {H S : Set V} {u y a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (nf : ¬prism G c)
    (h : Rim G c H (front a p) u b) (bs : base G c S) (rm : Room G p S (c-1))
    (hu : u∈S) (hy : y∈S) (cu : LongHoleUp.covers G c p S u)
    (l : bad G (front u (fun i => p (i+1))) y c c) : G.Adj y b := by
  have sy := rm.outside hy
  let d := front b (LongHoleRoom.back (front a p) c)
  let q := front u d
  have left : Rim G c H d u a := by
    have k := h.reverse.shift pc
    change Rim G c H d u (front a p (c-c)) at k
    rw [Nat.sub_self] at k
    exact k
  have di (i : ℕ) (lo : 0 < i) (hi : i ≤ c) : d i = p (c-i) := by
    cases i with
    | zero => omega
    | succ j =>
      change front a p (c-j) = p (c-(j+1))
      rw [show c-j=c-(j+1)+1 by omega]
      rfl
  have last : d c = p 0 := by rw [di c (by omega) le_rfl, Nat.sub_self]
  have right : Rim G c H q a (p 0) := by
    have k := left.shift pc
    rw [last] at k
    exact k
  have lq : bad G q y c 1 := by
    let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
    have inj : Function.Injective f := by
      intro i k eq
      have v := congrArg Fin.val eq
      dsimp only [f] at v
      apply Fin.ext
      split_ifs at v <;> omega
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    intro win
    have w := Op606Triangle.reindex σ win
    have eq : (fun i => LongHoleRoom.roster c 1 q (σ i)) =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      change q (pos 1 (f i).val) = front u (fun j => p (j+1)) (pos c i.val)
      rw [show pos c i.val=i.val from if_pos i.isLt]
      by_cases e : i.val=0
      · have v : (f i).val=0 := if_pos e
        rw [v,e]
        rfl
      have v : (f i).val=c-i.val := if_neg e
      rw [v,show pos 1 (c-i.val)=(c-i.val)+1 from if_neg (by omega)]
      change d (c-i.val) = _
      rw [di _ (by omega) (by omega),Nat.sub_sub_self i.isLt.le]
      have tail (j : ℕ) (hj : 0 < j) : front u (fun k => p (k+1)) j = p j := by
        cases j with
        | zero => omega
        | succ k => rfl
      exact (tail _ (by omega)).symm
    rw [eq] at w
    exact l w
  have yu : ¬near G y u := by
    intro hit
    apply lq
    refine Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip ?_⟩
    exact hit
  by_contra no
  have nb : ¬near G y b := by
    rintro (e|t)
    · exact yu (.inr (e.symm ▸ h.link.symm))
    exact no t
  have sq : y∈safe G q c := by
    rintro (_|i) hi
    · exact yu
    change ¬near G y (d i)
    by_cases e : i=0
    · subst i; exact nb
    rw [di i (by omega) (by omega)]
    exact sy _ (by omega)
  have hq := right.path
  obtain ⟨T,yt,sub,cl,conn⟩ := HolePacking.region sq G
  have keep : HolePacking.sealed G (safe G q c) S := by
    intro v hv w hw vw
    have rest (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : ¬near G w (p i) := by
      have miss : ¬near G w (d (c-i)) := hw (c-i+1) (by omega)
      rw [di _ (by omega) (by omega), Nat.sub_sub_self (by omega : i ≤ c)] at miss
      exact miss
    apply rm.closed _ hv _ _ vw
    intro i hi
    by_cases e : i=0
    · subst i
      intro hit
      have edge := hit.resolve_left (fun eq =>
        rm.outside hv 0 (by omega) (.inr (eq ▸ vw)))
      have wu := cu w ⟨edge,rest⟩ ⟨v,hv,vw.symm⟩
      exact hw 0 (by omega) (.inr wu)
    exact rest i (by omega) hi
  have ts : T ⊆ S := LongHoleSquare.sealSubset keep sub conn yt hy
  have out : u∉T := fun ut => sub ut 0 (by omega) (.inl rfl)
  obtain ⟨x,w,gx,wt,xw⟩ : ∃ x w, gate G q c x ∧ w∈T ∧ G.Adj x w := by
    by_contra none
    have tail : HolePacking.sealed G (safe G d (c-1)) T := by
      intro v hv z hz vz
      apply cl _ hv _ _ vz
      rintro (_|i) hi
      · intro hit
        have edge := hit.resolve_left (fun eq => sub hv 0 (by omega) (.inr (eq ▸ vz)))
        apply none
        refine ⟨z,v,⟨edge,?_⟩,hv,vz.symm⟩
        rintro (_|i) lo hi
        · omega
        exact hz i (by omega)
      exact hz i (by omega)
    have room : Room G d T (c-1) := ⟨⟨left.path.walk,fun i hi => left.path.edge i (by omega),
      fun i k ik kc => left.path.far i k ik (by omega)⟩,
      fun _ hv i hi => sub hv (i+1) (by omega),tail⟩
    obtain ⟨r,e,k,miss⟩ := align hq.walk (Nat.zero_le c) lq
    have sr : r∈safe G d (c-1) := fun i hi => miss (i+1) (by omega) (by omega)
    have rt := e.elim (fun eq => show r∈T from eq.symm ▸ yt)
      (fun adj => tail _ yt _ sr adj.symm)
    have loss : quiet G c (c-1) d r := by
      have eq : hold c (c-1) d = LongHoleRoom.roster c 0 q := by
        funext i
        unfold hold LongHoleRoom.roster pos
        rw [min_eq_left (by omega : i.val≤c-1), if_neg (by omega)]
        rfl
      unfold quiet
      rw [eq]
      exact k
    have eq := Set.eq_of_subset_of_ncard_le ts
      (bs T (c-1) ts ⟨by omega,d,r,room,rt,loss⟩).1
    exact out (eq.symm ▸ hu)
  have short : HolePacking.sealed G (safe G q (c-1)) T := by
    intro v hv z hz vz
    apply cl _ hv _ _ vz
    intro i hi hit
    by_cases lt : i<c
    · exact hz i (by omega) hit
    rw [show i=c by omega] at hit
    have edge := hit.resolve_left (fun eq => sub hv c le_rfl (.inr (eq ▸ vz)))
    have off (k : ℕ) (lk : k<c) := hz k (by omega)
    have k : Rim G c (sites q x z c) q x z :=
      ⟨hq,gx,edge,off,LongHoleRoom.cross pc hh hq gx wt xw sub conn hv vz edge off,
        fun _ => Iff.rfl⟩
    have xp := meet pc hh np nf right k (sub wt) xw
    have alt : Rim G c (sites q x (p 0) c) q x (p 0) :=
      ⟨hq,gx,right.last,right.miss,xp,fun _ => Iff.rfl⟩
    exact rm.outside (ts wt) 0 (by omega) (.inr (fill pc np alt (sub wt) xw))
  have room : Room G q T (c-1) := ⟨⟨hq.walk,fun i hi => hq.edge i (by omega),
    fun i k ik kc => hq.far i k ik (by omega)⟩,
    fun _ hv i hi => sub hv i (by omega),short⟩
  obtain ⟨r,e,k,miss⟩ := align hq.walk (le_refl c) lq
  have sr : r∈safe G q (c-1) := fun i hi => miss i (by omega) (by omega)
  have rt := e.elim (fun eq => show r∈T from eq.symm ▸ yt)
    (fun d => short _ yt _ sr d.symm)
  have loss : quiet G c (c-1) q r := by
    have eq : hold c (c-1) q = LongHoleRoom.roster c c q := by
      funext i
      simp only [hold,LongHoleRoom.roster,pos,if_pos i.isLt,min_eq_left (by omega : i.val≤c-1)]
    unfold quiet
    rw [eq]
    exact k
  have eq := Set.eq_of_subset_of_ncard_le ts
    (bs T (c-1) ts ⟨by omega,q,r,room,rt,loss⟩).1
  exact out (eq.symm ▸ hu)

end LongHolePlain


namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a b x u v : V} {H : Set V}
set_option maxHeartbeats 1700000

theorem drive (pc : 3≤c) (h : Rim G c H (front a p) u b)
    (j : ℕ) (pj : 0<j)
    (l : bad G (front b (LongHoleRoom.back (front a p) c)) x c j) (xu : G.Adj x u) :
    ∃ y, G.Adj y x ∧ ¬near G y u ∧ (∀ i, 1 ≤ i → i ≤ c-1 → ¬near G y (p i)) ∧
      bad G (front u (fun i => p (i+1))) y c c := by
  let q := front b (LongHoleRoom.back (front a p) c)
  let s := front u (fun i => p (i+1))
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let D (i : Fin c) := LongHoleRoom.roster c c s (σ i)
  have first (i : Fin c) (hi : i.val=0) : D i=u := by
    change s (pos c (f i).val) = u
    rw [pos,if_pos (f i).isLt,show (f i).val=0 from if_pos hi]; rfl
  have rest (i : Fin c) (hi : 0 < i.val) : D i=p (c-i.val) := by
    change s (pos c (f i).val) = _
    rw [pos,if_pos (f i).isLt,show (f i).val=c-i.val from if_neg hi.ne']
    generalize he : c-i.val = t
    cases t with
    | zero => omega
    | succ t => rfl
  have same (i : Fin c) (hi : 0 < i.val) : D i=q i.val := by
    rw [rest i hi,show i.val=i.val-1+1 by omega]
    change p (c-(i.val-1+1)) = front a p (c-(i.val-1))
    rw [show c-(i.val-1)=c-(i.val-1+1)+1 by omega]; rfl
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j q i) (D i) := by
    unfold LongHoleRoom.roster
    by_cases zero : i.val=0
    · rw [first i zero,zero,pos,if_pos pj]
      exact .inr h.link.symm
    rw [same i (by omega)]
    exact LongHoleRoom.move (h.reverse.shift pc).path.walk (pos j i.val) i.val
      (by unfold pos; split <;> omega) (by unfold pos; split <;> omega)
  obtain ⟨y,yx,k,m⟩ := LongHolePair.answer (by omega) l mv (by rw [first _ rfl]; exact xu.symm)
  refine ⟨y,yx,?_,?_,fun w => k (Op606Triangle.reindex σ w)⟩
  · have z := m ⟨0,by omega⟩
    rwa [first _ rfl] at z
  intro i lo hi
  have z := m ⟨c-i,by omega⟩
  rw [rest _ (by dsimp; omega)] at z
  simpa only [Nat.sub_sub_self (show i≤c by omega)] using z


end LongHolePlain
namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

theorem universal (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3)) (nf : ¬prism G c)
    (bs : base G c S) (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) : LongHoleUp.covers G c p S r := by
  rintro g ga ⟨z,hz,gz⟩
  by_contra no
  exact (long_hole_unblocked_gate_miss_forces_pan_or_prism G c pc hh un bs cs rm hr k ga hz gz no).elim np nf

theorem guards (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3)) (nf : ¬prism G c)
    (bs : base G c S) (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (w : LongHoleUp.core G c p S r u) :
    LongHoleUp.covers G c p S u := by
  rintro g ga ⟨z,hz,gz⟩
  obtain ⟨x,j,e,s,jc,l⟩ := fromFull pc un rm.path ga (rm.outside hr) k
  have xs : x∈S := e.elim (fun eq => eq.symm ▸ hr)
    (fun d => rm.closed _ hr _ (dropSafe pc s) d.symm)
  obtain ⟨T,_,t⟩ := getBranch pc rm ga hz gz xs s jc l
  obtain ⟨b,m,d,hm,bm⟩ := LongHoleFork.opposite pc bs t
  have gr := universal pc hh un np nf bs cs rm hr k g ga ⟨z,hz,gz⟩
  have br := universal pc hh un np nf bs cs (reverseRoom rm) hr
    (LongHoleSquare.turn k) b (d.gateBack pc) ⟨m,t.sub hm,bm⟩
  have gateR : gate G (front g p) c r := by
    refine ⟨gr.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rm.outside hr i (by omega)
  have h : Rim G c (sites (front g p) r b c) (front g p) r b :=
    ⟨t.room.path,gateR,d.1,d.2,br.symm,fun _ => Iff.rfl⟩
  exact (w.2 h).1.symm

theorem impossible (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3)) (nf : ¬prism G c)
    (bs : base G c S) (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (h : Rim G c H (front a p) r b)
    (hx : x∈S) (xr : G.Adj r x) {j : ℕ} (l' : bad G
      (front b (LongHoleRoom.back p (c-1))) x c j) (gb : gate G (LongHoleRoom.back p (c-1)) (c-1) b)
    (xb : ¬near G x b) : False := by
  classical
  have pj : 0<j := by
    by_contra! m
    have zero : j=0 := by omega
    subst j
    have eq : LongHoleRoom.roster c 0 (front b (LongHoleRoom.back p (c-1))) =
        LongHoleRoom.roster c c (LongHoleRoom.back p (c-1)) := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    unfold bad at l'
    rw [eq] at l'
    exact xb (.inr (universal pc hh un np nf bs cs (reverseRoom rm) hx l'
      b gb ⟨r,hr,h.link.symm⟩).symm)
  have l : bad G (front b (LongHoleRoom.back (front a p) c)) x c j := by
    have eq : LongHoleRoom.roster c j (front b (LongHoleRoom.back (front a p) c)) =
        LongHoleRoom.roster c j (front b (LongHoleRoom.back p (c-1))) := by
      funext i
      unfold LongHoleRoom.roster
      have hi : pos j i.val ≤ c := by unfold pos; split <;> omega
      generalize pos j i.val = t at hi ⊢
      cases t with
      | zero => rfl
      | succ i =>
        change front a p (c-i) = p (c-1-i)
        rw [show c-i=c-1-i+1 by omega]
        rfl
    rwa [bad,eq]
  have sx := rm.outside hx
  have xa : G.Adj x a := by
    have t := fill pc np (h.reverse.shift pc) (off pc sx xb) xr
    change G.Adj x (front a p (c-c)) at t
    rwa [Nat.sub_self] at t
  let M (u : V) := {v | v∈options G c p x ∧ G.Adj u v}
  let D := Finset.univ.filter (LongHoleUp.core G c p S r)
  have ne : D.Nonempty := by
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,?_⟩⟩
    intro K a' b' f
    exact ⟨f.first.1,f.link⟩
  obtain ⟨u,mem,top⟩ := Finset.exists_max_image D (fun z => (M z).ncard) ne
  have wu : LongHoleUp.core G c p S r u := (Finset.mem_filter.mp mem).2
  have cu := guards pc hh un np nf bs cs rm hr k wu
  have keep {K : Set V} {a' b' : V} (f : Rim G c K (front a' p) r b') :=
    LongHoleUp.center f (rm.outside wu.1) (wu.2 f).1 (wu.2 f).2
  have f := keep h
  have xu := pull pc np f sx xa xb
  obtain ⟨y,yx,yu,miss,ly⟩ := drive pc f j pj l xu
  have sy : y∈safe G p (c-1) := by
    intro i hi e
    by_cases zero : i=0
    · subst i
      have gy : gate G p (c-1) y :=
        ⟨e.resolve_left (fun eq => sx 0 (by omega) (.inr (eq ▸ yx.symm))),miss⟩
      exact yu (.inr (cu y gy ⟨x,hx,yx⟩))
    exact miss _ (by omega) hi e
  have wy : LongHoleUp.core G c p S r y := by
    refine ⟨rm.closed _ hx _ sy yx.symm,?_⟩
    intro K a' b' h'
    have hy := rm.closed _ hx _ sy yx.symm
    have yb := seek pc hh np nf (keep h') bs rm wu.1 hy cu ly
    have ya : G.Adj y a' := by
      by_contra no
      have offy : y∈safe G (front a' p) c := by
        rintro (_|i) hi
        · exact fun e => no (e.resolve_left (fun eq => sy 0 (by omega)
            (.inr (eq.symm ▸ h'.path.edge 0 (by omega)))))
        exact sy _ (by omega)
      exact yu (.inr (fill pc np (keep h').reverse (fun i _ => offy (c-i) (by omega)) yb.symm))
    exact ⟨ya,yb⟩
  have cy := guards pc hh un np nf bs cs rm hr k wy
  have fy := LongHoleUp.center h sy (wy.2 h).1 (wy.2 h).2
  have sub : M u ⊆ M y := by
    rintro v ⟨w,e⟩
    exact ⟨w,long_hole_unblocked_replacement_persists pc hh un np nf bs rm wu.1 wy.1 cu cy f fy sx xa xb xu ly w e⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (top y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wy⟩))
  obtain ⟨v,yv,vu,v1,_,xv,tail⟩ := gain pc hh un np nf f rm wy.1 cu (wy.2 h).1 (wy.2 h).2 sx xu xb ly
  have vm : v∈M y := ⟨⟨v1,xv,tail⟩,yv⟩
  rw [← eq] at vm
  exact vu (.inr vm.2.symm)


theorem forceShape (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (nf : ¬prism G c) : False := by
  let x := hc.nonempty.some
  let q := fun (_ : ℕ) => x
  obtain ⟨z,t⟩ : ∃ z, ¬CopsCanWinFrom G c (LongHoleLocal.hold c 0 q) z := by
    by_contra! win
    exact hl ⟨_,win⟩
  have free : z ∈ safe G q 0 := by
    intro i hi hit
    exact t (Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip hit⟩)
  have h : Path G q 0 :=
    ⟨fun _ => .inl rfl,fun i hi => by omega,fun i j ij hj => by omega⟩
  have e : full G c 0 (safe G q 0) :=
    ⟨by omega,q,z,⟨h,Set.Subset.rfl,fun _ _ _ e _ => e⟩,free,t⟩
  obtain ⟨S,T,U,p,a,b,r,i,y,_,bs,cs,f⟩ := LongHoleFork.split hc pc hh un e
  have rm := f.left.parent
  have gr : gate G (front a p) c r := by
    refine ⟨f.first.symm,?_⟩
    rintro (_|m) lo hi
    · omega
    exact rm.outside f.middle m (by omega)
  have h : Rim G c (sites (front a p) r b c) (front a p) r b :=
    ⟨f.left.room.path,gr,f.rear.1,f.rear.2,f.last.symm,fun _ => Iff.rfl⟩
  obtain ⟨ry,yu,j,_,ly⟩ := f.after
  exact impossible pc hh un np nf bs cs rm f.middle f.loss h (f.right.sub yu) ry ly
    (f.rear.gateBack pc) (f.right.room.outside yu 0 (by omega))

end LongHolePlain

theorem long_hole_unblocked_forces_pan_or_prism {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬LongHoleFork.stopped G c) :
    LongHolePan.HasPan G (c+3) ∨ LongHolePlain.prism G c := by
  by_cases np : LongHolePan.HasPan G (c+3)
  · exact .inl np
  exact .inr (Classical.byContradiction (LongHolePlain.forceShape hc pc hh hl un np))
