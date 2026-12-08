import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.RecamanFallLevelHasUnreservedDescent
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt

/-!
# recaman_deep_window_two_unreserved_descents

Topic: combinatorics   Node: 170b970f8512

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

In every finite sign walk, the latest witness interval of each deep witnessed rise contains at least two distinct descents that are not assigned to any shallow witnessed rise of the entire walk.
-/

namespace ShallowFrontier
structure State where
  signs : List Bool
  height : ℤ
  area : ℤ
  peak : ℤ
  draw : ℤ
  marked : Option ℕ
  deriving DecidableEq

def root : State := ⟨[],0,0,0,0,none⟩

def move (s : State) (up mark : Bool) : State :=
  let h := s.height + if up then 1 else -1
  ⟨up :: s.signs, h, s.area+s.height, max s.peak h, max s.draw (s.peak-h),
    if mark then some s.signs.length else s.marked⟩

def alive (s : State) : Bool :=
  s.height ≤ 4 && s.draw ≤ 3 && !(s.height == 0 && s.area == 0) && clear s.signs s.marked

def endpoint (s : State) : Bool := s.height == 1 && s.area == -1 && 3 ≤ s.draw

def successors (s : State) : List State :=
  [move s true false, move s false false] ++ (if s.marked.isNone then [move s false true] else [])

def exhaust : ℕ → State → Bool
  | 0,_ => false
  | n+1,s => (successors s).all fun v => !alive v || (!endpoint v && exhaust n v)

theorem verified : exhaust 30 root = true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 65536 in
      decide +kernel

def certified (s : State) : Prop := ∃ n, exhaust n s = true

theorem certified_root : certified root := ⟨30,verified⟩

theorem certified_successor {s v : State} (hs : certified s)
    (hv : v ∈ successors s) (good : alive v = true) :
    endpoint v = false ∧ certified v := by
  obtain ⟨n,h⟩ := hs
  cases n with
  | zero => simp [exhaust] at h
  | succ n =>
    have e := List.all_eq_true.mp h v hv
    simp [good] at e
    exact ⟨e.1,n,e.2⟩

end ShallowFrontier

namespace ShallowFrontier

def track {N : ℕ} (u : Fin (N+1) → ℤ) (a m : ℕ) : ℕ → State
  | 0 => root
  | n+1 => move (track u a m n) (signAt u (a+n)) (decide (n=m))

theorem track_data {N : ℕ} (u : Fin (N+1) → ℤ) (a m n : ℕ) :
    (track u a m n).signs = (segment u a n).reverse ∧
    (track u a m n).marked = (if m< n then some m else none) ∧
    ((track u a m n).height,(track u a m n).area) = sigRev (segment u a n).reverse := by
  induction n with
  | zero => simp [track,root,segment,sigRev]
  | succ n ih =>
    obtain ⟨signs,mark,xy⟩ := ih
    rw [seg_succ,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,sigRev,track,move,signs,
      List.length_reverse,seg_len,mark,←xy]
    by_cases eq : n=m
    · subst m; simp
    · by_cases lt : m< n
      · simp [eq,lt,show m< n+1 by omega]
      · simp [eq,lt,show ¬m< n+1 by omega]

theorem track_xy {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a m n : ℕ) (bound : a+n ≤ N) :
    (track u a m n).height=H u (a+n)-H u a ∧
    (track u a m n).area=F u (H u a) (a+n)-F u (H u a) a := by
  have p := (track_data u a m n).2.2.trans (observe u hu a n bound)
  exact ⟨congrArg Prod.fst p,congrArg Prod.snd p⟩

theorem peak_step {N : ℕ} (u : Fin (N+1) → ℤ) (a m k : ℕ) :
    (track u a m (k+1)).peak = max (track u a m k).peak (track u a m (k+1)).height := rfl

theorem draw_step {N : ℕ} (u : Fin (N+1) → ℤ) (a m k : ℕ) :
    (track u a m (k+1)).draw =
      max (track u a m k).draw ((track u a m k).peak - (track u a m (k+1)).height) := rfl

theorem peak_facts {N : ℕ} (u : Fin (N+1) → ℤ) (a m k : ℕ) :
    (∀ i ≤ k, (track u a m i).height ≤ (track u a m k).peak) ∧
    ∃ i ≤ k, (track u a m i).height = (track u a m k).peak := by
  induction k with
  | zero =>
    exact ⟨fun _ h => by have := Nat.eq_zero_of_le_zero h; subst_vars; exact le_rfl,0,le_rfl,rfl⟩
  | succ k ih =>
    rw [peak_step]
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with eq|lt
      · subst i; exact le_max_right _ _
      · exact (ih.1 i (by omega)).trans (le_max_left _ _)
    · rcases le_total (track u a m k).peak (track u a m (k+1)).height with h|h
      · exact ⟨k+1,le_rfl,(max_eq_right h).symm⟩
      · obtain ⟨i,ik,eq⟩ := ih.2
        exact ⟨i,by omega,eq.trans (max_eq_left h).symm⟩

theorem draw_facts {N : ℕ} (u : Fin (N+1) → ℤ) (a m k : ℕ) :
    (∀ i j, i≤ j → j≤ k → (track u a m i).height-(track u a m j).height ≤ (track u a m k).draw) ∧
    ∃ i j, i≤ j ∧ j≤ k ∧ (track u a m i).height-(track u a m j).height = (track u a m k).draw := by
  induction k with
  | zero =>
    refine ⟨?_,0,0,le_rfl,le_rfl,by simp [track,root]⟩
    intro i j ij j0
    have : i=0 := by omega
    have : j=0 := by omega
    subst_vars
    simp [track,root]
  | succ k ih =>
    rw [draw_step]
    constructor
    · intro i j ij jk
      rcases Nat.eq_or_lt_of_le jk with eq|lt
      · subst j
        rcases Nat.eq_or_lt_of_le ij with eq|lt
        · subst i
          have nn := ih.1 0 0 le_rfl (Nat.zero_le _)
          exact (by simpa using nn : (track u a m (k+1)).height-(track u a m (k+1)).height ≤
            (track u a m k).draw).trans (le_max_left _ _)
        · have hi := (peak_facts u a m k).1 i (by omega)
          exact (sub_le_sub_right hi _).trans (le_max_right _ _)
      · exact (ih.1 i j ij (by omega)).trans (le_max_left _ _)
    · rcases le_total (track u a m k).draw ((track u a m k).peak-(track u a m (k+1)).height) with h|h
      · obtain ⟨i,ik,eq⟩ := (peak_facts u a m k).2
        exact ⟨i,k+1,by omega,le_rfl,by rw [eq,max_eq_right h]⟩
      · obtain ⟨i,j,ij,jk,eq⟩ := ih.2
        exact ⟨i,j,ij,by omega,eq.trans (max_eq_left h).symm⟩

theorem next_mem {N : ℕ} (u : Fin (N+1) → ℤ) (a m k : ℕ) (down : k=m → signAt u (a+k)=false) :
    track u a m (k+1) ∈ successors (track u a m k) := by
  let st := track u a m k
  change move st (signAt u (a+k)) (decide (k=m)) ∈ successors st
  by_cases eq : k=m
  · have em := (track_data u a m k).2.1
    have : st.marked=none := by simpa only [if_neg (show ¬m< k by omega)] using em
    rw [down eq]
    simp [eq,successors,this]
  · cases e : signAt u (a+k) <;> simp [successors,eq]

theorem small_drop {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a b m : ℕ) (bound : b≤ N) (one : ∀ d : Fin N, a≤ d.val → d.val< b → free u d → d.val=a+m)
    (i j : ℕ) (ai : a≤ i) (ij : i≤ j) (jb : j≤ b) : H u i ≤ H u j+3 := by
  by_contra! excess
  let I := point N i
  let J := point N j
  have Ival : I.val=i := point_val (by omega)
  have Jval : J.val=j := point_val (by omega)
  have le : I≤ J := by change I.val≤ J.val; omega
  have h1 : u J+3≤ u I := by change H u j+3 ≤ H u i; omega
  have h2 : u J+3≤ u I-1 := by change H u j+3 ≤ H u i-1; omega
  obtain ⟨d,id,dj,dh,dd,df⟩ := recaman_fall_level_has_unreserved_descent u hu I J le (u I) le_rfl h1
  obtain ⟨e,ie,ej,eh,ed,ef⟩ := recaman_fall_level_has_unreserved_descent u hu I J le (u I-1) (by omega) h2
  change I.val ≤ d.val at id
  change I.val ≤ e.val at ie
  change d.val < J.val at dj
  change e.val < J.val at ej
  have dtime := one d (by omega) (by omega) ⟨dd,df⟩
  have etime := one e (by omega) (by omega) ⟨ed,ef⟩
  have eq : d=e := Fin.ext (by omega)
  rw [eq,eh] at dh
  omega

theorem no_deep_one_free {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (s : Fin (N+1)) (t : Fin N) (w : finite_walk_witness u s t)
    (latest : ∀ z, finite_walk_witness u z t → z ≤ s)
    (m : ℕ) (one : ∀ d : Fin N, s.val≤ d.val → d< t → free u d → d.val=s.val+m)
    (markedDown : s.val+m< t.val → signAt u (s.val+m)=false) :
    ∀ i j, s≤ i → i≤ j → j≤ t.castSucc → u i ≤ u j+2 := by
  classical
  let a := s.val
  let L := t.val-a
  have st : a< t.val := w.1
  have endEq : a+L=t.val := by dsimp [L]; omega
  have B : a+L≤ N := by have := t.isLt; omega
  have ws : point N a=s := point_index s
  have wt : point N (a+L)=t.castSucc := by rw [endEq,point_cast]
  have ht : H u (a+L)=H u a+1 := by simpa only [H,ws,wt] using w.2.1
  have atEnd : F u (H u a) (a+L)=F u (H u a) a-1 := by
    simp only [F,H,ws,wt]
    rw [recaman_level_area_difference u (u s) w.1.le,w.2.2]; omega
  have bound (i j : ℕ) (ij : i≤ j) (jl : j≤ L) : H u (a+i)≤ H u (a+j)+3 := by
    apply small_drop u hu a (a+L) m B _ _ _ (by omega) (by omega) (by omega)
    intro d dl dh hd
    exact one d dl (by change d.val< t.val; omega) hd
  let f := track u a m
  have xy (k : ℕ) (kl : k≤ L) : (f k).height=H u (a+k)-H u a ∧
      (f k).area=F u (H u a) (a+k)-F u (H u a) a := track_xy u hu a m k (by omega)
  have aliveAt (k : ℕ) (pos : 0< k) (kl : k≤ L) : alive (f k)=true := by
    obtain ⟨xx,yy⟩ := xy k kl
    have top := bound k L kl le_rfl
    have high : (f k).height≤ 4 := by omega
    obtain ⟨i,j,ij,jk,eq⟩ := (draw_facts u a m k).2
    have xxI := (xy i (by omega)).1
    have xxJ := (xy j (by omega)).1
    change (f i).height-(f j).height=(f k).draw at eq
    have lo := bound i j ij (by omega)
    have shallow : (f k).draw≤ 3 := by omega
    have dup : ¬ ((f k).height=0 ∧ (f k).area=0) := by
      rintro ⟨zeroH,zeroA⟩
      let z := point N (a+k)
      have ztime : z.val=a+k := point_val (by omega)
      have zt : z< t.castSucc := by
        change z.val< t.val
        by_contra! fail
        have same : k=L := by omega
        rw [same] at zeroH
        rw [same,ht] at xx
        omega
      have uz : u z=u s := by
        change H u (a+k)=u s
        have b : H u a=u s := congrArg u ws
        omega
      have az : recaman_level_area u (u s) z=recaman_level_area u (u s) s := by
        have key : F u (H u a) (a+k)=F u (H u a) a := by omega
        simpa only [F,H,ws,z] using key
      have fa := recaman_level_area_difference u (u s) zt.le
      have ta := atEnd
      simp only [F,H,ws,wt] at ta
      have witness : finite_walk_witness u z t := by
        refine ⟨zt,by rw [uz]; exact w.2.1,?_⟩
        rw [uz]; omega
      have ch := latest z witness
      change z.val ≤ a at ch
      omega
    have mark := (track_data u a m k).2.1
    have signs := (track_data u a m k).1
    have clr := clear_under_one_exception u hu a k m (by omega) (fun d ds dk fr =>
      one d ds (by change d.val< t.val; omega) fr)
    change (f k).marked = _ at mark
    change (f k).signs = _ at signs
    simp [alive,high,shallow,signs,mark,clr]
    tauto
  have cert (k : ℕ) : k≤ L → certified (f k) := by
    induction k with
    | zero => exact fun _ => certified_root
    | succ k ih =>
      intro kl
      have mem := next_mem u a m k (fun km => by subst k; exact markedDown (by omega))
      exact (certified_successor (ih (by omega)) mem (aliveAt _ (by omega) kl)).2
  have eof : endpoint (f L)=false := by
    have lp : 0< L := by omega
    obtain ⟨k,kl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lp)
    have mem := next_mem u a m k (fun km => by subst k; exact markedDown (by omega))
    have v := (certified_successor (cert k (by omega)) mem (aliveAt _ (by omega) (by omega))).1
    simpa only [kl] using v
  have x := (xy L le_rfl).1
  have y := (xy L le_rfl).2
  have hh : (f L).height=1 := by omega
  have aa : (f L).area = -1 := by omega
  have low : (f L).draw< 3 := by simpa [endpoint,hh,aa] using eof
  intro i j si ij jt
  let k := i.val-a
  let q := j.val-a
  have sk : a+k=i.val := by dsimp [k,a]; change s.val≤ i.val at si; omega
  have sq : a+q=j.val := by dsimp [q,a]; change s.val≤ i.val at si; change i.val≤ j.val at ij; omega
  have jt' : j.val≤ t.val := jt
  have ij' : i.val≤ j.val := ij
  have kq : k≤ q := by omega
  have ql : q≤ L := by omega
  have gap := (draw_facts u a m L).1 k q kq ql
  change (f k).height-(f q).height≤ (f L).draw at gap
  have xk := (xy k (by omega)).1
  have xq := (xy q ql).1
  rw [sk] at xk
  rw [sq] at xq
  simp only [H,point_index] at xk xq
  omega

end ShallowFrontier

theorem recaman_deep_window_two_unreserved_descents {N : ℕ} (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (t : Fin N) (ht : t ∈ finite_walk_witnessed_up_steps u)
    (deep : t ∉ recaman_shallow_witness_targets u) (s : Fin (N+1)) (w : finite_walk_witness u s t)
    (latest : ∀ z, finite_walk_witness u z t → z≤ s) :
    2 ≤ (((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter
      (fun d : Fin N => s≤ d.castSucc ∧ d< t)).card := by
  classical
  let S := ((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter
    (fun d : Fin N => s≤ d.castSucc ∧ d< t)
  change 2 ≤ S.card
  by_contra! low
  have uniq := Finset.card_le_one.mp (show S.card ≤ 1 by omega)
  have mem (d : Fin N) (ds : s.val≤ d.val) (dt : d< t) (free : ShallowFrontier.free u d) : d∈S :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr free,ds,dt⟩
  apply deep
  apply Finset.mem_filter.mpr
  refine ⟨ht,s,w,latest,?_⟩
  by_cases ne : S.Nonempty
  · obtain ⟨d,hd⟩ := ne
    obtain ⟨avail,ds,dt⟩ := Finset.mem_filter.mp hd
    let m := d.val-s.val
    have ed : s.val+m=d.val := by change s.val≤ d.val at ds; dsimp [m]; omega
    apply ShallowFrontier.no_deep_one_free u hu s t w latest m
    · intro e se et fr
      rw [ed,uniq e (mem e se et fr) d hd]
    · intro _
      have down := (Finset.mem_filter.mp (Finset.mem_sdiff.mp avail).1).2
      rw [ed]
      simp only [ShallowFrontier.signAt,ShallowFrontier.H,ShallowFrontier.point_cast,ShallowFrontier.point_succ,
        decide_eq_false_iff_not]
      omega
  · apply ShallowFrontier.no_deep_one_free u hu s t w latest (t.val+1)
    · intro d ds dt fr
      exact (ne ⟨d,mem d ds dt fr⟩).elim
    · omega
