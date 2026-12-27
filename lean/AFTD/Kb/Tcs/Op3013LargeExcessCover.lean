import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.LanguageMemSingleton

/-!
# op_3013_large_excess_cover

Topic: automata   Node: 23e41e661a61

Provenance: helper lemma. OP-3013, arXiv:2612.05989 Section 5. Experiments 83679 and 83682. The earlier period M+1 option would lose the sink needed for skips below d. The final version uses M or M+2.

For any alphabet, any strictly advancing counter f on the natural numbers, arbitrary natural letter labels t, and natural d<n and Y≤M=n−(d+1), at most 7n admissible factors suffice for the Cycle.Test with d−r<M, d−r≤Y and M+Y≤e.
-/

namespace GateWidth.Wrap

def Repeat {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d R : ℕ) (w : List α) : Prop :=
  ∀ (e r D p : ℕ), Ready f t w n d e r D → n ≤ p → p < e+r →
    e+1+d ≤ p+(n-(d+1))+2 → R ≤ r → ∀ hp : p < w.length, R ≤ t w[p] →
    t w[p] ≤ d →
    (∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d → False

set_option maxHeartbeats 1200000 in
lemma repeat_force {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d R : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    Forces f n d n (Repeat f t n d R) := by
  classical
  let u (a : α) := if R ≤ t a ∧ t a ≤ d then 1 else (0 : ℕ)
  let K (j : ℕ) := jumpLanguage f u (fun _ => d) n d 1 j (n+1) 0 0 false
  let U := Finset.Ioc d n
  refine ⟨U.image K, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · simpa only [U,Nat.card_Ioc] using Nat.sub_le n d
  · intro L hL
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hL
    exact jump_admissible f u (fun _ => d) n d 1 j (n+1) 0 0 false hd
      (Finset.mem_Ioc.mp hj).1 (by omega) (by omega) (fun _ => le_rfl) hf
  intro w hw e r D p h np pe fit Rr hp rp tp no he rt td
  have len := h.len
  have eqn := h.eqn
  have rd := h.hr
  -- After leaving the waiting state at p the next visit is independent of j.
  let c := p+(n-(d+1))+2
  have ce : c ≤ n+D := by unfold c; omega
  have ac : e+1+d ≤ c := fit
  let H (i : ℕ) := c ≤ i ∧ ∃ hi : i < w.length, R ≤ t w[i] ∧ t w[i] ≤ d
  have ex : ∃ i, H i := ⟨n+D,ce,he,Rr.trans rt,td⟩
  let v := Nat.find ex
  have ve : v ≤ n+D := Nat.find_min' ex ⟨ce,he,Rr.trans rt,td⟩
  obtain ⟨cv,hv,rv,tv⟩ : H v := Nat.find_spec ex
  let j := v-e
  have vj : v = j+e := by unfold j; omega
  have dj : d < j := by omega
  have jn : j ≤ n := by omega
  have key (a : α) : (1 ≤ u a ∧ u a ≤ j+1) ↔ (R ≤ t a ∧ t a ≤ d) := by
    unfold u
    split <;> constructor <;> omega
  let g := jumpGate f u (fun _ => d) n d 1 j (n+1) 0 0 false
  let b := n+(p-j)+1
  have bc : b+(j-d) = c := by unfold b c; omega
  have reset : (w.take b).foldl g 0 = d := by
    apply ordinary_run f u (fun _ => d) n d 1 j p (p-j) w hd dj (by omega)
      (by omega) (by omega) h.pre
    · intro i hi ji ip
      exact ⟨by omega, fun a => no i hi (by omega) ip ((key _).mp a)⟩
    exact fun _ _ => (key _).mpr ⟨rp,tp⟩
  have visit : (w.take c).foldl g 0 = j := by
    have step := segment w g (fun i => d+(i-b)) b c (by omega) (by omega) (by omega)
    refine (step ?_).trans (by omega)
    intro i bi ic hi
    dsimp only [g,jumpGate]
    rw [if_neg (by omega), if_neg (by rintro ⟨a,_⟩; omega),
      if_neg (by rintro ⟨a,_⟩; omega), if_pos (by omega)]
    omega
  have hold : (w.take v).foldl g 0 = j := by
    apply segment w g (fun _ => j) c v visit cv hv.le
    intro i ci iv hi
    have miss : ¬(1 ≤ u w[i] ∧ u w[i] ≤ j+1) := by
      intro a
      have vi : v ≤ i := Nat.find_min' ex ⟨ci,hi,(key _).mp a⟩
      omega
    dsimp only [g,jumpGate]
    rw [if_neg (by omega), if_pos ⟨rfl,miss⟩]
  have pass (i : ℕ) (hi : i < w.length) (q : ℕ) (qi : q+e = i) :
      ¬(q = j ∧ ¬(1 ≤ u w[i] ∧ u w[i] ≤ j+1)) := by
    rintro ⟨qj,miss⟩
    have iv : i = v := by omega
    clear qi
    subst i
    exact miss ((key _).mpr ⟨rv,tv⟩)
  have count : (w.take (n+e)).foldl g 0 = n := by
    have step := segment w g (fun i => i-e) v (n+e) (by omega) (by omega) (by omega)
    refine (step ?_).trans (by omega)
    intro i vi il hi
    dsimp only [g,jumpGate]
    rw [if_neg (by omega), if_neg (pass i hi (i-e) (by omega)),
      if_neg (by rintro ⟨a,_⟩; omega), if_pos (by omega)]
    omega
  have last : n+e < w.length := by omega
  have finish : (w.take (n+e+1)).foldl g 0 = d := by
    rw [List.take_succ_eq_append_getElem last, List.foldl_append, count]
    simp only [List.foldl_cons,List.foldl_nil,g,jumpGate]
    rw [if_neg (by omega), if_neg (pass (n+e) last n rfl),
      if_neg (by rintro ⟨a,_⟩; omega), if_neg (by omega)]
  rw [← len, List.take_length] at finish
  exact hw (K j) (Finset.mem_image.mpr ⟨j,Finset.mem_Ioc.mpr ⟨dj,jn⟩,rfl⟩) finish

end GateWidth.Wrap

namespace GateWidth.Wrap

variable {α : Type}
set_option maxHeartbeats 1600000

def Exact (f : ℕ → α → ℕ) (t : α → ℕ) (n d R r : ℕ) (w : List α) :=
  ∀ (e D p : ℕ), Ready f t w n d e r D → n ≤ p → p = e+r → R ≤ r →
    0 < d-r → d-r < n-(d+1) → ∀ hp : p < w.length,
    R ≤ t w[p] → t w[p] < r →
    (∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d → False

/-- The upper cycle has length n−d−1. State n is the accepting sink.
Wait at j and return from B on a label in the smaller interval. -/
def step (f : ℕ → α → ℕ) (t : α → ℕ) (n d R r j B q : ℕ) (a : α) :=
  if n ≤ q then n
  else if q < d then if f q a = q+1 then q+1 else n
  else if q = j ∧ ¬ (R ≤ t a ∧ t a ≤ d) then max (d+1) q
  else if q = B ∧ r ≤ t a ∧ t a ≤ d then r
  else if q+1 < n then q+1 else d+1

def lang (f : ℕ → α → ℕ) (t : α → ℕ) (n d R r j B : ℕ) : Language α :=
  {w : List α | w.foldl (step f t n d R r j B) 0 ≠ d}

def tracks (n d q z : ℕ) :=
  n ≤ q ∨ (q ≤ d ∧ (q = z ∨ q+n+1 ≤ z+d)) ∨ (d < q ∧ q ≤ z)

lemma track_step (f : ℕ → α → ℕ) (t : α → ℕ) (n d R r j B q z : ℕ) (a : α)
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b) (cost : r+n=d+B)
    (h : tracks n d q z) : tracks n d (step f t n d R r j B q a) (f z a) := by
  have hg := hf z a
  unfold tracks at h ⊢
  unfold step
  split
  · omega
  split
  · split
    · by_cases eq : q=z
      · subst z
        omega
      omega
    omega
  split
  · omega
  split
  · omega
  split <;> omega

lemma safe (f : ℕ → α → ℕ) (t : α → ℕ) (n d R r j B : ℕ)
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b) (cost : r+n=d+B) (bn : B < n) :
    admissible f n d (lang f t n d R r j B) := by
  let g := step f t n d R r j B
  have sm := small g {q | q ≠ d} n (by intro q a h; unfold g step; split_ifs <;> omega)
  have run (w : List α) : tracks n d (w.foldl g 0) (w.foldl f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)
    | append_singleton w a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact track_step f t n d R r j B _ _ a hd hf cost ih
  refine ⟨sm.1,sm.2,?_⟩
  intro w hw hn
  change w.foldl g 0 ≠ d
  have h := run w
  unfold tracks at h
  omega

lemma reject (f : ℕ → α → ℕ) (t : α → ℕ) (n d R r j B : ℕ)
    (w : List α) (e D p : ℕ) (ready : Ready f t w n d e r D)
    (cost : r+n=d+B) (dj : d < j) (jb : j=B ∨ j+1=B) (bn : B < n)
    (np : n ≤ p) (pe : p=e+r) (rr : R ≤ r)
    (hp : p < w.length) (rp : R ≤ t w[p]) (pt : t w[p] < r)
    (first : ∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d))
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
    (next : ∀ hi : p+1 < w.length, ¬ (r ≤ t w[p+1] ∧ t w[p+1] ≤ d))
    (choice : ∀ hi : n+D-1 < w.length, j+1=B ↔ R ≤ t w[n+D-1] ∧ t w[n+D-1] ≤ d) :
    w ∉ lang f t n d R r j B := by
  let g := step f t n d R r j B
  have len := ready.len
  have eqn := ready.eqn
  have pre : (w.take j).foldl g 0 = j := by
    apply segment w g (fun i => i) 0 j rfl (by omega) (by omega)
    intro i _ ij hi
    by_cases lt : i < d
    · simp only [g,step,if_neg (show ¬ n ≤ i by omega),if_pos lt,if_pos (ready.pre i hi lt)]
    unfold g step
    split_ifs <;> omega
  have wait : (w.take p).foldl g 0 = j := by
    apply segment w g (fun _ => j) j p pre (by omega) hp.le
    intro i ji ip hi
    simp only [g,step,if_neg (show ¬ n ≤ j by omega),if_neg (show ¬ j < d by omega),
      true_and,if_pos (first i hi (by omega) ip),max_eq_right (show d+1 ≤ j by omega)]
  let u := p+n-j
  have low : p < u := by unfold u; omega
  have high : u ≤ n+D-1 := by unfold u; omega
  have wrap : (w.take u).foldl g 0 = d+1 := by
    let pos (i : ℕ) := if i < u then j+(i-p) else d+1
    have st : (w.take p).foldl g 0 = pos p := by simp [pos,low,wait]
    have run : (w.take u).foldl g 0 = pos u := by
      apply segment w g pos p u st low.le (by omega)
      intro i pi iu hi
      have nogate : ¬ (j+(i-p)=j ∧ ¬ (R ≤ t w[i] ∧ t w[i] ≤ d)) := by
        rintro ⟨eq,bad⟩
        have : i=p := by omega
        subst i
        exact bad ⟨rp,by omega⟩
      have noreturn : ¬ (j+(i-p)=B ∧ r ≤ t w[i] ∧ t w[i] ≤ d) := by
        rintro ⟨eq,hit⟩
        rcases jb with eq'|eq'
        · have : i=p := by omega
          subst i
          omega
        have : i=p+1 := by omega
        subst i
        exact next hi hit
      have hq : j+(i-p) < n := by unfold u at iu; omega
      simp only [pos,if_pos iu,g,step,if_neg (Nat.not_le.mpr hq),
        if_neg (show ¬ j+(i-p) < d by omega),if_neg nogate,if_neg noreturn]
      unfold u
      split_ifs <;> omega
    simpa only [pos,lt_self_iff_false,if_false] using run
  have back : (w.take (n+D-1)).foldl g 0 = j := by
    let pos (i : ℕ) := d+1+(i-u)
    have st : (w.take u).foldl g 0 = pos u := by simp [pos,wrap]
    have run : (w.take (n+D-1)).foldl g 0 = pos (n+D-1) := by
      apply segment w g pos u (n+D-1) st high (by omega)
      intro i ui it hi
      have qj : pos i < j := by unfold pos u; omega
      have qd : d < pos i := by unfold pos; omega
      unfold g step
      have nx : pos (i+1)=pos i+1 := by unfold pos; omega
      rw [nx]
      split_ifs <;> omega
    rw [show pos (n+D-1)=j by unfold pos u; omega] at run
    exact run
  have atB : (w.take (n+D)).foldl g 0 = B := by
    have hw' : n+D-1 < w.length := by omega
    have rule := choice hw'
    rw [show n+D=(n+D-1)+1 by omega,List.take_succ_eq_append_getElem hw',
      List.foldl_append,List.foldl_cons,List.foldl_nil,back]
    by_cases active : R ≤ t w[n+D-1] ∧ t w[n+D-1] ≤ d
    · have eq := rule.mpr active
      unfold g step
      split_ifs <;> omega
    have eq : j=B := by omega
    simp only [g,step,if_neg (show ¬ n ≤ j by omega),if_neg (show ¬ j < d by omega),
      true_and,if_pos active,max_eq_right (show d+1 ≤ j by omega)]
    exact eq
  have reset : (w.take (n+D+1)).foldl g 0 = r := by
    rw [List.take_succ_eq_append_getElem hw,List.foldl_append,List.foldl_cons,
      List.foldl_nil,atB]
    unfold g step
    split_ifs <;> omega
  have tail : (w.take w.length).foldl g 0 = d+w.length-w.length := by
    apply segment w g (fun i => d+i-w.length) (n+D+1) w.length (by omega) hw le_rfl
    intro i it il hi
    have tl := ready.tail i hi (by omega)
    have unit := ready.ht w[i] (d+i-w.length) (by omega) (by omega)
    simp only [g,step,if_neg (show ¬ n ≤ d+i-w.length by omega),
      if_pos (show d+i-w.length < d by omega),if_pos unit]
    omega
  rw [List.take_length,Nat.add_sub_cancel] at tail
  change ¬ w.foldl g 0 ≠ d
  exact fun h => h tail

lemma exact_force (f : ℕ → α → ℕ) (t : α → ℕ) (n d R r : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    Forces f n d 3 (Exact f t n d R r) := by
  classical
  by_cases valid : 0 < d-r ∧ d-r < n-(d+1)
  swap
  · apply Forces.pure
    intro w e D p ready np pe rr pos lt
    exact False.elim (valid ⟨pos,lt⟩)
  let B := n-(d-r)
  have cost : r+n=d+B := by unfold B; omega
  have bn : B < n := by unfold B; omega
  have db : d+1 < B := by unfold B; omega
  let K := lang f t n d R r B B
  let L := lang f t n d R r (B-1) B
  have ak := safe f t n d R r B B hd hf cost bn
  have al := safe f t n d R r (B-1) B hd hf cost bn
  have two : Forces f n d 2 (fun w => w ∈ K ∧ w ∈ L) := by
    refine ⟨{K,L},?_,?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · intro U h
      rcases Finset.mem_insert.mp h with eq|eq
      · rw [eq]; exact ak
      rw [Finset.mem_singleton.mp eq]
      exact al
    intro w hit
    exact ⟨hit K (by simp),hit L (by simp)⟩
  refine (two.joint (noLate_force f t n d r r 0 hd (by omega) hf)).mono (by omega) ?_
  intro w a e D p ready np pe rr pos lt hp rp pt first hw rt td
  have eqn := ready.eqn
  have no (hi : p+1 < w.length) : ¬ (r ≤ t w[p+1] ∧ t w[p+1] ≤ d) := by
    rintro ⟨r1,t1⟩
    obtain ⟨i,wi,di,ri,ti,early,_⟩ := a.2 e r D (p+1) ready le_rfl hi
      (by omega) r1 (by omega) (by omega) (by omega)
    omega
  have prev : n+D-1 < w.length := by omega
  by_cases active : R ≤ t w[n+D-1] ∧ t w[n+D-1] ≤ d
  · exact reject f t n d R r (B-1) B w e D p ready cost (by omega) (by omega) bn
      np pe rr hp rp pt first hw rt td no (fun _ => iff_of_true (by omega) active) a.1.2
  exact reject f t n d R r B B w e D p ready cost (by omega) (by omega) bn
    np pe rr hp rp pt first hw rt td no (fun _ => iff_of_false (by omega) active) a.1.1

end GateWidth.Wrap

open GateWidth

theorem op_3013_large_excess_cover {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d Y : ℕ) (hd : d < n) (hy : Y ≤ n-(d+1)) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Forces f n d (7*n) (GateWidth.Cycle.Test f t n d (fun e r _ =>
      d-r < n-(d+1) ∧ d-r ≤ Y ∧ n-(d+1)+Y ≤ e)) := by
  let M := n-(d+1)
  let R := d-Y
  have hm : d+1+M=n := by unfold M; omega
  have hR : R+Y ≥ d := by unfold R; omega
  have late := noLate_force f t n d d R M hd le_rfl hf
  have zero := noLate_force f t n d d d M hd le_rfl hf
  have start (y : ℕ) (h : y < d+1) := noLate_force f t n d y R 0 hd (by omega) hf
  have wrap (r : ℕ) (_ : r < d+1) := Wrap.exact_force f t n d R r hd hf
  have cyc := Wrap.repeat_force f t n d R hd hf
  refine (zero.joint ((late.joint (Forces.ranged _ _ _ start)).joint
    ((Forces.ranged _ _ _ wrap).joint cyc))).mono (by omega) ?_
  rintro w ⟨hZ,⟨hL,hS⟩,hW,hC⟩ e r D h _ pos hw rt td ⟨hx,hxy,he⟩
  have hr := h.hr
  have eq := h.eqn
  have rr : R ≤ r := by unfold R; omega
  by_cases small : d-r = 0
  · obtain ⟨p,_,_,rp,low,early,_⟩ :=
      hZ e r D (n+D) h hr hw (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  obtain ⟨p,hp,dp,rp,low,early,no⟩ :=
    hL e r D (n+D) h hr hw (by omega) (rr.trans rt) (by omega) (by omega) (by omega)
  have np : n ≤ p := by omega
  have near : p ≤ e+r := by
    by_contra! far
    let y := p-(e+1)
    have ry : r ≤ y := by unfold y; omega
    have yd : y < d+1 := by unfold y; omega
    have py : p=e+1+y := by unfold y; omega
    obtain ⟨i,hi,di,ri,li,ei,_⟩ := hS y yd e r D p h ry hp dp rp (by omega)
      (by omega) (by omega)
    exact no i hi di (by omega) ⟨ri,by omega⟩
  rcases near.eq_or_lt with perfect|before
  · exact hW r (by omega) e D p h np perfect rr (by omega) hx hp rp (by omega) no hw rt td
  exact hC e r D p h np before (by omega) rr hp rp (by omega) no hw rt td
