import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_consecutive_window_rule

Topic: automata   Node: 40e5919ca19b

Provenance: helper lemma. OP-3013, arXiv:2612.05989 Section 5. Experiments 83775 and 83801 with dfa_shift_scan. Consecutive shifts extend the window comparisons to unknown suffix cuts using a bounded register.

For any counter f on natural states with q+1 ≤ f(q,a) for every state and letter and arbitrary natural letter labels t, the rule ColorRule holds when d<n. On each permitted window eighteen admissible factors suffice to force constancy of a given Boolean letter test on two consecutive shifts and equality of the terminal label with r when its nominal position and successor lie in the window.
-/

namespace GateWidth.Color
variable {α : Type}

def scan (g : ℕ → α → ℕ → ℕ) (w : List α) (L v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if hi : L+i+v < w.length then g (L+i) w[L+i+v] (scan g w L v i) else 0

def Agreement (f : ℕ → α → ℕ) (t : α → ℕ) (n d L H S δ y : ℕ)
    (g : ℕ → α → ℕ → ℕ) (w : List α) :=
  ∀ (e r D : ℕ), Ready f t w n d e r D → r ≤ y →
    n-S+δ+1+d=w.length+y → scan g w L 0 H = scan g w L δ H

def ParityRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ (L H S δ y : ℕ) (g : ℕ → α → ℕ → ℕ),
    (∀ q a z, z ≤ 2 → g q a z ≤ 2) →
    1 ≤ H → 2*H+1 ≤ S → d+1 ≤ L → L+H ≤ n-S+1 → H ≤ δ →
    d+1+δ ≤ L+H → y+S ≤ d →
    Forces f n d 3 (Agreement f t n d L H S δ y g)

def Constant (f : ℕ → α → ℕ) (t : α → ℕ) (n d L H S e : ℕ)
    (b : α → Bool) (w : List α) :=
  ∀ (r D : ℕ), Ready f t w n d e r D → S+1 ≤ d-r →
    ∀ i j, ∀ hi : i < w.length, ∀ hj : j < w.length, L+e ≤ i+1 → i ≤ j →
      j < L+H+e → b w[i] = b w[j]

def Equal (f : ℕ → α → ℕ) (t : α → ℕ) (n d L H S e : ℕ) (w : List α) :=
  ∀ (r D : ℕ), Ready f t w n d e r D → S+1 ≤ d-r →
    L ≤ n-(d-r) → n-(d-r)+1 < L+H →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d → t w[n+D] = r

def ColorRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ (L H S e : ℕ) (b : α → Bool),
    1 ≤ H → 2*H+1 ≤ S → d+1 ≤ L → L+H ≤ n-S+1 → H+1 ≤ e →
    d+1+e ≤ L+H → S+1 ≤ d →
    Forces f n d 18 (fun w => Constant f t n d L H S e b w ∧ Equal f t n d L H S e w)

end GateWidth.Color

namespace GateWidth.Color
variable {α : Type}

set_option maxHeartbeats 1400000

/-- One color initiates a second visit. The window has three memory values
and the jump clears the register before another letter is read. -/
structure Machine (α : Type) where
  f : ℕ → α → ℕ
  g : ℕ → α → ℕ → ℕ
  n : ℕ
  d : ℕ
  L : ℕ
  H : ℕ
  Z : ℕ
  S : ℕ
  E : ℕ
  Δ : ℕ
  y : ℕ
  b : ℕ
  hf : ∀ q x, q+1 ≤ f q x
  hg : ∀ j a v, v ≤ 2 → g j a v ≤ 2
  hl : d < L
  hh : 1 ≤ H
  hz : Z+1=L+H
  he : Z ≤ E
  hn : E+S=n
  mem : 2*H+1 ≤ S
  down : d < Z+1-Δ
  back : Z+1-Δ ≤ L
  hy : y+S ≤ d

namespace Machine
variable (P : Machine α)

def sink := (P.n, (0 : ℕ))

def step (p : ℕ × ℕ) (a : α) : ℕ × ℕ :=
  let (i,v) := p
  if P.n ≤ i then P.sink
  else if i < P.d then if P.f i a = i+1 then (i+1,0) else P.sink
  else if i=P.Z ∧ P.g i a v=P.b then (P.Z+1-P.Δ,0)
  else if i=P.E then (P.y,0)
  else if P.L ≤ i ∧ i < P.Z then (i+1,P.g i a v)
  else (i+1,0)

def lang : Language α := {w : List α | (w.foldl P.step (0,0)).1 ≠ P.d}

lemma bounds :
    P.d < P.L ∧ P.L ≤ P.Z ∧ P.Z ≤ P.E ∧ P.E < P.n ∧ P.E+P.S=P.n ∧
    P.d < P.Z+1-P.Δ ∧ P.Z+1-P.Δ ≤ P.L ∧ P.y+P.S ≤ P.d ∧ P.Z+1=P.L+P.H := by
  have := P.hl
  have := P.hh
  have := P.hz
  have := P.he
  have := P.hn
  have := P.mem
  have := P.down
  have := P.back
  have := P.hy
  omega

def shape (p : ℕ × ℕ) : Prop :=
  p=P.sink ∨ (p.1 ≤ P.E ∧ (p.2=0 ∨ (P.L ≤ p.1 ∧ p.1 ≤ P.Z ∧ p.2 ≤ 2)))

lemma envelope :
    ∃ Q : Finset (ℕ × ℕ), Q.card ≤ P.n+1 ∧ ∀ q, P.shape q → q ∈ Q := by
  have sz := P.bounds
  have mem := P.mem
  let B := (Finset.range (P.E+1)).image (fun i => (i,(0:ℕ)))
  let W := Finset.Icc P.L P.Z
  let X := W ×ˢ Finset.Ioc (0:ℕ) 2
  refine ⟨insert P.sink (B ∪ X), ?_, ?_⟩
  · have b : B.card ≤ P.E+1 := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (f := fun i => (i,(0:ℕ))) (s := Finset.range (P.E+1)))
    have w : W.card = P.H := by simp only [W,Nat.card_Icc]; omega
    have x : X.card = P.H*2 := by
      simp only [X,Finset.card_product,Nat.card_Ioc,Nat.sub_zero,w]
    have := Finset.card_union_le B X
    exact (Finset.card_insert_le _ _).trans (by omega)
  · rintro ⟨i,v⟩ h
    dsimp only [shape] at h
    rcases h with eq|⟨hi,hv⟩
    · rw [eq]; exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    by_cases v0 : v=0
    · subst v
      exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
    obtain ⟨wl,wr,vl⟩ := hv.resolve_left v0
    exact Or.inr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨wl,wr⟩,Finset.mem_Ioc.mpr ⟨by omega,vl⟩⟩)

lemma step_shape (p : ℕ × ℕ) (a : α) (h : P.shape p) : P.shape (P.step p a) := by
  have sz := P.bounds
  have base (i : ℕ) (hi : i ≤ P.E) : P.shape (i,0) := Or.inr ⟨hi,Or.inl rfl⟩
  have sn : P.shape P.sink := Or.inl rfl
  rcases p with ⟨i,v⟩
  dsimp only [step]
  split
  · exact sn
  dsimp only [shape,sink] at h
  have hi : i ≤ P.E ∧ v ≤ 2 := by
    rcases h with eq|h
    · have := (Prod.mk.inj eq).1
      omega
    omega
  split
  · split
    · exact base _ (by omega)
    exact sn
  split
  · exact base _ (by omega)
  split
  · exact base _ (by omega)
  split
  · change P.shape (i+1,P.g i a v)
    exact Or.inr ⟨show i+1 ≤ P.E by omega,Or.inr
      ⟨show P.L ≤ i+1 by omega,show i+1 ≤ P.Z by omega,P.hg _ _ _ hi.2⟩⟩
  exact base _ (by omega)

def tracks (i z : ℕ) : Prop :=
  P.n ≤ i ∨ (i ≤ P.d ∧ (i=z ∨ i+P.n+1 ≤ z+P.d)) ∨ (P.d < i ∧ i ≤ z)

lemma step_tracks (p : ℕ × ℕ) (z : ℕ) (a : α) (h : P.tracks p.1 z) :
    P.tracks (P.step p a).1 (P.f z a) := by
  have sz := P.bounds
  have hg := P.hf z a
  rcases p with ⟨i,v⟩
  have sn : P.tracks P.sink.1 (P.f z a) := Or.inl le_rfl
  dsimp only [tracks] at h
  dsimp only [step]
  split
  · exact sn
  split
  · split
    · change P.tracks (i+1) (P.f z a)
      unfold tracks
      by_cases eq : i=z
      · subst z
        omega
      omega
    exact sn
  split
  · change P.tracks (P.Z+1-P.Δ) (P.f z a)
    unfold tracks
    omega
  split
  · change P.tracks P.y (P.f z a)
    unfold tracks
    omega
  split <;> change P.tracks (i+1) (P.f z a) <;> unfold tracks <;> omega

lemma safe : admissible P.f P.n P.d P.lang := by
  have run (w : List α) : P.shape (w.foldl P.step (0,0)) ∧
      P.tracks (w.foldl P.step (0,0)).1 (w.foldl P.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩,Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact ⟨P.step_shape _ x ih.1,P.step_tracks _ _ x ih.2⟩
  obtain ⟨Q,hcard,hQ⟩ := P.envelope
  let T : ℕ × ℕ → Language α := fun q => {w : List α | (w.foldl P.step q).1 ≠ P.d}
  have sub : Set.range P.lang.leftQuotient ⊆ T '' (Q : Set (ℕ × ℕ)) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨v.foldl P.step (0,0), hQ _ (run v).1, Language.ext fun w => ?_⟩
    change (w.foldl P.step (v.foldl P.step (0,0))).1 ≠ P.d ↔
      ((v++w).foldl P.step (0,0)).1 ≠ P.d
    rw [List.foldl_append]
  have fin := Q.finite_toSet.image T
  refine ⟨Language.IsRegular.of_finite_range_leftQuotient (fin.subset sub), ?_, ?_⟩
  · unfold myhill_nerode_index
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard sub fin).trans ((Set.ncard_image_le (f := T) Q.finite_toSet).trans ?_)
    rw [Set.ncard_coe_finset]
    exact hcard
  · intro w hw hw'
    change (w.foldl P.step (0,0)).1 ≠ P.d
    have h := (run w).2
    have := P.bounds
    unfold tracks at h
    omega

noncomputable def atTime (w : List α) (i : ℕ) := (w.take i).foldl P.step (0,0)

lemma next (w : List α) (i : ℕ) (hi : i < w.length) :
    P.atTime w (i+1) = P.step (P.atTime w i) w[i] := by
  simp only [atTime,List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- Starting with a cleared register, take the entire statistic and perform
its chosen transition at the last coordinate, before a possible return. -/
lemma visit (w : List α) (v : ℕ) (hw : P.Z+v < w.length)
    (start : P.atTime w (P.L+v) = (P.L,0)) :
    P.atTime w (P.Z+v+1) =
      if scan P.g w P.L v P.H = P.b then (P.Z+1-P.Δ,0)
      else if P.Z=P.E then (P.y,0) else (P.Z+1,0) := by
  have sz := P.bounds
  have part (i : ℕ) (hi : i < P.H) :
      P.atTime w (P.L+i+v) = (P.L+i,scan P.g w P.L v i) := by
    induction i with
    | zero => simpa only [scan,Nat.add_zero] using start
    | succ i ih =>
      have il : P.L+i < P.Z := by omega
      have iw : P.L+i+v < w.length := by omega
      rw [show P.L+(i+1)+v=P.L+i+v+1 by omega,P.next _ _ iw,ih (by omega)]
      have no : ¬ (P.L+i=P.Z ∧ P.g (P.L+i) w[P.L+i+v] (scan P.g w P.L v i)=P.b) := by
        intro bad
        exact il.ne bad.1
      simp only [step,if_neg (show ¬ P.n ≤ P.L+i by omega),
        if_neg (show ¬ P.L+i < P.d by omega),if_neg no,
        if_neg (show P.L+i ≠ P.E by omega),
        if_pos (show P.L ≤ P.L+i ∧ P.L+i < P.Z by omega),
        scan,dif_pos iw,Nat.succ_eq_add_one,← Nat.add_assoc]
  have last : P.L+(P.H-1)=P.Z := by omega
  have atZ := part (P.H-1) (by omega)
  rw [last] at atZ
  have code : P.g P.Z w[P.Z+v] (scan P.g w P.L v (P.H-1)) =
      scan P.g w P.L v P.H := by
    have eq : scan P.g w P.L v (P.H-1+1) =
        P.g P.Z w[P.Z+v] (scan P.g w P.L v (P.H-1)) := by
      rw [scan]
      simp only [last,dif_pos hw]
    rw [show P.H-1+1=P.H by omega] at eq
    exact eq.symm
  rw [P.next _ _ hw,atZ]
  simp only [step,if_neg (show ¬ P.n ≤ P.Z by omega),if_neg (show ¬ P.Z < P.d by omega),
    true_and,code,lt_self_iff_false,and_false,if_false]

lemma reject {t : α → ℕ} (w : List α) (e r D : ℕ)
    (ready : Ready P.f t w P.n P.d e r D) (ry : r ≤ P.y)
    (length : P.E+P.Δ+1+P.d=w.length+P.y)
    (jump : scan P.g w P.L 0 P.H=P.b) (pass : scan P.g w P.L P.Δ P.H ≠ P.b) :
    w ∉ P.lang := by
  have sz := P.bounds
  have len := ready.len
  have eqn := ready.eqn
  have pre : P.atTime w (P.L+0) = (P.L,0) := by
    apply wsegment w P.step (fun i => (i,0)) 0 P.L (by simp) (by omega) (by omega)
    intro i _ il hi
    by_cases low : i < P.d
    · simp only [step,if_neg (show ¬ P.n ≤ i by omega),if_pos low,if_pos (ready.pre i hi low)]
    dsimp only [step]
    split_ifs <;> first | rfl | omega
  have one := P.visit w 0 (by omega) pre
  rw [if_pos jump] at one
  have mid : P.atTime w (P.L+P.Δ) = (P.L,0) := by
    have st : (w.take (P.Z+1)).foldl P.step (0,0) = (P.Z+1-P.Δ,0) := one
    have run := wsegment w P.step (fun i => (i-P.Δ,0)) (P.Z+1) (P.L+P.Δ)
      st (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at run
    apply run
    intro i lo hi iw
    have nx : i+1-P.Δ=i-P.Δ+1 := by omega
    rw [nx]
    dsimp only [step]
    split_ifs <;> first | rfl | omega
  have two := P.visit w P.Δ (by omega) mid
  rw [if_neg pass] at two
  have reset : P.atTime w (P.E+P.Δ+1) = (P.y,0) := by
    by_cases endAt : P.Z=P.E
    · rw [if_pos endAt,endAt] at two
      exact two
    rw [if_neg endAt] at two
    have st : (w.take (P.Z+P.Δ+1)).foldl P.step (0,0) =
        (P.Z+P.Δ+1-P.Δ,0) := by
      rw [show P.Z+P.Δ+1-P.Δ=P.Z+1 by omega]
      exact two
    have run := wsegment w P.step (fun i => (i-P.Δ,0))
      (P.Z+P.Δ+1) (P.E+P.Δ) st (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at run
    have atE : P.atTime w (P.E+P.Δ) = (P.E,0) := by
      apply run
      intro i lo hi iw
      have nx : i+1-P.Δ=i-P.Δ+1 := by omega
      rw [nx]
      dsimp only [step]
      split_ifs <;> first | rfl | omega
    rw [P.next _ _ (by omega),atE]
    dsimp only [step]
    split_ifs <;> first | rfl | omega
  have tail : (w.take w.length).foldl P.step (0,0) = (P.d+w.length-w.length,0) := by
    apply wsegment w P.step (fun i => (P.d+i-w.length,0)) (P.E+P.Δ+1) w.length
      (by rw [show P.d+(P.E+P.Δ+1)-w.length=P.y by omega]; exact reset)
      (by omega) le_rfl
    intro i ha hi hw
    have tl := ready.tail i hw (by omega)
    have unit := ready.ht w[i] (P.d+i-w.length) (by omega) (by omega)
    simp only [step,if_neg (show ¬ P.n ≤ P.d+i-w.length by omega),
      if_pos (show P.d+i-w.length < P.d by omega),if_pos unit]
    congr 1
    omega
  rw [List.take_length,Nat.add_sub_cancel] at tail
  change ¬ (w.foldl P.step (0,0)).1 ≠ P.d
  rw [tail]
  simp

end Machine

lemma parity_rule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) : ParityRule f t n d := by
  classical
  intro L H S δ y g hg hh mem hl fit shift down hy
  let Q (b : ℕ) (w : List α) := ∀ e r D, Ready f t w n d e r D → r ≤ y →
    n-S+δ+1+d=w.length+y → scan g w L 0 H=b → scan g w L δ H=b
  have each (b : ℕ) (_ : b < 3) : Forces f n d 1 (Q b) := by
    let P : Machine α := ⟨f,g,n,d,L,H,L+H-1,S,n-S,δ,y,b,hf,hg,hl,hh,
      by omega,by omega,Nat.sub_add_cancel (by omega),mem,by omega,by omega,hy⟩
    refine ⟨{P.lang},by simp,by simpa using P.safe,?_⟩
    intro w hit e r D ready ry eq jump
    by_contra bad
    exact P.reject w e r D ready ry eq jump bad (hit P.lang (Finset.mem_singleton_self _))
  refine (Forces.ranged 3 1 Q each).mono (by simp) ?_
  intro w all e r D ready ry eq
  have bound (i : ℕ) : scan g w L 0 i ≤ 2 := by
    induction i with
    | zero => simp [scan]
    | succ i ih =>
      rw [scan]
      split
      · exact hg _ _ _ ih
      omega
  exact (all _ (show scan g w L 0 H < 3 from Nat.lt_succ_of_le (bound H))
    e r D ready ry eq rfl).symm

end GateWidth.Color

namespace GateWidth.Color
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 1200000

/-- Zero records no hit. The other values record the first hit's parity. -/
private def firstStep (b : α → Bool) (c : Bool) (q : ℕ) (a : α) (z : ℕ) :=
  if b a = c ∧ z = 0 then q%2+1 else z

private lemma first_empty (b : α → Bool) (c : Bool) (w : List α) (L v H : ℕ)
    (miss : ∀ i, ∀ hi : i < w.length, L+v ≤ i → i < L+H+v → b w[i] ≠ c) :
    scan (firstStep b c) w L v H = 0 := by
  induction H with
  | zero => rfl
  | succ k ih =>
    rw [scan]
    split
    next h =>
      rw [firstStep, if_neg (fun z => miss _ h (by omega) (by omega) z.1)]
      exact ih (fun i hi lo hi' => miss i hi lo (by omega))
    rfl

private lemma first_seen (b : α → Bool) (c : Bool) (w : List α) (L v j : ℕ)
    (hj : j < w.length) (low : L+v ≤ j) (hit : b w[j] = c)
    (miss : ∀ i, ∀ hi : i < w.length, L+v ≤ i → i < j → b w[i] ≠ c)
    (H : ℕ) (stop : j < L+H+v) (len : L+H+v ≤ w.length) :
    scan (firstStep b c) w L v H = (j-v)%2+1 := by
  induction H with
  | zero => omega
  | succ k ih =>
    have hw : L+k+v < w.length := by omega
    rw [scan, dif_pos hw]
    by_cases eq : j=L+k+v
    · subst j
      rw [first_empty b c w L v k miss]
      simp [firstStep, hit]
    rw [ih (by omega) (by omega)]
    simp [firstStep]

/-- If the first letter fails a test, the first later success changes the
empty code or flips the parity when the window moves by one. -/
private lemma first_same (b : α → Bool) (w : List α) (L H e : ℕ)
    (he : 1 ≤ e) (len : L+H+e ≤ w.length)
    (both : ∀ c, scan (firstStep b c) w L e H = scan (firstStep b c) w L (e-1) H)
    (start : L+(e-1) < w.length) (i : ℕ) (hi : i < w.length)
    (lo : L+e ≤ i+1) (up : i < L+H+e) :
    b w[L+(e-1)] = b w[i] := by
  classical
  by_contra bad
  have il : L+e ≤ i := by
    by_contra! no
    have h : i=L+(e-1) := by omega
    subst i
    exact bad rfl
  have ex : ∃ j, ∃ hj : j < w.length, L+e ≤ j ∧ j < L+H+e ∧ b w[j] = b w[i] :=
    ⟨i,hi,il,up,rfl⟩
  let z := Nat.find ex
  obtain ⟨hz,zl,zu,yes⟩ := (show ∃ hz : z < w.length,
    L+e ≤ z ∧ z < L+H+e ∧ b w[z] = b w[i] from Nat.find_spec ex)
  have before (j : ℕ) (hj : j < w.length) (jl : L+(e-1) ≤ j) (jz : j < z) :
      b w[j] ≠ b w[i] := by
    by_cases h : L+e ≤ j
    · exact fun eq => Nat.find_min ex jz ⟨hj,h,by omega,eq⟩
    have : j=L+(e-1) := by omega
    subst j
    exact bad
  have eq := both (b w[i])
  have seen := first_seen b (b w[i]) w L e z hz zl yes
    (fun j hj low => before j hj (by omega)) H zu len
  rw [seen] at eq
  by_cases late : z < L+H+(e-1)
  · rw [first_seen b (b w[i]) w L (e-1) z hz (by omega) yes before H late (by omega)] at eq
    omega
  rw [first_empty b (b w[i]) w L (e-1) H
    (fun j hj low high => before j hj low (by omega))] at eq
  omega

/-- The terminal test instead updates at every hit of the diagonal. -/
private def lastStep (t : α → ℕ) (n d q : ℕ) (a : α) (z : ℕ) :=
  if d+q ≤ t a+n then q%2+1 else z

private lemma last_seen (t : α → ℕ) (n d : ℕ) (w : List α) (L v q : ℕ)
    (hq : q+v < w.length) (low : L ≤ q) (hit : d+q ≤ t w[q+v]+n)
    (H : ℕ) (stop : q < L+H) (len : L+H+v ≤ w.length)
    (miss : ∀ i, ∀ hi : i+v < w.length, q < i → i < L+H → t w[i+v]+n < d+i) :
    scan (lastStep t n d) w L v H = q%2+1 := by
  induction H with
  | zero => omega
  | succ k ih =>
    have hw : L+k+v < w.length := by omega
    rw [scan,dif_pos hw,lastStep]
    by_cases eq : q=L+k
    · subst q
      rw [if_pos hit]
    rw [if_neg (not_le_of_gt (miss (L+k) hw (by omega) (by omega)))]
    exact ih (by omega) (by omega) (fun i hi lo hi' => miss i hi lo (by omega))

private lemma exact_label (L H S e : ℕ) (w : List α)
    (he : 1 ≤ e) (len : L+H+e ≤ w.length)
    (eq : scan (lastStep t n d) w L e H = scan (lastStep t n d) w L (e-1) H)
    (r D : ℕ) (rdy : Ready f t w n d e r D) (cap : S+1 ≤ d-r)
    (lo : L ≤ n-(d-r)) (up : n-(d-r)+1 < L+H)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) : t w[n+D] = r := by
  have ht := rdy.len
  have er := rdy.eqn
  have dn := rdy.hd
  let q := n-(d-r)
  have qd : d+q=n+r := by unfold q; omega
  have qa : q+e=n+D := by omega
  have qb : q+1+(e-1)=n+D := by omega
  by_contra ne
  have ha : q+e < w.length := by omega
  have hb : q+1+(e-1) < w.length := by omega
  have a : d+q ≤ t w[q+e]+n := by
    simpa only [qa] using (show d+q ≤ t w[n+D]+n by omega)
  have b : d+(q+1) ≤ t w[q+1+(e-1)]+n := by
    simpa only [qb] using (show d+(q+1) ≤ t w[n+D]+n by omega)
  have first := last_seen t n d w L e q ha lo a H (by omega) len (by
    intro i hi qi _
    have := rdy.tail (i+e) hi (by omega)
    omega)
  have second := last_seen t n d w L (e-1) (q+1) hb (by omega) b H up (by omega) (by
    intro i hi qi _
    have := rdy.tail (i+(e-1)) hi (by omega)
    omega)
  rw [first,second] at eq
  omega

private lemma paired_scans (hd : d < n) (rule : ParityRule f t n d)
    (L H S e : ℕ) (hh : 1 ≤ H) (mem : 2*H+1 ≤ S)
    (dl : d+1 ≤ L) (up : L+H ≤ n-S+1) (he : H+1 ≤ e)
    (land : d+1+e ≤ L+H) (sd : S+1 ≤ d)
    (g : ℕ → α → ℕ → ℕ) (bound : ∀ q a z, z ≤ 2 → g q a z ≤ 2) :
    Forces f n d 6 (fun w => ∀ r D, Ready f t w n d e r D → S+1 ≤ d-r →
      scan g w L e H = scan g w L (e-1) H) := by
  have a := rule L H S e (d-S) g bound hh mem dl up (by omega) land (by omega)
  have b := rule L H S (e-1) (d-S-1) g bound hh mem dl up (by omega) (by omega) (by omega)
  refine (a.joint b).mono le_rfl ?_
  intro w h r D rdy cap
  have := rdy.len
  exact (h.1 e r D rdy (by omega) (by omega)).symm.trans
    (h.2 e r D rdy (by omega) (by omega))

lemma color_rule (hd : d < n) (rule : ParityRule f t n d) : ColorRule f t n d := by
  intro L H S e b hh mem dl up he land sd
  have pairs := paired_scans hd rule L H S e hh mem dl up he land sd
  have bits (c : Bool) := pairs (firstStep b c) (by
    intro q a z hz
    unfold firstStep
    split <;> omega)
  have last := pairs (lastStep t n d) (by
    intro q a z hz
    unfold lastStep
    split <;> omega)
  refine (((bits false).joint (bits true)).joint last).mono le_rfl ?_
  intro w data
  constructor
  · intro r D rdy cap i j hi hj lo ij ju
    have := rdy.len
    have limit : L+H+e ≤ w.length := by omega
    have start : L+(e-1) < w.length := by omega
    have both (c : Bool) : scan (firstStep b c) w L e H =
        scan (firstStep b c) w L (e-1) H := by
      cases c with
      | false => exact data.1.1 r D rdy cap
      | true => exact data.1.2 r D rdy cap
    have same := first_same b w L H e (by omega) limit both start
    exact (same i hi lo (by omega)).symm.trans (same j hj (by omega) ju)
  intro r D rdy cap low high hw rt _
  have := rdy.len
  exact exact_label L H S e w (by omega) (by omega) (data.2 r D rdy cap) r D rdy cap
    low high hw rt

end GateWidth.Color

theorem op_3013_consecutive_window_rule {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Color.ColorRule f t n d := by
  exact GateWidth.Color.color_rule hd (GateWidth.Color.parity_rule f t n d hd hf)
