import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LateMarkerReduction

/-!
# op_3013_timer_realization

Topic: automata   Node: a5b536e9878a

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87684 and state/tools/dfa_fold_clock.py. Realization of the variable gap permutations in the late-marker argument.

Given a permutation schedule changing only the three departing slots at each step and fixed after G, there is a clock on at most Cm modes realizing it whenever Cm≥3G+6m, m is a positive multiple of three and 30m⁴≤G. It allows all 3m initial labels, tracks hot residues on blanks, and can undo any gap of g blanks followed by a hit. In a cold slot or for a short gap the predecessor stays cold throughout.
-/

namespace GateWidth.Fold

def headH (m g : ℕ) := 3*(g%m)+1
def headC (m g : ℕ) := 3*(g%m)+2*((g/m)%2)

def AtHead (m g k : ℕ) := k = headH m g ∨ k = headC m g ∨ k = headC m (g+m+1)

structure Schedule (m G : ℕ) (P : ℕ → ℕ → ℕ) : Prop where
  bij : ∀ g, Set.BijOn (P g) (Set.Iio (3*m)) (Set.Iio (3*m))
  still : ∀ g z, z < 3*m → ¬ AtHead m g (P g z) → P (g+1) z=P g z
  done : ∀ g z, z < 3*m → G ≤ g → P g z=P G z

def afterLabel (m : ℕ) (σ : ℕ → Bool → ℕ) (g z : ℕ) : ℕ :=
  (fun j => σ j false)^[g] (σ (m+z) true)

structure Realizes (m G C : ℕ) (P : ℕ → ℕ → ℕ) (σ : ℕ → Bool → ℕ) : Prop where
  hot : ∀ j < m, σ j false=(j+1)%m
  wait : ∀ z < 3*m, σ (m+z) false=m+z
  bound : ∀ g z, z < 3*m → afterLabel m σ g z < C*m
  last : ∀ g u, G ≤ g → u < m → afterLabel m σ g (3*u+1)=(u+g)%m
  prev : ∀ g z, z < 3*m → ∃ x < 3*m,
    σ (afterLabel m σ g x) true = σ (m+z) true ∧
    (x/3+g)%m=P g z/3 ∧
    (P g z%3 ≠ 1 ∨ g+m < G → ∀ i < g, m ≤ afterLabel m σ i x)

end GateWidth.Fold


namespace GateWidth.Fold.Hardware
set_option maxHeartbeats 1600000

/-- Lanes 0 and 2 share the cycle of cold tracks. Lane 1 is hot. -/
def lane (x : ℕ) := if x=2 then 0 else x%3

def startAt (m x : ℕ) :=
  if x=2 then m else if x%3=2 then x/3-1 else x/3

def shift (m b : ℕ) := if b=2 then m+1 else 0

def track (m b s : ℕ) :=
  if b=1 then headH m s else headC m (s+shift m b)

lemma hot_input (m u : ℕ) :
    lane (3*u+1) = 1 ∧ startAt m (3*u+1) = u := by
  unfold lane startAt
  split_ifs <;> omega

lemma input_lane (x : ℕ) : lane x < 3 := by
  unfold lane
  split <;> omega

lemma start_width {m x : ℕ} (hx : x < 3*m) :
    startAt m x ≤ m ∧ (lane x=1 → startAt m x < m) ∧
      (lane x=2 → startAt m x + 1 < m) := by
  unfold startAt lane
  by_cases eq : x = 2
  · simp [eq]
  rw [if_neg eq, if_neg eq]
  split <;> refine ⟨by omega,fun _ => by omega,fun _ => by omega⟩

lemma cold_mod (m s : ℕ) : headC m (s%(m*2)) = headC m s := by
  unfold headC
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self, Nat.mod_mod]

lemma cold_congr {m s t : ℕ} (h : headC m s = headC m t) :
    s%(m*2) = t%(m*2) := by
  unfold headC at h
  have hp : s%m=t%m := by omega
  have hq : s/m%2=t/m%2 := by omega
  rw [Nat.mod_mul, Nat.mod_mul, hp, hq]

lemma no_wrap {m s t : ℕ} (lo : s < t) (hi : t < s+m) (eq : t%m=s%m) : False := by
  have he : s+(t-s) ≡ s+0 [MOD m] := by
    rw [Nat.add_sub_of_le lo.le, Nat.add_zero]
    exact eq
  have hn : t-s ≡ 0 [MOD m] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl s) he
  change (t-s)%m=0%m at hn
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hn
  omega

lemma offset_exists (g N w : ℕ) (hw : w < N) :
    ∃ r < N, (r+g)%N = w := by
  have h := Nat.mod_lt g (show 0<N by omega)
  refine ⟨(w+N-g%N)%N, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.mod_add_mod, ←Nat.add_mod_mod (w+N-g%N) g N,
    Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hw]

lemma cold_exists (m g y : ℕ) (hy : y < 3*m) (hc : y%3 ≠ 1) :
    ∃ v < m*2, headC m (v+g) = y := by
  have mp : 0 < m := by omega
  have yp : y/3 < m := by omega
  have ex : ∃ w < m*2, headC m w = y := by
    by_cases h : y%3=0
    · refine ⟨y/3, by omega, ?_⟩
      unfold headC
      rw [Nat.div_eq_of_lt yp, Nat.mod_eq_of_lt yp]
      omega
    · refine ⟨y/3+m, by omega, ?_⟩
      unfold headC
      rw [Nat.add_div_right _ mp, Nat.add_mod_right, Nat.div_eq_of_lt yp,
        Nat.mod_eq_of_lt yp]
      omega
  obtain ⟨w,hw,wh⟩ := ex
  obtain ⟨v,hv,ve⟩ := offset_exists g (m*2) w hw
  exact ⟨v,hv,by rw [←cold_mod m (v+g),ve,wh]⟩

/-- The two cold windows at each gap together index 2m consecutive tracks. -/
lemma find_input (m g y : ℕ) (hy : y < 3*m) :
    ∃ x < 3*m, track m (lane x) (startAt m x+g) = y ∧
       (x/3+g)%m=y/3 := by
  by_cases hh : y%3=1
  · obtain ⟨u,hu,ue⟩ := offset_exists g m (y/3) (by omega)
    refine ⟨3*u+1,by omega,?_,?_⟩
    · rw [(hot_input m u).1,(hot_input m u).2]
      simp only [track, if_true, headH, ue]
      omega
    · rwa [show (3*u+1)/3=u by omega]
  obtain ⟨v,hv,ve⟩ := cold_exists m g y hy hh
  have vp : (v+g)%m=y/3 := by unfold headC at ve; omega
  by_cases lt : v < m
  · have hl : lane (3*v)=0 := by unfold lane; split <;> omega
    have ho : startAt m (3*v)=v := by unfold startAt; split_ifs <;> omega
    refine ⟨3*v,by omega,?_,?_⟩
    · simpa [hl,ho,track,shift] using ve
    · rwa [show 3*v/3=v by omega]
  by_cases eq : v=m
  · subst v
    refine ⟨2, by omega, ?_, ?_⟩
    · simpa [lane,startAt,track,shift] using ve
    · rw [Nat.add_mod_left] at vp
      simpa using vp
  let a := v-m
  have ha : 1 ≤ a ∧ a < m := by unfold a; omega
  have hl : lane (3*a+2)=2 := by unfold lane; split <;> omega
  have ho : startAt m (3*a+2)=a-1 := by unfold startAt; split_ifs <;> omega
  refine ⟨3*a+2,by omega,?_,?_⟩
  · rw [hl, ho]
    simp only [track,shift, show ¬(2:ℕ)=1 by decide, if_false, if_true]
    rwa [show a-1+g+(m+1)=v+g by unfold a; omega]
  · rw [show v+g=a+g+m by unfold a; omega, Nat.add_mod_right] at vp
    rwa [show (3*a+2)/3=a by omega]

lemma away {m x g t : ℕ} (hx : x < 3*m) (lt : g ≤ t) (ht : t < startAt m x+g) :
    ¬AtHead m t (track m (lane x) (startAt m x+g)) := by
  obtain ⟨sm,hh,hc⟩ := start_width hx
  have hl := input_lane x
  unfold track shift
  split_ifs with h h'
  · rintro (eq|eq|eq)
    · unfold headH at eq
      exact no_wrap ht (by omega : startAt m x + g < t+m) (by omega)
    · unfold headH headC at eq
      omega
    · unfold headH headC at eq
      omega
  · rintro (eq|eq|eq)
    · unfold headH headC at eq
      omega
    · exact no_wrap (by omega) (by omega) (cold_congr eq)
    · exact no_wrap (by omega) (by omega) (cold_congr eq)
  · rw [Nat.add_zero]
    rintro (eq|eq|eq)
    · unfold headH headC at eq
      omega
    · exact no_wrap ht (by omega) (cold_congr eq)
    · exact no_wrap (by omega) (by omega) (cold_congr eq.symm)

lemma later_lookup {m G x g z : ℕ} {P : ℕ → ℕ → ℕ} (sched : Schedule m G P)
    (hx : x < 3*m) (hz : z < 3*m)
    (he : P g z=track m (lane x) (startAt m x+g)) :
    P (startAt m x+g) z = P g z := by
  have go (t : ℕ) (gt : g ≤ t) (endT : t ≤ startAt m x+g) :
      P t z = P g z := by
    induction t,gt using Nat.le_induction with
    | base => rfl
    | succ t gt ih =>
      have prior := ih (by omega)
      rw [sched.still t z hz (by rw [prior,he]; exact away hx gt endT),prior]
  exact go _ (by omega) le_rfl

end GateWidth.Fold.Hardware

namespace GateWidth.Fold.Hardware
set_option maxHeartbeats 1600000

/-- The first m states advance freely. Next come 3m waiting states and
2m permanent cold states. The three timers share their final cycles. -/
def mode (m G b s : ℕ) :=
  if s<G then 6*m+3*s+b
  else if b=1 then s%m else 4*m+(s+shift m b)%(m*2)

def enter (m G x : ℕ) := mode m G (lane x) (startAt m x)

def miss (m G q : ℕ) : ℕ :=
  if q < m then (q+1)%m
  else if q<4*m then q
  else if q<6*m then 4*m+(q-4*m+1)%(m*2)
  else mode m G ((q-6*m)%3) ((q-6*m)/3+1)

def lookup (m G q : ℕ) : ℕ × ℕ :=
  if q < m then (G, headH m q)
  else if q<6*m then (G, headC m (q-4*m))
  else ((q-6*m)/3, track m ((q-6*m)%3) ((q-6*m)/3))

noncomputable def step (m G : ℕ) (P : ℕ → ℕ → ℕ) (q : ℕ) (c : Bool) : ℕ :=
  if c then
    if m ≤ q ∧ q < 4*m then enter m G (q-m)
    else
      let w := lookup m G q
      enter m G (Function.invFunOn (P w.1) (Set.Iio (3*m)) w.2)
  else miss m G q

lemma read_wait {m G x : ℕ} {P : ℕ → ℕ → ℕ} (hx : x < 3*m) :
    step m G P (m+x) true = enter m G x := by
  simp [step,show m ≤ m+x ∧ m+x < 4*m by omega]

lemma miss_mode {m G b s : ℕ} (mp : 0 < m) (hb : b<3) :
    miss m G (mode m G b s) = mode m G b (s+1) := by
  unfold miss
  by_cases h : s<G
  · rw [show mode m G b s=6*m+3*s+b by rw [mode, if_pos h],
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [show (6*m+3*s+b-6*m)%3=b by omega,
        show (6*m+3*s+b-6*m)/3=s by omega]
  have later : ¬s+1<G := by omega
  by_cases hot : b=1
  · rw [mode, if_neg h, if_pos hot, if_pos (Nat.mod_lt _ mp),
      mode, if_neg later, if_pos hot, Nat.mod_add_mod]
  have cx := Nat.mod_lt (s+shift m b) (show 0 < m*2 by omega)
  rw [mode,if_neg h,if_neg hot,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    mode,if_neg later,if_neg hot,Nat.add_sub_cancel_left,Nat.mod_add_mod]
  rw [show s+shift m b+1=s+1+shift m b by omega]

lemma run {m G g x : ℕ} {P : ℕ → ℕ → ℕ} (mp : 0 < m) (hx : x < 3*m) :
    afterLabel m (step m G P) g x = mode m G (lane x) (startAt m x+g) := by
  unfold afterLabel
  rw [read_wait hx]
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [Function.iterate_succ_apply',ih,Nat.add_succ]
    exact miss_mode mp (input_lane x)

lemma lookup_mode {m G b s : ℕ} (mp : 0 < m) (hb : b<3) :
    lookup m G (mode m G b s) = (min s G, track m b s) := by
  unfold lookup mode
  by_cases h : s<G
  · rw [if_pos h, if_neg (by omega), if_neg (by omega), min_eq_left h.le]
    rw [show (6*m+3*s+b-6*m)%3=b by omega,
        show (6*m+3*s+b-6*m)/3=s by omega]
  rw [if_neg h,min_eq_right (by omega)]
  by_cases hot : b=1
  · rw [if_pos hot, if_pos (Nat.mod_lt _ mp), track, if_pos hot]
    simp [headH]
  have cx := Nat.mod_lt (s+shift m b) (show 0 < m*2 by omega)
  rw [if_neg hot,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,
      cold_mod,track,if_neg hot]

lemma hit_mode {m G b s z : ℕ} {P : ℕ → ℕ → ℕ} (mp : 0 < m) (hb : b<3)
    (sched : Schedule m G P) (hz : z < 3*m) (he : P s z=track m b s) :
    step m G P (mode m G b s) true = enter m G z := by
  have nowait : ¬(m ≤ mode m G b s ∧ mode m G b s < 4*m) := by
    have sm := Nat.mod_lt s mp
    unfold mode
    split_ifs <;> omega
  have read : P (min s G) z=track m b s := by
    rcases le_total s G with le|le
    · rwa [min_eq_left le]
    rw [min_eq_right le,←sched.done s z hz le,he]
  simp only [step,if_true,if_neg nowait,lookup_mode mp hb]
  rw [←read]
  exact congrArg (enter m G) ((sched.bij _).injOn.leftInvOn_invFunOn (show z ∈ Set.Iio (3*m) from hz))

end GateWidth.Fold.Hardware

open GateWidth.Fold GateWidth.Fold.Hardware in

theorem op_3013_timer_realization (m G C : ℕ) (mp : 0 < m) (md : 3∣m)
    (gl : 30*m^4 ≤ G) (cc : 3*G+6*m≤C*m) (P : ℕ→ℕ→ℕ) (sched : Schedule m G P) :
    ∃ σ, Realizes m G C P σ := by
  refine ⟨step m G P,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp [step,miss,hj]
  · intro z hz
    simp [step,miss,show ¬m+z < m by omega,show m+z<4*m by omega]
  · intro g x hx
    rw [run mp hx]
    have hl := input_lane x
    have ph := Nat.mod_lt (startAt m x+g) mp
    have pc := Nat.mod_lt (startAt m x+g+shift m (lane x)) (show 0 < m*2 by omega)
    unfold mode
    split_ifs <;> omega
  · intro g u gg hu
    rw [run mp (show 3*u+1<3*m by omega), (hot_input m u).1, (hot_input m u).2]
    rw [mode,if_neg (by omega),if_pos rfl]
  · intro g z hz
    have hy : P g z < 3*m := (sched.bij g).mapsTo (show z ∈ Set.Iio (3*m) from hz)
    obtain ⟨x,hx,he,phase⟩ := find_input m g _ hy
    refine ⟨x,hx,?_,phase,?_⟩
    · rw [run mp hx,read_wait hz]
      apply hit_mode mp (input_lane x) sched hz
      exact (later_lookup sched hx hz he.symm).trans he.symm
    · rintro h i hi
      rw [run mp hx]
      obtain ⟨sw,_,_⟩ := start_width hx
      unfold mode
      split
      · omega
      split
      · rename_i hot
        rw [hot,track,if_pos rfl] at he
        unfold headH at he
        omega
      · omega
