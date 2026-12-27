import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_full_path_long_tail_cover

Topic: automata   Node: edc0ccf15cce

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. Long-suffix step for OP-3013. The extra path hypothesis is precisely what op_3013_progress_base_cover provides. Experiment 83063 and the dfa_two_pass tool check the scan coordinates.

For d<n, an advancing counter and natural letter labels, at most 338 n admissible factors jointly exclude the prepared words with the full base-cover unit-step property, positive D, d−r at least n−d−1 and terminal label in [r,d].
-/

namespace GateWidth.Cycle
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}

set_option maxHeartbeats 1200000

def Miss (f : ℕ → α → ℕ) (t : α → ℕ) (n d h b y : ℕ)
    (scan : ℕ → α → Prop) (fire : α → Prop) (w : List α) : Prop :=
  b+n ≤ d+h → y+n ≤ d+h → ∀ (e r D p P : ℕ),
      Ready f t w n d e r D → Prepared f n w → r ≤ y →
      h ≤ p → p+1 = b+P → P ≤ e+1 → h+P+1+d = w.length+y →
      (∀ i, ∀ hi : i < w.length, d ≤ i → i < h → ¬ scan i w[i]) →
      (∀ i, ∀ hi : i < w.length, h ≤ i → i < p → ¬ fire w[i]) →
      (∀ hp : p < w.length, fire w[p]) →
      (∃ i, ∃ hi : i < w.length, d+P ≤ i ∧ i < h+P ∧ scan (i-P) w[i]) → False

lemma miss (g : Rule f t n d) (h b y : ℕ) (scan : ℕ → α → Prop) (fire : α → Prop)
    (dh : d < h) (room : h+(h-d)+1 ≤ n) :
    Forces f n d 1 (Miss f t n d h b y scan fire) := by
  classical
  by_cases rb : b+n ≤ d+h
  swap
  · exact Forces.pure (fun _ h => False.elim (rb h))
  by_cases ry : y+n ≤ d+h
  swap
  · exact Forces.pure (fun _ _ h => False.elim (ry h))
  obtain ⟨K,ok,reject⟩ := g h b y scan fire dh room rb ry
  refine ⟨{K}, by simp, by simpa using ok, ?_⟩
  intro w hw _ _ e r D p P ready prep a b c s l no wait hit sig
  exact reject w e r D p P ready prep a b c s l no wait hit sig (hw K (Finset.mem_singleton_self _))

def Test (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (A : ℕ → ℕ → ℕ → Prop) (w : List α) : Prop :=
  ∀ (e r D : ℕ), Ready f t w n d e r D → Prepared f n w → 0 < D →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d → A e r D → False

lemma diagonal (g : Rule f t n d) (M k : ℕ) (m : d+1+M=n)
    (hk : k=M/16) (hm : 32 ≤ M) :
    Forces f n d n (Test f t n d (fun _ r D => M < d-r ∧ D ≤ 6*k)) := by
  let h := d+6*k
  let P := M+2
  let b := h+1-P
  let y (e : ℕ) := h+1-e
  let scan (e i : ℕ) (a : α) := t a ≤ d ∧ i < t a+e+1
  have each (e : ℕ) (_ : e < n) :=
    miss g h b (y e) (scan e) (fun _ => True) (by unfold h; omega) (by unfold h; omega)
  refine (Forces.ranged _ _ _ each).mono (by simp) ?_
  intro w hw e r D ready prep pos he rt td H
  have l := ready.len
  have s := ready.eqn
  have ms := hw e (by omega)
  dsimp only [b,y,h,P,scan] at ms
  refine ms (by omega) (by omega) e r D (d+6*k) (M+2) ready prep (by omega)
    le_rfl (by omega) (by omega) (by omega) ?_ (by intros; omega) (fun _ => trivial) ?_
  · intro i hi di ih hs
    have := (ready.letters i hi).2
    omega
  exact ⟨n+D,he,by omega,by omega,td,by omega⟩

def bandTest (f : ℕ → α → ℕ) (t : α → ℕ) (n d M k R : ℕ) :=
  Test f t n d (fun _ r D => M < d-r ∧ 6*k < D ∧ R ≤ r ∧ r < R+k)

lemma large (g : Rule f t n d) (hf : ∀ q a, q+1 ≤ f q a)
    (M k R : ℕ) (m : d+1+M=n) (hk : k=M/16) (hm : 32 ≤ M) :
    Forces f n d (40*k) (bandTest f t n d M k R) := by
  by_cases fit : R+M ≤ d
  swap
  · apply Forces.pure
    intro w e r D _ _ _ _ _ _ hx
    omega
  let h := d+4*k
  let y := R+3*k+1
  let fire (a : α) := R ≤ t a ∧ t a ≤ d
  let scan (i : ℕ) (a : α) := d < i ∧ fire a
  have each (z : ℕ) (_ : z < 4*k+1) :=
    miss g h (h+1-(M+z)) y scan fire (by unfold h; omega) (by unfold h; omega)
  have late := noLate_force f t n d (R+2*k) R M (by omega) (by omega) hf
  refine (late.joint (Forces.ranged _ _ _ each)).mono (by omega) ?_
  intro w hp e r D ready prep pos he rt td H
  have l := ready.len
  have s := ready.eqn
  obtain ⟨p,pw,dp,rp,lo,early,no⟩ := hp.1 e r D (n+D) ready (by omega) he (by omega)
    (by omega) (by omega) (by omega) (by omega)
  let z := e+1+y-p
  have hz : z < 4*k+1 := by unfold z y; omega
  have ms := hp.2 z hz
  dsimp only [h,z,y,scan,fire] at ms
  let P := e+1+(R+3*k+1)+M-(d+4*k)
  have eq : P+(d+4*k)=e+1+(R+3*k+1)+M := by unfold P; omega
  refine ms (by omega) (by omega) e r D p P ready prep (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · intro i hi di ih a
    exact no i hi a.1 (by omega) a.2
  · intro i hi ih ip
    exact no i hi (by omega) ip
  · exact fun _ => ⟨rp,by omega⟩
  · exact ⟨n+D,he,by omega,by omega,by omega,by omega,td⟩

lemma long_tail (g : Rule f t n d) (hf : ∀ q a, q+1 ≤ f q a) (hd : d < n) :
    Forces f n d (338*n) (Test f t n d (fun _ r _ => n-(d+1) ≤ d-r)) := by
  let M := n-(d+1)
  let k := M/16
  have m : d+1+M=n := by unfold M; omega
  have basic := (short_waits f t n d hd hf).joint
    (noLate_force f t n d (d-M) (d-M) M hd (by omega) hf)
  have rem : Forces f n d (81*n) (Test f t n d (fun _ r _ => 32 ≤ M ∧ M < d-r)) := by
    by_cases hm : 32 ≤ M
    swap
    · apply Forces.pure
      exact fun _ _ _ _ _ _ _ _ _ _ h => hm h.1
    have each (j : ℕ) (_ : j < d/k+1) := large g hf M k (j*k) m rfl hm
    have mult : (d/k+1)*(40*k) ≤ 80*n := by
      have a := Nat.div_mul_le_self d k
      have b : k ≤ n := by unfold k; omega
      rw [show (d/k+1)*(40*k)=40*(d/k*k+k) by ring]
      omega
    refine ((diagonal g M k m rfl hm).joint (Forces.ranged _ _ _ each)).mono (by omega) ?_
    intro w h e r D ready prep pos he rt td H
    have a := ready.hr
    by_cases sm : D ≤ 6*k
    · exact h.1 e r D ready prep pos he rt td ⟨H.2,sm⟩
    have kv : 0 < k := by unfold k; omega
    have rr := Nat.lt_mul_div_succ r kv
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k] at rr
    exact h.2 (r/k) (Nat.lt_succ_of_le (Nat.div_le_div_right a)) e r D ready prep pos he rt td
      ⟨H.2,by omega,Nat.div_mul_le_self r k,rr⟩
  refine (basic.joint rem).mono (by omega) ?_
  intro w h e r D ready prep pos he rt td H
  have a := ready.hr
  have eqn := ready.eqn
  have bad (J : ℕ) (small : M ≤ J) (nl : noLate f t n d r r J w) : False := by
    obtain ⟨p,_,_,pr,lo,early,_⟩ := nl e r D (n+D) ready le_rfl he (by omega)
      rt (by omega) (by omega) (by omega)
    omega
  by_cases sm : M < 32
  · exact bad 127 (by omega) (h.1.1 r a).1
  by_cases eq : r=d-M
  · subst r
    exact bad M le_rfl h.1.2
  exact h.2 e r D ready prep pos he rt td ⟨by omega,by unfold M at *; omega⟩

end GateWidth.Cycle

theorem op_3013_full_path_long_tail_cover {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    ∃ S : Finset (Language α), S.card ≤ 338*n ∧ (∀ K ∈ S, GateWidth.admissible f n d K) ∧
    ∀ (w : List α) (e r D : ℕ), GateWidth.Ready f t w n d e r D →
      GateWidth.Cycle.Prepared f n w → 0 < D → n-(d+1) ≤ d-r →
      ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d → ∃ K ∈ S, w ∉ K := by
  obtain ⟨S,c,v,hit⟩ := GateWidth.Cycle.long_tail (op_3013_two_pass_gate f t n d hf) hf hd
  refine ⟨S,c,v,?_⟩
  intro w e r D h pre pos big hw rt td
  by_contra! H
  exact hit w H e r D h pre pos hw rt td big
