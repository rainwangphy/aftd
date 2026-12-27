import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013GridReflectionWidth
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op_3013_two_scale_residual

Topic: automata   Node: 5f46a28fc24b

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. Residual cover for the two-scale upper bound. Reuses the ordinary waits of op_3013_jump_residual_cover. The two-dimensional induction avoids the additional bit choices in op_3013_window_width.

For any advancing counter on natural numbers, any letter labels, and d<n, at most 3359 n (floor(log₂ n)+1)² admissible languages suffice to jointly exclude all prepared words satisfying the terminal trigger condition.
-/

namespace GateWidth

theorem span_schedule (M X H : ℕ) (hh : 1 ≤ H) (hx : 128*H ≤ X) (hm : X ≤ M) :
    ∃ E : Finset (ℕ × ℕ), E.card ≤ 256*(M/X) ∧
      (∀ ab ∈ E, 4*H ≤ ab.2 ∧ 4*H ≤ ab.1 ∧ 2*ab.2 ≤ X ∧ ab.1+ab.2 ≤ M) ∧
      ∀ P : ℕ → Prop, P M → (∀ s l, (s,l) ∈ E → P (s+l) → P s) → P (8*H) := by
  let Reaches (s N : ℕ) : Prop :=
    ∃ E : Finset (ℕ × ℕ), E.card ≤ N ∧
      (∀ ab ∈ E, 4*H ≤ ab.2 ∧ 4*H ≤ ab.1 ∧ 2*ab.2 ≤ X ∧ ab.1+ab.2 ≤ M) ∧
      ∀ P : ℕ → Prop, P M → (∀ i l, (i,l) ∈ E → P (i+l) → P i) → P s
  have extend (s l N : ℕ) (hl : 4*H ≤ l) (hs : 4*H ≤ s) (he : 2*l ≤ X)
      (hc : s+l ≤ M) (tail : Reaches (s+l) N) : Reaches s (N+1) := by
    obtain ⟨E,size,valid,chain⟩ := tail
    refine ⟨insert (s,l) E, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ size), ?_, ?_⟩
    · intro ab hab
      rcases Finset.mem_insert.mp hab with rfl|h
      · exact ⟨hl,hs,he,hc⟩
      exact valid _ h
    intro P endP step
    exact step s l (Finset.mem_insert_self _ _)
      (chain P endP fun i k hik => step i k (Finset.mem_insert_of_mem hik))
  let K := X/8
  have hK : 16*H ≤ K := by unfold K; omega
  have small : 8*K ≤ X := by unfold K; omega
  have large : X ≤ 16*K := by unfold K; omega
  -- Advance by K, absorbing the last remainder in the final step.
  have linear (k s : ℕ) (hs : 4*H ≤ s) (room : s+K ≤ M)
      (budget : M < s+(k+1)*K) : Reaches s k := by
    induction k generalizing s with
    | zero => simp only [zero_add,one_mul] at budget; omega
    | succ k ih =>
      by_cases close : M ≤ s+2*K
      · have finish : Reaches (s+(M-s)) k := by
          refine ⟨∅,by simp,by simp,?_⟩
          intro P endP _
          rwa [show s+(M-s)=M by omega]
        exact extend s (M-s) k (by omega) (by omega) (by omega) (by omega) finish
      have smaller : M < s+K+(k+1)*K := by
        rw [Nat.succ_mul] at budget
        omega
      exact extend s K k (by omega) (by omega) (by omega) (by omega)
        (ih (s+K) (by omega) (by omega) smaller)
  let N := 16*(M/X+1)
  have budget : M < N*K := by
    calc
      M < X*(M/X+1) := Nat.lt_mul_div_succ _ (by omega)
      _ ≤ (16*K)*(M/X+1) := Nat.mul_le_mul_right _ large
      _ = N*K := by unfold N; ring
  have ratio : 1 ≤ M/X := (Nat.le_div_iff_mul_le (by omega : 0 < X)).mpr (by omega)
  have start := linear N (8*H) (by omega) (by omega) (by rw [Nat.succ_mul N K]; omega)
  obtain ⟨E,size,valid,chain⟩ := start
  exact ⟨E,size.trans (by unfold N; omega),valid,chain⟩

end GateWidth

namespace GateWidth
variable {α : Type}

def Forces (f : ℕ → α → ℕ) (n d C : ℕ) (P : List α → Prop) : Prop :=
  ∃ S : Finset (Language α), S.card ≤ C ∧ (∀ K ∈ S, admissible f n d K) ∧
    ∀ w, (∀ K ∈ S, w ∈ K) → P w

namespace Forces
variable {f : ℕ → α → ℕ} {n d C C' : ℕ} {P Q : List α → Prop}

lemma mono (h : Forces f n d C P) (bound : C ≤ C') (imp : ∀ w, P w → Q w) :
    Forces f n d C' Q := by
  obtain ⟨S,c,a,t⟩ := h
  exact ⟨S,c.trans bound,a,fun w h => imp w (t w h)⟩

lemma pure (p : ∀ w, P w) : Forces f n d C P := by
  exact ⟨∅,by simp,by simp,fun w _ => p w⟩

lemma joint (h : Forces f n d C P) (k : Forces f n d C' Q) :
    Forces f n d (C+C') (fun w => P w ∧ Q w) := by
  classical
  obtain ⟨S,c,a,t⟩ := h
  obtain ⟨T,c',a',t'⟩ := k
  refine ⟨S ∪ T,(Finset.card_union_le _ _).trans (Nat.add_le_add c c'),
    fun K hk => (Finset.mem_union.mp hk).elim (a K) (a' K),fun w hw => ?_⟩
  exact ⟨t w (fun K h => hw K (Finset.mem_union_left T h)),
    t' w (fun K h => hw K (Finset.mem_union_right S h))⟩

lemma allOf {ι : Type} (U : Finset ι) (C : ℕ) (Q : ι → List α → Prop)
    (h : ∀ i ∈ U, Forces f n d C (Q i)) :
    Forces f n d (U.card*C) (fun w => ∀ i ∈ U, Q i w) := by
  classical
  have h' (i : ι) : Forces f n d C (fun w => i ∈ U → Q i w) := by
    by_cases hi : i ∈ U
    · exact (h i hi).mono le_rfl fun _ p _ => p
    exact pure fun _ h => False.elim (hi h)
  choose S c a t using h'
  refine ⟨U.biUnion S,Finset.card_biUnion_le_card_mul U S C (fun i _ => c i),?_,?_⟩
  · intro K hk
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hk
    exact a _ _ hi
  intro w h i hi
  exact t i w (fun K hk => h K (Finset.mem_biUnion.mpr ⟨i,hi,hk⟩)) hi

lemma ranged (k C : ℕ) (Q : ℕ → List α → Prop)
    (h : ∀ i, i < k → Forces f n d C (Q i)) :
    Forces f n d (k*C) (fun w => ∀ i, i < k → Q i w) := by
  simpa only [Finset.card_range,Finset.mem_range] using
    (allOf (f:=f) (n:=n) (d:=d) (Finset.range k) C Q fun i hi => h i (Finset.mem_range.mp hi))

end Forces

def noLate (f : ℕ → α → ℕ) (t : α → ℕ) (n d y R J : ℕ) (w : List α) : Prop :=
  ∀ (e r D Q : ℕ), Ready f t w n d e r D → r ≤ y →
    ∀ hQ : Q < w.length, d < Q → R ≤ t w[Q] → t w[Q] ≤ Q+1 →
    Q ≤ e+1+y+J → Q ≤ n+D+(y-r) →
    ∃ p, ∃ hp : p < w.length, d < p ∧ R ≤ t w[p] ∧ t w[p]+e+1 ≤ p ∧ p < e+1+y ∧
      ∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)

lemma noLate_force (f : ℕ → α → ℕ) (t : α → ℕ) (n d y R J : ℕ)
    (hd : d < n) (hy : y ≤ d) (hf : ∀ q b, q+1 ≤ f q b) :
    Forces f n d (J+1) (noLate f t n d y R J) := by
  classical
  let K (i : ℕ) := jumpLanguage f t (fun _ => y) n d R (d+1+i) (n+1) 0 0 false
  let U := Finset.range (J+1)
  refine ⟨U.image K,Finset.card_image_le.trans (by simp [U]),?_,?_⟩
  · intro L hL
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hL
    exact jump_admissible f t (fun _ => y) n d R (d+1+i) (n+1) 0 0 false hd
      (by omega) (by omega) (by omega) (fun _ => hy) hf
  intro w hw e r D Q h hry hQ hdQ RQ tQ qJ qM
  obtain ⟨p,pw,dp,pq,pr,pt,no⟩ := first_low w t n d e R Q h.letters hQ hdQ ⟨RQ,tQ⟩
  refine ⟨p,pw,dp,pr,pt,?_,fun i hi di ip hyp => no i hi di ip ⟨hyp.1,by omega⟩⟩
  by_contra! late
  have hl := h.len
  have he := h.eqn
  let i := p-(e+1+y)
  let j := d+1+i
  let D' := e+y-d
  have hj : d < j := by unfold j; omega
  have hi : i ∈ U := Finset.mem_range.mpr (by unfold i; omega)
  have hpj : p = j+D' := by unfold j i D'; omega
  have hD : d+D' = e+y := by unfold D'; omega
  have hjn : j ≤ n := by omega
  apply after_reset f t (fun _ => y) n d R j (n+1) 0 0 false w (n+D') y
    hd h.ht (by omega) hy (fun k hk hk' => h.tail k hk (by omega)) _
    (hw _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  apply ordinary_run f t (fun _ => y) n d R j p D' w hd hj (by omega) (by omega)
    (by omega) h.pre
  · intro k hk hjk hkp
    refine ⟨by omega,fun a => no k hk (by omega) hkp ⟨a.1,by omega⟩⟩
  exact fun _ _ => ⟨pr,by omega⟩

end GateWidth

namespace GateWidth
variable {α : Type}

def SpanRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ R B H y a s l : ℕ, d < n → (∀ q b, q+1 ≤ f q b) → 1 ≤ H →
    1 ≤ a → a ≤ 2*H → 4*H ≤ l → 4*H ≤ s → d+1+s+l ≤ n →
    d+1+2*l ≤ n → y+l ≤ d →
    ∃ K, admissible f n d K ∧ ∀ (w : List α) (e r D : ℕ),
      Ready f t w n d e r D → r ≤ y → ∀ p, ∀ hp : p < w.length, d < p →
      p+a=e+1+y → R ≤ t w[p] → t w[p] ≤ d →
      (∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) →
      ¬ signal t w d B H (e+1+y+s) → signal t w d B H (e+1+y+(s+l)) → w ∉ K

def anchor (t : α → ℕ) (w : List α) (d e H y : ℕ) : Prop :=
  signal t w d (y+1-H) H (e+1+y+8*H)

def drives (f : ℕ → α → ℕ) (t : α → ℕ) (n d H y J : ℕ) (w : List α) : Prop :=
  ∀ (e r D : ℕ), Ready f t w n d e r D → r ≤ y → y < r+H →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
    ∀ Q, ∀ hQ : Q < w.length, d < Q → y+1-2*H ≤ t w[Q] → t w[Q] ≤ d →
    Q ≤ e+1+y+J → Q ≤ n+D+(y-r) → anchor t w d e H y

lemma span_point {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b) (g : SpanRule f t n d)
    (M X H y J : ℕ) (m : d+1+M = n) (hx : X ≤ M) (hh : 1 ≤ H)
    (hs : 128*H ≤ X) (hy : y+X ≤ d+H) :
    Forces f n d (J+1 + 2*H*(256*(M/X))) (drives f t n d H y J) := by
  obtain ⟨E,ce,ve,chain⟩ := span_schedule M X H hh hs hx
  let R := y+1-2*H
  let B := y+1-H
  let fact (u : ℕ × ℕ × ℕ) (w : List α) : Prop :=
    ∀ (e r D : ℕ), Ready f t w n d e r D → r ≤ y → ∀ p, ∀ hp : p < w.length,
      d < p → p+(u.1+1)=e+1+y → R ≤ t w[p] → t w[p] ≤ d →
      (∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) →
      signal t w d B H (e+1+y+(u.2.1+u.2.2)) → signal t w d B H (e+1+y+u.2.1)
  let U := Finset.range (2*H) ×ˢ E
  have each : ∀ u ∈ U, Forces f n d 1 (fact u) := by
    rintro ⟨a,s,l⟩ h
    simp only [U,Finset.mem_product,Finset.mem_range] at h
    obtain ⟨hl,hss,hxl,hsl⟩ := ve (s,l) h.2
    dsimp at hl hss hxl hsl
    obtain ⟨K,ok,hit⟩ := g R B H y (a+1) s l hd hf hh (by omega) (by omega)
      hl hss (by omega) (by omega) (by omega)
    refine ⟨{K},by simp,by simpa using ok,?_⟩
    intro w hw e r D h' hry p hp dp pe rp pt no sig
    by_contra miss
    exact hit w e r D h' hry p hp dp pe rp pt no miss sig (hw K (Finset.mem_singleton_self _))
  refine ((noLate_force f t n d y R J hd (by omega) hf).joint
    (Forces.allOf U 1 fact each)).mono ?_ ?_
  · rw [Nat.mul_one,show U.card = 2*H*E.card by simp [U]]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ce) _
  intro w h e r D ready hry yr hw rT Td Q hQ dq rq tq qJ qM
  obtain ⟨p,hp,dp,rp,lo,early,no⟩ := h.1 e r D Q ready hry hQ dq rq (by omega) qJ qM
  let a := e+y-p
  have ha : a < 2*H := by unfold a R at *; omega
  have hu (s l : ℕ) (hsl : (s,l) ∈ E) : (a,s,l) ∈ U :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,hsl⟩
  apply chain (fun s => signal t w d B H (e+1+y+s))
  · have := ready.eqn
    exact ⟨n+D,hw,by omega,by omega,by unfold B; omega,Td⟩
  intro s l hsl
  exact h.2 _ (hu s l hsl) e r D ready hry p hp dp (by dsimp [a]; omega) rp
    (by omega) no

end GateWidth

namespace GateWidth
variable {α : Type}

def radius (d X M : ℕ) := if 2*X ≤ M then 2*X else d
def horizon (H X M : ℕ) := if X < 256*H then M else 18*H
def target (d r H : ℕ) := d-((d-r)/H)*H

lemma radius_cost (n d M X H : ℕ) (m : d+1+M=n) (hx : X ≤ M)
    (hh : 1 ≤ H) (hs : 128*H ≤ X) :
    (radius d X M/H+1)*(horizon H X M+1 + 2*H*(256*(M/X))) ≤ 3100*n := by
  have xp : 0 < X := by omega
  have q : 1 ≤ M/X := (Nat.le_div_iff_mul_le xp).mpr (by omega)
  have qh : H ≤ H*(M/X) := by simpa using Nat.mul_le_mul_left H q
  have t : horizon H X M ≤ 512*(H*(M/X)) := by
    unfold horizon
    split
    next small =>
      calc
        M ≤ X*(M/X+1) := (Nat.lt_mul_div_succ M xp).le
        _ ≤ (256*H)*(2*(M/X)) := Nat.mul_le_mul small.le (by omega)
        _ = _ := by ring
    · omega
  have cost : (radius d X M+H)*(M/X) ≤ 3*n := by
    unfold radius
    split
    next h =>
      calc
        _ ≤ (3*X)*(M/X) := Nat.mul_le_mul_right _ (by omega)
        _ = 3*(M/X*X) := by ring
        _ ≤ 3*n := Nat.mul_le_mul_left _ ((Nat.div_mul_le_self M X).trans (by omega))
    next h =>
      have : M/X < 2 := (Nat.div_lt_iff_lt_mul xp).mpr (by omega)
      rw [show M/X=1 by omega,Nat.mul_one]
      omega
  calc
    _ ≤ (radius d X M/H+1)*(1025*(H*(M/X))) := by
      apply Nat.mul_le_mul_left
      rw [show 2*H*(256*(M/X))=512*(H*(M/X)) by ring]
      omega
    _ = 1025*((radius d X M/H*H+H)*(M/X)) := by ring
    _ ≤ 1025*((radius d X M+H)*(M/X)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _))
    _ ≤ 3100*n := by omega

lemma target_info (d r H : ℕ) (hr : r ≤ d) (hh : 1 ≤ H) :
    r ≤ target d r H ∧ target d r H < r+H ∧ target d r H ≤ target d r (2*H) := by
  have hq := Nat.div_mul_le_self (d-r) H
  have hq' := Nat.lt_mul_div_succ (d-r) hh
  rw [Nat.mul_add, Nat.mul_one,Nat.mul_comm H] at hq'
  have cmp : (d-r)/(2*H)*(2*H) ≤ (d-r)/H*H := by
    rw [Nat.mul_comm 2 H, ← Nat.div_div_eq_div_mul, Nat.mul_comm H 2, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  unfold target
  omega

def level (f : ℕ → α → ℕ) (t : α → ℕ) (n d M X H : ℕ) (w : List α) : Prop :=
  128*H ≤ X → ∀ r ≤ d, X ≤ d-r → d-r ≤ radius d X M →
    drives f t n d H (target d r H) (horizon H X M) w

lemma force_level {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b) (g : SpanRule f t n d)
    (M X H : ℕ) (m : d+1+M=n) (hx : X ≤ M) (hh : 1 ≤ H) :
    Forces f n d (3100*n) (level f t n d M X H) := by
  by_cases hs : 128*H ≤ X
  · let C := horizon H X M+1 + 2*H*(256*(M/X))
    let P (i : ℕ) (w : List α) := d-i*H+X ≤ d+H →
      drives f t n d H (d-i*H) (horizon H X M) w
    have each (i : ℕ) (_ : i < radius d X M/H+1) : Forces f n d C (P i) := by
      by_cases hy : d-i*H+X ≤ d+H
      · exact (span_point hd hf g M X H (d-i*H) (horizon H X M) m hx hh hs hy).mono
          le_rfl fun _ h _ => h
      exact Forces.pure fun _ hp => False.elim (hy hp)
    refine (Forces.ranged _ _ P each).mono (radius_cost n d M X H m hx hh hs) ?_
    intro w h _ r hr xr rx
    have hq := Nat.div_le_div_right rx (c := H)
    have hY := (target_info d r H hr hh).2.1
    unfold target at hY
    exact h ((d-r)/H) (by omega) (by omega)
  exact Forces.pure (fun _ h => False.elim (hs h))

def digit (n : ℕ) := Nat.log 2 n+1

def band (f : ℕ → α → ℕ) (t : α → ℕ) (n d M X : ℕ) (w : List α) : Prop :=
  128 ≤ X → X ≤ M → ∀ (e r D : ℕ), Ready f t w n d e r D →
    X ≤ d-r → d-r ≤ radius d X M → ∀ hw : n+D < w.length,
    r ≤ t w[n+D] → t w[n+D] ≤ d → anchor t w d e 1 r

lemma force_band {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b) (g : SpanRule f t n d)
    (M X : ℕ) (m : d+1+M=n) :
    Forces f n d (digit n*(3100*n)) (band f t n d M X) := by
  by_cases hx : X ≤ M
  swap
  · exact Forces.pure fun _ _ h => False.elim (hx h)
  have levels (b : ℕ) (_ : b < digit n) : Forces f n d (3100*n)
      (level f t n d M X (2^b)) :=
    force_level hd hf g M X (2^b) m hx (Nat.two_pow_pos b)
  refine (Forces.ranged _ _ _ levels).mono le_rfl ?_
  intro w lvs x _ e r D h xr rx hw rT Td
  have hr := h.hr
  have eqn := h.eqn
  have all (j b : ℕ) (jb : j+b = digit n) (hs : 128*2^b ≤ X) :
      anchor t w d e (2^b) (target d r (2^b)) := by
    induction j generalizing b with
    | zero =>
      unfold digit at jb
      have := Nat.lt_pow_succ_log_self Nat.one_lt_two n
      rw [show b = Nat.log 2 n+1 by omega] at hs
      omega
    | succ j ih =>
      let H := 2^b
      have aligned : target d r H = target d r (2^b) := rfl
      have hh : 1 ≤ H := Nat.two_pow_pos b
      obtain ⟨ry,yr,yv⟩ := target_info d r H hr hh
      have step := lvs b (by omega) hs r hr xr rx e r D h ry yr hw rT Td
      change X ≥ 128*H at hs
      by_cases top : X < 256*H
      · exact step (n+D) hw (by omega) (by omega) Td
          (by rw [show horizon (2^b) X M = M from if_pos top]; omega) (by omega)
      have prev := ih (b+1) (by omega) (by rw [pow_succ']; unfold H at *; omega)
      rw [pow_succ'] at prev
      obtain ⟨i,hi,iv,vi,ti,it⟩ := prev
      have vr := (target_info d r (2*H) hr (by omega)).2.1
      change i ≤ e+1+target d r (2*H)+8*(2*H) at iv
      change e+1+target d r (2*H)+8*(2*H) < i+2*H at vi
      change target d r (2*H)+1-2*H ≤ t w[i] at ti
      apply step i hi (by omega) (by omega) it
      · rw [show horizon (2^b) X M = 18*H from if_neg top]
        omega
      · omega
  have endp := all (digit n) 0 (by omega) (by simpa)
  simpa only [pow_zero,target,Nat.div_one,Nat.mul_one,Nat.sub_sub_self hr] using endp

end GateWidth

namespace GateWidth
variable {α : Type}

lemma short_waits (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b) :
    Forces f n d (256*n)
      (fun w => ∀ r ≤ d, noLate f t n d r r 127 w ∧
        (d-r < 128 → noLate f t n d r r (n-(d+1)) w)) := by
  have first (r) (hr : r < d+1) := noLate_force f t n d r r 127 hd (by omega) hf
  have second (i) (_ : i < 128) := noLate_force f t n d (d-i) (d-i) (n-(d+1))
    hd (by omega) hf
  refine ((Forces.ranged _ _ _ first).joint (Forces.ranged _ _ _ second)).mono ?_ ?_
  · omega
  exact fun w h r hr => ⟨h.1 r (by omega),fun h' => by
    simpa only [Nat.sub_sub_self hr] using h.2 (d-r) h'⟩

lemma no_cut (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (hd : d < n)
    (hf : ∀ q b, q+1 ≤ f q b) :
    Forces f n d n (fun w => ∀ e r, ¬ Ready f t w n d e r 0) := by
  classical
  let K (i : ℕ) := fixedFactor f t n d i (n+1)
  let U := Finset.range (d+1)
  refine ⟨U.image K,Finset.card_image_le.trans (by simp [U]; omega),?_,?_⟩
  · intro L hL
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hL
    have := Finset.mem_range.mp hi
    exact jump_admissible f t (fun _ => i) n d i (n+1) (n+1) 0 0 false hd
      (by omega) (by omega) (by omega) (fun _ => by omega) hf
  intro w hw e r h
  have hr := h.hr
  have hl := h.len
  have he := h.eqn
  apply after_reset f t (fun _ => r) n d r (n+1) (n+1) 0 0 false w (n+0) r
    hd h.ht (by omega) hr h.tail _
    (hw _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega),rfl⟩))
  exact ordinary_run f t (fun _ => r) n d r (n+1) n 0 w hd (by omega) le_rfl
    (by omega) (by omega) h.pre (by intros; omega) (by intros; omega)

lemma large_label (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (hd : d < n) :
    Forces f n d (2*n) (fun w => ∀ e r D, Ready f t w n d e r D →
      ∀ hw : n+D < w.length, t w[n+D] < d) := by
  obtain ⟨S,c,v,a⟩ := rounded_grid f t n d (n+1) (Nat.succ_pos _)
  rw [Nat.div_eq_of_lt (by omega : d < n+1), Nat.zero_add] at c
  refine ⟨S,c,v,?_⟩
  intro w h e r D hw hi
  by_contra! hd'
  obtain ⟨K,hK,h'⟩ := a w e r D hw hi (Or.inl hd')
  exact h' (h K hK)

lemma span_residual {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b) (g : SpanRule f t n d) :
    Forces f n d (3359*n*(Nat.log 2 n+1)^2)
      (fun w => ∀ e r D, Ready f t w n d e r D →
        (D=0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D]) → False) := by
  let M := n-(d+1)
  have m : d+1+M=n := by unfold M; omega
  have bands (b) (_ : b < digit n) := force_band hd hf g M (2^b) m
  refine ((Forces.ranged _ _ _ bands).joint ((short_waits f t n d hd hf).joint
    ((no_cut f t n d hd hf).joint (large_label f t n d hd)))).mono ?_ ?_
  · have sq : 1 ≤ (Nat.log 2 n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
    have v := Nat.mul_le_mul_left (259*n) sq
    unfold digit
    nlinarith
  intro w hp e r D h cut
  obtain ⟨all,short,no,top⟩ := hp
  rcases cut with h0|⟨hw,rT⟩
  · subst D
    exact no e r h
  have td := top e r D h hw
  have hr := h.hr
  have he := h.eqn
  have contradict (J Q : ℕ) (q : Q < w.length) (dq : d < Q) (rq : r ≤ t w[Q])
      (tq : t w[Q] ≤ d) (qJ : Q ≤ e+1+r+J) (qM : Q ≤ n+D)
      (nl : noLate f t n d r r J w) : False := by
    obtain ⟨p,pw,_,pr,pt,early,_⟩ :=
      nl e r D Q h le_rfl q dq rq (by omega) qJ (by omega)
    omega
  by_cases hx : d-r < 128
  · exact contradict M (n+D) hw (by omega) rT td.le (by omega) le_rfl ((short r hr).2 hx)
  by_cases hm : M < 128
  · exact contradict 127 (n+D) hw (by omega) rT td.le (by omega) le_rfl (short r hr).1
  let k := min (d-r) M
  have hk : 128 ≤ k := by unfold k; omega
  let b := Nat.log 2 k
  have hb : b < digit n := Nat.lt_succ_of_le
    (Nat.log_mono_right (show k ≤ n by unfold k; omega))
  have hbk : 2^b ≤ k := Nat.pow_log_le_self _ (by omega)
  have hkb : k < 2*2^b := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have low : 128 ≤ 2^b := by
    have h7 : 7 ≤ b := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega : k ≠ 0)).mpr hk
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h7
  unfold k at hbk hkb
  have hi : d-r ≤ radius d (2^b) M := by unfold radius; split <;> omega
  obtain ⟨i,q,qi,iq,ri,ti⟩ := all b hb low (by omega) e r D h (by omega) hi hw rT td.le
  exact contradict 127 i q (by omega) (by omega) ti (by omega) (by omega) (short r hr).1

end GateWidth

theorem op_3013_two_scale_residual {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    ∃ S : Finset (Language α), S.card ≤ 3359*n*(Nat.log 2 n+1)^2 ∧
    (∀ K ∈ S, GateWidth.admissible f n d K) ∧
    ∀ (w : List α) (e r D : ℕ), GateWidth.Ready f t w n d e r D →
      (D=0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D]) → ∃ K ∈ S, w ∉ K := by
  obtain ⟨S,c,v,hit⟩ := GateWidth.span_residual hd hf (t:=t) (op_3013_boolean_window_comparison f t n d)
  refine ⟨S,c,v,?_⟩
  intro w e r D h cut
  by_contra! h'
  exact hit w h' e r D h cut
