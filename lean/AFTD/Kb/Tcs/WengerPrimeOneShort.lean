import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.MomentCurveTwoCrossings
import AFTD.Kb.Tcs.FiniteTranslateForestOrbits
import AFTD.Kb.Tcs.ParallelDoubleSwitchOrbit
import AFTD.Kb.Tcs.MomentCurveFreshPair
import AFTD.Kb.Tcs.WengerShiftProjection
import AFTD.Kb.Tcs.WengerOneShortFromShift
import AFTD.Kb.Tcs.WengerRowEmbedding

/-!
# wenger_prime_one_short

Topic: graphs   Node: 2cefabc20283

Provenance: original. Related work: OP-4398, arXiv:2612.38329, Conjecture 1. Theorems 1.1 and 1.2 leave the penultimate size open uniformly in boundary dimension p−1. This gives the one-short cell used in the extension-field construction.

For every arbitrary field type F in any universe, with its Field and Fintype structures, and every explicit natural number p, assume an instance CharP F p, an explicit hypothesis hp that p is prime and a separate hypothesis hf that Fintype.card F equals p. Assume also the separate hypothesis 5 ≤ p. For every explicit natural number d assume d+2=p. Then there exist a vertex x in the sum of two copies of the functions from Fin (d+2) to F and a walk w in wengerGraph (d+1) F from x to x such that w.IsCycle holds and w.length equals 2*(p^p−1).
-/

open WGEmbed WGForest

theorem wenger_prime_one_short (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p) (hp5 : 5 ≤ p)
    (d : ℕ) (hd : d+2=p) :
    ∃ (v : (Fin (d+2) → F) ⊕ (Fin (d+2) → F)) (w : (wengerGraph (d+1) F).Walk v v),
      w.IsCycle ∧ w.length = 2*(p^p-1) := by
  classical
  let c : F → Fin d → F := moment
  obtain ⟨B,u,v,π,hc,hbase,hl,hconn,hu,hv⟩ :=
    moment_curve_two_crossings (F:=F) d (by omega) (by rw [ringChar.eq F p]; omega)
  change ∀ b ∈ B, ∀ s t, π (b-c s) = π (b-c t) at hl
  change ∀ s, π (u-c s) = s at hu
  change ∀ s, π (v-c s) = s+1 at hv
  have nu : u ∉ B := by
    intro h
    have e := hl u h 0 1
    rw [hu,hu] at e
    exact zero_ne_one e
  have nv : v ∉ B := by
    intro h
    have e := hl v h 0 1
    rw [hv,hv] at e
    exact zero_ne_one (add_right_cancel e)
  have ne : u ≠ v := by
    intro e
    have hz := hu 0
    rw [e,hv,zero_add] at hz
    exact one_ne_zero hz
  let D := insert u (insert v B)
  have hc' : B.card*(Fintype.card F-1)+Fintype.card F = Fintype.card (Fin d → F) :=
    by simpa using hc
  obtain ⟨σ,hσ,hπ,horb⟩ :=
    finite_translate_forest_orbits p hf c B π (fun i => ⟨u-c i,hu i⟩) hc' hl hconn
  let X := fun i => (u-c i,i)
  let Y := fun i => (v-c i,i)
  have dis (i j : F) : X i ≠ Y j := by
    intro e
    have h : i=j := congrArg Prod.snd e
    subst j
    exact ne (sub_left_inj.mp (show u-c i = v-c i from congrArg Prod.fst e))
  have step (b : Fin d → F) (hb : b ∉ B) (hb' : b ∈ D) (s : F) :
      nextRow c D (b-c s,s) = σ (b-c (s+1),s+1) := by
    rw [hσ]
    simp [nextRow,hb,hb',show s+1+1=s+2 by ring]
  have rest (x : (Fin d → F) × F) (hx : ∀ i, x ≠ X i) (hy : ∀ i, x ≠ Y i) :
      nextRow c D x = σ x := by
    rcases x with ⟨r,t⟩
    have a : r+c t ≠ u := fun e => hx t (Prod.ext (eq_sub_iff_add_eq.mpr e) rfl)
    have b : r+c t ≠ v := fun e => hy t (Prod.ext (eq_sub_iff_add_eq.mpr e) rfl)
    rw [hσ]
    simp [nextRow,D,a,b]
  have hτ := parallel_double_switch_orbit p hp (hp.odd_of_ne_two (by omega)) hf σ
    (fun x => π x.1) hπ horb X Y hu hv dis (nextRow c D)
    (step u nu (by simp [D])) (step v nv (by simp [D])) rest
  have hD : D.card*(p-1)+1=p^d+(p-1) := by
    rw [hf] at hc
    have e : u ∉ insert v B := by simp [ne,nu]
    unfold D
    rw [Finset.card_insert_of_notMem e, Finset.card_insert_of_notMem nv, Nat.succ_mul,Nat.succ_mul]
    omega
  have base : ∀ b : Fin d → F, b ⟨0, by omega⟩=0 → b ∈ D :=
    fun b h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hbase b h))
  obtain ⟨r,hr,hfree⟩ := moment_curve_fresh_pair F p hp hf hp5 d hd D hD base
  obtain ⟨Z,hz,hzi,hzs,hv',hz0,hstep⟩ :=
    wenger_shift_projection F p hp hf hp5 d hd D hD base hτ r hr hfree
  exact wenger_one_short_from_shift F p hp hf hp5 d _ hd rfl Z hz hzi hzs hv' hz0 hstep
