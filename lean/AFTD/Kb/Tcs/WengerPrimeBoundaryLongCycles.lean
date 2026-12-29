import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerBoundarySize
import AFTD.Kb.Tcs.MomentCurvePrunedForest
import AFTD.Kb.Tcs.FiniteTranslateRestrictedOrbit
import AFTD.Kb.Tcs.WengerPrunedProjection
import AFTD.Kb.Tcs.WengerPrimeShiftBlockDeletions
import AFTD.Kb.Tcs.WengerRowEmbedding
import AFTD.Kb.Tcs.WengerShiftProjection
import AFTD.Kb.Tcs.FiniteTranslateForestOrbits

/-!
# wenger_prime_boundary_long_cycles

Topic: graphs   Node: 45c0aab50c1f

Provenance: original. Related work: OP-4398, arXiv:2612.38329 Conjecture 1 and Theorems 1.1 and 1.2. The paper proves the short interval and the Hamiltonian endpoint uniformly, and all required lengths in fixed dimension for sufficiently large fields. Here dimension grows with the prime field order at its maximal value.

For every field F with Field and Fintype structures and every natural number p with CharP F p, suppose that p is prime, that the cardinality of F equals p, and that p is at least seven. For all natural numbers d and k satisfying d+2=p, (2p+1)p^d < k and k ≤ p^p, there is a vertex x in the sum of two copies of the functions from Fin (d+2) to F and a walk w from x to x in wengerGraph (d+1) F such that w is a cycle and has length exactly 2*k.
-/

theorem wenger_prime_boundary_long_cycles (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F=p) (hp7 : 7 ≤ p)
    (d k : ℕ) (hd : d+2=p) (hk : (2*p+1)*p^d < k) (hupp : k ≤ p^p) :
    ∃ (x : (Fin (d+2) → F) ⊕ (Fin (d+2) → F)) (w : (wengerGraph (d+1) F).Walk x x),
      w.IsCycle ∧ w.length = 2*k := by
  classical
  obtain ⟨b,hl,hh,hb,r,hr,hk2,eq⟩ := wenger_boundary_size p d k hp7 hd hk hupp
  obtain ⟨B,R,A,u,v,π,hR,bc,inside,level,conn,hu,hv,sub,num,fresh⟩ :=
    moment_curve_pruned_forest F p hp hf hp7 d hd b hl hh
  let c : F → Fin d → F := WGEmbed.moment
  let D := insert u (insert v B)
  have trans := finite_translate_restricted_orbit p hp (hp.odd_of_ne_two (by omega))
    hf c B R u v π bc inside level conn hu hv
  have nu : u ∉ B := by
    intro h
    have e := level u h 0 1
    rw [hu,hu] at e
    exact zero_ne_one e
  have nv : v ∉ B := by
    intro h
    have e := level v h 0 1
    rw [hv,hv] at e
    exact zero_ne_one (add_right_cancel e)
  have ne : u ≠ v := by
    intro e
    have h := hu 0
    rw [e,hv,zero_add] at h
    exact one_ne_zero h
  have dc : D.card*(p-1)+1=R.card+(p-1) := by
    have e : u ∉ insert v B := by simp [ne,nu]
    unfold D
    rw [Finset.card_insert_of_notMem e,Finset.card_insert_of_notMem nv,
      Nat.succ_mul,Nat.succ_mul]
    omega
  have pos : A.Nonempty := Finset.card_pos.mp ((pow_pos (by omega) _).trans_le num)
  rw [← hR] at hb eq
  obtain ⟨Y,a,cl,inj,steps,shift,fit,sep,jump⟩ :=
    wenger_pruned_projection F p hf (by omega) d hd D R A dc hb inside trans sub pos fresh
  have hlen : p*(R.card*p)-r=k := by omega
  have nr := hr.trans num
  have out := wenger_prime_shift_block_deletions F p hp hf (by omega) d (R.card*p) hd
    (Nat.mul_lt_mul_of_pos_right hb (by omega)) Y cl inj steps shift r (by omega) a
    (fun i h => fit i (h.trans_le nr))
    (fun i h j h' => sep i (h.trans_le nr) j (h'.trans_le nr))
    (fun i h => jump i (h.trans_le nr))
  rwa [hlen] at out
