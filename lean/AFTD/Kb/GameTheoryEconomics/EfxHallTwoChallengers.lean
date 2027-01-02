import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallMatchedCollision
import AFTD.Kb.GameTheoryEconomics.EfxHallChargedTransfer
import AFTD.Kb.GameTheoryEconomics.EfxHallFreeColumn
import AFTD.Kb.GameTheoryEconomics.EfxHallPileObstruction
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyCut
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall

/-!
# efx_hall_two_challengers

Topic: fair_division   Node: 8efb8403abcc

Provenance: original. Related work: OP-7, IN-4063. From steps 91 and 93 and the deficiency argument of epmms_extremal_hall_obstruction and balanced_binary_strict_hall. Compare arXiv:2102.10654 §4, arXiv:2612.45371 §3, arXiv:1811.10859 and arXiv:2612.29275. Experiments 103497, 103530 and 103550. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For natural n,m with n ≥ 5 and m > n, take a strictly positive real utility for each agent and good. Suppose there is no depth-one start (¬ EfxDepth.Start u 1). Use the cut and list definitions in EfxDeficit with gap and neighborhood nb from E3130. There exist a cut X of type Cut n m, a row set S, seat p, agent-to-seat map f, payment bundles A, two rows i and j, a seat h, bundles B and D and an agent-to-seat map z satisfying the following together. X and S achieve Opt valid (lists u) mass X S, minimizing maximum deficiency and then the mass of the neighborhood of the largest maximizing group. The deficiency gap (lists u X) S is one. The exterior matching f and reference bundles A satisfy reference u X S (nb (lists u X) S) p f A, leaving p free. The rows i and j are distinct and both belong to every set T for which gap (lists u X) T equals one. Bundle B is a test at h (test X h B) paying i (pays u X i B), and D is a test at the same seat paying j. The map z is injective, sends i to p and j to h, assigns every row k other than i to a member of lists u X k, and agrees with f outside S. Finally take any bundle L with test X h L, and either ordered pair (a,b) equal to (i,j) or (j,i). If pays u X a L, there is a row r different from b and a bundle C that is a test at p in the new cut (test (pour X h L p) p C). Row r strictly prefers C to A r, comparing by EfxTwin.V (u r). The pour keeps L at the now ordinary h and moves the rest of its goods to p.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxDeficit
set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxTwin EfxDeficit
namespace EfxDeficit
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Cut n m} {S : Finset (Fin n)}
    {p i j h : Fin n} {f z : Fin n → Fin n} {A : Fin n → Bag m} {B : Bag m}

lemma avoid_second (hu : ∀ i g, 0 ≤ u i g) (opt : Opt valid (lists u) mass X S)
    (bad : ¬Cap (lists u (pour X h B p)) 0)
    (r : reference u X S (nb (lists u X) S) p f A)
    (needed : ∀ T, gap (lists u X) T = gap (lists u X) S → i ∈ T)
    (bt : test X h B) (hi : pays u X i B) (ij : i ≠ j)
    (inj : Function.Injective z) (ip : z i = p) (jh : z j = h)
    (old : ∀ k, k ≠ i → z k ∈ lists u X k) (ag : ∀ k, k ∉ S → z k = f k) :
    ∃ a, a ≠ j ∧ ∃ C, test (pour X h B p) p C ∧
      EfxTwin.V (u a) (A a) < EfxTwin.V (u a) C := by
  classical
  let Y := pour X h B p
  obtain ⟨a,C,t,gt⟩ := efx_hall_charged_transfer hu opt r needed bt hi
  by_contra! no
  have eq : a = j := by
    by_contra ne
    exact gt.not_ge (no a ne C t)
  subst a
  have ins := needed S rfl
  have hh := incl ins (hit hu bt hi)
  have sub : B ⊆ X.1 h := by
    unfold test at bt
    split at bt
    · exact bt.1
    obtain ⟨g,_,rfl⟩ := bt
    exact erase_subset _ _
  obtain ⟨step,side⟩ := pours opt.1 r.2.1 hh sub
  have hp : h ≠ p := by rintro rfl;exact r.2.1 hh
  have plain : Y.2 ≠ some h := step.2.2.1
  have yh : Y.1 h = B := step.2.1
  have away (k) (kh : k ≠ h) (kp : k ≠ p) :
      Y.1 k = X.1 k ∧ (Y.2 = some k ↔ X.2 = some k) := by
    by_cases km : k ∈ nb (lists u X) S
    · exact step.2.2.2 k km kh
    exact side.1 k km kp
  have protect {b : Fin n} {L : Bag m} (pa : pays u X b L)
      (k) (kp : k ≠ p) (D) (td : test Y k D) :
      EfxTwin.V (u b) D ≤ EfxTwin.V (u b) L := by
    by_cases e : k = h
    · subst k
      rw [test,if_neg plain,yh] at td
      obtain ⟨g,_,rfl⟩ := td
      exact (rise hu b (erase_subset _ _)).trans (pa h B bt)
    obtain ⟨eq,pl⟩ := away k e kp
    exact pa k D (by simpa only [test,eq,pl] using td)
  have repair {b : Fin n} (ne : b ≠ j) {L : Bag m} (pa : pays u X b L)
      (le : EfxTwin.V (u b) (A b) ≤ EfxTwin.V (u b) L) : pays u Y b L := by
    intro k D td
    by_cases kp : k = p
    · subst k; exact (no b ne D td).trans le
    exact protect pa k kp D td
  have jwin : p ∈ lists u Y j :=
    claimant hu (protect (paid r j)) (fun pay => gt.not_ge (pay p C t))
  have iwin : h ∈ lists u Y i := by
    obtain ⟨k,kA⟩ := (r.2.2.2.1 i ins).1
    exact edge.mpr ⟨B,by rw [prize,if_neg plain,yh],repair ij hi (hi k _ kA)⟩
  have cover (k) : (z ∘ Equiv.swap i j) k ∈ lists u Y k := by
    by_cases ki : k = i
    · subst k;simpa [jh] using iwin
    by_cases kj : k = j
    · subst k;simpa [ip] using jwin
    have ph : z k ≠ h := fun e => kj (inj (e.trans jh.symm))
    have pp : z k ≠ p := fun e => ki (inj (e.trans ip.symm))
    obtain ⟨eq,pl⟩ := away _ ph pp
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ki kj]
    by_cases ks : k ∈ S
    · obtain ⟨D,pr,pa⟩ := edge.mp (old k ki)
      obtain ⟨l,kl⟩ := (r.2.2.2.1 k ks).1
      exact edge.mpr ⟨D,by simpa only [prize,eq,pl] using pr,repair kj pa (pa _ _ kl)⟩
    obtain ⟨pr,pa⟩ := r.1.2 k ks
    rw [← ag k ks] at pr
    exact edge.mpr ⟨A k,by simpa only [prize,eq,pl] using pr,repair kj pa le_rfl⟩
  apply bad
  have hs := (all_card_le_biUnion_card_iff_exists_injective (lists u Y)).mpr
    ⟨z ∘ Equiv.swap i j,inj.comp (Equiv.swap i j).injective,cover⟩
  intro T
  have ts : T.card ≤ (nb (lists u Y) T).card := hs T
  change gap (lists u Y) T ≤ 0
  unfold gap
  omega
end EfxDeficit

theorem efx_hall_two_challengers {n m : ℕ} (hn : 5 ≤ n) (hm : n < m)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 < u i g) (bad : ¬EfxDepth.Start u 1) :
    ∃ (X : Cut n m) (S : Finset (Fin n)) (p : Fin n) (f : Fin n → Fin n)
      (A : Fin n → Bag m) (i j h : Fin n) (B D : Bag m) (z : Fin n → Fin n),
      Opt valid (lists u) mass X S ∧ gap (lists u X) S = 1 ∧
      reference u X S (nb (lists u X) S) p f A ∧ i ≠ j ∧
      (∀ T, gap (lists u X) T = 1 → i ∈ T ∧ j ∈ T) ∧
      test X h B ∧ pays u X i B ∧ test X h D ∧ pays u X j D ∧
      Function.Injective z ∧ z i = p ∧ z j = h ∧
      (∀ k, k ≠ i → z k ∈ lists u X k) ∧ (∀ k, k ∉ S → z k = f k) ∧
      ∀ L, test X h L → ∀ a b, (a = i ∧ b = j ∨ a = j ∧ b = i) → pays u X a L →
        ∃ r, r ≠ b ∧ ∃ C, test (pour X h L p) p C ∧
          EfxTwin.V (u r) (A r) < EfxTwin.V (u r) C := by
  classical
  have nn (i g) := (hu i g).le
  obtain ⟨X,S,_,opt,one,_⟩ := efx_hall_pile_obstruction hn hm u hu bad
  obtain ⟨p,f,A,ref⟩ := EfxDeficit.quote u hm opt.1 opt.2.1 (by omega)
  obtain ⟨i,j,h,B,D,z,ij,core,bt,bi,dt,dj,inj,ip,jh,old,ag⟩ :=
    efx_hall_matched_collision hm u hu opt.1 opt.2.1 one ref.2.1 ref.1.1 ref.2.2.1
  refine ⟨X,S,p,f,A,i,j,h,B,D,z,opt,one,ref,ij,core,bt,bi,dt,dj,inj,ip,jh,old,ag,?_⟩
  intro L lt a b pair pa
  have is := core S one
  have hh := incl is.1 (hit nn bt bi)
  have ls : L ⊆ X.1 h := by
    unfold test at lt
    split at lt
    · exact lt.1
    obtain ⟨g,_,rfl⟩ := lt
    exact erase_subset _ _
  have v := (pours opt.1 ref.2.1 hh ls).1.1
  have nope := fun ok => bad (efx_hall_pile_start hn hm u nn v ok)
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact avoid_second nn opt nope ref (fun T eq => (core T (eq.trans one)).1)
      lt pa ij inj ip jh old ag
  apply avoid_second (z:=z ∘ Equiv.swap b a) nn opt nope ref
    (fun T eq => (core T (eq.trans one)).2) lt pa ij.symm
    (inj.comp (Equiv.swap b a).injective) (by simp [ip]) (by simp [jh])
  · intro k ka
    by_cases kb : k = b
    · subst k; simpa [jh] using hit nn bt bi
    simpa [Equiv.swap_apply_of_ne_of_ne kb ka] using old k kb
  intro k ks
  have kb : k ≠ b := by rintro rfl;exact ks is.1
  have ka : k ≠ a := by rintro rfl;exact ks is.2
  simpa [Equiv.swap_apply_of_ne_of_ne kb ka] using ag k ks
