import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# signed_gap_generator_swap_saturates_one_layer

Topic: elementary_number_theory   Node: 6b2054ed6d48

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

Suppose every affordable submultiset of slots in a completed generator layer uses at most half the available slots, and completed layers have loss at most H or at least W=L+H. Starting with one affordable completion, the stated pointwise loss bounds and total cost identity force the entire multiset to form exactly one layer.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

theorem signed_gap_generator_swap_saturates_one_layer
    {α : Type*} (E : Multiset α) (k loss : α → ℕ) (X D W L H : ℕ)
    (dp : 0<D) (lp : 0<L) (deficit : L+H=W)
    (total : W*(X+(E.map k).sum) = D*(L+(E.map loss).sum))
    (slots : ∀ v ∈ E,k v ≤ D)
    (atMost : ∀ v ∈ E,loss v < W)
    (short : ∀ v ∈ E,2*k v ≤ D → loss v < L)
    (budget : ∀ S ≤ E,(S.map loss).sum ≤ H → 2*(S.map k).sum ≤ D)
    (gap : ∀ S ≤ E,(S.map k).sum ≤ D → D ≤ X+(S.map k).sum →
      (S.map loss).sum ≤ H ∨ W ≤ (S.map loss).sum)
    (seed : ∃ S ≤ E,(S.map k).sum ≤ D ∧ D ≤ X+(S.map k).sum ∧ (S.map loss).sum ≤ H) :
    X+(E.map k).sum = D ∧ (E.map loss).sum = H := by
  classical
  obtain ⟨U,ue,capU,availU,liveU⟩ := seed
  have seedCap := budget U ue liveU
  have enough (v) (hv : v ∈ E) : 2*k v ≤ D := by
    by_contra! bad
    have sub : ({v}:Multiset α) ≤ E := singleton_le.mpr hv
    have live := gap {v} sub (by simpa using slots v hv) (by simp;omega)
    simp only [map_singleton,sum_singleton] at live
    rcases live with live|dead
    · have := budget {v} sub (by simpa using live)
      exact bad.not_ge (by simpa using this)
    · exact (atMost v hv).not_ge dead
  let F := E.powerset.toFinset.filter (fun S => (S.map k).sum ≤ D ∧ D ≤ X+(S.map k).sum ∧ (S.map loss).sum ≤ H)
  have spec (S) : S ∈ F ↔ S ≤ E ∧ (S.map k).sum ≤ D ∧ D ≤ X+(S.map k).sum ∧ (S.map loss).sum ≤ H := by
    simp [F]
  obtain ⟨Z,hZ,maxZ⟩ := F.exists_max_image Multiset.card ⟨U,(spec U).mpr ⟨ue,capU,availU,liveU⟩⟩
  obtain ⟨ze,capZ,availZ,liveZ⟩ := (spec Z).mp hZ
  have all : Z=E := by
    obtain ⟨R,r⟩ := Multiset.le_iff_exists_add.mp ze
    by_contra ne
    have rn : R≠0 := by rintro rfl;simp_all
    obtain ⟨v,hv⟩ := exists_mem_of_ne_zero rn
    have mem : v ∈ E := r ▸ mem_add.mpr (Or.inr hv)
    have le : v ::ₘ Z ≤ E := by rw [r,←singleton_add,add_comm];exact add_le_add (le_refl Z) (singleton_le.mpr hv)
    have zbound := budget Z ze liveZ
    have vbound := enough v mem
    have cap : ((v ::ₘ Z).map k).sum ≤ D := by rw [map_cons,sum_cons];omega
    have av : D ≤ X+((v ::ₘ Z).map k).sum := by rw [map_cons,sum_cons];omega
    rcases gap _ le cap av with still|dead
    · have bound := maxZ _ ((spec _).mpr ⟨le,cap,av,still⟩)
      rw [card_cons] at bound;omega
    · rw [map_cons,sum_cons] at dead
      have := short v mem vbound
      omega
  subst Z
  have lower := Nat.mul_le_mul_left W availZ
  have upper := Nat.mul_le_mul_left D (show L+(E.map loss).sum ≤ W by omega)
  have eq : W*(X+(E.map k).sum)=W*D := by nlinarith only [total,lower,upper]
  have filled := Nat.eq_of_mul_eq_mul_left (show 0<W by omega) eq
  refine ⟨filled,?_⟩
  rw [filled,mul_comm W D] at total
  have h := Nat.eq_of_mul_eq_mul_left dp total
  omega
