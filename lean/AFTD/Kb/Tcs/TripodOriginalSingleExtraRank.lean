import AFTD.Prelude
import AFTD.Kb.Tcs.TripodSingleExtraMetricOrbitRank
import AFTD.Kb.Tcs.TripodOrderedSpanColumn
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TripodOrderedFourTokenColumnRank

/-!
# tripod_original_single_extra_rank

Topic: graphs   Node: 71e1072fc0e6

Provenance: helper lemma. Ordered single-extra rank on the three-arm cores of arXiv:2612.02091v1, Appendix L.1.

On any three-arm core with specified positive integer lengths, use the fixed_core_extra_record histogram of uniform orders of the three mandatory terminal tokens and one extra. For one representative of each distinct (arm length, distance to tip) cell and the hub, a signed rational weighting annihilating every complete original single-extra histogram is zero in each cell. The metric hypothesis gives the tripod distances of the fixed terminals and each representative, with arbitrary reordering of the four tokens for verification.
-/

open Finset SimpleGraph

noncomputable def fixed_core_extra_record {v q : ℕ} (G : SimpleGraph (Fin v))
    (t : Fin q ↪ Fin v) (x : Fin v) (w : Fin (q+1) → ℕ) : ℕ := by
  classical
  let token : Fin (q+1) → Fin v := Fin.lastCases x t
  exact (univ.filter (fun p : Equiv.Perm (Fin (q+1)) => ∀ j,
    (univ.filter fun z : Fin v => ∃ i k : Fin (q+1), i ≤ j ∧ k ≤ j ∧
      G.dist (token (p i)) z + G.dist z (token (p k)) =
        G.dist (token (p i)) (token (p k))).card = w j)).card

noncomputable def tripodGraphPrefix {v : ℕ} (G : SimpleGraph (Fin v)) (t : Fin 4 → Fin v)
    (p : Equiv.Perm (Fin 4)) (j : Fin 4) : ℕ :=
  (tree_metric_hull G ((univ.filter (fun i : Fin 4 => i≤ j)).image (fun i => t (p i)))).card

theorem tripod_graph_prefix_record {v : ℕ} (G : SimpleGraph (Fin v)) (t : Fin 4 → Fin v)
    (p : Equiv.Perm (Fin 4)) :
    tripodGraphRecord G t p=(tripodGraphPrefix G t p 2-1,tripodGraphPrefix G t p 1-1) := by
  classical
  have hp : (univ.filter fun i : Fin 4 => i≤ 1)={0,1} := by decide
  have ht : (univ.filter fun i : Fin 4 => i≤ 2)=univ.erase 3 := by decide
  have im : (univ.erase 3).image p=univ.erase (p 3) := by
    ext z
    simp only [mem_image,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨a,ha,rfl⟩; exact fun h => ha (p.injective h)
    · intro hz; exact ⟨p.symm z,fun h => hz ((p.apply_symm_apply z).symm.trans (congrArg p h)),p.apply_symm_apply z⟩
  unfold tripodGraphRecord tripodGraphPrefix
  rw [hp,ht,←im,image_image]
  simp [Function.comp_def]

theorem fixed_core_four_token_record_eq {v : ℕ} (G : SimpleGraph (Fin v)) (t : Fin 3 ↪ Fin v)
    (x : Fin v) (w : Fin 4 → ℕ) :
    fixed_core_extra_record G t x w =
    (univ.filter (fun p : Equiv.Perm (Fin 4) => tripodGraphPrefix G (Fin.lastCases x t) p=w)).card := by
  classical
  dsimp only [fixed_core_extra_record]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter,mem_univ,true_and]
  rw [funext_iff]
  apply forall_congr'
  intro j
  apply eq_iff_eq_cancel_right.mpr
  unfold tripodGraphPrefix
  apply congrArg Finset.card
  ext z
  simp only [mem_filter,mem_univ,true_and,tree_metric_hull_mem,mem_image]
  constructor
  · rintro ⟨i,k,hi,hk,he⟩
    exact ⟨_,⟨i,hi,rfl⟩,_,⟨k,hk,rfl⟩,he⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,_,⟨k,hk,rfl⟩,he⟩
    exact ⟨i,k,hi,hk,he⟩

theorem finite_signed_histogram_test {X I R : Type*} [Fintype I] [DecidableEq R]
    (S : Finset X) (a : X → ℚ) (D : X → I → R)
    (H : ∀ y, (∑ x ∈ S,a x*((univ.filter fun i => D x i=y).card : ℚ))=0) (Q : R → ℚ) :
    (∑ x ∈ S,a x*∑ i,Q (D x i))=0 := by
  classical
  let W := S.biUnion fun x => univ.image (D x)
  have cell (x) (hx : x∈S) : (∑ i,Q (D x i))=∑ y ∈ W, ((univ.filter fun i => D x i=y).card:ℚ)*Q y := by
    have eq_ (y) : ((univ.filter fun i => D x i=y).card:ℚ)*Q y =
        ∑ i, if D x i=y then Q y else 0 := by rw [←sum_filter]; simp
    simp_rw [eq_]; rw [sum_comm]; apply sum_congr rfl; intro i _
    have hm : D x i∈W := mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_univ i)⟩
    simp [hm]
  calc _ = ∑ x ∈ S, ∑ y ∈ W,(a x*((univ.filter fun i => D x i=y).card:ℚ))*Q y := by
                apply sum_congr rfl; intro x hx; rw [cell x hx,mul_sum]
                apply sum_congr rfl; intro y _; ring
       _ = _ := by rw [sum_comm]; apply sum_eq_zero; intro y _; rw [←sum_mul,H,zero_mul]

set_option maxHeartbeats 1600000 in

open Finset SimpleGraph in
theorem tripod_original_single_extra_rank {v : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin 3 ↪ Fin v) (o : Fin v) (A B C : ℕ) (hc : 0<C) (hbc : C≤ B) (hab : B≤ A)
    (S : Finset (ℕ × ℕ)) (valid : ∀ z ∈ S, tripodValid A B C z)
    (x : (ℕ × ℕ) → Fin v) (ord : (ℕ × ℕ) → Equiv.Perm (Fin 4))
    (hmetric : ∀ z ∈ S, let (a,b,c,r) := tripodCellParameters A B C z
      let s := fun j => Fin.lastCases (x z) t (ord z j)
      (∀ i, G.dist o (s i)= ![a,b,c,a-r] i) ∧
      (∀ i j,G.dist (s i) (s j)=tripodTokenPairDistance a b c r i j))
    (w : (ℕ × ℕ) → ℚ) (null : ∀ y : Fin 4 → ℕ, (∑ z ∈ S, w z*(fixed_core_extra_record G t (x z) y:ℚ))=0) :
    ∀ z ∈ S,w z=0 := by
  classical
  let s (z : ℕ × ℕ) : Fin 4 → Fin v := Fin.lastCases (x z) (t : Fin 3 → Fin v)
  apply tripod_single_extra_metric_orbit_rank G ht o A B C hc hbc hab S valid (fun z j => s z (ord z j)) hmetric w
  intro Q
  let F := fun y : Fin 4 → ℕ => Q (y 2-1) (y 1-1)
  have raw := finite_signed_histogram_test S w (fun z p => tripodGraphPrefix G (s z) p) (fun y => by
    simpa only [fixed_core_four_token_record_eq,s] using null y) F
  refine Eq.trans ?_ raw
  apply sum_congr rfl; intro z _
  apply congrArg (w z * ·)
  let g := ord z
  have eqn (p : Equiv.Perm (Fin 4)) (j : Fin 4) :
    tripodGraphPrefix G (fun i => s z (g i)) p j = tripodGraphPrefix G (s z) (g*p) j := rfl
  have curl (p : Equiv.Perm (Fin 4)) : Q (tripodGraphRecord G (fun i => s z (ord z i)) p).1
      (tripodGraphRecord G (fun i => s z (ord z i)) p).2 = F (tripodGraphPrefix G (s z) (g*p)) := by
    rw [tripod_graph_prefix_record]; rfl
  simp_rw [curl]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun p => F (tripodGraphPrefix G (s z) p))
