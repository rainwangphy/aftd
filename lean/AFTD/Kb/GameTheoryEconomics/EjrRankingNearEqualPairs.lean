import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPairWaveBridge
import AFTD.Kb.GameTheoryEconomics.EjrSharedSuffices
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_ranking_near_equal_pairs

Topic: social_choice   Node: 974f4000b280

Provenance: original. Related work: IN-3681, OP-22. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare the open question and restricted domains in arXiv:2612.35194 pp. 2, 13 and 19. Experiments 96651, 96662, 96670 and 96671 check the successive matching construction, including the correction near a triangle. Use the exact budget from ejr_ranking_iff_shared after the failure of local funding in not_ejr_camp_pair_funding.

Let n, m, M and p be natural numbers. Let A assign to each voter in Fin n an approval set in Finset (Fin m), with n positive. For every candidate c assume that the set of distinct ballots of the voters who approve c has cardinality at most two. Assume EJRWave.closeWeights (EJRWave.counts A) (EJRWave.caps A) n M p. In detail, write d for the number of distinct ballots and w for their multiplicities. The multiplicity of each pair of distinct ballots as the exact support of a candidate is at most p, p is positive, every type i satisfies w(i) ≤ M, (p+1) times the natural-number difference d M − n is strictly less than 4 M, and p times that difference is strictly less than 3 M. Then there exists a permutation σ of Fin m assigning positions such that for every natural k from 0 through m the set of candidates c with position σ(c) less than k satisfies is_ejr_committee A at k.
-/

namespace EJRWave
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]
structure Layers (C : Load α) where
  R : ℕ
  alive : α → ℕ
  base : ℕ → Load α
  block : Finset (Edge α)
  chain : Monotone base
  supply : ∀ r e, base r e ≤ C e
  count : ∀ r v, hits (base r) v = min r (alive v)
  cover : ∀ e, 0 < C e → ∃ v ∈ e, C e ≤ alive v
  height : ∀ v, alive v ≤ (Finset.univ : Finset (Edge α)).sup C
  low : ∀ v, 0 < alive v → R ≤ alive v
  drops : ∀ r, R < r → (∃ v, 0 < alive v ∧ alive v < r) ∨ ∀ v, alive v = 0
  size : ∀ e ∈ block, e.card = 2
  early : ∀ e ∈ block, ∀ r ≤ R, base r e = r
  union_eq : block.biUnion id = Finset.univ.filter fun v => 0 < alive v
  apart : Set.PairwiseDisjoint (block : Set (Edge α)) id
  private_zero : ∀ u, alive u = 0 → ∀ e, u ∈ e → ∀ r, base r e = 0
  no_path : ∀ a b u v : α, {a,b} ∈ block → alive u = 0 → alive v = 0 →
    0 < C {a,u} → 0 < C {b,v} → u = v
end EJRWave
namespace EJRWave
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]
def roundAt (M N k : ℕ) := 2 * k * M / N
def late (d k r : ℕ) := d*r ≤ 2*k
structure Clock (w : α → ℕ) (C : Load α) (N p k r : ℕ) : Prop where
  base : ∀ v, k * w v / N ≤ r/2
  pair : ∀ e, 0 < C e → k * mass w e / N ≤ r
  light : ∀ e, Fintype.card α * mass w e ≤ 2 * N →
    ¬ late (Fintype.card α) k r → k * mass w e / N < r
  small : ∀ v, Fintype.card α * w v ≤ N →
    ¬ late (Fintype.card α) k r → 2 * (k * w v / N) < r
  saved : 2 ≤ p → ∀ v, N < Fintype.card α * w v →
    3 ≤ r ∨ (2 ≤ r ∧ late (Fintype.card α) k r) → 1 ≤ k * w v / N
  first : r ≤ p → Fintype.card α * r ≤ 2 * k + 2
  beyond : p < r → ∀ x : Load α, x ≤ C → (∀ i, hits x i ≤ p) →
    (∑ v : α, (hits x v + 2 * (k * w v / N - hits x v))) ≤ 2 * k + 1
end EJRWave

namespace EJRWave
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]

lemma round_mono (M N : ℕ) : Monotone (roundAt M N) := by
  intro k l hkl
  exact Nat.div_le_div_right (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hkl))

lemma frozen {w : α → ℕ} {C x : Load α} {N M p k : ℕ} (hc : goodCaps C)
    (hw : ∑ i, w i = N) (hn : 0 < N) (upper : ∀ v, w v ≤ M)
    (err : (p+1) * (∑ v, (M - w v)) < 4*M)
    (start : (p+1) * N ≤ 2 * k * M)
    (hx : x ≤ C) (le : ∀ v, hits x v ≤ p) :
    (∑ v : α, (hits x v + 2 * (k * w v / N - hits x v))) ≤ 2 * k + 1 := by
  let cost (i) := hits x i + 2 * (k * w i / N - hits x i)
  by_cases pos : ∃ e, 0 < x e
  · obtain ⟨e,he⟩ := pos
    have size := hc e (he.trans_le (hx e))
    let ticket (v : α) := if v ∈ e then 1 else 0
    have ts : ∑ v, ticket v = 2 := by
      simp [ticket,size]
    have step (i : α) :
        (cost i + ticket i) * N * M ≤
        2 * k * w i * M + (p+1) * (M-w i) * N := by
      have charge : ticket i ≤ hits x i := by
        unfold ticket
        split
        · next hi =>
            have a : x e ≤ hits x i := by
              have z := Finset.single_le_sum (s:=univ)
                (f:=fun f : Edge α => if i ∈ f then x f else 0)
                (fun _ _ => Nat.zero_le _) (mem_univ e)
              simpa [hi,hits] using z
            omega
        omega
      by_cases under : hits x i ≤ k * w i / N
      · have z : cost i + ticket i ≤ 2 * (k * w i / N) := by unfold cost;omega
        have z' := Nat.mul_le_mul_right M (Nat.mul_le_mul_right N z)
        have q := Nat.mul_le_mul_right M (Nat.div_mul_le_self (k*w i) N)
        linarith only [z',q,Nat.zero_le ((p+1)*(M-w i)*N)]
      have z : cost i + ticket i ≤ p+1 := by
        specialize le i
        unfold cost ticket
        split <;> omega
      have z' := Nat.mul_le_mul_right M (Nat.mul_le_mul_right N z)
      have q := Nat.mul_le_mul_right (w i) start
      have r := congrArg (fun a => (p+1)*a*N) (Nat.sub_add_cancel (upper i))
      linarith only [z',q,r]
    have q := sum_le_sum (s:=univ) (fun i _ => step i)
    rw [sum_add_distrib,← sum_mul,← sum_mul,sum_add_distrib,ts,
        ← sum_mul,← mul_sum,hw,← sum_mul,← mul_sum] at q
    change (∑ i, cost i) ≤ 2*k+1
    by_contra! bad
    have low : 2*k+2 ≤ ∑ i, cost i := by omega
    linarith only [q,Nat.mul_lt_mul_of_pos_right err hn,
      Nat.mul_le_mul_right M (Nat.mul_le_mul_right N low)]
  have zero : x = (fun _ => 0) := by funext e; exact Nat.eq_zero_of_not_pos fun h => pos ⟨e,h⟩
  subst x
  simp only [hits,ite_self,sum_const_zero,tsub_zero,zero_add]
  have q := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (k*w i) N)
  rw [← sum_mul, ← mul_sum, hw] at q
  rw [← mul_sum]
  have := Nat.le_of_mul_le_mul_right q hn
  omega

lemma clock {w : α → ℕ} {C : Load α} {N M p : ℕ}
    (hc : goodCaps C) (hw : ∑ i, w i = N) (hn : 0 < N)
    (h : closeWeights w C N M p) (k : ℕ) :
    Clock w C N p k (roundAt M N k) := by
  obtain ⟨_, _, upper, dense, gap⟩ := h
  let d := Fintype.card α
  let r := roundAt M N k
  let D := ∑ i : α, (M - w i)
  have total : D + N = d * M := by
    dsimp only [D, d]
    rw [← hw, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : α, M :=
        sum_congr rfl fun i _ => Nat.sub_add_cancel (upper i)
      _ = _ := by simp
  have err' : (p+1) * D < 4*M := by
    change (p+1) * (d * M - N) < 4*M at dense
    rwa [← total, Nat.add_sub_cancel] at dense
  have lost : p * D < 3 * M := by
    change p * (d * M - N) < 3 * M at gap
    rwa [← total, Nat.add_sub_cancel] at gap
  have hr : r * N ≤ 2 * k * M := Nat.div_mul_le_self _ _
  have earlyBound (a : ℕ) (ha : d * a ≤ 2 * N) (early : ¬ late d k r) :
      k * a / N < r := by
    have lt : 2 * k < d * r := lt_of_not_ge early
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    have hlt : k * a * d < r * N * d := by
      linarith only [Nat.mul_le_mul_left k ha, Nat.mul_lt_mul_of_pos_right lt hn]
    exact Nat.lt_of_mul_lt_mul_right hlt
  change Clock w C N p k r
  constructor
  · intro v
    change k * w v / N ≤ (2 * k * M / N) / 2
    apply (Nat.le_div_iff_mul_le (show 0 < 2 by omega)).mpr
    apply (Nat.le_div_iff_mul_le hn).mpr
    linarith only [Nat.div_mul_le_self (k * w v) N, Nat.mul_le_mul_left k (upper v)]
  · intro e he
    have bound : mass w e ≤ 2 * M := by
      calc
        mass w e ≤ ∑ _i ∈ e, M := sum_le_sum fun i _ => upper i
        _ = 2 * M := by simp [hc e he]
    change k * mass w e / N ≤ 2 * k * M / N
    apply Nat.div_le_div_right
    linarith only [Nat.mul_le_mul_left k bound]
  · exact fun e he early => earlyBound (mass w e) he early
  · intro v hv early
    have bound : d * (2 * w v) ≤ 2 * N := by
      change d * w v ≤ N at hv
      linarith only [hv]
    apply lt_of_le_of_lt _ (earlyBound _ bound early)
    apply (Nat.le_div_iff_mul_le hn).mpr
    linarith only [Nat.div_mul_le_self (k * w v) N]
  · intro hp v hv stage
    apply (Nat.le_div_iff_mul_le hn).mpr
    rcases stage with three | ⟨two, after⟩
    · have triple : 3 * D < 4 * M :=
        lt_of_le_of_lt (Nat.mul_le_mul_right D (show 3 ≤ p+1 by omega)) err'
      have start : 3 * N ≤ 2 * k * M := (Nat.mul_le_mul_right N three).trans hr
      have dk : d ≤ k := by
        by_contra! bad
        have one : 1 ≤ k := by
          by_contra! e
          rw [show k = 0 by omega] at start
          simp at start
          omega
        linarith only [total,triple,start,Nat.mul_le_mul_right M (show k + 1 ≤ d by omega),
          Nat.mul_le_mul_right M (show 2 ≤ d by omega)]
      change N < d * w v at hv
      simpa only [one_mul] using hv.le.trans (Nat.mul_le_mul_right (w v) dk)
    · have dbl : d * 2 ≤ 2 * k := (Nat.mul_le_mul_left d two).trans after
      have dk : d ≤ k := by omega
      change N < d * w v at hv
      simpa only [one_mul] using hv.le.trans (Nat.mul_le_mul_right (w v) dk)
  · intro rp
    have err : r * D < 3 * M := (Nat.mul_le_mul_right D rp).trans_lt lost
    change d * r ≤ 2 * k + 2
    have lt : d * r * M < (2 * k + 3) * M := by
      linarith only [hr, err, congrArg (fun a : ℕ => r * a) total]
    have : d * r < 2 * k + 3 := Nat.lt_of_mul_lt_mul_right lt
    omega
  · intro pr
    have start : (p+1) * N ≤ 2 * k * M :=
      (Nat.mul_le_mul_right N (show p+1 ≤ r by omega)).trans hr
    exact fun x hx hh => frozen hc hw hn upper err' start hx hh

end EJRWave

namespace EJRWaveLayer
open EJRWave Finset
variable {α : Type} [DecidableEq α]

-- Index i is the layer which buys the (i+1)-st unit.
def vertices (S : Finset (Edge α)) : Finset α := S.biUnion id

lemma mem_vertices {S : Finset (Edge α)} {v : α} :
    v ∈ vertices S ↔ ∃ e ∈ S, v ∈ e := by
  simp only [vertices, mem_biUnion, id_eq]

lemma mem_more {S : Finset (Edge α)} {e : Edge α} {v : α} :
    v ∈ vertices (insert e S) ↔ v ∈ e ∨ v ∈ vertices S := by
  simp only [vertices, biUnion_insert, id_eq, mem_union]

def Packing (C : Load α) (i : ℕ) (S : Finset (Edge α)) : Prop :=
  (∀ e ∈ S, i < C e) ∧ Set.PairwiseDisjoint (S : Set (Edge α)) id

-- Maximize only subject to retaining the vertices already covered.
def Closed (C : Load α) (i : ℕ) (S : Finset (Edge α)) : Prop :=
  Packing C i S ∧
    ∀ T, Packing C i T → vertices S ⊆ vertices T → vertices T ⊆ vertices S

variable {C : Load α} {i : ℕ} {S : Finset (Edge α)}

omit [DecidableEq α] in
lemma lower {j : ℕ} (h : Packing C i S) (le : j ≤ i) : Packing C j S :=
  ⟨fun e he => le.trans_lt (h.1 e he), h.2⟩

lemma add_edge (h : Packing C i S) {e : Edge α} (he : i < C e)
    (free : ∀ v ∈ e, v ∉ vertices S) : Packing C i (insert e S) := by
  constructor
  · intro g hg
    rcases mem_insert.mp hg with eq | hg
    · subst g
      exact he
    · exact h.1 g hg
  · rw [Finset.coe_insert]
    refine Set.pairwiseDisjoint_insert.mpr ⟨h.2, ?_⟩
    intro g hg _
    change Disjoint e g
    exact Finset.disjoint_left.mpr fun v hv hvg =>
      free v hv (mem_vertices.mpr ⟨g, hg, hvg⟩)

lemma hits_edge (hc : goodCaps C) (h : Closed C i S) (e : Edge α) (he : i < C e) :
    ∃ v ∈ e, v ∈ vertices S := by
  by_contra miss
  have free : ∀ v ∈ e, v ∉ vertices S := fun v hv h' => miss ⟨v, hv, h'⟩
  have back : vertices (insert e S) ⊆ vertices S :=
    h.2 _ (add_edge h.1 he free) (fun _ h' => mem_more.mpr (Or.inr h'))
  have pos : 0 < e.card := by
    rw [hc e (by omega)]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp pos
  exact free v hv (back (mem_more.mpr (Or.inl hv)))

lemma gone (h : Packing C i S) {e : Edge α} (he : e ∈ S) {x : α} (hx : x ∈ e) :
    x ∉ vertices (S.erase e) := by
  intro h'
  obtain ⟨g, hg, hgx⟩ := mem_vertices.mp h'
  obtain ⟨hne, hg'⟩ := mem_erase.mp hg
  have hd : Disjoint g e := h.2 hg' he hne
  exact Finset.disjoint_left.mp hd hgx hx

lemma no_fork (hc : goodCaps C) (h : Closed C 0 S) (a b u v : α)
    (he : {a,b} ∈ S) (hu : u ∉ vertices S) (hv : v ∉ vertices S)
    (hau : 0 < C {a,u}) (hbv : 0 < C {b,v}) : u = v := by
  by_contra huv
  have hab : a ≠ b := Finset.card_pair_eq_two_iff.mp (hc _ (h.1.1 _ he))
  have ha : a ∈ vertices S := mem_vertices.mpr ⟨_, he, by simp⟩
  have hb : b ∈ vertices S := mem_vertices.mpr ⟨_, he, by simp⟩
  have hav : a ≠ v := fun eq => hv (eq ▸ ha)
  have hub : u ≠ b := fun eq => hu (eq.symm ▸ hb)
  let T := S.erase {a,b}
  have hT : Packing C 0 T := by
    constructor
    · exact fun e h' => h.1.1 e (mem_of_mem_erase h')
    · exact h.1.2.subset (fun _ h' => mem_of_mem_erase h')
  have sub : vertices T ⊆ vertices S := by
    intro x hx
    obtain ⟨e, he', hxe⟩ := mem_vertices.mp hx
    exact mem_vertices.mpr ⟨e, mem_of_mem_erase he', hxe⟩
  have hta : a ∉ vertices T := gone h.1 he (by simp)
  have htb : b ∉ vertices T := gone h.1 he (by simp)
  have htu : u ∉ vertices T := fun hx => hu (sub hx)
  have htv : v ∉ vertices T := fun hx => hv (sub hx)
  have h₁ : Packing C 0 (insert {b,v} T) := by
    apply add_edge hT hbv
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htb
    · exact htv
  have h₂ : Packing C 0 (insert {a,u} (insert {b,v} T)) := by
    apply add_edge h₁ hau
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [mem_more, hab, hav, hta]
    · simp [mem_more, hub, huv, htu]
  have forward : vertices S ⊆ vertices (insert {a,u} (insert {b,v} T)) := by
    intro x hx
    obtain ⟨e, he', hxe⟩ := mem_vertices.mp hx
    rw [mem_more, mem_more]
    by_cases eq : e = {a,b}
    · subst e
      simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with rfl | rfl <;> simp
    · exact Or.inr (Or.inr (mem_vertices.mpr ⟨e, mem_erase.mpr ⟨eq, he'⟩, hxe⟩))
  exact hu (h.2 _ h₂ forward (mem_more.mpr (Or.inl (by simp))))

def ticket (S : Finset (Edge α)) : Load α := fun e => if e ∈ S then 1 else 0

def tally (F : ℕ → Finset (Edge α)) (r : ℕ) : Load α :=
  fun e => ∑ i ∈ range r, ticket (F i) e

lemma tally_step (F : ℕ → Finset (Edge α)) (r : ℕ) :
    tally F (r+1) = fun e => tally F r e + ticket (F r) e := by
  funext e
  simp only [tally, Finset.sum_range_succ]

lemma tally_mono (F : ℕ → Finset (Edge α)) : Monotone (tally F) := by
  apply monotone_nat_of_le_succ
  intro r e
  rw [tally_step]
  exact Nat.le_add_right _ _

lemma tally_le {F : ℕ → Finset (Edge α)} (h : ∀ i, Packing C i (F i)) (r : ℕ) (e : Edge α) :
    tally F r e ≤ C e := by
  suffices tally F r e ≤ min r (C e) from this.trans (min_le_right _ _)
  induction r with
  | zero => simp [tally]
  | succ r ih =>
    rw [tally_step]
    by_cases he : e ∈ F r
    · have := (h r).1 e he
      simp only [ticket, if_pos he]
      omega
    · simp only [ticket, if_neg he]
      omega

lemma tally_first {F : ℕ → Finset (Edge α)} {j : ℕ}
    (h : ∀ i ≤ j, F i = F 0) (e : Edge α) (he : e ∈ F 0) (r : ℕ) (hr : r ≤ j+1) :
    tally F r e = r := by
  unfold tally
  calc
    _ = ∑ _i ∈ range r, (1 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp [ticket, h i (by omega), he]
    _ = _ := by simp

lemma tally_zero {F : ℕ → Finset (Edge α)} {v : α}
    (h : ∀ i, v ∉ vertices (F i)) (e : Edge α) (he : v ∈ e) (r : ℕ) :
    tally F r e = 0 := by
  unfold tally
  apply Finset.sum_eq_zero
  intro i _
  have hn : e ∉ F i := fun h' => h i (mem_vertices.mpr ⟨e, h', he⟩)
  simp [ticket, hn]

variable [Fintype α]

lemma maximal (h : Packing C i S) :
    ∃ T, Closed C i T ∧ vertices S ⊆ vertices T := by
  classical
  let A := (univ : Finset (Finset (Edge α))).filter fun T =>
    Packing C i T ∧ vertices S ⊆ vertices T
  have hs : S ∈ A := mem_filter.mpr ⟨mem_univ _, h, fun _ hx => hx⟩
  obtain ⟨T, ht, hmax⟩ := A.exists_max_image (fun B => (vertices B).card) ⟨S, hs⟩
  obtain ⟨hT, sub⟩ := (mem_filter.mp ht).2
  refine ⟨T, ⟨hT, ?_⟩, sub⟩
  intro B hB hsub
  have hb : B ∈ A := mem_filter.mpr ⟨mem_univ _, hB, sub.trans hsub⟩
  exact (Finset.eq_of_subset_of_card_le hsub (hmax B hb)).ge

lemma above (h : Packing C i S)
    (hi : (univ : Finset (Edge α)).sup C ≤ i) : vertices S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨e, he, _⟩ := mem_vertices.mp hv
  have le : C e ≤ (univ : Finset (Edge α)).sup C :=
    Finset.le_sup (f := C) (mem_univ e)
  exact (not_lt_of_ge (le.trans hi)) (h.1 e he)

lemma descend (C : Load α) (n : ℕ) :
    ∀ k : ℕ, (univ : Finset (Edge α)).sup C ≤ k+n →
    ∃ F : ℕ → Finset (Edge α), ∀ i, k ≤ i →
      Closed C i (F i) ∧ vertices (F (i+1)) ⊆ vertices (F i) := by
  induction n with
  | zero =>
    intro k cap
    refine ⟨fun _ => ∅, ?_⟩
    intro i hi
    refine ⟨⟨by simp [Packing], ?_⟩, fun _ hx => hx⟩
    intro T ht _
    have eq : vertices T = ∅ := above ht (by omega)
    simpa only [eq] using (Finset.empty_subset (vertices (∅ : Finset (Edge α))))
  | succ n ih =>
    intro k cap
    obtain ⟨F, hF⟩ := ih (k+1) (by omega)
    obtain ⟨S, hS, sub⟩ := maximal (lower (hF (k+1) le_rfl).1.1 (Nat.le_succ k))
    refine ⟨fun i => if i = k then S else F i, ?_⟩
    intro i hi
    have ne : i+1 ≠ k := by omega
    by_cases eq : i = k
    · subst i
      simp only [if_neg ne]
      exact ⟨hS, sub⟩
    · simp only [if_neg eq, if_neg ne]
      exact hF i (by omega)

lemma lifetimes {F : ℕ → Finset (Edge α)}
    (hF : ∀ i, Closed C i (F i) ∧ vertices (F (i+1)) ⊆ vertices (F i)) :
    ∃ a : α → ℕ, (∀ i v, v ∈ vertices (F i) ↔ i < a v) ∧
      ∀ v, a v ≤ (univ : Finset (Edge α)).sup C := by
  classical
  let P := (univ : Finset (Edge α)).sup C
  have top : vertices (F P) = ∅ := above (hF P).1.1 le_rfl
  have htop (v : α) : v ∉ vertices (F P) := by simp [top]
  have stop (v : α) : ∃ i, v ∉ vertices (F i) := ⟨P, htop v⟩
  let a (v : α) := Nat.find (stop v)
  have anti : Antitone (fun i => vertices (F i)) :=
    antitone_nat_of_succ_le fun i => (hF i).2
  refine ⟨a, ?_, fun v => Nat.find_min' (stop v) (htop v)⟩
  intro i v
  constructor
  · intro hv
    by_contra! h
    have hn : v ∉ vertices (F (a v)) := Nat.find_spec (stop v)
    have sub : vertices (F i) ⊆ vertices (F (a v)) := anti h
    exact hn (sub hv)
  · intro hi
    by_contra hn
    have le : a v ≤ i := Nat.find_min' (stop v) hn
    omega

omit [DecidableEq α] in
lemma least_life (a : α → ℕ) :
    ∃ j : ℕ, (∀ v, 0 < a v → j+1 ≤ a v) ∧
      ∀ r, j+1 < r → (∃ v, 0 < a v ∧ a v < r) ∨ ∀ v, a v = 0 := by
  classical
  by_cases hz : ∀ v, a v = 0
  · refine ⟨0, ?_, fun _ _ => Or.inr hz⟩
    intro v hv
    rw [hz v] at hv
    omega
  obtain ⟨v, hv⟩ := not_forall.mp hz
  let T := univ.filter fun x => 0 < a x
  have hT : v ∈ T := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hv⟩
  obtain ⟨u, hu, hm⟩ := T.exists_min_image a ⟨v, hT⟩
  have hpos := (mem_filter.mp hu).2
  refine ⟨a u - 1, ?_, ?_⟩
  · intro x hx
    have := hm x (mem_filter.mpr ⟨mem_univ _, hx⟩)
    omega
  · intro r hr
    exact Or.inl ⟨u, hpos, by omega⟩

lemma hit_one (h : Packing C i S) (v : α) :
    hits (ticket S) v = if v ∈ vertices S then 1 else 0 := by
  unfold hits
  by_cases hv : v ∈ vertices S
  · obtain ⟨e, he, hve⟩ := mem_vertices.mp hv
    rw [if_pos hv, Finset.sum_eq_single e]
    · simp [ticket, hve, he]
    · intro g _ hne
      by_cases hg : g ∈ S
      · have hd : Disjoint e g := h.2 he hg hne.symm
        have hvg : v ∉ g := Finset.disjoint_left.mp hd hve
        simp [hvg]
      · simp [ticket, hg]
    · simp
  · rw [if_neg hv]
    apply sum_eq_zero
    intro e _
    by_cases he : e ∈ S
    · have hve : v ∉ e := fun h' => hv (mem_vertices.mpr ⟨e, he, h'⟩)
      simp [hve]
    · simp [ticket, he]

lemma add_hits (x y : Load α) (v : α) :
    hits (fun e => x e + y e) v = hits x v + hits y v := by
  unfold hits
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : v ∈ e <;> simp [h]

lemma hit_tally {F : ℕ → Finset (Edge α)} {a : α → ℕ}
    (hF : ∀ i, Packing C i (F i)) (ha : ∀ i v, v ∈ vertices (F i) ↔ i < a v)
    (r : ℕ) (v : α) : hits (tally F r) v = min r (a v) := by
  induction r with
  | zero => simp [hits, tally]
  | succ r ih =>
    rw [tally_step, add_hits, ih, hit_one (hF r)]
    by_cases hv : v ∈ vertices (F r)
    · rw [if_pos hv]
      have := (ha r v).mp hv
      omega
    · rw [if_neg hv]
      have : ¬ r < a v := fun h => hv ((ha r v).mpr h)
      omega

end EJRWaveLayer

theorem ejr_pair_wave_layers {α : Type} [Fintype α] [DecidableEq α]
    (C : EJRWave.Load α) (hc : EJRWave.goodCaps C) : Nonempty (EJRWave.Layers C) := by
  classical
  let P := (Finset.univ : Finset (EJRWave.Edge α)).sup C
  obtain ⟨F, hf⟩ := EJRWaveLayer.descend C P 0 (by simp [P])
  have hF (i : ℕ) := hf i (Nat.zero_le i)
  obtain ⟨a, ha, ht⟩ := EJRWaveLayer.lifetimes hF
  obtain ⟨j, hlo, hdrop⟩ := EJRWaveLayer.least_life a
  -- While the vertex set stays constant, reuse its last matching.
  let B (i : ℕ) := F (max i j)
  have hb (i : ℕ) : EJRWaveLayer.Packing C i (B i) :=
    EJRWaveLayer.lower (hF (max i j)).1.1 (le_max_left i j)
  have life (i : ℕ) (v : α) : v ∈ EJRWaveLayer.vertices (B i) ↔ i < a v := by
    change v ∈ EJRWaveLayer.vertices (F (max i j)) ↔ i < a v
    rw [ha, max_lt_iff]
    exact ⟨And.left, fun h => ⟨h, hlo v (by omega)⟩⟩
  have early (i : ℕ) (hi : i ≤ j) : B i = B 0 := by
    exact congrArg F ((max_eq_right hi).trans (max_eq_right (Nat.zero_le j)).symm)
  have hclosed : EJRWaveLayer.Closed C 0 (B 0) := by
    have eq : EJRWaveLayer.vertices (B 0) = EJRWaveLayer.vertices (F 0) := by
      ext v
      rw [life, ha]
    refine ⟨hb 0, ?_⟩
    intro T hT incl
    rw [eq] at incl ⊢
    exact (hF 0).1.2 _ hT incl
  refine ⟨{
    R := j+1
    alive := a
    base := EJRWaveLayer.tally B
    block := B 0
    chain := EJRWaveLayer.tally_mono B
    supply := EJRWaveLayer.tally_le hb
    count := EJRWaveLayer.hit_tally hb life
    cover := ?_
    height := ht
    low := hlo
    drops := hdrop
    size := fun e he => hc e ((hb 0).1 e he)
    early := EJRWaveLayer.tally_first early
    union_eq := ?_
    apart := (hb 0).2
    private_zero := ?_
    no_path := ?_ }⟩
  · intro e he
    obtain ⟨v, hv, hv'⟩ :=
      EJRWaveLayer.hits_edge hc (hF (C e - 1)).1 e (by omega)
    have := (ha _ v).mp hv'
    exact ⟨v, hv, by omega⟩
  · ext v
    change v ∈ EJRWaveLayer.vertices (B 0) ↔ _
    rw [life]
    simp
  · intro v hv e he r
    refine EJRWaveLayer.tally_zero (F := B) (v := v) ?_ e he r
    intro i hi
    have := (life i v).mp hi
    omega
  · intro b c u v he hu hv hbu hcv
    refine EJRWaveLayer.no_fork hc hclosed b c u v he ?_ ?_ hbu hcv
    · simp only [life, hu, lt_self_iff_false, not_false_eq_true]
    · simp only [life, hv, lt_self_iff_false, not_false_eq_true]

namespace EJRWave
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {w : α → ℕ} {C : Load α} {N M p k r : ℕ}

def bill (w : α → ℕ) (N k : ℕ) (x : Load α) (v : α) :=
  hits x v + 2 * (k * w v / N - hits x v)

def affordable (w : α → ℕ) (N k : ℕ) (x : Load α) :=
  (∑ v, bill w N k x v) ≤ 2*k+1

lemma pay_round {x : Load α} (cl : Clock w C N p k r) (rp : r ≤ p)
    (bound : ∀ v, hits x v ≤ r)
    (extra : ¬ late (Fintype.card α) k r → ∃ v, bill w N k x v < r) :
    affordable w N k x := by
  have le : ∀ v, bill w N k x v ≤ r := by
    intro v
    unfold bill
    have := cl.base v
    specialize bound v
    omega
  have eq : (∑ _ : α, r) = Fintype.card α * r := by simp
  unfold affordable
  by_cases h : late (Fintype.card α) k r
  · exact (sum_le_sum fun i _ => le i).trans (eq.le.trans (le_trans h (Nat.le_succ _)))
  obtain ⟨v,hv⟩ := extra h
  have lt := sum_lt_sum (s:=univ) (fun i _ => le i) ⟨v,mem_univ _,hv⟩
  have := cl.first rp
  omega

lemma pay_end {x : Load α} (cap : ∀ i, p * N ≤ 2 * (k * w i))
    (hw : ∑ i, w i = N) (hn : 0 < N) (bound : ∀ i, hits x i ≤ p) :
    affordable w N k x := by
  have le (i : α) : bill w N k x i * N ≤ 2 * (k * w i) := by
    unfold bill
    by_cases b : k * w i / N ≤ hits x i
    · rw [Nat.sub_eq_zero_of_le b, mul_zero, add_zero]
      exact (Nat.mul_le_mul_right N (bound i)).trans (cap i)
    have ha : hits x i + 2 * (k * w i / N - hits x i) ≤ 2 * (k * w i / N) := by omega
    exact (Nat.mul_le_mul_right N ha).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  unfold affordable
  refine le_trans ?_ (Nat.le_succ _)
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [sum_mul]
  exact (sum_le_sum fun i _ => le i).trans (by rw [← mul_sum, ← mul_sum, hw, mul_assoc])

lemma al_max (L : Layers C) (hp : ∀ e, C e ≤ p) (i : α) : L.alive i ≤ p :=
  (L.height i).trans (Finset.sup_le fun e _ => hp e)

lemma default_hit (L : Layers C) (cl : Clock w C N p k r) (e : Edge α) (he : 0 < C e) :
    ∃ v ∈ e, 0 < L.alive v ∧ min (C e) (k * mass w e / N) ≤ hits (L.base r) v := by
  obtain ⟨v,hv,hh⟩ := L.cover e he
  exact ⟨v,hv,he.trans_le hh,by rw [L.count]; have := cl.pair e he; omega⟩

lemma base_end (L : Layers C) (cl : Clock w C N p k r)
    (hw : ∑ i, w i = N) (hn : 0 < N) (hp : ∀ e, C e ≤ p)
    (hr : L.R < r) : affordable w N k (L.base r) := by
  rcases L.drops r hr with ⟨i,hi,hi'⟩|z
  · by_cases rp : r ≤ p
    · apply pay_round cl rp (fun j => by rw [L.count]; omega)
      exact fun _ => ⟨i,by unfold bill; rw [L.count]; have := cl.base i; omega⟩
    exact cl.beyond (by omega) (L.base r) (L.supply r) fun j => by
      rw [L.count]
      exact (min_le_right _ _).trans (al_max L hp j)
  exact pay_end (p:=0) (fun _ => by simp) hw hn fun j => by simp [L.count,z]

lemma full_fits (L : Layers C) (cl : Clock w C N p k r) (pa : affordable w N k (L.base r)) :
    fits w C N k (L.base r) := by
  refine ⟨L.supply r,fun e he => ?_,pa⟩
  obtain ⟨v,a,_,h⟩ := default_hit L cl e he
  exact ⟨v,a,h⟩

lemma alive_of (L : Layers C) {e : Edge α} (he : e ∈ L.block) {v : α} (hv : v ∈ e) :
    0 < L.alive v := by
  have h : v ∈ L.block.biUnion id := mem_biUnion.mpr ⟨e,he,hv⟩
  rw [L.union_eq] at h
  exact (mem_filter.mp h).2

lemma block_light (L : Layers C) (hw : ∑ i, w i = N) (hn : 0 < N)
    (big : ∀ i, L.alive i = 0 → N < Fintype.card α * w i) :
    ∃ e ∈ L.block, Fintype.card α * mass w e ≤ 2 * N := by
  let T := L.block.biUnion id
  have dis : Set.PairwiseDisjoint (L.block : Set (Edge α)) id := L.apart
  have live : ∀ v, v ∉ T → L.alive v = 0 := by
    intro v h
    simp only [T,L.union_eq,mem_filter,mem_univ,true_and,not_lt] at h
    omega
  by_contra! h
  let f (v : α) := Fintype.card α * w v
  have one : (∑ _ ∈ T, N) ≤ ∑ v ∈ T, f v := by
    unfold T
    rw [sum_biUnion dis, sum_biUnion dis]
    refine sum_le_sum fun e he => ?_
    change (∑ _ ∈ e, N) ≤ ∑ i ∈ e, Fintype.card α * w i
    rw [← mul_sum,sum_const,smul_eq_mul,L.size e he]
    exact (h e he).le
  have two : ∀ v ∈ Tᶜ, N < f v := fun v hv => big v (live v (mem_compl.mp hv))
  have eq : (∑ _ ∈ T, N) + ∑ _ ∈ Tᶜ, N = (∑ i ∈ T, f i) + ∑ i ∈ Tᶜ, f i := by
    rw [sum_add_sum_compl,sum_add_sum_compl]
    simp [f,← mul_sum,hw]
  by_cases z : Tᶜ.Nonempty
  · obtain ⟨i,hi⟩ := z
    have lt := sum_lt_sum (s:=Tᶜ) (fun j hj => (two j hj).le) ⟨i,hi,two i hi⟩
    omega
  have b : L.block.Nonempty := by
    by_contra nb
    have e : T = ∅ := by simp [T,not_nonempty_iff_eq_empty.mp nb]
    have nz : (univ : Finset α).Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hw
      omega
    exact z (by simpa [e] using nz)
  have lt : (∑ _ ∈ T, N) < ∑ v ∈ T, f v := by
    unfold T
    rw [sum_biUnion dis,sum_biUnion dis]
    have step (e : Edge α) (he : e ∈ L.block) : (∑ _ ∈ id e,N) < ∑ i ∈ id e, f i := by
      change (∑ _ ∈ e,N) < ∑ i ∈ e, Fintype.card α * w i
      rw [← mul_sum,sum_const,smul_eq_mul,L.size e he]
      exact h e he
    obtain ⟨e,he⟩ := b
    exact sum_lt_sum (fun g hg => (step g hg).le) ⟨e,he,step e he⟩
  have ez := not_nonempty_iff_eq_empty.mp z
  rw [ez,sum_empty,sum_empty] at eq
  omega

def cut (x : Load α) (e : Edge α) (z : ℕ) : Load α :=
  fun f => if f = e then x f - z else x f
def bump (x : Load α) (e : Edge α) (z : ℕ) : Load α :=
  fun f => if f = e then x f + z else x f

omit [Fintype α] in
lemma cut_mono {x y : Load α} {e : Edge α} {s t : ℕ} (xy : x ≤ y)
    (h : x e - s ≤ y e - t) : cut x e s ≤ cut y e t := by
  intro f
  by_cases b : f = e
  · simpa [cut,b] using h
  simpa [cut,b] using xy f

omit [Fintype α] in
lemma bump_mono {x y : Load α} {e : Edge α} {s t : ℕ} (xy : x ≤ y)
    (h : s ≤ t) : bump x e s ≤ bump y e t := by
  intro f
  have : x f ≤ y f := xy f
  simp only [bump]
  split <;> omega

lemma hit_bump (x : Load α) (e : Edge α) (z : ℕ) (v : α) :
    hits (bump x e z) v = hits x v + (if v ∈ e then z else 0) := by
  have eq : (if v ∈ e then z else 0) =
      ∑ f : Edge α, if f = e then (if v ∈ e then z else 0) else 0 := by simp
  unfold hits
  rw [eq,← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : f=e
  · subst f; by_cases hv : v ∈ e <;> simp [hv,bump]
  simp [h,bump]

lemma hit_cut {x : Load α} {e : Edge α} {z : ℕ} (h : z ≤ x e) (v : α) :
    hits (cut x e z) v + (if v ∈ e then z else 0) = hits x v := by
  rw [← hit_bump]
  have e1 : bump (cut x e z) e z = x := by
    funext f
    by_cases a : f=e
    · simp [bump,cut,a,Nat.sub_add_cancel h]
    simp [bump,cut,a]
  rw [e1]

omit [Fintype α] in
lemma cut_fits {x : Load α} (h : x ≤ C) (e : Edge α) (z : ℕ) : cut x e z ≤ C := by
  intro f
  have hh : x f ≤ C f := h f
  change (if f = e then x f - z else x f) ≤ C f
  split
  · exact (Nat.sub_le _ _).trans hh
  exact hh

omit [Fintype α] in
lemma bump_fits {x : Load α} (h : x ≤ C) {e : Edge α} (he : 0 < C e)
    (zero : x e = 0) {z : ℕ} (hz : z ≤ 1) : bump x e z ≤ C := by
  intro f
  by_cases a : f=e
  · simp [bump,a,zero]; omega
  simpa [bump,a] using h f

omit [Fintype α] in
lemma edge_out (hc : goodCaps C) {e : Edge α} (he : 0 < C e) {i : α} (hi : i ∈ e) :
    ∃ j, i ≠ j ∧ e = {i,j} := by
  obtain ⟨v,u,ne,rfl⟩ := card_eq_two.mp (hc e he)
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨u,ne,rfl⟩
  exact ⟨v,ne.symm,pair_comm _ _⟩

lemma plain (L : Layers C) (hc : goodCaps C) (hw : ∑ i, w i = N) (hn : 0 < N)
    (h : closeWeights w C N M p)
    (ok : ∀ r ≤ L.R, 0 < r → (∃ i, L.alive i = 0 ∧ Fintype.card α * w i ≤ N)
         ∨ (r = 1 ∧ ∃ i, L.alive i = 0)) : solve w C N := by
  refine ⟨fun k => L.base (roundAt M N k),L.chain.comp (round_mono M N),fun k => ?_⟩
  let r := roundAt M N k
  have cl : Clock w C N p k r := clock hc hw hn h k
  apply full_fits L cl
  by_cases out : L.R < r
  · exact base_end L cl hw hn h.2.1 out
  by_cases rp : r ≤ p
  · refine pay_round cl rp (fun i => by rw [L.count]; omega) ?_
    intro before
    have pos : 0 < r := by
      unfold late at before
      by_contra! h0
      simp [Nat.eq_zero_of_le_zero h0] at before
    rcases ok r (by omega) pos with ⟨i,hi,q⟩|⟨e,i,hi⟩
    · exact ⟨i,by unfold bill; rw [L.count,hi]; have := cl.small i q before; omega⟩
    exact ⟨i,by unfold bill; rw [L.count,hi]; have := cl.base i; omega⟩
  exact cl.beyond (by omega) (L.base r) (L.supply r) fun i => by
    rw [L.count]
    exact (min_le_right _ _).trans (al_max L h.2.1 i)

variable {a b u : α}

lemma both_live (L : Layers C) (ab : ({a,b} : Edge α) ∈ L.block) :
    0 < L.alive a ∧ 0 < L.alive b ∧ a ≠ b := by
  exact ⟨alive_of L ab (by simp),alive_of L ab (by simp),
    fun h => by simpa [h] using L.size _ ab⟩

lemma delay_edge (L : Layers C) (hc : goodCaps C) (hw : ∑ i, w i = N) (hn : 0 < N)
    (h : closeWeights w C N M p) (ab : ({a,b} : Edge α) ∈ L.block)
    (light : Fintype.card α * mass w {a,b} ≤ 2 * N)
    (alone : ∀ i ∈ ({a,b} : Edge α), ∀ j, L.alive j = 0 → C {i,j} = 0) :
    solve w C N := by
  classical
  let z (k r : ℕ) := if r ≤ L.R ∧ ¬ late (Fintype.card α) k r then 1 else 0
  let y (k r : ℕ) := cut (L.base r) {a,b} (z k r)
  obtain ⟨la,lb,_⟩ := both_live L ab
  have mon : ∀ {k l r s}, k ≤ l → r ≤ s → y k r ≤ y l s := by
    intro k l r s kl rs
    apply cut_mono (L.chain rs)
    have m : L.base r {a,b} ≤ L.base s {a,b} := L.chain rs _
    by_cases sr : s ≤ L.R
    · rw [L.early _ ab r (rs.trans sr),L.early _ ab s sr]
      by_cases eq : r = s
      · subst s
        by_cases t : late (Fintype.card α) k r
        · have tl : late (Fintype.card α) l r := le_trans t (Nat.mul_le_mul_left 2 kl)
          simp [z,t,tl]
        have one : z k r = 1 := if_pos ⟨sr,t⟩
        have lim : z l r ≤ 1 := by unfold z;split <;> omega
        omega
      have lim : z l s ≤ 1 := by unfold z;split <;> omega
      omega
    have zero : z l s = 0 := if_neg (fun h => sr h.1)
    omega
  refine ⟨fun k => y k (roundAt M N k),fun _ _ kl => mon kl (round_mono M N kl),fun k => ?_⟩
  let r := roundAt M N k
  have cl : Clock w C N p k r := clock hc hw hn h k
  change fits w C N k (y k r)
  by_cases out : L.R < r
  · have eq : y k r = L.base r := by funext i; simp [y,cut,z,not_le.mpr out]
    rw [eq]
    exact full_fits L cl (base_end L cl hw hn h.2.1 out)
  have rr : r ≤ L.R := by omega
  have rp := rr.trans ((L.low a la).trans (al_max L h.2.1 a))
  have tr : z k r ≤ L.base r {a,b} := by
    rw [L.early _ ab r rr]
    by_cases zr : r=0
    · simp [z,zr,late]
    unfold z
    split <;> omega
  have eq (v : α) : hits (y k r) v + (if v ∈ ({a,b} : Edge α) then z k r else 0)
      = min r (L.alive v) := (hit_cut tr v).trans (L.count r v)
  refine ⟨cut_fits (L.supply r) _ _,fun e he => ?_,pay_round cl rp ?_ ?_⟩
  · obtain ⟨i,hi,li,qi⟩ := default_hit L cl e he
    rw [L.count] at qi
    by_cases ia : i ∈ ({a,b} : Edge α)
    · obtain ⟨j,ij,ee⟩ := edge_out hc he hi
      have lj : 0 < L.alive j := by
        by_contra! emp
        rw [ee,alone i ia j (by omega)] at he
        omega
      by_cases ja : j ∈ ({a,b} : Edge α)
      · have E : e = {a,b} := eq_of_subset_of_card_le
          (by rw [ee]; exact insert_subset ia (singleton_subset_iff.mpr ja))
          (by rw [hc e he,L.size _ ab])
        refine ⟨i,hi,?_⟩
        have a1 := eq i
        refine (min_le_right _ _).trans ?_
        have ri := L.low i li
        by_cases t : late (Fintype.card α) k r
        · have := cl.pair e he
          simp [z,t] at a1
          omega
        have := cl.light e (by rw [E];exact light) t
        unfold z at a1
        split_ifs at a1 <;> omega
      have ej := eq j
      simp [ja] at ej
      exact ⟨j,by rw [ee];simp,by have := L.low j lj; omega⟩
    exact ⟨i,hi,by have := eq i; simp [ia] at this; omega⟩
  · intro v; have := eq v; omega
  intro before
  have ea := eq a
  simp [z,before,rr] at ea
  exact ⟨a,by unfold bill; have := cl.base a; have := L.low a la; omega⟩

lemma one_pay (L : Layers C)
    (hu : L.alive u = 0) (au : a ≠ u) (paid : 1 ≤ k * w u / N)
    (old : affordable w N k (L.base r)) :
    affordable w N k (bump (L.base r) {a,u} 1) := by
  let y := bump (L.base r) {a,u} 1
  have le (i : α) :
      bill w N k y i + (if i = u then 1 else 0) ≤
      bill w N k (L.base r) i + (if i = a then 1 else 0) := by
    unfold bill y
    rw [hit_bump]
    by_cases b : i = u
    · subst i
      simp [L.count,hu,Ne.symm au]
      omega
    by_cases c : i = a
    · simp [c,au]; omega
    simp [b,c]
  have g := sum_le_sum (s:=univ) (fun i _ => le i)
  rw [sum_add_distrib,sum_add_distrib] at g
  simp only [sum_ite_eq',mem_univ,if_true] at g
  exact (Nat.le_of_add_le_add_right g).trans old

lemma one_edge (L : Layers C) (hc : goodCaps C) (hw : ∑ i, w i = N) (hn : 0 < N)
    (h : closeWeights w C N M p) (ab : ({a,b} : Edge α) ∈ L.block)
    (two : 2 ≤ L.R) (au : 0 < C {a,u}) (hu : L.alive u = 0)
    (big : N < Fintype.card α * w u)
    (alone : ∀ j, L.alive j = 0 → C {b,j} = 0) : solve w C N := by
  let z (r : ℕ) := if 2 ≤ r ∧ r ≤ L.R then 1 else 0
  let g (r : ℕ) := if 2 ≤ r then 1 else 0
  let y (r : ℕ) := bump (cut (L.base r) {a,b} (z r)) {a,u} (g r)
  obtain ⟨la,lb,ne⟩ := both_live L ab
  have na : a ≠ u := by rintro rfl; omega
  have nb : b ≠ u := by rintro rfl; omega
  have ra := L.low a la
  have rb := L.low b lb
  have mon : Monotone y := by
    intro r s rs
    apply bump_mono
    · apply cut_mono (L.chain rs)
      by_cases sr : s ≤ L.R
      · rw [L.early _ ab r (rs.trans sr),L.early _ ab s sr]
        unfold z; split_ifs <;> omega
      have m : L.base r {a,b} ≤ L.base s {a,b} := L.chain rs _
      unfold z; split_ifs <;> omega
    unfold g; split_ifs <;> omega
  refine ⟨fun k => y (roundAt M N k),mon.comp (round_mono M N),fun k => ?_⟩
  let r := roundAt M N k
  have cl : Clock w C N p k r := clock hc hw hn h k
  change fits w C N k (y r)
  have cap : y r ≤ C := by
    apply bump_fits (cut_fits (L.supply r) _ _) au
    · simp [cut,L.private_zero u hu {a,u} (by simp)]
    unfold g; split <;> omega
  by_cases out : L.R < r
  · have eq : y r = bump (L.base r) {a,u} 1 := by
      funext i
      simp [y,z,not_le.mpr out,g,show 2 ≤ r by omega,bump,cut]
    refine ⟨cap,fun e he => ?_,?_⟩
    · obtain ⟨i,hi,_,qi⟩ := default_hit L cl e he
      exact ⟨i,hi,by rw [eq,hit_bump];omega⟩
    have pp := two.trans (ra.trans (al_max L h.2.1 a))
    rw [eq]
    exact one_pay L hu na (cl.saved pp u big (Or.inl (by omega)))
      (base_end L cl hw hn h.2.1 out)
  have rr : r ≤ L.R := by omega
  have tr : z r ≤ L.base r {a,b} := by
    rw [L.early _ ab r rr]; unfold z; split <;> omega
  have eq (v : α) : hits (y r) v + (if v ∈ ({a,b} : Edge α) then z r else 0) =
      min r (L.alive v) + (if v ∈ ({a,u} : Edge α) then g r else 0) := by
    unfold y
    rw [hit_bump,add_right_comm,hit_cut tr,L.count]
  have ok (v) (hv : v ≠ b) (lv : 0 < L.alive v) : hits (y r) v = r := by
    have t := eq v
    have vu : v ≠ u := by rintro rfl; omega
    have := L.low v lv
    simp [hv,vu,z,rr,g] at t
    omega
  have eb := eq b
  simp [ne.symm,nb,z,rr,g] at eb
  refine ⟨cap,fun e he => ?_,pay_round cl (rr.trans (ra.trans (al_max L h.2.1 a))) ?_ ?_⟩
  · obtain ⟨i,hi,li,qi⟩ := default_hit L cl e he
    have lim := cl.pair e he
    by_cases iv : i=b
    · subst i
      obtain ⟨j,bj,ee⟩ := edge_out hc he hi
      have lj : 0 < L.alive j := by
        by_contra! emp
        rw [ee,alone j (by omega)] at he
        omega
      exact ⟨j,by rw [ee];simp,by rw [ok j bj.symm lj];omega⟩
    exact ⟨i,hi,by rw [ok i iv li];omega⟩
  · intro v
    by_cases hv : v = b
    · subst v; split_ifs at eb <;> omega
    have t := eq v
    by_cases vu : v=u
    · subst v
      simp [hu,na.symm,nb.symm,g] at t
      split_ifs at t <;> omega
    simp [hv,vu,z,rr,g] at t
    omega
  intro before
  by_cases h2 : 2 ≤ r
  · refine ⟨b,?_⟩
    unfold bill
    have := cl.base b
    rw [if_pos h2] at eb
    omega
  have t := eq u
  simp [hu,na.symm,nb.symm,g,h2] at t
  have pos : 0 < r := by
    by_contra! zr
    simp [late,Nat.eq_zero_of_le_zero zr] at before
  exact ⟨u,by unfold bill;have := cl.base u;omega⟩

lemma triangle (L : Layers C) (hc : goodCaps C) (hw : ∑ i, w i = N) (hn : 0 < N)
    (h : closeWeights w C N M p) (ab : ({a,b} : Edge α) ∈ L.block)
    (two : 2 ≤ L.R) (au : 0 < C {a,u}) (bu : 0 < C {b,u}) (hu : L.alive u = 0)
    (light : Fintype.card α * mass w {a,b} ≤ 2 * N) : solve w C N := by
  classical
  obtain ⟨la,lb,ne⟩ := both_live L ab
  have na : a ≠ u := by rintro rfl; omega
  have nb : b ≠ u := by rintro rfl; omega
  have ra := L.low a la
  have rb := L.low b lb
  have pp := two.trans (ra.trans (al_max L h.2.1 a))
  let z (k r : ℕ) := if r = 0 then 0 else
    if r = 2 ∧ ¬ late (Fintype.card α) k r then 2 else 1
  let g (r : ℕ) := if 1 ≤ r then 1 else 0
  let f (r : ℕ) := if 2 ≤ r then 1 else 0
  let y (k r : ℕ) := bump (bump (cut (L.base r) {a,b} (z k r)) {a,u} (g r)) {b,u} (f r)
  have monot : ∀ {k l r s}, k ≤ l → r ≤ s → y k r ≤ y l s := by
    intro k l r s kl rs
    apply bump_mono
    · apply bump_mono
      · apply cut_mono (L.chain rs)
        by_cases sr : s ≤ 2
        · rw [L.early _ ab r (rs.trans (sr.trans two)),L.early _ ab s (sr.trans two)]
          by_cases eq : r = s
          · subst s; unfold z late; split_ifs <;> omega
          unfold z; split_ifs <;> omega
        have mo : L.base r {a,b} ≤ L.base s {a,b} := L.chain rs _
        by_cases zr : r = 0
        · subst r; rw [L.early _ ab 0 (Nat.zero_le _)]; omega
        have sz : s ≠ 2 := by omega
        have sp : s ≠ 0 := by omega
        simp [z,sz,sp,zr]; split_ifs <;> omega
      unfold g; split_ifs <;> omega
    unfold f; split_ifs <;> omega
  refine ⟨fun k => y k (roundAt M N k),fun _ _ kl => monot kl (round_mono M N kl),fun k => ?_⟩
  let r := roundAt M N k
  have cl : Clock w C N p k r := clock hc hw hn h k
  change fits w C N k (y k r)
  have diff : ({b,u} : Edge α) ≠ {a,u} := by
    intro he
    have hh : b ∈ ({a,u} : Edge α) := by rw [← he];simp
    simp [ne.symm,nb] at hh
  have cap : y k r ≤ C := by
    refine bump_fits ?_ bu ?_ ?_
    · apply bump_fits (cut_fits (L.supply r) _ _) au
      · simp [cut,L.private_zero u hu {a,u} (by simp)]
      unfold g; split <;> omega
    · simp [bump,diff,cut,L.private_zero u hu {b,u} (by simp)]
    unfold f; split <;> omega
  have tr : z k r ≤ L.base r {a,b} := by
    by_cases r2 : r ≤ 2
    · rw [L.early _ ab r (r2.trans two)]
      unfold z; split_ifs <;> omega
    have m : L.base 2 {a,b} ≤ L.base r {a,b} := L.chain (show 2 ≤ r by omega) _
    rw [L.early _ ab 2 two] at m
    unfold z; split_ifs <;> omega
  have eq (v : α) : hits (y k r) v + (if v ∈ ({a,b} : Edge α) then z k r else 0) =
      min r (L.alive v) + (if v ∈ ({a,u} : Edge α) then g r else 0)
        + (if v ∈ ({b,u} : Edge α) then f r else 0) := by
    unfold y
    rw [hit_bump,hit_bump,add_right_comm,add_right_comm (hits (cut _ _ _) _),
        hit_cut tr,L.count]
  have ea := eq a
  have eb := eq b
  have eu := eq u
  simp [ne,ne.symm,na,nb,na.symm,nb.symm,hu] at ea eb eu
  have ordinary (v) (va : v ≠ a) (vb : v ≠ b) (vu : v ≠ u) :
      hits (y k r) v = min r (L.alive v) := by
    simpa [va,vb,vu] using eq v
  have plain_hits (v) (hi : 0 < L.alive v) (va : v ≠ a) (vb : v ≠ b) :
      hits (y k r) v = min r (L.alive v) :=
    ordinary v va vb (by rintro rfl;omega)
  have tail (r3 : 3 ≤ r) (v) (hi : 0 < L.alive v) :
      hits (y k r) v = min r (L.alive v) := by
    have h0 : r ≠ 0 := by omega
    have h2 : r ≠ 2 := by omega
    by_cases va : v = a
    · subst v; simp [g,z,h0,h2,show 1 ≤ r by omega] at ea; omega
    by_cases vb : v = b
    · subst v; simp [f,z,h0,h2,show 2 ≤ r by omega] at eb; omega
    exact plain_hits v hi va vb
  have eu' : hits (y k r) u = min r 2 := by
    unfold g f at eu
    split_ifs at eu <;> omega
  have ybound (v) : hits (y k r) v ≤ r := by
    by_cases vu : v = u
    · subst v; omega
    by_cases va : v = a
    · subst v; unfold z g at ea; split_ifs at ea <;> omega
    by_cases vb : v = b
    · subst v; unfold z f at eb; split_ifs at eb <;> omega
    rw [ordinary v va vb vu]; omega
  refine ⟨cap,fun e he => ?_,?_⟩
  · obtain ⟨i,hi,li,qi⟩ := default_hit L cl e he
    rw [L.count] at qi
    by_cases r3 : 3 ≤ r
    · exact ⟨i,hi,by rw [tail r3 i li];exact qi⟩
    have qm := cl.pair e he
    by_cases ia : i ∈ ({a,b} : Edge α)
    · obtain ⟨j,ij,ee⟩ := edge_out hc he hi
      have hj : j ∈ e := by rw [ee];simp
      by_cases ja : j ∈ ({a,b} : Edge α)
      · have E : e = {a,b} := eq_of_subset_of_card_le
          (by rw [ee]; exact insert_subset ia (singleton_subset_iff.mpr ja))
          (by rw [hc e he,L.size _ ab])
        refine ⟨a,by rw [E];simp,?_⟩
        by_cases early : late (Fintype.card α) k r
        · simp [z,g,early] at ea
          split_ifs at ea <;> omega
        have := cl.light e (by rw [E]; exact light) early
        simp [z,g,early] at ea
        split_ifs at ea <;> omega
      by_cases lj : 0 < L.alive j
      · simp only [mem_insert,mem_singleton,not_or] at ja
        exact ⟨j,hj,by rw [plain_hits j lj ja.1 ja.2]; have := L.low j lj; omega⟩
      have j0 : L.alive j = 0 := by omega
      have ju : j = u := by
        rw [ee] at he
        simp only [mem_insert,mem_singleton] at ia
        rcases ia with rfl|rfl
        · exact L.no_path _ _ _ _ ab j0 hu he bu
        exact (L.no_path _ _ _ _ ab hu j0 au he).symm
      exact ⟨j,hj,by rw [ju];omega⟩
    simp only [mem_insert,mem_singleton,not_or] at ia
    exact ⟨i,hi,by rwa [plain_hits i li ia.1 ia.2]⟩
  by_cases rp : r ≤ p
  · apply pay_round cl rp ybound
    intro before
    by_cases r3 : 3 ≤ r
    · exact ⟨u,by unfold bill; have := cl.base u; omega⟩
    have pos : 0 < r := by
      by_contra! zr
      simp [late,Nat.eq_zero_of_le_zero zr] at before
    refine ⟨b,?_⟩
    unfold bill
    have := cl.base b
    simp [z,f,before,ne_of_gt pos] at eb
    split_ifs at eb <;> omega
  apply cl.beyond (by omega) _ cap
  intro v
  by_cases vu : v = u
  · subst v; omega
  by_cases hv : 0 < L.alive v
  · rw [tail (by omega) v hv]
    exact (min_le_right _ _).trans (al_max L h.2.1 v)
  have va : v ≠ a := by rintro rfl;omega
  have vb : v ≠ b := by rintro rfl;omega
  rw [ordinary v va vb vu]; omega

lemma near_plan (hc : goodCaps C) (hw : ∑ i, w i = N) (hn : 0 < N)
    (h : closeWeights w C N M p) : solve w C N := by
  obtain ⟨L⟩ := ejr_pair_wave_layers C hc
  by_cases sm : ∃ v, L.alive v = 0 ∧ Fintype.card α * w v ≤ N
  · exact plain L hc hw hn h fun _ _ _ => Or.inl sm
  have big (v : α) (hv : L.alive v = 0) : N < Fintype.card α * w v :=
    lt_of_not_ge fun hh => sm ⟨v,hv,hh⟩
  obtain ⟨e,he,light⟩ := block_light L hw hn big
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (L.size _ he)
  by_cases ac : ∃ u, L.alive u = 0 ∧ 0 < C {a,u}
  · obtain ⟨u,hu,au⟩ := ac
    by_cases tr : 2 ≤ L.R
    · by_cases bc : ∃ v, L.alive v = 0 ∧ 0 < C {b,v}
      · obtain ⟨v,hv,bv⟩ := bc
        have : u = v := L.no_path a b u v he hu hv au bv
        subst v
        exact triangle L hc hw hn h he tr au bv hu light
      exact one_edge L hc hw hn h he tr au hu (big u hu) fun j hj =>
        Nat.eq_zero_of_not_pos fun bj => bc ⟨j,hj,bj⟩
    exact plain L hc hw hn h fun r rr pos => Or.inr ⟨by omega,u,hu⟩
  have aa (j : α) (hj : L.alive j = 0) : C {a,j} = 0 :=
    Nat.eq_zero_of_not_pos fun aj => ac ⟨j,hj,aj⟩
  by_cases bc : ∃ v, L.alive v = 0 ∧ 0 < C {b,v}
  · obtain ⟨v,hv,bv⟩ := bc
    by_cases tr : 2 ≤ L.R
    · rw [pair_comm] at he
      exact one_edge L hc hw hn h he tr bv hv (big v hv) aa
    exact plain L hc hw hn h fun r rr pos => Or.inr ⟨by omega,v,hv⟩
  apply delay_edge L hc hw hn h he light
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact aa j hj
  exact Nat.eq_zero_of_not_pos fun bj => bc ⟨j,hj,bj⟩

end EJRWave

theorem ejr_ranking_near_equal_pairs {n m M p : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n)
    (two : ∀ c : Fin m, ((Finset.univ.filter fun i => c ∈ A i).image A).card ≤ 2)
    (h : EJRWave.closeWeights (EJRWave.counts A) (EJRWave.caps A) n M p) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  obtain ⟨hc,hw,bridge⟩ := ejr_pair_wave_bridge A hn two
  exact ejr_shared_suffices A hn (bridge (EJRWave.near_plan hc hw hn h))
