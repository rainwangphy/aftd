import AFTD.Prelude

/-!
# op_3013_probe_barrier_count

Topic: automata   Node: 17fb24641bb5

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. IN-3219, unordered.md, experiments 87060, 87064 and 87092. Incidence bound for the two-visit tests of op_3013_linear_fractional_width.

Consider a finite set D of launch and jump pairs. A pair (a,d) has support to h if at every a+j for 0≤j≤h there is a jump between d−1 and d+j+1. Retain S⊆D with support to L and at most Ut pairs of D within horizontal distance t and vertical distance L of each retained pair for 1≤t≤L. Count excesses e at scales B with an inner radius r, 1≤r, 2048(U+1)r≤B, 16B≤L, and 10B below every later inner radius. Require at most B/256 jumps in [e−4r,e]. Count a loss if some retained (c,f) with e−r≤f≤e has at least B/8 different pulse positions p each admitting an a in [c−2r,c+4B] with a≤p≤a+3B, such that at every a+j for 0≤j≤h some jump from p lands in [a+e−1,a+e+j]. For any finite excess set the total number of losses is at most 320 times the number of scales times the number of unretained pairs supported to h, plus 320U|S|.
-/

namespace GateWidth.Barrier
open Finset
open scoped Classical

abbrev Probes := Finset (ℕ × ℕ)

/-- When the upstream pulse is p, every target from a+e through a+e+h
can be reached by a jump arriving strictly after the pulse at a+e−2. -/
def blocked (D : Probes) (h e a p : ℕ) : Prop :=
  ∀ j ≤ h, ∃ d, (a+j,d) ∈ D ∧ a+e ≤ p+d+1 ∧ p+d ≤ a+e+j

def support (D : Probes) (h : ℕ) (z : ℕ × ℕ) : Prop :=
  ∀ j ≤ h, ∃ d, (z.1+j,d) ∈ D ∧ z.2 ≤ d+1 ∧ d ≤ z.2+j+1

noncomputable def exposed (D S : Probes) (h : ℕ) : Probes :=
  D.filter (fun z => support D h z ∧ z ∉ S)

noncomputable def crossing (D S : Probes) (B r : ℕ) : Probes :=
  S.filter fun z => ∃ d, (z.1,d) ∈ D ∧ z.2+r ≤ d ∧ d ≤ z.2+10*B

noncomputable def near (D : Probes) (e t : ℕ) : Probes :=
  D.filter (fun z => z.2 ≤ e ∧ e ≤ z.2+t)

def heavy (D S : Probes) (h e B r : ℕ) : Prop :=
  ∃ z ∈ S, z.2 ≤ e ∧ e ≤ z.2+r ∧
  ∃ T : Finset ℕ, B ≤ 8*T.card ∧
  ∀ p ∈ T, ∃ a, z.1 ≤ a+2*r ∧ a ≤ z.1+4*B ∧ a ≤ p ∧ p ≤ a+3*B ∧ blocked D h e a p

def thin (D S : Probes) (L U : ℕ) : Prop :=
  ∀ z ∈ S, ∀ t : ℕ, 1 ≤ t → t ≤ L →
    (D.filter (fun y => y.1 ≤ z.1+t ∧ z.1 ≤ y.1+t ∧
      y.2 ≤ z.2+L ∧ z.2 ≤ y.2+L)).card ≤ U*t

end GateWidth.Barrier

namespace GateWidth.Barrier
open Finset
open scoped Classical

noncomputable def localSet (D : Probes) (z : ℕ × ℕ) (h e B r : ℕ) : Probes :=
  (near D e (4*B)).filter (fun y =>
    support D h y ∧ z.1 ≤ y.1+2*r ∧ y.1 ≤ z.1+4*B)

lemma sites {D : Probes} {h e B r : ℕ} {z : ℕ × ℕ} {T : Finset ℕ}
    (sitesT : ∀ p ∈ T, ∃ a, z.1 ≤ a+2*r ∧ a ≤ z.1+4*B ∧ a ≤ p ∧
      p ≤ a+3*B ∧ blocked D h e a p) (bp : 1 ≤ B) :
    T.card ≤ 2*(localSet D z h e B r).card := by
  let S := localSet D z h e B r
  let f : ℕ × ℕ → ℕ := fun y => y.1+e-y.2
  let g : ℕ × ℕ → ℕ := fun y => y.1+e-y.2-1
  have sub : T ⊆ S.image f ∪ S.image g := by
    intro p hp
    obtain ⟨a, za, az, ap, pa, block⟩ := sitesT p hp
    obtain ⟨d, hd, lo, hi⟩ := block 0 (Nat.zero_le h)
    have sup : support D h (a,d) := by
      intro j hj
      obtain ⟨d', hd', lo', hi'⟩ := block j hj
      change ∃ k, (a+j,k) ∈ D ∧ d ≤ k+1 ∧ k ≤ d+j+1
      exact ⟨d', hd', by omega, by omega⟩
    have close : (a,d) ∈ near D e (4*B) := by
      apply mem_filter.mpr
      change (a,d) ∈ D ∧ d ≤ e ∧ e ≤ d+4*B
      exact ⟨hd, by omega, by omega⟩
    have hs : (a,d) ∈ S := mem_filter.mpr ⟨close, sup, za, az⟩
    apply mem_union.mpr
    by_cases eq : p+d = a+e
    · left
      exact mem_image.mpr ⟨(a,d), hs, show a+e-d = p by omega⟩
    · right
      exact mem_image.mpr ⟨(a,d), hs, show a+e-d-1 = p by omega⟩
  calc
    T.card ≤ (S.image f ∪ S.image g).card := card_le_card sub
    _ ≤ (S.image f).card + (S.image g).card := card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add card_image_le card_image_le
    _ = 2*S.card := (two_mul S.card).symm

end GateWidth.Barrier

namespace GateWidth.Barrier
open Finset
open scoped Classical

lemma localCost {D S : Probes} {L U h e B r : ℕ} (sub : S ⊆ D)
    (full : ∀ z ∈ S, support D L z) (sparse : thin D S L U)
    (bl : 16*B ≤ L) (br : 1 ≤ r) (small : 2048*(U+1)*r ≤ B)
    (few : 256*(near D e (4*r)).card ≤ B) (big : heavy D S h e B r) :
    B ≤ 64*((near (exposed D S h) e (4*B)).card +
      (near (crossing D S B r) e (4*B)).card) := by
  obtain ⟨z,hz,ze,ez,T,bt,sitesT⟩ := big
  rw [Nat.mul_assoc,Nat.add_mul,one_mul] at small
  have bp : 1 ≤ B := by omega
  have tc := sites (z:=z) (r:=r) (B:=B) sitesT bp
  let A := near (exposed D S h) e (4*B)
  let C := near (crossing D S B r) e (4*B)
  let N := near D e (4*r)
  let H := D.filter fun y => y.1 ≤ z.1+2*r ∧ z.1 ≤ y.1+2*r ∧
    y.2 ≤ z.2+L ∧ z.2 ≤ y.2+L
  have strip : H.card ≤ U*(2*r) := sparse z hz (2*r) (by omega) (by omega)
  rw [show U*(2*r) = 2*(U*r) by ring] at strip
  have cover : localSet D z h e B r ⊆ (A ∪ C) ∪ (N ∪ H) := by
    intro y hy
    obtain ⟨hne,hs,zy,yz⟩ := mem_filter.mp hy
    obtain ⟨hd,ye,ey⟩ := mem_filter.mp hne
    simp only [mem_union]
    by_cases sy : y ∈ S
    · by_cases close : e ≤ y.2+4*r
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨sub sy,ye,close⟩))
      by_cases side : y.1 ≤ z.1+2*r
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨hd,side,zy,by omega,by omega⟩))
      have eq : z.1+(y.1-z.1) = y.1 := by omega
      obtain ⟨d,mem,lo,hi⟩ := full z hz (y.1-z.1) (by omega)
      rw [eq] at mem
      have cross : y ∈ crossing D S B r :=
        mem_filter.mpr ⟨sy,d,mem,by omega,by omega⟩
      exact Or.inl (Or.inr (mem_filter.mpr ⟨cross,ye,ey⟩))
    have out : y ∈ exposed D S h := mem_filter.mpr ⟨hd,hs,sy⟩
    exact Or.inl (Or.inl (mem_filter.mpr ⟨out,ye,ey⟩))
  have cost := (card_le_card cover).trans ((card_union_le (A ∪ C) (N ∪ H)).trans
    (Nat.add_le_add (card_union_le A C) (card_union_le N H)))
  change 256*N.card ≤ B at few
  change B ≤ 64*(A.card+C.card)
  omega

end GateWidth.Barrier

namespace GateWidth.Barrier
open Finset
open scoped Classical

lemma crossings {D S : Probes} {L U : ℕ} {I : Finset ℕ} {r : ℕ → ℕ}
    (sparse : thin D S L U) (bl : ∀ B ∈ I, 16*B ≤ L) (lp : 1 ≤ L)
    (sep : ∀ B ∈ I, ∀ C ∈ I, B < C → 10*B < r C) :
    (∑ B ∈ I, (crossing D S B (r B)).card) ≤ U*S.card := by
  have incident (z : ℕ × ℕ) (hz : z ∈ S) :
      (I.filter (fun B => z ∈ crossing D S B (r B))).card ≤ U := by
    let T := I.filter (fun B => z ∈ crossing D S B (r B))
    have sub : T ⊆ I := filter_subset _ _
    have witness (B : ℕ) (hB : B ∈ T) :
        ∃ d, (z.1,d) ∈ D ∧ z.2+r B ≤ d ∧ d ≤ z.2+10*B := by
      have hc : z ∈ crossing D S B (r B) := (mem_filter.mp hB).2
      exact (mem_filter.mp hc).2
    choose! d hd using witness
    have bound := sparse z hz 1 le_rfl lp
    rw [Nat.mul_one] at bound
    refine le_trans (card_le_card_of_injOn (fun B => (z.1,d B)) ?_ ?_) bound
    · intro B hB
      obtain ⟨mem,lo,hi⟩ := hd B hB
      have room := bl B (sub hB)
      exact mem_filter.mpr ⟨mem,by dsimp; omega⟩
    · intro B hB C hC eq
      have same : d B = d C := congrArg Prod.snd eq
      obtain ⟨_,b₁,b₂⟩ := hd B hB
      obtain ⟨_,c₁,c₂⟩ := hd C hC
      rcases lt_trichotomy B C with lt|e|gt
      · have := sep B (sub hB) C (sub hC) lt
        omega
      · exact e
      have := sep C (sub hC) B (sub hB) gt
      omega
  calc
    _ = ∑ B ∈ I, ∑ z ∈ S, if z ∈ crossing D S B (r B) then 1 else 0 := by
      refine sum_congr rfl fun B _ => card_eq_sum_ite ?_
      exact filter_subset _ _
    _ = ∑ z ∈ S, ∑ B ∈ I, if z ∈ crossing D S B (r B) then 1 else 0 := sum_comm
    _ ≤ ∑ _z ∈ S, U := by
      refine sum_le_sum fun z hz => ?_
      simpa only [sum_boole, Nat.cast_id] using incident z hz
    _ = U*S.card := by simp [Nat.mul_comm]

end GateWidth.Barrier

namespace GateWidth.Barrier
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

lemma nearTotal (D : Probes) (T : Finset ℕ) (B : ℕ) (bp : 1 ≤ B) :
    (∑ e ∈ T, (near D e (4*B)).card) ≤ 5*B*D.card := by
  have bound (z : ℕ × ℕ) :
      (T.filter (fun e => z.2 ≤ e ∧ e ≤ z.2+4*B)).card ≤ 5*B := by
    have sub : T.filter (fun e => z.2 ≤ e ∧ e ≤ z.2+4*B) ⊆ Icc z.2 (z.2+4*B) := by
      intro e he
      exact mem_Icc.mpr (mem_filter.mp he).2
    apply (card_le_card sub).trans
    rw [Nat.card_Icc]
    omega
  calc
    _ = ∑ e ∈ T, ∑ z ∈ D, if z.2 ≤ e ∧ e ≤ z.2+4*B then (1 : ℕ) else 0 := by
      simp only [near, sum_boole, Nat.cast_id]
    _ = ∑ z ∈ D, ∑ e ∈ T, if z.2 ≤ e ∧ e ≤ z.2+4*B then (1 : ℕ) else 0 := sum_comm
    _ ≤ ∑ _z ∈ D, 5*B := by
      apply sum_le_sum
      intro z _
      simpa only [sum_boole, Nat.cast_id] using bound z
    _ = 5*B*D.card := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

noncomputable def loss (D S : Probes) (X : Finset ℕ) (h B r : ℕ) : Finset ℕ :=
  X.filter (fun e => 256*(near D e (4*r)).card ≤ B ∧ heavy D S h e B r)

lemma oneScale {D S : Probes} {L U h B r : ℕ} (X : Finset ℕ)
    (sub : S ⊆ D) (full : ∀ z ∈ S, support D L z) (sparse : thin D S L U)
    (bl : 16*B ≤ L) (br : 1 ≤ r) (small : 2048*(U+1)*r ≤ B) :
    (loss D S X h B r).card ≤ 320*((exposed D S h).card + (crossing D S B r).card) := by
  let T := loss D S X h B r
  have bp : 1 ≤ B := by
    exact (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2048) (Nat.succ_pos U)) br).trans_le small
  have term (e : ℕ) (he : e ∈ T) : B ≤ 64*((near (exposed D S h) e (4*B)).card +
      (near (crossing D S B r) e (4*B)).card) := by
    obtain ⟨few,big⟩ := (mem_filter.mp he).2
    exact localCost sub full sparse bl br small few big
  have k := sum_le_sum (s:=T) term
  rw [sum_const,smul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib] at k
  change T.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ bp
  refine k.trans ?_
  have q := Nat.add_le_add (nearTotal (exposed D S h) T B bp)
    (nearTotal (crossing D S B r) T B bp)
  refine (Nat.mul_le_mul_left 64 q).trans ?_
  exact le_of_eq (by ring)

end GateWidth.Barrier

open GateWidth.Barrier Finset in
theorem op_3013_probe_barrier_count (D S : Probes) (X I : Finset ℕ)
    (r : ℕ → ℕ) (L U h : ℕ) (sub : S ⊆ D)
    (full : ∀ z ∈ S, support D L z) (sparse : thin D S L U)
    (lp : 1 ≤ L) (bl : ∀ B ∈ I, 16*B ≤ L)
    (br : ∀ B ∈ I, 1 ≤ r B) (small : ∀ B ∈ I, 2048*(U+1)*r B ≤ B)
    (sep : ∀ B ∈ I, ∀ C ∈ I, B < C → 10*B < r C) :
    (∑ B ∈ I, (loss D S X h B (r B)).card) ≤
      320*(I.card*(exposed D S h).card + U*S.card) := by
  have k := sum_le_sum (s:=I) (fun B hB =>
    oneScale (h:=h) X sub full sparse (bl B hB) (br B hB) (small B hB))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,sum_const,smul_eq_mul] at k
  exact k.trans (Nat.mul_le_mul_left 320
    (Nat.add_le_add le_rfl (crossings sparse bl lp sep)))
