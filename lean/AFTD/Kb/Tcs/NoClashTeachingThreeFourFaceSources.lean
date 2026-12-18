import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.NoClashTeachingOmittedCodeBound
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Wt

/-!
# no_clash_teaching_three_four_face_sources

Topic: learning   Node: 1bf07fc0546d

Provenance: original. Related work: OP-3946, related to arXiv:2205.02792 Open Problem 3 and arXiv:2612.23478 Lemma 39. Necessary condition at critical density for ordinary no-clash teaching.

Let X be a finite type of size n=2p+1 for a positive natural number p. Let H be a set of functions X to Bool satisfying n times 2^n at most (n+1) times H.ncard. Let T assign a finite set of coordinates to every word. For every w in H suppose T(w) has size at most p, and for any two distinct members of H suppose they differ at a coordinate in the union of their assigned sets. Let S be a finite subset of X and v any word. Suppose either S has size three and every word agreeing with v outside S belongs to H, or S has size four and both v and a word differing from v at exactly the coordinates of S are outside H. Then there is exactly one word w in H agreeing with v outside S for which T(w) is disjoint from S.
-/

open Finset StablePuncture
namespace NCTriple
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]
abbrev Flag (X : Type*) := Word X × Finset X

def opp (S : Finset X) (w : Word X) : Word X :=
  fun i => if i ∈ S then !(w i) else w i

@[simp] lemma opp_opp (S : Finset X) (w : Word X) : opp S (opp S w) = w := by
  funext i
  by_cases h : i ∈ S <;> simp [opp,h]

lemma opp_inj (w : Word X) : Function.Injective (fun S => opp S w) := by
  intro S T h
  ext i
  have hh := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [opp]

def On (w v : Word X) (S : Finset X) := ∀ i, i ∉ S → w i = v i

lemma on_opp (S : Finset X) (w : Word X) : On (opp S w) w S := by
  intro i hi
  simp [opp,hi]

lemma On.sym {w v : Word X} {S : Finset X} (h : On w v S) : On v w S :=
  fun i hi => (h i hi).symm

lemma On.trans {w v u : Word X} {S : Finset X} (h : On w v S) (g : On v u S) : On w u S :=
  fun i hi => (h i hi).trans (g i hi)

lemma On.mono {w v : Word X} {S R : Finset X} (h : On w v S) (hsub : S ⊆ R) : On w v R :=
  fun i hi => h i (fun k => hi (hsub k))

def A (H : Set (Word X)) (T : Word X → Finset X) (w : Word X) : Finset X :=
  if w ∈ H then univ.filter (fun i => i ∉ T w ∧ StablePuncture.flip i w ∈ H) else univ

def flags (k : ℕ) (F : Word X → Finset X) : Finset (Flag X) :=
  univ.biUnion fun w => (powersetCard k (F w)).image (Prod.mk w)

lemma mem_flags {k : ℕ} {F : Word X → Finset X} {w : Word X} {S : Finset X} :
    (w,S) ∈ flags k F ↔ S ⊆ F w ∧ S.card = k := by
  simp [flags,mem_powersetCard]

lemma size_flags (k : ℕ) (F : Word X → Finset X) :
    (flags k F).card = ∑ w, (F w).card.choose k := by
  unfold flags
  rw [card_biUnion]
  · refine sum_congr rfl fun w _ => ?_
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),card_powersetCard]
  · intro w _ v _ h
    simp only [Function.onFun,disjoint_left]
    intro a ha hb
    obtain ⟨_,_,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,he⟩ := mem_image.mp hb
    exact h (Prod.mk.inj he).1.symm

def allFlags (k : ℕ) : Finset (Flag X) := flags k (fun _ => univ)
def holes (H : Set (Word X)) (k : ℕ) : Finset (Flag X) :=
  (allFlags k).filter (fun z => z.1 ∉ H)
def pairs (H : Set (Word X)) (k : ℕ) : Finset (Flag X) :=
  (holes H k).filter (fun z => opp z.2 z.1 ∉ H)
def packet (H : Set (Word X)) (T : Word X → Finset X) := flags 3 (A H T)
def doubles (H : Set (Word X)) (T : Word X → Finset X) :=
  (packet H T).filter (fun z => z.1 ∈ H ∧ opp z.2 z.1 ∉ H)
@[simp] lemma mem_allFlags {w : Word X} {S : Finset X} {k : ℕ} :
    (w,S) ∈ allFlags k ↔ S.card = k := by simp [allFlags,mem_flags]
@[simp] lemma mem_holes {H : Set (Word X)} {w : Word X} {S : Finset X} {k : ℕ} :
    (w,S) ∈ holes H k ↔ S.card = k ∧ w ∉ H := by simp [holes]
@[simp] lemma mem_pairs {H : Set (Word X)} {w : Word X} {S : Finset X} {k : ℕ} :
    (w,S) ∈ pairs H k ↔ (S.card = k ∧ w ∉ H) ∧ opp S w ∉ H := by simp [pairs]


variable {H : Set (Word X)} {T : Word X → Finset X}
structure GoodMap (H : Set (Word X)) (T : Word X → Finset X) : Prop where
  perf : ∀ w, ∃! c, c ∉ H ∧ hammingDist c w ≤ 1
  nc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x
  uniqueEdge : ∀ w i, (w ∈ H ∧ i ∉ T w) ↔ ¬ (StablePuncture.flip i w ∈ H ∧ i ∉ T (StablePuncture.flip i w))
  edge : ∀ w i, StablePuncture.flip i w ∉ H → w ∈ H ∧ i ∉ T w

lemma nearFlip (w : Word X) (i : X) : hammingDist (StablePuncture.flip i w) w ≤ 1 := by
  rw [hammingDist_comm]; exact TeachingCode.neighbor w i

lemma GoodMap.uniq (G : GoodMap H T) (w : Word X) {i j : X}
    (hi : StablePuncture.flip i w ∉ H) (hj : StablePuncture.flip j w ∉ H) : i = j := by
  have e := (G.perf w).unique ⟨hi,nearFlip _ _⟩ ⟨hj,nearFlip _ _⟩
  by_contra h
  have v := congrFun e i
  rw [same,other h] at v
  cases he : w i <;> simp [he] at v

lemma GoodMap.neighbor (G : GoodMap H T) (w : Word X) (hw : w ∈ H) :
    ∃ i, StablePuncture.flip i w ∉ H := by
  obtain ⟨c,⟨hc,hd⟩,_⟩ := G.perf w
  have ne : c ≠ w := by rintro rfl; contradiction
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have e : StablePuncture.flip i w = c := by
    funext j
    by_cases h : j=i
    · subst j; rw [same]; revert hi; cases w i <;> cases c i <;> decide
    rw [other h]
    by_contra hf
    change (univ.filter (fun t => c t ≠ w t)).card ≤ 1 at hd
    exact h (card_le_one.mp hd j (by simp [Ne.symm hf]) i (by simp [hi]))
  exact ⟨i,by rwa [e]⟩

lemma sizeA (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (w : Word X) (hw : w ∈ H) (ht : (T w).card ≤ p) : p ≤ (A H T w).card := by
  obtain ⟨i,hi⟩ := G.neighbor w hw
  have sub : (univ \ insert i (T w)) ⊆ A H T w := by
    intro j hj
    simp only [mem_sdiff,mem_insert,not_or] at hj
    rw [A,if_pos hw]
    exact mem_filter.mpr ⟨mem_univ _,hj.2.2,by
      by_contra h
      exact hj.2.1 (G.uniq _ h hi)⟩
  have h := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at h
  have := card_insert_le i (T w)
  omega

lemma coord {w : Word X} {S : Finset X} (h : (w,S) ∈ packet H T) (hw : w ∈ H)
    {i : X} (hi : i ∈ S) : i ∉ T w ∧ StablePuncture.flip i w ∈ H := by
  have hh := (mem_flags.mp h).1 hi
  rw [A,if_pos hw] at hh
  exact (mem_filter.mp hh).2


lemma GoodMap.tournament (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p)
    {c : Word X} (hc : c ∉ H) (i j : X) (hij : i ≠ j) :
    j ∉ T (StablePuncture.flip i c) ∨ i ∉ T (StablePuncture.flip j c) := by
  let f := fun a => StablePuncture.flip a c
  have h (a : X) : f a ∈ H ∧ a ∉ T (f a) :=
    G.edge (f a) a (by simpa [f] using hc)
  let M := fun a b => if b ∈ T (f a) then 1 else (0:ℕ)
  have low (a b : X) : (if a=b then 0 else 1) ≤ M a b + M b a := by
    by_cases he : a=b
    · simp [he]
    have hne : f a ≠ f b := by
      intro eq
      have hh := congrFun eq a
      dsimp [f] at hh
      rw [same,other he] at hh
      cases hca : c a <;> simp [hca] at hh
    obtain ⟨x,hx,hd⟩ := G.nc _ (h a).1 _ (h b).1 hne
    rw [if_neg he]
    by_cases ha : x=a
    · subst x; rw [show M b a = 1 from if_pos (hx.resolve_left (h a).2)]; omega
    by_cases hb : x=b
    · subst x; rw [show M a b = 1 from if_pos (hx.resolve_right (h b).2)]; omega
    exact False.elim (hd ((other ha c).trans (other hb c).symm))
  have top : (∑ a, ∑ b, M a b) ≤ Fintype.card X * p := by
    have u : ∀ a ∈ (univ : Finset X), (∑ b, M a b) ≤ p := by
      intro a _
      unfold M
      rw [← sum_filter]
      simpa using ht _ (h a).1
    simpa using sum_le_card_nsmul univ _ _ u
  have diag (a : X) : (∑ b : X, if a=b then 0 else (1:ℕ)) = 2*p := by
    have he := sum_erase_add (univ : Finset X) (fun b => if a=b then 0 else (1:ℕ)) (mem_univ a)
    rw [← he,if_pos rfl,add_zero]
    rw [sum_const_nat (m:=1) (fun b hb => if_neg (mem_erase.mp hb).1.symm),card_erase_of_mem (mem_univ _),card_univ]
    omega
  have eq : (∑ a, ∑ b : X, if a=b then 0 else (1:ℕ)) = ∑ a, ∑ b, (M a b + M b a) := by
    apply le_antisymm (sum_le_sum fun a _ => sum_le_sum fun b _ => low a b)
    rw [sum_const_nat (fun a _ => diag a),card_univ]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun a b => M b a)]
    nlinarith
  have r := (sum_eq_sum_iff_of_le (fun a _ => sum_le_sum (s:=univ) (fun b _ => low a b))).mp eq i (mem_univ i)
  have e := (sum_eq_sum_iff_of_le (fun b _ => low i b)).mp r j (mem_univ j)
  by_contra! bad
  simp [M,f,hij,bad.1,bad.2] at e

lemma short (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p)
    {w v : Word X} {S : Finset X}
    (a : (w,S) ∈ packet H T) (hv : v ∉ H)
    (h : On w v S) (hne : w ≠ v) (lt : hammingDist w v ≤ 2) : False := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have his : i ∈ S := by by_contra hh; exact hi (h i hh)
  let L := univ.filter (fun t => w t ≠ v t)
  have hiL : i ∈ L := mem_filter.mpr ⟨mem_univ _,hi⟩
  have Hcard : (L.erase i).card ≤ 1 := by
    change L.card ≤ 2 at lt
    rw [card_erase_of_mem hiL]; omega
  have hdist : hammingDist v (StablePuncture.flip i w) ≤ 1 := by
    refine (card_le_card ?_).trans Hcard
    intro t ht'
    have u := (mem_filter.mp ht').2
    by_cases he : t=i
    · subst t; rw [same] at u; exfalso; apply u; revert hi; cases w i <;> cases v i <;> simp
    rw [other he] at u
    exact mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,Ne.symm u⟩⟩
  have hw : w ∈ H := by
    by_contra hh
    exact hne ((G.perf _).unique ⟨hh,by rw [hammingDist_comm];exact nearFlip _ _⟩ ⟨hv,hdist⟩)
  have h1 := coord a hw his
  obtain ⟨k,hk⟩ := G.neighbor _ h1.2
  have e := (G.perf _).unique ⟨hk,nearFlip _ _⟩ ⟨hv,hdist⟩
  have hki : k ≠ i := by
    rintro rfl; rw [twice] at e; contradiction
  have hks : k ∈ S := by
    have he := congrFun e k
    rw [same,other hki] at he
    by_contra hh
    rw [← h k hh] at he
    cases hkw : w k <;> simp [hkw] at he
  have e1 : StablePuncture.flip k v = StablePuncture.flip i w := by rw [← e,twice]
  have e2 : StablePuncture.flip i v = StablePuncture.flip k w := by rw [← e,commute,twice]
  have hh := G.tournament p hn ht hv k i hki
  rw [e1,e2] at hh
  have h2 := coord a hw hks
  rcases hh with h' | h'
  · exact (G.uniqueEdge w i).mp ⟨hw,h1.1⟩ ⟨h1.2,h'⟩
  · exact (G.uniqueEdge w k).mp ⟨hw,h2.1⟩ ⟨h2.2,h'⟩

lemma opposite (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p)
    {w v : Word X} {S : Finset X}
    (a : (w,S) ∈ packet H T) (b : (v,S) ∈ packet H T)
    (h : On w v S) (hne : w ≠ v) : opp S w = v := by
  let L := univ.filter (fun i => w i ≠ v i)
  have sub : L ⊆ S := by
    intro i hi
    by_contra hi'
    exact (mem_filter.mp hi).2 (h i hi')
  suffices eq : L = S by
    funext i
    by_cases hi : i ∈ S
    · have hd := (mem_filter.mp (show i ∈ L by rwa [eq])).2
      simp only [opp,if_pos hi]
      revert hd; cases w i <;> cases v i <;> decide
    simp [opp,hi,h i hi]
  by_contra hne'
  have lt := card_lt_card (show L ⊂ S from ⟨sub,fun hs => hne' (Subset.antisymm sub hs)⟩)
  rw [(mem_flags.mp a).2] at lt
  have hd : hammingDist w v ≤ 2 := Nat.le_of_lt_succ lt
  by_cases hw : w ∈ H
  · by_cases hv : v ∈ H
    · obtain ⟨i,hi,hv'⟩ := G.nc _ hw _ hv hne
      have hs := sub (mem_filter.mpr ⟨mem_univ _,hv'⟩)
      exact hi.elim (coord a hw hs).1 (coord b hv hs).1
    exact short G p hn ht a hv h hne hd
  exact short G p hn ht b hw h.sym hne.symm (by rwa [hammingDist_comm])


def cloud (z : Flag X) : Finset (Flag X) :=
  z.2.powerset.image (fun U => (opp U z.1,z.2))

lemma mem_cloud {v w : Word X} {S R : Finset X} :
    (v,R) ∈ cloud (w,S) ↔ R = S ∧ On v w S := by
  unfold cloud
  constructor
  · intro h
    obtain ⟨U,hu,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl, (on_opp _ _).mono (mem_powerset.mp hu)⟩
  · rintro ⟨rfl,h⟩
    refine mem_image.mpr ⟨univ.filter (fun i => v i ≠ w i),mem_powerset.mpr ?_,?_⟩
    · intro i hi; by_contra hh; exact (mem_filter.mp hi).2 (h i hh)
    · refine Prod.ext ?_ rfl
      funext i
      simp only [opp,mem_filter,mem_univ,true_and]
      cases v i <;> cases w i <;> decide

lemma cloud_card (z : Flag X) : (cloud z).card = 2^z.2.card := by
  unfold cloud
  rw [card_image_of_injective _ (fun _ _ h => opp_inj _ (Prod.mk.inj h).1),card_powerset]

def rev (z : Flag X) : Flag X := (opp z.2 z.1,z.2)
@[simp] lemma rev_rev (z : Flag X) : rev (rev z) = z := by simp [rev]

lemma weighted_cover (P : Finset (Flag X)) (hp : P ⊆ allFlags 3)
    (single : ∀ z ∈ P, ∀ y ∈ P, ∀ u ∈ cloud z, u ∈ cloud y → z ≠ y → rev z = y) :
    8*P.card ≤ (allFlags (X:=X) 3).card + 4*(P.filter fun z => rev z ∈ P).card ∧
    (8*P.card = (allFlags (X:=X) 3).card + 4*(P.filter fun z => rev z ∈ P).card →
     ∀ u ∈ allFlags (X:=X) 3, ∃ z ∈ P, u ∈ cloud z) := by
  let J : Finset (Flag X) := allFlags 3
  let wt := fun z => if rev z ∈ P then 1 else (2:ℕ)
  let f := fun u z => if u ∈ cloud z then wt z else 0
  have row (u : Flag X) : ∑ z ∈ P, f u z ≤ 2 := by
    let K := P.filter (fun z => u ∈ cloud z)
    change (∑ z ∈ P, if u ∈ cloud z then wt z else 0) ≤ 2
    rw [← sum_filter]
    change (∑ z ∈ K, wt z) ≤ 2
    by_cases ne : K.Nonempty
    · obtain ⟨z,hz⟩ := ne
      obtain ⟨hzP,hzu⟩ := mem_filter.mp hz
      have hs (y) (hy : y ∈ K) : y=z ∨ y=rev z := by
        by_cases e : z=y
        · exact Or.inl e.symm
        obtain ⟨hyP,hyu⟩ := mem_filter.mp hy
        exact Or.inr (single z hzP y hyP u hzu hyu e).symm
      by_cases h : rev z ∈ P
      · have sub : K ⊆ {z,rev z} := fun y hy => by simpa using hs y hy
        have card := (card_le_card sub).trans card_le_two
        rw [sum_const_nat (m:=1) (fun y hy => by
          rcases hs y hy with rfl | rfl <;> simp [wt,h,hzP])]
        omega
      · have eq : K = {z} := by
          ext y
          rw [mem_singleton]
          exact ⟨fun hy => (hs y hy).resolve_right (fun he => h (he ▸ (mem_filter.mp hy).1)),fun he => he.symm ▸ hz⟩
        simp [eq,wt,h]
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have col (z) (hz : z ∈ P) :
      (∑ u ∈ J, f u z) + (if rev z ∈ P then 8 else 0) = 16 := by
    have sub : cloud z ⊆ J := by
      obtain ⟨w,S⟩ := z
      rintro ⟨v,R⟩ hu
      exact mem_allFlags.mpr ((mem_cloud.mp hu).1 ▸ mem_allFlags.mp (hp hz))
    have hh : J.filter (fun u => u ∈ cloud z) = cloud z := by
      ext u
      exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
    have h3 : z.2.card = 3 := by obtain ⟨w,S⟩ := z; exact mem_allFlags.mp (hp hz)
    unfold f
    rw [← sum_filter,hh,sum_const,smul_eq_mul,cloud_card,h3]
    unfold wt
    split <;> decide
  have tot := sum_congr (s₁:=P) rfl col
  rw [sum_add_distrib, sum_comm, ← sum_filter, sum_const, sum_const, smul_eq_mul,smul_eq_mul] at tot
  have le (u) (_ : u ∈ J) := row u
  have hle := sum_le_sum le
  rw [sum_const,smul_eq_mul] at hle
  change 8*P.card ≤ J.card + _ ∧ (8*P.card = J.card + _ → _)
  refine ⟨by omega,fun he u hu => ?_⟩
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [sum_const,smul_eq_mul]; omega) u hu
  by_contra! h
  have h0 : ∑ z ∈ P, f u z = 0 := sum_eq_zero fun z hz => if_neg (h z hz)
  omega

lemma packet_cover (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p) :
    8*(packet H T).card ≤ (allFlags (X:=X) 3).card +
      4*((pairs H 3).card + 2*(doubles H T).card) ∧
    (8*(packet H T).card = (allFlags (X:=X) 3).card + 4*((pairs H 3).card + 2*(doubles H T).card) →
      ∀ u ∈ allFlags (X:=X) 3, ∃ z ∈ packet H T, u ∈ cloud z) := by
  have sub : packet H T ⊆ allFlags 3 := by
    rintro ⟨w,S⟩ a
    exact mem_allFlags.mpr (mem_flags.mp a).2
  have h := weighted_cover _ sub (by
    rintro ⟨w,S⟩ a ⟨v,R⟩ b ⟨x,U⟩ e f ne
    obtain ⟨rfl,hx⟩ := mem_cloud.mp e
    obtain ⟨rfl,hy⟩ := mem_cloud.mp f
    exact Prod.ext (opposite G p hn ht a b (hx.sym.trans hy) (fun e => ne (Prod.ext e rfl))) rfl)
  let K := (packet H T).filter (fun z => rev z ∈ packet H T)
  have hole {w : Word X} {S : Finset X} (hw : w ∉ H) (hs : S.card = 3) : (w,S) ∈ packet H T :=
    mem_flags.mpr ⟨by simp [A,hw],hs⟩
  have solo {w : Word X} {S : Finset X} (a : (w,S) ∈ packet H T)
      (b : (opp S w,S) ∈ packet H T) (hw : w ∈ H) : opp S w ∉ H := by
    intro he
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [(mem_flags.mp a).2]; decide)
    have ne : opp S w ≠ w := by
      intro e
      have h' := congrFun e i
      simp [opp,hi] at h'
    obtain ⟨j,hj,hd⟩ := G.nc _ he _ hw ne
    have hs : j ∈ S := by by_contra hh; exact hd (on_opp _ _ j hh)
    exact hj.elim (coord b he hs).1 (coord a hw hs).1
  have eq : K = pairs H 3 ∪ doubles H T ∪ (doubles H T).image rev := by
    ext z
    obtain ⟨w,S⟩ := z
    rw [mem_union,mem_union]
    constructor
    · intro hh
      obtain ⟨a,b⟩ := mem_filter.mp hh
      change (opp S w,S) ∈ packet H T at b
      by_cases hw : w ∈ H
      · exact .inl (.inr (mem_filter.mpr ⟨a,hw,solo a b hw⟩))
      by_cases hv : opp S w ∈ H
      · exact .inr (mem_image.mpr ⟨(opp S w,S),mem_filter.mpr ⟨b,hv,by simpa using hw⟩,by simp [rev]⟩)
      exact .inl (.inl (mem_pairs.mpr ⟨⟨(mem_flags.mp a).2,hw⟩,hv⟩))
    · rintro ((a|b)|c)
      · obtain ⟨⟨hs,hw⟩,hv⟩ := mem_pairs.mp a
        exact mem_filter.mpr ⟨hole hw hs,hole hv hs⟩
      · obtain ⟨a,_,hv⟩ := mem_filter.mp b
        exact mem_filter.mpr ⟨a,hole hv (mem_flags.mp a).2⟩
      · obtain ⟨⟨v,R⟩,hv,e⟩ := mem_image.mp c
        obtain ⟨a,_,ho⟩ := mem_filter.mp hv
        rw [← e]
        exact mem_filter.mpr ⟨hole ho (mem_flags.mp a).2,by rw [rev_rev];exact a⟩
  have h1 : Disjoint (pairs H 3) (doubles H T) := by
    rw [disjoint_left]
    rintro ⟨w,S⟩ a b
    exact (mem_pairs.mp a).1.2 (mem_filter.mp b).2.1
  have h2 : Disjoint (pairs H 3 ∪ doubles H T) ((doubles H T).image rev) := by
    rw [disjoint_left]
    intro z a b
    obtain ⟨⟨v,R⟩,hv,rfl⟩ := mem_image.mp b
    obtain ⟨_,hh,ho⟩ := mem_filter.mp hv
    rcases mem_union.mp a with e | e
    · exact (mem_pairs.mp e).2 (by simpa using hh)
    exact ho (mem_filter.mp e).2.1
  have hsize : K.card = (pairs H 3).card+2*(doubles H T).card := by
    rw [eq,card_union_of_disjoint h2,card_union_of_disjoint h1,card_image_of_injective _ (Function.LeftInverse.injective rev_rev)]
    omega
  rw [← hsize]
  exact h


def shadow (z : Flag X) : Finset (Flag X) :=
  z.2.image (fun i => (z.1,z.2.erase i))

lemma shadow_card (z : Flag X) : (shadow z).card = z.2.card := by
  apply card_image_iff.mpr
  intro i hi j hj he
  have eq : z.2.erase i = z.2.erase j := (Prod.mk.inj he).2
  by_contra ne
  have h := mem_erase.mpr ⟨ne,hi⟩
  rw [← eq] at h
  exact notMem_erase _ _ h

lemma opp_insert {i : X} {S : Finset X} (hi : i ∉ S) (w : Word X) :
    opp (insert i S) w = StablePuncture.flip i (opp S w) := by
  funext j
  by_cases he : j=i
  · subst j; simp [opp,hi]
  simp [opp,he,other he]

lemma shadow_mem {w : Word X} {S : Finset X} {z : Flag X} (h : (w,S) ∈ shadow z) :
    ∃ i, i ∉ S ∧ z = (w,insert i S) := by
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨i,notMem_erase _ _,by rw [insert_erase hi]⟩

lemma shadow_bound (G : GoodMap H T) (k : ℕ) :
    (k+1)*(pairs H (k+1)).card + (pairs H k).card ≤ (holes H k).card := by
  have sub : ((pairs H (k+1)).biUnion shadow) ⊆ holes H k \ pairs H k := by
    rintro ⟨w,S⟩ h
    obtain ⟨z,hz,ha⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,rfl⟩ := shadow_mem ha
    obtain ⟨⟨hs,hw⟩,hv⟩ := mem_pairs.mp hz
    rw [card_insert_of_notMem hi] at hs
    rw [opp_insert hi] at hv
    exact mem_sdiff.mpr ⟨mem_holes.mpr ⟨by omega,hw⟩,fun h' =>
      (mem_pairs.mp h').2 (G.edge _ _ hv).1⟩
  have dis : (↑(pairs H (k+1)) : Set (Flag X)).PairwiseDisjoint shadow := by
    intro a ha b hb hn
    rw [Function.onFun,disjoint_left]
    rintro ⟨w,S⟩ e f
    obtain ⟨i,hi,rfl⟩ := shadow_mem e
    obtain ⟨j,hj,rfl⟩ := shadow_mem f
    have a' := (mem_pairs.mp ha).2
    have b' := (mem_pairs.mp hb).2
    rw [opp_insert hi] at a'
    rw [opp_insert hj] at b'
    exact hn (by rw [G.uniq _ a' b'])
  have h := card_le_card sub
  have eq (z) (hz : z ∈ pairs H (k+1)) : (shadow z).card = k+1 := by
    obtain ⟨w,S⟩ := z
    rw [shadow_card]
    exact (mem_pairs.mp hz).1.1
  have hsub : pairs H k ⊆ holes H k := filter_subset _ _
  rw [card_biUnion dis,sum_const_nat eq,card_sdiff_of_subset hsub,mul_comm] at h
  have hc := card_le_card hsub
  omega


def linked (H : Set (Word X)) (T : Word X → Finset X) (z u : Flag X) : Prop :=
  On z.1 u.1 u.2 ∧ (∀ i ∈ u.2, i ∉ T z.1) ∧
    ∃ i ∈ u.2, z.2 = u.2.erase i ∧ StablePuncture.flip i z.1 ∉ H

lemma doubles_bound (G : GoodMap H T) :
    2*(doubles H T).card ≤ (pairs H 4).card ∧
      (2*(doubles H T).card = (pairs H 4).card →
       ∀ u ∈ pairs H 4, ∃ z ∈ doubles H T, linked H T z u) := by
  let f := fun z u => if linked H T z u then 1 else (0:ℕ)
  have rows (z) (hz : z ∈ doubles H T) : 2 ≤ ∑ u ∈ pairs H 4, f z u := by
    obtain ⟨w,S⟩ := z
    obtain ⟨a,hw,hs⟩ := mem_filter.mp hz
    obtain ⟨i,hi⟩ := G.neighbor w hw
    have ni : i ∉ S := fun hh => hi (coord a hw hh).2
    let U := insert i S
    have hu : U.card = 4 := by unfold U; rw [card_insert_of_notMem ni,(mem_flags.mp a).2]
    have hu' : ∀ j ∈ U, j ∉ T w := by
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact (G.edge _ _ hi).2
      exact (coord a hw h).1
    have h1 : (StablePuncture.flip i w,U) ∈ pairs H 4 := by
      refine mem_pairs.mpr ⟨⟨hu,hi⟩,?_⟩
      have he : opp U (StablePuncture.flip i w) = opp S w := by
        funext j
        by_cases h : j=i
        · subst j; simp [opp,U,ni]
        simp [opp,U,h,other h]
      rwa [he]
    have h2 : (opp S w,U) ∈ pairs H 4 :=
      mem_pairs.mpr ⟨⟨hu,hs⟩,by unfold U; rwa [opp_insert ni,opp_opp]⟩
    have ne : (StablePuncture.flip i w,U) ≠ (opp S w,U) := by
      intro he
      have e := congrFun (Prod.mk.inj he).1 i
      rw [same,on_opp S w i ni] at e
      cases hiw : w i <;> simp [hiw] at e
    have l (v) (h : On v w U) : linked H T (w,S) (v,U) :=
      ⟨h.sym,hu',i,mem_insert_self _ _,(erase_insert ni).symm,hi⟩
    have q : {(StablePuncture.flip i w,U),(opp S w,U)} ⊆
        (pairs H 4).filter (linked H T (w,S)) := by
      intro u huu
      rcases mem_insert.mp huu with rfl | hx
      · refine mem_filter.mpr ⟨h1,l _ ?_⟩
        intro j hj
        exact other (show j ≠ i by rintro rfl; exact hj (mem_insert_self _ _)) _
      rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨h2,l _ ((on_opp _ _).mono (subset_insert _ _))⟩
    unfold f
    rw [← card_filter]
    exact (card_pair ne).symm.le.trans (card_le_card q)
  have cols (u) (_ : u ∈ pairs H 4) : (∑ z ∈ doubles H T, f z u) ≤ 1 := by
    unfold f
    rw [← card_filter,card_le_one]
    rintro ⟨w,S⟩ hz ⟨v,R⟩ hy
    obtain ⟨az,hz',tz,i,_,ei,hi⟩ := mem_filter.mp hz
    obtain ⟨ay,hy',ty,j,_,ej,hj⟩ := mem_filter.mp hy
    have hw : w ∈ H := (mem_filter.mp az).2.1
    have hv : v ∈ H := (mem_filter.mp ay).2.1
    have he : w = v := by
      by_contra ne
      obtain ⟨k,hk,hne⟩ := G.nc _ hw _ hv ne
      by_cases hh : k ∈ u.2
      · exact hk.elim (tz k hh) (ty k hh)
      exact hne ((hz'.trans hy'.sym) k hh)
    subst v
    have eq := G.uniq w hi hj
    exact Prod.ext rfl (ei.trans (by rw [eq]; exact ej.symm))
  have hl := sum_le_sum rows
  rw [sum_const,smul_eq_mul,mul_comm,sum_comm] at hl
  have hu := sum_le_sum cols
  rw [sum_const,smul_eq_mul,mul_one] at hu
  refine ⟨hl.trans hu,fun he u h => ?_⟩
  have eq := (sum_eq_sum_iff_of_le cols).mp (by rw [sum_const,smul_eq_mul,mul_one];omega) u h
  unfold f at eq
  rw [← card_filter] at eq
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < _ by rw [eq]; decide)
  exact ⟨z,mem_filter.mp hz⟩


lemma countH (G : GoodMap H T) : H.ncard = Hᶜ.ncard * Fintype.card X := by
  let F : (↥(Hᶜ) × X) → ↥H := fun z =>
    ⟨StablePuncture.flip z.2 z.1.val,(G.edge _ z.2 (by rw [twice];exact z.1.property)).1⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨⟨c,hc⟩,i⟩ ⟨⟨d,hd⟩,j⟩ he
      have ee : StablePuncture.flip i c = StablePuncture.flip j d := congrArg Subtype.val he
      have e := G.uniq (StablePuncture.flip i c) (i:=i) (j:=j)
        (by rw [twice]; exact hc) (by rw [ee,twice]; exact hd)
      subst j
      have eq := congrArg (StablePuncture.flip i) ee
      rw [twice,twice] at eq
      subst d
      rfl
    · rintro ⟨w,hw⟩
      obtain ⟨i,hi⟩ := G.neighbor w hw
      exact ⟨(⟨StablePuncture.flip i w,hi⟩,i),Subtype.ext (twice _ _)⟩
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard,
    ← Fintype.card_prod]
  exact (Fintype.card_of_bijective bij).symm

lemma filtered (K : Set (Word X)) [DecidablePred (fun w => w ∈ K)] :
    (univ.filter (fun w => w ∈ K)).card = K.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext; simp

lemma count_packet (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p) :
    H.ncard * p.choose 3 + Hᶜ.ncard * (Fintype.card X).choose 3 ≤ (packet H T).card := by
  let f := fun w => (if w ∈ H then p.choose 3 else 0) +
      (if w ∈ Hᶜ then (Fintype.card X).choose 3 else 0)
  have le (w) (_ : w ∈ (univ : Finset (Word X))) : f w ≤ (A H T w).card.choose 3 := by
    by_cases hw : w ∈ H
    · simpa [f,hw] using Nat.choose_le_choose 3 (sizeA G p hn w hw (ht w hw))
    simp [f,A,hw]
  have h := sum_le_sum le
  unfold f at h
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    filtered H,filtered Hᶜ] at h
  rw [packet,size_flags]
  exact h

lemma count_holes (H : Set (Word X)) (k : ℕ) (hk : 0 < k) :
    (holes H k).card = Hᶜ.ncard * (Fintype.card X).choose k := by
  have he : holes H k = flags k (fun w => if w ∈ Hᶜ then univ else ∅) := by
    ext ⟨w,S⟩
    by_cases h : w ∈ H
    · have h0 : ¬ (S = ∅ ∧ S.card = k) := by rintro ⟨rfl,hk'⟩; simp at hk'; omega
      simp [mem_flags,h,h0]
    simp [mem_flags,h]
  rw [he,size_flags]
  have eq (w : Word X) :
      (if w ∈ Hᶜ then (univ : Finset X) else ∅).card.choose k =
        if w ∈ Hᶜ then (Fintype.card X).choose k else 0 := by
    split <;> simp [Nat.choose_eq_zero_of_lt hk]
  simp only [eq]
  rw [← sum_filter,sum_const,smul_eq_mul,filtered Hᶜ]

lemma count_flags (H : Set (Word X)) (k : ℕ) :
    (allFlags (X:=X) k).card = (H.ncard + Hᶜ.ncard) * (Fintype.card X).choose k := by
  rw [allFlags,size_flags,sum_const,smul_eq_mul,card_univ,card_univ,
      Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card]

lemma choose_identity (p n q : ℕ) (hn : n = 2*p+1) :
    8*(q*n*p.choose 3+q*n.choose 3) = (q*n+q)*n.choose 3 + q*n.choose 3 + q*n.choose 2 := by
  subst n
  suffices he : 8*((2*p+1)*p.choose 3+(2*p+1).choose 3) =
      (2*p+1+1)*(2*p+1).choose 3 + (2*p+1).choose 3 + (2*p+1).choose 2 by
    calc
      _ = q * (8*((2*p+1)*p.choose 3+(2*p+1).choose 3)) := by ring
      _ = _ := by rw [he];ring
  rcases p with _|(_|p)
  · decide
  · decide
  let n := 2*(p+2)+1
  change 8*(n*(p+2).choose 3+n.choose 3) = (n+1)*n.choose 3 + n.choose 3 + n.choose 2
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 6 by decide)
  calc
    _ = 8*(n*(Nat.factorial 3*(p+2).choose 3)+Nat.factorial 3*n.choose 3) := by
      norm_num [Nat.factorial]; ring
    _ = (n+1)*(Nat.factorial 3*n.choose 3) + Nat.factorial 3*n.choose 3 +
        3*(Nat.factorial 2*n.choose 2) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose,← Nat.descFactorial_eq_factorial_mul_choose,
        ← Nat.descFactorial_eq_factorial_mul_choose]
      have h1 : n-1=2*(p+2) := by unfold n;omega
      have h2 : n-2=2*p+3 := by unfold n;omega
      simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,h1,h2,Nat.sub_zero,
        show p+2-2=p by omega,show p+2-1=p+1 by omega]
      unfold n
      ring
    _ = _ := by norm_num [Nat.factorial]; ring

lemma tight (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p) :
    (∀ u ∈ allFlags (X:=X) 3, ∃ z ∈ packet H T, u ∈ cloud z) ∧
    (∀ u ∈ pairs H 4, ∃ z ∈ doubles H T, linked H T z u) := by
  obtain ⟨top,hs⟩ := packet_cover G p hn ht
  obtain ⟨dp,hp⟩ := doubles_bound G
  have h2 := shadow_bound G 2
  have h3 := shadow_bound G 3
  norm_num at h2 h3
  have low := count_packet G p hn ht
  have eq : 8*(H.ncard*p.choose 3+Hᶜ.ncard*(Fintype.card X).choose 3) =
      (allFlags (X:=X) 3).card + (holes H 3).card + (holes H 2).card := by
    rw [count_flags H,count_holes H 3 (by decide),count_holes H 2 (by decide),countH G]
    exact choose_identity _ _ _ hn
  exact ⟨hs (by omega),hp (by omega)⟩

end
end NCTriple


open NCTriple

theorem no_clash_teaching_three_four_face_sources
    {X : Type*} [Fintype X] (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (S : Finset X) (v : X → Bool)
    (hface : (S.card = 3 ∧ ∀ w : X → Bool, (∀ i ∉ S, w i = v i) → w ∈ H) ∨
      (S.card = 4 ∧ v ∉ H ∧ ∃ u : X → Bool, u ∉ H ∧ ∀ i, (u i ≠ v i ↔ i ∈ S))) :
    ∃! w : X → Bool, w ∈ H ∧ (∀ i ∉ S, w i = v i) ∧ ∀ i ∈ S, i ∉ T w := by
  classical
  have e (w : Word X) (i : X) :
      (w ∈ H ∧ i ∉ T w) ↔ ¬ (StablePuncture.flip i w ∈ H ∧ i ∉ T (StablePuncture.flip i w)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases w i <;> decide
    exact fun _ h => (other h w).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,e,
     fun w i hi => (e w i).mpr (fun hh => hi hh.1)⟩
  obtain ⟨a,b⟩ := tight G p hn ht
  apply existsUnique_of_exists_of_unique
  · rcases hface with ⟨hs,hf⟩ | ⟨hs,hv,u,hu,hopp⟩
    · obtain ⟨⟨w,R⟩,h,hh⟩ := a (v,S) (mem_allFlags.mpr hs)
      obtain ⟨rfl,hw⟩ := mem_cloud.mp hh
      have hmem := hf w hw.sym
      exact ⟨w,hmem,hw.sym,fun _ hi => (coord h hmem hi).1⟩
    · have he : opp S v = u := by
        funext i
        by_cases hi : i ∈ S
        · have hh := (hopp i).mpr hi
          rw [opp,if_pos hi]
          revert hh; cases u i <;> cases v i <;> decide
        rw [on_opp _ _ i hi,not_ne_iff.mp (mt (hopp i).mp hi)]
      obtain ⟨⟨w,R⟩,h,hw,hu',_⟩ := b (v,S) (mem_pairs.mpr ⟨⟨hs,hv⟩,by rwa [he]⟩)
      exact ⟨w,(mem_filter.mp h).2.1,hw,hu'⟩
  · rintro w z ⟨hw,hw',hw''⟩ ⟨hz,hz',hz''⟩
    by_contra hne
    obtain ⟨i,hi,h⟩ := hc _ hw _ hz hne
    by_cases hs : i ∈ S
    · exact hi.elim (hw'' i hs) (hz'' i hs)
    exact h ((hw' i hs).trans (hz' i hs).symm)
