import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingSevenFaceLocalPeriodObstruction
import AFTD.Kb.Tcs.StableCompressionThreeOfSevenCoordinatePerfectCode
import AFTD.Kb.Tcs.NoClashTeachingChartNormalization
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase0
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase1
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase2
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionOneOfThreeCoordinatePerfectCode
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.NoClashTeachingThreeFourFaceSources
import AFTD.Kb.Tcs.NoClashTeachingCriticalSyndromeSizeLeSeven
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.NoClashTeachingSyndromeSquareTwist
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# no_clash_teaching_perfect_seven_face_parallel_square

Topic: learning   Node: 0456cb9a0f87

Provenance: original. Related work: OP-3946, related to arXiv:2205.02792 Open Problem 3, arXiv:2612.23478 Lemma 39 and arXiv:0903.2749 Table XIX on seven-faces. General structural obstruction without a period assumption.

Let X and Y be finite types with cardinalities 2p+1 and 7, respectively, for a positive natural p. Let H be a class of Boolean words on X with |X| times 2^|X| at most (|X|+1) times H.ncard. Let T assign a finite set of coordinates to every word, of size at most p on H, such that distinct members of H disagree at some coordinate marked by T at either member. Let e embed Y into X and let E take Boolean words on Y to words on X with E(w)(e(y)) = w(y) and with each coordinate outside the range of e fixed independently of w. Suppose every word on Y is within Hamming distance one of exactly one word c on Y with E(c) outside H. Fix any coordinate l outside the range of e. Then there exist a word w on Y and a coordinate i in Y with the following property. All four words obtained from E(w) by flipping any subset of {e(i),l} lie in H. The coordinate e(i) is unmarked both at E(w) and at E(w) with l flipped. The coordinate l is marked at E(w) if and only if it is marked at E(w) with e(i) flipped.
-/

open NCPeriod NCTriple StablePuncture NCStack NCChart NCExtend
namespace NCSevenFace
open NCTwist
local notation "F" => StablePuncture.flip
lemma relabeled
    {X : Type*} [Fintype X] (hn : Fintype.card X = 7) (H : Set (X → Bool))
    (hc : ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1) :
    ∃ (c0 : X → Bool) (σ : Fin 7 ≃ X), ∀ r : Fin 128, PerfectScheme.synd r.val = 0 →
      (fun y => xor (PerfectScheme.bits r.val (σ.symm y)) (c0 y)) ∉ H := by
  classical
  obtain ⟨c0, ⟨h0, -⟩, -⟩ := hc (fun _ => false)
  have hs := PerfectScheme.shift hc c0
  set K : Set (X → Bool) := {w | (fun y => xor (w y) (c0 y)) ∈ H} with hK
  have z : (fun _ => false : X → Bool) ∉ K := by simpa [hK] using h0
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card X by omega)
  obtain ⟨c, ca, cb, hl⟩ := PerfectScheme.line hs z hab
  obtain ⟨d, hd⟩ : ∃ d, d ∉ ({a, b, c} : Finset X) := by
    by_contra n
    have := Finset.card_le_card (fun x _ => not_not.mp (fun h => n ⟨x, h⟩) : (Finset.univ : Finset X) ⊆ {a, b, c})
    have h3 := Finset.card_le_three (a := a) (b := b) (c := c)
    rw [Finset.card_univ] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨da, db, dc⟩ := hd
  obtain ⟨e, ea, ed, he⟩ := PerfectScheme.line hs z (Ne.symm da)
  obtain ⟨f, fb, fd, hf⟩ := PerfectScheme.line hs z (Ne.symm db)
  obtain ⟨g, gc, gd, hg⟩ := PerfectScheme.line hs z (Ne.symm dc)
  have T := @PerfectScheme.third X _ K hs
  have sw := @PerfectScheme.tri_swap X
  have ro := @PerfectScheme.tri_rot X
  have eb : e ≠ b := by
    rintro rfl; rw [ro] at he; exact dc (T he hl da db)
  have ec : e ≠ c := by
    rintro rfl; rw [ro] at he; rw [ro] at hl; exact db (T he hl da dc)
  have fa : f ≠ a := by
    rintro rfl; rw [ro] at hf; rw [sw] at hl; exact dc (T hf hl db da)
  have fc : f ≠ c := by
    rintro rfl; rw [ro] at hf; rw [sw, ro] at hl; exact da (T hf hl db dc)
  have ga : g ≠ a := by
    rintro rfl; rw [ro] at hg; rw [ro, sw] at hl; exact db (T hg hl dc da)
  have gb : g ≠ b := by
    rintro rfl; rw [ro] at hg; rw [sw, ro, sw] at hl; exact da (T hg hl dc db)
  have fe : f ≠ e := by
    rintro rfl; rw [sw, ro] at he hf; exact hab (by
      have := T he hf (Ne.symm da) ea.symm; exact this)
  have ge : g ≠ e := by
    rintro rfl; rw [sw, ro] at he hg; exact ca.symm (T he hg (Ne.symm da) ea.symm)
  have gf : g ≠ f := by
    rintro rfl; rw [sw, ro] at hf hg; exact cb.symm (T hf hg (Ne.symm db) fb.symm)
  let s : Fin 7 → X := ![a, b, c, d, e, f, g]
  have nd : [a, b, c, d, e, f, g].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨hab, ca.symm, Ne.symm da, ea.symm, fa.symm, ga.symm⟩, ⟨cb.symm, Ne.symm db, eb.symm, fb.symm, gb.symm⟩,
      ⟨Ne.symm dc, ec.symm, fc.symm, gc.symm⟩, ⟨ed.symm, fd.symm, gd.symm⟩, ⟨fe.symm, ge.symm⟩, gf.symm⟩
  have hsl : s = [a, b, c, d, e, f, g].get := by funext i; fin_cases i <;> rfl
  have inj : Function.Injective s := by
    rw [hsl]; exact List.nodup_iff_injective_get.mp nd
  have bij : Function.Bijective s :=
    (Fintype.bijective_iff_injective_and_card s).mpr ⟨inj, by simp [hn]⟩
  let σ : Fin 7 ≃ X := Equiv.ofBijective s bij
  have hp := PerfectScheme.relabel hs σ
  have tr : ∀ (k : ℕ) (i j l : Fin 7), (∀ x : Fin 7, PerfectScheme.bits k x = decide (x = i ∨ x = j ∨ x = l)) →
      PerfectScheme.tri (s i) (s j) (s l) ∉ K → PerfectScheme.bits k ∉ {w : Fin 7 → Bool | w ∘ σ.symm ∈ K} := by
    intro k i j l hk hn' hm
    apply hn'
    have : PerfectScheme.tri (s i) (s j) (s l) = PerfectScheme.bits k ∘ σ.symm := by
      funext x
      obtain ⟨y, rfl⟩ := σ.surjective x
      have hsy : ∀ q, (σ y = s q) = (y = q) := fun q => propext ⟨fun h => inj h, fun h => h ▸ rfl⟩
      simp only [PerfectScheme.tri, Function.comp, Equiv.symm_apply_apply, hk, hsy]
    rw [this]; exact hm
  have fo := PerfectScheme.forced hp (by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact tr 76 2 3 6 (by decide) hg
    · exact tr 42 1 3 5 (by decide) hf
    · exact tr 25 0 3 4 (by decide) he
    · exact tr 7 0 1 2 (by decide) hl
    · intro hm
      apply z
      have : (fun _ => false : X → Bool) = PerfectScheme.bits 0 ∘ σ.symm := by
        funext x; simp [PerfectScheme.bits]
      rw [this]; exact hm)
  exact ⟨c0,σ,fo⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
lemma hole_label : ∀ r : Fin 128, hole r.val = true → PerfectScheme.synd r.val = 0 := by
  decide +kernel

variable {X Y : Type*} [Fintype X] [Fintype Y] {H : Set (Word X)} {T : Word X → Finset X}
lemma embed_chart (G : GoodMap H T) (hy : Fintype.card Y = 7)
    (e : Y ↪ X) (E : (Y → Bool) → X → Bool)
    (he : ∀ w y, E w (e y) = w y)
    (hfix : ∀ x, x ∉ Set.range e → ∀ u v, E u x = E v x)
    (hcode : ∀ w : Y → Bool, ∃! c : Y → Bool, E c ∉ H ∧ hammingDist c w ≤ 1) :
    ∃ B : Chart X H, (∀ i < 7, ∃ a, e a = B.f i) ∧ ∀ x, ∃ w, E w = B.u x := by
  classical
  obtain ⟨c,σ,h⟩ := relabeled hy {w | E w ∈ H} hcode
  let u (x : ℕ) (y : Y) := xor (PerfectScheme.bits x (σ.symm y)) (c y)
  have comm (x : ℕ) (i : Fin 7) :
      E (u (tick x i)) = F (e (σ i)) (E (u x)) := by
    funext t
    by_cases ht : t ∈ Set.range e
    · obtain ⟨y,rfl⟩ := ht
      obtain ⟨j,rfl⟩ := σ.surjective y
      by_cases a : j = i
      · subst j
        rw [same,he,he]
        simp [u,PerfectScheme.bits,tick,Nat.testBit_xor]
      rw [other (e.injective.ne (σ.injective.ne a)),he,he]
      have q : i.val ≠ j.val := fun eq => a (Fin.ext eq.symm)
      simp [u,PerfectScheme.bits,tick,Nat.testBit_xor,q]
    rw [other (show t ≠ e (σ i) from fun eq => ht ⟨σ i,eq.symm⟩)]
    exact hfix t ht _ _
  have code (x : ℕ) (hx : x < 128) (hm : hole x = true) : E (u x) ∉ H :=
    h ⟨x,hx⟩ (hole_label ⟨x,hx⟩ hm)
  refine ⟨{u := fun x => E (u x), f := fun i => e (σ ⟨i%7,by omega⟩),
           inj := ?_, comm := ?_, code := ?_},?_,fun x => ⟨u x,rfl⟩⟩
  · intro i j hi hj ne eq
    have q := congrArg Fin.val (σ.injective (e.injective eq))
    simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at q
    exact ne q
  · intro x i _ hi
    simpa only [Nat.mod_eq_of_lt hi] using comm x ⟨i,hi⟩
  · intro x hx
    refine ⟨code x hx,fun hw => ?_⟩
    by_contra hn
    obtain ⟨i,hi⟩ := fano.2.1 ⟨x,hx⟩ (Bool.of_not_eq_true hn)
    have miss := code (tick x i) (tick_lt hx i.isLt) hi
    rw [comm] at miss
    exact hw (G.edge _ _ miss).1
  · intro i hi
    exact ⟨σ ⟨i%7,by omega⟩,rfl⟩

variable {B : Chart X H} {l : X}
def NoParallel (B : Chart X H) (T : Word X → Finset X) (l : X) :=
    ∀ x i, x < 128 → i < 7 → B.u (tick x i) ∈ H →
      Free H T (B.u x) (B.f i) → Free H T (F l (B.u x)) (B.f i) →
      (Free H T (B.u x) l ↔ Free H T (F (B.f i) (B.u x)) l) → False

lemma forbid (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (reg : NoParallel B T l) (ext : ∀ i < 7, B.f i ≠ l)
    (whole : ∀ x < 128, F l (B.u x) ∈ H)
    (x i : ℕ) (hx : x < 128) (hi : i < 7)
    (a : Free H T (B.u x) (B.f i))
    (b : Free H T (F l (B.u x)) (B.f i))
    (eq : Free H T (B.u x) l ↔ Free H T (F (B.f i) (B.u x)) l) : False := by
  have hy := tick_lt hx hi
  have mem : B.u (tick x i) ∈ H := by
    by_contra h
    have r := G.tournament p hn ht h (B.f i) l (ext i hi)
    rw [B.comm x i hx hi,twice,commute] at r
    rcases r with u|u
    · rw [B.comm x i hx hi] at h
      exact h (eq.mp ⟨a.1,u⟩).1
    have v : F (B.f i) (F l (B.u x)) ∈ H := by
      rw [commute,← B.comm x i hx hi]
      exact whole _ hy
    exact (G.uniqueEdge _ _).mp b ⟨v,u⟩
  exact reg _ _ hx hi mem a b eq

lemma up_test (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (reg : NoParallel B T l) (ext : ∀ i < 7, B.f i ≠ l)
    (whole : ∀ x < 128, F l (B.u x) ∈ H)
    (x i : ℕ) (hx : x < 128) (hi : i < 7)
    (a : Free H T (B.u x) (B.f i)) :
    Free H T (F l (B.u x)) (B.f i) ↔
       ¬ (Free H T (B.u x) l ↔ Free H T (F (B.f i) (B.u x)) l) := by
  refine ⟨forbid G p hn ht reg ext whole _ _ hx hi a, ?_⟩
  have src := has_source G p hn ht (B.u x) _ _ (ext i hi)
  have sn :
      ¬(Free H T (B.u x) (B.f i) ∧ Free H T (B.u x) l ∧
        Free H T (F l (F (B.f i) (B.u x))) (B.f i) ∧
        Free H T (F l (F (B.f i) (B.u x))) l) :=
    step_ne G _ _ _ (ext i hi)
  have e : Free H T (F l (F (B.f i) (B.u x))) (B.f i) ↔
      ¬Free H T (F l (B.u x)) (B.f i) := by
    rw [commute]; exact flip_edge G _ _
  rw [e,flip_edge G (F (B.f i) (B.u x)) l,flip_edge G _ l,flip_edge G _ (B.f i)] at src
  rw [e,flip_edge G (F (B.f i) (B.u x)) l] at sn
  tauto

lemma induced (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (reg : NoParallel B T l) (ext : ∀ i < 7, B.f i ≠ l)
    (whole : ∀ x < 128, F l (B.u x) ∈ H) : Side B T l := by
  intro x i hx hi
  by_cases a : Free H T (B.u x) (B.f i)
  · rw [up_test G p hn ht reg ext whole _ _ hx hi a]
    tauto
  have v : Free H T (B.u (tick x i)) (B.f i) := by
    rw [B.comm _ _ hx hi,flip_edge G]; exact a
  have h := up_test G p hn ht reg ext whole _ _ (tick_lt hx hi) hi v
  rw [B.comm _ _ hx hi,twice,commute _ l (B.f i),flip_edge G] at h
  tauto

end NCSevenFace

theorem no_clash_teaching_perfect_seven_face_parallel_square
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (hy : Fintype.card Y = 7) (e : Y ↪ X) (E : (Y → Bool) → X → Bool)
    (he : ∀ w y, E w (e y) = w y)
    (hfix : ∀ x, x ∉ Set.range e → ∀ u v, E u x = E v x)
    (hcode : ∀ w : Y → Bool, ∃! c : Y → Bool, E c ∉ H ∧ hammingDist c w ≤ 1)
    (l : X) (hl : l ∉ Set.range e) :
    ∃ (w : Y → Bool) (i : Y),
      E w ∈ H ∧ StablePuncture.flip (e i) (E w) ∈ H ∧
      StablePuncture.flip l (E w) ∈ H ∧
      StablePuncture.flip l (StablePuncture.flip (e i) (E w)) ∈ H ∧
      e i ∉ T (E w) ∧ e i ∉ T (StablePuncture.flip l (E w)) ∧
      (l ∈ T (E w) ↔ l ∈ T (StablePuncture.flip (e i) (E w))) := by
  classical
  by_contra nh
  have ed (x : Word X) (k : X) :
      (x ∈ H ∧ k ∉ T x) ↔ ¬ (StablePuncture.flip k x ∈ H ∧ k ∉ T (StablePuncture.flip k x)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases x k <;> decide
    exact fun _ h => (other h x).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,ed,
     fun x k hx => (ed x k).mpr (fun hh => hx hh.1)⟩
  obtain ⟨B,sub,inside⟩ := NCSevenFace.embed_chart G hy e E he hfix hcode
  obtain ⟨P,ha⟩ := no_clash_teaching_chart_normalization p hn ht G B
  have out : ∀ i < 7, (B.turn P).f i ≠ l := by
    intro i hi h
    obtain ⟨a,ha⟩ := sub _ (P.valid i hi)
    exact hl ⟨a,ha.trans h⟩
  have all := above G out
  have rg : NCSevenFace.NoParallel (B.turn P) T l := by
    intro x i hx hi hy' a b eq
    have up := all _ (tick_lt hx hi)
    rw [(B.turn P).comm x i hx hi] at hy' up
    obtain ⟨w,hw⟩ := inside (P.u x)
    obtain ⟨j,hj⟩ := sub _ (P.valid i hi)
    change E w = (B.turn P).u x at hw
    change e j = (B.turn P).f i at hj
    apply nh
    refine ⟨w,j,?_⟩
    rw [hw,hj]
    refine ⟨a.1,hy',b.1,up,a.2,b.2,?_⟩
    exact ⟨fun u => by
      by_contra t
      exact (eq.mpr ⟨hy',t⟩).2 u, fun u => by
      by_contra t
      exact (eq.mp ⟨a.1,t⟩).2 u⟩
  have key (d) (ft : fits d) (h : cover (B.turn P) T d) :=
    per_compatible G p hp hn hd ht (NCSevenFace.induced G p hn ht rg out all) ft h out all
  rcases ha with h|h|h
  · exact no_clash_teaching_vertical_case_0 _ (key _ allfit.1 h)
  · exact no_clash_teaching_vertical_case_1 _ (key _ allfit.2.1 h)
  · exact no_clash_teaching_vertical_case_2 _ (key _ allfit.2.2 h)
