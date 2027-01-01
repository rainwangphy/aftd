import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRegularProfileLoss
import AFTD.Kb.Tcs.UlamProfileRedistribution
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_uniform_order_loss

Topic: combinatorics   Node: 4785eec9b3e5

Provenance: helper lemma. IN-3890, OP-4544. Uniform sparse implication for ulam_growing_anticode. See state/campaigns/ulam_anticode_conjecture/redistribution.md and arXiv:2403.02276 Conjecture 1.

Let n=d+t with positive d. Two permutation families F and G fix different orders on the same t labels. Suppose F is nonempty and every cross pair has a common subsequence of length at least t. For every sufficiently large t, with no upper restriction on n, min(n!/t!,2^(ceil(log₂(t+2))⁵)|F|) ≤ 32(n!/t!−|G|).
-/

set_option maxHeartbeats 1200000
namespace USolid
open Finset UBound
open scoped UFibre

private abbrev CellSet (N n : ℕ) :=
  {S : Pool N // S ∈ (univ : Pool N).powersetCard n}

section
variable {N n : ℕ}

private noncomputable def strictCell (a : Word n) (S : CellSet N n) (i : Fin n) : Fin N :=
  S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2 (a.symm i)

private lemma priority_inj (a : Word n) (S : CellSet N n) :
    Function.Injective (strictCell a S) := by
  intro i j h
  exact a.symm.injective ((S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).injective h)

private lemma priority_lt (a : Word n) (S : CellSet N n) (i j : Fin n) :
    (strictCell a S i).val < (strictCell a S j).val ↔ pos a i < pos a j := by
  change strictCell a S i < strictCell a S j ↔ a.symm i < a.symm j
  exact (S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).lt_iff_lt

private lemma priority_all (a : Word n) (S : CellSet N n) :
    univ.image (strictCell a S) = S.val := by
  apply eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact S.val.orderEmbOfFin_mem (mem_powersetCard.mp S.property).2 (a.symm i)
  · rw [card_image_of_injective _ (priority_inj a S), card_univ, Fintype.card_fin]
    exact (mem_powersetCard.mp S.property).2.le

private lemma priority_rank (a : Word n) (S : CellSet N n) (V : Pool n) (i : Fin n) :
    rk a V i =
      ((V.image (strictCell a S)).filter fun c => c.val < (strictCell a S i).val).card := by
  unfold rk
  rw [← card_image_of_injective (V.filter fun j => pos a j < pos a i) (priority_inj a S)]
  apply congrArg Finset.card
  ext c
  constructor
  · intro hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
    obtain ⟨jv, lt⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_image.mpr ⟨j, jv, rfl⟩, (priority_lt a S j i).mpr lt⟩
  · intro hc
    obtain ⟨hm, lt⟩ := mem_filter.mp hc
    obtain ⟨j, jv, rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨jv, (priority_lt a S j i).mp lt⟩, rfl⟩

private lemma priority_recover (a b : Word n) (S T : CellSet N n) (V : Pool n)
    (same : Same a b V) (fixed : V.image (strictCell a S) = V.image (strictCell b T))
    (outside : ∀ i ∉ V, strictCell a S i = strictCell b T i) :
    a = b ∧ S = T := by
  have st : S = T := by
    apply Subtype.ext
    have all : V ∪ (univ \ V) = univ := union_sdiff_of_subset (subset_univ V)
    have other : (univ \ V).image (strictCell a S) = (univ \ V).image (strictCell b T) := by
      apply image_congr
      intro i hi
      exact outside i (mem_sdiff.mp hi).2
    rw [← priority_all a S, ← priority_all b T, ← all, image_union, image_union,
      fixed, other]
  subst T
  refine ⟨fill a b (univ \ V) (same.mono ?_) ?_, rfl⟩
  · intro i hi
    by_contra hv
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
  · intro i hi
    have h := outside i (mem_sdiff.mp hi).2
    have e : a.symm i = b.symm i :=
      (S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).injective h
    exact congrArg Fin.val e

end

-- The cut immediately after the last cell is determined by the total.
private def tagRanks {N t : ℕ} (S : Pool N) (size : S.card = t) :
    Fin N →o Fin (t+1) where
  toFun i := ⟨(S.filter fun j => j.val < i.val).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans size.le)⟩
  monotone' := by
    intro i j hij
    change (S.filter fun x => x.val < i.val).card ≤ (S.filter fun x => x.val < j.val).card
    exact card_le_card (monotone_filter_right S fun _ _ h =>
      lt_of_lt_of_le h (show i.val ≤ j.val from hij))

private lemma tagRanks_inj {N t : ℕ} (S T : Pool N) (s : S.card = t) (q : T.card = t)
    (eq : tagRanks S s = tagRanks T q) : S = T := by
  let before (A : Pool N) (i : ℕ) := A.filter fun j => j.val < i
  have counts (i : ℕ) : (before S i).card = (before T i).card := by
    by_cases h : i < N
    · exact congrArg Fin.val (DFunLike.congr_fun eq ⟨i,h⟩)
    have full (A : Pool N) : before A i = A :=
      filter_true_of_mem fun j _ => lt_of_lt_of_le j.isLt (le_of_not_gt h)
    rw [full S,full T,s,q]
  refine eq_of_subset_of_card_le ?_ (q.trans s.symm).le
  intro i h
  by_contra miss
  have up : before S i.val ⊂ before S (i.val+1) := by
    refine ⟨?_,?_⟩
    · intro j hj
      obtain ⟨js,jl⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨js,Nat.lt_succ_of_lt jl⟩
    intro back
    have hi : i ∈ before S (i.val+1) := mem_filter.mpr ⟨h,Nat.lt_succ_self _⟩
    exact (lt_irrefl i.val) (mem_filter.mp (back hi)).2
  have down : before T (i.val+1) ⊆ before T i.val := by
    intro j hj
    obtain ⟨jt,jl⟩ := mem_filter.mp hj
    have ne : j.val ≠ i.val := fun e => miss ((Fin.ext e : j = i) ▸ jt)
    exact mem_filter.mpr ⟨jt,lt_of_le_of_ne (Nat.le_of_lt_succ jl) ne⟩
  have lt := card_lt_card up
  rw [counts,counts] at lt
  exact lt.not_ge (card_le_card down)

lemma strict {N n t d : ℕ} [NeZero N] (dn : n = d+t) (nn : n ≤ N)
    (V : Pool n) (vt : V.card = t) (idx : Fin n → Fin d)
    (surj : ∀ j, ∃ i ∉ V, idx i = j)
    (inj : ∀ i ∉ V, ∀ j ∉ V, idx i = idx j → i = j)
    (u : Word n) (F : Fam n) (fn : F.Nonempty) (common : ∀ a ∈ F, Same a u V) :
    ∃ (E : (Fin N →o Fin (t+1)) → Finset (Fin d → ZMod N))
      (A : (Fin N →o Fin (t+1)) → (Fin d → ZMod N) → Word n),
      F.card * N.choose n ≤ ∑ f, (E f).card ∧
      ∀ f x, x ∈ E f → A f x ∈ F ∧
        (∀ i ∉ V, rk (A f x) V i = (f (UFibre.cell (x (idx i)))).val) ∧
        (∀ i ∉ V, ∀ j ∉ V, pos (A f x) i < pos (A f x) j →
          (x (idx i)).val < (x (idx j)).val) := by
  classical
  clear dn nn fn
  let B : Finset (Word n × CellSet N n) := F ×ˢ ((univ : Pool N).powersetCard n).attach
  have bc : B.card = F.card * N.choose n := by
    unfold B
    rw [card_product, card_attach, card_powersetCard, card_univ, Fintype.card_fin]
  let mark (y : Word n × CellSet N n) := V.image (strictCell y.1 y.2)
  have size (y : Word n × CellSet N n) : (mark y).card = t :=
    (card_image_of_injective V (priority_inj y.1 y.2)).trans vt
  let tag (y : Word n × CellSet N n) := tagRanks (mark y) (size y)
  let G (f : Fin N →o Fin (t+1)) := B.filter fun y => tag y = f
  have memF {f : Fin N →o Fin (t+1)} (y : Word n × CellSet N n) (hy : y ∈ G f) : y.1 ∈ F :=
    (mem_product.mp (mem_filter.mp hy).1).1
  choose label out right using surj
  let draw (y : Word n × CellSet N n) (j : Fin d) : ZMod N :=
    ((strictCell y.1 y.2 (label j)).val : ZMod N)
  have drawn (y : Word n × CellSet N n) (i : Fin n) (hi : i ∉ V) :
      (draw y (idx i)).val = (strictCell y.1 y.2 i).val := by
    have ei : label (idx i) = i := inj _ (out (idx i)) i hi (right (idx i))
    dsimp only [draw]
    rw [ei, ZMod.val_natCast_of_lt (strictCell y.1 y.2 i).isLt]
  have recover (f : Fin N →o Fin (t+1)) : Set.InjOn draw (G f : Set (Word n × CellSet N n)) := by
    intro y hy z hz eq
    have same := (common y.1 (memF y hy)).trans (common z.1 (memF z hz)).symm
    have fixed : V.image (strictCell y.1 y.2) = V.image (strictCell z.1 z.2) :=
      tagRanks_inj (mark y) (mark z) (size y) (size z)
        ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    have other (i : Fin n) (hi : i ∉ V) : strictCell y.1 y.2 i = strictCell z.1 z.2 i := by
      apply Fin.ext
      rw [← drawn y i hi, ← drawn z i hi, eq]
    obtain ⟨a, s⟩ := priority_recover y.1 z.1 y.2 z.2 V same fixed other
    exact Prod.ext a s
  let E (f : Fin N →o Fin (t+1)) := (G f).image draw
  have pick (f : Fin N →o Fin (t+1)) (x : Fin d → ZMod N) : ∃ a : Word n, x ∈ E f →
      a ∈ F ∧ (∀ i ∉ V, rk a V i = (f (UFibre.cell (x (idx i)))).val) ∧
        (∀ i ∉ V, ∀ j ∉ V, pos a i < pos a j → (x (idx i)).val < (x (idx j)).val) := by
    by_cases hx : x ∈ E f
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      refine ⟨y.1, fun _ => ⟨memF y hy, ?_, ?_⟩⟩
      · intro i hi
        have fixed : tag y = f := (mem_filter.mp hy).2
        rw [← fixed, priority_rank y.1 y.2 V i]
        change _ = ((mark y).filter fun j => j.val < (draw y (idx i)).val).card
        exact (congrArg (fun l => ((mark y).filter fun j => j.val < l).card)
          (drawn y i hi)).symm
      · intro i hi j hj lt
        rw [drawn y i hi, drawn y j hj]
        exact (priority_lt y.1 y.2 i j).mpr lt
    · exact ⟨u, fun he => (hx he).elim⟩
  choose A good using pick
  refine ⟨E, A, ?_, good⟩
  calc
    _ = B.card := bc.symm
    _ = ∑ f, (G f).card := card_eq_sum_card_fiberwise (f := tag)
      (t := univ) (fun y _ => mem_univ (tag y))
    _ ≤ _ := sum_le_sum fun f _ => (card_image_of_injOn (recover f)).ge

end USolid

namespace USolid
open Finset UBound UPath UFibre
open scoped Classical

lemma amplify {N t k R J : ℕ} (rp : 0 < R) (kp : 0 < k)
    (big : 1024*k*R*k ≤ t) (nn : t ≤ N) (ht : 1000 ≤ t)
    (cover : (t+1)^2*2^J ≤ 2^k)
    (a z : Gap N t → ℕ)
    (link : ∀ (f g : Gap N t) (q : Equiv.Perm (Fin N)) (c : Fin N → Fin 4),
        (∀ i, (f i).val+4 < (g (q i)).val ∨ (g (q i)).val+4 < (f i).val) →
        (∀ i j, i < j → c i = c j → q j < q i) → a f ≤ z g) :
    2^J * ∑ f ∈ univ.filter (fun f : Gap N t => ¬ Thin (N/R) f), a f ≤ ∑ g, z g := by
  obtain ⟨P,far,inj⟩ := ulam_profile_redistribution rp kp big nn ht
  let T := univ.filter (fun f : Gap N t => ¬ Thin (N/R) f)
  let A := T ×ˢ (univ : Finset (Fin k → Bool))
  let p := fun x : Gap N t × (Fin k → Bool) => P x.1 x.2
  let w := fun y : Gap N t × Fin (t+1) × Fin (t+1) => z y.1
  have take (x : Gap N t × (Fin k → Bool)) (hx : x ∈ A) : ¬ Thin (N/R) x.1 :=
    (mem_filter.mp (mem_product.mp hx).1).2
  have unique : Set.InjOn p ↑A := by
    rintro ⟨f,b⟩ h ⟨g,a⟩ h' eq
    obtain ⟨rfl,rfl⟩ := inj f b g a (take _ h) (take _ h') eq
    rfl
  have lim : 2^k * ∑ f ∈ T, a f ≤ (t+1)^2 * ∑ g, z g := by
    calc
      _ = ∑ x ∈ A, a x.1 := by
        unfold A
        rw [sum_product]
        simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
          smul_eq_mul,mul_sum]
      _ ≤ ∑ y ∈ A.image p, w y := by
        rw [sum_image unique]
        refine sum_le_sum fun x hx => ?_
        obtain ⟨q,c,h1,h2⟩ := far x.1 x.2 (take x hx)
        exact link _ _ q c h1 h2
      _ ≤ ∑ y, w y := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [w,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,
          sq,mul_sum]
  exact Nat.le_of_mul_le_mul_left (by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ cover).trans lim) (by positivity : 0 < (t+1)^2)

lemma join {N d t k R J : ℕ} [NeZero N]
    (rp : 0 < R) (kp : 0 < k) (big : 1024*k*R*k ≤ t) (nn : t ≤ N) (ht : 1000 ≤ t)
    (cover : (t+1)^2*2^(J+1) ≤ 2^k)
    (E Z : Gap N t → Finset (Row d N))
    (cross : ∀ f g, ∀ x ∈ E f, ∀ y, Short f g x y → y ∈ Z g)
    (reg : ∀ f g, Thin (N/R) f → Thin (N/R) g →
        min (N^d) (2^J*(E f).card) ≤ 2*(Z g).card) :
    min ((N+t).choose t * N^d) (2^J * ∑ f, (E f).card) ≤ 5 * ∑ g, (Z g).card := by
  let T := univ.filter (Thin (N/R) : Gap N t → Prop)
  let U := univ.filter (fun f : Gap N t => ¬ Thin (N/R) f)
  have small : 2*U.card ≤ (N+t).choose t := by
    have c : (t+1)^2*2^1 ≤ 2^k := (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ J+1 by omega))).trans cover
    have a := amplify rp kp big nn ht c (fun _ => 1) (fun _ => 1) (fun _ _ _ _ _ _ => le_rfl)
    simpa only [sum_const,smul_eq_mul,mul_one,pow_one,card_univ,Gap,mono_card] using a
  have sum : T.card + U.card = (N+t).choose t := by
    have h := card_filter_add_card_filter_not (s:=univ) (Thin (N/R) : Gap N t → Prop)
    rw [card_univ,mono_card] at h
    exact h
  have many : (N+t).choose t ≤ 2*T.card := by omega
  have tn : T.Nonempty := card_pos.mp (by have := Nat.choose_pos (show t ≤ N+t by omega); omega)
  obtain ⟨g,hg,low⟩ := T.exists_min_image (fun g => (Z g).card) tn
  have cheap : T.card * (Z g).card ≤ ∑ g, (Z g).card := by
    calc
      _ = ∑ _x ∈ T, (Z g).card := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ T, (Z x).card := sum_le_sum low
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  by_cases sat : N^d ≤ 2*(Z g).card
  · refine (min_le_left _ _).trans ?_
    have h := Nat.mul_le_mul many sat
    rw [show 2*T.card*(2*(Z g).card) = 4*(T.card*(Z g).card) by ring] at h
    omega
  have thin : 2^J * ∑ f ∈ T, (E f).card ≤ 2 * ∑ g, (Z g).card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _f ∈ T, 2*(Z g).card := by
        refine sum_le_sum fun f hf => ?_
        exact (min_le_iff.mp (reg f g (mem_filter.mp hf).2 (mem_filter.mp hg).2)).resolve_left sat
      _ = 2*(T.card*(Z g).card) := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ cheap
  have thick : 2^J * ∑ f ∈ U, (E f).card ≤ ∑ g, (Z g).card := by
    have c : (t+1)^2*2^J ≤ 2^k := (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ J))).trans cover
    refine amplify rp kp big nn ht c (fun f => (E f).card) (fun g => (Z g).card) ?_
    intro f y q a far rv
    exact card_le_card_of_injOn (changeCells q) (fun x hx =>
      cross f y x hx _ (four f y q a far rv x)) (changeCells q).injective.injOn
  refine (min_le_right _ _).trans ?_
  have split : (∑ f ∈ T, (E f).card) + (∑ f ∈ U, (E f).card) = ∑ f, (E f).card :=
    sum_filter_add_sum_filter_not _ _ _
  rw [←split,mul_add]
  omega

end USolid

namespace USolid
open Finset UBound UPath UFibre
open scoped Classical

lemma meso {K N R : ℕ} (rn : R ≤ N) (re : R = 65536*(12+K)^2) :
    ∃ m B D : ℕ, 0 < m ∧ N/R ≤ m ∧ 2*(D*(N/R)) ≤ m ∧
      3*(12+K)*(2*m) ≤ N ∧ N+N < B*m ∧ 8*B+K ≤ D := by
  let H := 12+K
  let m := N/(8*H)
  have h : 0 < H := by unfold H; omega
  have hr : 8*H ≤ R := by
    change R = 65536*H^2 at re
    have := Nat.le_self_pow (by decide : 2 ≠ 0) H
    omega
  have mp : 0 < m := Nat.div_pos (hr.trans rn) (by positivity)
  have cap : 8*H*m ≤ N := Nat.mul_div_le _ _
  have high : N < 16*H*m := by
    calc
      _ = 8*H*m + N%(8*H) := (Nat.div_add_mod N _).symm
      _ < 8*H*m + 8*H*m := Nat.add_lt_add_left
        ((Nat.mod_lt _ (by positivity : 0 < 8*H)).trans_le (Nat.le_mul_of_pos_right _ mp)) _
      _ = _ := by ring
  refine ⟨m,32*H,257*H,mp,Nat.div_le_div_left hr (by positivity),?_,?_,?_,by unfold H; omega⟩
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*H)).mpr
    calc
      _ = 4112*H^2*(N/R) := by ring
      _ ≤ R*(N/R) := Nat.mul_le_mul_right _ (by change R = 65536*H^2 at re; omega)
      _ ≤ N := Nat.mul_div_le _ _
  · change 3*H*(2*m) ≤ N
    rw [show 3*H*(2*m) = 6*H*m by ring]
    exact (Nat.mul_le_mul_right _ (by omega : 6*H ≤ 8*H)).trans cap
  · rw [show 32*H*m = 16*H*m + 16*H*m by ring]
    omega

lemma parameters :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      let r := Nat.clog 2 (t+2)
      let J := r^5
      ∃ k K R : ℕ, 1000 ≤ t ∧ 0 < R ∧ 0 < k ∧ 1024*k*R*k ≤ t ∧ R ≤ t ∧
        (t+1)^2*2^(J+1) ≤ 2^k ∧ 6*1024*(J+2) ≤ K ∧ R = 65536*(12+K)^2 := by
  have aux (H : ℕ) (hl : 2^48 ≤ H) :
      ∀ t : ℕ, max 1000 (2^H) ≤ t →
        1000 ≤ t ∧ 2^48 ≤ Nat.clog 2 (t+2) ∧ (Nat.clog 2 (t+2))^100 ≤ t := by
    intro t ht
    have h := Nat.clog_mono_right 2 (show 2^H ≤ t+2 by omega)
    rw [Nat.clog_pow 2 H (by decide)] at h
    obtain ⟨r,hr,hi,bd⟩ := UFixed.growth (n:=t+1) (d:=1) (R:=1)
      (by omega) (by omega) (by omega) hl (show 2^H ≤ t by omega)
    exact ⟨by omega,hl.trans h,(Nat.pow_le_pow_left
      ((Nat.clog_le_of_le_pow hi).trans (Nat.le_succ _)) _).trans bd⟩
  let h0 : ℕ := 2^48
  refine ⟨max 1000 (2^h0),?_⟩
  intro t ht r J
  obtain ⟨tp,rp,lim⟩ := aux (2^48) le_rfl t ht
  clear ht aux h0
  change 2^48 ≤ r at rp
  change r^100 ≤ t at lim
  let k := r*2+(J+1)
  let K := 6*1024*(J+2)
  let R := 65536*(12+K)^2
  have rr : r ≤ J := Nat.le_self_pow (by decide : 5 ≠ 0) r
  have jp : 1 ≤ J := by omega
  have kp : 0 < k := by unfold k; omega
  have bk : k ≤ r^6 := by
    have w := Nat.mul_le_mul_left J rp
    have eq : r^6 = J*r := pow_succ r 5
    unfold k
    omega
  have bh : 12+K ≤ r^6 := by
    have h : 12+K ≤ 32768*J := by
      calc
        _ ≤ 12*J + 6*1024*(J+2*J) := Nat.add_le_add (Nat.le_mul_of_pos_right _ jp)
          (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ jp)))
        _ = 18444*J := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    exact h.trans ((Nat.mul_le_mul_right J ((show 32768 ≤ 2^48 by decide).trans rp)).trans_eq
      (show r*J = r^6 by rw [pow_succ' r 5]))
  have br : R ≤ r^13 := by
    calc
      _ ≤ r*(r^6)^2 := Nat.mul_le_mul ((show 65536 ≤ 2^48 by decide).trans rp) (Nat.pow_le_pow_left bh _)
      _ = _ := by ring
  refine ⟨k,K,R,tp,by unfold R; positivity,kp,?_,?_,?_,le_rfl,rfl⟩
  · calc
      _ ≤ r*r^6*r^13*r^6 := Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ((show 1024 ≤ 2^48 by decide).trans rp) bk) br) bk
      _ = r^26 := by ring
      _ ≤ r^100 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ t := lim
  · exact br.trans ((Nat.pow_le_pow_right (by omega) (show 13 ≤ 100 by decide)).trans lim)
  · have high : t+2 ≤ 2^r := Nat.le_pow_clog (by decide) _
    rw [show k=r*2+(J+1) by rfl,pow_add 2 (r*2),pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end USolid

namespace USolid
open Finset UBound UFibre UPath
private lemma power_loss {a b n : ℕ} (ab : a ≤ b) (up : b ≤ a+n) (k : ℕ) :
    b*b^k ≤ b*a^k + k*n*b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : a^k*b ≤ a^(k+1) + n*b^k := by
      calc
        _ ≤ a^k*(a+n) := Nat.mul_le_mul_left _ up
        _ = a^(k+1) + n*a^k := by rw [pow_succ]; ring
        _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab _))
    rw [pow_succ b k]
    linarith only [Nat.mul_le_mul_right b ih, Nat.mul_le_mul_left b step]

private lemma power_ratio {a b n : ℕ} (ab : a ≤ b) (up : b ≤ a+n)
    (small : 2*n^2 < b) : b^n ≤ 2*a^n := by
  have bp : 0 < b := by omega
  refine Nat.le_of_mul_le_mul_left ?_ bp
  linarith only [power_loss ab up n, Nat.mul_le_mul_right (b^n) small.le]


private lemma ratios {n d t N : ℕ} (dn : n=d+t) (nn : n ≤ N) (room : 2*n^2 < N) :
    n.descFactorial d * N.choose n ≤ (N+t).choose t * N^d ∧
    (N+n).choose n ≤ 4*N.choose n := by
  constructor
  · have fac : t.factorial * n.descFactorial d = n.factorial := by
      simpa only [show n-d = t by omega] using
        Nat.factorial_mul_descFactorial (show d ≤ n by omega)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos t)
    calc
      _ = N.descFactorial n := by rw [←mul_assoc,fac,Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ N^n := Nat.descFactorial_le_pow N n
      _ = N^t*N^d := by rw [←pow_add,show t+d=n by omega]
      _ ≤ (N+t).descFactorial t*N^d := Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_left (show N ≤ N+t+1-t by omega) _).trans (Nat.pow_sub_le_descFactorial _ _))
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
  · have lower : (N-n)^n ≤ N.descFactorial n :=
      (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ N) n) n).trans
        (Nat.pow_sub_le_descFactorial N n)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos n)
    calc
      _ = (N+n).descFactorial n := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ ≤ (N+n)^n := Nat.descFactorial_le_pow _ _
      _ ≤ 2*N^n := power_ratio (by omega) (by omega) (by omega)
      _ ≤ 2*(2*(N-n)^n) := Nat.mul_le_mul_left 2 (power_ratio (by omega) (by omega) room)
      _ ≤ 2*(2*N.descFactorial n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 lower)
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

end USolid

open Finset UBound
open scoped UFibre

theorem ulam_uniform_order_loss :
    ∃ T : ℕ, ∀ n t d : ℕ, n = d+t → T ≤ t → 0 < d →
    ∀ (V : Pool n), V.card=t → ∀ (a v : Word n) (F G : Fam n),
      F.Nonempty → ¬ Same a v V → (∀ x ∈ F, Same x a V) → (∀ y ∈ G, Same y v V) →
      (∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) →
      min (n.descFactorial d) (2^((Nat.clog 2 (t+2))^5)*F.card) ≤
        32*(n.descFactorial d - G.card) := by
  classical
  obtain ⟨T,hT⟩ := USolid.parameters
  refine ⟨T,?_⟩
  intro n t d dn tt dp V vt a v F G fn out same pure cross
  obtain ⟨k,K,R,ht,rp,kp,big,rt,cover,fee,re⟩ := hT t tt
  obtain ⟨N,large,prime⟩ := Nat.exists_infinite_primes (n+2*n^2+1)
  letI : Fact N.Prime := ⟨prime⟩
  let J := (Nat.clog 2 (t+2))^5
  have nn : n ≤ N := by omega
  have tn : t ≤ N := by omega
  obtain ⟨m,B,D,mp,lm,budget,size,width,price⟩ := USolid.meso (rt.trans tn) re
  obtain ⟨idx,surj,inj⟩ := UFibre.index dn dp V vt
  obtain ⟨E,A,ec,left⟩ := USolid.strict dn nn V vt idx surj inj a F fn same
  obtain ⟨C,U,right,key⟩ := UFibre.weak (N:=N) dn V vt idx surj v
  let Z := fun g => univ.filter fun y => C g y ∉ G
  have zc := UFibre.bill dn V vt v G pure univ Z C U key (fun g y => (right g y).1)
    (fun _ _ h => (mem_filter.mp h).2)
  have block : ∀ f g, ∀ x ∈ E f, ∀ y, USolid.Short f g x y → y ∈ Z g := by
    intro f g x hx y short
    refine mem_filter.mpr ⟨mem_univ _,fun hy => out ?_⟩
    obtain ⟨fx,ax,ord⟩ := left f x hx
    obtain ⟨_,by',mono⟩ := right g y
    have long := cross _ fx _ hy
    rw [←vt] at long
    have eq := USolid.conflict (A f x) (C g y) V idx inj ax by' ord mono long short
    exact (same _ fx).symm.trans (eq.trans (pure _ hy))
  have joint := USolid.join rp kp big tn ht cover E Z block
    (fun f g tf tg => ulam_regular_profile_loss mp lm budget size width price fee tf tg (E f) (Z g) (block f g))
  obtain ⟨lo,hi⟩ := USolid.ratios dn nn (by omega : 2*n^2 < N)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos nn)
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _),mul_assoc (2^J)]
  calc
    _ ≤ 5 * ∑ g, (Z g).card := (min_le_min lo (Nat.mul_le_mul_left _ ec)).trans joint
    _ ≤ 5 * ((n.descFactorial d - G.card)*(4*N.choose n)) :=
      Nat.mul_le_mul_left _ (zc.trans (Nat.mul_le_mul_left _ hi))
    _ ≤ _ := by
      rw [show 5*((n.descFactorial d - G.card)*(4*N.choose n)) =
        20*(n.descFactorial d - G.card)*N.choose n by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 20 ≤ 32))
