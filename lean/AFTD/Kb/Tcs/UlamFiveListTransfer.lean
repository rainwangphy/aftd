import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFiveListLinks
import AFTD.Kb.Tcs.UlamFiveListTarget
import AFTD.Kb.Tcs.UlamFiveListUnpack
import AFTD.Kb.Tcs.UlamFiveListEncode
import AFTD.Kb.Tcs.UlamFiveListRecover
import AFTD.Kb.Tcs.UlamFiveListPlacement
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_five_list_transfer

Topic: combinatorics   Node: 46d275c7fbbe

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

Consider sets of layouts X and Y at t marks with Y containing every layout linked to a member of X. Given a five-list plan on these marks and a labeling of the ordinary and separator letters, there are five-block rows T and target shapes H with (n−t)|X|≤(t+1)|T| and |H|≤4·2^((t−3)^2)|Y|. Every row in T is valid and forces all its four-list mergers into H.
-/

set_option maxHeartbeats 800000
open scoped Classical
namespace UGapFive
open Finset UBound UFourGaps UGapSpin UPacket UGapNeighbors
variable {n m : ℕ} {S : Pool n} {P : Plan S.card}

noncomputable def source (E : Book S P m) (X : Fam n) : Finset (Row m) :=
  univ.filter fun v => ∃ p ∈ X, ∃ u : Outside S, Encoded S P E p u v

noncomputable def target (E : Book S P m) (Y : Fam n) : Finset (Shape m) :=
  univ.filter fun w => ∃ (e : Fin 4) (q : Word n), q ∈ Y ∧
    ∃ c r, Represents E e c r q ∧ Sound E e c r ∧ liftCode c r = w

lemma source_size (E : Book S P m) (X : Fam n) (xs : X ⊆ reps S) :
    (n-S.card)*X.card ≤ (S.card+1)*(source E X).card := by
  choose g hg using fun p : ↥X => ulam_five_list_encode S P E p.val
  let key (a : Outside S × ↥X) : Fin (S.card+1) × ↥(source E X) :=
    (⟨rk a.2.val S a.1.val,Nat.lt_succ_of_le (rk_bound _ _ _)⟩,
     ⟨g a.2 a.1,mem_filter.mpr ⟨mem_univ _,a.2.val,a.2.property,a.1,hg a.2 a.1⟩⟩)
  have inj : Function.Injective key := by
    rintro ⟨u,p⟩ ⟨v,q⟩ h
    have z : rk p.val S u.val = rk q.val S v.val :=
      congrArg (fun y => y.1.val) h
    have e : g p u = g q v := congrArg (fun y => y.2.val) h
    have k := hg q v
    rw [← e] at k
    obtain ⟨eq,uv⟩ := ulam_five_list_recover P E _ _ (xs p.property) (xs q.property)
      u v _ (hg p u) k z
    exact Prod.ext uv (Subtype.ext eq)
  have count := Fintype.card_le_of_injective key inj
  unfold Outside at count
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
    card_sdiff_of_subset (subset_univ _),card_univ] using count

def price (t : ℕ) := 4 * 2^((t-3)*(t-3))

lemma target_size (E : Book S P m) (Y : Fam n) :
    (target E Y).card ≤ price S.card * Y.card := by
  have get (v : ↥(target E Y)) :
      ∃ (e : Fin 4) (q : ↥Y) (c : Fin m → Fin 4) (r : Fin m → ℕ),
        Represents E e c r q.val ∧ Sound E e c r ∧ liftCode c r = v.val := by
    obtain ⟨e,q,qy,c,r,h,h',l⟩ := (mem_filter.mp v.property).2
    exact ⟨e,⟨q,qy⟩,c,r,h,h',l⟩
  choose e q c r ok using get
  let key (v : ↥(target E Y)) : (Fin 4 × (Flag P → Flag P → Bool)) × ↥Y :=
    ((e v,code E (r v)),q v)
  have inj : Function.Injective key := by
    intro a b h
    have he : e a = e b := congrArg (fun y => y.1.1) h
    have hc : code E (r a) = code E (r b) := congrArg (fun y => y.1.2) h
    have hq : q a = q b := congrArg Prod.snd h
    obtain ⟨u,v,l⟩ := ok a
    obtain ⟨i,j,g⟩ := ok b
    rw [he,hq] at u
    rw [he] at v
    exact Subtype.ext (l.symm.trans ((ulam_five_list_unpack E u i v j hc).trans g))
  have count := Fintype.card_le_of_injective key inj
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,flag_count,price,pow_mul] using count

end UGapFive
open Finset UGapFive UBound UGapSpin UFourGaps UGapNeighbors

theorem ulam_five_list_transfer {n m : ℕ} {S : Pool n} (P : UGapFive.Plan S.card) (E : UGapFive.Book S P m)
    (X Y : Fam n) (xs : X ⊆ reps S)
    (targeted : ∀ p ∈ X, ∀ q ∈ reps S, UGapNeighbors.Linked S p q → q ∈ Y) :
    ∃ (T : Finset (Row m)) (H : Finset (Shape m)),
      (n-S.card)*X.card ≤ (S.card+1)*T.card ∧ H.card ≤ price S.card * Y.card ∧
      ∀ v ∈ T, Valid v ∧ Forced H v := by
  refine ⟨UGapFive.source E X,UGapFive.target E Y,UGapFive.source_size E X xs,UGapFive.target_size E Y,?_⟩
  intro v hv
  obtain ⟨p,hp,u,enc⟩ := (mem_filter.mp hv).2
  refine ⟨enc.good,?_⟩
  intro e r ord inj
  have ok : UGapFive.Sound E e (merged e v) r := by
    refine ⟨?_,inj⟩
    intro b
    exact congrArg (merge e) (enc.flag b)
  obtain ⟨q,hq,a⟩ := ulam_five_list_target P E e _ r ok
  have qy := targeted p hp q hq (ulam_five_list_links E e enc ord a)
  exact mem_filter.mpr ⟨mem_univ _,e,q,qy,_,_,a,ok,rfl⟩
