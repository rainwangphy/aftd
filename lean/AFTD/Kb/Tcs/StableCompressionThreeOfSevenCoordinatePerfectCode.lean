import AFTD.Prelude
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionOneOfThreeCoordinatePerfectCode
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# stable_compression_three_of_seven_coordinate_perfect_code

Topic: learning   Node: 8be0c3b98ce1

Provenance: original. Related work: Related work: arXiv:2612.23478 (stable sample compression, condition (23)) and arXiv:2205.02792 (no-clash teaching). The case n = 7, p = 3 of the direction from perfect codes to stable compression.

Let X be a finite type (any universe) with Fintype.card X = 7 and let H be a set of functions X → Bool such that for every w : X → Bool there is exactly one c : X → Bool with c ∉ H and hammingDist c w ≤ 1. Then has_stable_sample_compression H 3 holds.
-/

namespace PerfectScheme
def tableSeven : ℕ := 0xfccbf32fb33e61fb33eccf987eccf787d34f4d3cca0003ccaf787d34f4d3de1fccbf32f32be61f32bde1f987c58ee97b4ced33ad2e82fad2ee97b4ced339b8e4679b8e21f816e05b9b8e4679b8e6e3919e6e3ad2e82fad2e6e3919e6e3ba5fccbf32eb4be61eb4bba5f987a70f787d34f4d3887e05b816f787d34f4d3de1fccbf32eb4be61eb4bde1f987a70de3b707de3b699d963658da67658d963593d4ab52ad2d3445d2d34b4d1174b4d64f52ad4ab699d963658da67658d9633b400033b4cb8b231cb8b3b4c8c73b4c727162c588000c13304cc72704cc1331c9c58b162cb8b231cb8b1c9c8c7070ced3707ced32e2c8c72e2ced3231ced3593c58b162d2d3445d2d34b4d1174b4d64f162c58b2e2c8c72e2c347231c1c378edc1f78efb33e61fb33eccf987eccf78752ad4abccad117ccaf787445d1a3de1d4ab52af32be61f32bde1f987468ee97b4ced332e2e82f2e2ee97b4ced331c9c58b162e21f04cc1331c9c13304cc727162c58b2e2e82f2e2c727068c1a3ba5dc1f364cb8be61cb8bba5f987364f787162c58b887d117064f787445c193de1c58b162cb8be61cb8bde1f987060bf4af15bf4aef0b81eef0bbc2f15bbc2dccb50edccb29ac19b29adccb066dccbf4ad43bf4aef0b066ef0bbc2c19bbc2b99acaab2a0002a2ca8b2b99a8b2a2ca750000a7528aaa1868aaa752861a752b99acaab2aa2aa861a2aab99a186868bf4af15bf4aef0b81eef0bbc2f15bbc29d4b50e9d4b29a861b29a9d4a1869d4bf4ad43bf4aef0a186ef0bbc2861bbc27a99d927649aa80009aaa7a99d927640002552954a49c90a649c927242992727a9954a5529aaa4299aaa7a990a64708e1e3588d622c5894a2528b163588d621e1843a10e824e03480d21e180d203487863588d62093894a25287863588d623879d927648b16252894a2c59d927648786552954a09380d2034878603480d21e1954a552824e252894a1e181464709ea67649d926aab81e6aa9ea67649d92dccb50edccb29a429b29adcc90a6dcc9ea6d4395a26aa90a66aa9ea642995a2387acaab2a8b16a2ca8b22c5a8b2a2c878610e843a8aaa1868aa878686181921e1acaab2aa2aa861a2aa1e1a1868688e1e7649d922c5b81e2468b167649d921e1b50e162b29a861b29a1e1a1860648786d43858a0e2a1860e287868618182fd2bc56fd2fb32e07fb33eccbc57eccb732d43b733ccab067ccab732c19b732fd2b50efd2f32ac19f32acd1b067c58ae67b4ced33ad2e82fad2ae67b4ced329d4e4669d4e21f816e05a9d4e4669d4ae67919a563ad2e82fad2ae67919a562fd2bc56fd2eb4ae07eb4aad4bc56ad4a752d43a753887e05b816a752815a752fd2b50efd2eb4a851eb4acd1a146850de3b707de3b699d963658da67658d963593954a5529273445927249cd11649cd64e552954b699d963658da67658d9623878d623588b16252894a2c58d62358c72610e843a093c13304cc72704cc1331c98d62358824e252894b1c98d623588e1f7078d1a2c5894a2528b162548953593954a552824f445811a0d4d1160d4d64e552954a093894a252c346051814378edc1f78efb32e07fb33ecc9917eccb732d43b733ccad117ccab733445b7325cab50e5caf32a449f32a4c991264488e1fb4ced322c5e82e24a8b17b4ced331c9843a10ee21f04cc1331c9c13304cc72614a852a0c3e82e24ac7260498122387dc1e3468b16e07891a2c59916244871ad43871b887d116046831744581121c3b50e142830e043810a0c181060407e65f467d19ea378d1e347e65e3478d1d8775a1d687235c2a70a9c8d75a1d687e65d6875a1ea370a9c2a7e65d6875a1bd16c71b1c6aa80006aa9bd16c71b1c000195265498e461458e463918516391bd165499526aa98516aa9bd161458686f45f467d19ea378d1e346f45e3478d1d876549952639185163918e461458e46f459526549ea361458706f4585161c17e15d49752000162c58b17e158b162c575000057514d250654d2575141957517e15d49752534941953497e150654704f3130b4f3129649852964f312614f311aa44951aa42e100742e10b844950b846a930b46a90b849850b842e126142e17e15d497524a592614a597e14985264575112557514d2401d4d2575112557517e15d49752534926153497e149854705f85f467d19ea358b162c5f8562c58b1d8775a1d687235c2a70a9c8d75a1d685f85d6875a1ea370a9c2a5f85d6875a13cc4c2d3cc6aa92616aa93cc49853cc46a912546a98e4401d8e4639112563911aa4c2d1aa6aa92616aa90c949858685f85f467d19ea349852625f852614991d874495162639100763918e444958e45f851434589ea349852625f852614180fb40000fb43a68e493a68fb43924fb436c4d1a34680003130c4c36c4c4c3130db13468d1a3a68e493a68db13924c702fa0b612fa0a872918a462fa0b612fa098d24d09342348823234898d24d09342fa0b612fa08d2208c8d22fa0b612fa0fb42d84fb42a1ca462918fb42d84fb436c493424d08d2208c8d236c493424d0db12d8493223488232348db12d84c701f0c72a1ca86cc18546cc1b306151b305a6141c5a6138447011c04e111c04701f0c72a1ca84e111c0470138447011c00000cc83320ad02190ad02b408642b4066414c05300ca00000ca066414c05301990cc83320328219032819908640381f0c3320cc82b418542b40ad06150ad05a6141c5a6138447011c04e111c04701f0c3320cc84e111c0470138447011c07c31ca872a1b30e491b306cc39246cc169850716984e13130c4c1384c4c31307c31ca872a1384e4911a04e139244682fa0b612fa0a872918a462fa0b612fa098d053014c0328823032898d053014c2fa0b612fa00ca208c0ca2fa0b612fa07c32d843622a1ca4629182e42d842e4169850716984e1208c064138404501907c32d84362138482301884e12d840607e65f467d18e9a3924e9a7e64e493961d873468d1a7234c4c3131c8d3130c4c7e64d1a3468e9a3924e9a7e64e493961bd16c71b1c2a1ca462919bd16c71b1c263595265488d261448d226358512161bd1654995223498512349bd161448586f45f467d18a872918a466f44a542951d876549952234985123488d461448d46f4595265488d261448d26f4585121407c35d497521b306151b306cc18546cc575050757514d250654d2575141957507c35d49752534941953484d850644d84f3130b4f3129608652964f302194f30199053014c03290070328199053014c066530b05600ca08640ca066421905607c35d497524a586154a582d418542d4575050757514d2401d4d2575005157507c35d49752534804353480d101440501f0df467d186cc39246cc1b30e491b31d87141c5467234c4c3131c8d3130c4c1f0c54a15284ca39244ca1324e4911213cc4c2d3cc2a1ca4629193cc09153cc263414c05300ca401c0ca263414c05301ca4c2c1ca032804903290c901240481f0df467d18a872918a460b142450911d87141c546031900703180c501140441f0d14305080c3010c04203040410101f99fccbf327a8de3478d1f9978d1e34761fd34f4d1c8d70a9c2a7237d34f4d1f99fccbf327a8dc2a70a9f9970e1c38ee95b1c6c71aaae82daaaee95b1c6c739b8e4679b8e21f816e05b9b8e4679b8e6e3919e6e1aaae82daaae6e3919e6e3ba5fccbf327a8de3478d3ba578d1e34761fd34f4d3887e05b81662c7d34f4d19a3fccbf327a8d83260c98b160c5830de3b707de3b69958b162cda6562c58b3593d4ab52ad2d1419d2d34b450674b4d64f52ad4ab6995065438da6541950e33b44c2f3b44a5b2314a5b3b4c8c73b446a912546a90b8401d0b842e112542e11aa4c2d1aa42e323142e10b8c8c50b8ced3707ced1296c8c5296ced3231ced35934495126d2d1007d2d34b444974b4d64d13244c90b2c8c50b242c723140c378edc1f78e7a8d62c58b168d58b162c761f52ad4a9c8d70a9c2a723542c50b15a9d4ab52a7a8dc2a70a95a950a5428ee9530b4cb1aaae82daaaee952294cb11aa44951aae21d00740b10a9449502c46a930b46a9aaae82daaa42a522940a3ba5dc1d3267a8d226489bba54895224761d125449b887401d026429512540919a3448d1227a8d02340890a140850203ed2f153ed0e9ab81ce9a3ed2f153ed0db13468d1ab29ac19b298db1b064c3836c4d1a3468e9ab064e9a36c6c1930e2b99acaab2a2a1ea2ca8b2b99a8b2a2c263493424d28aa208e8aa263493424d2b99acaab2aa2a8823a2aab9920e08383ed2f153ed0a87b81ca263ed2f153ed0db124d0934b298823b298db124d093436c493124c88b2208c8b236c493120c27a91ca872a9aa86159aaa7a918546381698507169a49c90a649c927242992727a91ca872a9aaa4299aaa7a990a46388e1c3320cc82b408642b40ad02190ad0199843a10e824e03480d019980d203406643320cca093086401a066421900e23870cc83320ad06150ad02b418542b41698507169a09380d203402c603480d01a30cc8332824c03200c80b100c40309ea472a1caa6aab81e6aa9ea462c18b05a6141c5a6b29a429b2984ac90a44ac9ea472a1caa6aa90a66aa9ea642910a2387acaab2a2a1ea2ca8b02a5a8b2a2c263610e843a8aa208e8aa263402c00b01a9acaab2aa2a8823a2a81a900a40288e1c3260c98a87b81ca260a9422508905a6141c5a6b298823b2980a50094024068c12304880a3208c02202840210081f99bc54f1c3a6ae073a69f99bc54f1c761cd1a3469c8db064c1c7236c193071f993468d1a3a6ac193a69f99b064c18ae65b1c6c70a87e82ca1aae65b1c6c7098de46491ce21f816e05898de46491cae679192468893e82ca1aae679192060b96bc54b962a1ee072858a95bc54a14761c916245b887e05b81622568152050993244c912224c81320488912044810de3b707de3b699185461cda646151873593141c5169271419927249c506649cd64c51a146b699506441ada6541910623874c2c31c4a582194a58295086431c066610e843a093401c01c066401500701994c2c11a824c219006819908640188e1f7070c5929618552960a546150853593141c516824d00700580950054014d64c113044a093004c0120244011004378edc1f78e1a3ae071a3968d183460c761c5071439c8d103840e723440d103058b142c50a122c40b102848910244088e1d30b0c38a87e82c20e0a3420d083098d843a10ee21d007003898d003400c062d30b042808be82c00a02240090022387dc1c3062a1ee0708182850814204761c507041b887401c00602140050010183040c102020c00300080810004000
/-- The syndrome of a word of length seven: the xor of the labels 1..7 of its support. -/
def synd (r : ℕ) : ℕ := (List.range 7).foldl (fun s i => if r.testBit i then s ^^^ (i+1) else s) 0
set_option maxRecDepth 8192 in
lemma certSeven : ∀ r : Fin 128, synd r.val ≠ 0 → ∀ a b c d e f g : Bool,
    Verified tableSeven 3 r.val ![a,b,c,d,e,f,g] := by
  decide +kernel
end PerfectScheme

namespace PerfectScheme
lemma relabel {X Y : Type*} [Fintype X] [Fintype Y] {H : Set (X → Bool)} (hc : Perfect H) (e : Y ≃ X) :
    Perfect {w : Y → Bool | w ∘ e.symm ∈ H} := by
  classical
  have hd : ∀ u w : Y → Bool, hammingDist (u ∘ e.symm) (w ∘ e.symm) = hammingDist u w := by
    intro u w
    unfold hammingDist
    refine Finset.card_equiv e.symm ?_
    intro i; simp
  intro w
  obtain ⟨u, ⟨h1, h2⟩, h3⟩ := hc (w ∘ e.symm)
  have back : (u ∘ e) ∘ e.symm = u := by funext y; simp
  refine ⟨u ∘ e, ⟨?_, ?_⟩, ?_⟩
  · simpa [Set.mem_setOf_eq, back] using h1
  · rw [← hd, back]; exact h2
  intro v ⟨hv, hv2⟩
  have := h3 (v ∘ e.symm) ⟨hv, by rw [hd]; exact hv2⟩
  funext y
  rw [← this]; simp
lemma allBits : ∀ a b c d e f g : Bool, ∃ r : Fin 128, ∀ x : Fin 7, bits r.val x = ![a,b,c,d,e,f,g] x := by
  decide +kernel
lemma exBits (w : Fin 7 → Bool) : ∃ r : Fin 128, bits r.val = w := by
  obtain ⟨r, hr⟩ := allBits (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  refine ⟨r, funext fun x => ?_⟩
  rw [hr x]; fin_cases x <;> rfl
abbrev Forces (ks : List ℕ) (w v : ℕ) : Prop := ∀ u : Fin 128,
  hammingDist (bits u.val) (bits w) ≤ 1 → (∀ x, bits u.val x = bits v x) ∨
    ∃ k ∈ ks, (∃ x, bits k x ≠ bits u.val x) ∧ ∃ a b : Fin 7, ∀ y, y ≠ a → y ≠ b → bits u.val y = bits k y
lemma step {H : Set (Fin 7 → Bool)} (hc : Perfect H) {ks : List ℕ} (hk : ∀ k ∈ ks, bits k ∉ H) (w v : ℕ)
    (h : Forces ks w v) : ∀ k ∈ v :: ks, bits k ∉ H := by
  intro k hm
  rcases List.mem_cons.mp hm with rfl | hm
  · obtain ⟨u, ⟨hu, hd⟩, -⟩ := hc (bits w)
    obtain ⟨r, rfl⟩ := exBits u
    rcases h r hd with e | ⟨k', hk', ⟨x, hx⟩, a, b, hab⟩
    · rwa [← funext e]
    · exact absurd (congrFun (sep hc hu (hk k' hk') a b hab) x).symm hx
  · exact hk k hm
lemma forced {H : Set (Fin 7 → Bool)} (hc : Perfect H) (h : ∀ k ∈ [76,42,25,7,0], bits k ∉ H) :
    ∀ r : Fin 128, synd r.val = 0 → bits r.val ∉ H := by
  have s1 := step hc h 33 97 (by decide +kernel)
  have s2 := step hc s1 18 82 (by decide +kernel)
  have s3 := step hc s2 20 52 (by decide +kernel)
  have s4 := step hc s3 56 120 (by decide +kernel)
  have s5 := step hc s4 38 102 (by decide +kernel)
  have s6 := step hc s5 21 85 (by decide +kernel)
  have s7 := step hc s6 19 51 (by decide +kernel)
  have s8 := step hc s7 14 30 (by decide +kernel)
  have s9 := step hc s8 13 45 (by decide +kernel)
  have s10 := step hc s9 11 75 (by decide +kernel)
  have s11 := step hc s10 63 127 (by decide +kernel)
  intro r hr
  have m : ∀ r : Fin 128, synd r.val = 0 → r.val ∈ [127,75,45,30,51,85,102,120,52,82,97,76,42,25,7,0] := by
    decide +kernel
  exact s11 _ (m r hr)
end PerfectScheme

theorem stable_compression_three_of_seven_coordinate_perfect_code
    {X : Type*} [Fintype X] (hn : Fintype.card X = 7) (H : Set (X → Bool))
    (hc : ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1) :
    has_stable_sample_compression H 3 := by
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
  have st := PerfectScheme.good (t := PerfectScheme.tableSeven) (K := 3)
    (fun r => r < 128 ∧ PerfectScheme.synd r ≠ 0) (by
      intro r hr p
      have h : p = ![p 0,p 1,p 2,p 3,p 4,p 5,p 6] := by funext x; fin_cases x <;> rfl
      rw [h]
      exact PerfectScheme.certSeven ⟨r, hr.1⟩ hr.2 _ _ _ _ _ _ _)
  refine PerfectScheme.pull st σ.symm c0 H ?_
  intro u hu
  obtain ⟨r, hr⟩ := PerfectScheme.exBits (fun i => xor (u (σ i)) (c0 (σ i)))
  refine ⟨_, ⟨r.val, ⟨r.isLt, fun hz => fo r hz ?_⟩, rfl⟩, fun y => ?_⟩
  · have : (PerfectScheme.bits r.val ∘ σ.symm) = fun y => xor (u y) (c0 y) := by
      funext y; simp [hr]
    show PerfectScheme.bits r.val ∘ σ.symm ∈ K
    rw [this]; simpa [hK] using hu
  · simp [hr]
