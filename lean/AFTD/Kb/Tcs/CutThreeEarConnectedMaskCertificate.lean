import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore

/-!
# cut_three_ear_connected_mask_certificate

Topic: graphs   Node: 44cd87b03145

Provenance: helper lemma. Branch reduction for arXiv:2612.00029, Conjecture 1, section 8.4. Core data independently enumerated in AFTD experiments 49543, 49544 and 49567.

For every one of the 32,768 masks, the core’s induced graph is connected precisely when its bit is set in the certified table.
-/

section
namespace CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
theorem cert_chunk_0 : checkRange 0 256=true := by decide +kernel
theorem cert_chunk_1 : checkRange 256 256=true := by decide +kernel
theorem cert_chunk_2 : checkRange 512 256=true := by decide +kernel
theorem cert_chunk_3 : checkRange 768 256=true := by decide +kernel
theorem cert_chunk_4 : checkRange 1024 256=true := by decide +kernel
theorem cert_chunk_5 : checkRange 1280 256=true := by decide +kernel
theorem cert_chunk_6 : checkRange 1536 256=true := by decide +kernel
theorem cert_chunk_7 : checkRange 1792 256=true := by decide +kernel
theorem cert_chunk_8 : checkRange 2048 256=true := by decide +kernel
theorem cert_chunk_9 : checkRange 2304 256=true := by decide +kernel
theorem cert_chunk_10 : checkRange 2560 256=true := by decide +kernel
theorem cert_chunk_11 : checkRange 2816 256=true := by decide +kernel
theorem cert_chunk_12 : checkRange 3072 256=true := by decide +kernel
theorem cert_chunk_13 : checkRange 3328 256=true := by decide +kernel
theorem cert_chunk_14 : checkRange 3584 256=true := by decide +kernel
theorem cert_chunk_15 : checkRange 3840 256=true := by decide +kernel
theorem cert_chunk_16 : checkRange 4096 256=true := by decide +kernel
theorem cert_chunk_17 : checkRange 4352 256=true := by decide +kernel
theorem cert_chunk_18 : checkRange 4608 256=true := by decide +kernel
theorem cert_chunk_19 : checkRange 4864 256=true := by decide +kernel
theorem cert_chunk_20 : checkRange 5120 256=true := by decide +kernel
theorem cert_chunk_21 : checkRange 5376 256=true := by decide +kernel
theorem cert_chunk_22 : checkRange 5632 256=true := by decide +kernel
theorem cert_chunk_23 : checkRange 5888 256=true := by decide +kernel
theorem cert_chunk_24 : checkRange 6144 256=true := by decide +kernel
theorem cert_chunk_25 : checkRange 6400 256=true := by decide +kernel
theorem cert_chunk_26 : checkRange 6656 256=true := by decide +kernel
theorem cert_chunk_27 : checkRange 6912 256=true := by decide +kernel
theorem cert_chunk_28 : checkRange 7168 256=true := by decide +kernel
theorem cert_chunk_29 : checkRange 7424 256=true := by decide +kernel
theorem cert_chunk_30 : checkRange 7680 256=true := by decide +kernel
theorem cert_chunk_31 : checkRange 7936 256=true := by decide +kernel
theorem cert_chunk_32 : checkRange 8192 256=true := by decide +kernel
theorem cert_chunk_33 : checkRange 8448 256=true := by decide +kernel
theorem cert_chunk_34 : checkRange 8704 256=true := by decide +kernel
theorem cert_chunk_35 : checkRange 8960 256=true := by decide +kernel
theorem cert_chunk_36 : checkRange 9216 256=true := by decide +kernel
theorem cert_chunk_37 : checkRange 9472 256=true := by decide +kernel
theorem cert_chunk_38 : checkRange 9728 256=true := by decide +kernel
theorem cert_chunk_39 : checkRange 9984 256=true := by decide +kernel
theorem cert_chunk_40 : checkRange 10240 256=true := by decide +kernel
theorem cert_chunk_41 : checkRange 10496 256=true := by decide +kernel
theorem cert_chunk_42 : checkRange 10752 256=true := by decide +kernel
theorem cert_chunk_43 : checkRange 11008 256=true := by decide +kernel
theorem cert_chunk_44 : checkRange 11264 256=true := by decide +kernel
theorem cert_chunk_45 : checkRange 11520 256=true := by decide +kernel
theorem cert_chunk_46 : checkRange 11776 256=true := by decide +kernel
theorem cert_chunk_47 : checkRange 12032 256=true := by decide +kernel
theorem cert_chunk_48 : checkRange 12288 256=true := by decide +kernel
theorem cert_chunk_49 : checkRange 12544 256=true := by decide +kernel
theorem cert_chunk_50 : checkRange 12800 256=true := by decide +kernel
theorem cert_chunk_51 : checkRange 13056 256=true := by decide +kernel
theorem cert_chunk_52 : checkRange 13312 256=true := by decide +kernel
theorem cert_chunk_53 : checkRange 13568 256=true := by decide +kernel
theorem cert_chunk_54 : checkRange 13824 256=true := by decide +kernel
theorem cert_chunk_55 : checkRange 14080 256=true := by decide +kernel
theorem cert_chunk_56 : checkRange 14336 256=true := by decide +kernel
theorem cert_chunk_57 : checkRange 14592 256=true := by decide +kernel
theorem cert_chunk_58 : checkRange 14848 256=true := by decide +kernel
theorem cert_chunk_59 : checkRange 15104 256=true := by decide +kernel
theorem cert_chunk_60 : checkRange 15360 256=true := by decide +kernel
theorem cert_chunk_61 : checkRange 15616 256=true := by decide +kernel
theorem cert_chunk_62 : checkRange 15872 256=true := by decide +kernel
theorem cert_chunk_63 : checkRange 16128 256=true := by decide +kernel
theorem cert_chunk_64 : checkRange 16384 256=true := by decide +kernel
theorem cert_chunk_65 : checkRange 16640 256=true := by decide +kernel
theorem cert_chunk_66 : checkRange 16896 256=true := by decide +kernel
theorem cert_chunk_67 : checkRange 17152 256=true := by decide +kernel
theorem cert_chunk_68 : checkRange 17408 256=true := by decide +kernel
theorem cert_chunk_69 : checkRange 17664 256=true := by decide +kernel
theorem cert_chunk_70 : checkRange 17920 256=true := by decide +kernel
theorem cert_chunk_71 : checkRange 18176 256=true := by decide +kernel
theorem cert_chunk_72 : checkRange 18432 256=true := by decide +kernel
theorem cert_chunk_73 : checkRange 18688 256=true := by decide +kernel
theorem cert_chunk_74 : checkRange 18944 256=true := by decide +kernel
theorem cert_chunk_75 : checkRange 19200 256=true := by decide +kernel
theorem cert_chunk_76 : checkRange 19456 256=true := by decide +kernel
theorem cert_chunk_77 : checkRange 19712 256=true := by decide +kernel
theorem cert_chunk_78 : checkRange 19968 256=true := by decide +kernel
theorem cert_chunk_79 : checkRange 20224 256=true := by decide +kernel
theorem cert_chunk_80 : checkRange 20480 256=true := by decide +kernel
theorem cert_chunk_81 : checkRange 20736 256=true := by decide +kernel
theorem cert_chunk_82 : checkRange 20992 256=true := by decide +kernel
theorem cert_chunk_83 : checkRange 21248 256=true := by decide +kernel
theorem cert_chunk_84 : checkRange 21504 256=true := by decide +kernel
theorem cert_chunk_85 : checkRange 21760 256=true := by decide +kernel
theorem cert_chunk_86 : checkRange 22016 256=true := by decide +kernel
theorem cert_chunk_87 : checkRange 22272 256=true := by decide +kernel
theorem cert_chunk_88 : checkRange 22528 256=true := by decide +kernel
theorem cert_chunk_89 : checkRange 22784 256=true := by decide +kernel
theorem cert_chunk_90 : checkRange 23040 256=true := by decide +kernel
theorem cert_chunk_91 : checkRange 23296 256=true := by decide +kernel
theorem cert_chunk_92 : checkRange 23552 256=true := by decide +kernel
theorem cert_chunk_93 : checkRange 23808 256=true := by decide +kernel
theorem cert_chunk_94 : checkRange 24064 256=true := by decide +kernel
theorem cert_chunk_95 : checkRange 24320 256=true := by decide +kernel
theorem cert_chunk_96 : checkRange 24576 256=true := by decide +kernel
theorem cert_chunk_97 : checkRange 24832 256=true := by decide +kernel
theorem cert_chunk_98 : checkRange 25088 256=true := by decide +kernel
theorem cert_chunk_99 : checkRange 25344 256=true := by decide +kernel
theorem cert_chunk_100 : checkRange 25600 256=true := by decide +kernel
theorem cert_chunk_101 : checkRange 25856 256=true := by decide +kernel
theorem cert_chunk_102 : checkRange 26112 256=true := by decide +kernel
theorem cert_chunk_103 : checkRange 26368 256=true := by decide +kernel
theorem cert_chunk_104 : checkRange 26624 256=true := by decide +kernel
theorem cert_chunk_105 : checkRange 26880 256=true := by decide +kernel
theorem cert_chunk_106 : checkRange 27136 256=true := by decide +kernel
theorem cert_chunk_107 : checkRange 27392 256=true := by decide +kernel
theorem cert_chunk_108 : checkRange 27648 256=true := by decide +kernel
theorem cert_chunk_109 : checkRange 27904 256=true := by decide +kernel
theorem cert_chunk_110 : checkRange 28160 256=true := by decide +kernel
theorem cert_chunk_111 : checkRange 28416 256=true := by decide +kernel
theorem cert_chunk_112 : checkRange 28672 256=true := by decide +kernel
theorem cert_chunk_113 : checkRange 28928 256=true := by decide +kernel
theorem cert_chunk_114 : checkRange 29184 256=true := by decide +kernel
theorem cert_chunk_115 : checkRange 29440 256=true := by decide +kernel
theorem cert_chunk_116 : checkRange 29696 256=true := by decide +kernel
theorem cert_chunk_117 : checkRange 29952 256=true := by decide +kernel
theorem cert_chunk_118 : checkRange 30208 256=true := by decide +kernel
theorem cert_chunk_119 : checkRange 30464 256=true := by decide +kernel
theorem cert_chunk_120 : checkRange 30720 256=true := by decide +kernel
theorem cert_chunk_121 : checkRange 30976 256=true := by decide +kernel
theorem cert_chunk_122 : checkRange 31232 256=true := by decide +kernel
theorem cert_chunk_123 : checkRange 31488 256=true := by decide +kernel
theorem cert_chunk_124 : checkRange 31744 256=true := by decide +kernel
theorem cert_chunk_125 : checkRange 32000 256=true := by decide +kernel
theorem cert_chunk_126 : checkRange 32256 256=true := by decide +kernel
theorem cert_chunk_127 : checkRange 32512 256=true := by decide +kernel
theorem verified (m : ℕ) (hm : m < 2^15) : cert 15 neighbors marked m=true := by
  have hn : m < 32768 := hm
  let k := m/256
  have hk : k < 128 := by dsimp [k]; omega
  have hz : 256*k ≤ m ∧ m < 256*k+256 := by dsimp [k]; omega
  apply of_range (256*k) 256 m _ hz.1 hz.2
  by_cases hh64 : k < 64
  · by_cases hh32 : k < 32
    · by_cases hh16 : k < 16
      · by_cases hh8 : k < 8
        · by_cases hh4 : k < 4
          · by_cases hh2 : k < 2
            · by_cases hh1 : k < 1
              · have he : k = 0 := by omega
                rw [he]
                exact cert_chunk_0
              · have he : k = 1 := by omega
                rw [he]
                exact cert_chunk_1
            · by_cases hh3 : k < 3
              · have he : k = 2 := by omega
                rw [he]
                exact cert_chunk_2
              · have he : k = 3 := by omega
                rw [he]
                exact cert_chunk_3
          · by_cases hh6 : k < 6
            · by_cases hh5 : k < 5
              · have he : k = 4 := by omega
                rw [he]
                exact cert_chunk_4
              · have he : k = 5 := by omega
                rw [he]
                exact cert_chunk_5
            · by_cases hh7 : k < 7
              · have he : k = 6 := by omega
                rw [he]
                exact cert_chunk_6
              · have he : k = 7 := by omega
                rw [he]
                exact cert_chunk_7
        · by_cases hh12 : k < 12
          · by_cases hh10 : k < 10
            · by_cases hh9 : k < 9
              · have he : k = 8 := by omega
                rw [he]
                exact cert_chunk_8
              · have he : k = 9 := by omega
                rw [he]
                exact cert_chunk_9
            · by_cases hh11 : k < 11
              · have he : k = 10 := by omega
                rw [he]
                exact cert_chunk_10
              · have he : k = 11 := by omega
                rw [he]
                exact cert_chunk_11
          · by_cases hh14 : k < 14
            · by_cases hh13 : k < 13
              · have he : k = 12 := by omega
                rw [he]
                exact cert_chunk_12
              · have he : k = 13 := by omega
                rw [he]
                exact cert_chunk_13
            · by_cases hh15 : k < 15
              · have he : k = 14 := by omega
                rw [he]
                exact cert_chunk_14
              · have he : k = 15 := by omega
                rw [he]
                exact cert_chunk_15
      · by_cases hh24 : k < 24
        · by_cases hh20 : k < 20
          · by_cases hh18 : k < 18
            · by_cases hh17 : k < 17
              · have he : k = 16 := by omega
                rw [he]
                exact cert_chunk_16
              · have he : k = 17 := by omega
                rw [he]
                exact cert_chunk_17
            · by_cases hh19 : k < 19
              · have he : k = 18 := by omega
                rw [he]
                exact cert_chunk_18
              · have he : k = 19 := by omega
                rw [he]
                exact cert_chunk_19
          · by_cases hh22 : k < 22
            · by_cases hh21 : k < 21
              · have he : k = 20 := by omega
                rw [he]
                exact cert_chunk_20
              · have he : k = 21 := by omega
                rw [he]
                exact cert_chunk_21
            · by_cases hh23 : k < 23
              · have he : k = 22 := by omega
                rw [he]
                exact cert_chunk_22
              · have he : k = 23 := by omega
                rw [he]
                exact cert_chunk_23
        · by_cases hh28 : k < 28
          · by_cases hh26 : k < 26
            · by_cases hh25 : k < 25
              · have he : k = 24 := by omega
                rw [he]
                exact cert_chunk_24
              · have he : k = 25 := by omega
                rw [he]
                exact cert_chunk_25
            · by_cases hh27 : k < 27
              · have he : k = 26 := by omega
                rw [he]
                exact cert_chunk_26
              · have he : k = 27 := by omega
                rw [he]
                exact cert_chunk_27
          · by_cases hh30 : k < 30
            · by_cases hh29 : k < 29
              · have he : k = 28 := by omega
                rw [he]
                exact cert_chunk_28
              · have he : k = 29 := by omega
                rw [he]
                exact cert_chunk_29
            · by_cases hh31 : k < 31
              · have he : k = 30 := by omega
                rw [he]
                exact cert_chunk_30
              · have he : k = 31 := by omega
                rw [he]
                exact cert_chunk_31
    · by_cases hh48 : k < 48
      · by_cases hh40 : k < 40
        · by_cases hh36 : k < 36
          · by_cases hh34 : k < 34
            · by_cases hh33 : k < 33
              · have he : k = 32 := by omega
                rw [he]
                exact cert_chunk_32
              · have he : k = 33 := by omega
                rw [he]
                exact cert_chunk_33
            · by_cases hh35 : k < 35
              · have he : k = 34 := by omega
                rw [he]
                exact cert_chunk_34
              · have he : k = 35 := by omega
                rw [he]
                exact cert_chunk_35
          · by_cases hh38 : k < 38
            · by_cases hh37 : k < 37
              · have he : k = 36 := by omega
                rw [he]
                exact cert_chunk_36
              · have he : k = 37 := by omega
                rw [he]
                exact cert_chunk_37
            · by_cases hh39 : k < 39
              · have he : k = 38 := by omega
                rw [he]
                exact cert_chunk_38
              · have he : k = 39 := by omega
                rw [he]
                exact cert_chunk_39
        · by_cases hh44 : k < 44
          · by_cases hh42 : k < 42
            · by_cases hh41 : k < 41
              · have he : k = 40 := by omega
                rw [he]
                exact cert_chunk_40
              · have he : k = 41 := by omega
                rw [he]
                exact cert_chunk_41
            · by_cases hh43 : k < 43
              · have he : k = 42 := by omega
                rw [he]
                exact cert_chunk_42
              · have he : k = 43 := by omega
                rw [he]
                exact cert_chunk_43
          · by_cases hh46 : k < 46
            · by_cases hh45 : k < 45
              · have he : k = 44 := by omega
                rw [he]
                exact cert_chunk_44
              · have he : k = 45 := by omega
                rw [he]
                exact cert_chunk_45
            · by_cases hh47 : k < 47
              · have he : k = 46 := by omega
                rw [he]
                exact cert_chunk_46
              · have he : k = 47 := by omega
                rw [he]
                exact cert_chunk_47
      · by_cases hh56 : k < 56
        · by_cases hh52 : k < 52
          · by_cases hh50 : k < 50
            · by_cases hh49 : k < 49
              · have he : k = 48 := by omega
                rw [he]
                exact cert_chunk_48
              · have he : k = 49 := by omega
                rw [he]
                exact cert_chunk_49
            · by_cases hh51 : k < 51
              · have he : k = 50 := by omega
                rw [he]
                exact cert_chunk_50
              · have he : k = 51 := by omega
                rw [he]
                exact cert_chunk_51
          · by_cases hh54 : k < 54
            · by_cases hh53 : k < 53
              · have he : k = 52 := by omega
                rw [he]
                exact cert_chunk_52
              · have he : k = 53 := by omega
                rw [he]
                exact cert_chunk_53
            · by_cases hh55 : k < 55
              · have he : k = 54 := by omega
                rw [he]
                exact cert_chunk_54
              · have he : k = 55 := by omega
                rw [he]
                exact cert_chunk_55
        · by_cases hh60 : k < 60
          · by_cases hh58 : k < 58
            · by_cases hh57 : k < 57
              · have he : k = 56 := by omega
                rw [he]
                exact cert_chunk_56
              · have he : k = 57 := by omega
                rw [he]
                exact cert_chunk_57
            · by_cases hh59 : k < 59
              · have he : k = 58 := by omega
                rw [he]
                exact cert_chunk_58
              · have he : k = 59 := by omega
                rw [he]
                exact cert_chunk_59
          · by_cases hh62 : k < 62
            · by_cases hh61 : k < 61
              · have he : k = 60 := by omega
                rw [he]
                exact cert_chunk_60
              · have he : k = 61 := by omega
                rw [he]
                exact cert_chunk_61
            · by_cases hh63 : k < 63
              · have he : k = 62 := by omega
                rw [he]
                exact cert_chunk_62
              · have he : k = 63 := by omega
                rw [he]
                exact cert_chunk_63
  · by_cases hh96 : k < 96
    · by_cases hh80 : k < 80
      · by_cases hh72 : k < 72
        · by_cases hh68 : k < 68
          · by_cases hh66 : k < 66
            · by_cases hh65 : k < 65
              · have he : k = 64 := by omega
                rw [he]
                exact cert_chunk_64
              · have he : k = 65 := by omega
                rw [he]
                exact cert_chunk_65
            · by_cases hh67 : k < 67
              · have he : k = 66 := by omega
                rw [he]
                exact cert_chunk_66
              · have he : k = 67 := by omega
                rw [he]
                exact cert_chunk_67
          · by_cases hh70 : k < 70
            · by_cases hh69 : k < 69
              · have he : k = 68 := by omega
                rw [he]
                exact cert_chunk_68
              · have he : k = 69 := by omega
                rw [he]
                exact cert_chunk_69
            · by_cases hh71 : k < 71
              · have he : k = 70 := by omega
                rw [he]
                exact cert_chunk_70
              · have he : k = 71 := by omega
                rw [he]
                exact cert_chunk_71
        · by_cases hh76 : k < 76
          · by_cases hh74 : k < 74
            · by_cases hh73 : k < 73
              · have he : k = 72 := by omega
                rw [he]
                exact cert_chunk_72
              · have he : k = 73 := by omega
                rw [he]
                exact cert_chunk_73
            · by_cases hh75 : k < 75
              · have he : k = 74 := by omega
                rw [he]
                exact cert_chunk_74
              · have he : k = 75 := by omega
                rw [he]
                exact cert_chunk_75
          · by_cases hh78 : k < 78
            · by_cases hh77 : k < 77
              · have he : k = 76 := by omega
                rw [he]
                exact cert_chunk_76
              · have he : k = 77 := by omega
                rw [he]
                exact cert_chunk_77
            · by_cases hh79 : k < 79
              · have he : k = 78 := by omega
                rw [he]
                exact cert_chunk_78
              · have he : k = 79 := by omega
                rw [he]
                exact cert_chunk_79
      · by_cases hh88 : k < 88
        · by_cases hh84 : k < 84
          · by_cases hh82 : k < 82
            · by_cases hh81 : k < 81
              · have he : k = 80 := by omega
                rw [he]
                exact cert_chunk_80
              · have he : k = 81 := by omega
                rw [he]
                exact cert_chunk_81
            · by_cases hh83 : k < 83
              · have he : k = 82 := by omega
                rw [he]
                exact cert_chunk_82
              · have he : k = 83 := by omega
                rw [he]
                exact cert_chunk_83
          · by_cases hh86 : k < 86
            · by_cases hh85 : k < 85
              · have he : k = 84 := by omega
                rw [he]
                exact cert_chunk_84
              · have he : k = 85 := by omega
                rw [he]
                exact cert_chunk_85
            · by_cases hh87 : k < 87
              · have he : k = 86 := by omega
                rw [he]
                exact cert_chunk_86
              · have he : k = 87 := by omega
                rw [he]
                exact cert_chunk_87
        · by_cases hh92 : k < 92
          · by_cases hh90 : k < 90
            · by_cases hh89 : k < 89
              · have he : k = 88 := by omega
                rw [he]
                exact cert_chunk_88
              · have he : k = 89 := by omega
                rw [he]
                exact cert_chunk_89
            · by_cases hh91 : k < 91
              · have he : k = 90 := by omega
                rw [he]
                exact cert_chunk_90
              · have he : k = 91 := by omega
                rw [he]
                exact cert_chunk_91
          · by_cases hh94 : k < 94
            · by_cases hh93 : k < 93
              · have he : k = 92 := by omega
                rw [he]
                exact cert_chunk_92
              · have he : k = 93 := by omega
                rw [he]
                exact cert_chunk_93
            · by_cases hh95 : k < 95
              · have he : k = 94 := by omega
                rw [he]
                exact cert_chunk_94
              · have he : k = 95 := by omega
                rw [he]
                exact cert_chunk_95
    · by_cases hh112 : k < 112
      · by_cases hh104 : k < 104
        · by_cases hh100 : k < 100
          · by_cases hh98 : k < 98
            · by_cases hh97 : k < 97
              · have he : k = 96 := by omega
                rw [he]
                exact cert_chunk_96
              · have he : k = 97 := by omega
                rw [he]
                exact cert_chunk_97
            · by_cases hh99 : k < 99
              · have he : k = 98 := by omega
                rw [he]
                exact cert_chunk_98
              · have he : k = 99 := by omega
                rw [he]
                exact cert_chunk_99
          · by_cases hh102 : k < 102
            · by_cases hh101 : k < 101
              · have he : k = 100 := by omega
                rw [he]
                exact cert_chunk_100
              · have he : k = 101 := by omega
                rw [he]
                exact cert_chunk_101
            · by_cases hh103 : k < 103
              · have he : k = 102 := by omega
                rw [he]
                exact cert_chunk_102
              · have he : k = 103 := by omega
                rw [he]
                exact cert_chunk_103
        · by_cases hh108 : k < 108
          · by_cases hh106 : k < 106
            · by_cases hh105 : k < 105
              · have he : k = 104 := by omega
                rw [he]
                exact cert_chunk_104
              · have he : k = 105 := by omega
                rw [he]
                exact cert_chunk_105
            · by_cases hh107 : k < 107
              · have he : k = 106 := by omega
                rw [he]
                exact cert_chunk_106
              · have he : k = 107 := by omega
                rw [he]
                exact cert_chunk_107
          · by_cases hh110 : k < 110
            · by_cases hh109 : k < 109
              · have he : k = 108 := by omega
                rw [he]
                exact cert_chunk_108
              · have he : k = 109 := by omega
                rw [he]
                exact cert_chunk_109
            · by_cases hh111 : k < 111
              · have he : k = 110 := by omega
                rw [he]
                exact cert_chunk_110
              · have he : k = 111 := by omega
                rw [he]
                exact cert_chunk_111
      · by_cases hh120 : k < 120
        · by_cases hh116 : k < 116
          · by_cases hh114 : k < 114
            · by_cases hh113 : k < 113
              · have he : k = 112 := by omega
                rw [he]
                exact cert_chunk_112
              · have he : k = 113 := by omega
                rw [he]
                exact cert_chunk_113
            · by_cases hh115 : k < 115
              · have he : k = 114 := by omega
                rw [he]
                exact cert_chunk_114
              · have he : k = 115 := by omega
                rw [he]
                exact cert_chunk_115
          · by_cases hh118 : k < 118
            · by_cases hh117 : k < 117
              · have he : k = 116 := by omega
                rw [he]
                exact cert_chunk_116
              · have he : k = 117 := by omega
                rw [he]
                exact cert_chunk_117
            · by_cases hh119 : k < 119
              · have he : k = 118 := by omega
                rw [he]
                exact cert_chunk_118
              · have he : k = 119 := by omega
                rw [he]
                exact cert_chunk_119
        · by_cases hh124 : k < 124
          · by_cases hh122 : k < 122
            · by_cases hh121 : k < 121
              · have he : k = 120 := by omega
                rw [he]
                exact cert_chunk_120
              · have he : k = 121 := by omega
                rw [he]
                exact cert_chunk_121
            · by_cases hh123 : k < 123
              · have he : k = 122 := by omega
                rw [he]
                exact cert_chunk_122
              · have he : k = 123 := by omega
                rw [he]
                exact cert_chunk_123
          · by_cases hh126 : k < 126
            · by_cases hh125 : k < 125
              · have he : k = 124 := by omega
                rw [he]
                exact cert_chunk_124
              · have he : k = 125 := by omega
                rw [he]
                exact cert_chunk_125
            · by_cases hh127 : k < 127
              · have he : k = 126 := by omega
                rw [he]
                exact cert_chunk_126
              · have he : k = 127 := by omega
                rw [he]
                exact cert_chunk_127
theorem is_connected (m : ℕ) (hm : m < 2^15) :
    (graph.induce (decode 15 m : Set (Fin 15))).Connected ↔ marked m=true :=
  classified 15 graph neighbors marked (fun _ _ => Iff.rfl) (by decide +kernel) verified m hm
end CoreCut1491
end

theorem cut_three_ear_connected_mask_certificate (m : ℕ) (hm : m < 2^15) :
    (cut_three_ear_subdivision_core.induce (CoreCut1491.decode 15 m : Set (Fin 15))).Connected ↔ CoreCut1491.marked m=true := by exact CoreCut1491.is_connected m hm
