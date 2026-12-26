import NDCSGeneral.BinomialTailData
namespace NDCSGeneral
namespace BinomialTail
open NDCS Finset CertStep GridCert SquarefreeGrid Real
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem momBound0 : momentProduct 3 (List.replicate 198 (48611,48611))≤(1058898:ℝ)/1000000 := by
  apply blockMoment_bound 48611 198 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound1 : momentProduct 3 (List.replicate 194 (50726,50726))≤(1055192:ℝ)/1000000 := by
  apply blockMoment_bound 50726 194 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound2 : momentProduct 3 (List.replicate 194 (52842,52842))≤(1052917:ℝ)/1000000 := by
  apply blockMoment_bound 52842 194 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound3 : momentProduct 3 (List.replicate 201 (54957,54957))≤(1052711:ℝ)/1000000 := by
  apply blockMoment_bound 54957 201 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound4 : momentProduct 3 (List.replicate 197 (57073,57073))≤(1049665:ℝ)/1000000 := by
  apply blockMoment_bound 57073 197 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound5 : momentProduct 3 (List.replicate 184 (59189,59189))≤(1044607:ℝ)/1000000 := by
  apply blockMoment_bound 59189 184 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound6 : momentProduct 3 (List.replicate 188 (61304,61304))≤(1043990:ℝ)/1000000 := by
  apply blockMoment_bound 61304 188 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound7 : momentProduct 3 (List.replicate 186 (63420,63420))≤(1042025:ℝ)/1000000 := by
  apply blockMoment_bound 63420 186 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound8 : momentProduct 3 (List.replicate 739 (65536,65536))≤(1172861:ℝ)/1000000 := by
  apply blockMoment_bound 65536 739 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound9 : momentProduct 3 (List.replicate 728 (73728,73728))≤(1149637:ℝ)/1000000 := by
  apply blockMoment_bound 73728 728 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound10 : momentProduct 3 (List.replicate 718 (81920,81920))≤(1131627:ℝ)/1000000 := by
  apply blockMoment_bound 81920 718 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound11 : momentProduct 3 (List.replicate 712 (90112,90112))≤(1117831:ℝ)/1000000 := by
  apply blockMoment_bound 90112 712 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound12 : momentProduct 3 (List.replicate 712 (98304,98304))≤(1107437:ℝ)/1000000 := by
  apply blockMoment_bound 98304 712 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound13 : momentProduct 3 (List.replicate 695 (106496,106496))≤(1096245:ℝ)/1000000 := by
  apply blockMoment_bound 106496 695 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound14 : momentProduct 3 (List.replicate 708 (114688,114688))≤(1090784:ℝ)/1000000 := by
  apply blockMoment_bound 114688 708 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound15 : momentProduct 3 (List.replicate 697 (122880,122880))≤(1083079:ℝ)/1000000 := by
  apply blockMoment_bound 122880 697 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound16 : momentProduct 3 (List.replicate 1380 (131072,131072))≤(1160412:ℝ)/1000000 := by
  apply blockMoment_bound 131072 1380 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound17 : momentProduct 3 (List.replicate 1368 (147456,147456))≤(1139910:ℝ)/1000000 := by
  apply blockMoment_bound 147456 1368 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound18 : momentProduct 3 (List.replicate 1358 (163840,163840))≤(1123996:ℝ)/1000000 := by
  apply blockMoment_bound 163840 1358 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound19 : momentProduct 3 (List.replicate 1347 (180224,180224))≤(1111074:ℝ)/1000000 := by
  apply blockMoment_bound 180224 1347 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound20 : momentProduct 3 (List.replicate 1341 (196608,196608))≤(1100830:ℝ)/1000000 := by
  apply blockMoment_bound 196608 1341 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound21 : momentProduct 3 (List.replicate 1334 (212992,212992))≤(1092172:ℝ)/1000000 := by
  apply blockMoment_bound 212992 1334 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound22 : momentProduct 3 (List.replicate 1316 (229376,229376))≤(1084077:ℝ)/1000000 := by
  apply blockMoment_bound 229376 1316 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound23 : momentProduct 3 (List.replicate 1305 (245760,245760))≤(1077549:ℝ)/1000000 := by
  apply blockMoment_bound 245760 1305 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound24 : momentProduct 3 (List.replicate 2607 (262144,262144))≤(1150797:ℝ)/1000000 := by
  apply blockMoment_bound 262144 2607 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound25 : momentProduct 3 (List.replicate 2616 (294912,294912))≤(1133330:ℝ)/1000000 := by
  apply blockMoment_bound 294912 2616 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound26 : momentProduct 3 (List.replicate 2566 (327680,327680))≤(1116713:ℝ)/1000000 := by
  apply blockMoment_bound 327680 2566 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound27 : momentProduct 3 (List.replicate 2546 (360448,360448))≤(1104624:ℝ)/1000000 := by
  apply blockMoment_bound 360448 2546 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound28 : momentProduct 3 (List.replicate 2516 (393216,393216))≤(1094267:ℝ)/1000000 := by
  apply blockMoment_bound 393216 2516 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound29 : momentProduct 3 (List.replicate 2517 (425984,425984))≤(1086708:ℝ)/1000000 := by
  apply blockMoment_bound 425984 2517 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound30 : momentProduct 3 (List.replicate 2515 (458752,458752))≤(1080175:ℝ)/1000000 := by
  apply blockMoment_bound 458752 2515 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound31 : momentProduct 3 (List.replicate 2507 (491520,491520))≤(1074363:ℝ)/1000000 := by
  apply blockMoment_bound 491520 2507 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound32 : momentProduct 3 (List.replicate 4950 (524288,524288))≤(1142574:ℝ)/1000000 := by
  apply blockMoment_bound 524288 4950 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound33 : momentProduct 3 (List.replicate 4888 (589824,589824))≤(1123974:ℝ)/1000000 := by
  apply blockMoment_bound 589824 4888 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound34 : momentProduct 3 (List.replicate 4868 (655360,655360))≤(1110349:ℝ)/1000000 := by
  apply blockMoment_bound 655360 4868 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound35 : momentProduct 3 (List.replicate 4850 (720896,720896))≤(1099381:ℝ)/1000000 := by
  apply blockMoment_bound 720896 4850 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound36 : momentProduct 3 (List.replicate 4817 (786432,786432))≤(1090041:ℝ)/1000000 := by
  apply blockMoment_bound 786432 4817 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound37 : momentProduct 3 (List.replicate 4784 (851968,851968))≤(1082207:ℝ)/1000000 := by
  apply blockMoment_bound 851968 4784 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound38 : momentProduct 3 (List.replicate 4732 (917504,917504))≤(1075228:ℝ)/1000000 := by
  apply blockMoment_bound 917504 4732 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound39 : momentProduct 3 (List.replicate 4746 (983040,983040))≤(1070235:ℝ)/1000000 := by
  apply blockMoment_bound 983040 4746 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound40 : momentProduct 3 (List.replicate 9440 (1048576,1048576))≤(1135464:ℝ)/1000000 := by
  apply blockMoment_bound 1048576 9440 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound41 : momentProduct 3 (List.replicate 9321 (1179648,1179648))≤(1117835:ℝ)/1000000 := by
  apply blockMoment_bound 1179648 9321 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound42 : momentProduct 3 (List.replicate 9270 (1310720,1310720))≤(1104765:ℝ)/1000000 := by
  apply blockMoment_bound 1310720 9270 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound43 : momentProduct 3 (List.replicate 9212 (1441792,1441792))≤(1094124:ℝ)/1000000 := by
  apply blockMoment_bound 1441792 9212 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound44 : momentProduct 3 (List.replicate 9145 (1572864,1572864))≤(1085257:ℝ)/1000000 := by
  apply blockMoment_bound 1572864 9145 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound45 : momentProduct 3 (List.replicate 9111 (1703936,1703936))≤(1078112:ℝ)/1000000 := by
  apply blockMoment_bound 1703936 9111 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound46 : momentProduct 3 (List.replicate 9081 (1835008,1835008))≤(1072063:ℝ)/1000000 := by
  apply blockMoment_bound 1835008 9081 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound47 : momentProduct 3 (List.replicate 9006 (1966080,1966080))≤(1066507:ℝ)/1000000 := by
  apply blockMoment_bound 1966080 9006 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound48 : momentProduct 3 (List.replicate 17903 (2097152,2097152))≤(1127968:ℝ)/1000000 := by
  apply blockMoment_bound 2097152 17903 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound49 : momentProduct 3 (List.replicate 17794 (2359296,2359296))≤(1112147:ℝ)/1000000 := by
  apply blockMoment_bound 2359296 17794 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound50 : momentProduct 3 (List.replicate 17706 (2621440,2621440))≤(1099795:ℝ)/1000000 := by
  apply blockMoment_bound 2621440 17706 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound51 : momentProduct 3 (List.replicate 17535 (2883584,2883584))≤(1089360:ℝ)/1000000 := by
  apply blockMoment_bound 2883584 17535 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound52 : momentProduct 3 (List.replicate 17520 (3145728,3145728))≤(1081507:ℝ)/1000000 := by
  apply blockMoment_bound 3145728 17520 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound53 : momentProduct 3 (List.replicate 17309 (3407872,3407872))≤(1074039:ℝ)/1000000 := by
  apply blockMoment_bound 3407872 17309 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound54 : momentProduct 3 (List.replicate 17359 (3670016,3670016))≤(1068756:ℝ)/1000000 := by
  apply blockMoment_bound 3670016 17359 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound55 : momentProduct 3 (List.replicate 17210 (3932160,3932160))≤(1063442:ℝ)/1000000 := by
  apply blockMoment_bound 3932160 17210 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound56 : momentProduct 3 (List.replicate 34230 (4194304,4194304))≤(1121962:ℝ)/1000000 := by
  apply blockMoment_bound 4194304 34230 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound57 : momentProduct 3 (List.replicate 34018 (4718592,4718592))≤(1106911:ℝ)/1000000 := by
  apply blockMoment_bound 4718592 34018 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound58 : momentProduct 3 (List.replicate 33711 (5242880,5242880))≤(1094753:ℝ)/1000000 := by
  apply blockMoment_bound 5242880 33711 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound59 : momentProduct 3 (List.replicate 33596 (5767168,5767168))≤(1085428:ℝ)/1000000 := by
  apply blockMoment_bound 5767168 33596 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound60 : momentProduct 3 (List.replicate 33379 (6291456,6291456))≤(1077479:ℝ)/1000000 := by
  apply blockMoment_bound 6291456 33379 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound61 : momentProduct 3 (List.replicate 33296 (6815744,6815744))≤(1071101:ℝ)/1000000 := by
  apply blockMoment_bound 6815744 33296 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound62 : momentProduct 3 (List.replicate 33075 (7340032,7340032))≤(1065385:ℝ)/1000000 := by
  apply blockMoment_bound 7340032 33075 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound63 : momentProduct 3 (List.replicate 32911 (7864320,7864320))≤(1060567:ℝ)/1000000 := by
  apply blockMoment_bound 7864320 32911 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound64 : momentProduct 3 (List.replicate 65523 (8388608,8388608))≤(1116399:ℝ)/1000000 := by
  apply blockMoment_bound 8388608 65523 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound65 : momentProduct 3 (List.replicate 65030 (9437184,9437184))≤(1101925:ℝ)/1000000 := by
  apply blockMoment_bound 9437184 65030 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound66 : momentProduct 3 (List.replicate 64685 (10485760,10485760))≤(1090715:ℝ)/1000000 := by
  apply blockMoment_bound 10485760 64685 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound67 : momentProduct 3 (List.replicate 64348 (11534336,11534336))≤(1081650:ℝ)/1000000 := by
  apply blockMoment_bound 11534336 64348 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound68 : momentProduct 3 (List.replicate 63893 (12582912,12582912))≤(1074018:ℝ)/1000000 := by
  apply blockMoment_bound 12582912 63893 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound69 : momentProduct 3 (List.replicate 63709 (13631488,13631488))≤(1067907:ℝ)/1000000 := by
  apply blockMoment_bound 13631488 63709 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound70 : momentProduct 3 (List.replicate 63382 (14680064,14680064))≤(1062554:ℝ)/1000000 := by
  apply blockMoment_bound 14680064 63382 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound71 : momentProduct 3 (List.replicate 63138 (15728640,15728640))≤(1058018:ℝ)/1000000 := by
  apply blockMoment_bound 15728640 63138 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound72 : momentProduct 3 (List.replicate 125698 (16777216,16777216))≤(1111360:ℝ)/1000000 := by
  apply blockMoment_bound 16777216 125698 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound73 : momentProduct 3 (List.replicate 124661 (18874368,18874368))≤(1097468:ℝ)/1000000 := by
  apply blockMoment_bound 18874368 124661 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound74 : momentProduct 3 (List.replicate 124083 (20971520,20971520))≤(1086832:ℝ)/1000000 := by
  apply blockMoment_bound 20971520 124083 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound75 : momentProduct 3 (List.replicate 123348 (23068672,23068672))≤(1078111:ℝ)/1000000 := by
  apply blockMoment_bound 23068672 123348 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound76 : momentProduct 3 (List.replicate 122755 (25165824,25165824))≤(1070990:ℝ)/1000000 := by
  apply blockMoment_bound 25165824 122755 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound77 : momentProduct 3 (List.replicate 122229 (27262976,27262976))≤(1065042:ℝ)/1000000 := by
  apply blockMoment_bound 27262976 122229 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound78 : momentProduct 3 (List.replicate 121739 (29360128,29360128))≤(1059992:ℝ)/1000000 := by
  apply blockMoment_bound 29360128 121739 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem momBound79 : momentProduct 3 (List.replicate 121305 (31457280,31457280))≤(1055664:ℝ)/1000000 := by
  apply blockMoment_bound 31457280 121305 (by decide)
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem chunkMom0 : momentProduct 3 (blockStages chunk0)≤(19920:ℝ)/10000 := by
  have hbase : momentProduct 3 (blockStages [])≤1 := by simp [blockStages,momentProduct]
  have h9 := blockMoment_cons_le ⟨73728,81920,728⟩ [] _ _ momBound9 hbase
  have h8 := blockMoment_cons_le ⟨65536,73728,739⟩ [⟨73728,81920,728⟩] _ _ momBound8 h9
  have h7 := blockMoment_cons_le ⟨63420,65536,186⟩ [⟨65536,73728,739⟩, ⟨73728,81920,728⟩] _ _ momBound7 h8
  have h6 := blockMoment_cons_le ⟨61304,63420,188⟩ [⟨63420,65536,186⟩, ⟨65536,73728,739⟩, ⟨73728,81920,728⟩] _ _ momBound6 h7
  have h5 := blockMoment_cons_le ⟨59189,61304,184⟩ [⟨61304,63420,188⟩, ⟨63420,65536,186⟩, ⟨65536,73728,739⟩, ⟨73728,81920,728⟩] _ _ momBound5 h6
  have h4 := blockMoment_cons_le ⟨57073,59189,197⟩ [⟨59189,61304,184⟩, ⟨61304,63420,188⟩, ⟨63420,65536,186⟩, ⟨65536,73728,739⟩, ⟨73728,81920,728⟩] _ _ momBound4 h5
  have h3 := blockMoment_cons_le ⟨54957,57073,201⟩ [⟨57073,59189,197⟩, ⟨59189,61304,184⟩, ⟨61304,63420,188⟩, ⟨63420,65536,186⟩, ⟨65536,73728,739⟩, ⟨73728,81920,728⟩] _ _ momBound3 h4
  have h2 := blockMoment_cons_le ⟨52842,54957,194⟩ [⟨54957,57073,201⟩, ⟨57073,59189,197⟩, ⟨59189,61304,184⟩, ⟨61304,63420,188⟩, ⟨63420,65536,186⟩, ⟨65536,73728,739⟩, ⟨73728,81920,728⟩] _ _ momBound2 h3
  have h1 := blockMoment_cons_le ⟨50726,52842,194⟩ [⟨52842,54957,194⟩, ⟨54957,57073,201⟩, ⟨57073,59189,197⟩, ⟨59189,61304,184⟩, ⟨61304,63420,188⟩, ⟨63420,65536,186⟩, ⟨65536,73728,739⟩, ⟨73728,81920,728⟩] _ _ momBound1 h2
  have h0 := blockMoment_cons_le ⟨48611,50726,198⟩ [⟨50726,52842,194⟩, ⟨52842,54957,194⟩, ⟨54957,57073,201⟩, ⟨57073,59189,197⟩, ⟨59189,61304,184⟩, ⟨61304,63420,188⟩, ⟨63420,65536,186⟩, ⟨65536,73728,739⟩, ⟨73728,81920,728⟩] _ _ momBound0 h1
  change momentProduct 3 (blockStages chunk0)≤_ at h0
  norm_num at h0 ⊢
  linarith
theorem chunkMom1 : momentProduct 3 (blockStages chunk1)≤(29971:ℝ)/10000 := by
  have hbase : momentProduct 3 (blockStages [])≤1 := by simp [blockStages,momentProduct]
  have h19 := blockMoment_cons_le ⟨180224,196608,1347⟩ [] _ _ momBound19 hbase
  have h18 := blockMoment_cons_le ⟨163840,180224,1358⟩ [⟨180224,196608,1347⟩] _ _ momBound18 h19
  have h17 := blockMoment_cons_le ⟨147456,163840,1368⟩ [⟨163840,180224,1358⟩, ⟨180224,196608,1347⟩] _ _ momBound17 h18
  have h16 := blockMoment_cons_le ⟨131072,147456,1380⟩ [⟨147456,163840,1368⟩, ⟨163840,180224,1358⟩, ⟨180224,196608,1347⟩] _ _ momBound16 h17
  have h15 := blockMoment_cons_le ⟨122880,131072,697⟩ [⟨131072,147456,1380⟩, ⟨147456,163840,1368⟩, ⟨163840,180224,1358⟩, ⟨180224,196608,1347⟩] _ _ momBound15 h16
  have h14 := blockMoment_cons_le ⟨114688,122880,708⟩ [⟨122880,131072,697⟩, ⟨131072,147456,1380⟩, ⟨147456,163840,1368⟩, ⟨163840,180224,1358⟩, ⟨180224,196608,1347⟩] _ _ momBound14 h15
  have h13 := blockMoment_cons_le ⟨106496,114688,695⟩ [⟨114688,122880,708⟩, ⟨122880,131072,697⟩, ⟨131072,147456,1380⟩, ⟨147456,163840,1368⟩, ⟨163840,180224,1358⟩, ⟨180224,196608,1347⟩] _ _ momBound13 h14
  have h12 := blockMoment_cons_le ⟨98304,106496,712⟩ [⟨106496,114688,695⟩, ⟨114688,122880,708⟩, ⟨122880,131072,697⟩, ⟨131072,147456,1380⟩, ⟨147456,163840,1368⟩, ⟨163840,180224,1358⟩, ⟨180224,196608,1347⟩] _ _ momBound12 h13
  have h11 := blockMoment_cons_le ⟨90112,98304,712⟩ [⟨98304,106496,712⟩, ⟨106496,114688,695⟩, ⟨114688,122880,708⟩, ⟨122880,131072,697⟩, ⟨131072,147456,1380⟩, ⟨147456,163840,1368⟩, ⟨163840,180224,1358⟩, ⟨180224,196608,1347⟩] _ _ momBound11 h12
  have h10 := blockMoment_cons_le ⟨81920,90112,718⟩ [⟨90112,98304,712⟩, ⟨98304,106496,712⟩, ⟨106496,114688,695⟩, ⟨114688,122880,708⟩, ⟨122880,131072,697⟩, ⟨131072,147456,1380⟩, ⟨147456,163840,1368⟩, ⟨163840,180224,1358⟩, ⟨180224,196608,1347⟩] _ _ momBound10 h11
  change momentProduct 3 (blockStages chunk1)≤_ at h10
  norm_num at h10 ⊢
  linarith
theorem chunkMom2 : momentProduct 3 (blockStages chunk2)≤(26870:ℝ)/10000 := by
  have hbase : momentProduct 3 (blockStages [])≤1 := by simp [blockStages,momentProduct]
  have h29 := blockMoment_cons_le ⟨425984,458752,2517⟩ [] _ _ momBound29 hbase
  have h28 := blockMoment_cons_le ⟨393216,425984,2516⟩ [⟨425984,458752,2517⟩] _ _ momBound28 h29
  have h27 := blockMoment_cons_le ⟨360448,393216,2546⟩ [⟨393216,425984,2516⟩, ⟨425984,458752,2517⟩] _ _ momBound27 h28
  have h26 := blockMoment_cons_le ⟨327680,360448,2566⟩ [⟨360448,393216,2546⟩, ⟨393216,425984,2516⟩, ⟨425984,458752,2517⟩] _ _ momBound26 h27
  have h25 := blockMoment_cons_le ⟨294912,327680,2616⟩ [⟨327680,360448,2566⟩, ⟨360448,393216,2546⟩, ⟨393216,425984,2516⟩, ⟨425984,458752,2517⟩] _ _ momBound25 h26
  have h24 := blockMoment_cons_le ⟨262144,294912,2607⟩ [⟨294912,327680,2616⟩, ⟨327680,360448,2566⟩, ⟨360448,393216,2546⟩, ⟨393216,425984,2516⟩, ⟨425984,458752,2517⟩] _ _ momBound24 h25
  have h23 := blockMoment_cons_le ⟨245760,262144,1305⟩ [⟨262144,294912,2607⟩, ⟨294912,327680,2616⟩, ⟨327680,360448,2566⟩, ⟨360448,393216,2546⟩, ⟨393216,425984,2516⟩, ⟨425984,458752,2517⟩] _ _ momBound23 h24
  have h22 := blockMoment_cons_le ⟨229376,245760,1316⟩ [⟨245760,262144,1305⟩, ⟨262144,294912,2607⟩, ⟨294912,327680,2616⟩, ⟨327680,360448,2566⟩, ⟨360448,393216,2546⟩, ⟨393216,425984,2516⟩, ⟨425984,458752,2517⟩] _ _ momBound22 h23
  have h21 := blockMoment_cons_le ⟨212992,229376,1334⟩ [⟨229376,245760,1316⟩, ⟨245760,262144,1305⟩, ⟨262144,294912,2607⟩, ⟨294912,327680,2616⟩, ⟨327680,360448,2566⟩, ⟨360448,393216,2546⟩, ⟨393216,425984,2516⟩, ⟨425984,458752,2517⟩] _ _ momBound21 h22
  have h20 := blockMoment_cons_le ⟨196608,212992,1341⟩ [⟨212992,229376,1334⟩, ⟨229376,245760,1316⟩, ⟨245760,262144,1305⟩, ⟨262144,294912,2607⟩, ⟨294912,327680,2616⟩, ⟨327680,360448,2566⟩, ⟨360448,393216,2546⟩, ⟨393216,425984,2516⟩, ⟨425984,458752,2517⟩] _ _ momBound20 h21
  change momentProduct 3 (blockStages chunk2)≤_ at h20
  norm_num at h20 ⊢
  linarith
theorem chunkMom3 : momentProduct 3 (blockStages chunk3)≤(24696:ℝ)/10000 := by
  have hbase : momentProduct 3 (blockStages [])≤1 := by simp [blockStages,momentProduct]
  have h39 := blockMoment_cons_le ⟨983040,1048576,4746⟩ [] _ _ momBound39 hbase
  have h38 := blockMoment_cons_le ⟨917504,983040,4732⟩ [⟨983040,1048576,4746⟩] _ _ momBound38 h39
  have h37 := blockMoment_cons_le ⟨851968,917504,4784⟩ [⟨917504,983040,4732⟩, ⟨983040,1048576,4746⟩] _ _ momBound37 h38
  have h36 := blockMoment_cons_le ⟨786432,851968,4817⟩ [⟨851968,917504,4784⟩, ⟨917504,983040,4732⟩, ⟨983040,1048576,4746⟩] _ _ momBound36 h37
  have h35 := blockMoment_cons_le ⟨720896,786432,4850⟩ [⟨786432,851968,4817⟩, ⟨851968,917504,4784⟩, ⟨917504,983040,4732⟩, ⟨983040,1048576,4746⟩] _ _ momBound35 h36
  have h34 := blockMoment_cons_le ⟨655360,720896,4868⟩ [⟨720896,786432,4850⟩, ⟨786432,851968,4817⟩, ⟨851968,917504,4784⟩, ⟨917504,983040,4732⟩, ⟨983040,1048576,4746⟩] _ _ momBound34 h35
  have h33 := blockMoment_cons_le ⟨589824,655360,4888⟩ [⟨655360,720896,4868⟩, ⟨720896,786432,4850⟩, ⟨786432,851968,4817⟩, ⟨851968,917504,4784⟩, ⟨917504,983040,4732⟩, ⟨983040,1048576,4746⟩] _ _ momBound33 h34
  have h32 := blockMoment_cons_le ⟨524288,589824,4950⟩ [⟨589824,655360,4888⟩, ⟨655360,720896,4868⟩, ⟨720896,786432,4850⟩, ⟨786432,851968,4817⟩, ⟨851968,917504,4784⟩, ⟨917504,983040,4732⟩, ⟨983040,1048576,4746⟩] _ _ momBound32 h33
  have h31 := blockMoment_cons_le ⟨491520,524288,2507⟩ [⟨524288,589824,4950⟩, ⟨589824,655360,4888⟩, ⟨655360,720896,4868⟩, ⟨720896,786432,4850⟩, ⟨786432,851968,4817⟩, ⟨851968,917504,4784⟩, ⟨917504,983040,4732⟩, ⟨983040,1048576,4746⟩] _ _ momBound31 h32
  have h30 := blockMoment_cons_le ⟨458752,491520,2515⟩ [⟨491520,524288,2507⟩, ⟨524288,589824,4950⟩, ⟨589824,655360,4888⟩, ⟨655360,720896,4868⟩, ⟨720896,786432,4850⟩, ⟨786432,851968,4817⟩, ⟨851968,917504,4784⟩, ⟨917504,983040,4732⟩, ⟨983040,1048576,4746⟩] _ _ momBound30 h31
  change momentProduct 3 (blockStages chunk3)≤_ at h30
  norm_num at h30 ⊢
  linarith
theorem chunkMom4 : momentProduct 3 (blockStages chunk4)≤(25748:ℝ)/10000 := by
  have hbase : momentProduct 3 (blockStages [])≤1 := by simp [blockStages,momentProduct]
  have h49 := blockMoment_cons_le ⟨2359296,2621440,17794⟩ [] _ _ momBound49 hbase
  have h48 := blockMoment_cons_le ⟨2097152,2359296,17903⟩ [⟨2359296,2621440,17794⟩] _ _ momBound48 h49
  have h47 := blockMoment_cons_le ⟨1966080,2097152,9006⟩ [⟨2097152,2359296,17903⟩, ⟨2359296,2621440,17794⟩] _ _ momBound47 h48
  have h46 := blockMoment_cons_le ⟨1835008,1966080,9081⟩ [⟨1966080,2097152,9006⟩, ⟨2097152,2359296,17903⟩, ⟨2359296,2621440,17794⟩] _ _ momBound46 h47
  have h45 := blockMoment_cons_le ⟨1703936,1835008,9111⟩ [⟨1835008,1966080,9081⟩, ⟨1966080,2097152,9006⟩, ⟨2097152,2359296,17903⟩, ⟨2359296,2621440,17794⟩] _ _ momBound45 h46
  have h44 := blockMoment_cons_le ⟨1572864,1703936,9145⟩ [⟨1703936,1835008,9111⟩, ⟨1835008,1966080,9081⟩, ⟨1966080,2097152,9006⟩, ⟨2097152,2359296,17903⟩, ⟨2359296,2621440,17794⟩] _ _ momBound44 h45
  have h43 := blockMoment_cons_le ⟨1441792,1572864,9212⟩ [⟨1572864,1703936,9145⟩, ⟨1703936,1835008,9111⟩, ⟨1835008,1966080,9081⟩, ⟨1966080,2097152,9006⟩, ⟨2097152,2359296,17903⟩, ⟨2359296,2621440,17794⟩] _ _ momBound43 h44
  have h42 := blockMoment_cons_le ⟨1310720,1441792,9270⟩ [⟨1441792,1572864,9212⟩, ⟨1572864,1703936,9145⟩, ⟨1703936,1835008,9111⟩, ⟨1835008,1966080,9081⟩, ⟨1966080,2097152,9006⟩, ⟨2097152,2359296,17903⟩, ⟨2359296,2621440,17794⟩] _ _ momBound42 h43
  have h41 := blockMoment_cons_le ⟨1179648,1310720,9321⟩ [⟨1310720,1441792,9270⟩, ⟨1441792,1572864,9212⟩, ⟨1572864,1703936,9145⟩, ⟨1703936,1835008,9111⟩, ⟨1835008,1966080,9081⟩, ⟨1966080,2097152,9006⟩, ⟨2097152,2359296,17903⟩, ⟨2359296,2621440,17794⟩] _ _ momBound41 h42
  have h40 := blockMoment_cons_le ⟨1048576,1179648,9440⟩ [⟨1179648,1310720,9321⟩, ⟨1310720,1441792,9270⟩, ⟨1441792,1572864,9212⟩, ⟨1572864,1703936,9145⟩, ⟨1703936,1835008,9111⟩, ⟨1835008,1966080,9081⟩, ⟨1966080,2097152,9006⟩, ⟨2097152,2359296,17903⟩, ⟨2359296,2621440,17794⟩] _ _ momBound40 h41
  change momentProduct 3 (blockStages chunk4)≤_ at h40
  norm_num at h40 ⊢
  linarith
theorem chunkMom5 : momentProduct 3 (blockStages chunk5)≤(23342:ℝ)/10000 := by
  have hbase : momentProduct 3 (blockStages [])≤1 := by simp [blockStages,momentProduct]
  have h59 := blockMoment_cons_le ⟨5767168,6291456,33596⟩ [] _ _ momBound59 hbase
  have h58 := blockMoment_cons_le ⟨5242880,5767168,33711⟩ [⟨5767168,6291456,33596⟩] _ _ momBound58 h59
  have h57 := blockMoment_cons_le ⟨4718592,5242880,34018⟩ [⟨5242880,5767168,33711⟩, ⟨5767168,6291456,33596⟩] _ _ momBound57 h58
  have h56 := blockMoment_cons_le ⟨4194304,4718592,34230⟩ [⟨4718592,5242880,34018⟩, ⟨5242880,5767168,33711⟩, ⟨5767168,6291456,33596⟩] _ _ momBound56 h57
  have h55 := blockMoment_cons_le ⟨3932160,4194304,17210⟩ [⟨4194304,4718592,34230⟩, ⟨4718592,5242880,34018⟩, ⟨5242880,5767168,33711⟩, ⟨5767168,6291456,33596⟩] _ _ momBound55 h56
  have h54 := blockMoment_cons_le ⟨3670016,3932160,17359⟩ [⟨3932160,4194304,17210⟩, ⟨4194304,4718592,34230⟩, ⟨4718592,5242880,34018⟩, ⟨5242880,5767168,33711⟩, ⟨5767168,6291456,33596⟩] _ _ momBound54 h55
  have h53 := blockMoment_cons_le ⟨3407872,3670016,17309⟩ [⟨3670016,3932160,17359⟩, ⟨3932160,4194304,17210⟩, ⟨4194304,4718592,34230⟩, ⟨4718592,5242880,34018⟩, ⟨5242880,5767168,33711⟩, ⟨5767168,6291456,33596⟩] _ _ momBound53 h54
  have h52 := blockMoment_cons_le ⟨3145728,3407872,17520⟩ [⟨3407872,3670016,17309⟩, ⟨3670016,3932160,17359⟩, ⟨3932160,4194304,17210⟩, ⟨4194304,4718592,34230⟩, ⟨4718592,5242880,34018⟩, ⟨5242880,5767168,33711⟩, ⟨5767168,6291456,33596⟩] _ _ momBound52 h53
  have h51 := blockMoment_cons_le ⟨2883584,3145728,17535⟩ [⟨3145728,3407872,17520⟩, ⟨3407872,3670016,17309⟩, ⟨3670016,3932160,17359⟩, ⟨3932160,4194304,17210⟩, ⟨4194304,4718592,34230⟩, ⟨4718592,5242880,34018⟩, ⟨5242880,5767168,33711⟩, ⟨5767168,6291456,33596⟩] _ _ momBound51 h52
  have h50 := blockMoment_cons_le ⟨2621440,2883584,17706⟩ [⟨2883584,3145728,17535⟩, ⟨3145728,3407872,17520⟩, ⟨3407872,3670016,17309⟩, ⟨3670016,3932160,17359⟩, ⟨3932160,4194304,17210⟩, ⟨4194304,4718592,34230⟩, ⟨4718592,5242880,34018⟩, ⟨5242880,5767168,33711⟩, ⟨5767168,6291456,33596⟩] _ _ momBound50 h51
  change momentProduct 3 (blockStages chunk5)≤_ at h50
  norm_num at h50 ⊢
  linarith
theorem chunkMom6 : momentProduct 3 (blockStages chunk6)≤(21707:ℝ)/10000 := by
  have hbase : momentProduct 3 (blockStages [])≤1 := by simp [blockStages,momentProduct]
  have h69 := blockMoment_cons_le ⟨13631488,14680064,63709⟩ [] _ _ momBound69 hbase
  have h68 := blockMoment_cons_le ⟨12582912,13631488,63893⟩ [⟨13631488,14680064,63709⟩] _ _ momBound68 h69
  have h67 := blockMoment_cons_le ⟨11534336,12582912,64348⟩ [⟨12582912,13631488,63893⟩, ⟨13631488,14680064,63709⟩] _ _ momBound67 h68
  have h66 := blockMoment_cons_le ⟨10485760,11534336,64685⟩ [⟨11534336,12582912,64348⟩, ⟨12582912,13631488,63893⟩, ⟨13631488,14680064,63709⟩] _ _ momBound66 h67
  have h65 := blockMoment_cons_le ⟨9437184,10485760,65030⟩ [⟨10485760,11534336,64685⟩, ⟨11534336,12582912,64348⟩, ⟨12582912,13631488,63893⟩, ⟨13631488,14680064,63709⟩] _ _ momBound65 h66
  have h64 := blockMoment_cons_le ⟨8388608,9437184,65523⟩ [⟨9437184,10485760,65030⟩, ⟨10485760,11534336,64685⟩, ⟨11534336,12582912,64348⟩, ⟨12582912,13631488,63893⟩, ⟨13631488,14680064,63709⟩] _ _ momBound64 h65
  have h63 := blockMoment_cons_le ⟨7864320,8388608,32911⟩ [⟨8388608,9437184,65523⟩, ⟨9437184,10485760,65030⟩, ⟨10485760,11534336,64685⟩, ⟨11534336,12582912,64348⟩, ⟨12582912,13631488,63893⟩, ⟨13631488,14680064,63709⟩] _ _ momBound63 h64
  have h62 := blockMoment_cons_le ⟨7340032,7864320,33075⟩ [⟨7864320,8388608,32911⟩, ⟨8388608,9437184,65523⟩, ⟨9437184,10485760,65030⟩, ⟨10485760,11534336,64685⟩, ⟨11534336,12582912,64348⟩, ⟨12582912,13631488,63893⟩, ⟨13631488,14680064,63709⟩] _ _ momBound62 h63
  have h61 := blockMoment_cons_le ⟨6815744,7340032,33296⟩ [⟨7340032,7864320,33075⟩, ⟨7864320,8388608,32911⟩, ⟨8388608,9437184,65523⟩, ⟨9437184,10485760,65030⟩, ⟨10485760,11534336,64685⟩, ⟨11534336,12582912,64348⟩, ⟨12582912,13631488,63893⟩, ⟨13631488,14680064,63709⟩] _ _ momBound61 h62
  have h60 := blockMoment_cons_le ⟨6291456,6815744,33379⟩ [⟨6815744,7340032,33296⟩, ⟨7340032,7864320,33075⟩, ⟨7864320,8388608,32911⟩, ⟨8388608,9437184,65523⟩, ⟨9437184,10485760,65030⟩, ⟨10485760,11534336,64685⟩, ⟨11534336,12582912,64348⟩, ⟨12582912,13631488,63893⟩, ⟨13631488,14680064,63709⟩] _ _ momBound60 h61
  change momentProduct 3 (blockStages chunk6)≤_ at h60
  norm_num at h60 ⊢
  linarith
theorem chunkMom7 : momentProduct 3 (blockStages chunk7)≤(20507:ℝ)/10000 := by
  have hbase : momentProduct 3 (blockStages [])≤1 := by simp [blockStages,momentProduct]
  have h79 := blockMoment_cons_le ⟨31457280,33554432,121305⟩ [] _ _ momBound79 hbase
  have h78 := blockMoment_cons_le ⟨29360128,31457280,121739⟩ [⟨31457280,33554432,121305⟩] _ _ momBound78 h79
  have h77 := blockMoment_cons_le ⟨27262976,29360128,122229⟩ [⟨29360128,31457280,121739⟩, ⟨31457280,33554432,121305⟩] _ _ momBound77 h78
  have h76 := blockMoment_cons_le ⟨25165824,27262976,122755⟩ [⟨27262976,29360128,122229⟩, ⟨29360128,31457280,121739⟩, ⟨31457280,33554432,121305⟩] _ _ momBound76 h77
  have h75 := blockMoment_cons_le ⟨23068672,25165824,123348⟩ [⟨25165824,27262976,122755⟩, ⟨27262976,29360128,122229⟩, ⟨29360128,31457280,121739⟩, ⟨31457280,33554432,121305⟩] _ _ momBound75 h76
  have h74 := blockMoment_cons_le ⟨20971520,23068672,124083⟩ [⟨23068672,25165824,123348⟩, ⟨25165824,27262976,122755⟩, ⟨27262976,29360128,122229⟩, ⟨29360128,31457280,121739⟩, ⟨31457280,33554432,121305⟩] _ _ momBound74 h75
  have h73 := blockMoment_cons_le ⟨18874368,20971520,124661⟩ [⟨20971520,23068672,124083⟩, ⟨23068672,25165824,123348⟩, ⟨25165824,27262976,122755⟩, ⟨27262976,29360128,122229⟩, ⟨29360128,31457280,121739⟩, ⟨31457280,33554432,121305⟩] _ _ momBound73 h74
  have h72 := blockMoment_cons_le ⟨16777216,18874368,125698⟩ [⟨18874368,20971520,124661⟩, ⟨20971520,23068672,124083⟩, ⟨23068672,25165824,123348⟩, ⟨25165824,27262976,122755⟩, ⟨27262976,29360128,122229⟩, ⟨29360128,31457280,121739⟩, ⟨31457280,33554432,121305⟩] _ _ momBound72 h73
  have h71 := blockMoment_cons_le ⟨15728640,16777216,63138⟩ [⟨16777216,18874368,125698⟩, ⟨18874368,20971520,124661⟩, ⟨20971520,23068672,124083⟩, ⟨23068672,25165824,123348⟩, ⟨25165824,27262976,122755⟩, ⟨27262976,29360128,122229⟩, ⟨29360128,31457280,121739⟩, ⟨31457280,33554432,121305⟩] _ _ momBound71 h72
  have h70 := blockMoment_cons_le ⟨14680064,15728640,63382⟩ [⟨15728640,16777216,63138⟩, ⟨16777216,18874368,125698⟩, ⟨18874368,20971520,124661⟩, ⟨20971520,23068672,124083⟩, ⟨23068672,25165824,123348⟩, ⟨25165824,27262976,122755⟩, ⟨27262976,29360128,122229⟩, ⟨29360128,31457280,121739⟩, ⟨31457280,33554432,121305⟩] _ _ momBound70 h71
  change momentProduct 3 (blockStages chunk7)≤_ at h70
  norm_num at h70 ⊢
  linarith
theorem blockStages_append (xs ys : List TailBlock) :
    blockStages (xs++ys)=blockStages xs++blockStages ys := by simp [blockStages,List.flatMap_append]

theorem blockMoment_append_le (xs ys : List TailBlock) (F G : ℝ)
    (hF : momentProduct 3 (blockStages xs)≤F) (hG : momentProduct 3 (blockStages ys)≤G) :
    momentProduct 3 (blockStages (xs++ys))≤F*G := by
  rw [blockStages_append,momentProduct_append]
  exact mul_le_mul hF hG (momentProduct_nonneg _ _) ((momentProduct_nonneg _ _).trans hF)

theorem blocksMoment : momentProduct 3 (blockStages blocks)≤1100 := by
  have h6 := blockMoment_append_le chunk6 (chunk7) _ _ chunkMom6 chunkMom7
  have h5 := blockMoment_append_le chunk5 (chunk6 ++ chunk7) _ _ chunkMom5 h6
  have h4 := blockMoment_append_le chunk4 (chunk5 ++ chunk6 ++ chunk7) _ _ chunkMom4 h5
  have h3 := blockMoment_append_le chunk3 (chunk4 ++ chunk5 ++ chunk6 ++ chunk7) _ _ chunkMom3 h4
  have h2 := blockMoment_append_le chunk2 (chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7) _ _ chunkMom2 h3
  have h1 := blockMoment_append_le chunk1 (chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7) _ _ chunkMom1 h2
  have h0 := blockMoment_append_le chunk0 (chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7) _ _ chunkMom0 h1
  change momentProduct 3 (blockStages blocks)≤_ at h0
  norm_num at h0
  linarith
end BinomialTail
end NDCSGeneral
