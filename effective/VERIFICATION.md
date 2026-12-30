# Verification record

Every script here is our own code. No code supplied by the AI system that proposed the arguments was run. Each check was run first as a short dry run, then as a full run, on one CPU core with a 1 GB memory cap. The logs are the original outputs, byte for byte.

## Reproducing

- Python 3.12+, `numpy`, `mpmath`. For vr145 and vr146: `gcc` (C11). The launchers compile the C source themselves.
- Run from `effective/code/`: `python vrNNN_....py --dry` (short) or without `--dry` (full).
- vr145: `python vr145_run.py --dry`, then `python vr145_run.py --last 25` (37 min on one core). Checkpoint files `vr145_ckpt_L*.txt` are included.
- vr146: `python vr146_run.py --dry`, then `python vr146_run.py --full`; the W tables `vr146_W_*.txt` are included.
- vr143 reads `vr141_r106_check.py` from the same folder.

## Scripts

| Script | What it checks | Audit section | Full-run size | sha256 (this repo) |
|---|---|---|---|---|
| vr139_r104_check.py | R104: light numerics, Theorem 2/4 ledgers, certificate-table identities | AUDIT_ASTRA_R104 §6 | seconds | `vr139_r104_check.py` aca9f0f67812266a838b1f6082aeb11f5d8b6bb39f5ec1b76dd83e7640b6df5e |
| vr141_r106_check.py | R106: determinant templates, Theorems 6-8, 10-11, reach lemmas vs brute force | AUDIT_ASTRA_R106 §8 | ~1 min | `vr141_r106_check.py` 7d40c2b3213a3e465e463a0127998d6f602c9defb1bf860cd7ce71c440c62d04 |
| vr142_r107_check.py | R107: assignment allowance, layouts, counting ledger, tangents | AUDIT_ASTRA_R107 §5 | minutes | `vr142_r107_check.py` 5d06cda87b82aa77974009c3cd63fe72195f22e9b87bc7c663e72d272522283f |
| vr143_r108_check.py | R108: end cuts, joint cluster estimate (imports vr141) | AUDIT_ASTRA_R108 §5 | minutes | `vr143_r108_check.py` 59dc50fd8ce8de912bc9d9b0217d88acd6deba096be3d94a2e6d97425da913a7 |
| vr144_r109_check.py | R109: layouts, gates, moments, final ledger (69 checks) | AUDIT_ASTRA_R109 §4 | minutes | `vr144_r109_check.py` a9d013bae2e6e7d99f174c69c2dfdfdd2d2a8880329df8381d09c4a73856f9fa |
| vr145_run.py + vr145_j3cert.c | Ternary certificate J3(24), J3(25) (R109 Thm 1), integers bit for bit; exact J3 up to level 14 | AUDIT_ASTRA_R109 §5-§6 | L25: 37 min, 1 core, 0.04 GB | `vr145_run.py` 6308eb6a1bc404653d7b761788a5f12d84aeffb6c3f083d60b075d080d4a37fd<br>`vr145_j3cert.c` ba9452befc7c2a6b7f1dea355d99fc10c4fd264797f5ea4346a83db62ab69d7e |
| vr146_run.py + vr146_j2cert.c | Binary certificate J2(27) (rho2), R104 integers bit for bit; true J2(27) at exact p | AUDIT_ASTRA_R109 §7 | 1 core, ~1 GB | `vr146_run.py` 256e9d2e05b9371367919f46b385878a17a0d80851488cc1545e3c936b2a7021<br>`vr146_j2cert.c` 06a8387fffa4aa5c7ca9658acf2b692f39847aa7f23e1cf68a31dff19d9c1b8e |
| vr147_r110_check.py | R110: template-U sweep over every X, Lemma 1 gate, Theorem 4 arcs, margins | AUDIT_ASTRA_R110 §8 | 30 s | `vr147_r110_check.py` 2adf29e85f8feda63e519752f5edd509c0f8168f5215088c9d1352314f85bdec |
| vr148_r106_d1_check.py | Re-audit D1: every R106 §10 table entry, beta sweeps, explicit finite-error allowance | REAUDIT_R106_R108 §1 | 30 s | `vr148_r106_d1_check.py` bed865f2066974b603a17c897d23002e092417972d0fbb51115d63e09baf876c |
| vr149_r106_d6_check.py | Re-audit D6: R106 tangent witnesses, convexity, (58) | REAUDIT_R106_R108 §3 | seconds | `vr149_r106_d6_check.py` 57eaba6198511bc4843e643dd7c4020e989a95eea0ed3cbb6496bea03f4e31a6 |
| vr150_r107_d5_check.py | Re-audit D5: R107 tangents, (54)-(61), layout-IV sum bound | REAUDIT_R106_R108 §4 | seconds | `vr150_r107_d5_check.py` 3f6d12855b58ed667049b31b007eb7491e46ab638557eec8013816e79d9d572c |
| vr151_r107_d4_check.py | Re-audit D4: layout counting ledger alpha(r,Q), constants, 23.816-bit margin | REAUDIT_R106_R108 §5 | < 1 s | `vr151_r107_d4_check.py` 7f921172fba9a5d8632b02e494f1bfcff1a6072a841da098474243291f6036c6 |
| vr152_r104_moment_framework_check.py | Foundations B2+B5: laws, D=q^n Pr(S=0), recurrence, waiting-time identity, block energy | REAUDIT_FOUNDATIONS §1 | 1 s | `vr152_r104_moment_framework_check.py` 3cbe2ac5d535d1da158fad683ed66f3081def957ca31fd5d60f6ad0d6df85b27 |
| vr153_r104_mixed_energy_check.py | Foundations B3: mixed binary-ternary energy on all strata, d <= 12 | REAUDIT_FOUNDATIONS §2 | 1 s | `vr153_r104_mixed_energy_check.py` 6849182f58f4f79456268d11744de998442dba47cff789716c665836960dc16b |
| vr154_r109_thm1_check.py | Foundations B6: Theorem 1 recursions, half period, (18), rounding and rate arithmetic | REAUDIT_FOUNDATIONS §3 | 1 s | `vr154_r109_thm1_check.py` 76eef7ae652e2f5306ce22c5bc84787be77c3338834078ed0a1fbe040544be6a |
| vr155_r109_s4to8_check.py | Foundations B7: Lemmas 2-4, cluster coordinates, binary charge | REAUDIT_FOUNDATIONS §4 | 5 s | `vr155_r109_s4to8_check.py` a4b989d33181d13096f926c91988676a909020569251aab23c4cb8d6ddfefc78 |
| vr156_r109_accounting_base_check.py | Foundations B9 + B1: moment accounting, strata prefactor, base reduction on real trajectories | REAUDIT_FOUNDATIONS §5-§6 | 1 s | `vr156_r109_accounting_base_check.py` acd80e29daca7647e526aa2c20c8af8632c741efd6699a79eaf91602d64be24c |
| vr157_tierB_check.py | Tier B (lg N0 87,957,781): every T-dependent condition re-derived from the proof statements; least T by exact search | REAUDIT_N0_TIERB §§1-4 | seconds | `vr157_tierB_check.py` fcaf64042be6a59e824d28f5c56e97b7e204f33963cc27f816c46dbb51967d91 |
| vr157b_links_check.py | Tier B: all 21 linear R110 links in their printed form | REAUDIT_N0_TIERB §6 | seconds | `vr157b_links_check.py` 0e4c5d0ae4e569f85d9858304b074a64580afbd57d01461dc4359fcfeeb25264 |
| vr158_tierC_check.py | Tier C (80,987,222): step (61') tangents and every tier-C condition | REAUDIT_N0_TIERB §8 | seconds | `vr158_tierC_check.py` ba6da77a3d00f870724a911e5c6d40283fbc18ddb4132cb0a273da5aa9175536 |
| vr159_n0ext_check.py | Extension (46,398,900): our own implementation of the recounted I-III prefactor, extended floors, sweep coverage, R110 links | REAUDIT_RECOUNT74, N0-extension section | 16 s | `vr159_n0ext_check.py` cb21a2d1096365b8c74cf2974e44e976b5a30cd3bd4b6c5e711530b2ce86b73c |
| n0red__n0_ledger.py | First pass, tier B: full linear-condition ledger (21 groups) | REAUDIT_N0_TIERB §5 | seconds | `n0red__n0_ledger.py` 81e7dd3d7bade33836684ff5c1eac7349d57b1ad1f5ee41ecfc2162eabea7abe |
| n0red__n0_sweep.py | Template-U sweep over every X in a range (rounding-exact) | REAUDIT_N0_TIERB §5; REAUDIT_RECOUNT74 | minutes | `n0red__n0_sweep.py` 6c11c661ac717086eb42419ec29d701605b0c8377f7dbb64be3787814ac7f85c |
| n0red__n0_t148.py | Template re-certification at lower D floors (171 cases) | REAUDIT_N0_TIERB §5; REAUDIT_RECOUNT74 | seconds | `n0red__n0_t148.py` b7d8d38bde27e3c2e7a44219d452f73d6f25e2614d078253d92bc559cac49dec |
| n0red__n0_t149.py | R106 B-tangent allowance at a floor (33 cases) | REAUDIT_N0_TIERB §5; REAUDIT_RECOUNT74 | seconds | `n0red__n0_t149.py` 37583d4cffc8ad4f15e85be8ffd3325134599159a45abb4cb4793b6f6aca9c34 |
| n0red__n0_t150.py | R107 C-tangent allowance at a floor (52 cases) | REAUDIT_N0_TIERB §5; REAUDIT_RECOUNT74 | seconds | `n0red__n0_t150.py` d47868719330f112f7cbf4a520f14ea4e86151164388d891a939cfd6c6e2c771 |
| n0ext__n0_sweep.py | Same bytes as n0red__n0_sweep.py (copy used by the extension pass) | REAUDIT_RECOUNT74 | minutes | `n0ext__n0_sweep.py` 6c11c661ac717086eb42419ec29d701605b0c8377f7dbb64be3787814ac7f85c |
| n0ext__n0_t148.py | Same bytes as n0red__n0_t148.py | REAUDIT_RECOUNT74 | seconds | `n0ext__n0_t148.py` b7d8d38bde27e3c2e7a44219d452f73d6f25e2614d078253d92bc559cac49dec |
| n0ext__n0_t149.py | Same bytes as n0red__n0_t149.py | REAUDIT_RECOUNT74 | seconds | `n0ext__n0_t149.py` 37583d4cffc8ad4f15e85be8ffd3325134599159a45abb4cb4793b6f6aca9c34 |
| n0ext__n0_t150.py | Same bytes as n0red__n0_t150.py | REAUDIT_RECOUNT74 | seconds | `n0ext__n0_t150.py` d47868719330f112f7cbf4a520f14ea4e86151164388d891a939cfd6c6e2c771 |
| n0ext__n0ext_conds.py | First pass, extension: full condition list with the recounted prefactor; least T0 | REAUDIT_RECOUNT74, N0-extension section | seconds | `n0ext__n0ext_conds.py` ca7798a6faad2a63e31e358f7bcb0f2a8db118030067cd0f2eba9c3d985bd701 |
| recount74__recount74.py | First pass, recount of the R109 (74) prefactor of alternatives I-III | REAUDIT_RECOUNT74 | 37 s | `recount74__recount74.py` f036e5af79f76d3bf2d4a9a31c7833df91653ead701b9fa815490b82b206647d |

**N0-reduction scripts (2026-12-29/30).** The vr157-vr159 scripts are our own audit checks. The `n0red__`, `n0ext__` and `recount74__` scripts are the first-pass computations those audits checked; the prefix names the pass, and the audits rerun them. All are byte-identical to the audited copies. Logs whose audit text gives a bare name carry the same prefix here (for example `audit_t148_full.log` is `n0red__audit_t148_full.log`; `audit_recount74_full.log` is `recount74__audit_recount74_full.log`). `n0red__n0_t148.py` takes its floors as `"--dmin=U=7e7,E=5.5e7,E+=5.5e7"`.

### Files changed for publication

Only two code files differ from the copies whose hashes are cited in the audits. In each, the first comment line was reworded to drop a local tool name. The code is unchanged.

| File | sha256 cited in the audits | sha256 here |
|---|---|---|
| vr145_run.py | 4edb965a0895029b41d2d50a865d9c549123dfd5c4a4b7d916a0b20e281f3aa1 | 6308eb6a1bc404653d7b761788a5f12d84aeffb6c3f083d60b075d080d4a37fd |
| vr146_run.py | 6dceef6aa171bb94b121bc900f39bc4d52486ff6fd4ae5c1cbbf4f83a896acdc | 256e9d2e05b9371367919f46b385878a17a0d80851488cc1545e3c936b2a7021 |

All other code and data files are byte-identical to the audited copies.

## Logs

| Log | sha256 |
|---|---|
| vr139_dry_2026_12_27.log | 8e2f5b2b58313e041dce23735e90ce871824a8398e933f94326365379b3692b3 |
| vr139_full_2026_12_27.log | 08a91c598eb0b81f7ea434ae1a16ad729f2bc08d43eae21bf7989a8e96a472a9 |
| vr141_dry_2026_12_28.log | f0a020945cb1e8eefa9823d88eb68801dc2b0af96461c005b888aa88e55067a3 |
| vr141_full_2026_12_28.log | 0cfc0688f845a54d930bee689b2c11c9cfba96b9868e0990c80ef2f27aa6056f |
| vr142_dry_2026_12_28.log | 53aa76386c138c8825fbe6f1af0a10e991bb75d54bdf7631fae883e86bbca89c |
| vr142_full_2026_12_28.log | 46662fedd33c40b03481f28be53fe770f2038e40bf395fbab39b55a107825efe |
| vr143_dry_2026_12_28.log | 57746d78ce1a591ee12d8d126b2704008070ceb178131673ab58b63a0c752e8d |
| vr143_full_2026_12_28.log | 5cf5bf927aa71feb126f9df799ad24308a55c3c2a3c32d7300e022e0321e2bdd |
| vr144_dry_2026_12_28.log | e6da31ae4c424a56613436d747d09f76dea7f58a3bd5f0eadc00c5dbf4fc2a81 |
| vr144_full_2026_12_28.log | 9a22ec9f52ef08ced855b6a524057753412d603c76f3bd794ddaef4cb53f0f2b |
| vr145_L18_2026_12_29.log | 00916bb41884abad7712627aed28e383eba365431742eed301590cac4e0477ab |
| vr145_L19_2026_12_29.log | ba6bb13e9cc8d52a404b009ae97eb1ebe76a96463379fb27c9fbb81658bdb4e0 |
| vr145_L20_2026_12_29.log | 26a4d30ff85b31bb81664bc0025f8b6ff6705a680827dba0d5f2fcaf6e0fd668 |
| vr145_L21_2026_12_29.log | f9cf1c750e5db6ebc2da3a04c9da93f8769976ce1525bb40a33a146d4dc397c4 |
| vr145_L22_2026_12_29.log | b56d5fbaac8e95a11a1330e489e2d9f107c5f063ee6647f23f21b0700cd3df1b |
| vr145_L23_2026_12_29.log | 540085767815d01e7d73a543656f92acca882addac4e663f6db5f4bafc79f4fd |
| vr145_L24_2026_12_28.log | bb51bde1c3eaa189f199a32a6e09f56c9752b481e70ca910f766a90634a32446 |
| vr145_L25_2026_12_28.log | 7859da1f60258f5c817c4933cc95165a11050b1fee398c078503c760a94f1081 |
| vr145_dry_2026_12_28.log | 9a6739195942a21ed1c323bf25ffcb8099ab3e2c6b20ab5191961db0ea1a74b4 |
| vr146_dry_2026_12_29.log | 8e3161e46a40c8af4ecfe16c7e436e01c240fe701c526f5ba11ec4a3900c3ee3 |
| vr146_full_2026_12_29.log | 0d6ef8ef655d6ba9544f699d8093e1535f05c642a8c6e0e9a8475132cff7a906 |
| vr147_dry_2026_12_29.log | f524b8a528bf71f7264816df4a7fad30cb7ba5dfa1ded02667597d8739c4f243 |
| vr147_full_2026_12_29.log | 55422bd7732f1448deba1263eda83a6f3c5db17bc115cc16a8f38154e65c1429 |
| vr148_dry_2026_12_29.log | baf34f2fc5bb2626918c1157c83aa7b0256a0f896f5ec0396c37d828a29a7dbd |
| vr148_full_2026_12_29.log | 24db27f5867effd3d4b229eddb440269fe71709280306ec498826ab26b9e99e7 |
| vr149_dry_2026_12_29.log | 3222d21de2ff1515ed6ef3a0af3dba2bcf618e06484866d02214b2bba6ac65e5 |
| vr149_full_2026_12_29.log | ca5fbbe79eb68cd800ac640c0e4c2f3f44678b025b9d70bc6eabef2d3e27ac55 |
| vr150_dry_2026_12_29.log | 4a81a37eb2d53df92f5840699c5cc8e0d78dde53ed6eb6ca9006d3c09c28a40c |
| vr150_full_2026_12_29.log | cb87051db39f5a67b623d08d99e538c39705bad0c8bd2eb39783931431687561 |
| vr151_dry_2026_12_29.log | 542e6f6f6a5584b18704ff6e29733cbcd1db48439ed47ba2f5034b007cbca5e6 |
| vr151_full_2026_12_29.log | 88b57cea770be0dac337155307d92064ade5d38180831fbc098e567b729f82ff |
| vr152_dry_2026_12_29.log | 05f5ef712f53e7b1e8ef7adb11c93ac1d47039f1782a70b77bb539f9e4f756cb |
| vr152_full_2026_12_29.log | f23126e16d8f16ffb30598b0b7d4d85041d312976daaacfef2c7b5857697a8b2 |
| vr153_dry_2026_12_29.log | 28c2471199389223ad2c191af052a57be1b767cd08416a88e85fd831564a49fa |
| vr153_full_2026_12_29.log | d40ccf0a58d6bdec2fb8cf3c54022dc2bdce71e0d6646e30a485099b0199a5c3 |
| vr154_dry_2026_12_29.log | 2c805cc23ab8342db3db7ba3ef829547b6a238dd1c472baae6ef20daf4d699b8 |
| vr154_full_2026_12_29.log | 2ed8757fed714a1fa76a3c503d3be845ca490c83bb8c181ffccade4124206961 |
| vr155_dry_2026_12_29.log | 7dfaf6120260832dff8d5487f0afd894ce9aa10b6893da3a25227fb7693529fd |
| vr155_full_2026_12_29.log | f9c0869aa94ccd57d4d0553bdc66383b9b99f5e37df45129dc2d586db78e1f7a |
| vr156_dry_2026_12_29.log | cc6845812e6cc52483c4bf0d05611a39c3a73924c088b713a6b4a4c14246e8de |
| vr156_full_2026_12_29.log | ede2134781be1ad303e22bb512d02e83fa3e53e303ddc3cd8362bb1230071410 |
| audit2_sweep_ext.log | 4c923cfab4d3c7f7841bc2d71702c077754dabba3ac2467030b03c0c4142e73f |
| audit2_t148.log | b4ac16b2b00015b83166b82049d3d331d372bbd434548639997c5f393754910d |
| audit2_t149.log | 5da106087877bee5574f0201d401cfcecf6771a66b2a225c9e7ca4f6aa22ce5f |
| audit2_t150.log | e1b944825ba72e1bd8a326c088ed08e91d9c8883c00de70ce81d5abaaaf92324 |
| n0ext__n0ext_conds_dry.log | 711c5722f5ea5886cdc1c6be8c6a508d1f5a6281bc122c5dd10ae0c25115a741 |
| n0ext__n0ext_conds_full.log | 65b20d6e61f762b9decb2aa91ad6c71710909a0224648a8060b789c89866ee50 |
| n0ext__sweep_ext_dry.log | 9ee4c1ad27f79756304075f9007f1d1006c70c833646ce10ad073976c859094c |
| n0ext__sweep_ext_full.log | 01f32f6f5db388ffc4ff10d59fbabeca9dc2d9dd554e6514278dd71f9a7afe01 |
| n0ext__t148_belowlowest_full.log | c66805c3c611acf260c56c4407452605e843375d3a1e8d89640971907e5f8782 |
| n0ext__t148_floorsA_dry.log | 5b487a93b74e13b139842682bcff576554319342df8f9b13acd5ca59ee81861f |
| n0ext__t148_floorsA_full.log | b07c0ff626f441f76489ef4ccdf1b8aac12a402f6029635ccee043f7a59ade9c |
| n0ext__t148_lowest_full.log | e401cf87d057ca12895ec11bd180541de3d2d836c6ab860586a7d20a034feeab |
| n0ext__t149_dry.log | e8cbdbfdced084fff3cfc21670773c0c475794110632bd40447b119ac84f3307 |
| n0ext__t149_full.log | 5cdf4fa433e446c7197a6106514ea13afe4c58fddedf917cd35d6ae34b54dd1a |
| n0ext__t149_low_full.log | 6ad85f6c180e25b1deef6ccc70c2987b9b6f300bbcf65e5cf8ff7613b6d2bc75 |
| n0ext__t150_dry.log | 8c47269f0058544ff747a409d77310899167f11c84140a8384ac1f8e46c51962 |
| n0ext__t150_full.log | 4b3a2e9716c43480af03366b567ab3d32a4d274d31e425f7ad0d0c4e0b0f0e53 |
| n0ext__t150_low_full.log | da178403f385a62f902477beccaa33cfdd318929b6286d4bf1e034f529ce63a5 |
| n0red__audit_sweep_new_full.log | 38bc6e2920c0758e336000f6ff6658199db75f0dd4a53dfc57955b257b25658f |
| n0red__audit_t148_full.log | 2ea83a7cf0ed6e67552f17a80ce7905e8b7bfb6fe4920b096f05cab7c3213263 |
| n0red__n0_ledger_dry.log | 74856824dd6462afebfd3d477d7ec965fe002d657970d95e9305bbbc33e31f54 |
| n0red__n0_ledger_full.log | e4e3257dda3b5040ba451b0e73583945682374be9f944a633eb8e15f2d783f9d |
| n0red__n0_sweep_new_dry.log | 5dbaa3d784e582a134f42fe612067fb1c0333ce8678a971e4d9eff87e101599a |
| n0red__n0_sweep_new_full.log | 1008c401d1275c29a3e0429da6a9e6d1ffa34977b379a33c2453a73ab13f11b3 |
| n0red__n0_sweep_val_dry.log | 6b990783180a55add17886399ee5586f4167a95bd476ac4f3b4399ce7b73f485 |
| n0red__n0_sweep_val_full.log | fafc382988dc18cf4b71d5e94b0339bdb7afb9583b28d44395f565c4d5ba1c9d |
| n0red__n0_t148_dry.log | 078a2eec41c0c667a6783bd19bf70ad7ef0a9f6e43f4ed986931cfb1ac14d401 |
| n0red__n0_t148_full.log | bc0827e15ac07f40a833bb1162629fae562a85b10364f79afb87102c799ff9ae |
| n0red__n0_t149_dry.log | 31e6eb44da94ac16e8619846230dd7870af0be595d7f86a63a775f98ec37b2f6 |
| n0red__n0_t149_full.log | 1c17120cec99d2c71a417e985488015d2953c0ad94259056dcae7bfea4b4afb8 |
| n0red__n0_t150_dry.log | 4080a741d2688ad51eb3be4bb7e492f0bef1407cfe8370a7bddf00c53f84a3aa |
| n0red__n0_t150_full.log | 386112eeeaa45abbf3f4d5f09f5aeffccefbaeeba363d44c2493979750eaf01e |
| recount74__audit_recount74_full.log | 565e87f68aba10fd043a215a6e6c63fc9c12ad3666116baa225757923965ee9e |
| recount74__recount74_dry.log | 3cb5e3b945d450afcbc669cf98a241b5e4900e3dc870ce12146645938c66ab9f |
| recount74__recount74_full.log | f62b62cd731f6c9e32c767f91dbc48af21653d23127c462d4492d0d78ab303b7 |
| vr157_dry.log | f4aacd921539e7d66302742e0f8ed57ab3cdd0d1a17c13f3d77f92bfd3f15ccf |
| vr157_full.log | b235c64f30769661fbd7c7d61a0fa1fd49ab01b8f29ac6bc4d33f4fb81642e92 |
| vr157b_dry.log | 4776bb1329533ceb8acd8bfce2a4fcd4ff30c657e21ed1f1e724271b0e5378a8 |
| vr157b_full.log | 60af068dc8aaae8bc86a8780e4ac16d30f11b72961c19662edf3d2674bd0cea4 |
| vr158_dry.log | 3af082aefecc93a0df7ed9d5ed3f5dd17c7bab817ba50fddd185ae552291b5cc |
| vr158_full.log | 8f7047243d6ec4b965b2455cf25fb130f4ad8e7e32161c2927a56b99048c1ce0 |
| vr159_dry.log | de684da26067c11cc0089ab6e85065265d8b0078ed07413e7c98758ef0de0eef |
| vr159_full.log | 46bb976eeedea198b7fe50a95f5489092981300a44e5e4adbd0842c61775e6ba |

## Audits

The audit files were scrubbed for publication: internal paths, workflow approvals and personal names were removed, and references to the AI system's round texts now read "not in this repository; available on request". The mathematics, verdicts and numbers are unchanged, except for one erratum of 2026-12-29 (the 2¹⁴ prefactor recount under the new ternary constant needs 2¹⁵; the chain's 2²⁰ is unaffected), marked in place. Hashes cited inside an audit refer to the unscrubbed working copies; the table gives both.

| Audit | sha256 (working copy) | sha256 (this repo) |
|---|---|---|
| AUDIT_ASTRA_R104_2026_12_27.md | 01cbf2753b53482363b8bb27468ac1f72bf812d906d29c4c587aeae8376a7107 | e97f1eab7a438c85fe437307871b8ce25b063b00e48478e159efa15434d34154 |
| AUDIT_ASTRA_R105_2026_12_27.md | c6d9cd45d67271732061a6644dcdecb0b1064d84bf5cb4c2fc7d5f478396fad6 | 06710fe8523fe06c06ee38ccbcf23fd82a8d8818889f58b80123a165a47f53ed |
| AUDIT_ASTRA_R106_2026_12_28.md | 3d4ffa5bda1846735e67f4e104dba916b4663e3767440765bd554fa24114cb78 | 8544782be9ee2a12731d930a8c079da8f37c3d94b4d80d9a057d7804ff4e7d83 |
| AUDIT_ASTRA_R107_2026_12_28.md | 074eecdb20c6ec6c9373284a07ffb454fc4a0ac9c54d0622fb17203f36ca631d | 11ff1d05f8d714817fb3a3fb9c228e5db07172b34621c59e45a8f2c1b13b2e70 |
| AUDIT_ASTRA_R108_2026_12_28.md | 42550ff7f6116a3c4a9f0d72a9ab1b70eb53897cd469a5b8631f70e260864efd | 6269e89c17fcbb4fa40edae67422c11fbe4aed20177f89aa25a467484d6c6b3f |
| AUDIT_ASTRA_R109_2026_12_28.md | 1dfeca9eefc36dc72fbaa6e2c01172d57a35de86ca4e7f09076aef46ed162027 | 402561db5be1e73b111a833039f7c296116b94551141154c86a93d5102245d10 |
| AUDIT_ASTRA_R110_2026_12_29.md | e481b8911f3c38147ed9fdf4d8dd145d501be5774f7d2e784ab05f15f5d65a01 | b305a020449777e7ed6b424c2f5340bebc9734968eff47abe8738f4116b37245 |
| REAUDIT_R106_R108_2026_12_29.md | 5f68f355ca8f34bd46e59ec004c89fd6523c0de2512ae104d1a58e65e84ff3f5 | c66fed0e518816df2ffa0d42f7f236c8dbda2bf7a8dea33f4bdbad2eef5b8e37 |
| REAUDIT_FOUNDATIONS_2026_12_29.md | 1fafcb7902e2280138f9ac2619985a501ce6a11f3a99e0e506e8bf12d6763bf5 | f6194a9a5ae27ad1fe251e46d1131896e54e3a20f108bb8af96e46b70bf609e8 |
| REAUDIT_N0_TIERB_2026_12_29.md | 76a919eec67cc2db25e0d838e4d0b96388cac560d5afc229debdfc4922ea16da | 9aa2a5d95bebd2c0f80055f2db1f7a25f6b765e4725f5f3753699d3ff6ad89ca |
| REAUDIT_RECOUNT74_2026_12_29.md | 51aba7afbbc26369ebb09a8a5298fa6606fcb77e711332ae596b3e053fd7ea6c | 0a6f38904bccc84631f368206011bc0f951bec930630ea6ac3a370d06b71f807 |
