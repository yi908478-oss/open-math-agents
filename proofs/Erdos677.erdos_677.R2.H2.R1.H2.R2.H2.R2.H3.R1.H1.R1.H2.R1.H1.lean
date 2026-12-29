import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1

-- Credit: @yi908478-oss
/-
For length eight, classify all collisions with later start below 3100,
earlier start at most 1024, or starting gap at most 256. This implies
the requested 301..600 exclusion. In particular there are no further
collisions with overlapping blocks, even when both starts are unbounded.

The first reduction to a finite box uses a common-multiple product
bound proved here by differencing the two shorter blocks. The second
uses a bound for the two extreme entries from the common lcm of
the differences. For disjoint blocks with gap at most 256, the common lcm
divides the lcm of a shifted interval of length fifteen. The finite check uses a permutation of the canonical
starts, and verifies both the ordering and the inverse by kernel reduction.

The final conversion to Finset.lcmInterval reuses the normalization lemmas
and interval expansion method of the upstream length-seven reduction by
@Ethan-prog-netizen. This proof does not resolve general length eight.
-/
namespace EightBlocks

def win (n : Nat) : Nat :=
  Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (Nat.lcm (n + 4)
    (Nat.lcm (n + 5) (Nat.lcm (n + 6) (Nat.lcm (n + 7) (n + 8)))))))

def canon (n : Nat) :=
  if n = 2 then 1 else if n = 4 then 3 else if n = 6 ∨ n = 7 then 5 else
  if n = 12 then 11 else if n = 20 then 19 else n

private theorem normal (n : Nat) :
    canon n ≤ n ∧ canon (canon n) = canon n ∧ win (canon n) = win n := by
  by_cases h : n=2 ∨ n=4 ∨ n=6 ∨ n=7 ∨ n=12 ∨ n=20
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have he : canon n = n := by
      unfold canon
      simp only [not_or] at h
      simp only [if_neg h.1, if_neg h.2.1, if_neg (not_or.mpr ⟨h.2.2.1, h.2.2.2.1⟩),
        if_neg h.2.2.2.2.1, if_neg h.2.2.2.2.2]
    rw [he,he]
    exact ⟨Nat.le_refl _, rfl, rfl⟩

-- Low bits first: the canonical starts in increasing order of the LCM,
-- then the inverse ranks for all starts including repetitions.
private def pos (j : Nat) := (0xc18c12c09c03bfabf4be5bdcbcdbc7bbebb8bafba9ba0b9ab91b8bb7cb73b64b5eb55b4fb46b40b37b31b28b22b13b0aafbaf5aecae6addad7aceac8abfab9aaaaa1a92a8cc17c13a83c0da7dc08c04bffa74bfea6ebf5bf0befa65beaa5fbe6be1be0a56bdbbd7a50bd2bd1bcca41bc3bc2bbda38bb9bb4baebaaa29ba4a23b9fb9ba1ab96b95a14b8cb87a0bb86b81a05b7db78b779fcb729f6b6eb69b689edb639e7c1bb5ab59b54b50c0fc0c9d8b4bc06b459cfb41bfdb3bbf7b36bf1b32bee9c0b2db2cbe89babe2b23bdf9b1b1ebd9b1db189abbd3bd0b14bcab0fb0e9a2bc4b0999cb05bbbb00aff993bb5afabb298daf1af0ba6984aebba3ae7b9d97eae2b94adcad8b8e96fad2b88b85acdac9966b7fac4b79ac3b76b70ababeb957ab5b6aab4b67951aafb61aabb5b948aa6bd6aa5aa0942b52a9cb4ca97b49a96939a91933b3da88b3aa8792ab34a82a7e924b2ba79b25a7391ba6fb1f915b1ca69b16a64b10a60b0da5b906a5ab82b07b01a518fdafea4ca4baf8b6da46af2a428eea3da3cae98e8a37ae3ae0a33a2e8dfa2dad4a288d9ad1acba1fa1e8d0a19ac28caa15abca10ab68c1a0aab3a068bbaada00aa7aa4b199fb8b29f7a9e8ac9f29f1a98a95b049e8a8fc1ac199e389d9e2a89c16c14c119ddc10a809d9c0b894c0a9d4a7ac059d3a77c02c019cebfcbfb9cabf8bf6885a6b9c5bf39c4a6887fbedbec9bfa62be9be7be39b68769b5a59bdebda9b0a53bd8870bd59acbd4a4d9a7a4abce867bcbbc9a449a1bc6bc586199dab0a3ebc0bbfa3bbbc997bb7a35858bb6992bb198ebb0a2f852bada2cbaba9b989988ba8ba7a26ba2849ba1a2097fb9cb99843b9897a979a17b93b92974b8fc0ea11b8d970b8aa0e96b96ab84834b83b80b7e965a02bf9b7a9619ff82bb7595c95b9f9b71b6fb6c956b6b9f0b6581cb6294d9eab6094cb5db5c8169e4947b57b569e1943b539dba4793eb4e80db4dbc89d5b48b479389d2807b44934b42b3fb3e9cc92eb397feb38bb3a329c69299c3b33b309257f8b2f9bdba5b2a920b2991fb269b7b247efb219169aeb1b7e9b1a911b17910b90b159a89a5b1190b7e0b0c907b08b067da902901999b03b029968fcafc990af98f8af7af4af38f38f27cb987aeeaed8edaea981b5fae5ae47c297b8e4adf8e3adec15978adb9dead98de972ad6ad58dab4aad096cacf7b38d5969c00acaac78cf7adac6963b3c9c98cbac1ac095dabd95aabb8c57a4ab89548c0ab279eb27ab18bcaae94eaac8b7aa88b6795aa3945a9fa9d8ad78f93fa9aa9993c8a88a7a93bc1a907868a2a8ea8b93089ea8a92d780a85899a84898af6a81927bac893a7ca7b77788f91ea76a7577188aa72889a70918ae1a6db97a6c884912975a67a6690fa61ad387b87a909a5e762a5d875a58903a57a54900871a52759960a4f86c8faabea49a488668f4a45a438f1862a3f8eb74aa3a85ca368e5a34857b58744a31a308538dca2a84e84da2773ba258d6a22a21b438d3735a8d844a1ca1ba1883f83ea138c7a1272c8398c4b2ea0da0c835a78726a098bea07830a04a0382f9fe8b59fd82a71da6a9f88268af9f59f471790c8218208a99ef9ee8a69eb81b9e9a5570e9e68a09e08129df70889a8118f79dc8979da80c9d6aef8918089d188b8039cd9cb8886f99c89c77fd882ada9c17f99be6f087c9bc7f39b9a249b87ee9b38739b2ac59af7ea86d9aa9a97e56e186a7e4a0f9a49a39a06db99e7db99b99a85ea0185b7d69957d59946d285598f7d098c98b6cc7cc98684c9857c79ec7c69828a39808466c397d7c18407bd977a869766bd83d9737b89717b7837c0796d7b288e6b4968831964a7182e9626ae7a995f95e7a8bf28289587a38229559bb6a595379fbe481fa5c95094f79abdd69f81994a949946794813bcf9417909a694093b93a80a78a937690935785804998932931bba80178192c92b68777c77b9269239227f59837f291d91c772b9e919a1d7ec91776d67876c91476790e90d83a7e3672b8990a7639087dda0890475e75d669b7b7d78ff7587d48fbb748f96637548f68258f57ce9f374f74e9528efb667c88ec65a7c58ea7498e78e67bf6548e18e0740b5173f8dd7b993d7b68d873a8d764b7367b08d28d18ce92f6457318cc7aa8c9b358c872b8c38c27a163c7278bd79b8ba9b491a8b9721636b207988b48b371c8b08ae718b128ab78cb0b71399f7127898a58a46278a189f783afd70989b7d161e89670477a98a7038928906fe77488dae888c8e96fa76e88676b8836f57bc6f460f88187e87d7656ef6098788778d46ebacc75f87475c6e66e586f86e6007568c66e0869868ab78657505fa86374d86085f6d76d694baa985a7478595f16d1aa28b18547416cd8518505eb6c884ba9484a7389368478456c25e28427326be72f83c83b5dca7f6b88388369216b38327235d36af72082d8296aa82771a8807686a95cd824a6382381d7116a081a81870b81569b81469aa4e86b5be80f75370580e69580b702691a4080680585d6fc5b5a3968c68b8007ff8e26f67fc6867fa6f3a2b7f76827f66ed7f184867d7f067c5a66e77eb8cd6776e47e8a167e75a07e26de7e17de66e66d7dc6d85977d98b86687d37d29fa6645916cf7cf7cd65f6c97c96c65886597c48179e57c06557be5827bb7ba6ba64f9d76b77b46ff64a7b19d05797af6b18026467ac7ab5736417a69c26407a56a87a27f487979d6a279c6ea63756a79779669c9ad63263179369956479178e62c78d7df86469362878878768d62378268a62299177f77e55561d68477984f77861977567e77354c77067b61497c61376a76967560e76676496e66f7609676057ae60453d75b6667575ff7559595377525fb75166065d5f674b79974874652e5f07439447428106516965ec52873d64e73c78b7395e66487347335e151f72e7fb72d9285dd63f72a5197286817765d85d772563972471f71e6339135107e65ce6307197167155c950a62a5c890571070f5c362470c8fe70a6215bf70750161b5ba8f07015b97004fb6fd6fb6155b47456126f75b06f28db60c5ab5aa6ee6ec6064ec6e95a56e87306e27a75fd6df59c6dd4e359b8bf6da6d95f77225965f46d46d35926d079262d6cb58d8aa6ca4d45e86c56c45e558770d6c14ce89c6bf5835df6bc77d6bb89557d6b66b56184c55d65786b08876ad5746ac5d04bf6a76a656f5ca56e6a35c76a187269e4b65c15656986974b06945605bb6dc55f6925b868e55a5b26894a785655668573e6835ac5514a15506806c767f5a954b6795a38416765476744986b959d67172967054254183349266b66a53c82c66759466266158e6a471453358b81e65c53265b6585c448365652d65365252957f64d64c80957c52447a64757664464351e5af51a63e63d56d63a6385147ed63546b56750f62f67362e56146550b62b62955e5067d86256d550555862045c61c55265e7ca61a4fc54f6174566167c34f74f66c054961065060d4f160b44d7b55436084ed6075406024476014e84e753a6ab5fe7a04e263b5f95345f843e4de5f35f25ef4d952b4d85ed4385ea5e95254d355b5225e47845e342f5de4ca5db4c95da4295165d54c45d476f5135d14c05cf5465cc50d60a4bb76166c5c65c541a75a4b55c25045c04b15bc4fe74c5b74ab4115f54f86575b35b14f54a65ae5ad4a24ef5e77375a749d5a449c4e95a24026424e659f59e5994933fc4e05985955d248e48d4da71b59058f4d73f348858a5894d14845865843ed58170647f4cb58047e57b57a4793e44c26f85754755725714f26f14bc3de47046f56c4b956b56860346a5665a16e35633d54ad55d55c4614604aa4dd3cf5595575ee6ce45b4a455358c45754e3c654a45249b5485453c054457e49544c5d96b253e44848f53b53948c53644253548653043d5693b152f69d52c43948052747d52643443368f3a852152047768851d51b47142a51851746e67a42551242451146839950c41f59a50950846241b3935036655025384164ff4154594894fd4fa38a4104535854f440c4504f33844f04ee4075236494064ea4014744444e537b5704414e15154df6344dc3f837543b4db3f74d53f24d26264324d03ee36c4cd4cc61f50042c3e94c73664c64c34263e36114234be4bd3df35d41d4b84b73d94b44b24173575fc3d44af4144ae5313d04a94a840e3cb3ca4a34084a049f4053484cf5e049a4993c151c3ff4964943bc4913bb33f3f948b3b648a4205cb4ba4873b25073f04854813ad5bd3ac3ea47c3e74ac3305b63a74784763a347340b32a4725a839e3db39d46c3d84694674973983214644633d245e59331b45d38f45a38e3c94554543893c331244f38544e4c844b3bd44938030c5773ba44644537a3b444043f37630343a4b33ae5624664374363ab3702fd4314303a536b42d55442b36739f42854d49e2f439c36245136142242141e2ee39653f41c4183583903b744341335335240f40d38752a34d40a4092df38134940337e42e4003a23443433fe2d63fb3fa33e50e3f53723f433a36f3f145f3353ec3343eb3692c73e632f4f93e53e23e03602c13dd3dc44a3264eb32535a3d73d64e43203fd2b83543d135131c3ce3cd2b24d64353173c834b3c73c43c23113453bf3e83422a930d4c13b93b833c3b52a33073b33da3363af3023333aa2fe29a3a632d3a42f94a534e2f83a13a02943273c539a2ef39739531e28b4903922ea3912e93f631838c33938b2852e43153884822e038347b3822db2da37d3e130937c3793062d546d3772763743732d130039436e36d2cc2cb3cc26d3682f74582c63653642f135f35e35b2bd37f2eb3592bc2e835625e2b743c3502e234f2b337134c25834a2dc2ae3462d93412a842724f2d333d2a433b35c3382cd33724941929e2ca38d3314122e529932e2c432c2402953293282be40429032332228f23a31f3782b531a3192d02862312af3ef3143132ac28131028030e22b36330b30a27b32b3052773042a029d2222ff3d32722712fc2fb29721c26c2f63162f52682f22f028e3be2ed2632622883082e72e625d3b02e320d2822e127f3a92dd2542532d82792042d42f332439b24e2d22732cf2ce24a2702c824526a2c52c33861f523f2c030f2bf26427c26123b2ba2b91ef2b625b2352b12b02302552fa36a1e62ab2aa22c2a72a52672c224c1e02272a22262a124629c35529b24321d1d72962932923472ad2182171d128d28c34023721228923428720e28429f1c822e33220927e27d20827a1c22782032252bb2741ff31d21f28a26f1b91fa26b1f92692192662162651f41b32a625f21025c25a3011eb1ea20a2572562071e52512501a42911e120124d2ec2132481dc2471fb1f819b2422412591d62de23e23c1f21d22d72392381ec1cc2332321fe2c91c718c22d2441e322a2291c31862241dd2231be1bd1da22023621e2b421b17d1b42522152141ce2111af1771cb20f1ae20b2211a91c52982061a516e23d2022001bc1a01fd19f1fc1682831b619a1f61f31961f11b022815f1ee1ed1ad2751911901e81e726e1a715918b1e41a11df1de26019e1f01501821d91d81811aa1d51981d317c14a1d01cf19217824b18f1ca1c91db1731c41891c11c016d19518313b1bb1691ba1cd1e91b722f1b516317a1b213215e1ac1741ab15a1a81711a61b821a1d41a215515419d16512320c19919716214b2051941931bf11d15c14614518d18a1f714018815318511418413c17f14d17e13710e13617b1e214718717613117514412d17010516f13e16c12816a1270ff1671381661221351c617214116116012f15b0f61801191581181571291641b10f015212611315114e10f14c12012c1491a310a16b0e711a14319c14214f13f1040e113d10011113918e13415610b0fa13010812e0f512b12a0d20f11791240fc0ec1210eb11f0f911c0c911b0f31160e211511e11215d0dd0dc0ea10d10c0d71070ba0e41060d31031011480de0b40fe1090fd0ce0db0cd1170f80f70c813a0d50f20ab0c40fb1330ef0cf0d80ee0cc0bf0be0a50e90e81020e51250c60b90e30e00c009c0e60da0bd0d90b00af0c30d60ed1100960d40b70aa0d00a60b10cb08d0c70a10c50c20a80c108709b0f40bb0a20970b809f0b60b307e0910b20df0b50ad08c0ac0780930a90880900a40a30d108308208a09e0ca09d0ae09a0a00980690950790810940bc08f07408e07b07309209908906006e07508608507206a0a708007f06c06507c06406f07a07d07708406605f05106307105b07006d08b05d04b06b05605506705705a05006205404205e05c07604e05905804704603c04805206804104f04d03d06104a03304903f04c03804404303902d05304003603204503b03a02e03503702403402803102a03e02f02702c01e02302b03002901f02102602501a02001901501d01801c02201b01700f01601201001301100b00e00a00900d008005003001000 >>> (12*j)) % 4096

private def rank (n : Nat) := (0xba8ae4ae3c15be7ade9e6addbe6c14adcadaba3a75be4ba2ad7ad5c13be28abb9fad2be1c12acface9d5be0bdeb9baccacbc11a66ac9b99ac8bdcc10ac489bb97bdbbdab95ac0abfb57bd8abcb91abbbd6c0f891abab8fbd5bd4b8dab588bc0ebd2ab4b8aab1bd1b4aaafaadb86bcfbceb85883aa9c0dbcdaa7b83aa6a40c0caa3aa2b7fbcbbca9a7a9da9cc0bbc9a9ab7b872bc7c0aa98a95b77bc6a2fb75a93a91c09bc5a8e995a8cbc4c08a88a87b71a24bc2b6ea85a83c07bc0861b6ca80bbfc06a7fa7d984bbdbbcb69a79a78c05a12a76b66a73bbac04a71852b63bb9bb7b62a6da6bb22bb6a6ab5ea69bb4c03848a65b5cbb3bb2b5aa61842c02bb0a5db59a5cbaeb19a5ba59b54badbacb52835a57c01baaa55b4fa529efc00a50a4fb4dba7ba6955a4ba4abffba5a47b46827ba4bfea43a41b44ba09dcb42a3ea3dbfdb9ea39946a37b9cbfca36a35b3d9ceb9ab3ba32a30bfbb98812b38a2ab96bfaa29a26936b93b92b34a23a21bf99bea1fb32a1db8ebf8a1b802b2eb8bb89b2ca18a16af1b88a14b2aa11b84bf77faa0eb28b82b81b26a0b7f7bf6b7ea09b21a08b7cae7a03a02b20b7ab79b1d7ec9ffbf5b769fdb1a9fb998bf49fa9f9b17b73b729039f49f3bf3b6f9f1b127ddb6dbf29ee9edb0fb6a986b0e9e99e7bf1b689e48f59e2b67bf09df9deb0997bb64b069db9d9befb617c7b059d4b60bee9d39d08e6b5db5bb009cb9cabed9679c8afd9c6b58bec9c37b9afbb55b53af89c09bda9fb509bbaf59b9b4ebeb7ae9b7af3b4bb49af29b47a8beab489b2aed9b1b45a8b9ad9acae9b43b41ae879e9a8be9b3f9a6ae59a3943be89a299fadfb3cb3a8b499c99abe5b37997ad978fb36be3993992ad3b33932ad098e98dbdfb3198a8a3988b2fbdd985983ac6924b2bac297f97ebd9b2977aabd97cb27bd797797588fb25b23ab6973971bd3913970ab296db1fbd096a76eaacb1cb1baaa966965a45b18962aa5961b16bcc76395ea9eb14b13a9b95b75dbc8b10959a97957b0da2e953952a90b0cb0aa8d75294fbc3b0894ca8694a8ecbc1948947a82b04b0385f941940bbeb0193fa7a741afebbb93c93aa74afc8dca70935934bb8af993084d92eaf7bb592c92ba678d2af4a63929927bb1af0730a5e923aeebaf92091f83aaebaeaa58919918bab8c0916a53914ae6ba9911722a4dae2ae0a4990f90d9e3adb908a46906ad8ba1719904a3fad4ad1a3b900713b9dacd8fda348fcaca9cd8f98f8a2dac5ac3a2b7088f4b94abe8f2a258ef895b908ed8eba1eab9ab78078e98e7b8cab38e5a196f8aaeb878e28e1a10aab880a0f8db8dab80aa48d97f58d7aa0b7d8d58d4a04875a99a018cf8cdb78a946e39fe8caa92b748c88c77e4a8aa899f58c48c2b708668be9f08bca81b6b8b96d29eba7ca7b9e58b58b3980a778b09e08aea72b656ca8aa9daa6fa6e9d68a66c7b5fa688a49cf8a1a6496b89e89d9c9a60a5f9c76bd899b56a5a8969c2893837b5188e88d9baa54a517af888887b4ca4c8869b36aea48b4788287f9aea448239ab87e87db40a3c87a79b878a38b3e8748739a1818a3399e86f86eb39a2c69999686aa28b3586986878ba22a2098f864863b3080686098785da1ab2d859689981a15a1397d85785691da0d85197884fa0ab2467d84c972a06a0596f846677b1ea008439688419fc90983e83c9639f89f796066f836b159f283395d8307dbb1182e82d9589ea9e875882a829b0b9e18259506619ddb0782181f9499d77c994581b81ab029d28197458159ccaff81381193b7bd9c593780f80eafa9c164d92f80a9bcaf68088057349b89b69288007ffaef7a77fd9217fc9b0aec7f963e91a9aa9a99177f27f18bd9a47ef9107ee9a0ae16337ea90b99b9999077e762cad69947e29027e19908a87de7dc8ff98b9898fb6237d8ac79827d68f67d177fac17d07cf8f097a9797027cb7caab89747c58e861596eab07c17c08e396976d8de7bb7baaa89647b86ed7b595faa17b37b28d376095a8d17ad7aba969566018cb7a6951a8f7a37a26dc94e94d8c379f79da8474c79a8bb799942a7e7965f18b793e93d8b179279185593878d8ac78c933a6c5e57898a592d92a8a27845e0a6292678389a78192283d77b77989791c91b8905d6778a56915775889774723a4e77277088490e90a6ac76b768a4290576687c5c7901a3a7627618768fe70f87175a759a318f775669b7548f3a2775174f8677038ee86574d74aa1c8ea5b685e7468e4a177427406878e08dd85473e73ca0c6ee73b84e7388d6a077355a78478d08ce8447327317e98c972c83b72b8c59f659d7288348c18bf8317245969ec8b872182c71f8b67d471d71c8248af8ad82258b7179d88a971481c7116c59d170d70c81489f89c6547097069c489870480d57d8929bf7016ff80988c6b48016fb6fa9b58856f56426f28819af6f16ef7f86a487b7f36ea6e99a58775667ed6e687099d6e26e162e86c86b7e56dd6db9916926d97df6d786298c6d55597d985c85a7d76d06cf77e8586cc7ce6cb85097654f6c87c684b84a7c46c254a96c8456c07be6be83f76a6bb6b97b78398387b45426b595c82f6b37ac6b26669546af6ad7a58288265fe6a76a594b8206a379c53281d9446a069f79581665679369c69a9398106965e969480b93168f68d78864980478568c68b9257fe51c7806847fb91e6836825d97f67f477767c67b9126366787736767eb90c67350e7697e67e376566e66c7167e066a75f6697da8fa5046647577d57d37536624fe8f17cd65d74e65c7c86fe6596577477c37c27434f16558df7bc65273d65060a8d864c64b7377b17b05a56466458cc7a964372d4e37a48c664063d7297a05f772763a6398ba7986355936327948b262f62d71b5ec78e71862a6298a778a4d07106247868a062262057f78277d70561d61c8945da61870061677688a6144c06f977176f6f461060f6aa76760d6ec6087648794b76066e875c75b6e56034b286d7555ff6de5fd7506935f85f66d874b7496d44aa5f385b7445f06ce5ee5b08535ea5e86c973a73954e5e35e28497335df6c149a72f8405dd5dc6b872a59e6b75d55d38327255d253c5cf72082b5cd5cc6ab59071a6a65c95c881e7154836a15c370e8175c15c052a70a7076975bc5bb80c57b5b968e5b86fd8035b547668a6f76f66855b15af6416f05ab67f5aa6eb7f046c5a66796e76e46755a24657e86df5a067159c6da6285995976686d36d166545b5917d26cd58f66058d5517cc58958765b6c66c44f55855837bf6bf57e65344d6ba7b657a57864a6b653e6475755747aa6b05734e456f6a97a156d56c63b5336a263856756579769e43a63056369879056155f4d169169062655c55a78752055761f55568677c55342961a68167e61754d54c5d167a54861254667476c42054460b67066d60754141975e66753b60453a6635be5375365fc65f65e5f541053174865852f5f252c4f273f5285275eb65164e4a15265227366485215de40164472e51b51a5db63f4df5d751651572663751248d51163171e50f50b5ca4d462b5c65095087126253ec5c250362170b50150047b61b6195ba4f94f76fc4c34f65b34f36116f34f03df5ae60c6095a94ed4ec5696054e65a34e56006e03d34e059f5fb5f959a4dd3ce6d65f44db5924d85ef5544d74d558a5e75e65863c24cf6c35e14cc5804cb4986bc4c94c75795d85d44484c54c16b15ce4bf5713b55cb6a84bc4ba56b5c54845684b54b469d5bf4b14364b05bd6954ad4ac55d4785b75584a84a66885b23a25524a35ac6804a049f4255a85a454749b49967246449654349259b66b49139253d59559453948c4894ff58e48753448658865a38848152d58258152947d38364f57c4795234775764e847547151d57257051937846f63c56a46d51446a43b63446746650c5625603f246145f62755b45e50536955661e4594584fd5504284f84544536135494513e145054560e44b4494ee41b5404e94464456025383554e14415355fa43f43e3cd53052e4d94394385ed4084344d34335255e44313474cd51f51e4ca42d42b4935174274c64235135d03394224bd50d50a4bb41d3365c45074174b341650247f4144114af4fb4fa4ab32b40c5b44f440a4a54093de5ad40540449e4eb4ea39b4023ff5a14e23fd49431b4de5983fa3f948e4da3c948a3f53f358c4d23f138a3ef4ce5843ea3e947e3bc4c847a3e63e55774c430a4723e24be56e3dd3dc3774b94b846b3d83d75643ac3d44633d24ae55e3cf2fb45d4a94a745a3c73c642a4a23c54553c149d54b2f03c044f49749544a3bb2eb53f48f3b84443b748b4133b33b244048548243d2e03ae52b4803ab4353a73815243a53a442e4744703423a139f51846e39c4242d146951039939741e46236d41c39439150645c39033138f4574fc38c38b40e36145240b3853844ef44c2bc40337e4474e737b37a31f4434423fb3753734dc34e3723f73714374d636e2ad3f04324303eb3683673bd42c3653e73624264c22a435f3e042141f3db35c29e4b64183593d63574153aa3523513d040f40d3cb29434d4a440734b3c334a32449c3463443be3fe3fc2ed34033e4903f833a3b62873f44883373353b03ee3123ad33232f47c3e832e2d932a3e44733283273a03053da39d3233224683d527239631d3d14603193182c83ca3c838e3163154562f53143863103bf44e30d26137f3ba3b937d3093073543b43043743023af43c2592ff36f3a93a836c2fd25242f3a32f83662f639e33f2f42f236039a39835d2472ec41a3932e83582e62c44122e32e234f3893872952de2dd4063822da34923a37c4002d72d63413762b333b2d02cf3f63702cc2832ca36a3ed2c72c63302a836332d2c32c13e335e2263252bd35b3d92b92b827335635331c2b42b23cc2962b03172af34c3c42ac21731134534330e2a72a62ea33c2a33082a03383b120b29d3013343332fe29a2063a632c2972f92923262d529028f2f33213202ee1fe28c39531a2892e728826a38d2842822e131330f23d27d27c38030b27a2d81eb3063792772762d23002582ce27026f36b2fc26d22b26c2f73642662642c024a2ef2bf26226035a2e91d92b725c2e435025b25a21b2df2dc2ae25425334823824f2a924d2d433d24b1cc2a12cd2cb29f2452442802c52422992402c23291bf23c2912bb2ba28d2371ba31e2b523428a2322b126b23022e2812ab2aa27f1b222a30c2a522827922720d30322222127429c29b1e721e21d2fa2932182691a028e2f121521326328b1fa25f20f20e2e528520a1d520927e2db2052042511ed27824e2012002d327518c2481fb26e2c91f81f71c426726523e1f41f22be1dc1ee2391ec25e2b61ea17d23125725622f1e61e52162501e32291df24c2a21751dd2232462432201d817029823f1d42191d323b1ff1d01ce2122352332111661c928622d1c82081c61b027b1c21c120322522418e1bc1bb27121f1b61f915721a2681b41b31f321419c1ef1ad1ac25d20c1a917c1a72072551a41a31e418f2021e019e19d2491fd1411da19a1f624119819716d1f11f01d219219023617e18d1cb18b1e822c1881321c51e21de1c01851831aa1db1811b917f1d721c12617b1b51d11cf1b11781202101ca1741a81731c719516f16e1a21be1bd19f1161681fc1b71671991641551f51621601941ae1ab13915e15c1e91a61581891091a11e115415218419b14018014f14d1d619614b1241491911cd14614417713318a17213e13d1c31860f816b13b1821b813713511417a17916313012d1af11e12c15d12a1711a51270ea15616a16915112111f13f16511d14c11a15f1930dd11714515b1591421150d718715311113c10f15012810d10c13414a14812f0ca1081761431051291030fa16c1010ff1221381360e10fd0fb16112e0f91180ba12b15a0f40f31131250e61100f10ee14e11c0ec0cc0eb1191470e70e51070d81121020e00df13a10e0a80fe0db10a1310d60d30bb1061040f50ce0cd1230c30cb0ef0c70fc11b0c609d0e90f70f60e30c20c00d40f20bc0dc0b80ed10b0910b50d50e40e20d20b208c1000de0b00c90ae0d90bd0ad0ab0c50d10d00c10810a70f00c80a40b70a209c0e80a109e0b30bf0be08a09b0990da0b60960ac0710b40cf0930920a60af0880a308d08b0c40a908907a0870a50b908508209707b09f09408007e0b109a05d08e0790950aa07507406609008f08307006f0a006806c07d06908409806704e07607f07c07306105f06a07705e06e05a07208604505706506d06b06205304007806405005c04f06005504c04b05605905805203504606305404304d04203b05b03f03d04704a04903103903805104403403c02604104803002f03703a02c03302d02a03e03202801f02502e03602302002701e02902401b01a02b02101201c01801d02201501301101901701401000e01600b00b00d00a00c00f008005009009007006004003003003002002001001000 >>> (12*n)) % 4096

private def verify (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => test k && verify test k

private theorem correct {test : Nat → Bool} {m : Nat} (h : verify test m = true)
    (n : Nat) (hn : n < m) : test n = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [verify, Bool.and_eq_true] at h
    by_cases e : n = m
    · subst n
      exact h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 20000000 in
private theorem sorted :
    verify (fun j => decide (win (pos j) < win (pos (j+1)))) 3093 = true := by
  decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 14000000 in
private theorem inverse :
    verify (fun n => decide (rank n < 3094 ∧ pos (rank n) = canon n)) 3100 = true := by
  decide +kernel

private theorem lt_of_lt (i j : Nat) (lt : i < j) (hi : j < 3094) :
    win (pos i) < win (pos j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have ht : win (pos j) < win (pos (j+1)) :=
      of_decide_eq_true (correct sorted j (by omega))
    by_cases h : i = j
    · subst i
      exact ht
    exact Nat.lt_trans (ih (by omega) (by omega)) ht

theorem finite (m n : Nat) (hm : m < 3100) (hn : n < 3100) :
    win m = win n ↔ canon m = canon n := by
  have am : rank m < 3094 ∧ pos (rank m) = canon m := of_decide_eq_true (correct inverse m hm)
  have an : rank n < 3094 ∧ pos (rank n) = canon n := of_decide_eq_true (correct inverse n hn)
  rw [← (normal m).2.2, ← (normal n).2.2, ← am.2, ← an.2]
  constructor
  · intro eq
    rcases Nat.lt_trichotomy (rank m) (rank n) with h|h|h
    · exact (Nat.ne_of_lt (lt_of_lt _ _ h an.1) eq).elim
    · exact congrArg pos h
    · exact (Nat.ne_of_lt (lt_of_lt _ _ h am.1) eq.symm).elim
  · exact congrArg win

private def seg (n : Nat) : Nat → Nat
  | 0 => n+1
  | k+1 => Nat.lcm (n+1) (seg (n+1) k)

private def product (n : Nat) : Nat → Nat
  | 0 => n+1
  | k+1 => (n+1) * product (n+1) k

private def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fac k

private theorem tail (n k : Nat) : product n (k+1) = (n+k+2)*product n k := by
  induction k generalizing n with
  | zero => exact Nat.mul_comm _ _
  | succ k ih =>
    rw [product, ih, product, show n+1+k+2 = n+(k+1)+2 by omega, Nat.mul_left_comm]

private theorem mem_dvd (n k x : Nat) (lo : n < x) (hi : x ≤ n+k+1) :
    x ∣ seg n k := by
  induction k generalizing n with
  | zero =>
    have hx : x = n+1 := by omega
    subst x
    exact Nat.dvd_refl (n+1)
  | succ k ih =>
    rw [seg]
    by_cases he : x=n+1
    · rw [he]
      exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_trans (ih (n+1) (by omega) (by omega)) (Nat.dvd_lcm_right _ _)

private theorem seg_pos (n k : Nat) : 0 < seg n k := by
  induction k generalizing n with
  | zero => exact Nat.succ_pos n
  | succ k ih => exact Nat.lcm_pos (Nat.succ_pos _) (ih _)

private theorem seg_div (n k : Nat) : seg n k ∣ product n k := by
  induction k generalizing n with
  | zero => exact Nat.dvd_refl _
  | succ k ih =>
    rw [seg, product]
    exact Nat.lcm_dvd (Nat.dvd_mul_right _ _)
      (Nat.dvd_trans (ih _) (Nat.dvd_mul_left _ _))

private theorem prod_bounds (n k : Nat) :
    (n+1)^(k+1) ≤ product n k ∧ product n k ≤ (n+k+1)^(k+1) := by
  induction k generalizing n with
  | zero => simp [product]
  | succ k ih =>
    obtain ⟨hl, hu⟩ := ih (n+1)
    rw [product, Nat.pow_succ, Nat.pow_succ (n+(k+1)+1) (k+1), Nat.mul_comm (n+1)]
    constructor
    · exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) hl)
    · rw [show n+1+k+1=n+(k+1)+1 by omega] at hu
      exact Nat.mul_le_mul hu (by omega)

private theorem common (L n k : Nat)
    (h : ∀ x, n < x → x ≤ n+k+1 → x ∣ L) : product n k ∣ fac k * L := by
  induction k generalizing n with
  | zero =>
    rw [fac,Nat.one_mul]
    exact h (n+1) (by omega) (by omega)
  | succ k ih =>
    have h1 := ih n (fun x a b => h x a (by omega))
    have h2 := ih (n+1) (fun x a b => h x (by omega) (by omega))
    have d1 := Nat.mul_dvd_mul_left (n+k+2) h1
    have d2 := Nat.mul_dvd_mul_left (n+1) h2
    rw [← tail] at d1
    change product n (k+1) ∣ (n+1) * (fac k * L) at d2
    have good := Nat.dvd_sub d1 d2
    rw [← Nat.sub_mul, show n+k+2-(n+1)=k+1 by omega, ← Nat.mul_assoc] at good
    exact good

private theorem bounded (m n : Nat) (hn : n ≤ 1024) (he : win m = win n) :
    m < 3100 := by
  change seg m 7 = seg n 7 at he
  have h1 := Nat.le_of_dvd (Nat.mul_pos (show 0 < fac 7 by decide) (seg_pos m 7))
    (common (seg m 7) m 7 (mem_dvd m 7))
  rw [he] at h1
  have pn : 0 < product n 7 :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos _)) (prod_bounds n 7).1
  have h2 := Nat.le_trans (Nat.le_of_dvd pn (seg_div n 7)) (prod_bounds n 7).2
  have h3 : (m+1)^8 ≤ fac 7 * 1032^8 :=
    Nat.le_trans (prod_bounds m 7).1 (Nat.le_trans h1
      (Nat.mul_le_mul_left _ (Nat.le_trans h2 (Nat.pow_le_pow_left (by omega) _))))
  by_cases h : m < 3100
  · exact h
  have hd : ¬ 3101^8 ≤ fac 7 * 1032^8 := by decide
  exact (hd (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) h3)).elim

-- Scale every entry in the lcm by the same factor. This avoids factoring
-- the potentially unbounded endpoints of either interval.
private theorem scale_seg (A M n k : Nat)
    (h : ∀ x, n < x → x ≤ n+k+1 → A * x ∣ M) : A * seg n k ∣ M := by
  induction k generalizing n with
  | zero => exact h (n+1) (by omega) (by omega)
  | succ k ih =>
    rw [seg, ← Nat.lcm_mul_left]
    exact Nat.lcm_dvd (h _ (by omega) (by omega))
      (ih (n+1) (fun x a b => h x (by omega) (by omega)))

private theorem end_dvd (A n k L : Nat)
    (ha : A ∣ seg n k)
    (g : ∀ x, n < x → x ≤ n+k+1 → Nat.gcd A x ∣ L) : A ∣ L := by
  apply Nat.dvd_of_mul_dvd_mul_right (seg_pos n k)
  apply scale_seg
  intro x lo hi
  rw [← Nat.gcd_mul_lcm A x]
  exact Nat.mul_dvd_mul (g _ lo hi) (Nat.lcm_dvd ha (mem_dvd n k x lo hi))

private theorem small (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) : i ∣ 360360 := by
  have h : ∀ j : Fin 15, j.val+1 ∣ 360360 := by decide +kernel
  have ht := h ⟨i-1, by omega⟩
  change i-1+1 ∣ 360360 at ht
  rwa [show i-1+1=i by omega] at ht

private theorem near (m n : Nat) (lt : n < m) (hd : m ≤ n+8) (he : win m = win n) :
    m < 3100 := by
  change seg m 7 = seg n 7 at he
  have hl : n+1 ∣ 360360 := by
    apply end_dvd (n+1) m 7
    · rw [he]
      exact mem_dvd _ _ _ (by omega) (by omega)
    intro x lo hi
    exact Nat.dvd_trans (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      (small (x-(n+1)) (by omega) (by omega))
  have hr : m+8 ∣ 360360 := by
    apply end_dvd (m+8) n 7
    · rw [← he]
      exact mem_dvd _ _ _ (by omega) (by omega)
    intro x lo hi
    exact Nat.dvd_trans (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      (small (m+8-x) (by omega) (by omega))
  have hg : Nat.gcd (n+1) (m+8) ≤ 15 :=
    Nat.le_trans (Nat.le_of_dvd (show 0 < m+8-(n+1) by omega)
      (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))) (by omega)
  have hu : (n+1)*(m+8) ≤ 15*360360 := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul hg (Nat.le_of_dvd (by decide) (Nat.lcm_dvd hl hr))
  by_cases h : m < 3100
  · exact h
  have hl' : 3093*3108 ≤ (n+1)*(m+8) := Nat.mul_le_mul (by omega) (by omega)
  omega

-- For disjoint intervals with starting gap d+8, every difference of
-- one later entry and one earlier entry is in [d+1,d+15].
private theorem window_dvd (m n d : Nat) (hd : m=n+d+8) (he : win m = win n) :
    win m ∣ seg d 14 := by
  change seg m 7 = seg n 7 at he
  have member (x : Nat) (lo : m < x) (hi : x ≤ m+7+1) : x ∣ seg d 14 := by
    apply end_dvd x n 7
    · rw [← he]
      exact mem_dvd _ _ _ lo hi
    intro y a b
    exact Nat.dvd_trans (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      (mem_dvd d 14 (x-y) (by omega) (by omega))
  have h := scale_seg 1 (seg d 14) m 7 (by
    intro x lo hi
    rw [Nat.one_mul]
    exact member x lo hi)
  rw [Nat.one_mul] at h
  exact h

private def smallMultiples : Nat :=
  1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000

set_option maxRecDepth 6000 in
private theorem fifteen : verify (fun d =>
    decide (seg d 14 ∣ smallMultiples ∧ fac 7 * seg d 14 < 12547^8)) 249 = true := by
  decide +kernel

private def exclude (m : Nat) : Bool :=
  if win m ∣ smallMultiples then
    verify (fun i => decide (win m ≠ win (m-(i+8)))) 249
  else true

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part0 : verify (fun i => exclude (3100+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part1 : verify (fun i => exclude (4050+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part2 : verify (fun i => exclude (5000+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part3 : verify (fun i => exclude (5950+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part4 : verify (fun i => exclude (6900+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part5 : verify (fun i => exclude (7850+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part6 : verify (fun i => exclude (8800+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part7 : verify (fun i => exclude (9750+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part8 : verify (fun i => exclude (10700+i)) 950 = true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem part9 : verify (fun i => exclude (11650+i)) 950 = true := by
  decide +kernel

private theorem checked (m : Nat) (lo : 3100 ≤ m) (hi : m < 12600) :
    exclude m = true := by
  by_cases h0 : m < 4050
  · have hx := correct part0 (m-3100) (by omega)
    change exclude (3100+(m-3100)) = true at hx
    rwa [show 3100+(m-3100)=m by omega] at hx
  by_cases h1 : m < 5000
  · have hx := correct part1 (m-4050) (by omega)
    change exclude (4050+(m-4050)) = true at hx
    rwa [show 4050+(m-4050)=m by omega] at hx
  by_cases h2 : m < 5950
  · have hx := correct part2 (m-5000) (by omega)
    change exclude (5000+(m-5000)) = true at hx
    rwa [show 5000+(m-5000)=m by omega] at hx
  by_cases h3 : m < 6900
  · have hx := correct part3 (m-5950) (by omega)
    change exclude (5950+(m-5950)) = true at hx
    rwa [show 5950+(m-5950)=m by omega] at hx
  by_cases h4 : m < 7850
  · have hx := correct part4 (m-6900) (by omega)
    change exclude (6900+(m-6900)) = true at hx
    rwa [show 6900+(m-6900)=m by omega] at hx
  by_cases h5 : m < 8800
  · have hx := correct part5 (m-7850) (by omega)
    change exclude (7850+(m-7850)) = true at hx
    rwa [show 7850+(m-7850)=m by omega] at hx
  by_cases h6 : m < 9750
  · have hx := correct part6 (m-8800) (by omega)
    change exclude (8800+(m-8800)) = true at hx
    rwa [show 8800+(m-8800)=m by omega] at hx
  by_cases h7 : m < 10700
  · have hx := correct part7 (m-9750) (by omega)
    change exclude (9750+(m-9750)) = true at hx
    rwa [show 9750+(m-9750)=m by omega] at hx
  by_cases h8 : m < 11650
  · have hx := correct part8 (m-10700) (by omega)
    change exclude (10700+(m-10700)) = true at hx
    rwa [show 10700+(m-10700)=m by omega] at hx
  have hx := correct part9 (m-11650) (by omega)
  change exclude (11650+(m-11650)) = true at hx
  rwa [show 11650+(m-11650)=m by omega] at hx

private theorem disjoint (m n : Nat) (sep : n+8 ≤ m) (hi : m ≤ n+256)
    (he : win m = win n) : m < 3100 := by
  let d := m-(n+8)
  have hd : m=n+d+8 := by unfold d; omega
  have hl : d < 249 := by omega
  have hs : seg d 14 ∣ smallMultiples ∧ fac 7 * seg d 14 < 12547^8 :=
    of_decide_eq_true (correct fifteen d hl)
  have hw := window_dvd m n d hd he
  have hu := Nat.le_of_dvd (seg_pos d 14) hw
  have hb := Nat.le_of_dvd (Nat.mul_pos (show 0 < fac 7 by decide) (seg_pos m 7))
    (common (seg m 7) m 7 (mem_dvd m 7))
  have hp : (m+1)^8 < 12547^8 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (prod_bounds m 7).1
      (Nat.le_trans hb (Nat.mul_le_mul_left _ hu))) hs.2
  have hm : m < 12546 := by
    by_cases h : m < 12546
    · exact h
    exact ((Nat.not_le.mpr hp) (Nat.pow_le_pow_left (by omega) _)).elim
  by_cases h : m < 3100
  · exact h
  have hcheck := checked m (by omega) (by omega)
  unfold exclude at hcheck
  rw [if_pos (Nat.dvd_trans hw hs.1)] at hcheck
  have hn : win m ≠ win (m-(d+8)) := of_decide_eq_true (correct hcheck d hl)
  rw [show m-(d+8)=n by omega] at hn
  exact (hn he).elim

/-- Complete equality test for two blocks, provided the later start is below
3100, the earlier start is at most 1024, or the starting gap is at most 256. -/
theorem classification (m n : Nat) (lt : n < m)
    (hc : m < 3100 ∨ n ≤ 1024 ∨ m ≤ n+256) :
    win m = win n ↔ canon m = canon n := by
  constructor
  · intro he
    have hm : m < 3100 := by
      rcases hc with h|h|h
      · exact h
      · exact bounded m n h he
      by_cases hd : m ≤ n+8
      · exact near m n lt hd he
      exact disjoint m n (by omega) h he
    exact (finite m n hm (by omega)).mp he
  · intro h
    exact (normal m).2.2.symm.trans ((congrArg win h).trans (normal n).2.2)

/-- In this range every repetition has starting gap at most two. -/
theorem separation (m n : Nat) (gap : m ≥ n+3)
    (hc : m < 3100 ∨ n ≤ 1024 ∨ m ≤ n+256) : win m ≠ win n := by
  intro eq
  have he := (classification m n (by omega) hc).mp eq
  have ht := (normal n).1
  have h : m ≤ canon m + 2 := by
    unfold canon
    split
    · omega
    split
    · omega
    split
    · omega
    split
    · omega
    split <;> omega
  omega

end EightBlocks

open Finset OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2 in
private theorem EightBlocks.asFold (n : ℕ) : Finset.lcmInterval n 8 = EightBlocks.win n := by
  have hs : Finset.Ioc n (n+8) =
      {n+1, n+2, n+3, n+4, n+5, n+6, n+7, n+8} := by
    ext x
    simp only [mem_Ioc, mem_insert, mem_singleton]
    omega
  simp only [Finset.lcmInterval, hs, Finset.lcm_insert, Finset.lcm_singleton, id_eq,
    nat_normalize_eq, gcd_lcm_eq_nat_lcm, EightBlocks.win]

/-- The interval-classification version of the result. -/
theorem EightBlocks.lcmInterval_eq_iff (m n : ℕ) (lt : n < m)
    (hc : m < 3100 ∨ n ≤ 1024 ∨ m ≤ n+256) :
    Finset.lcmInterval m 8 = Finset.lcmInterval n 8 ↔
      EightBlocks.canon m = EightBlocks.canon n := by
  rw [EightBlocks.asFold, EightBlocks.asFold, EightBlocks.classification m n lt hc]

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro m n _ upper gap
  rw [EightBlocks.asFold, EightBlocks.asFold]
  exact EightBlocks.separation m n (by omega) (.inl (by omega))
