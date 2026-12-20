# GitHub 研究資料集　相異なる法と nearly disjoint 被覆

2026年12月20日調査　｜　24 リポジトリ、移管前後の版を含めた 27 ファイルをコミットに固定

最初に読む資料は [報告387](https://github.com/the-omega-institute/trureturing/blob/8a4bb8108625ba02b125a09f8f4fd9c9eaeb0c51/docs/reports/erdos7-odd-covering/profile-notes/arithmetic/387-cyclic-crt-prime-capacity-and-forced-crowded-stars.md)、[Fang の新版](https://github.com/F1Justin/MathLab/blob/599b7fe1d4a46cbcd5e3983ec37dd3c1b9c602a7/papers/editions/odd-coverings/ternary-tower.tex)、[問題 #204 の Lean 証明](https://github.com/Woett/Lean-files/blob/64f0ff5a89f7e1deaff80f2af07d42e1649cd569/ErdosProblem204.lean) です。いずれも「互いに素でない二法の類は交わらない」という条件を扱います。GitHub に置かれた研究報告と、著者が公表した論文の版、問題を登録しただけのファイルを分けました。

## 1　9月20日の報告387が変える位置づけ

[The Omega Institute, trureturing PR #9009](https://github.com/the-omega-institute/trureturing/pull/9009) は2026年9月20日にマージされました。本文は [Cyclic CRT witnesses and local prime-capacity noncoverage](https://github.com/the-omega-institute/trureturing/blob/8a4bb8108625ba02b125a09f8f4fd9c9eaeb0c51/docs/reports/erdos7-odd-covering/profile-notes/arithmetic/387-cyclic-crt-prime-capacity-and-forced-crowded-stars.md) です。11月29日付の [Fang の Hexagon v1](https://hexagonmath.org/2611.01337v1) と、約数閉族における分類・非被覆が重なります。PR のマージ日を基準に時系列を記録します。この順序だけから、研究者同士の影響や世界初を判断することはできません。

有限な法集合 $D$ と $L=\operatorname{lcm}(D)$ に対し、素数 $p\mid L$ を頂点とし、ある $d\in D$ が $pq$ の倍数なら辺 $pq$ を引きます。次数を $g_p$、$\epsilon_p=\mathbf1_{p^2\mid L}$ とします。

$$
K(D)=\{p:p\mid L\}\cup\{p^2:p^2\mid L\}
     \cup\{pq:p<q,\ \exists d\in D,\ pq\mid d\}.
$$

報告の CC3・CC13・CC15 は二段階に分かれます。

1. すべての $p$ で $g_p+\epsilon_p\le p-1$ なら、**どんな剰余選択でも**覆えません。ND の仮定も約数閉包も不要です。巡回置換で ND 配置を作り、明示的な未被覆点を残してから Shearer 型比較を使います。
2. $K(D)\subseteq D$ なら、この不等式は ND 配置可能性の必要十分条件です。必要性は $p$ と、存在すべき $p^2$ および各 $pq$ が、法 $p$ の異なる剰余を占めることから従います。したがってこの範囲で NDCS は存在しません。

**差が出る例**　$D$ を $5,7,11,13$ とその二つずつの積すべて、さらに $5005=5\cdot7\cdot11\cdot13$ から作ります。$385$ を含まないので約数閉ではありませんが、$K(D)\subseteq D$ です。全頂点で $g_p=3$ です。より小さな仮定で扱える範囲が実際にあります。

**一般化の限界**　同報告 §7 の $D=\{3,5,7,9,45,63\}$ では $15,21$ が欠け、$g_3+\epsilon_3=3>2$ です。それでも ND 配置は可能です。[再計数用スクリプト](../../experiments/check_literature_examples.py) で確認した報告の剰余列 $(0,0,0,1,11,50)$ は $315$ 点中 $110$ 点を残し、被覆の反例にはなりません。

**今回の原稿への帰結**　NDCS の法集合は必ず $K(D)$ の要素を欠き、同時に少なくとも一つの素数で $g_p+\epsilon_p\ge p$ を満たします。上の二条件は同じ素数で同時に起こります。実際、後者を満たす頂点では、必要性の証明に使う $p,p^2,pq$ のうち該当するものが全て揃うことはありません。六素数についての計算機併用証明案が要求する平方因子と、この頂点が同一であるかは分かりません。

## 2　コミット固定の資料

リンク先の本文、定理宣言、または README を確認した範囲を記載しました。外部プロジェクトの Lean ビルドや証明書の実行は行っていません。各レコードの完全なハッシュとパスは [github-sources.json](github-sources.json) にあります。

### ND 条件と密度の最適化

| 固定した資料 | 何を扱うか | NDCS での使い方と制約 |
|---|---|---|
| [報告387](https://github.com/the-omega-institute/trureturing/blob/8a4bb8108625ba02b125a09f8f4fd9c9eaeb0c51/docs/reports/erdos7-odd-covering/profile-notes/arithmetic/387-cyclic-crt-prime-capacity-and-forced-crowded-stars.md) · the-omega-institute | §§1–4, CC3・CC13・CC15。次数条件と次数2までの約数がある場合の同値。 | 9月20日マージ版。10月の移管版では §7 末尾の先行研究への言及が増えた。 |
| [報告382](https://github.com/the-omega-institute/trureturing/blob/8a4bb8108625ba02b125a09f8f4fd9c9eaeb0c51/docs/reports/erdos7-odd-covering/profile-notes/arithmetic/382-prime-star-overlaps-and-no-prime-excess.md) · the-omega-institute | 素数の法を避けた後の根で、二素数の積を法とする類の重なりによる損失を評価。 | ND ではその重なり自体が禁止される。これは同じ根に置ける相手の数を制約する。 |
| [Fang v2.0.1](https://github.com/F1Justin/MathLab/blob/599b7fe1d4a46cbcd5e3983ec37dd3c1b9c602a7/papers/editions/odd-coverings/ternary-tower.tex) · F1Justin | 本文 §4 で約数閉族の exclusive 条件を確認。[版の記録](https://github.com/F1Justin/MathLab/releases/tag/divisor-coverings-v2.0.1)では外側三・四素数の範囲も扱う。 | [再計算資料の説明](https://github.com/F1Justin/MathLab/blob/599b7fe1d4a46cbcd5e3983ec37dd3c1b9c602a7/papers/editions/odd-coverings/README.md)によると Lean は接頭辞と巡回置換の部分。全証明は対象外。 |
| [#204 証明](https://github.com/Woett/Lean-files/blob/64f0ff5a89f7e1deaff80f2af07d42e1649cd569/ErdosProblem204.lean) · Woett | van Doorn が Aristotle を使用。`lemma_good` が有限 CD 族の密度公式、`T1` と `erdos_204` が全約数問題の結論。 | 最初に再利用を検討するのは `lemma_good`。最終定理を任意の法集合へ置き換えるだけでは一般化できない。 |
| [#204 定理文](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/204.lean) · google-deepmind | 問題文と上記ファイルへの参照。 | このファイル自体は `sorry` を含む。証明の所在と問題の索引を分離。 |
| [#278 定理文](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/278.lean) · google-deepmind | この版の `erdos_278_min` は被覆密度を最小にする同一剰余選択。 | ND に関係するのは最大被覆側。ここも `sorry` を含む。 |
| [#278 証明案](https://github.com/jackanderson123456/jsp000237-lean/blob/ca0776698dadaf782a0048f0cc82d403e603a8b4/Prize.lean) · jackanderson123456 | `jsp000237` は任意の正の法列で最大・最小と密度の極限を記述。[解説](https://github.com/jackanderson123456/jsp000237-lean/blob/ca0776698dadaf782a0048f0cc82d403e603a8b4/PROOF.md) は有限周期の計数を使用。 | ND 可能な小規模 D で包除公式と突き合わせる。ND 可能性を仮定する最適性定理とも区別。 |

### 極小被覆と既約法集合

| 固定した資料 | 何を扱うか | NDCS での使い方と制約 |
|---|---|---|
| [極小性と既約性](https://github.com/matebenyovszky/ozturk-adenwalla/blob/c6dacc31b7b33cbfa9d6823b3b959bd8a4ca830f/supplement/paper/main.tex) · matebenyovszky | Benyovszky。法を一つ削る場合と剰余も選び直す場合が異なる最初のサイズを調査。 | ND で両者が一致する理由は下記の等号条件。一般の極小被覆の例をそのまま候補にしない。 |
| [削除と周期](https://github.com/matebenyovszky/deletion-periods/blob/379fbb2f5fdbda73a2109ac2ab650155ac09da54/supplement/paper/paper.tex) · matebenyovszky | Benyovszky。極小被覆を許す法集合と部分集合の周期の制約。 | 真部分集合も極小被覆を許す仮定の有無を確認する。 |
| [#1189(i)](https://github.com/deetilya/erdos-1189-irreducible-covering-sets/blob/dc42a0d6008fd8e8bf50b07288336c5cbfb505f3/manuscript.tex) · deetilya | Wijaya。素数を加える方法で既約被覆集合を数える原稿。 | 既約集合の構成が ND 条件と両立する段階を調べる。漸近公式を本稿では使わない。 |

### 最小法・素数冪・計算証明

| 固定した資料 | 何を扱うか | NDCS での使い方と制約 |
|---|---|---|
| [square-free の最小法](https://github.com/mikianaa/squarefree-minimum-modulus/blob/20e5f751e17b94704e5474f158a914beca8a0d4c/README.md) · mikianaa | 初期 30 点の未被覆集合を保持する比較と、特定の比較での限界を報告。 | ND で許されない重複を初期の段階で除外する位置を比較する。 |
| [一般の最小法](https://github.com/mikianaa/minimum-modulus/blob/71b690251ce68838a7993f02163cf6b1e17c5be7/README.md) · mikianaa | distortion 法による上界と構成による下界の双方を扱う。 | 数値上界を出す手順と被覆例を確認する手順を分ける。 |
| [mod 4 補正](https://github.com/IEadCa1/covering-systems-c90/blob/5c6e57a7e5551e20976f4072b4af3d42efad4237/proofs/UPPER.md) · IEadCa1 | Taiheng Zhou、12月20日版。初期の剰余を 4 で分類し最初の二進桁の周辺分布を保持。 | 2 の指数を開放する際に参考になる。最小法 13000 以上が対象の上界案。ND への直接適用はできない。 |
| [丸め誤差と検証](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/blob/1114c5b51b0cd78d1145a5005fed5047445457e1/PROOF.md) · SonnyChecksIn | 一般の最小法について 13099 以下を報告。Arb、MPFR、負例テストを併置。 | 数値の再現と数式からの導出の監査を分ける参考。 |
| [Lean による比較法](https://github.com/gr-mk/min-modulus-lean/blob/c4e4f0dd777335e584d916e5e88f9ea08fffac50/MinModulus/Checker2Sound/Final14501.lean) · gr-mk | G. MacKenzie。`not_covers_14501` が最小法 14501 以上を排除。 | 大規模計算の証明を定理に接続する設計。ファイル冒頭の `native_decide` に関する注記に留意。 |
| [素数冪の接頭辞](https://github.com/Naszt/covering-system-papers/blob/a400a251241c12bc09172419343730076f8cb58a/papers/abstract-covering-system-framework/README.md) · Naszt | 素数ごとに根付き木を対応させる枠組みと検査器。 | 指数圧縮で削除したクラスがどの枝を占めたかを記録する設計に近い。 |

### 奇数法と偶奇分割

| 固定した資料 | 何を扱うか | NDCS での使い方と制約 |
|---|---|---|
| [奇数法の整除制約](https://github.com/Stroudmj00/odd-coverings-315/blob/0a3bd3f4ae4ac763736a8e957d0ec86a9846e66b/lean/Audit.lean) · Stroudmj00 | M. Stroud。`publicationCheck315` は相異なる奇数法の被覆なら任意の共通倍数が 315 の倍数とする。 | `Nodup` が必要。偶奇制限の後の重複度 2 には直接適用できない。 |
| [九素因子](https://github.com/MikeTheWiTness/odd-covering-systems/blob/8d3659375d5797e6b10603edfce5b6dceeddcd5d/proofs/odd-covering-shearer-proof.md) · MikeTheWiTness | 奇数法で最小公倍数の素因子が九つのときの Shearer 型評価。 | 九素因子という条件を維持して、ND の追加条件による改善を比べる。 |
| [有限周期の排除](https://github.com/ibrahimmian36/centurion/blob/76ed2325673ade215d8ce56e2c6d66bffd6d0ed4/README.md) · ibrahimmian36 | 相異なる奇数法について最小公倍数 10000 以下を除外する Lean プロジェクト。 | 有限上限を明示した検証の例。一般の非存在や ND の結果ではない。 |
| [#273 偶奇分割](https://github.com/jaredwilder/erdos273-covering-systems/blob/315057200aab14aac0b3049330722b314cf7dac8/README.md) · jaredwilder | 法がすべて p−1 で p ≥ 5 の素数。二つの面に法を分ける SAT と有限探索。 | 全法が偶数なので半分にしても法の衝突が生じない。ND の混合法の場合との違い。 |

### 完全分割と検証段階の読み分け

| 固定した資料 | 何を扱うか | NDCS での使い方と制約 |
|---|---|---|
| [完全分割](https://github.com/Varshavia/erdos947-1190-mirsky-newman/blob/6bd83c2069c20b41c6fde5a3c51f7f7ce41dba20/Solution.lean) · Varshavia | Mirsky–Newman の相異なる法による完全分割の非存在を扱う。 | 重なりが消えた場合の確認用。ND は互いに素な対に交差を許す。 |
| [可解群の分割](https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable.lean) · Jostamon | Menon の原稿に明記されたコミット。可解群について指数の重複を導く Lean ソース。 | 巡回群へ移しても分割の仮定は残る。 |
| [一般群の準備](https://github.com/SamuelSchlesinger/herzog-schonheim-conjecture/blob/590556da475d4f89fd074cc692810d0411b65da7/README.md) · SamuelSchlesinger | 余剰類分割の定義と小さい場合。 | 当該版は主予想に `sorry` が一つあると明記。一般群の解決として引用しない。 |
| [証明対象の登録](https://github.com/lean4human/L4H-20261211-105936-3B63-DistinctOddSquarefreeCoveringSystems/blob/b7df697d01ce8404df82b205773ca1248ed1340c/lean/targets.json) · lean4human | 相異なる奇数 square-free 法の問題を登録。 | 対象の登録と証明の提出は別。登録ファイルだけでは形式化の完了を確認できない。 |
| [停止した探索](https://github.com/DongGe0917/covering-system-sat/blob/504cc618f6697cf14b36d3e0d88044d3a950da38/README.md) · DongGe0917 | 二つの周期での SAT 探索を資源不足等で停止した記録。 | 有限探索の中断は負の証拠にならない。既存の証明とは別枠で参照。 |

### 報告の移管先

[報告387 移管版](https://github.com/the-omega-institute/trureturing-experiments/blob/80d407671ff57ec39cec5e7244b2fee1df2059c3/docs/reports/erdos7-odd-covering/profile-notes/arithmetic/350-399/387-cyclic-crt-prime-capacity-and-forced-crowded-stars.md) と [報告382 移管版](https://github.com/the-omega-institute/trureturing-experiments/blob/80d407671ff57ec39cec5e7244b2fee1df2059c3/docs/reports/erdos7-odd-covering/profile-notes/arithmetic/350-399/382-prime-star-overlaps-and-no-prime-excess.md) は、10月9日付で別リポジトリ trureturing-experiments に収録されています。9月の版と重複して二つの成果として数えないようにします。報告387の移管版末尾は、巡回による台の復元を [Jia・Li・Liu §3、特に式 (13)](https://arxiv.org/pdf/2504.09579#page=11) に遡っています。二素数の組に関する剰余制約を巡回的にたどる点を確認しました。

## 3　個別の PR と、検索上の注意

- [atlas-lean #14878](https://github.com/facebookresearch/atlas-lean/pull/14878) は12月3日にマージされた素数冪の場合の CD 密度補題です。[#13442](https://github.com/facebookresearch/atlas-lean/pull/13442) は Adenwalla の Lemma 3.1 に対応する個別作業です。全約数族に対する一つの完結した証明は上表の van Doorn 版から追えます。
- [報告387の数値例](https://github.com/the-omega-institute/trureturing/blob/8a4bb8108625ba02b125a09f8f4fd9c9eaeb0c51/docs/reports/erdos7-odd-covering/frontier/cover-geometry/cd_prime_capacity_controls.json) と [その生成プログラム](https://github.com/the-omega-institute/trureturing/blob/8a4bb8108625ba02b125a09f8f4fd9c9eaeb0c51/docs/reports/erdos7-odd-covering/frontier/cover-geometry/cd_prime_capacity_controls.py) は本文の例を点検するためのものです。一般の証明は本文 §§2–4 にあります。[報告382の PR](https://github.com/the-omega-institute/trureturing/pull/8987) は素数を一つ共有する法の重なりを調べています。
- GitHub の公開リポジトリ名、説明、README、issue、PR と web 索引から探索しました。主な検索語は `nearly disjoint covering`、`coprime disjoint`、`exclusive residue`、`Adenwalla`、`ErdosProblem204`、`278`、`squarefree covering`、`distortion`、`Herzog–Schönheim` です。関連ファイルは GitHub のコミットまたはリリースを特定して本文を確認しました。
- 未認証の GitHub コード全文検索は HTTP 401 でした。一部の検索は API の回数制限を受け、取り直せる分を再照会しました。非公開・削除済みの資料や全履歴を網羅する調査ではありません。調査範囲で任意の相異なる法に対する一般 NDCS の解決や、本稿と同じ六素数条件を証明する先行資料は確認できませんでした。

[文献と研究課題に戻る](FUTURE_RESEARCH_JA.md)
