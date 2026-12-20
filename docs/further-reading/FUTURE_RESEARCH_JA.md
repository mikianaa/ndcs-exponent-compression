# Future Research　相異なる法の被覆で、どの交差が避けられないか

2026年12月20日　｜　[GitHub の資料と PR](GITHUB_RESEARCH_JA.md)　｜　[BibTeX](references.bib)　｜　[六素数の証明案](../GENERAL_17_JA.md)

## 1　1980年の二つの問いと1988年の一般問題

有限な $D\subset\mathbb Z_{\ge2}$ の各 $d$ に一つだけ剰余類 $A_d=a_d+d\mathbb Z$ を選びます。二法が互いに素なら、中国剰余定理によりどんな剰余を選んでも二類は交わります。では、それ以外の交差をすべてなくしても整数を覆えるでしょうか。これが Berger・Erdős・Felzenbaum・Fraenkel（1988）の問いです。

| 被覆の条件 | 許される交差 |
|---|---|
| 完全分割・exact covering | どの二類も交わらない |
| nearly disjoint covering | 互いに素な二法による、避けられない交差だけを許す |
| 一般の被覆 | 交差に追加制限を置かない |

法が相異なるという条件は表の各行に独立に課せます。DCS は disjoint と distinct の両方に読めるので、公開文では両者を明記します。ここで使う ND、coprime disjoint（CD）、exclusive は、法が相異なる場合に同じ交差条件です。ND **配置**だけなら整数を覆う必要はありません。

[Erdős・Graham（1980）pp. 27–28](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=23) には、この問題を読み解く二つの問いが隣り合っています。

- [#204](https://www.erdosproblems.com/204) は、ある $N$ の 1 を除く約数を**全部**使い、避けられる交差を排除したまま完全に覆えるかを問います。
- [#278](https://www.erdosproblems.com/278) は、法のリストを固定し、剰余の選択で被覆密度がどこまで変わるかを問います。ここでは最大被覆密度の側が重要です。

1988年の問いは法集合を任意にします。近年、Adenwalla が #204 の非存在を証明し、Jia・Li・Liu が全約数族での配置可能性を分類しました。さらに報告387と Fang が約数閉族を扱い、Schroeder が #278 の側から同じ交差条件を捉えました。**一般問題の方から読み直すと、特殊な法集合の分類と、固定した法での密度最大化が合流します。**

これは数学的な関連を述べたものです。掲載版 Adenwalla の参考文献に [BEFF] は見当たりません。[報告387の移管版](https://github.com/the-omega-institute/trureturing-experiments/blob/80d407671ff57ec39cec5e7244b2fee1df2059c3/docs/reports/erdos7-odd-covering/profile-notes/arithmetic/350-399/387-cyclic-crt-prime-capacity-and-forced-crowded-stars.md) は [Ad] と [JLL] を引用し、台を巡回的にたどる構成を [JLL] §3、式 (13) に遡っています。[Sch] も両者を参照します。[Fang] が挙げる Berger らの論文は1987年の三名による [BFF] です。[Fang] は [Sch] を参照しています。9月の報告と11月の原稿との間に直接の引用関係は確認できません。

## 2　何をもって進展とするか

$L=\operatorname{lcm}(D)$ とします。[BEFF] は反例があれば $\omega(L)\ge5$ が必要と示し、五素因子の場合も一部排除しています。本プロジェクトの計算機併用証明案は、反例があれば

$$
\exists p\in\{2,3,5,7,11,13\},\qquad p^2\mid L
$$

が必要と主張します。素因子数と小素数の指数は異なる制約です。この案は任意の square-free 族を含み、17 以上の指数、最小法、約数閉包に追加仮定を置きません。一般の非存在は未解決として扱います。二つの実装は場合分けを共有しており、数値の一致だけで論証の完全性は確認できません。

[報告387](GITHUB_RESEARCH_JA.md) は $pq\mid d$ となる法が実在するときに素数間に辺を引きます。この共起グラフで次数 $g_p$ と $\epsilon_p=\mathbf1_{p^2\mid L}$ が全頂点において $g_p+\epsilon_p<p$ なら、どんな剰余選択でも被覆できません。各 $p$、必要な $p^2$ と各辺の $pq$ が法としてすべて現れる場合、この条件が ND 配置可能性と同値です。素数だけの補充は被覆と ND を保ったまま可能ですが、すべての約数の補充では配置可能性が壊れ得ます。例えば $6,10$ は異なる偶奇に置けますが、法 $2$ を追加するには三つ目の偶奇が必要です。

## 3　固定法の密度から得られる帰結

法を頂点として $\gcd(d,e)>1$ のとき辺を結ぶグラフを $G$ とします。上の**素数**のグラフとは別物です。$T\subseteq D$ に対し

$$
Q(T)=\sum_{\substack{J\subseteq T\\ J\ \text{の法は対ごとに互いに素}}}
     (-1)^{|J|}\prod_{d\in J}\frac1d
$$

と置きます。空集合の項は 1 です。ND 配置があれば、各部分族の未被覆密度は包除と中国剰余定理から $Q(T)$ に等しくなります。[Ad, Lemma 2.1] と [Sch, Theorem 3.3] を合わせると、ND 配置を許す同じ $D$ について

$$
\min_{(a_d)}\delta((A_d)_{d\in D})=Q(D)
$$

です。したがって一般問題は、ND 配置を許す有限な相異なる法集合で $Q(D)=0$ となるものがあるか、と書けます。配置可能性を外してこの等式を使うことはできません。

### 極小なら他の被覆もすべて ND になる

**系（比較定理の等号条件）**　相異なる法の NDCS から、どの一類も削れない被覆部分族を取り直し、その法集合を $D$ とします。すると $D$ は既約です。すなわち、剰余を一から選び直しても、真部分集合では整数を覆えません。さらに $D$ 上の任意の被覆が ND です。

**証明**　真部分集合 $T$ の元の配置は何かを取りこぼすので $Q(T)>0$ です。最大被覆性を $T$ に適用すると既約性が従います。$G$ が非連結なら、異なる連結成分の法の最小公倍数は互いに素です。各成分の未被覆点を中国剰余定理で合わせれば全体でも未被覆点を得るので、$G$ は連結です。どの配置でも各事象の確率は $1/d$ で、非隣接頂点の事象族全体から独立です。従って [HLLWX, Lemma 29] の等号条件を元の ND 配置と別の完全被覆に適用できます。被覆確率はともに 1 なので、別の配置も ND です。有限周期上では確率ゼロの交差は空です。□

**探索への意味**　既約被覆集合を一つ固定します。その上で通常の被覆を一つ見つけ、互いに素でない二法の交差を一つ示せば、その法集合では NDCS が不可能です。既約性を確認しないまま余分な類を加えた被覆について同じことを言うことはできません。極小性と既約性が一般には一致しない研究 [Ben] が、この区別の意味を示します。

## 4　次に検証する問い

| 優先 | 取り組む問い | 最初に検証すること | 主な資料 |
|---|---|---|---|
| 1 | 素数の次数超過と小素数の平方因子を結び付けられるか | 次数超過の頂点でどの $p,p^2,pq$ が欠けるか記録する。指数圧縮が失敗する枝の $p$ と同じと仮定しない。 | [Omega], [Fang2], [BEFF] |
| 2 | 13 の平方を許すとき上界をどこで削れるか | 証明案の 7f、35a3、35c2 で 13 の二桁目を別に保持する。1 以上の上界は被覆の存在を意味しない。 | [Dai], [BD], [Eri] |
| 3 | 既約被覆集合に非 ND な被覆を必ず作れるか | 法集合の既約性と一組の余分な交差を別々に証明する。真部分集合での再配置可能性を見落とさない。 | [HLLWX], [Ben], [Wij] |
| 4 | どこを最初に Lean に移すか | van Doorn の有限 CD 密度公式と同じ定義を検討し、素数座標の代表を一つずつ選ぶ圧縮補題を先行させる。 | [Ad], [SS], GitHub #204 |
| 5 | 分割用の単位根の議論はどの面で使えるか | 被覆多重度から 1 を引いた関数のフーリエ係数を残す。係数がゼロと証明できる周波数だけで消滅和を使う。 | [Sun], [ChoV], [LL], [Men] |

AI を使った探索では、仮説・失敗例・成功した証明を同じ記録から追えるようにします。例えば 13 の二桁目について候補となる分布を生成したら、固定した有限例で不等式を反証できないかを先に調べます。採用する比較には解析的証明を付け、数値計算の丸め方向、有限範囲、無限末尾を別々に再現できるようにします。

## 5　文献別の読解メモ

年は記載した版の年です。雑誌版、初稿、改訂版、GitHub の研究報告を区別します。以下の文献をすべて証明の前提にしているわけではありません。

### 問いの成立と約数族

**[EG]** Paul Erdős・Ronald L. Graham（1980）

[Old and New Problems and Results in Combinatorial Number Theory](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=23)　Monographies de L'Enseignement Mathématique 28, Geneva, pp. 27–28

全非自明約数で交差を最小限にできるかと、法を固定したとき被覆密度がどこまで上がるかを続けて問う。現在の #204 と #278。

**[BFF]** Marc A. Berger・Alexander Felzenbaum・Aviezri S. Fraenkel（1987）

[Lattice parallelotopes and disjoint covering systems](https://doi.org/10.1016/0012-365X(87)90208-1)　Discrete Mathematics 65, 23–46

剰余類を格子のセルで扱う出発点。Fang の参考文献にある同著者群の論文はこの三名の論文。

**[BEFF]** Marc A. Berger・Paul Erdős・Alexander Felzenbaum・Aviezri S. Fraenkel（1988）

[Nearly disjoint covering systems](https://www.renyi.hu/~p_erdos/1988-18.pdf)　Ars Combinatoria 25B, 231–246

相異なる法で NDCS が存在するかを問う。最小公倍数に少なくとも五つの異なる素因子が必要。今回の原稿は小素数の指数を制約し、素因子数は制限しない。

**[Ad]** Sarosh Adenwalla（2026）

[A Question of Erdős and Graham on Covering Systems](https://math.colgate.edu/~integers/aa52/aa52.pdf)　Integers 26, A52. Preprint arXiv:2501.15170 (2025)

Lemma 2.1 は一般の CD 配置の包除公式。Theorem 3.2 は全約数族の非被覆。§5 は任意の法での配置可能性と極値問題を提起。

**[JLL]** Zhengkun Jia・Huixi Li・Yushuo Liu（2025）

[Resolving Adenwalla's conjecture related to a question of Erdős and Graham about covering systems](https://arxiv.org/abs/2504.09579v3)　arXiv:2504.09579v3

最小素因子を p とすると全約数族の ND 配置が可能な必要十分条件は ω(N/p) < p。被覆を要求せずに分類した定理。

**[Omega]** The Omega Institute, trureturing project（2026）

[Cyclic CRT witnesses and local prime-capacity noncoverage](https://github.com/the-omega-institute/trureturing/blob/8a4bb8108625ba02b125a09f8f4fd9c9eaeb0c51/docs/reports/erdos7-odd-covering/profile-notes/arithmetic/387-cyclic-crt-prime-capacity-and-forced-crowded-stars.md)　Research report 387, PR 9009, merged 20 September 2026. Equations CC3, CC13, CC15

素数の共起グラフ上の次数条件から任意の剰余選択で非被覆を導く。K(D) が含まれるとき ND 配置可能性まで分類。約数閉族を含む。

**[Fang]** Chengyi Fang（2026）

[Exact covering deficits and exclusive residue classes for divisor families](https://hexagonmath.org/2611.01337v1)　Hexagon 2611.01337v1, 29 November 2026, Section 4

約数閉族の exclusive 配置を定理2で分類し、その後に正の未被覆密度を証明。AI 主体の原稿。GitHub 版と区別する。

**[Fang2]** Chengyi Fang（2026）

[Exact covering deficits and exclusive residue classes for divisor families](https://doi.org/10.5281/zenodo.24990628)　MathLab, release divisor-coverings-v2.0.1, December 2026

§4 を維持し、外側の素数が三つ、四つの特定範囲で極値を追加。Lean が確認するのは接頭辞の分離と巡回置換に関する含意。

### 被覆密度と極小性

**[She]** James B. Shearer（1985）

[On a problem of Spencer](https://doi.org/10.1007/BF02579368)　Combinatorica 5, 241–245

依存グラフと回避確率の比較の基礎。頂点は素数ではなく法。

**[SS]** Alexander D. Scott・Alan D. Sokal（2004）

[The repulsive lattice gas, the independent-set polynomial, and the Lovász local lemma](https://arxiv.org/abs/cond-mat/0309352v2)　arXiv:cond-mat/0309352v2

Theorems 2.10, 4.1(a) の独立集合多項式による正値性。報告387が全剰余選択へ移す際に引用。

**[HLLWX]** Kun He・Liang Li・Xingwu Liu・Yuyi Wang・Mingji Xia（2017）

[Variable Version Lovász Local Lemma: Beyond Shearer's Bound](https://arxiv.org/abs/1709.05143)　arXiv:1709.05143, Lemma 29

連結な依存グラフにおける極値の等号条件。極小 ND 被覆があれば同じ法集合の任意の被覆が ND になることに使える。

**[Cam]** Stijn Cambie（2026）

[Proving it is impossible; on Erdős problem #278](https://arxiv.org/abs/2508.18270v2)　arXiv:2508.18270v2. First posted in 2025

固定法の最小未被覆密度と計算困難性。重複法を許す複雑性の主張に注意。Adenwalla §5 が Cambie に帰す別の例と区別。

**[Sch]** Michael Schroeder（2026）

[Erdős Problem 278: Formulas and Complexity of Maximum Covered Density](https://doi.org/10.5281/zenodo.22874487)　Preprint v1, 22 September 2026, Theorem 3.3

同じ法集合に対する ND 配置の最大被覆性。すべての ND 配置が同一の被覆密度をもつことと、最適値が 1 未満であることを分ける。

**[Ben]** Máté Benyovszky（2026）

[Moduli of minimal covering systems need not form irreducible covering sets: the threshold is eleven moduli](https://doi.org/10.5281/zenodo.25344241)　Preprint v2, 17 December 2026

剰余を固定した極小性と、剰余を選び直しても真部分集合では覆えない既約性の差を扱う。ND の等号条件と組み合わせる。

**[BenD]** Máté Benyovszky（2026）

[Deletion, periods and reciprocal sums in minimal covering systems](https://doi.org/10.5281/zenodo.25425745)　Preprint v1, 19 December 2026

削除後の周期の評価。既約な法集合では真部分集合が被覆できる場合の定理を直接使えない。

**[Wij]** Raditya Muhyidin Wijaya（2026）

[Counting irreducible covering sets by prime extensions](https://github.com/deetilya/erdos-1189-irreducible-covering-sets/blob/dc42a0d6008fd8e8bf50b07288336c5cbfb505f3/manuscript.tex)　GitHub manuscript, 20 December 2026, Erdős problem 1189(i)

既約法集合の計数を扱う原稿。素数を加える操作が ND 配置可能性を保存するかを調べる候補。

### 素数の制限と比較法

**[HKLT]** Joshua Harrington・Jonah Klein・Joshua Lowrance・Ognian Trifonov（2026）

[Covering systems where the prime divisors of all moduli are only 2, 3, or 5](https://arxiv.org/abs/2605.18644)　arXiv:2605.18644

素因子を限定した密度不等式を検討。Problem 4 に関して、一般の法への無条件の移植には Schroeder の反例に注意。

**[Hough]** Bob Hough（2015）

[Solution of the minimum modulus problem for covering systems](https://doi.org/10.4007/annals.2015.181.1.6)　Annals of Mathematics 181, 361–382

最小法の絶対上界を証明。大きい素数を順次処理する方法の背景。

**[HN]** Robert D. Hough・Pace P. Nielsen（2019）

[Covering systems with restricted divisibility](https://doi.org/10.1215/00127094-2019-0058)　Duke Mathematical Journal 168, 3261–3295

相異なる法の被覆では、2 または 3 の倍数の法が必要。法 2 や法 3 そのものの出現とは区別する。

**[BS]** Paul Balister・Béla Bollobás・Robert Morris・Julian Sahasrabudhe・Marius Tiba（2021）

[The Erdős–Selfridge problem with square-free moduli](https://doi.org/10.2140/ant.2021.15.609)　Algebra & Number Theory 15, 609–626

相異なる奇数の square-free 法では被覆できない。偶奇制限後に d と 2d が衝突する場合には直接適用できない。

**[BD]** Paul Balister・Béla Bollobás・Robert Morris・Julian Sahasrabudhe・Marius Tiba（2022）

[On the Erdős covering problem: the density of the uncovered set](https://doi.org/10.1007/s00222-021-01087-5)　Inventiones Mathematicae 228, 377–414

distortion 法による未被覆集合の制御。変形後の確率上の余裕と自然密度の差を意識する。

**[CFT]** Maria Cummings・Michael Filaseta・Ognian Trifonov（2022）

[An upper bound for the minimum modulus in a covering system with squarefree moduli](https://arxiv.org/abs/2211.08548)　arXiv:2211.08548

square-free の最小法を 118 以下に制限。§1 に Selfridge の問いと最小法 2 の被覆例。

**[Dai]** Xiangjun Dai・Huixi Li・Junfeng Li・Shaoyun Yi（2026）

[On the moduli of distinct covering systems](https://arxiv.org/abs/2611.15110v1)　arXiv:2611.15110v1, Theorems 1.3(ii), 2.6 and Section 6.2

方向凸比較と初期閾値の出発点。一般の相異なる square-free 被覆で最小法は 7 以下。ND による制限を比較前に入れる。

**[Dus]** Pierre Dusart（2010）

[Estimates of Some Functions Over Primes without R.H.](https://arxiv.org/abs/1002.0442)　arXiv:1002.0442, Proposition 6.7

素数列の末尾で pₖ > 12k を得るための明示的下界。

**[Eri]** Lluis Eriksson（2026）

[Sharp Structural Obstructions for Distinct Squarefree Covering Systems: Self-Contained Directional-Convexity Certification, Forced Primorial 43#, Unmerged 2^r-Subset Elimination, and Exact 22/40-Orbit Exclusion for m_1 = 7](https://airr.science/papers/ARR-2026-3RK6RQCG499QKSCF/versions/v2/)　AIRR.SCIENCE ARR-2026-3RK6RQCG499QKSCF, v2

v1 の最小法 6 以下という主張を v2 で撤回。状態をまとめたとき比較に必要な情報を保てるかを点検する材料。

### 完全分割・代数・多重度

**[Sun]** Zhi-Wei Sun（2004）

[On the Herzog-Schönheim conjecture for uniform covers of groups](https://arxiv.org/abs/math/0306099v2)　arXiv:math/0306099v2

一様被覆の指数と多重度の評価。ND の点ごとの多重度は一定でない。

**[ChoA]** Fabienne Chouraqui（2020）

[An approach to the Herzog-Schönheim conjecture using automata](https://arxiv.org/abs/2001.03882)　arXiv:2001.03882

剰余類を言語として捉える方法。交差部分を重複計数する項の追跡が必要。

**[ChoV]** Fabienne Chouraqui（2020）

[Herzog-Schonheim conjecture, vanishing sums of roots of unity and convex polygons](https://arxiv.org/abs/2009.04817)　arXiv:2009.04817

単位根の消滅和と余剰類分割の関係。重なりの寄与が消える周波数を探す。

**[LL]** T. Y. Lam・K. H. Leung（1995）

[On vanishing sums for roots of unity](https://arxiv.org/abs/math/9511209)　arXiv:math/9511209

非負係数の消滅和の制約。包除の交代符号を残したまま適用できない。

**[HSW]** Joshua Harrington・Yewen Sun・Wing Hong Tony Wong（2021）

[Covering systems with odd moduli](https://arxiv.org/abs/2104.00602)　arXiv:2104.00602

一つの奇素数の法に反復を認める研究。偶奇制限で複数の法が二重になり得る ND の場合と仮定を比べる。

**[Men]** Murali Menon（2026）

[The Herzog–Schönheim Conjecture for Solvable Groups](https://arxiv.org/abs/2611.11002)　arXiv:2611.11002

可解群の余剰類分割に関する原稿。巡回群への適用でも分割が必要。ND では重複の補正が課題。
