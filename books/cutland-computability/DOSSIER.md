# Nigel Cutland · Computability

*An Introduction to Recursive Function Theory*, Cambridge University Press, 1980, ISBN 9780521294652 · [FE #75 with reviews](https://github.com/derekblair/formalize-everything/issues/75) · 14 December 2026 UTC

**Hold at #11.** The strongest opportunity is a uniform translation between register programs and recursive codes. It affects even apparently settled results such as the recursion theorem. The remaining degree theory and complexity work each need a separate effort. A dossier PASS establishes neither a slot nor permission to start proofs.

## 1. Inventory and provenance

[Cambridge contents](https://www.cambridge.org/core/books/abs/computability/contents/BC11E953E34AF43A50F76BF90B7F856B) and [publisher front matter, pp. v–vii](https://assets.cambridge.org/97805212/94652/frontmatter/9780521294652_frontmatter.pdf) establish the chapter and section order. Complexity is **12**. Chapter 13 starts at 236. The detailed source for every row is the project's reviewed **DOSSIER-CUTLAND-v5.md** §§1–3 (11 November, SHA-256 `b3e09eccd899f6e05d1d19b49fc4111bbe8ca929d36c3d72866c2d88c884bbb3`, matched locally to the #75 PASS). Adapted below with its item keys, page references and proof flags. The publisher contents do not establish individual numbers. Bold pages indicate v5's 48-page review set, with complete chapter-level visual checking reported only for 9. Other locators remain provisional. No new book scan obtained. The comparison baseline is **SCREEN-DOSSIER.md** lines 431–479 (SHA-256 `f253780d0f4baef3947c035ec2433ea0b0b825a43130b639cbb6542540dfa241`, also matched).

**Recount.** Count one per row except the marked double and zero rows. Treat 3-5.16/5.18 as one equivalence package. Count the unnumbered Ackermann separation, universal simulation appendix, group word problem survey and Post question. This gives 202 occurrences under those conventions, **201 distinct tasks** after removing the restatement 11-3.2. Dropping the question gives 200. Splitting the Post/Markov package would add one. Neither 230–235 nor the earlier 192 is a reproducible count under this rule. Examples, questions outside this convention and exercises are outside the denominator. In particular 10 §4 has equations, no additional numbered result per v5 §3.

✓ means in-text development including definitions, ○ sketch or exercise detail, ⚠ proof referred out or omitted, — question or deferral. Treat ○ as proof work, especially the join exercise 9-5.10. The sequence coding exercise is shown separately. This is a core inventory, with no claim of an exhaustive exercise census. Dependencies below are proposed proof prerequisites. Use the prologue's partial equality convention throughout.

### 1 — Computable functions

Needs Prologue · 3 tasks · 3 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|3.1|16|Def: $P$ computes $f$ ($P(\mathbf{a}){\downarrow}b$); URM-computable $\mathcal{C}$|✓|
|4.1|20|Def: decidable predicate/problem (computable characteristic fn)|✓|
|5.1|22|Def: coding $\alpha$ of domain $D$; induced computability over $D$|✓|

### 2 — Generating computable functions

Needs 1 · 22 tasks · 25 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|25|Basic functions ($0$, $S$, $U_i^n$) URM-computable via explicit programs|✓|
|2.1|26|Def: URM program in standard form|✓|
|2.2|26|Every $P$ has standard-form $P^*$ computing the same function|✓|
|3.1|29|$\mathcal{C}$ closed under substitution (via standard-form concatenation)|✓|
|3.2|30|Closure under variable rearrangement, identification, dummy args|✓|
|4.1|32|Def: primitive recursion $h(\mathbf{x},0)=f(\mathbf{x})$, $h(\mathbf{x},y+1)=g(\mathbf{x},y,h(\mathbf{x},y))$|✓|
|4.2|33|Unique function $h$ satisfies the recursion equations (when $f,g$ total)|✓|
|4.4|34|$\mathcal{C}$ closed under primitive recursion|✓|
|4.5|36|Iterated/auxiliary closure construction for `4.6`–`4.7`|✓|
|4.6|37|Cor: definition by cases from decidable mutually exclusive predicates|✓|
|4.7|37|Cor: decidable predicates closed under $\neg, \wedge, \vee$|✓|
|4.10|38|Bounded sums $\sum_{y<z}$ and products $\prod_{y<z}$ preserve computability|✓|
|4.11|38|Cor: bounded minimalisation $\mu y < z$ preserves computability|✓|
|4.12|39|Cor: bounded quantifiers $\exists y < z, \forall y < z$ preserve decidability|✓|
|4.13|40|Cor: divisibility, primality, $p_x$ ($x$-th prime) computable/decidable|✓|
|4.14|40|Cor: prime-exponent $(x)_y$ and length/decoding helpers computable|✓|
|4.15|40|Effective pairing $\pi(x,y)$ and projections $\pi_1, \pi_2$ computable|✓|
|4.16(7)-style [0 core]|41|*(Non-core exercise battery: finite-sequence coding — 0 core weight)*|✓|
|5.1|43|Def: unbounded minimalisation $\mu y\,(f(\mathbf{x},y)=0)$|✓|
|5.2|44|$\mathcal{C}$ closed under unbounded $\mu$|✓|
|5.3|45|Cor: $\mu y\,R(\mathbf{x},y)$ computable for decidable $R$|✓|
|ψ-items [2 nodes]|46–47|Ackermann-type $\psi$: suitable-set Def + Theorem ($\psi(x,y)=z \iff$ witnessed, hence $\psi$ computable)|✓|

### 3 — Other approaches to computability

Needs 1–2 · 15 tasks · 40 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|2.1|49|Def: $\mathcal{R}$ partial recursive; $\mathcal{R}_0$ total $\mu$-recursive|✓|
|2.2|50|$\mathcal{R} \subseteq \mathcal{C}$ (every partial recursive fn is URM-computable)|✓|
|2.3|50|Cor: total $\mathcal{R}$ = $\mathcal{R}_0$; recursive predicate = decidable (assuming $\mathcal{R}=\mathcal{C}$)|✓|
|3.1|51|Def: primitive recursive ($\mathcal{PR}$) functions and predicates|✓|
|(§3)|**52**|Ackermann's $\psi$ is total computable (`Ch. 2`) but not primitive recursive|⚠|
|4.1|**53**|Def: Turing machine (quadruples / quintuples on tape)|✓|
|4.4|56|Def: Turing-computable function ($\mathcal{TC}$)|✓|
|4.7|57|Model equivalence $\mathcal{R} = \mathcal{TC} = \mathcal{C}$|○|
|5.7|**60**|Def: Post canonical system $\mathcal{P}$ and Post-generable set $G(\mathcal{P},\Sigma)$|✓|
|5.8|**60**|Post's normal form theorem (every canonical $\mathcal{P}$ over $\Sigma$ reduces to normal $\mathcal{P}^*$)|⚠|
|5.10|61|$X \subseteq \Sigma^*$ is Post-generable $\iff X$ is r.e. (under coding)|○|
|5.12|62|Def: Post-computable function $f : (\Sigma^*)^n \rightharpoonup \Sigma^*$|✓|
|5.14|**63**|Def: Post-computable numeric function $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ ($\mathcal{PC}$)|✓|
|5.15|**63**|Theorem: $\mathcal{PC} = \mathcal{C} = \mathcal{TC} = \mathcal{R}$ (proof omitted in book)|⚠|
|5.16/5.18|64, **65**|`5.16` $f$ Post-computable $\iff$ monogenic production system (`○`, p. 64); `5.18` $f$ Markov-computable $\iff f$ Post-computable (`⚠`, **p. 65**)|○|

### 4 — Numbering computable functions

Needs 1–3 · 11 tasks · 51 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|73|Def: effectively denumerable set|✓|
|1.2|73|$\mathbb{N}\times\mathbb{N}$, $\mathbb{N}^k$, finite sequences effectively denumerable|✓|
|1.3|74|URM instructions $\mathcal{I}$ effectively denumerable ($\beta$)|✓|
|1.4|75|URM programs $\mathcal{P}$ bijectively coded by $\gamma : \mathcal{P} \to \mathbb{N}$|✓|
|2.1|76|Def: $P_e = \gamma^{-1}(e)$, $\phi_e^{(n)}$, $W_e = \mathrm{Dom}(\phi_e^{(1)})$, $E_e = \mathrm{Ran}(\phi_e^{(1)})$|✓|
|2.2|76|Enumeration: every $f \in \mathcal{C}_n$ equals $\phi_e^{(n)}$ for infinitely many $e$|✓|
|2.4|77|$\mathcal{C}_n$ is denumerable|✓|
|2.5|78|Cor: $\mathcal{C} = \bigcup_n \mathcal{C}_n$ is denumerable|✓|
|2.6|78|Total unary non-computable function exists (diagonal $\phi_x(x)+1$)|✓|
|4.1|81|$s$-$m$-$n$ theorem (basic $(1,1)$ form)|✓|
|4.3|83|$s$-$m$-$n$ theorem (general $(m,n)$ form $s_n^m(e, \mathbf{x})$)|✓|

### 5 — Universal programs

Needs 2–4 · 8 tasks · 59 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|85|Def: $n$-ary universal function $\psi_U^{(n)}(e, \mathbf{x}) \simeq \phi_e^{(n)}(\mathbf{x})$|✓|
|1.2|86|$\psi_U^{(n)}$ is computable (existence of universal URM program)|✓|
|1.3|87|Halting problem `'φ_e(x)↓'` is undecidable|✓|
|1.4|89|Kleene normal form: $\phi_e^{(n)}(\mathbf{x}) \simeq U(\mu y\, T_n(e,\mathbf{x},y))$ with PR $U, T_n$|✓|
|2.1|90|Fixed-input/output halting variants undecidable|✓|
|2.2|91|Total computable non-PR function via diagonal over PR plans|✓|
|3.1|93|Effective index transformations via $s$-$m$-$n$ (composition/branching)|✓|
|App.|95–99|Step-configuration functions $\sigma_e, c_n, j_n$ are PR/decidable|✓|

### 6 — Decidability, undecidability and partial decidability

Needs 4–5 · 20 tasks · 79 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|100|Diagonal membership `'x ∈ W_x'` ($K$) is undecidable|✓|
|1.4|103|`'φ_x = 0'` (constant-zero index problem) is undecidable|✓|
|1.5|103|Cor: `'φ_x = φ_y'` equivalence problem is undecidable|✓|
|1.6|104|`'c ∈ W_x'` / `'c ∈ E_x'` undecidable|✓|
|1.7|105|Rice's theorem: nontrivial $\mathcal{B} \subsetneq \mathcal{C}_1 \Rightarrow \{x : \phi_x \in \mathcal{B}\}$ undecidable|✓|
|survey-2|**106–107**|Novikov–Boone: finitely presented group with undecidable word problem|⚠|
|4.1|**108**|**Sturm's theorem**: for real $p \in \mathbb{R}[x]$ and $a < b$ in $\mathbb{R}$ with $p(a)\neq 0, p(b)\neq 0$, distinct zeros of $p(x)$ in **closed $[a,b]$** equal $\delta(a)-\delta(b)$|⚠|
|4.2|**108–109**|**Theorem**: for $p \in \mathbb{Q}[x]$, `(a)` effective procedure for number of real zeros of $p$; `(b)` for $a, b \in \mathbb{Q}$, decidability of '$p$ has a zero in **closed $[a,b]$**' (allowing endpoint zeros; no explicit $a<b$ in header)|✓|
|5.1|**110**, 111, **112**|**Theorem**: *"Validity in the first-order predicate calculus is undecidable"* (no signature fixed in header; sketch uses `0`, unary `'`, $(u+1)$-ary `R`)|○|
|6.1|113|Def: partially decidable predicate|✓|
|6.3|114|$M$ partially decidable $\iff M(\mathbf{x}) \equiv f(\mathbf{x}){\downarrow}$ for computable $f$|✓|
|6.4|114|$M$ partially decidable $\iff M(\mathbf{x}) \equiv \exists y\,R(\mathbf{x},y)$ for decidable $R$|✓|
|6.5|115|Partially decidable predicates closed under $\exists, \wedge, \vee$|✓|
|6.6|115|Cor: closed under bounded universal quantification $\forall y < z$|✓|
|6.8|**116**|Def: Diophantine predicate $\exists y_1 \dots y_k\,(p(\mathbf{x},\mathbf{y})=0)$, $p \in \mathbb{Z}[\mathbf{x},\mathbf{y}]$|✓|
|6.9|**116**|Every Diophantine predicate is partially decidable|✓|
|6.10|**116–117**|DPRM / Matiyasevich: every partially decidable predicate is Diophantine|⚠|
|6.11|**117**|Post's complementation: $M$ decidable $\iff M$ and $\neg M$ both partially decidable|✓|
|6.12|118|Cor: `'φ_x(x)↑'` is not partially decidable|✓|
|6.13|118|$f$ is computable $\iff$ graph `'f(x) = y'` is partially decidable|✓|

### 7 — Recursive and recursively enumerable sets

Needs 4–6 · 26 tasks · 105 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|121|Def: recursive set ($A \subseteq \mathbb{N}$ with computable $c_A$)|✓|
|2.1|123|Def: recursively enumerable (r.e.) set ($x \in A$ partially decidable)|✓|
|2.3/2.4 [2 nodes]|124|$A$ r.e. $\iff A = W_e$ (`2.3`) $\iff A = \emptyset$ or $A = \mathrm{Ran}(f)$ for total computable $f$ (`2.4`)|✓|
|2.5|124|$A$ r.e. $\iff A = \{x : \exists \mathbf{y}\,M(x,\mathbf{y})\}$ for decidable $M \iff A = E_e$|✓|
|2.6|124|Post: $A$ is recursive $\iff A$ and $\bar{A}$ are both r.e.|✓|
|2.9|126|$\mathrm{TOT} = \{x : \phi_x \text{ total}\}$ is not r.e. (nor co-r.e.)|✓|
|2.10|**127**|Def: Diophantine set $A \subseteq \mathbb{N}$|✓|
|2.11|**127**|Matiyasevich: every r.e. set is Diophantine|⚠|
|2.12|**127**|**Theorem**: $A$ r.e. $\iff A$ is set of non-negative values of an integer polynomial (proved in-book from `2.11`)|✓|
|2.13|129|r.e. sets closed under $\cap$ and $\cup$|✓|
|2.14|129|Infinite $A$ is recursive $\iff A = \mathrm{Ran}(f)$ for strictly increasing total computable $f$|✓|
|2.15|130|Every infinite r.e. set contains an infinite recursive subset|✓|
|2.16|130|**Rice–Shapiro**: $\{x : \phi_x \in \mathcal{A}\}$ r.e. $\Rightarrow \forall f \in \mathcal{C}_1,\,(f \in \mathcal{A} \iff \exists \text{ finite }\theta \subseteq f,\,\theta \in \mathcal{A})$|✓|
|2.17|130|Cor: non-monotonicity / finiteness index sets ($\mathrm{FIN}$, $\overline{\mathrm{FIN}}$, etc.) not r.e.|✓|
|3.1|134|Def: productive set and **total** computable productive function|✓|
|3.2|134|$A$ productive and $A \le_m B \Rightarrow B$ productive|✓|
|3.4|135|**$\mathcal{B} \subseteq \mathcal{C}_1$ with $f_\emptyset \in \mathcal{B}$ and $\mathcal{B} \neq \mathcal{C}_1 \Rightarrow \{x : \phi_x \in \mathcal{B}\}$ is productive**|✓|
|3.6|136|Def: creative set ($A$ r.e. and $\bar{A}$ productive; $K$ creative)|✓|
|3.8|136|Nontrivial r.e. index set $\mathcal{A} \subseteq \mathcal{C}_1$ ($f_\emptyset \notin \mathcal{A}, \mathcal{A}\neq\emptyset$) is creative|✓|
|3.10|137|Lemma: $\exists$ total computable $k$ with $W_{k(x)} = W_x \cup \{p(x)\}$|✓|
|3.11|137|Every productive set contains an infinite r.e. subset|✓|
|3.12|138|Cor: every creative set has an infinite r.e. subset in its complement|✓|
|4.1|139|Def: simple set ($A$ r.e., $\bar{A}$ infinite, $\bar{A}$ contains no infinite r.e. set)|✓|
|4.2|140|Simple $\Rightarrow$ neither recursive nor creative|✓|
|4.3|141|Post: a simple set exists ($>2e$ witness construction)|✓|

### 8 — Arithmetic and Gödel's incompleteness theorem

Needs 6–7 · 14 tasks · 119 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.2|**145**|Lemma: decidable $M(\mathbf{x}) \Rightarrow$ constructible $\mathscr{L}$-statement $\sigma(\mathbf{x})$ with $M(\mathbf{a}) \iff \sigma(\mathbf{a}) \in \mathscr{T}$|⚠|
|1.3|**145**|Lemma: `(a)` $n \in K \iff \mathsf{n \in K} \in \mathscr{T}$; `(b)` $n \notin K \iff \mathsf{n \notin K} \in \mathscr{T}$ (sans-serif $\mathsf{n \in K} \equiv \exists y\,\sigma_R(\mathbf{n},y)$, no bar)|✓|
|1.4|146|Lemma: $\exists$ total computable $g$ such that $g(n)$ is the statement-number of $\mathsf{n \notin K}$ (**syntactic only**, )|✓|
|1.5|146|Theorem: $\mathscr{T}$ is not r.e.; in fact $\mathscr{T}$ is **productive**|✓|
|2.3|**147**|**Lemma**: $(\mathscr{A},\mathscr{D})$ recursively axiomatised (`(2.1)–(2.2)`) $\Rightarrow$ provable set $\mathscr{Pr}$ is r.e.|✓|
|2.4|**147–148**|Theorem: $(\mathscr{A},\mathscr{D})$ recursively axiomatised + **all provable statements true** ($\mathscr{Pr} \subseteq \mathscr{T}$) $\Rightarrow \exists \sigma \in \mathscr{T} \setminus \mathscr{Pr}$|✓|
|3.1|150|Lemma: decidable $M(\mathbf{x})$ represented in PA: `(a)` $M(\mathbf{a}) \Rightarrow \vdash_{\mathrm{PA}} \sigma(\mathbf{a})$; `(b)` $\neg M(\mathbf{a}) \Rightarrow \vdash_{\mathrm{PA}} \neg\sigma(\mathbf{a})$|⚠|
|3.2|150|Cor: $n \in K \Rightarrow \mathsf{n \in K}$ provable in PA (**forward only**, )|✓|
|3.3|150|Lemma: PA $\omega$-consistent and $\mathsf{n \in K}$ provable in PA $\Rightarrow n \in K$|✓|
|3.4|151|Theorem (Gödel [1931]): $\exists \sigma$, `(a)` PA consistent $\Rightarrow \nvdash_{\mathrm{PA}} \sigma$; `(b)` PA $\omega$-consistent $\Rightarrow \nvdash_{\mathrm{PA}} \neg\sigma$|✓|
|3.5|153|Lemma: Rosser lemma for disjoint r.e. $K_0, K_1$ in PA (`(a)`–`(c)` witness comparison)|⚠|
|3.7|154|Theorem (Gödel–Rosser): $\exists \tau$, PA consistent $\Rightarrow$ neither $\tau$ nor $\neg\tau$ provable in PA|✓|
|4.1|**156**|Theorem: $(\mathscr{A},\mathscr{D})$ $\omega$-consistent + decidable predicates representable **[+ explicit formal hypothesis: recursively axiomatised / `REPred Pr`, implicit in book `4.1`]** $\Rightarrow \mathscr{Pr}$ is **creative**|✓|
|4.2|**156**|Cor: PA $\omega$-consistent $\Rightarrow$ provable statements of PA form a **creative** set|✓|

### 9 — Reducibility and degrees

Needs 4–7, with 11 for 3.5 · 46 tasks · 165 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|**158**|Def: many-one reducibility $A \le_m B$ ($\le_m$ only; $\equiv_m$ is `2.1`)|✓|
|1.3|**158–159**|Theorem: `(a)` $\le_m$ refl/trans; `(b)` $A \le_m B \iff \bar{A} \le_m \bar{B}$; `(c)` $A$ rec, $B \le_m A \Rightarrow B$ rec; `(d)` $A$ rec, $B \neq \emptyset,\mathbb{N} \Rightarrow A \le_m B$; `(e)` $A$ r.e., $B \le_m A \Rightarrow B$ r.e.; `(f)` $A \le_m \mathbb{N} \iff A=\mathbb{N}$, $A \le_m \emptyset \iff A=\emptyset$; `(g)` $\mathbb{N} \le_m A \iff A\neq\emptyset$, $\emptyset \le_m A \iff A\neq\mathbb{N}$|✓|
|1.4|**159**|Cor: neither $\{x : \phi_x \text{ is total}\}$ nor $\{x : \phi_x \text{ is not total}\}$ is m-reducible to $K$|✓|
|1.5|**160**|Cor: if $A$ is r.e. and not recursive, then $\bar{A} \nleq_m A$ and $A \nleq_m \bar{A}$|✓|
|1.6|**160**|Theorem: $A$ is r.e. $\iff A \le_m K$|✓|
|2.1|**161**|Def: $A$ and $B$ are m-equivalent ($A \equiv_m B$) if $A \le_m B$ and $B \le_m A$|✓|
|2.2|**161**|Theorem: the relation $\equiv_m$ is an equivalence relation|✓|
|2.4|**162**|Def: an m-degree is an equivalence class of sets under $\equiv_m$, i.e. $\mathrm{d}_m(A)$ *(rec/r.e. m-degree is unnumbered prose on p. 162)*|✓|
|2.5|**162**|Def: `(a)` $\mathbf{a} \le_m \mathbf{b}$ if $\exists A\in\mathbf{a}, B\in\mathbf{b}$ with $A \le_m B$; `(b)` $\mathbf{a} <_m \mathbf{b}$ if $\mathbf{a} \le_m \mathbf{b}$ and $\mathbf{a} \neq \mathbf{b}$|✓|
|2.6|**162**|Theorem: the relation $<_m$ (inducing $\le_m$) is a partial ordering of m-degrees|✓|
|2.7|**162–163**|Theorem: `(a)` $\mathbf{o}=\{\emptyset\},\mathbf{n}=\{\mathbb{N}\}$ rec m-degrees; `(b)` other rec sets form $\mathbf{0}_m \le_m \mathbf{a}$ ($\mathbf{a}\neq\mathbf{o},\mathbf{n}$); `(c)` $\mathbf{o}\le_m\mathbf{a}$ ($\mathbf{a}\neq\mathbf{n}$) and $\mathbf{n}\le_m\mathbf{a}$ ($\mathbf{a}\neq\mathbf{o}$); `(d)` r.e. m-degree has only r.e. sets; `(e)` $\mathbf{a}\le_m\mathbf{b}$ and $\mathbf{b}$ r.e. $\Rightarrow \mathbf{a}$ r.e.; `(f)` max r.e. m-degree $\mathbf{0}'_m = \mathrm{d}_m(K)$ *($2^{\aleph_0}$ cardinality is `Ex. 2.9(6)`, p. 165)*|✓|
|2.8|**164**|Theorem: least upper bound $\mathbf{c}$ of any pair $\mathbf{a}, \mathbf{b}$ of m-degrees (via $A \oplus B$)|✓|
|3.1|**165**|Def: m-complete set ($A$ r.e. and every r.e. set is m-reducible to $A$)|✓|
|3.2|**165–166**|Theorem: `(a)` $K$ is m-complete; **`(b)` $A$ m-complete $\iff A \equiv_m K \iff A\text{ r.e.}\wedge K \le_m A$**; `(c)` m-complete sets constitute $\mathbf{0}'_m$|✓|
|3.4|**166**|Theorem: any m-complete set is creative|✓|
|3.5|**166**|**Theorem (Myhill)**: Creative sets are m-complete (deferred in-book to `11-3.2`)|—|
|3.6|**166**|Cor (to `3.4`): simple sets are not m-complete ($\mathbf{0}_m <_m \mathbf{a} <_m \mathbf{0}'_m$ for simple $S \in \mathbf{a}$)|✓|
|4.1|**167–168**|Def: URM with oracle (`URMO`, instruction $\mathrm{O}(n)$, $n \ge 1$, replacing $r_n$ by $\chi(r_n)$)|✓|
|4.2|**169**|Def: `(a)` $P$ URMO-computes $f$ relative to total unary $\chi$; `(b)` $\chi$-computable function ($\mathscr{C}^\chi$)|✓|
|4.3|**169–170**|Theorem: `(a)` $\chi\in\mathscr{C}^\chi$; `(b)` $\mathscr{C}\subseteq\mathscr{C}^\chi$; `(c)` $\chi$ computable $\Rightarrow \mathscr{C}=\mathscr{C}^\chi$ (`○` sketch; formal proof `Ex. 4.10(3)`); `(d)` subst/rec/$\mu$ closure; `(e)` total unary $\psi\in\mathscr{C}^\chi \Rightarrow \mathscr{C}^\psi \subseteq \mathscr{C}^\chi$|○|
|4.4|**170**|Def: $\chi$-partial recursive class $\mathscr{R}^\chi$|✓|
|4.5|**170**|Theorem: for any $\chi$, $\mathscr{R}^\chi = \mathscr{C}^\chi$|✓|
|4.6|**171**|Theorem (relativised $s$-$m$-$n$): total computable $s_n^m(e,\mathbf{x})$ independent of $\chi$|✓|
|4.7|**171**|Theorem: universal function $\psi_{\mathrm{U}}^{\chi,n}(e,\mathbf{x}) \simeq \phi_e^{\chi,n}(\mathbf{x})$ is $\chi$-computable|✓|
|4.8|**171**|Def: `(a)` $A$ is $\chi$-recursive ($c_A \in \mathscr{C}^\chi$); `(b)` $A$ is $\chi$-r.e. *(set-relativised $A$-rec/$A$-r.e./$K^A$ is prose on p. 172)*|✓|
|4.9|**172**|Theorem: `(a)` $A$ $\chi$-rec $\iff A,\bar{A}$ $\chi$-r.e.; `(b)` 5-way $\chi$-r.e. characterization; `(c)` $K^\chi = \{x : x\in W_x^\chi\}$ is $\chi$-r.e. not $\chi$-recursive|✓|
|5.1|**174**|Defs: `(a)` Turing reducibility $A \le_T B$; `(b)` Turing equivalence $A \equiv_T B$|✓|
|5.2|**174–175**|Theorem: `(a)` $\le_T$ refl/trans; `(b)` $\equiv_T$ equivalence; `(c)` $A\le_m B \Rightarrow A\le_T B$; `(d)` $A\equiv_T\bar{A}$; **`(e)` $A$ rec $\Rightarrow A\le_T B$**; `(f)` $A$ rec, $B\le_T A \Rightarrow B$ rec; `(g)` $A$ r.e. $\Rightarrow A\le_T K$|✓|
|5.3|**175**|**Def**: a set $A$ is **T-complete** if $A$ is r.e. and $B \le_T A$ for every r.e. set $B$|✓|
|5.4|**175**|Defs: `(a)` Turing degree $\mathrm{d}_T(A)$; `(b)` recursive T-degree; `(c)` r.e. T-degree|✓|
|5.5|**176**|Def: partial order `(a)` $\mathbf{a} \le \mathbf{b}$ and `(b)` $\mathbf{a} < \mathbf{b}$ on Turing degrees|✓|
|5.6|**176**|Theorem: `(a)` unique recursive minimum $\mathbf{0}$; `(b)` $\mathbf{0}'=\mathrm{d}_T(K)$ has $\mathbf{0}<\mathbf{0}'$ and is max r.e. T-degree; `(c)` $\mathrm{d}_m(A)\subseteq \mathrm{d}_T(A)$ and $\le_m \Rightarrow \le_T$ on degrees|✓|
|5.7|**176–177**|Theorem: `(a)(i)` $K^A$ $A$-r.e., `(ii)` $B$ $A$-r.e. $\Rightarrow B \le_T K^A$; `(b)` $A$ rec $\Rightarrow K^A \equiv_T K$; `(c)` $A <_T K^A$; `(d)(i)` **$A \le_T B \Rightarrow K^A \le_T K^B$** (forward only), `(ii)` $A\equiv_T B \Rightarrow K^A \equiv_T K^B$|✓|
|5.8|**177**|Def: jump $\mathbf{a}' = \mathrm{d}_T(K^A)$ of a Turing degree $\mathbf{a}$|✓|
|5.9|**177–178**|Theorem: `(a)` $\mathbf{a}<\mathbf{a}'$; `(b)` $\mathbf{a}\le\mathbf{b} \Rightarrow \mathbf{a}'\le\mathbf{b}'$; **`(c)` $\mathbf{0}'\le\mathbf{a}'$; `(d)` $B\in\mathbf{b}, A\in\mathbf{a}$ and $B$ is $A$-r.e. $\Rightarrow \mathbf{b}\le\mathbf{a}'$** *(Remark 2: $(\mathbf{0})' = \mathbf{0}'$)*|✓|
|5.10|**178**|Theorem: unique least upper bound $\mathbf{a} \cup \mathbf{b} = \mathrm{d}_T(A \oplus B)$ of two Turing degrees (details left as exercise similar to `2.8`)|○|
|5.11|**178**|**Post's problem** (named header): does there exist an r.e. degree $\mathbf{a}$ with $\mathbf{0} < \mathbf{a} < \mathbf{0}'$?|—|
|5.12|**179**|Theorem (Dekker): given any non-recursive r.e. degree $\mathbf{a}$, there is a simple set of degree $\mathbf{a}$|○|
|5.13|**179**|**Theorem (Friedberg, Muchnik)**: $\exists$ r.e. $A, B$ with $A \nleq_T B, B \nleq_T A$ ($\mathbf{0} < \mathbf{a}, \mathbf{b} < \mathbf{0}'$)|⚠|
|5.14|**179**|Theorem: for any r.e. degree $\mathbf{a} > \mathbf{0}$ there is an r.e. degree $\mathbf{b}$ with $\mathbf{b} \mid \mathbf{a}$|⚠|
|5.15|**179**|Sacks' Density theorem: r.e. $\mathbf{a} < \mathbf{b} \Rightarrow \exists$ r.e. $\mathbf{c}$ with $\mathbf{a} < \mathbf{c} < \mathbf{b}$|⚠|
|5.16|**179**|**Sacks' Splitting theorem**: r.e. $\mathbf{a} > \mathbf{0} \Rightarrow \exists$ r.e. $\mathbf{b}, \mathbf{c} < \mathbf{a}$ with $\mathbf{a} = \mathbf{b} \cup \mathbf{c}$|⚠|
|5.17|**180**|Theorem (Lachlan, Yates): `(a)` minimal pair of r.e. degrees $> \mathbf{0}$ with glb $\mathbf{0}$; `(b)` r.e. degrees do not form a lattice|⚠|
|5.18|**180**|Theorem (Shoenfield): $\exists$ non-r.e. degree $\mathbf{a} < \mathbf{0}'$|⚠|
|5.19|**180**|Theorem (Spector): minimal degree existence ($\mathbf{a} > \mathbf{0}$ with no $\mathbf{0} < \mathbf{b} < \mathbf{a}$)|⚠|
|5.20|**180**|Cor (to `5.14`): for any r.e. m-degree $\mathbf{a} > \mathbf{0}_m$ there is an r.e. m-degree $\mathbf{b}$ with $\mathbf{b} \mid \mathbf{a}$ (proved `✓` in 6 lines on p. 180)|✓|

### 10 — Effective operations on partial functions

Needs 4–7 · 8 tasks · 173 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|183|Def: recursive operator $\Theta : \mathcal{F}_m \to \mathcal{F}_n$ via computable finite-approximation index $\phi(z,\mathbf{x})$|✓|
|1.3|**184**|Def: continuous operator; monotone operator on $\mathcal{F}_m \to \mathcal{F}_n$|✓|
|1.4|**184**|Theorem: every recursive operator is continuous and monotone|✓|
|1.5|185–186|Theorem: $\Theta$ is recursive $\iff$ `(i)` continuous and `(ii)` effectively continuous on finite functions|✓|
|2.1|189–190|Myhill–Shepherdson I: recursive $\Psi : \mathcal{F}_m \to \mathcal{F}_n \Rightarrow \exists$ total computable $h$, $\Psi(\phi_e^{(m)}) = \phi_{h(e)}^{(n)}$|✓|
|2.2|190|Def: extensional total function $h$ on indices ($\phi_e = \phi_j \Rightarrow \phi_{h(e)} = \phi_{h(j)}$)|✓|
|2.3|191|Myhill–Shepherdson II: extensional total computable $h \Rightarrow \exists!$ recursive $\Psi$ with $\Psi(\phi_e) = \phi_{h(e)}$|✓|
|3.1|192–193|**First Recursion theorem (Kleene)**: recursive $\Psi : \mathcal{F}_n \to \mathcal{F}_n$ has a computable least fixed point $f = \bigcup_k \Psi^k(f_\emptyset)$|✓|

### 11 — The second Recursion theorem

Needs 4–5, with 7 and 9 for Myhill · 8 tasks · 181 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|200|Second Recursion theorem (Kleene): total computable $f \Rightarrow \exists n,\, \phi_n^{(m)} = \phi_{f(n)}^{(m)}$|✓|
|1.4|202|Cor: computable $f(x,\mathbf{y}) \Rightarrow \exists e,\, \phi_e(\mathbf{y}) \simeq f(e,\mathbf{y})$|✓|
|1.6|203|Second proof of Rice's theorem from `1.1`|✓|
|1.8|204|Self-reproducing program (quine): $\exists P,\, \forall x,\, P(x){\downarrow}\gamma(P)$|✓|
|1.9|205|Totally $W$-introspective program ($\exists e,\, W_e = \{e\}$ / $E_e = \{e\}$)|✓|
|2.1|207|Effective padding / infinitely many indices from enumeration|✓|
|2.2|207|Second proof that $K$ is not recursive|✓|
|3.1|**210**|Parametrised Second Recursion theorem: total computable $f(x,\mathbf{z}) \Rightarrow \exists$ total computable $n(\mathbf{z})$ with $\phi_{n(\mathbf{z})}^m = \phi_{f(n(\mathbf{z}),\mathbf{z})}^m$|✓|
|3.2 [repeat]|**210**|**Theorem (Myhill)**: Creative sets are m-complete (`(repeat of 9-3.5; proved here)`)|✓|

### 12 — Complexity of computation

Needs 1–5 and 11 · 20 tasks · 201 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.1|213|Def: URM step-count time functions $t_P(\mathbf{x}), t_e^{(n)}(\mathbf{x})$|✓|
|1.2|214|$\mathrm{Dom}(t_e) = \mathrm{Dom}(\phi_e)$ and `'t_e(x) = y'` decidable (URM step measure satisfies Blum)|✓|
|1.4|214|Arbitrarily complex $0$-$1$-valued total computable functions above any total computable bound|✓|
|1.6|216|Def: abstract Blum computational complexity measure $(\phi_e, \Phi_e)$|✓|
|1.7|216|Lemma: `1.5` example measures (URM jumps, max register, TM steps/tape) are Blum measures|✓|
|2.1|219|**Blum pseudo-Speed-up**: effective $P_j$ from $P_e$ with $\phi_j$ total, **$\phi_j = f\text{ a.e.}$**, $r(t_j) < t_e\text{ a.e.}$|✓|
|2.2|220|Blum Speed-up: $\forall$ total computable $r$, $\exists$ total computable $f$ s.t. $\forall P_e$ for $f$, $\exists P_j$ for $f$ with $r(t_j(x)) < t_e(x)\text{ a.e.}$|✓|
|3.1|223|Def: complexity class $C_b = \{f \text{ total} : \exists e,\, \phi_e = f \wedge t_e(x) \le b(x)\text{ a.e.}\}$|✓|
|3.2|224|Gap theorem (Borodin–Trakhtenbrot): $\exists$ increasing total computable $b$ with $C_b = C_{r \circ b}$|✓|
|4.1|225|Def: Kalmár elementary functions $\mathscr{E}$ ($0, S, U_i^n, +, \dot{-}$, substitution, bounded $\sum, \prod$)|✓|
|4.2|226|$\mathscr{E}$ closed under bounded $\mu$; elementary predicates closed under $\neg,\wedge,\vee,\exists y<z,\forall y<z$|✓|
|4.3|227|Standard arithmetic/prime/exponentiation/coding battery lies in $\mathscr{E}$|✓|
|4.4|227|$\mathscr{E}$ closed under bounded primitive recursion ($h(\mathbf{x},y) \le j(\mathbf{x},y)$ with $j \in \mathscr{E}$)|✓|
|4.5|227|Cor: URM step-configuration functions $\sigma_e, c_n, j_n$ (`5-App.`) are elementary|✓|
|4.6|228|Cor: total $\phi_e$ with $t_e(\mathbf{x}) \le b(\mathbf{x})\text{ a.e.}$ for $b \in \mathscr{E}$ is elementary|✓|
|4.7|230|$f \in \mathscr{E} \Rightarrow \exists k\,\forall \mathbf{x},\, f(\mathbf{x}) \le b_k(\max(\mathbf{x}))$ (**fixed-height exponential value bound**, )|✓|
|4.8|231|Cor: diagonal $b_x(x)$ is primitive recursive but not elementary ($\mathscr{E} \subsetneq \mathcal{PR}$)|✓|
|4.9|231|$f \in \mathscr{E} \Rightarrow \exists$ URM program $P$ computing $f$ in elementary time $t_P \in \mathscr{E}$|✓|
|4.10|231|Lemma: $h \in \mathscr{E}$ defined by recursion from elementarily-time-computable $f,g \Rightarrow h$ computable in elementary time|✓|
|4.11|**233**|Theorem: **a total function $f(\mathbf{x})$** is elementary iff it is computable in time $\le b_k(\max(\mathbf{x}))$, for some $k$ ($\mathscr{E} = \bigcup_{k \ge 0} \mathscr{C}_{b_k}^*$)|✓|

### 13 — Further study

Survey following 1–12 · 0 tasks · 201 cumulative
