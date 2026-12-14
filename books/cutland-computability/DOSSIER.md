# Nigel Cutland · Computability

*An Introduction to Recursive Function Theory*, Cambridge University Press, 1980, ISBN 9780521294652 · [FE #75 with reviews](https://github.com/derekblair/formalize-everything/issues/75) · 14 December 2026 UTC

**Hold Cutland for the next slot.** The strongest opportunity is a uniform translation between register programs and recursive codes. The separate Alama development already proves unary equivalence. The translation affects even apparently settled results such as the recursion theorem. The remaining degree theory and complexity work each need a separate effort. A dossier PASS establishes neither a slot nor permission to start proofs.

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
|2.6|78|Total unary non-computable function exists (diagonal $\phi_x(x)+1$ when defined, zero otherwise)|✓|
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
|1.1|101 (section start)|Diagonal membership `'x ∈ W_x'` ($K$) is undecidable|✓|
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
|4.1|140 (section start)|Def: simple set ($A$ r.e., $\bar{A}$ infinite, $\bar{A}$ contains no infinite r.e. set)|✓|
|4.2|140|Simple $\Rightarrow$ neither recursive nor creative|✓|
|4.3|141|Post: a simple set exists ($>2e$ witness construction)|✓|

### 8 — Arithmetic and Gödel's incompleteness theorem

Needs 6–7 · 14 tasks · 119 cumulative

|Item|Page|Statement|Text|
|---|---|---|---|
|1.2|**145**|Lemma: decidable $M(\mathbf{x}) \Rightarrow$ constructible $\mathscr{L}$-statement $\sigma(\mathbf{x})$ with $M(\mathbf{a}) \iff \sigma(\mathbf{a}) \in \mathscr{T}$|⚠|
|1.3|**145**|Lemma: `(a)` $n \in K \iff \mathsf{n \in K} \in \mathscr{T}$; `(b)` $n \notin K \iff \mathsf{n \notin K} \in \mathscr{T}$ (sans-serif $\mathsf{n \in K} \equiv \exists y\,\sigma_R(\mathbf{n},y)$, no bar)|✓|
|1.4|146|Lemma: $\exists$ total computable $g$ such that $g(n)$ is the statement-number of $\mathsf{n \notin K}$ (**syntactic only**)|✓|
|1.5|146|Theorem: $\mathscr{T}$ is not r.e.; in fact $\mathscr{T}$ is **productive**|✓|
|2.3|**147**|**Lemma**: $(\mathscr{A},\mathscr{D})$ recursively axiomatised (`(2.1)–(2.2)`) $\Rightarrow$ provable set $\mathscr{Pr}$ is r.e.|✓|
|2.4|**147–148**|Theorem: $(\mathscr{A},\mathscr{D})$ recursively axiomatised + **all provable statements true** ($\mathscr{Pr} \subseteq \mathscr{T}$) $\Rightarrow \exists \sigma \in \mathscr{T} \setminus \mathscr{Pr}$|✓|
|3.1|150|Lemma: decidable $M(\mathbf{x})$ represented in PA: `(a)` $M(\mathbf{a}) \Rightarrow \vdash_{\mathrm{PA}} \sigma(\mathbf{a})$; `(b)` $\neg M(\mathbf{a}) \Rightarrow \vdash_{\mathrm{PA}} \neg\sigma(\mathbf{a})$|⚠|
|3.2|150|Cor: $n \in K \Rightarrow \mathsf{n \in K}$ provable in PA (**forward only**)|✓|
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
|2.6|**162**|Theorem: the induced order $\le_m$ on m-degrees is a partial order, with strict part $<_m$|✓|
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
|5.14|**179**|**False as printed, see below.** Theorem: for any r.e. degree $\mathbf{a} > \mathbf{0}$ there is an r.e. degree $\mathbf{b}$ with $\mathbf{b} \mid \mathbf{a}$|⚠|
|5.15|**179**|Sacks' Density theorem: r.e. $\mathbf{a} < \mathbf{b} \Rightarrow \exists$ r.e. $\mathbf{c}$ with $\mathbf{a} < \mathbf{c} < \mathbf{b}$|⚠|
|5.16|**179**|**Sacks' Splitting theorem**: r.e. $\mathbf{a} > \mathbf{0} \Rightarrow \exists$ r.e. $\mathbf{b}, \mathbf{c} < \mathbf{a}$ with $\mathbf{a} = \mathbf{b} \cup \mathbf{c}$|⚠|
|5.17|**180**|Theorem (Lachlan, Yates): `(a)` minimal pair of r.e. degrees $> \mathbf{0}$ with glb $\mathbf{0}$; `(b)` some pair of r.e. degrees has no greatest lower bound either among all degrees or among r.e. degrees|⚠|
|5.18|**180**|Theorem (Shoenfield): $\exists$ non-r.e. degree $\mathbf{a} < \mathbf{0}'$|⚠|
|5.19|**180**|Theorem (Spector): minimal degree existence ($\mathbf{a} > \mathbf{0}$ with no $\mathbf{0} < \mathbf{b} < \mathbf{a}$)|⚠|
|5.20|**180**|**False as printed, proof requires repair.** Cor (to `5.14`): for any r.e. m-degree $\mathbf{a} > \mathbf{0}_m$ there is an r.e. m-degree $\mathbf{b}$ with $\mathbf{b} \mid \mathbf{a}$ (proved `✓` in 6 lines on p. 180)|✓|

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
|4.7|230|$f \in \mathscr{E} \Rightarrow \exists k\,\forall \mathbf{x},\, f(\mathbf{x}) \le b_k(\max(\mathbf{x}))$ (**fixed-height exponential value bound**)|✓|
|4.8|231|Cor: diagonal $b_x(x)$ is primitive recursive but not elementary ($\mathscr{E} \subsetneq \mathcal{PR}$)|✓|
|4.9|231|$f \in \mathscr{E} \Rightarrow \exists$ URM program $P$ computing $f$ in elementary time $t_P \in \mathscr{E}$|✓|
|4.10|231|Lemma: $h \in \mathscr{E}$ defined by recursion from elementarily-time-computable $f,g \Rightarrow h$ computable in elementary time|✓|
|4.11|**233**|Theorem: **a total function $f(\mathbf{x})$** is elementary iff it is computable in time $\le b_k(\max(\mathbf{x}))$, for some $k$ ($\mathscr{E} = \bigcup_{k \ge 0} \mathscr{C}_{b_k}^*$)|✓|

### 13 — Further study

Survey following 1–12 · 0 tasks · 201 cumulative

### Checks on the item boundaries

The archived v2 `book-ocr-item-census.txt` (SHA-256 `2da86e71d8d190b3ceb3af7bbf1978f9c537a74e8c1fa28aaf47bea49dcde457`, 11 November) is a partial header index. All its definition, lemma, theorem and corollary keys occur above, counting composite keys. Cambridge places the Ch. 5 appendix at 95, 6 §1 at 101 and 7 §4 at 140. These section anchors supersede the earlier page estimates. Exercise headers in that index for further checking are 1-3.3, 2-3.4/4.16/5.4, 3-4.6/5.4/6.3, 4-2.3, 6-1.8, 7-1.4/2.18/3.13/4.4, 8-1.6/4.3, 10-1.7/3.4, 11-3.4 and 12-1.8/2.3. Header detection alone cannot classify their contents.

**CORRECTION to the inherited proof obligations.** I also checked the project's archived v3 page extracts 156, 166, 179, 180 and 210 by OCR and inspected 179 visually (image SHA-256 `6aece27e1378e6b17f818022f84f516d3b4661ee92a33254faa870b34a7a4f9b`). Page 179 makes 7-2.18(7) (injective enumeration), 7-4.4(2) (simplicity of deficiency positions) and 9-5.21(6) (degree equivalence) proof dependencies for 9-5.12. It prints only positivity in 5.14. Substitute the complete r.e. degree from 5.6. Every r.e. degree is below it, so incomparability is impossible. Record the literal text as refuted and propose **positive and incomplete** for the repaired theorem. T below has exactly that restriction. Likewise 5.20 fails for the complete r.e. m-degree by 9-3.2. Even m-incompleteness alone would not justify applying repaired 5.14 to a representative's T-degree. A sufficient restricted case assumes its T-degree incomplete. Keep these two rows for scope and require an explicit errata decision before freezing.

## 2. Live screen audit

Checked 14 December 2026 UTC using GitHub default HEAD commits, recursive trees and raw files at the recorded SHA. Dates are commit timestamps. Paths below are relative to the indicated repository or stated directory, with .lean understood for Lean modules. A, T and P returned truncated global trees. Positive evidence is from file bodies. Separate recursive reads of A's Decidability and T's Computability subtrees returned untruncated counts of 69 and 150 Lean files. No global absence inference. Reading theorem hypotheses and proof bodies and searching for placeholders do not verify builds, transitive axioms, independence or license compatibility.

|Key|Repository at revision|UTC|
|---|---|---|
|C|[leanprover/cslib · `131fe0f921d4eefd1ba65be460cd4036ded60763`](https://github.com/leanprover/cslib/tree/131fe0f921d4eefd1ba65be460cd4036ded60763)|2026-12-12T07:29:24Z|
|A|[facebookresearch/atlas-lean · `5d2bbea27beea4c52237341f01ad734ae807f723`](https://github.com/facebookresearch/atlas-lean/tree/5d2bbea27beea4c52237341f01ad734ae807f723)|2026-12-14T16:37:31Z|
|T|[TauCetiProject/TauCeti · `8e79718bb615237855c8662226bfb51ab981f149`](https://github.com/TauCetiProject/TauCeti/tree/8e79718bb615237855c8662226bfb51ab981f149)|2026-12-14T18:33:09Z|
|M|[leanprover-community/mathlib4 · `dee8aebd1fb112149d288e7514efd6949189b4e1`](https://github.com/leanprover-community/mathlib4/tree/dee8aebd1fb112149d288e7514efd6949189b4e1)|2026-12-14T19:10:39Z|
|P|[prove2me/formalpedia · `f7bed7c14aa7174f65312f707cdda705203403d5`](https://github.com/prove2me/formalpedia/tree/f7bed7c14aa7174f65312f707cdda705203403d5)|2026-12-14T20:00:52Z|
|R|[optpku/ReasBook · `2cf184aa6d275408afeca1e27df7c6080559aaed`](https://github.com/optpku/ReasBook/tree/2cf184aa6d275408afeca1e27df7c6080559aaed)|2026-12-06T07:51:34Z|
|Q|[uds-psl/coq-library-undecidability · `c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c`](https://github.com/uds-psl/coq-library-undecidability/tree/c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c)|2026-06-24T19:36:29Z|
|I|[isabelle-prover/mirror-afp-devel · `b839bf451c63c6d7645c9f2d514b2ad88934a2fd`](https://github.com/isabelle-prover/mirror-afp-devel/tree/b839bf451c63c6d7645c9f2d514b2ad88934a2fd)|2026-12-10T22:36:50Z|
|H|[HOL-Theorem-Prover/HOL · `558dc9286c5b07947e012b56b26f89ead93fb265`](https://github.com/HOL-Theorem-Prover/HOL/tree/558dc9286c5b07947e012b56b26f89ead93fb265)|2026-12-13T05:50:15Z|
|F|[cslib-community/cslib-frontier · `9fa87aceb7efb657efa404e412125c99c6eadcb3`](https://github.com/cslib-community/cslib-frontier/tree/9fa87aceb7efb657efa404e412125c99c6eadcb3)|2026-12-14T20:13:00Z|
|G|[FormalizedFormalLogic/Foundation · `14119ba5988abb0b18853362c94f7cde76673b50`](https://github.com/FormalizedFormalLogic/Foundation/tree/14119ba5988abb0b18853362c94f7cde76673b50)|2026-12-12T09:43:56Z|
|S|[uds-psl/coq-synthetic-computability · `7e019a047314a75d90f33899a6ff023a22e9d618`](https://github.com/uds-psl/coq-synthetic-computability/tree/7e019a047314a75d90f33899a6ff023a22e9d618)|2026-09-09T13:36:44Z|
|D|[TauCetiProject/TauCetiRoadmap · `c50442ce80884ad452675e5f1d6aafe99a275355`](https://github.com/TauCetiProject/TauCetiRoadmap/tree/c50442ce80884ad452675e5f1d6aafe99a275355)|2026-12-14T18:55:31Z|

### Historical controls

These are re-resolved revisions from the screen and #75 spot checks. Counts use recursive Lean files under the directories below. All seven historical trees returned complete.

|Source|Revision|UTC|Count|
|---|---|---|---:|
|leanprover/cslib|`4c9eeed7ba5135e60a43279597c2bd0983f7f8c3`|2026-11-09T23:37:49Z|6|
|facebookresearch/atlas-lean|`18d1aa399b6ebaa8cd9c4a48795b43f6734c3785`|2026-11-05T21:17:41Z|40|
|facebookresearch/atlas-lean|`f2bb5a9fa39dfd10dd48cbaa633fcefb9d702c60`|2026-11-10T17:25:23Z|40|
|TauCetiProject/TauCeti|`0b0a51c7049a5cbf3eecb0d409ac35c6fe8ee15b`|2026-11-10T06:51:03Z|67|
|TauCetiProject/TauCeti|`83769e442d55cda9d85b3927a93b286831c595ff`|2026-11-10T12:06:22Z|67|
|leanprover-community/mathlib4|`3881f16c6c9bbbe83591e92c29c629835717ef99`|2026-11-10T08:47:21Z|29|
|leanprover-community/mathlib4|`e00dcc4752b2c8447f8a84856518360859099662`|2026-11-10T16:49:25Z|29|

**CORRECTION on dates and counts.** C's e76f1cf gave 422. The six files already exist at 4c9eeed, whose commit date is Nov 9. A already had 40 at 18d1aa3. T had 67 at both November pins. M still has 29 under Mathlib/Computability, with exactly the same paths as 3881f16c6c. The screen's list omits Language, StateTransition and AkraBazzi/{AkraBazzi,GrowsPolynomially,SumTransform}. The [path history](https://github.com/leanprover-community/mathlib4/commits/master/Mathlib/Computability/) from Oct 21 through Nov 10 UTC gives #45066, #45063, #44348, #44345 and #42316 (set notation/API change) plus #45741, docstrings at 14:11 UTC Nov 10, after the screen's M pin. Five is snapshot-dependent.

### Register machines and indices

* **C** Cslib/Computability/URM (6). Defs:24,43–47,102,132,159 credits Cutland and defines Z/S/T/J, total register maps, lists of instructions and state. Its header credits Jesse Alama under Apache 2.0. Execution:174–214 distinguishes halting from output and relates evaluation to execution. Computable:35–40 requires equality of partial outputs on every finite input vector. StandardForm:196–225 preserves halting and evaluation. StraightLine.straight_line_halts covers jump-free programs. Basic completes the directory. This settles the model question. For composition and recursion with disjoint scratch registers see the separate U development below.
* **A** CSLibExt/Computability/Decidability (68 direct Lean files, 69 recursive). No literal sorry found in the 69 bodies. LICENSE begins with an ML-use notice before Apache text. Do not infer unrestricted reuse or repository-wide proof status. URMBridge:839 proves unary URM to Partrec. ChurchTuring imports that file and MathlibExt/Computability/TuringMachine/Recursive/Equiv:51, which equates **total** computability with inhabited binary-encoded TM2 computations. CounterMachines:249,260 simulates increment and conditional jump steps. RAMMachines:192–224 stabilizes halted executions and gives evaluation membership. None supplies the reverse compiler.
* **CORRECTION on wanted files.** At f2bb5a9 the four cited routes were missing. At A, WantedExt/TheoryOfComputation/{PartrecToURM,BlumSpeedup,FriedbergMuchnik} contain `theorem_wanted` declarations. MyhillBackAndForth was not located there. See the actual isomorphism proof below. Wanted declarations contribute zero.
* **M** Partrec:157,231–247 defines unary recursion and encoded partial and total maps. PartrecBasis:151–161 connects vector and unary presentations. TuringMachine/ToPartrec describes PartrecToTM2.tr in the direction **from** recursive codes. Its machine construction cannot be used backwards by name. PartrecCode:509–530 gives primitive recursive specialization, injectivity, s-m-n and code existence. Lines 649,702,938,1006,1011 prove bounded soundness, completeness, primitive recursiveness, unbounded search and universal partial evaluation. These are Code facts. No equality with Cutland's program numbering follows automatically.

### Sets, arithmetic and operators

* **M** RE:132,160,167,228,245 defines decidability and semidecidability, gives r.e. domains and both versions of Post's criterion. Halting:32,42,60–67 proves Rice for extensional properties and fixed-input halting r.e., undecidable and not co-r.e. **A** Undecidable:63–102 transfers halting and Rice to TM2. TuringReducible:105–107 uses input **zero**, while Cutland uses self-application. REComplete:73,87,111–137 gives r.e. membership and one-one and many-one completeness. Totality:68,110 excludes recognition on both sides. RiceApplications studies emptiness and domain equality, insufficient by itself for all finiteness claims.
* **CORRECTION.** Rice–Shapiro is 7-2.16. Item 7-3.2 transfers productivity. A SpecialSets:42–59 uses a partial productive witness defined on eligible indices, weaker on its face than 7-3.1. Lines 82–145 exclude r.e. productivity and computable simple or creative sets. SimpleExistence:253 supplies a simple predicate. For a **total** productive witness use A CSLibExt/TheoryOfComputation/MyhillCreative:312–319. This newer theorem changes v5's treatment of 9-3.5. See §4.
* **G** Foundation/FirstOrder/Arithmetic/R0/Representation:463,474 connects r.e. and decidable predicates with Σ₁ and Δ₁ representations. Under Foundation/FirstOrder/Incompleteness, First:59–66 assumes r.e., extension of R₀ and Σ₁ soundness. RosserProvability:161 assumes r.e., extension of IΣ₁ and consistency. Halting:96 derives incompleteness via halting. Church:24 addresses first-order undecidability. These give real Lean overlap. Check language, coding, PA instances and sentence strength separately. For 8-4.1 use the positive map taking n to the code of the assertion n ∈ K, obtaining K ≤ₘ Pr by the argument of 8-3.4 (p. 156). Add REPred Pr from 8-2.3 and transfer productivity to complements. Incompleteness alone supplies no such reduction.
* **T** TauCeti/Algebra/Polynomial/Sturm now shows 15 Lean files (14 at 83769e44). Tarski:300 counts distinct roots on the **open** interval via sturmSeq with nonzero endpoints. That gives the closed count in 6-4.1 by endpoint exclusion. HalfLine.card_roots_toFinset_Ici and Iic handle rays for nonzero polynomials. For 6-4.2 still implement rational arithmetic and handle endpoint roots, empty intervals and the identically zero case.
* **CORRECTION.** PCP is outside Ch. 8. A PCP:456,500,524 reduces modified PCP and proves recognizability. PCPBinary:173 proves Boolean PCP undecidable. F CslibFrontier/Computability/PostCorrespondence (7 files) Undecidable.not_computablePred_solvable generalizes to alphabets with two distinct symbols. This does not implement the Post/Markov model equivalences of 3 §5.

### Degrees, priority and complexity

* **M** RecursiveIn supplies oracle recursion. TuringDegree:72–109 constructs the partial-function preorder and quotient order. Reduce:354,370,407,431 treats many-one degrees, their order and sum join. **A** Degrees:1315–1331 builds predicate degrees and reflexivity/transitivity. TuringReducible:126 transfers many-one reductions. Minimal:77–107 concerns least **indices** and their nonrecognizability, unrelated to Spector minimal degrees. ArithmeticalHierarchy:261 identifies Σ₁ with r.e. predicates. Neither this identification nor a code fixed point proves Ch. 10's unique extension to arbitrary partial inputs.
* **D** TauCetiRoadmap/ComputabilityTheory/STATUS.md tracks an earlier Dec 6 snapshot. **T** TauCeti/Computability has 150 observed Lean files. SingleOracle/Code:831,904,955 embeds ordinary recursive functions and specializes oracle codes at the constant-zero oracle. Approximation/CEOracle:155 characterizes computability in a c.e. oracle via approximations with relative modulus. Approximation/Jump:162,171 characterizes jump computation by convergent approximations. Jump/Basic:120,135,174,222,232 gives relative domain reduction, the c.e. upper bound, strict nonreduction, monotonicity and equivalence preservation. TuringDegree:162,179,562,572 gives bottom, computability and join tests. Build the c.e. representative predicate and identify the complete degree explicitly for 9-5.4/5.6.
* **T** Simple/Post:171 proves simplicity, Simple/Low.simple_lowSimpleSet and Simple/Lowness:117 prove simplicity and lowness of the same set. FriedbergMuchnik/Basic:364–405 proves incomparability and both strict bounds, answering 9-5.11 via 9-5.13. SacksSplitting/Degree:185 gives low incomparable halves strictly below a noncomputable c.e. degree with exactly that supremum (9-5.16). Line 272 additionally requires that the empty jump does **not** reduce to the given set for the repaired 5.14.
* **P** envs/0df444a/index-002.jsonl:7629 still identifies f8667d51-9f79-4281-aa2c-9b64f99087eb. Solutions/hex_f8/hex_66/Sol_Computability_friedberg_muchnik.lean:14–16 proves CEnumerable A and B with TuringIncomparable A B ([accepted solution](https://prove2.me/submissions/bc70d5ac-4c92-4145-b9bb-ae32091ae48f)). Checked the eight solution bodies corresponding to index-003.jsonl:3786–3793 under Solutions/hex_{3c,53,88,83,56,d2,a0,50} in row order, covering finite evaluation, exactness, stabilization, follower safety, requirements and enumeration. No sorry, unsafe or axiom tokens found there. Check the local predicates against T before combining. Only these two shards queried for statements. MANIFEST.json lists multiple environments. No full-index negative.
* **CORRECTION.** A Blum:44,67,78,96 supplies domain agreement, decidable cost graph, eventual classes and monotonicity. BlumGap:87 gives equal classes under computable stretch ≥ identity without an increasing-bound conclusion. **F** CslibFrontier/Computability/BlumComplexity (10 files) Gap:181 provides a strictly increasing bound above an arbitrary computable floor. Speedup:424,512,521 gives a binary-valued total computable function, eventual strict improvement for computable stretch and no fastest program. The faster program computes the same function. This existential theorem alone cannot supply the effective index map in 12-2.1 with almost-everywhere agreement. Check concrete URM costs and the class's totality convention. F is a separate community repository requiring provenance and independence review.

F also supplies relevant comparisons under CslibFrontier/Foundations/Computability. RecursiveInSmn:144 and RecursiveInUniversalPartial:871 supply specialization and universality. RecursiveInRecursion:101 proves a single self-reference equation uniform in **every partial oracle**. RecursiveInContinuous:254 characterizes continuity on total Baire space by a code with an auxiliary oracle parameter. This leaves the effectiveness and partial-input issues of 10-2.3. KleenePostJump:534 bounds incomparable sequences by halting without the c.e. requirement of 9-5.13.

### Independent searches and negatives

**Material CORRECTION to novelty.** Repository queries for Cutland and "unlimited register machine" with language Lean found two additional sources.

* **U** Jesse Alama, [jessealama/cslib-urm, 68440bfcfae6e8dbcf3d549e59949053fcc776e2](https://github.com/jessealama/cslib-urm/tree/68440bfcfae6e8dbcf3d549e59949053fcc776e2), Jan 25 2026 UTC. Urm/Computable:31–36 requires both domain equivalence and correct output. Lines 57,68 give successor and projections. StandardForm:418–447 preserves halting and result. Composition/Basic:39 assumes nonzero outer arity. PrimitiveRecursion/Basic:54 and Minimization/Basic:43 construct register realizers. **Both directions of unary equivalence have proofs in U**, detailed below. All 43 Urm/ Lean files searched without finding sorry, admit, unsafe or axiom. Its lean-toolchain is v4.27.0-rc1. C and U have different definitions and overlapping authorship. Count this once. Neither a drop-in import nor a second independent implementation is established.
* [petervdonovan/cutland-urm, 5a77ed43346a6b5f63e940b6e09dab819b221ce1](https://github.com/petervdonovan/cutland-urm/tree/5a77ed43346a6b5f63e940b6e09dab819b221ce1), Oct 3 2023 UTC. Urm/Urm:13–15,40,65,76 uses arrays and bounded execution, with execute_big fixing fuel 100. No equivalence proof there. A Rice-Shapiro code search also surfaced [flengyel/CategoricalEssentialIncompleteness, c599a68f540eff69595873140a5b9af4b8acc80c](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/c599a68f540eff69595873140a5b9af4b8acc80c/Lean/PCats.lean), Dec 9 2026 UTC. Lean/PCats:31–50,138 describes categorical foundations. No finite graph basis theorem for Code follows from the cited imports.

**Palomar CORRECTION.** [Versions](https://data.palomar-registry.org/versions/PALOMAR-2026-10-03-000001.json) lists v1 and v2 of Marbach's linear control work. [Entry v2](https://data.palomar-registry.org/entries/PALOMAR-2026-10-03-000001-v2.json), SHA-256 `bf869467d32de3c2f49db7c1b25a1cc27691d8584d044f148de8d0b668b269cc`, concerns continuity of solutions. It gives no priority construction. No Cutland, Myhill, Friedberg or Blum hit in [recent](https://data.palomar-registry.org/recent.json). [PalomarWeb assets/security.mjs](https://github.com/PalomarRegistry/PalomarWeb/blob/c36a2fce489a5b630d52a270136fa85d7554e7ab/assets/security.mjs) (Dec 13 2026) describes a capped feed. Index, manifest and MSC 03D25 JSON probes returned 404. The coordinator's rev 852 registry-wide negative remains **UNVERIFIED** independently.

**R and LeanPool.** R's full path list and ReasBook/Books/*/README.md catalog links gave no Cutland, computability, Friedberg, Myhill or Blum match. This does not inspect separate release branches. The [LeanPool root module](https://github.com/LeanPool/lean-pool/blob/main/LeanPool.lean) in the web index only describes the build. GitHub API repository, HEAD and historical commit queries and raw main and historical module requests returned 404. Repository and commit searches did not recover the source. The November v1 dossier §3 row 22 (SHA-256 `e3dc978cf55b47562e1bb40f78b588c99d68a754972d0b16ef0911ccded27e25`, per #75) names `8bbde3a6de815108d41922c9362ebbe38422663a`, Nov 10, LeanPool/PointwiseComposition/CategoricalRiceShapiro. Its current head, any corresponding classical theorem and the screen's blanket negative remain **UNVERIFIED**.

**Other proof assistants.** These are evidence for proof design only.

* Q theories/Synthetic/Models_Equivalent.v:24 chains TM, stack, Minsky, FRACTRAN, functional Diophantine and μ-recursive realizability. MinskyMachines/MM_undec.v:23, MuRec/MuRec_undec.v:8 and TM/UTM_undec.v:9 give undecidability results. StringRewriting/Reductions/SR_to_PCSnf.v:133 and StringRewriting/PCSnf_undec.v:10 concern normal systems. L/Computability/Rice.v:146,187 and Scott.v:6 are undecidability for extensional λ-term predicates. The latter does not assert the Rice–Shapiro basis criterion.
* S theories/Basic/Myhill.v:296 gives mutually inverse reductions for discrete enumerable types with injections each way. PostsProblem/low_simple_predicates.v:78 proves existence of an undecidable semidecidable predicate to which K does not Turing-reduce under partiality, EPF and encoding parameters. No Shapiro string found in the S theory sources. A constructive Post result and the two-set priority theorem need different pins.
* I thys/Universal_Turing_Machine/HaltingProblems_K_H.thy:378,460 reduces K1 to H1 and excludes a decider. Minsky_Machines/Minsky.thy:798 establishes recursive inseparability of reachability cases. Recursion-Theory-I/RecEnSet.thy:1201,1622,1783 gives Post's characteristic-function test, one-completeness of the universal set and Rice. The creative/simple attribution is unsupported there. Complete_Non_Orders/Kleene_Fixed_Point.thy:113 gives order-theoretic leastness of a quasi-fixed point, without recursive indices. DPRM_Theorem/DPRM.thy:14 converts r.e. sets to Diophantine sets. Incompleteness/Goedel_I.thy:647 and Goedel_II.thy:50 give an independent true sentence and a consistency unprovability result in the HF development. The four latter subject files RecEnSet, DPRM, Goedel_I and Goedel_II still have the #75 corrected historical blob prefixes 49202490, 2780b0e2, 671f9e97 and 74396652 (historical commit `4b076586fd221d5514e28428a35910db2e814e41`, Nov 8). No basis for the screen's broad Ch. 1–11 credit.
* H examples/computability/recursivefnsScript.sml:164 and unary_recfnsScript.sml:387 relate recursive presentations. lambda/recfunsScript.sml:237 gives recursion, lambda/recsetsScript.sml:513,552 non-enumerability of the complement of K and Rice, lambda/HaltingProblemsScript.sml:34 self-application. A separate Kleene normal-form endpoint in the inspected scripts remains UNVERIFIED.

Web cross-checks used author/title with Lean, Coq, HOL and URM, then Rice–Shapiro, Myhill and Friedberg–Muchnik queries. [Carneiro, ITP 2019](https://arxiv.org/abs/1810.08380) explains the recursive-code foundations. [Ciaffaglione, 2011](https://arxiv.org/abs/1111.3109) studies coinductive URM semantics. [Zammit, thesis Ch. 3](https://kar.kent.ac.uk/21861/1/on_the_readability_of_machine_checkable_zammit.pdf#page=39) discusses register machines in HOL. [Close, The Axiom Profile of Computation](https://larsenclose.com/research/the-axiom-profile-of-computation/) reports categorical results including Myhill. These were discovery checks, with no node credit. The November search misses on Rice–Shapiro and Friedberg–Muchnik are overturned by A, T and P. No complete text implementation identified in this bounded search.

## 3. Mathlib readiness

This is a conservative **source overlap** count. Each listed item gets one point for a matching mathematical definition or conclusion in the source's own representation, including specialization of a stronger theorem. M takes precedence. E counts additional Lean sources. No credit for partial clauses, a plausible construction alone, other assistants or a second proof of the same item within a row. Unlisted items are unscored, even where support is likely. This measures reusable statements before transport, with no estimate of hours saved. Numeric keys are local to the chapter.

|Ch.|Tasks|M keys|E keys|Main dependency or outstanding proof|
|---|---:|---|---|---|
|1|3|4.1|C 3.1|RE.ComputablePred and URM execution. Relate register offsets and domain codings.|
|2|22|4.1, 5.1|C 2.1, 2.2 and U 3.1, 4.4, 5.2|Primrec/Basic.nat_rec and Nat.rfind_min give recursion and ordered search. Preserve divergence at earlier candidates, including in compiled substitution.|
|3|15|2.1, 3.1|U 2.2|PartrecBasis and Primrec. Ackermann:344,389 separates classes for M's ack. Check ψ normalization and implement the Post and Markov translations.|
|4|11|4.1|—|PartrecCode.smn solves binary specialization. Establish γ bijective, padding, tuple iteration and effective translations. Define the total diagonal in 2.6 with a fallback value when evaluation diverges.|
|5|8|1.2, 1.3|—|eval_part and Halting:64 (a two-input decider would decide every section). Convert bounded evaluation into the book's primitive recursive computation trace.|
|6|20|1.7, 6.1, 6.11|T 4.1|Halting.rice and RE. Endpoint removal for Sturm is immediate. Effective root counting, group word problem and multivariate DPRM need separate proofs.|
|7|26|1.1, 2.1, 2.6|A 2.9, 2.16, 4.3|RE and Code. Use Totality, RiceShapiro and SimpleExistence. Transport total productive witnesses and derive the non-negative polynomial range characterization.|
|8|14|—|G 3.7|Apply Rosser to PA with the required instances. Need a common syntax and effective numeral substitution for truth, representation and creative provability.|
|9|46|1.1, 2.1, 2.2, 2.4, 2.5, 2.6, 2.8, 5.1|A 1.6, 3.4, 3.5 and T 5.10, 5.11, 5.13, 5.16|Reduce:43,133–154,308–431 and TuringDegree. Prove oracle presentation invariance. Sacks density, minimal pairs and nonexistence of meets remain major risks. Resolve 5.14 and 5.20 first.|
|10|8|—|—|Partrec.fix concerns iteration of a partial transition. Need graph continuity, effective finite approximants, unique operator extension and a least computable fixed point.|
|11|8|1.1|A 1.8|PartrecCode.fixed_point and RecursionTheorem.exists_quine. Uniform parameter dependence and literal self-indexing require special care.|
|12|20|—|A 1.6 and F 2.2, 3.2|Specialize gap to stretch ≥ identity. Bound both simulator and compiler in the elementary class. Preserve the totality condition at 4.11.|
|13|0|—|—|Further reading only.|

**23/201 = 11.4% M**, plus 23 external, **46/201 = 22.9% surveyed Lean overlap**. The remaining 155 include uninspected candidates and disputed statements. No global novelty percentage follows. For comparison my independent reparse of v5 §3, preserving its double rows, zero rows and Post answer, gave 66 PIN, 18 variant, 67 assembly and 50 open/external. Its half-weight convention gives (66 + 9 + 33.5)/201 = 54.0%. That is a historical planning score. In particular v5's PIN labels do not certify equivalence of numberings, and subsequent U, A and T findings change the underlying evidence.

## 4. Five candidate pins

The short verbatim extracts below come from the strongest relevant public formal statements located in this audit. Repository, version and date are specified above, with file and lines linked here. Each target is keyed to the Cutland statement in §1. No priority claim or claim of globally maximal generality is intended. Freeze types, arity, indexing, domain equivalence, library versions, licenses and axiom reports in a separate reviewed manifest.

### 1. URM and partial recursion · 3-2.2 p. 50, 3-4.7 p. 57

[Alama, U, Urm/Partrec.lean:823–832](https://github.com/jessealama/cslib-urm/blob/68440bfcfae6e8dbcf3d549e59949053fcc776e2/Urm/Partrec.lean#L823-L832) gives `(hf : Nat.Partrec f) : URMComputable1 f`. [U, Urm/Simulate/Simulate.lean:250ff](https://github.com/jessealama/cslib-urm/blob/68440bfcfae6e8dbcf3d549e59949053fcc776e2/Urm/Simulate/Simulate.lean#L250) gives `(hf : URMComputable1 f) :` followed by `Nat.Partrec f`. The first proof inducts on zero, successor, projections, pairing, composition, recursion and search. The second encodes a fixed program and simulates it. Thus the A wanted theorem has a semantic counterpart outside A.

**Acceptance.** For every arity, identify partial graphs after tuple encoding, prove U ↔ C by a step correspondence with identical outputs and reflected halting, then connect the book's tape presentation. To support Ch. 4–5 require total computable maps from Code to γ and back preserving evaluation for every input. An existential Prop proof choosing programs separately does not establish such maps. Test zero and out-of-range jumps, unused inputs and a divergent first search trial. Church's informal thesis is outside the equivalence proof.

### 2. Rice–Shapiro · 7-2.16 p. 130

[A, RiceShapiro.lean:302–306](https://github.com/facebookresearch/atlas-lean/blob/5d2bbea27beea4c52237341f01ad734ae807f723/CSLibExt/Computability/Decidability/RiceShapiro.lean#L302-L306) gives `∃ B : List (ℕ × ℕ) → Prop, TM2Recognizable B ∧ (∀ θ, B θ → IsGraph θ)` with membership on partial recursive functions equivalent to containing a listed graph. This is a two-way effective basis characterization. Cutland needs only the necessary condition with a finite **member** of the class.

**Acceptance.** Pull the r.e. index predicate back via the translator. Use rice_shapiro_finite:115–117 to get a finite-domain member below f and rice_shapiro_mono:83–85 for the converse. Prove finite graphs recursive and reconcile equality on repeated inputs. Avoid extending the conclusion to noncomputable f or inferring enumerability merely from existence of finite witnesses.

### 3. Myhill · distinguish isomorphism from 9-3.5 p. 166 and 11-3.2 p. 210

[A, MyhillIsomorphism.lean:339ff](https://github.com/facebookresearch/atlas-lean/blob/5d2bbea27beea4c52237341f01ad734ae807f723/CSLibExt/Computability/Decidability/MyhillIsomorphism.lean#L339) proves `(h : OneOneEquiv P Q) :` followed by `RecursiveIsomorphic P Q`. The reverse appears in Myhill:86. Freeze both computable injections and both membership biconditionals. The construction extends finite matchings in both directions. Myhill:38–49 defines the computable bijection and proves computability of its inverse. M MyhillNerode.isRegular_iff_finite_range_leftQuotient is about languages.

**Acceptance.** Keep isomorphism as a separate comparison, zero extra book nodes. For the printed implication use [A, MyhillCreative.lean:312–319](https://github.com/facebookresearch/atlas-lean/blob/5d2bbea27beea4c52237341f01ad734ae807f723/CSLibExt/TheoryOfComputation/MyhillCreative.lean#L312-L319). For an r.e. predicate it links a total productive witness for the complement, one-one equivalence to halting, one-one completeness and many-one completeness. Translate W indices before applying the witness. Recover both 9-3.4 and 9-3.5. If following the textbook proof, use 11-3.1 without assuming the result being proved.

### 4. Kleene II · 11-1.1 p. 200 and 11-3.1 p. 210

[M, PartrecCode.lean:1021–1042](https://github.com/leanprover-community/mathlib4/blob/dee8aebd1fb112149d288e7514efd6949189b4e1/Mathlib/Computability/PartrecCode.lean#L1021-L1042) gives `(hf : Partrec₂ f) : ∃ c : Code, eval c = f c`. Its fixed_point at 1021 handles total code transformers directly. A RecursionTheorem:55,63 derives a quine and a singleton domain, not the general source theorem.

**Acceptance.** For total computable F(e,z) require a total computable n(z) with equal partial evaluations at n(z) and F(n(z),z) on every m-tuple. Apply the fixed point once to a body taking paired parameter and input, computing F on the current code specialized to the parameter. Specialize that single fixed point by smn. Choosing a witness for each z separately loses computability. Code equality and leastness are absent.

### 5. Friedberg–Muchnik · 9-5.13 p. 179

[T, FriedbergMuchnik/Basic.lean:364–417](https://github.com/TauCetiProject/TauCeti/blob/8e79718bb615237855c8662226bfb51ab981f149/TauCeti/Computability/FriedbergMuchnik/Basic.lean#L364-L417) gives `¬TuringReducible A.oracle B.oracle ∧ ¬TuringReducible B.oracle A.oracle` with both membership predicates r.e. Line 405 adds both strict interval memberships and incomparable degrees. This matches the printed theorem including the consequence. P provides another predicate-level formulation.

**Acceptance.** Translate characteristic oracles both ways and verify that reduction quantifies over all oracle programs. Identify the bottom and the empty jump with the book's 0 and degree of K. Preserve both nonreductions under quotienting. For proof reconstruction, separate the effective stage construction, finite injury and permanent witness verification from the degree argument. A single intermediate degree proves only 5.11.

## 5. Execution order and decision

1. **Pilot 1–3 and 4 §1.** Fix a common state and numbering interface and work through U ↔ C on substitution, search and nontermination. Require a uniform compiler before expanding scope.
2. **Finish 4–5, then the recursion core of 6–7.** Build specialization, universal simulation, Rice, Post and effective finite witnesses. Isolate the external group, polynomial and logic applications.
3. **11 and 9 §§1–3.** Derive uniform self-reference, then creative completeness. Use the result once. Keep the isomorphism comparison separate.
4. **10.** Construct the finite graph presentation, prove Myhill–Shepherdson both ways, then iterate from the empty graph. Effective union and leastness are separate deliverables.
5. **8 and the applications of 6–7.** Settle arithmetic syntax, representation, incompleteness and the positive reduction to provability. Return to Sturm, group word problems, DPRM and 3 §5.
6. **9 §§4–5 and 12.** Transport relative computation and priority results after the errata decision. Freeze step costs independently and prove elementary bounds before claiming complexity coverage. Audit the Ch. 13 bibliography at closeout.

|Execution risk|Early check|
|---|---|
|Numbering or oracle translation preserves outputs only on terminating inputs|Require equality of partial graphs in both directions and uniform parameter maps.|
|Different toolchains, licenses and proof dependencies|Check a common revision, transitive axioms and permission for each proposed reuse before importing anything.|
|False statements or stronger hypotheses hidden in reductions|Keep literal and corrected targets side by side for 9-5.14/20, total witnesses, arithmetic effectiveness and eventual time inequalities.|

**Recommendation — do not pick Cutland next.** First, even the reverse unary bridge and the hard Myhill direction have public proofs, reducing the novelty of the screen's flagship package. Second, a whole-book commitment includes unrelated major results such as density and minimal pairs whose proofs the text sends elsewhere. Third, the printed degree assertions prevent a literal all-statements completion. The strongest smaller candidate is a reviewed uniform indexing interface followed by Ch. 10, conditional on the pilot establishing a genuine gap. The November PASS and the rotation label confer no selection. No proof work, vendoring or review appointment is authorized here.

DOSSIER COMPLETE.
