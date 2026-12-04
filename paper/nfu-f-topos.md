---
title: An ETCS Foundation for Large Sets over New Foundations with Urelements
author: Zuhair Al-Johar
affiliation: University of Baghdad
date: December 4, 2026
documentclass: amsart
fontsize: 11pt
geometry: margin=1.12in
abstract: |
  Relative to the consistency of Zermelo–Fraenkel set theory with Choice (ZFC), we construct an expansion of New Foundations with urelements (NFU) whose category of coded set-functions is a model of Lawvere's Elementary Theory of the Category of Sets (ETCS) with Choice. Every ambient set of sets is an object of this category, including the set of all ambient sets. In every model of the expansion axioms the coded category is a nondegenerate elementary topos, and for each object there is an object admitting no monomorphism into it. The category satisfies ETCS with Choice whenever ambient splitting Choice holds. In the constructed model this principle follows from Choice in the source ZFC model. The same expansion witnesses consistency of the extended NFU theory in a finite signed-tableau calculus. We give the construction formalized in Lean and document its verification.
msc: 03E70, 03C30, 18B25, 03B35
keywords: New Foundations with urelements, relative consistency, elementary topos, ETCS, stratified comprehension, Lean
---

# 1. Introduction

New Foundations with urelements (NFU) admits a set of all objects because the formula $x=x$ satisfies the syntactic restriction on comprehension. That restriction, called stratification, requires a formal assignment of levels to variables. It obstructs some familiar graph definitions, such as the usual test for evaluation of a function considered as an element of a set of function graphs. We ask whether an expansion of NFU can retain its universal set while supporting ordinary categorical universal properties for a class of large sets. Jensen [7] established the relative consistency of NFU. We use primitive type-level pairing, which places a pair and its two arguments at one common level.

Our expansion adds a relation $F$ coding certain objects by objects with no members. Its restrictions to the sets of interest have set graphs. A second axiom provides names for subsets and an incidence relation that can be used in stratified graph definitions. The objects include the set of all sets, and their arrows correspond bijectively to the ordinary NFU set graphs between those sets. The background documents [1, 2] motivate the axioms and discuss their foundational implications. The model construction below uses the closed-set argument of the combined Lean development [3].

An elementary topos has finite limits, exponentials and a subobject classifier. A monomorphism is an arrow cancellable on the left, and an epimorphism is cancellable on the right. A section of $f:A\to B$ is a map $r:B\to A$ with $fr=1_B$. Nondegeneracy means the initial and terminal objects are nonisomorphic. We use the categorical formulation of Lawvere's Elementary Theory of the Category of Sets (ETCS) with Choice [8] as a nondegenerate elementary topos with a terminal generator, a natural numbers object and a section for every epimorphism. A terminal generator means that maps from the terminal object distinguish parallel arrows. The natural numbers object is specified by the recursion property in §5.2. We also verify Boolean subobjects explicitly in §5.1.

**Theorem 1.** Let $T$ be the theory of §2, and write $\operatorname{Con}_{\rm tab}$ for absence of a finite refutation in the calculus of §6.

1. In every model of $T$, the coded category is a nondegenerate elementary topos. It contains every set of sets and the set of all sets. For each object $A$ there is an object admitting no monomorphism into $A$. Neither the domain of $F$ nor its subclass of objects with no members is represented by a set.
2. If $\operatorname{Con}_{\rm tab}(\mathrm{ZFC})$ holds, then $\operatorname{Con}_{\rm tab}(T)$ holds. A single model of $T$ satisfies part 1 and has a coded category with a natural numbers object, Boolean subobjects, a terminal generator and a section for every epimorphism.
3. In any model of $T$, the four additional properties in part 2 hold together if and only if every surjective NFU set-function between NFU sets has a section given by an NFU set-function.

**Corollary (ETCS on large NFU sets).** If $\operatorname{Con}_{\rm tab}(\mathrm{ZFC})$ holds, there exists a model of the extension $T$ of NFU whose coded category is a model of Lawvere's ETCS with Choice and in which every ambient set of sets, including the set of all ambient sets, is an object of that category.

Theorem 1(2) gives all the required properties in a single expansion. More generally, the coded category of every model of $T$ with ambient splitting Choice is a model of ETCS with Choice by Theorem 1(1) and (3). Ambient splitting Choice is the requirement that every surjective NFU set-function between ambient sets has an NFU set-function section. The base axioms already give a nondegenerate elementary topos with a terminal generator, Boolean subobjects and a natural numbers object.


# 2. Axioms and graph coordinates

The language has equality, membership $\in$, a unary predicate $\mathrm{Set}$, a binary pair term $p$, and a binary relation $F$. The universe is nonempty. Membership implies sethood of the right argument. Extensionality applies to sets, and equality of pairs implies equality in both coordinates. Write $\mathrm{Empty}(a)$ for $\forall x\,x\notin a$. This condition includes the empty set and all urelements. Empty pairing asserts that $p(a,b)$ has no members whenever both arguments have none.

In the language omitting $F$, a stratification assigns integer levels to variable names. Bound names may first be renamed to avoid collisions. In a pair term both arguments and the result have the same level. Equality matches levels and membership raises the level by one from left to right. Sethood takes a well-typed term at any level. The logical constructors impose no further constraints. Comprehension gives a set $\{x:\varphi(x,\vec u)\}$ for every stratified formula and all parameter values. The basic logical syntax is falsity, implication and universal quantification, with the usual classical abbreviations.

Write $D=\{x:\exists y\,F(x,y)\}$ as an external class. An object is a set whose members all lie in $D$.

- **F1.** If $F(x,u)$ and $F(y,v)$, then $x=y$ if and only if $u=v$. Thus $F$ is a partial function with injective values. Denote its value on $x\in D$ by $c(x)$.
- **F2.** Every $c(x)$ has no members.
- **F3.** Every set lies in $D$.
- **F4.** If $x,y\in D$, then $p(c(x),c(y))\in D$.

The **local function axiom (LF)** gives, for each object $A$, a set $L_A$ whose members are exactly the $p(x,c(x))$ with $x\in A$. The **power representation axiom (PR)** gives, for each object $A$, an object $E$ and a set $R$. Each member of $R$ is $p(e,a)$ with $e\in E$ and $a\in A$. For each set $I\subseteq A$ there is exactly one $e\in E$ such that
$$
\forall a\in A\quad (a\in I\ \longleftrightarrow\ p(e,a)\in R).
$$
Conversely, each $e\in E$ determines such a set-subset by stratified comprehension from $R$. The names in $E$ and the set-subsets of $A$ thus correspond bijectively in the metatheory.

An ordinary graph of a function $A\to B$ is an NFU set whose entries are pairs $p(a,b)$ with $a\in A$, $b\in B$, with exactly one such $b$ for each $a$. A coded graph has entries $p(c(a),c(b))$ subject to the same totality and uniqueness on decoded arguments. LF gives both changes of coordinates. For example, decode $g$ by forming the graph with edge test
$$
\exists u\,v\,[p(a,u)\in L_A\land p(b,v)\in L_B\land p(u,v)\in g].
$$
Conversely use the ordinary graph and existentially quantify over $a,b$ in the same local coding tests. The edge variables have a common level and graph parameters one higher. F1 and Extensionality give inverse unique graph assignments. Identities and compositions on ordinary graphs come from equality and relational composition by stratified comprehension. Their encodings give the corresponding coded operations. The category laws follow from the relation laws and equality of graphs with the same edges. Hence the coded category is identified, on the same objects, with the full subcategory of NFU sets and ordinary set-functions on the specified objects. We use ordinary graphs in the arguments below.

# 3. The topos and its size

The empty set is initial and the singleton of the empty set is terminal. In general every singleton of an element of $D$ is an object, and each such singleton is terminal. Objects are closed under taking set-subsets. Thus the equalizer of two maps $A\to B$ is the inclusion of the subset on which their graphs agree. Restricting an equalizing graph to that codomain gives its unique factorization.

The product of $A,B$ is the set $P$ of all $p(c(a),c(b))$ with $a\in A$, $b\in B$. Comprehension uses $L_A,L_B$ and F4 makes $P$ an object. The projections are graphs formed using the same local coding tests. For maps $h:X\to A$, $k:X\to B$, the pairing sends $x$ to $w$ exactly when there are $a,b,u,v$ with
$$
\begin{gathered}
p(x,a)\in h,\quad p(x,b)\in k,\quad p(a,u)\in L_A,\\
p(b,v)\in L_B,\qquad w=p(u,v).
\end{gathered}
$$
All edge variables share one level. Functionality and pair injectivity give the unique map with these projections. Products, equalizers and the terminal object give finite limits.

Apply PR to the product $P$ of $A,B$. Restrict its naming object $E$ to names whose incidence rows decode, via the projections of $P$, to total single-valued relations $A\to B$. Write $B^A$ for the restricted object. The tests for totality and functionality are stratified. For evaluation on the product of $B^A$ and $A$, use the projections to obtain the input name $e$ and element $a$. The output is $b$ if there is $w\in P$ projecting to $a,b$ with $p(e,w)\in R$. For a map from the product of $X,A$ into $B$, hold $x\in X$ fixed and form the set of $w\in P$ belonging to its induced function at $x$. PR gives the unique name. The transposed graph tests agreement on every $w$ between incidence and the given map at $x$. These are all graph tests with edge variables at one level and graphs one higher. Evaluation and the uniqueness of the transposed map follow from agreement on each row and uniqueness in PR. The same row construction classifies subobjects of the product of $X$ and $A$ by maps $X\to E$, so PR provides categorical power objects.

Singleton points detect failure of injectivity. Thus monomorphisms are exactly the injective graphs. Comprehension gives their images, and reversal of the graph gives the inverse onto the image. A subobject of $A$, meaning a monomorphism into $A$ up to isomorphism over $A$, is therefore represented by an inclusion of a set-subset. Form the two-element object from the empty set and its singleton, and designate one point as true. The characteristic graph of any subset is the only arrow to this two-element object whose pullback of true represents the subset. Existence uses comprehension with membership and its negation, and the universal property follows by factoring graphs through the inclusion. The empty object and a singleton are nonisomorphic, proving nondegeneracy. A subobject of the product of $X$ and $A$ is represented by a subset of the product. Its slices along the projections are subsets of $A$. PR on $A$ supplies the unique name for each slice, and the assignment of names is again a stratified graph by agreement against the two projections and incidence. This represents subobjects of the product by maps $X\to E$, which is the defining property of a categorical power object.

The set $S_{\rm all}=\{x:\mathrm{Set}(x)\}$ exists by comprehension and is an object by F3. Every set of sets is an object by the same axiom. Fix an object $A$ and its PR witnesses $E,R$. If $m:E\to A$ were monic, its ordinary graph would define the stratified subset
$$
I=\{a\in A:\exists e\,(p(e,a)\in m\land p(e,a)\notin R)\}.
$$
Let $e$ name $I$ and put $a=m(e)$. Injectivity gives $a\in I$ exactly when $p(e,a)\notin R$. The incidence row named by $e$ gives the opposite equivalence. So $E$ admits no monomorphism into $A$. A set representing $D$ would be an object receiving all the inclusions. A set representing the empty elements of $D$ would give a representation of $D$ by its union with $S_{\rm all}$, since every non-set has no members. This union is given by a stratified disjunction. Theorem 1(1) follows.

# 4. Constructing the model

## A closed-set chain with an automorphism

Write $\in_M$ for membership in a model $M$ of ZFC, and $X^M$ for the external collection of members of an internal set $X$. A *closed set* here is an internally transitive set containing the unordered pair of any two members and the powerset of each member. For any internal transitive set $X$, iterate the internal powerset operation starting at $X$ along the full internal $\omega^M$. Definable finite recursion constructs the stages and Replacement collects them. They are transitive and increasing by internal induction. The union of their range is closed and contains $X$ as a member. In fact each pair of members of a stage belongs to the next stage, and each powerset of a member belongs to the stage after that. The base $X$ itself belongs to its first powerset.

Starting with a model of ZFC, construct a model $M$ with an integer-indexed chain $d_i$ of closed sets with $d_i\in_M d_j$ for $i<j$. Obtain a membership automorphism $j$ sending $d_i$ to $d_{i-2}$, and a fixed marker $c\in_M\omega^M$ unequal to every externally standard numeral. Here is the model-theoretic argument. Use Skolem functions choosing witnesses for existential formulas of the pure membership language. Require the closed-set chain, the marker exclusions and invariance of all atomic equalities and memberships between Skolem terms under every integer shift of the $d_i$, fixing the marker and numeral constants.

For a finite fragment, choose a marker avoiding the prohibited numerals and interpret the Skolem functions in the starting model. Repeatedly apply the closed-set construction beginning at internal $\omega$ to make an external infinite seed chain. Each atomic test of two terms is a two-coloring on increasing tuples from the seed chain. The tuple positions correspond to the finitely many labels occurring in the terms. Repeated applications of infinite Ramsey to the finitely many colorings give a common infinite homogeneous subsequence. Assign all finitely many labels needed, including the shifted ones, to that subsequence in order. Shifting preserves the order in each tuple, so all required atomic invariances follow. The Lean proof encodes the tuple tests in a common finite window.

Take an ultrapower indexed by finite fragments, using an ultrafilter extending the filter generated by fragments containing each specified requirement. This filter is proper because a finite list of requirements is contained in their union. In each coordinate interpret the constants using a realization of that finite fragment. Łoś's induction gives the tests in the ultrapower. The Skolem term hull is elementary by the witness property and satisfies ZFC. On the hull the shift is well defined by atomic equality invariance, preserves membership by atomic membership invariance and has the opposite shift as inverse. This yields the stated $j,c$ and coherent integer powers of $j$. Let
$$
U=d_0,\qquad B=d_{-1},\qquad C=j(U)=d_{-2}.
$$
Then $C\in_M B\in_M U$. This construction uses an arbitrary starting model and applies without external well-foundedness.

## Sethood, membership and comprehension

On the external carrier $U^M$, put $S=\mathcal P^M(C)$ and define
$$
\mathrm{Set}_N(a)\ \longleftrightarrow\ a\in_M S,\qquad
x\in_N a\ \longleftrightarrow\ a\in_M S\land j(x)\in_M a .
$$
Thus $a$ represents the exact internal subset $j^{-1}(a)$ of $U$, and an internal subset $X$ of $U$ is represented by $j(X)$. By closure $S\in_M B$, and by transitivity its members lie in $U^M$. The representation verifies Extensionality.

For internal Kuratowski pairing $\langle\ ,\ \rangle_M$, let
$$
\tau(x)=\langle C,x\rangle_M,\qquad
p_N(x,y)=\tau(\langle x,y\rangle_M).
$$
Closure ensures these values lie in the carrier. The tag always contains the internal singleton of $C$. If the tag were an internal subset of $C$, transitivity of $C$ would imply $C\in_M C$, contrary to Foundation. Thus all tags and all primitive pairs in this witness are urelements. Injectivity follows from that of Kuratowski pairing, and empty pairing follows from the urelement calculation.

For a stratified formula and integer level $k$, transport each value at level $k$ by $s_k=j^{-k}$. Quantification at that level is bounded by $s_k(U)$, sethood is membership in $s_k(S)$, and pairing is the same tagged construction with $s_k(C)$ as marker. A membership atom with levels $k,k+1$ satisfies
$$
x\in_N a\ \longleftrightarrow\
s_k(x)\in_M s_{k+1}(a)\land s_{k+1}(a)\in_M s_{k+1}(S)
$$
since $s_{k+1}j=s_k$. Equality at the same level is preserved. The translation uses pure membership formulas with internal parameters for the transported values and sets. Induction on terms and formulas proves agreement of evaluations, using bijectivity on the shifted carrier at quantifiers. Separation on $s_k(U)$, transport back by $s_{-k}$, and the representation of subsets by $j$ yield the comprehension set for a variable at level $k$.

## The coding relation and representation axioms

Let $B_n=(\mathcal P^M)^n(B)$ for external standard $n\in\mathbb N$. Put $D=\bigcup_n B_n^M$ and take $F(x,y)$ to mean $x\in D$ and $y=\tau(x)$. Each $B_n$ is an internal member of $U$ and $S^M\subseteq B^M$. For arguments in $B_n^M$, unordered pairing costs at most one stage, Kuratowski pairing two stages and $p_N$ four stages. Hence $D$ is closed under tags and primitive pairs, using a common stage for finitely many arguments. The injectivity and emptiness of tags, containment of $S^M$, and closure of $D$ give F1–F4.

Every internal subset $X$ of $U$ with $X^M\subseteq D$ lies in a single standard stage in the sense that $X^M\subseteq B_n^M$ for some standard $n$. Otherwise the assertion that some member of $X$ lies outside the stage at index $i$ holds at each standard index. It is an internal formula since the stage relation is definable by an internal finite iteration graph. If it failed at every nonstandard index, the failures would form a nonempty internal set with a least element. This element is nonstandard, so its predecessor is nonstandard and a smaller failure. Thus the assertion holds at some nonstandard index. Each nonstandard natural is above every standard numeral, since the members of every standard numeral are exactly its standard predecessors. Monotonicity now contradicts $X^M\subseteq D$. This is the overspill argument needed for the construction.

For an object $A$ let $X=j^{-1}(A)$. The graph with entries $p_N(x,\tau(x))$ for $x\in_M X$ is an internal subset of $U$ by Separation, using the pure membership definitions of the pairs and tags. Its NFU representative gives exactly LF. For PR take $Y=\mathcal P^M(X)$. If $B_n^M$ bounds $X^M$, then $Y^M\subseteq B_{n+1}^M$. Thus $E=j(Y)$ is an object. The internal subset of $U$ of entries $p_N(e,a)$ with $e\in_M Y$, $a\in_M X$ and $a\in_M e$ gives the incidence set under the same representation. A set-subset $I$ of $A$ corresponds to $j^{-1}(I)\in_M Y$, and that element is its unique name by internal Extensionality on subsets of $X$. This proves the PR support, existence and uniqueness clauses and completes the model of $T$.

# 5. Categorical enhancements

## Points, Boolean subobjects and splitting

Maps from a terminal singleton correspond to elements of the codomain. These points distinguish different parallel graphs, which is the generator property. The subobjects of $A$ correspond in order to set-subsets of $A$, since one inclusion factors through another exactly when their images are nested. Comprehension gives intersections, unions and relative complements, so this order is Boolean.

Epimorphisms are precisely the surjective graphs. Surjectivity gives right cancellation by evaluation. If an image omits an element, the characteristic map of the image and the constant true map agree on the image but differ at that element. Thus ambient splitting Choice, the assertion that every surjective NFU set-function has a set-function section, implies categorical splitting.

For the converse, any NFU set $A$ has a singleton image $T(A)=\{\{a\}:a\in A\}$ by stratified comprehension. It is an object because singletons are sets. A surjective $g:A\to B$ lifts to a surjection $T(A)\to T(B)$ via a graph whose edge from $s$ to $t$ asserts that they are singletons of two elements joined by $g$. Their underlying elements have a common level, and the singletons and $g$ are one level above. A categorical section on the singleton objects can be lowered to a set graph by the same stratification, now asserting that the singletons of two input elements form an edge of the section graph. This gives an ambient section of $g$.

For the model of §4, consider an ordinary surjective NFU graph $g:A\to B$, allowing any ambient sets $A,B$. Represent the graph and $B$ by their exact internal subsets. By Separation the fiber over $b$ is the subset of the internal graph extension whose entries are $p_N(a,b)$. The test is pure membership with the marker $C$ as parameter. Replacement collects the family over the internal extension of $B$. Surjectivity makes each fiber nonempty and pair injectivity makes distinct fibers disjoint. Internal disjoint-family Choice gives an internal set meeting each fiber in precisely one entry. Its intersection with the internal graph extension is again an internal subset of $U$, hence has an NFU representative. Reversing the selected edges by stratified comprehension gives the section. This proves ambient splitting Choice in the same expansion used for PR and the topos.

## The natural numbers object

A natural numbers object is an object $N$ with a point $z:1\to N$ and successor $s:N\to N$ such that any point $a_0:1\to A$ and endomorphism $f:A\to A$ admit a unique map $r:N\to A$ satisfying $rz=a_0$ and $rs=fr$. We construct it from the axioms of $T$.

Choose distinct sets $b,c$. The operation $x\mapsto\{p(q,b):q\in x\}$ on $S_{\rm all}$ has a set graph. Its input and output sets share a level, with their elements and $b$ one lower. Pair injectivity and Extensionality give injectivity, and $z=\{p(b,c)\}$ is omitted from the range. Take the subset $N$ of $S_{\rm all}$ belonging to every set-subset containing $z$ and closed under this operation. The subset and graph variables sit one level above the elements. Restriction gives an injective successor $s$ on $N$ with no predecessor of $z$. A set-subset of $N$ containing $z$ and closed under $s$ equals $N$ by its definition.

For $a_0,f$, form the least set relation $R$ of pairs from $N,A$ containing the pair $p(z,a_0)$ and closed under $p(x,y)\mapsto p(s(x),f(y))$. Comprehension on pair entries tests membership in every such relation. The edge variables have one level, and candidate relations and graph parameters one higher. The resulting relation is closed and contains the base pair. It equals the relation formed by its base pair and the one-step successors of its own entries. The latter relation is included in $R$ and is itself closed since each of its pairs lies in $R$. Each pair of $R$ therefore has this base-or-successor decomposition.

The fiber at $z$ contains only $a_0$ because $z$ has no predecessor. A singleton fiber at $x$ with value $y$ gives a singleton fiber at $s(x)$ with value $f(y)$ by the decomposition and injectivity of $s$. Comprehension forms the subset with singleton fibers, so induction gives functionality and totality. Any other recursor agrees at $z$, and the subset on which its graph and $R$ agree is successor-closed. Induction and Extensionality give uniqueness. Transport through the graph identification yields the categorical universal property. This proves the natural numbers object in every model of $T$. Together with the results on points, subobjects and sections it proves Theorem 1(3).

# 6. The deductive bridge and formal statements

The finite signed-tableau calculus uses signed formulas in finite contexts. A positive sign asserts truth and a negative sign asserts falsity. There are separate supplies of variable and tableau parameter names. Refutation closes on a clash of signs, true falsity, a false equality whose sides are equated by the context, or a contradictory atomic predicate modulo such equality. Equality is generated by positive hypotheses, reflexivity, symmetry, transitivity and pair congruence. The rules include weakening, cut, the signed implication rules, instantiation of a positive universal at a parameter, a fresh witness for a negative universal and a fresh parameter naming a term. A theory is consistent when no finite context consisting of its positively signed axioms has a refutation.

The ZFC axioms are Extensionality, Empty Set, Pairing, Union, Powerset, Infinity, Foundation, full Separation and Replacement in pure membership syntax, and Choice in the form of a choice set for disjoint nonempty families. The target sentences encode the axioms of §2. Both theories close their axiom codes by universal quantification over a finite bound on variable names. In particular, the target schema indexes its stratifications by finite integer certificates. The adequacy lemmas link these encodings to their arbitrary-valuation counterparts. Freshening binders in the schema proof preserves lexical binding and stratification, including in the presence of parameters.

The completeness proof enumerates ground sentences and extends a consistent positive theory to a consistent set of signed ground formulas. At each step cut allows a consistent choice of sign. Fresh parameter extensions give witnesses for false universals and names for ground terms. The carrier is the quotient of parameter names by positive equality, with operations and relations induced by the term names and positive atoms. Congruence ensures independence of representatives. The truth lemma follows by induction on formulas, using the fact that every element is named and the witnesses for negative universals exist. Consequently tableau consistency of ZFC gives a model of its semantic axioms. Conversely, soundness follows by induction on a finite refutation tree: a context all of whose signed assertions hold cannot have a refutation. Applied to the expansion just constructed, this gives tableau consistency of $T$. The same expansion has the categorical structure proved in §§3 and 5, which establishes Theorem 1(2).

The combined Lean endpoint `relative_etcs_consistency` asserts that `ConZFC` implies both `ConTarget` and `HasETCSTargetModel`. The endpoint `relative_etcs_model` starts directly from a ZFC model. The conditional endpoint `etcs_from_axioms` supplies the graph identification and the equivalence of the four additional properties with ambient splitting Choice. The consistency predicate on the target side is for the original $T$. The ETCS corollary reads off the categorical properties of the same witness supplied by the combined endpoint.

The typed presentation of graph proofs attaches a natural level and a name to each variable and permits parameters. Its erasure assigns distinct even names to level–name pairs and disjoint odd names to finite parameter occurrences. Induction on formulas shows that the change in valuations commutes with the quantifier updates. Conversely, on the finite support of a frozen formula, shift all levels of its integer certificate by one common offset large enough to make them natural. Interpret each original name at its assigned level in the typed syntax. Evaluation is preserved for every valuation, including at quantifiers. This is the reverse coverage endpoint `etcs_schema_coverage`. Thus the two presentations use the same stratified comprehension on the same carrier.

# 7. Verification evidence

The supplied source archive [3] includes a modular entry point, `Combined.lean`, a generated counterpart, `UnifiedProof.lean`, and separate challenge fixtures. The reports in [4] record the following results for the combined proof.

**Kernel Green.** The native build passed using Lean 4.36.0 with Mathlib pinned at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The generated document passed re-elaboration with Lean's trust level set to zero. The endpoint axiom report and the passing statement comparison record the permitted metatheoretic axioms `propext`, `Classical.choice`, and `Quot.sound`. The disjoint-family Choice principle used inside the source model is an axiom of the encoded ZFC theory.

**Five locks.** The combined status and individual checker logs record acceptance by Leanchecker in paranoid mode, Lean4Lean, NanoDa, Con-leche and Con-ron. For the unified export, Lean4Lean reports 6,903 checked declarations. Con-leche and Con-ron each report acceptance of 6,902 declarations in verified mode. NanoDa reports 7,641 checked declarations with zero typechecker errors and one diagnostic from its axiom pretty-printer. The counts are the checkers’ own reported totals. The modular Comparator run checked 14 exact theorem statements and the allowed axioms. The standard driver encountered a Bubblewrap UID-map restriction after the native checks. The successful modular run used paranoid mode with Comparator's nested sandbox disabled inside the containing workspace sandbox, and returned exit status zero. The attempted direct comparison of the unified proof with the modular challenge reported a constant mismatch in the shared bridge body. The source generation check ties the flattened file to its modular sources. The unified export has separate direct checker logs, and the passing exact-statement comparison is the modular run.

**Seven semantic audits.** The combined review reports all seven as passing in their documented scopes.

1. **S1, language and binding.** Pure membership syntax at the source, exclusion of $F$ from comprehension, preservation under binder freshening and correct updates in typed erasure.
2. **S2, axiom fidelity.** The frozen NFU and $F$ fields are used on the original carrier. LF retains exact graph support and PR retains support and uniqueness. The supplied Lean ETCS source is the audit's specification for the ETCS part.
3. **S3, schema coverage.** Full source Separation and Replacement and both directions between certified and typed comprehension, including the treatment of parameters.
4. **S4, same-model integrity.** One closed-shift witness supplies both the NFU expansion and the internal fibers used to derive splitting Choice.
5. **S5, categorical fidelity.** Inverse graph translations preserve edges, identities and composition. The audit covers the topos properties, induction and unique recursion, subobjects and complements, the terminal generator and splitting.
6. **S6, frozen dependencies and checks.** Fixture hashes, exact modular statements, the permitted axiom set and the kernel checks in the recorded execution mode.
7. **S7, syntactic consistency.** The original signed-tableau predicates and their adequacy proofs give target consistency from the same model used for the categorical enhancements.

The main source locations follow the mathematical dependencies. The binding, syntax and adequacy proofs use `Binding.lean`, `DeductiveEncoding.lean` and the tableau and Henkin modules. The model construction uses `ZFCClosedShift.lean`, `ZFCConcreteShift.lean` and the concrete interpretation and transfer modules. The finite-limit, exponential and classifier proofs culminate in `ToposTheorem.lean`. `ETCSBridge.lean`, `ETCSCoverage.lean` and `ETCSCategory.lean` identify the typed graph presentation, while `ETCSChoice.lean` derives splitting in the constructed model. The combined endpoints assemble these results in `Combined.lean`.

An independent replay for this manuscript confirmed the frozen fixture hashes, the generated-source check, the native modular and unified builds, the unified trust-zero re-elaboration, and the endpoint axiom report. The five external checker results and the exact-statement Comparator result above are from the supplied logs. The seven semantic audit decisions are those recorded in the supplied review.

The pinned manifest and the scripts named `verify-combined.sh` and `check-unified-kernels.sh` in [3] describe reproduction of the reported checks. For the supplied `UnifiedProof.lean`, the combined status identifies the SHA-256 digest below. The older partial-development reports in the archive concern earlier source versions.

    1a8a2c7ab05e60d581a08f2305bead746d40e89abc7fde821a5313738909f44a

# 8. Conclusion and discussion

The category constructed from a model of ZFC is a model of ETCS with Choice that contains the set of all ambient sets as an object. The same argument gives an ETCS interpretation in every model of the extension with ambient splitting Choice. The combination of ordinary categorical operations and this object class is the foundational consequence of the relative consistency theorem.

The first background document [1] motivates two ways of treating subsets. In ambient NFU the set of set-subsets of $A$ is defined by a formula with the subset and $A$ at the same level. The direct membership relation on pairs of a subset and one of its elements has a different level constraint. PR supplies names admitting a same-level incidence graph. The exponential construction uses that graph, and the diagonal argument uses it to show that no object dominates all objects by monomorphisms. The universal NFU set itself is outside the categorical object class. If it were an object, every element of the entire universe would be in $D$, and the universal set would represent $D$. The set of all ambient sets belongs to the category because F3 supplies codes for all its members. It is also the ambient powerset of the universal set, since every ambient set is a set-subset of that universal set.

The importance notes [2] discuss Cantorian size. A set is Cantorian if it is equinumerous by a set-function with its singleton image, and strongly Cantorian if the singleton correspondence itself has a set graph. The theorem includes $S_{\rm all}$ in the category directly by sethood and F3. The cardinal inequalities proposed in the notes are outside the formal endpoints presented here. Forster, Lewicki and Vidrine [5] analyze type raising and related categorical constructions in stratified set theory, including an elementary topos on the strongly Cantorian sets. The construction here works on objects specified by the coding domain, gives ordinary exponentials on those objects and derives a natural numbers object by the tagging construction, without a separate Axiom of Counting. Their work on the stratified Yoneda lemma and small maps addresses further structure beyond the present universal properties.

Feferman's problem of accommodating large categories [6] motivates retaining a universal-set background while supporting ordinary categorical constructions on a designated collection of sets. The present theorem establishes this coexistence from the consistency of ZFC alone. A uniform encoding of arbitrary ambient categories and their functor categories would require additional results. The discussion of Muller's foundational criteria in [2] likewise raises questions about representing cumulative-hierarchy mathematics and accommodating structural constructions outside the category studied here. What the model supplies on its objects is the full finite-limit, power-object and exponential structure and the four ETCS properties. The optimal consistency strength of the extension remains open in this treatment.

The checked construction implements the role of the rank cut proposed in [1] by taking the external union of standard finite powerset stages of a closed internal set. It does not require a transitive source model, and it uses no inaccessible-cardinal assumption. The source model's nonstandard $\omega^M$ is used for overspill and boundedness. The category's natural numbers object comes from a separate internal least-relation construction in the NFU expansion. Categorical Choice follows from internal ZFC Choice on the very same witness that establishes the original topos properties.

# Declaration of AI-assisted work {.unnumbered}

OpenAI's ChatGPT (Codex) assisted with manuscript drafting, reconstruction of the exposition from the supplied Lean sources, comparison with the verification records, replay of the native Lean checks and preparation of the PDF, LaTeX and Markdown versions. The formal results and recorded checks are attributed to the cited Lean development and verification evidence.

# References {.unnumbered}

1. *NFU Topos*, supplied background document, `NFU_Topos.pdf`.
2. *NFU Topos importance*, supplied discussion document, `NFU_Topos_importance.pdf`.
3. *NFU F Topos and ETCS Combined Proof*, supplied Lean 4 source. Archive `NFU_TOPOS-ETCS.zip`.
4. *Combined proof verification logs*, supplied archive `verification-logs.zip`, especially the combined status, five-lock report, semantic review and individual logs.
5. T. Forster, A. Lewicki and A. Vidrine, *Category theory with stratified set theory*, arXiv:1911.04704 (2019), <https://arxiv.org/abs/1911.04704>.
6. S. Feferman, *Foundations of unlimited category theory: What remains to be done*, Review of Symbolic Logic **6** (2013), 6–15, <https://doi.org/10.1017/S1755020312000111>.
7. R. B. Jensen, *On the consistency of a slight (?) modification of Quine's New Foundations*, Synthese **19** (1969), 250–263.
8. F. W. Lawvere, *An elementary theory of the category of sets*, Proceedings of the National Academy of Sciences **52** (1964), 1506–1511, <https://doi.org/10.1073/pnas.52.6.1506>.
