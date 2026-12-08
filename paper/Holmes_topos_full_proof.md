# The elementary topos in Holmes’s reconstruction

*A formalized relative consistency theorem from Zermelo set theory with limit ranks*

Zuhair Al-Johar[^affiliation]

6 December 2026

## Abstract

Holmes’s Endomorphism axiom recovers ordinary membership in a Boffa model of New Foundations with urelements. We equip the range of the endomorphism with all ambient set-coded functions between its objects and prove that it is a nondegenerate well-pointed elementary topos with a natural numbers object and split epimorphisms. The construction uses Kuratowski pairs for the actual arrow codes. The objects form an ambient set that belongs to itself, and its ambient union is the universal set, which is outside the category. The relative consistency theorem starts with syntactic consistency of Zermelo set theory with Choice and Foundation and a scheme asserting arbitrarily long finite chains of represented limit ranks. The proof is formalized in Lean 4 and independently replayed in Nanoda.

## 1 The theorem and its source theory

In a Boffa model there are two membership relations to distinguish. The ambient relation is the membership of NFU [3], with a universal set. The recovered relation is the ordinary membership found by Holmes [1]. Our category uses the recovered sets as objects, represented by their ambient codes. Its arrows are ambient graphs. The distinction matters when taking unions and when proving the universal properties, which quantify over all such graphs.

**Theorem 1.1 (Relative consistency).** Let ZC be Zermelo set theory with full first-order Separation, Foundation, Infinity and Choice in its well-ordering form. Let LR be the scheme defined below. Let $T_{\mathrm{H}}$ be the first-order theory specified in Section 5. Then

$$
\operatorname{Con}(\mathsf{ZC}+\mathsf{LR})\implies\operatorname{Con}(T_{\mathrm H}),
$$

where $\operatorname{Con}(T)$ means that there is no formal derivation of falsity from $T$ in classical first-order logic with equality.

The source language is pure membership with equality. The Zermelo axioms include Extensionality, Empty Set, Pairing, Union and Power Set. The following definition specifies precisely what rank existence the proof uses. Call $d$ a good rank if there are a nonzero limit ordinal $\lambda$, an inductive set $w \in \lambda$, and a set-coded history $h$ on $\lambda + 1$, such that $h(\lambda ) = d$ and

$$
x\in h(i)\iff\exists k\in i\; x\subseteq h(k)\qquad(i\le\lambda).\tag{1}
$$

An inductive set contains $\varnothing$ and is closed under $x \mapsto x \cup \{x\}$. Each history is an actual graph using Kuratowski ordered pairs, with exactly one value at every index. One instance of LR, for each $n \ge 0$, asserts the existence of good ranks $d_{0} \in d_{1} \in \cdots \in d_{n}$. The scheme gives finite chains individually. The proof uses no Replacement or general Rank axiom.

## 2 Producing a moved rank

Assume $\operatorname{Con}(\mathsf{ZC}+\mathsf{LR})$. We first produce a model and then pass to a model with a membership automorphism. All assertions of rank, ordinal, subset, finiteness internal to a model, and well-ordering inside a model are evaluated there.

### 2.1 From a consistent theory to a model

We use the classical Hilbert calculus with implication $\to$, falsity $\bot$, universal quantification, and equality. Negation is implication into $\bot$ and the other connectives and the existential quantifier have their usual classical definitions. The propositional axioms are $P \to (Q \to P)$, distribution of implication over a common premise, and $\neg \neg P \to P$. The quantifier axioms are universal distribution over implication, vacuous generalization, and capture-free instantiation. Equality has reflexivity and substitution in formulas. The rules are modus ponens and generalization. The axioms of either theory are sentences. Soundness follows by induction on derivations: instantiation evaluates a formula at the assignment updated by the substituted value, equality substitution preserves the assigned value, and generalization uses truth at every assignment. In particular, truth of all axioms in a nonempty model rules out a derivation of $\bot$.

For completeness, introduce countably many new names interpreted as constants. A consistent theory stays consistent in the expanded language: any finite proof of contradiction involving fresh constants could replace them by distinct fresh variables, with bound names renamed to avoid capture. For an existential sentence $\exists x \varphi (x)$, adjoin the witness implication $\exists x \varphi (x) \to \varphi (c)$ with $c$ fresh in the theory and in $\varphi$. To see preservation of consistency, a contradiction after adjoining this implication would, by deduction and classical logic, yield both $\exists x \varphi (x)$ and $\neg \varphi (c)$ in the old theory. Replace the fresh constant in the second derivation by a fresh variable and generalize to contradict the existential sentence. The deduction theorem here is used for sentence premises, so generalization can be moved through a deduction: the quantified variable is absent from the free variables of the discharged premise.

Enumerate the sentences of the expanded language. At each stage decide the next sentence by adjoining it or its negation, preserving consistency. If both extensions were inconsistent the deduction theorem would give contradictory conclusions in the preceding theory. Also adjoin a witness implication whenever an existential sentence is considered. Each stage uses only finitely many of the new constants, so a fresh one is available. The union is consistent by finiteness of proofs. Its deductive closure decides every sentence and has witnesses for its existential sentences. Form the model with domain the constants modulo derivable equality. Interpret membership and sethood by the corresponding atomic sentences in the closure. Equality substitution makes these interpretations independent of representatives. The induction establishing the truth lemma treats implication by deductive closure and completeness of the sentence decisions. For a universal sentence, derivability gives each constant instance by instantiation. Failure of derivability gives its negation and hence an existential counterexample with a named witness. All domain elements have constant representatives, so this is exactly the semantics of the universal quantifier. This proves the model-existence step used here. The same reasoning applies in the pure source language.

The pair abbreviation is eliminable: replace a pair term by an existentially introduced value, requiring that it be the unordered pair of the singleton of the first component and the unordered pair of both components. Pairing and Extensionality give existence and uniqueness, so induction on terms and formulas proves correctness of this expansion.

### 2.2 Rank histories and the finite-chain scheme

Work inside the source model. An ordinal is a transitive set of transitive sets linearly ordered by membership. Foundation gives induction on an ordinal for any definable property: separate the bad indices and, if any exist, take a membership-minimal one. Ordinals are comparable. Indeed a proper initial segment of an ordinal is the set of predecessors of the least omitted element and is itself an element of the ordinal. The intersection of two ordinals is an initial segment of both, by transitivity. If it were proper in both, it would be an element of both, and hence of itself. Foundation excludes this. This proves comparability, including for the ordinal domains of histories.

**Lemma 2.1 (Properties of a represented history).** Two histories agree at each index common to their domains. In a history write $V_{i} = h(i)$. For $i < j$ in its domain, $V_{i} \subseteq V_{j}$ and $V_{i} \in V_{j}$. Each $V_{i}$ is transitive, and $i \subseteq V_{i}$.

**Proof.** For agreement, separate the disagreement indices in the smaller domain. At the first disagreement, the values at every smaller index are equal; equation (1) then gives the same membership extension for both values. Extensionality excludes a disagreement. For monotonicity, a witness $k < i$ to $x \in V_{i}$ is also below $j$ and witnesses $x \in V_{j}$. Taking $k = i$ and $x = V_{i}$ in (1) gives $V_{i} \in V_{j}$. For transitivity, suppose $y \in x \in V_{i}$. There is $k < i$ with $x \subseteq V_{k}$, so $y \in V_{k} \subseteq V_{i}$. Finally, induct on $i$ to show $i \subseteq V_{i}$. If $k < i$, induction gives $k \subseteq V_{k}$, so $k \in V_{i}$ by (1). The first-disagreement and induction arguments use only definable subsets of represented ordinal domains.

Consequently good ranks are comparable by equality or membership and are transitive. At a limit level $D = V_{\lambda }$, let $a \in D$ and choose $i < \lambda$ with $a \subseteq V_{i}$. If $b \subseteq a$, the same $i$ witnesses $b \in D$. Every subset of $a$ is in $V_{i+1}$, so $\mathcal{P}(a) \subseteq V_{i+1}$ and $\mathcal{P}(a) \in D$. If $x \in \bigcup a$, then $x \in y$ for some $y \in a \subseteq V_{i}$, so $x \in V_{i}$ by transitivity. This gives $\bigcup a \in D$. For $a, b \in D$, put both in one $V_{j}$ below $\lambda$ by the increasing property and the limit condition. Then $\{a, b\} \subseteq V_{j}$, giving pairing. A nonzero limit level contains $\varnothing$, since $\varnothing \subseteq V_{0}$. The inductive ordinal $w \in \lambda$ belongs to $D$ by Lemma 2.1 and (1).

For each external $n$, the property of being the endpoint of a chain of $n + 1$ good ranks is a first-order formula: existentially quantify its other $n$ entries and ask for membership at each link. An instance of LR supplies one endpoint $b$. Separate all endpoints in $b \cup \{b\}$ and choose a membership-minimal one $r_{n}$ by Foundation. If another endpoint lay strictly below $r_{n}$, it would also lie in $b \cup \{b\}$ by transitivity of $b$, contradicting minimality. Comparability thus makes $r_{n}$ the least endpoint among all endpoints. A chain of length $n + 2$ ending at $r_{n+1}$ has penultimate entry $q$ that ends a chain of length $n + 1$. Either $r_{n} = q$ or $r_{n} \in q$. Since $q \in r_{n+1}$ and $r_{n+1}$ is transitive, both cases give $r_{n} \in r_{n+1}$. Repeated transitivity gives the strict order for every $m < n$. The sequence $(r_{n})$ is chosen externally. Its existence does not require a source set collecting the endpoints.

### 2.3 An indiscernible term model

On the starting model add metatheoretic Skolem operations. For each existential formula with a finite ordered list of parameters, its operation selects a witness when one exists, and a fixed default otherwise. Include a function for the source Kuratowski pair. In the term language add names $c_{i}$ for $i \in \mathbb{Z}$. Require all $c_{i}$ to denote good ranks, require $c_{i} \in c_{j}$ for $i < j$, and require the same truth value for any atomic equality or membership test of Skolem terms when evaluated on any two increasing tuples of name indices of the appropriate length. Tests can repeat or omit argument places inside a term. Each test uses finitely many places.

**Lemma 2.2 (Finite assignments).** Any finite list of these requirements has a realization in the starting model, with all names assigned to good ranks.

**Proof.** Fix the finite list. For each atomic test of arity $k$, color the strictly increasing $k$-tuples of natural numbers by the result of evaluating the test at the corresponding ranks $r_{n}$. Each coloring has two colors. For completeness, an infinite homogeneous sequence for any such coloring is obtained by induction on $k$. Arity zero is immediate. For arity $k + 1$, choose a first point from an infinite reservoir, and thin the remaining reservoir by the induction hypothesis so that all $k$-tuples placed after that point give the same color. Repeat, keeping reservoirs nested. For each selected point $p$, all tuples whose first entry is $p$ and whose other entries are later selected points have one color depending only on $p$. Infinite pigeonhole makes this color constant on an infinite subsequence. Apply this argument successively to each test. Thinning preserves the homogeneity already obtained. Assign the finitely many indices occurring in the requirements, in increasing order, to successive ranks from the common homogeneous sequence. The strict order of the ranks gives the membership requirements and homogeneity gives the atomic ones. Other indices may be assigned any good rank.

Index coordinates by finite lists of requirements and choose a realization at each coordinate. For a finite list $F$, its cone consists of all lists containing every requirement in $F$. Finite intersections of cones contain a cone and each cone is nonempty. Thus they generate a proper filter. Extend it to an ultrafilter $\mathcal{U}$ by the ultrafilter lemma in the metatheory. Explicitly, Zorn’s lemma gives a maximal proper filter from the union-of-chains property. If a set is outside a maximal proper filter, adjoining it would generate an improper filter, so some filter member is disjoint from it and its complement belongs to the filter.

Write $t_{d}$ for the value of a ground term $t$ at coordinate $d$. Identify $t, u$ if $\{d : t_{d} = u_{d}\} \in \mathcal{U}$. Reflexivity, symmetry and transitivity follow from the filter laws. Interpret operations on equivalence classes by term formation and interpret membership by $\{d : t_{d} \in u_{d}\} \in \mathcal{U}$. Finite intersection shows that equivalent representatives give the same operation values and the same membership truth. For any source formula $\theta$ with ground terms for its parameters the quotient satisfies $\theta$ exactly when the coordinates satisfying it form a set in $\mathcal{U}$. Here is the induction. Atomic formulas are the definitions. Intersection handles conjunction and the ultrafilter dichotomy handles negation. If a class witnesses an existential in the quotient, its term witnesses it on a large set of coordinates by induction. Conversely, apply the chosen Skolem operation for the existential matrix to the finitely many parameter terms. This yields a single term that realizes the witness on every coordinate where the existential formula is true. Induction then gives the existential in the quotient. Universal quantification follows by negation.

In particular, every source sentence true in the starting model holds in the quotient. This transfers each Separation instance individually, as well as the laws for the definitional pair. Every name denotes a good rank because this was arranged at every coordinate. Every imposed atomic test and order requirement holds in the quotient because its cone is large. Every quotient element has a term representative. On terms shift every integer name down one place, leaving operation symbols fixed. For any two terms, list the finitely many distinct names in their joint support in increasing order. Their equality and membership are atomic tests on this tuple, and the downward-shifted tuple has the same atomic truth. The shift is therefore well-defined on classes and preserves membership. The opposite shift induces its inverse.

**Lemma 2.3 (Moved rank).** There is a model $\mathcal{M}$ of the source construction with a membership automorphism $j$ and a good rank $D$ such that $j(D) \in_{\mathcal{M}} D$. The rank $D$ is transitive and closed under unordered pairing, union, power set, and subsets represented in $\mathcal{M}$ of any of its elements. It contains an inductive set.

**Proof.** Take $\mathcal{M}$ to be the term quotient, $j$ the downward shift, and $D = [c_{0}]$. Then $j(D)=[c_{-1}] \in_{\mathcal{M}} [c_{0}]$. The good-rank assertion and Lemma 2.1 give the transitivity and closure properties proved above.

## 3 Ambient membership and Holmes’s endomorphism

Write $L = j(D)$. The universe of $\mathcal{B}$ consists of the $\mathcal{M}$-elements of $D$. An element $A$ of that universe is a $\mathcal{B}$-set if $A \subseteq_{\mathcal{M}} L$. Put

$$
x\in_{\mathcal B}A\iff A\text{ is a }\mathcal B\text{-set and } j(x)\in_{\mathcal M}A.
$$

Any internal subset of $L$ lies in $D$, because $L \in_{\mathcal{M}} D$ and $D$ is closed under power set and transitive. The automorphism identifies the elements of $D$ bijectively with those of $L$. It follows that sets with the same ambient members are equal, and urelements have no members.

**Stratified comprehension.** A stratification gives equal types to the two sides of equality and assigns the right side of a membership atom one more type than the left. Distinct bound occurrences may be renamed, or their types may be assigned by lexical scope. For a variable of type $t$, replace a value $x$ by the source coordinate $j^{-t}(x)$. A quantifier over the ambient carrier is then bounded by $j^{-t}(D)$. In a membership atom with types $t, t + 1$, the source membership between these coordinates agrees with $j(x) \in_{\mathcal{M}} y$, since applying $j^{t+1}$ to both coordinates gives $j(x)$, $y$. The sethood of the right-hand variable is a membership test in the corresponding shifted copy of $\mathcal{P}_{\mathcal{M}}(L)$. The same test handles standalone sethood atoms. Equality and connectives transfer, and the quantifier clause follows from bijectivity of each shift. The resulting source formula has set parameters and bounded quantifiers, so Separation in the shifted copy of $D$ gives its extension. Undo the shift to get a subset $a$ of $D$, then use $j(a)$ as the ambient set.

**Representation.** For every source set $a \subseteq_{\mathcal{M}} D$ and every $x \in_{\mathcal{M}} D$,

$$
x\in_{\mathcal B}j(a)\iff x\in_{\mathcal M}a.\tag{2}
$$

Indeed $j(a) \subseteq_{\mathcal{M}} L$, and $j$ preserves membership. An unordered ambient pair of $x, y$ is therefore $j(\{x, y\}_{\mathcal{M}})$. Applying this twice, the actual Kuratowski ordered pair is

$$
\langle x,y\rangle_{\mathcal B}=j^2(\langle x,y\rangle_{\mathcal M}).\tag{3}
$$

For a source relation $r$ whose coordinates lie in $D$, its actual ambient graph is $j^{3}(r)$. For an ordered pair this follows by applying the membership rule to (3) and cancelling three applications of $j$. There are no extra members: any ambient member $p$ of $j^{3}(r)$ has $j^{-2}(p) \in_{\mathcal{M}} r$, and the latter is a source pair. The inverse operation on ambient graphs is $j^{-3}$.

**The endomorphism and recovered membership.** The source relation

$$
r_S=\{\langle u,y\rangle_{\mathcal M}\in D\times L:u=\{y\}_{\mathcal M}\}
$$

exists by Separation. The graph $j^{3}(r_{S})$ represents a function $S$ with $S(\{x\}_{\mathcal{B}}) = j(x)$ for every $x \in_{\mathcal{M}} D$. Its domain is the set of ambient singletons, and its codomain is the set of all ambient sets, equivalently the ambient power set of the universal set. The function is injective. Its entire graph is supplied by the representation calculation. For every ambient set $A$,

$$
S(\{A\}_{\mathcal B})=\{S(\{x\}_{\mathcal B}):x\in_{\mathcal B}A\}_{\mathcal B}.
$$

In fact, $y \in_{\mathcal{B}} j(A)$ iff $y \in_{\mathcal{M}} A$. Since $A \subseteq_{\mathcal{M}} L$, such a $y$ is $j(x)$ for some ambient member $x$ of $A$. This is Holmes’s original Endomorphism axiom [1, §4]. Using the same $S$, define $x E y$ to mean $x \in_{\mathcal{B}} S(\{y\}_{\mathcal{B}})$. By (2), $E$ is exactly the source membership restricted to $D$. Its graph is an ambient set: separate the membership pairs from the source $D \times D$ and apply $j^{3}$.

**Ambient Infinity and Choice.** In an inductive source set inside $D$, the successor $x \cup \{x\}$ is injective and omits the empty set. Injectivity follows because equal successors for distinct $x, y$ would force both $x \in_{\mathcal{M}} y$ and $y \in_{\mathcal{M}} x$, contrary to Foundation. Its graph represents an ambient injection omitting a point, the version of Infinity used here. For Choice, let $F$ be an ambient set of pairwise disjoint nonempty ambient sets. Its family of members is represented in $\mathcal{M}$ by $j^{-1}(F)$, and each member $A$ is a source subset of $L$. The source extensions of these members are pairwise disjoint and nonempty. A source well-order of their union gives a transversal by taking each least element and applying Separation. The transversal is itself a subset of $L$, so its ambient members give exactly one point of each ambient member of $F$. This is the disjoint-family choice-set form of ambient Choice.

## 4 The category and its universal properties

Define $\mathcal{H}$ to have as objects the ambient sets in the range of $S$. An arrow from $A$ to $B$ is a set of ambient Kuratowski pairs with domain exactly $A$ and one value in $B$ for each input. Equality of arrows is equality of their entire graph codes. Consider also the category whose objects are the source elements of $D$ and whose arrows are actual source function graphs. A graph between two such objects lies in $D$: the product lies in $D$, and the graph is a represented subset of the product. For this bound, let $W = a \cup b$. A Kuratowski pair of an element of $a$ and an element of $b$ is a subset of $\mathcal{P}(W)$ and hence an element of $\mathcal{P}(\mathcal{P}(W))$. This bounding set is in the rank. Separation gives the product as a subset of it, and rank closure puts the product in the rank. The maps

$$
a\longmapsto j(a),\qquad f\longmapsto j^3(f)
$$

give a bijection on objects and on every hom-set. For surjectivity on arrows, decode an arbitrary ambient graph by $j^{-3}$. Its clean pair entries decode to source pairs by (3); their bounds, totality and uniqueness follow from (2). In particular this bijection covers every arrow needed in a universal property.

The identity graph has pairs $\langle x, x\rangle$. The composite has pairs $\langle x, z\rangle$ for which there is an intermediate $y$ with the two required edges. These formulas separate clean graphs from the relevant source products. The bijection preserves these edge laws and graph equality. Both identity laws follow from the unique diagonal edge, and associativity follows because each parenthesization has an edge from $x$ to $w$ exactly when there are $y, z$ with the three successive edges. All these graphs are clean, so equality of edge predicates gives equality of graph codes. The bijection is therefore an isomorphism of the two categories. To transport any cone or competing factorization, decode its arrows, use the source existence or uniqueness result, and encode back. This is why the source proofs below establish the universal properties for the full ambient arrow collection.

**Theorem 4.1.** The category $\mathcal{H}$ is a nondegenerate well-pointed elementary topos with a natural numbers object. Every epimorphism splits. These are the ETCS properties in the formulation used here [2].

**Proof.** All constructions in this proof use represented sets and graphs in the source rank.

**Finite limits and initial object.** The empty graph is the unique map out of $0=\varnothing$ into any object, including the empty object. For $1=\{\varnothing\}$ the graph with all pairs $\langle x,\varnothing\rangle$ is the unique map into 1. If $a, b$ are objects, their pair product has projections $\pi _{a}(\langle x, y\rangle ) = x$ and $\pi _{b}(\langle x, y\rangle ) = y$. For $f : c \to a$ and $g : c \to b$, the graph with entries $\langle z,\langle x,y\rangle\rangle$satisfying $(z, x) \in f$ and $(z, y) \in g$ is separated from $c \times (a \times b)$. It is total and single-valued; the two projection equations force every entry, which proves uniqueness. The equalizer of $f, g : a \to b$ is

$$
e=\{x\in a:\exists y\in b\,(\langle x,y\rangle\in f\land\langle x,y\rangle\in g)\}.
$$

Its arrow into $a$ is the inclusion. If $h : c \to a$ satisfies $fh = gh$, each value of $h$ belongs to $e$, so the same graph with codomain $e$ gives its factorization. Inclusion forces the values and hence the graph of any factorization. Terminal object, binary products and equalizers supply finite limits. In particular a pullback is the equalizer inside the product of the two composites to the common codomain.

**Exponentials.** Separate from $\mathcal{P}_{\mathcal{M}}(a \times b)$ the graphs with domain exactly $a$, values in $b$, and unique output at each input. Call the result $b^{a}$. The evaluation graph is separated from $(b^{a}\times a)\times b$ by the condition

$$
\operatorname{ev}(q,x)=y\iff\langle x,y\rangle\in q.
$$

Given $f : c \times a \to b$, separate for each $z \in c$ the graph $q_{z}$ from $a \times b$ by the condition $\langle x, y\rangle \in q_{z}$ iff $\langle\langle z,x\rangle,y\rangle\in f$. Each $q_{z}$ is a member of $b^{a}$. To form the transpose, separate from $c \times b^{a}$ the pairs $\langle z, q\rangle$ for which $q$ satisfies this condition on all $x, y$. This constructs a graph directly from a bounded set of potential pairs. At every pair $(z, x)$ its evaluation gives $f(z, x)$, so $\operatorname{ev}\circ(\widehat{f}\times 1_a)=f$. Conversely, that equation forces a proposed value at $z$ to agree with $q_{z}$ on every edge, hence to equal $q_{z}$ by graph extensionality. This argument includes empty products and empty function domains. For arbitrary choices of product cones, the comparison maps with the pair products are inverse because their composites have the same two projections as the identities. Transport along these maps gives the same existence and uniqueness for every test cone.

**Classifier and points.** An element of $a$ gives a constant map $1\to a$, and every map from 1 arises this way. Two parallel maps agreeing after every such point have the same values. There is no map $1\to0$, so the category is nondegenerate. If a mono $m : a \to b$ sends $x$ and $x'$ to the same value, its composites with the corresponding points agree, and cancellation gives $x = x'$. Conversely, injectivity gives left cancellation pointwise.

Use $\Omega=\{0,1\}$, where $0=\varnothing$ and $1=\{\varnothing\}$ denote the false and true values, and use the point $\top$ selecting the true value. Form $I = \{y \in b : \exists x \in a (m(x) = y)\}$ by Separation. The characteristic map $\chi:b\to\Omega$ is represented by its graph in $b\times\Omega$, with value true on $I$ and false on its complement. For a cone with $h : c \to b$ satisfying $\chi h = \top !_{c}$, every $h(z)$ belongs to $I$. The graph

$$
\{\langle z,x\rangle\in c\times a:m(x)=h(z)\}
$$

is therefore total and single-valued by injectivity of $m$. It gives the unique lift through $a$, and the other triangle commutes by terminality. Thus the truth square is a pullback. For any other characteristic map with this property, commutativity makes every point of $I$ true. If a point of $b$ is true, the pullback applied to that point provides a preimage under $m$, so the point belongs to $I$. The two maps to $\Omega$ then agree pointwise.

**Natural numbers.** Start with an in-rank inductive set and its successor graph, which is injective and misses zero. Intersect its represented subsets containing zero and closed under successor. The intersection belongs to the rank, and the restricted successor and zero satisfy induction over represented subsets. Given a point $b$ of $a$ and an endomorphism $f$ of $a$, separate from $N \times a$ the least relation containing $(0,b)$ and closed under $(n,x)\mapsto(s(n),f(x))$. This is the intersection of the represented closed subrelations of $N \times a$. Let $R$ be the least closed relation, and let $R'$ consist of the starting pair together with all one-step successors of elements of $R$. Closure of $R$ gives $R'\subseteq R$, and taking a successor of any member of $R'$ produces a one-step successor of a member of $R$. Thus $R'$ is closed and $R \subseteq R'$. At zero the starting pair is the only possible entry, since zero is omitted by successor. If $n$ has exactly one value $x$, then $(s(n),f(x))$ is an entry by closure. Any entry at $s(n)$ comes from a previous entry, and injectivity identifies its first coordinate as $n$. Its second coordinate must therefore be $x$. Separate from $N$ the numbers admitting exactly one $R$-value. This subset contains zero and is successor-closed by the preceding argument, hence equals $N$. The resulting graph $g$ satisfies $g(0) = b$ and $g(s(n)) = f(g(n))$ by closure and uniqueness of values. Any competing recursion graph contains the starting pair and is closed, so it contains $R$; since $R$ is already total, functionality of the competing graph gives equality. The zero point corresponds to the arrow from the terminal object.

**Choice.** A surjection is epic by equality of values on all preimages. If a map misses a codomain element, its singleton’s characteristic map and the constant false map agree after precomposition but differ at the omitted element. Thus epis are exactly surjections. Well-order the source of an epi in $\mathcal{M}$. Each fiber is a represented nonempty subset. Separating the pairs that pick the least element in the fiber produces an actual graph of a section. The rank bound is again the product bound.

## 5 The ambient size of the category and the target theory

The universal set $V$, the object set $O$, and the set $S_{\mathrm{all}}$ of all ambient sets have source codes

$$
V=j(D),\qquad O=j^2(D),\qquad S_{\mathrm{all}}=j(\mathcal P_{\mathcal M}(L)).
$$

Equation (2) verifies the three extensions. For $O$, its members are exactly the elements of $L$, which are precisely the images $j(a)$ of the elements of $D$. Since $L \in_{\mathcal{M}} D, O = j(L)$ is an object, and $O \in_{\mathcal{B}} O$. Likewise $\mathcal{P}_{\mathcal{M}}(L) \in_{\mathcal{M}} D$ implies that $S_{\mathrm{all}}$ is an object and belongs to $O$. If an ambient set is a subset of an object $j(a)$, its inverse image under $j$ is a source subset of $a$, hence belongs to $D$. Thus every ambient subset of an object is an object. Every ambient set of ambient sets is covered by this assertion applied to $S_{\mathrm{all}}$. Every ambient singleton is an object by closure under source pairing.

The universal set $V$ is outside the objects: if $j(D) = j(a)$ with $a \in_{\mathcal{M}} D$, injectivity gives $D \in_{\mathcal{M}} D$, contrary to Foundation. Every ambient element is in its own singleton, and all singletons belong to $O$. Therefore the ambient union of $O$ is $V$; extensionality rules out any object with this same union extension. This closure failure concerns ambient union. In recovered membership, empty set, unordered pairing, union, power set, product and the set of all function graphs are available within the rank by the closure and separation arguments above.

The theory $T_{\mathrm{H}}$ uses equality, ambient membership and sethood. It asserts weak extensionality, membership only in sets, the stratified comprehension schema with parameters, Dedekind Infinity and the choice-set axiom described above. One existential sentence supplies a singleton collection, an Endomorphism graph, the exact recovered membership graph, and the codes $O$, $S_{\mathrm{all}}$, $V$. For this same Endomorphism witness it asserts the range-category properties in Theorem 4.1, the stated large-set properties and the six reconstructed operations. All operations and universal properties are expressed relationally using the definitions given here. In particular, an equality of composites can be expressed by equality of their edge predicates, since both composites are clean graphs determined by those edges. In the classifier pullback the leg into the terminal object is unique, so the existence and uniqueness of the lift is expressed using its composite with the mono. All paired expressions expand to their actual Kuratowski membership definitions. The interpretation binds a common endomorphism witness; it does not require a parameter-free recovery theorem.

**Completion of Theorem 1.1.** The Henkin model starts from the absence of a derivation of contradiction from the source axioms. Lemma 2.3 and the construction above produce a model of every target axiom. If a formal derivation of falsity from $T_{\mathrm{H}}$ existed, soundness applied to this model would make falsity true. This gives the stated syntactic implication.

## 6 Formalization and verification

The Lean development [4] proves `relative_consistency_ZC_LR` for the explicit first-order axiom family. It also compares that family with a reference formulated by semantic clauses on arbitrary nonempty membership and sethood structures. The comparison is bidirectional, including outside the class of Boffa models. The separate reference theory consists of the closed first-order sentences valid in all structures satisfying those clauses. The two theories have the same derivations. In the direction from reference sentences to candidate derivability, if a closed reference sentence were underivable, adjoining its negation would preserve candidate consistency. Completeness would then give a countermodel, contradicting validity. This yields the separate endpoint `relative_consistency_ZC_LR_reference`. The frozen prose leaves a choice of presentations for Infinity and Choice and does not enumerate the finite operations; the formal reading is the one stated in this paper.

The supplied artifact records a clean Lean 4.36.0 build, a fresh Lean kernel replay, and Nanoda checking 7,630 declarations with zero typechecking errors. The project-wide audit covers 5,278 declarations. The only logical axiom dependencies reported are `propext`, `Classical.choice`, and `Quot.sound`. Mathlib uses the following revision.

`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

The verification script and logs accompany the artifact. These checks apply to the formalization; the exposition here presents its mathematical argument.

## Declaration of AI assistance

OpenAI ChatGPT and Codex assisted with the development and repair of the Lean formalization, execution and interpretation of verification tools, and drafting and editing of this manuscript. The author is responsible for the mathematical claims, interpretation of the formal statements, and final manuscript.

## References

[1] M. Randall Holmes, *The usual model construction for NFU preserves information*, Notre Dame Journal of Formal Logic 53 (2012), no. 4, 571–580. doi:10.1215/00294527-1722764. Corrected author version, 10 June 2020.

[2] F. William Lawvere, *An elementary theory of the category of sets*, Proceedings of the National Academy of Sciences of the United States of America 52 (1964), no. 6, 1506–1511. doi:10.1073/pnas.52.6.1506.

[3] Ronald B. Jensen, *On the consistency of a slight (?) modification of Quine’s New Foundations*, Synthese 19 (1969), 250–263.

[4] Zuhair Al-Johar, *Holmes Topos: ZC + LR Reference Equivalence*, Lean 4 companion artifact, 2026. The archive includes the frozen target, source and target syntax, verification scripts, and independent replay logs.

[^affiliation]: University of Baghdad.
