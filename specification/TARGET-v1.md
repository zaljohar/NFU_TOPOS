# Holmes reconstructed topos target, version 1

This source-based specification is written in ordinary mathematical language. Its definitions use the membership language and categorical universal properties. The version is fixed by the SHA-256 manifest. The document does not serve as a Lean statement-equivalence certificate.

## Ambient theory and reconstruction

Take NFU in the language with equality, ambient membership and a sethood predicate. Require weak extensionality for sets, the absence of members of urelements, stratified comprehension with parameters, Infinity and Choice. Use actual Kuratowski pairs `{{x},{x,y}}` throughout. A relation code contains only such pairs. Functions are set relation codes with exactly one output per element of the given domain, all outputs in the indicated codomain. Stratification in the pure membership language is equality at equal types and membership from type i to type i+1. Any ordered pair syntax must expand to its membership definition.

Adjoin Holmes's Endomorphism axiom as stated in §4 of the corrected author version. There is a set-coded injection S from the set of all ambient singletons into the ambient powerset of the universal set V. For every ambient set A, S({A}) is the ambient set with members precisely S({x}) for x in A. Reconstructed membership is x E y iff x belongs to S({y}). Include an ambient set relation with exactly the pairs (x,y) satisfying x E y. If S is a parameter of the interpretation, quantify the construction with that parameter. A parameter-free interpretation additionally needs an appropriate uniqueness or invariance theorem.

## Category and large sets

The objects are the actual ambient sets in the image of S. The homs are all ambient function graphs from the source object to the target object. Equality of arrows is equality of graph codes. Identity and composition have the ordinary graph edges and no extraneous elements.

Require a terminal and an initial object, binary products and equalizers with their usual universal properties. For each A and B require an exponential with evaluation for which, for every f from C × A to B, precisely one g from C to the exponential satisfies eval composed with g × id = f. Require a truth map from the terminal object into a classifier and, for every monomorphism, a unique characteristic map making its square with truth a pullback. The terminal object is a generator and the category is nondegenerate. Require an NNO with zero from the terminal object and successor, and the unique recursion arrow for every target object with a point and endomorphism. Require a section for every categorical epimorphism. All objects, arrows and witnesses must belong to the category just defined, including quantification over its arbitrary test objects.

Require ambient set codes O and Sall whose members are exactly the objects and exactly the ambient sets, respectively. Require O to be an object and a member of itself, Sall to be an object and a member of O, and every ambient set of ambient sets and every ambient singleton to be an object. Require ambient subset saturation of the objects. Require V to be an ambient set outside the objects and the ambient union of O to equal V. Thus O witnesses failure of closure under ambient union. Reconstructed finite operations on objects are a separate assertion.

## Relative consistency

The intended ZFC endpoint is a metatheorem from syntactic consistency of ZFC to syntactic consistency of a first-order target with the ambient axioms, reconstruction and categorical and large-set assertions above. A Lean certificate needs explicit first-order syntax, the precise Infinity and Choice axioms and axiom schemas, consequence or proof calculus, the model construction with the moved rank, satisfaction theorems and a bridge to syntactic consistency. A model parameter is admissible at intermediate results. The endpoint must discharge that parameter.

For the model construction, the source equations are D = Vα, j(D) ∈ D, ambient domain D, sethood A ⊆ j(D), and x ∈B A iff A has sethood and j(x) ∈M A. Check S({x}) = j(x), pair_B = j²(pair_M), graph_B = j³(graph_M), and O = j²(D), Sall = j(P_M(j(D))), V = j(D). The witness rank for the proposed category must contain a represented infinite system and have the relevant closure properties.

Source for reconstruction and the original axiom  
https://randall-holmes.github.io/Papers/preserves4.pdf
