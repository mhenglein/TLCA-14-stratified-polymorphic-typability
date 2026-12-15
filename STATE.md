# Research state

15 December 2026 · [Current paper](output/pdf/local.pdf) · [LaTeX](paper/local.tex) · [Question](research/problem.md) · [Lean proof](formal/FrontierResearch/ContactLocalExact.lean#L46) · [Review](reviews/local.md) · [Reproduce](docs/reproduction.md)

## Publication

[All 40 articles](README.md#papers) have editable LaTeX sources and matching PDFs. [Standalone ZIP](output/tlca14-latex.zip) · [Build](docs/reproduction.md#paper) · [Checks](notes/publication.md) · [Publication standard](AGENTS.md#publication-standard-for-every-current-and-future-paper)

## Complexity at fixed order

[A041](research/approaches/A041.md) · [Paper](output/pdf/copies.pdf) · [LaTeX](paper/copies.tex) · [Lean](formal/FrontierResearch/CopiesThree.lean#L66) · [Review](reviews/copies.md) · [Reproduce](docs/reproduction.md#complexity-at-fixed-order)

For each fixed n ≥ 2, membership under the displayed rule is [NP-complete](research/claims/C144.md), even for closed terms. A [choice of scope](research/claims/C142.md) costs three levels. A shared identity can change the number of result arrows already at two. [C143](research/claims/C143.md) characterizes all terms of the latter construction by independent hitting sets. Hardness persists for [short computations or a single receiver](research/claims/C145.md). For all three graph translations with at least one vertex, [the least order](research/claims/C147.md) is n if three colours suffice and n+1 otherwise. [C146](research/claims/C146.md) unconditionally excludes polynomial-size monotone circuits that propagate conflicts from presence bits.

Lean checks the reductions, sizes, promises and circuit transformation. The complexity arguments are on paper. The [NP upper bound](research/claims/C007.md) uses the earlier certificate. The reductions [do not](notes/copies-dependencies.md). [Q002](research/questions/Q002.md) stays open. Tests that use the full syntax may do more than propagate present conflicts.

## Application paths

[A040](research/approaches/A040.md) · [Paper](output/pdf/scopepath.pdf) · [LaTeX](paper/scopepath.tex) · [Lean](formal/README.md#application-paths) · [Review](reviews/scopepath.md) · [Verification](docs/reproduction.md#application-paths) · [#273](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273)

For every n ≥ 2, the universally safe single-use paths are exactly `F*` and `F*A`, read from the root without crossing a lambda. [C139](research/claims/C139.md) handles the function side. [C140](research/claims/C140.md) transfers an arbitrary test to each other path. [C141](research/claims/C141.md) gives the classification, including closed pairs and arbitrary outer contexts. This settles path shape alone. [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) remains open for direct tests using the rest of the term.

## Sharing both sides

[A039](research/approaches/A039.md) · [Paper](output/pdf/crossing.pdf) · [LaTeX](paper/crossing.tex) · [Lean](formal/README.md#sharing-both-sides) · [Review](reviews/crossing.md) · [Checks](docs/reproduction.md#sharing-both-sides) · [Issue #272](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/272)

For n ≥ 2 a common choice can cross [one application edge](research/claims/C134.md). With a long projection on each side [the two endpoint sets suffice](research/claims/C135.md). Across arbitrary bodies [the scope rule](research/claims/C136.md) preserves the outer binder when needed. [Two argument edges](research/claims/C137.md) already refute unrestricted movement. [Finite paths](research/claims/C138.md) compose with the earlier graph test.

[Q002](research/questions/Q002.md) stays open. No rule here guarantees a decisive path for every input. The [dependency check](notes/crossing-dependencies.md) distinguishes this partial result from the complete machine criterion.

## Sharing an input

[A038](research/approaches/A038.md) · [Paper](output/pdf/overlay.pdf) · [LaTeX](paper/overlay.tex) · [Lean](formal/README.md#sharing-an-input) · [Review](reviews/overlay.md) · [Checks](docs/reproduction.md#sharing-an-input) · [Issue #271](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/271)

At n ≥ 2 a first projection of arity k+1 ≥ n can force two open terms to give [one common result](research/claims/C130.md). This requirement passes through lambdas. [Flattening a tree](research/claims/C131.md) works even for arbitrary supplied terms. For calls through slots known to have a fixed input, [split the paths](research/claims/C132.md) and apply the existing signed walk or local binding test under its stated hypotheses.

[The unrestricted split fails](research/claims/C133.md). For one fixed closed normal receiver, each of two calls succeeds with the same result. Requiring one input type for both still carries arbitrary typability at the same n. [Q002](research/questions/Q002.md) remains open. The missing step is a direct way to keep the input and output choices linked across uses of an arbitrary function.

## Inlining a shared projection

[A037](research/approaches/A037.md) · [Paper](output/pdf/inline.pdf) · [LaTeX](paper/inline.tex) · [Lean](formal/README.md#inlining-a-shared-projection) · [Review](reviews/inline.md) · [Checks](docs/reproduction.md#inlining-a-shared-projection)

At 1≤s<n, [count immediate arguments](research/claims/C127.md) at each occurrence of a shared first projection. With at least max(1,s−1) at each use, [inline the first input](research/claims/C128.md) and keep later ones in place. This preserves membership in every context. [Both boundary families](research/claims/C129.md) require the strict order bound. The case of two missing inputs and [arbitrary suppliers](research/questions/Q002.md) remain open.

## Local bindings

[A036](research/approaches/A036.md) · [Proof](notes/joint-supply-test.md) · [Examples](notes/joint-supply-examples.md) · [Lean](formal/README.md#local-bindings) · [Review](reviews/joint-supply.md) · [Evidence](results/joint-supply-check.json) · [Issue #270](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/270)

For every n ≥ 2 keep the outer first projections of arities at least n. The [two closures](research/claims/C120.md) decide lists with local values and two classes of shared functions. All first arguments can remain in their own scopes. The common head rule reads one suffix for them. For unrelated heads a single path on the parameter consuming n−1 inputs [restricts change](research/claims/C121.md) to the first max(0,n−3) domains. That many unused abstractions on each first argument suffice. [C122](research/claims/C122.md) proves equivalence with typability and the full machine.

[C123](research/claims/C123.md) isolates a joint arity conflict even when all length equations hold. [C124](research/claims/C124.md) refutes weakening either guard on the common input rule by one. [C125](research/claims/C125.md) treats a short path with arbitrary side terms. For the two calls on δ^j X and δ^j Z of a shared λx.x Y … Y with j applications, retaining X Y as another entry, [C126](research/claims/C126.md) gives the exact answer for every j ≥ 0. The program passes if and only if j+2 ≤ n or X and Z have equal arity.

[Q002](research/questions/Q002.md) remains open for arbitrary suppliers. Can the next varying domain be represented separately at each call while preserving its dependencies on the result?

## Different projection arities

[Paper](output/pdf/mixed.pdf) · [LaTeX](paper/mixed.tex) · [Proof map](formal/README.md#different-projection-arities) · [Review](reviews/mixed.md) · [Receipt](results/mixed-check.json) · [Replay](results/mixed-formal.txt) · [Release #264](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/264)

[A035](research/approaches/A035.md) covers every list built from slots, unused abstraction and applications, with a separate first projection of arity at least n at each slot. [C114](research/claims/C114.md) shows why length alone can fail. [C115](research/claims/C115.md) fixes the domain at a delayed projection. [C116](research/claims/C116.md) propagates each arity and whether its input is long. [C117](research/claims/C117.md) realizes those comparisons.

At every n≥2, [two finite closures](research/claims/C118.md) on the original positions decide these lists. The first propagates arities and generates equations. The second enforces agreement only at required positions. [C119](research/claims/C119.md) gives a family in which every equation holds and agreement fails. [Article](output/pdf/mixed.pdf) · [Lean](formal/FrontierResearch/MixedCloseExact.lean#L55)

[Q002](research/questions/Q002.md) remains open. Can the test decide lists with smaller arities too? The triple already constrains a short supplier. The new local binding rules above retain the lower bound on outer arities.

## All lists of first projections

[Paper](output/pdf/positions.pdf) · [LaTeX](paper/positions.tex) · [Proof map](formal/README.md#forced-positions) · [Review](reviews/positions.md) · [Receipt](results/positions-check.json) · [Replay](results/positions-formal.txt) · [Release #253](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/253)

[A034](research/approaches/A034.md) answers the missing comparison question for all lists built from slots, application and unused abstraction with the same first projection of arity s at every slot. Mark position zero at the slots. Move requirements along comparisons of the original occurrences, returning across a use from offset n−1. A mark at zero of an operator activates the comparison of its input with position s. [C109](research/claims/C109.md) reads these comparisons from a typing. [C110](research/claims/C110.md) gives the converse by placing a new quantifier after each arrow.

The [bounded closure](research/claims/C111.md) needs no guesses. At n>s every list passes. Otherwise [balance of signed closed walks](research/claims/C112.md) gives an exact answer, even when [the operator is computed](research/claims/C113.md). [Article](output/pdf/positions.pdf) · [Lean](formal/FrontierResearch/TailCloseExact.lean#L35)

[A035](research/approaches/A035.md) adds a second comparison for different arities at least n.

## Short and long calls

[Paper](output/pdf/calls.pdf) · [LaTeX](paper/calls.tex) · [Proof map](formal/README.md#short-and-long-calls) · [Review](reviews/calls.md) · [Receipt](results/calls-check.json) · [Replay](results/calls-formal.txt) · [Release #243](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/243)

[A033](research/approaches/A033.md) gives [one construction](research/claims/C103.md) for two exact tests on lists of shared first projections of arity s. For each n≥2, count waiting arguments before supplying the projections. If every occurrence gets [fewer than n](research/claims/C104.md), check only the first inputs for n≤s. At n>s every list passes. [At exactly n inputs](research/claims/C105.md) the test can fail for any s≥n.

For longer calls [look for two uses of a shared slot](research/claims/C106.md) that determine each late skipped input. Add the resulting calls to the graph. This handles [arbitrarily many arguments](research/claims/C107.md), even for s=2. With a missing pair [either outcome is possible](research/claims/C108.md). [Article](output/pdf/calls.pdf) · [Proof](formal/FrontierResearch/LateCallExact.lean#L40)

[C112](research/claims/C112.md) removes both restrictions on these lists.

## Redirecting the last input

[Paper](output/pdf/overlap.pdf) · [LaTeX](paper/overlap.tex) · [Proof map](formal/README.md#redirecting-the-last-input) · [Review](reviews/overlap.md) · [Receipt](results/overlap-check.json) · [Replay](results/overlap-formal.txt) · [Release #237](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/237)

[A032](research/approaches/A032.md) proves a [substitution rule](research/claims/C098.md) for delayed arguments. It permits [independent reductions, copying and transfer](research/claims/C099.md) with possibly open suppliers. A [lower bound](research/claims/C100.md) on pending arguments shows that the earlier graph can [balance in five cases](research/claims/C102.md) even though only one passes below or at the arity.

[Redirecting the last input](research/claims/C101.md) gives an exact answer for a list beginning with r y and r (δ^k x). When n≤k+1 check y A and x W together for each call y A U₁ … Uₖ₋₁ W. The two endpoints must be nested first calls with unused lambdas allowed. The middle arguments can be arbitrary delayed slots. Above k+1 all such lists pass. [Article](output/pdf/overlap.pdf) · [Proof](formal/FrontierResearch/LastInputExact.lean#L36)

[A033](research/approaches/A033.md) extends the test to other positions, including calls beyond the arity of the projection.

## Counting skipped arguments

[Paper](output/pdf/span.pdf) · [LaTeX](paper/span.tex) · [Proof map](formal/README.md#counting-skipped-arguments) · [Review](reviews/span.md) · [Receipt](results/span-check.json) · [Replay](results/span-formal.txt) · [Release #229](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/229)

[A031](research/approaches/A031.md) counts pending arguments before substitution. With all slots supplied by a first projection of arity s, a first call on a tree with e pending arguments [has weight s+e](research/claims/C092.md). This gives an [exact test](research/claims/C093.md) for nested first calls and arbitrary delays, with a larger class subject to a condition on skips. At n≥2 it accepts exactly above s or when every closed walk weighs zero.

A [copy across reducts](research/claims/C094.md) exposes [a missed loop](research/claims/C095.md). Selectively [supplying one occurrence](research/claims/C096.md) can in turn expose [a conflict missed by every literal copy](research/claims/C097.md). [Q002](research/questions/Q002.md) remains open. [C102](research/claims/C102.md) now refutes sufficiency of the last graph.

## Communication across a closed argument

[Paper](output/pdf/cut.pdf) · [LaTeX](paper/cut.tex) · [Proof map](formal/README.md#communication-across-a-closed-argument) · [Review](reviews/cut.md) · [Receipt](results/cut-check.json) · [Replay](results/cut-formal.txt) · [Release #223](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/223)

[A030](research/approaches/A030.md) compares [two independent tables](research/claims/C086.md) in one redex. At each n≥2, [membership tests equality](research/claims/C087.md) of two lists of binding choices. Every immediate beta or selective copying step passes at one.

With [private storage](research/claims/C088.md) on both sides, some equal word requires [many messages](research/claims/C089.md) across the cuts. If the first table instead [starts fresh](research/claims/C090.md) at every visit, w possible requests and w replies permit at most w(w+1) bits. For even w [two constructions](research/claims/C091.md) compare w²/2 bits. The bounds concern the specified models. The walk and time consequences are proved on paper.

[Q002](research/questions/Q002.md) remains open. Can we decide compatibility by comparing two positions directly and changing the term? A test must keep information that even one selective copy may destroy. It must also handle nested calls on arbitrary arguments.

## Ordinary schemes acting anywhere

[Paper](output/pdf/shell.pdf) · [LaTeX](paper/shell.tex) · [Proof map](formal/README.md#ordinary-schemes-at-any-root) · [Review](reviews/shell.md) · [Receipt](results/shell-check.json) · [Replay](results/shell-formal.txt) · [Release #213](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/213)

[A029](research/approaches/A029.md) now allows arbitrary roots. At each n≥2, [no finite set of unconditional ordinary rewrite schemes](research/claims/C085.md) added to beta can recognize members by strong normalization. Even the restriction to [closed terms](research/claims/C084.md) fails. An exact test would have to leave [two open families](research/claims/C082.md) unchanged and include [one of six literal patterns](research/claims/C083.md) for every pair of depths.

## Strong normalization on untyped terms

[Paper](output/pdf/rules.pdf) · [LaTeX](paper/rules.tex) · [Proof map](formal/README.md#strong-normalization) · [Review](reviews/rules.md) · [Receipt](results/rules-check.json) · [Replay](results/rules-formal.txt) · [Release #207](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/207)

[A028](research/approaches/A028.md) rules out a proposed test at every positive order. Add any finite list of ordinary application schemes to strong beta. Even allowing simultaneous substitution at selected occurrences, [strong normalization cannot characterize membership](research/claims/C081.md). A [closed redex](research/claims/C079.md) fails although all its direct substitutions pass. [Following the contractum](research/claims/C080.md) handles ordinary schemes that can act repeatedly inside the term.

The [closed-input extension](research/claims/C084.md) also applies at order one. The earlier distance bound permits arbitrarily long strings of unused parameters.

## One receiver for simultaneous use

[Paper](output/pdf/fixed.pdf) · [LaTeX](paper/fixed.tex) · [Proof map](formal/README.md#one-fixed-receiver) · [Review](reviews/fixed.md) · [Receipt](results/fixed-check.json) · [Replay](results/fixed-formal.txt) · [Release #201](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/201)

[A027](research/approaches/A027.md) fixes H* = λr.r P L (r P K) before seeing the order or the inputs. Here P returns the first of three arguments, L the first of two and K the second of two. [Every nonempty list](research/claims/C076.md) can be transferred to this receiver. The [smallest failing lists](research/claims/C077.md) have unbounded size even at this one term. [One closed normal argument](research/claims/C078.md) already carries every instance.

[Q002](research/questions/Q002.md) remains open. For one closed normal input V, decide H* V directly by operations on the binding links. Both directions on this class would cover every term at every n≥2. The joint typing predicate cannot serve as the test.

## Simultaneous calls

[Paper](output/pdf/together.pdf) · [LaTeX](paper/together.tex) · [Proof map](formal/README.md#simultaneous-calls) · [Review](reviews/together.md) · [Receipt](results/together-check.json) · [Replay](results/together-formal.txt) · [Release #196](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/196)

[A026](research/approaches/A026.md) compares [two independently reduced inputs](research/claims/C071.md) and [all the calls in a block](research/claims/C072.md). The latter test counts forward and backward steps on a closed walk through the original bindings. It is exact on [the graph program](research/claims/C073.md) and [a single redex](research/claims/C074.md). At every order n≥1, even all selections of up to b calls can miss a failure on b+1 calls. [No fixed b works](research/claims/C075.md). After the only first step these counterexamples pass even at zero.

[Q002](research/questions/Q002.md) and [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) remain open. What operation checks a whole family of uses under the same binder when neither the receiver nor the supplied arguments have a prescribed form? Test it on arbitrary open terms and prove both directions.

## Following first arguments under self-application

[Paper](output/pdf/chain.pdf) · [LaTeX](paper/chain.tex) · [Proof map](formal/README.md#following-successive-first-arguments) · [Review](reviews/chain.md) · [Receipt](results/chain-check.json) · [Replay](results/chain-formal.txt) · [Release #188](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/188)

[A025](research/approaches/A025.md) shows that self-application fixes [successive input types](research/claims/C068.md) in a reduced proof. This lets us exchange two first arguments inside the operand and [charge a final projection](research/claims/C069.md) encountered while following calls. On [a family of nested calls](research/claims/C070.md) the count gives both directions even though the first reduct passes at zero. [C067](research/claims/C067.md) separately determines when any earlier path width can compensate for losing the final argument. At order k+2 even unbounded width fails for that set of moves.

[Q002](research/questions/Q002.md) stays open. Which direct operation can test compatibility of all first arguments, including calls under distinct intervening binders, for an arbitrary receiver? Require necessity and sufficiency for open and closed inputs.

## When a call returns to the original binder

[Paper](output/pdf/guard.pdf) · [LaTeX](paper/guard.tex) · [Proof map](formal/README.md#following-a-binding-through-reduction) · [Review](reviews/guard.md) · [Receipt](results/guard-check.json) · [Replay](results/guard-formal.txt) · [Release #182](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/182)

[A024](research/approaches/A024.md) proves that an [extra lambda](research/claims/C063.md) saves a trailing erasure. For r ≥ 1 copied inputs, k trailing erasures and a supply with m leading lambdas the [exact universal conditions](research/claims/C064.md) at n ≥ 2 are k ≥ n−2 and m ≥ r+n−1. An [observed call](research/claims/C065.md) can justify a stronger bound for a particular term.

[Following a returned binding](research/claims/C066.md) catches D Pₙ at order n and classifies a family of projections at every order from two up. It stays silent on D D. [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) remains open. Find a direct criterion for D S when S S passes but the return test is silent, then account for other receivers and simultaneous uses. Require both implications for all open and closed terms.

## How many arguments must move together?

[Paper](output/pdf/prefix.pdf) · [LaTeX](paper/prefix.tex) · [Proof map](formal/README.md#copying-several-arguments) · [Review](reviews/prefix.md) · [Receipt](results/prefix-check.json) · [Replay](results/prefix-formal.txt) · [Release #173](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/173)

[A023](research/approaches/A023.md) proves a [sharp rule](research/claims/C059.md) for copying a prefix of one call into another before substitution. Both calls may start with [arbitrarily many identical inputs](research/claims/C060.md), each used once by the shared function. At every n ≥ 2 [each extra input](research/claims/C061.md) strictly increases the set of terms from which these moves can expose the loop. Even with no bound [some failures remain invisible](research/claims/C062.md). For D S a failing top exit is possible exactly when S S fails.

[Q002](research/questions/Q002.md) and [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) remain open. Find a direct test before an exit that distinguishes D S from S S for arbitrary S, including when S S passes. Then handle other receivers.

## Moving an unused parameter to its calls

[Paper](output/pdf/padding.pdf) · [LaTeX](paper/padding.tex) · [Proof map](formal/README.md#moving-an-unused-parameter-to-its-calls) · [Review](reviews/padding.md) · [Receipt](results/padding-check.json) · [Replay](results/padding-formal.txt)

[A022](research/approaches/A022.md) proves a [reversible change](research/claims/C056.md) at every n ≥ 2 when a shared function ignores its first parameter and every use of the function is a call. [A fixed supplier](research/claims/C057.md) now hides any term where redirection, exchange and erasure can do only what one simultaneous erasure could do. The new operation exposes that term. A joint alarm could still read the entire syntax. [C058](research/claims/C058.md) shows why a bounded number of links cannot always justify it. It remains to decide compatibility directly for functions using their input. [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) stays open. [Integration and release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/162)

## Moving an argument between calls

[Paper](output/pdf/redirect.pdf) · [LaTeX](paper/redirect.tex) · [Proof map](formal/README.md#moving-an-argument-between-calls) · [Review](reviews/redirect.md) · [Receipt](results/redirect-check.json) · [Replay](results/redirect-formal.txt)

[A021](research/approaches/A021.md) gives a [sharp transfer rule](research/claims/C052.md) for any supplied function with at least n leading lambdas. For a [supplier that calls its input](research/claims/C053.md) this exposes any instance of the original problem even though the unique first reduct passes at one. The [prototype and its proof scope](notes/computed.md) remain credited. [#157](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/157) records integration and release.

Two restrictions still lose information. [C054](research/claims/C054.md) allows all binding links when choosing moves, then counts separate tests needed to detect a failure. [C055](research/claims/C055.md) allows the whole intervention graph, but hides one index behind a finite answer and gives only membership answers on exit. Neither result rules out joint comparisons with exact links and access to residual syntax. [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) remains open.

## Reversing four steps

[Paper](output/pdf/square.pdf) · [LaTeX](paper/square.tex) · [Theorem](formal/FrontierResearch/SquareExact.lean#L47) · [Review](reviews/square.md) · [Clean receipt](results/square-check.json) · [Replay](results/square-formal.txt)

[A020](research/approaches/A020.md) constructs a single closed normal form V from any M. For every n ≥ 2, V V has the same answer as M. Sharing V through D requires n ≥ 3 as well. These two tests only need to consider normal forms in which each of the first two parameters is called once at a fixed position. The proof uses [four reversible steps](research/claims/C050.md). The unresolved task is to decide the entire [class with those use paths](research/claims/C051.md) by direct operations. [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) · [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/150)

## A limit for queries on the entire binding graph

[Paper](output/pdf/unary.pdf) · [LaTeX](paper/unary.tex) · [Theorem](formal/FrontierResearch/MonadicLimit.lean#L67) · [Review](reviews/unary.md) · [Clean receipt](results/unary-check.json) · [Replay](results/unary-formal.txt)

[A019](research/approaches/A019.md) proves that at every n ≥ 2 a fixed list of unary monadic queries cannot classify the terms. Each question may inspect all binding edges and quantify over sets in the entire state. Give the answers at every node through all strong reductions in every context. Even that misses a distinction forced by [C048](research/claims/C048.md). With two output positions [C049](research/claims/C049.md) shows how to recover the entire term. The decision from those links without the auxiliary machine is still open in [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111). [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/144)

## A single redex carries the full problem

[Paper](output/pdf/short.pdf) · [LaTeX](paper/short.tex) · [Theorem](formal/FrontierResearch/HiddenExact.lean#L42) · [Review](reviews/short.md) · [Proof receipt](results/short-check.json) · [Fresh replay](results/short-formal.txt)

[A018](research/approaches/A018.md) hides any term in a closed term with a single redex. At any chosen n ≥ 2 this preserves the answer at n. Every maximal reduction ends at I after n+3 or n+4 steps. After the first step everything works at one. [C047](research/claims/C047.md) gives the exact cutoff for the same construction at other orders. A decision on the [short computations](formal/FrontierResearch/HiddenExact.lean#L31) would suffice for [all terms](formal/FrontierResearch/HiddenExact.lean#L49). We still lack a direct test for the initial sharing. [Integration and release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/138)

## What can a first argument tell us?

[Paper](output/pdf/descent.pdf) · [LaTeX](paper/descent.tex) · [Bound](formal/FrontierResearch/FirstDescent.lean#L130) · [Exact test](formal/FrontierResearch/FirstExact.lean#L95) · [Review](reviews/descent.md) · [Proof receipt](results/descent-check.json) · [Fresh replay](results/descent-formal.txt)

[A017](research/approaches/A017.md) follows the actual parameter of a duplicated argument into successive lambdas. [C045](research/claims/C045.md) applies in arbitrary reducts. A separate obstruction settles the swapped term λf.λx.x f. It works alone at two, yet it can never share the input to D with the identity. [C046](research/claims/C046.md) gives the exact selector threshold for two independently chosen nested iterates at every order. This uses no fixed identity but still restricts the entries.

[Issue 111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) remains open for a direct operational characterization on all terms. The two costs miss a sharing failure even when both are zero. [Integration and release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/134)

## Which closed normal terms can share with the identity?

[Normal partners](output/pdf/partners.pdf) · [LaTeX](paper/partners.tex) · [Order two](formal/FrontierResearch/HeadBalance.lean#L91) · [Order three](formal/FrontierResearch/ThirdExact.lean#L31) · [Review](reviews/partners.md) · [Receipt](results/partners-check.json) · [Fresh replay](results/partners-formal.txt)

[A016](research/approaches/A016.md) fixes the receiver to self-application and the first entry to I. [C043](research/claims/C043.md) proves that only I can occupy the other position at two once there is a trailing argument. [C044](research/claims/C044.md) shows that for two or more trailing arguments the list at three adds exactly the Church numerals, including zero. No size bound applies.

[Q002](research/questions/Q002.md) remains open. At order four two short extreme paths may leave arbitrarily large internal branches. Can a direct test handle those branches? An arbitrary pair also removes the fixed identity used here. [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/127)

## How many arguments return to the same binder?

[Revised paper](output/pdf/columns.pdf) · [LaTeX](paper/columns.tex) · [Lean](formal/FrontierResearch/TailColumns.lean#L47) · [Reader checks](reviews/tails.md) · [Clean check](results/tails-check.json) · [Replay](results/tails-formal.txt)

[A015](research/approaches/A015.md) removes the size restriction in the two-row test. [C041](research/claims/C041.md) isolates the only extra positive case and proves that a surplus of binders over supplied arguments can prevent sharing at every order. [C042](research/claims/C042.md) computes the sharp order when each fresh argument is passed back once in order. These are direct tests on two families. [Q002](research/questions/Q002.md) remains open. [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/121) · [Order-two follow-up](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/124)

## Two shared calls with full binding links

[First paper](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/69cdfa50422cfb4274854c2398d440c8d0fdb36d/output/pdf/columns.pdf) · [LaTeX](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/69cdfa50422cfb4274854c2398d440c8d0fdb36d/paper/columns.tex) · [Lean](formal/FrontierResearch/ColumnExact.lean#L110) · [Independent checks](reviews/columns.md) · [Proof receipt](results/columns-check.json) · [Kernel replay](results/columns-formal.txt)

[A014](research/approaches/A014.md) gives a direct answer for two fully supplied calls sharing a selector. [C039](research/claims/C039.md) compares two normal answers before applying one to the other. The formula is exact at each n ≥ 2 under the stated restriction on entries and length. [C040](research/claims/C040.md) rules out every fixed finite list of separate failure tests, even allowing full links and mixing columns. It gives a matching upper bound for each width.

[Issue 111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) stays open for arbitrary terms. Tests that compare full information from the two sides jointly are outside this lower bound. The immediate target is a direct condition for two arbitrary closed normal entries. [Proof work and release record](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/116)

## What ordinary reduction can determine

[Companion paper](output/pdf/binding.pdf) · [LaTeX](paper/binding.tex) · [The two Lean theorems](formal/FrontierResearch/BindingLimit.lean#L94) · [Proof checks](notes/binding.md) · [Independent readings](reviews/binding.md) · [Archive checks](notes/archive.md)

Fix n ≥ 2. Even after watching every step in every surrounding program, a rule that merges two possible variable indices can miss the answer. This holds for [the observations in C037](research/claims/C037.md), which reveal all binder counts, all repeated uses and exact whole normal forms. A linear number of [additional exact queries](research/claims/C038.md) is sometimes necessary in this model.

[Q002](research/questions/Q002.md) permits full binding information. The observation result limits a different class of tests.

## Terminating local decision

[The operational test](research/claims/C034.md) decides every finite open or closed term at every positive order under the displayed rule. Every term launches. Rejection is equivalent to a finite tree closing every response. The default [checker](formal/LocalCheck.lean) gives a reason. It removes identities and uses proved positive and negative tests before falling back to the local machine.

[The eight stages](research/approaches/A012.md) cover loss trees, incremental layers, shortcuts, compression, the local decision, cost, standalone replay and publication. [The original verification](results/local-check.json) includes [1,272 audits and fresh replay](results/local-formal.txt). The [standalone build](results/local-standalone.txt) omits colouring, prior deadline drivers and the old games. [Measurements](experiments/records/E002.md) separate a full result from an interrupted search.

The test reads uncalled bindings. The earlier [negative result](research/claims/C018.md) limits what some ordinary reduction observations can tell us. The next question is whether fixed-order membership has shorter certificates or a better worst-case upper bound, especially at two. There is no matching time lower bound or priority claim. See [source limits](sources/README.md).

[Integration record](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/83) · [Publication record](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/98). Future paper edits must follow the [LaTeX publication plan](research/PLAN.md#local-decisions-and-publication).

## Historical checkpoints

13 December 2026 · [Question](research/problem.md) · [Early rejection](output/pdf/early.pdf) · [Stopping proof](output/pdf/cutoff.pdf) · [Operational paper](output/pdf/contact.pdf) · [Earlier game](output/pdf/game.pdf) · [Projection law](output/pdf/sharing.pdf) · [Context tests](output/pdf/observation.pdf) · [Self-application](output/pdf/operations.pdf) · [Structural paper](output/pdf/walks.pdf) · [Checked snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4ff6a4c45e5e9846488d5876ca719ca0c8652d83)

## Smaller cutoff and early rejection

[A011](research/approaches/A011.md) · [Integration 77](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/77) · [Four-page paper](output/pdf/early.pdf) · [Lean](formal/FrontierResearch/ContactEarlyExact.lean#L30) · [Run and isolation](notes/early.md)

[C029](research/claims/C029.md) replaces the size-only budget by a strictly smaller bound for every input. On I I at order two the exponent falls from 90 to 7. [C030](research/claims/C030.md) detects contradictions including an erased loop. [C031](research/claims/C031.md) adds order checks and a bounded beta preview. It rejects D P₂ at two without invoking the search. The default preview can miss a negative hidden behind two reductions. The exact fallback can still take impractical time. [Independent internal readings](reviews/early.md) checked the paper and source separately. The [clean checkout](results/early-check.json) passed [1,070 exact audits and fresh kernel replay](results/early-formal.txt) across 133 modules. [C032](research/claims/C032.md) later gave a finite certificate of failure and C034 made it complete with local counters.

## The earlier stopping rule

[C028](research/claims/C028.md) proves exact acceptance and rejection. The driver tries increasing budgets up to a computable function of the order and syntax size. The [Lean proof](formal/FrontierResearch/ContactCutExact.lean#L25) applies at every budget from that threshold on. It covers every finite term at every positive order under the displayed rule. The [new driver](formal/FrontierResearch/ContactCutoff.lean#L22) always stops. The original unbounded retry loop would run forever on Ω.

[A010](research/approaches/A010.md) records the one-time compression and timing argument. The [isolation test](notes/cutoff.md) builds the theorem with no colouring files. [Seven checks](results/cutoff-run.txt) ran, and [Lean proved negative cases](formal/FrontierResearch/ContactCutControls.lean#L13) without exhaustive evaluation. A011 gives sufficient early checks for several families.

## Operational result

[C027](research/claims/C027.md) gives an exact executable experiment on the term for every n ≥ 1 under the [displayed rule](research/problem.md). Run pending jobs first, then select the first active message. A branch must reach silence with safety checked throughout. The experiment succeeds at some finite budget iff the original term is typable. The proof covers open inputs with no closure or normalization hypothesis.

- [C024](research/claims/C024.md) reads a typing from even a loose successful trace and constructs replies from a reduced derivation. Every [successful prefix](formal/FrontierResearch/ContactWalkPrefix.lean#L45) is safe on any run ending in safe silence.
- [C025](research/claims/C025.md) fixes the response except at a backward replay with a silent source. [C026](research/claims/C026.md) gives one policy and one finite deadline per accepted input against arbitrary interruption. The policy permits lookahead. [The executable](formal/FrontierResearch/ContactWalk.lean#L18) avoids it.
- [A009](research/approaches/A009.md) records the repairs, [independent reviews](reviews/contact.md), [direct trace](results/contact-run.txt) and [isolated build](notes/walk.md). The operations can see inactive bindings. The exact theorem says nothing about an interpretation using ordinary beta steps alone.

## Earlier results

- [A008](research/approaches/A008.md) separates arbitrary board play from program execution. [C023](research/claims/C023.md) excludes an erased loop without a strong normalization theorem. See the [paper](output/pdf/game.pdf), [proof](formal/FrontierResearch/BatchExact.lean#L214) and [failed shortcuts](notes/choice.md).
- [C020](research/claims/C020.md) proves the exact arity threshold at any beta redex in any context. [C021](research/claims/C021.md) applies the law throughout an arbitrary term. See the [proof and appendix](output/pdf/sharing.pdf) and [review](reviews/relay.md).
- [C019](research/claims/C019.md) rules out testing all four applications independently in the two-input example. It gives a positive [arity law](formal/FrontierResearch/Joint.lean#L112) for arbitrary open inputs. A common type is an intermediate proof device only.
- [C018](research/claims/C018.md) excludes tests invariant under the specified contextual observations. All possible step addresses, all parameter positions at contraction, all constructor shapes without variable names and exact globally normal results can coincide for closed terms on opposite sides of any n ≥ 2. See the [paper](output/pdf/observation.pdf) and [review](reviews/observation.md).
- [C016](research/claims/C016.md) gives a sharp exchange law for projections. [C017](research/claims/C017.md) shows that independent tests of the inputs miss an unbounded joint cost. See the [review](reviews/exchange.md). A009 inspects unexecuted binding links.
- [C008](research/claims/C008.md) proves composition laws and excludes tests that see only addresses and terminal terms.
- [C009](research/claims/C009.md) reads the least order from two lambda counts when D A stops after two root steps. It also settles this use of every normal abstraction at order two.
- [C013](research/claims/C013.md) gives an obstruction for arbitrary k-argument calls returned under k lambdas. For eta expansions it gives the exact order and reduction length, including all maximal paths.
- [C014](research/claims/C014.md) proves that every strong reduct preserves membership and that a direct one-use step is reversible in every context.
- [C015](research/claims/C015.md) shows why an arbitrary single use can still cost unboundedly many orders. See the [one-use theorem](output/pdf/single.pdf) and [independent review](reviews/contractions.md).

## Structural milestone

[C007](research/claims/C007.md) characterizes all terms by finite colouring and four forbidden walks. The colours retain traces of quantifier actions. [C010](research/claims/C010.md) adds a total verified Lean checker, [C011](research/claims/C011.md) tightens both bounds and [C012](research/claims/C012.md) removes free-name distinctions for positive orders. The order-two nine-list argument remains an ordinary proof. No efficiency claim about the reference implementation follows.

[Earlier checkout](results/cutoff-check.json) · [1,021 exact audits and fresh replay of 122 modules](results/cutoff-formal.txt) · [Cutoff review](reviews/cutoff.md) · [Operational review](reviews/operations.md) · [Checker review](reviews/checker.md)

## How the work changed

- [C001](research/claims/C001.md) refutes the printed order-one converse with an ordinary redex. [C003](research/claims/C003.md) settles the two low orders under the displayed rules. [Source limits](sources/README.md) apply to comparison with the 1994 journal article.
- [C002](research/claims/C002.md) and [C004](research/claims/C004.md) reduce inference to diagrams and forced identifications. [C005](research/claims/C005.md) gives unbounded finite tables. The earlier assessment that these answered the substantive question was too strong. See the [original objection](reviews/paper.md) and [table review](reviews/tables.md).
- [C006](research/claims/C006.md) resolves [Q001](research/questions/Q001.md). Sharing an m-argument first projection in any nontrivial application tree costs exactly m+1. [C007 checks this family](formal/FrontierResearch/Controls.lean#L43) independently of any finite search for examples.
- [A006](research/approaches/A006.md) removes both the unbounded tables and the freedom to propose an auxiliary graph. The test still uses deterministic finite sites at term positions.

## Scope and ownership

The source comparison is limited to available evidence. We claim neither priority nor community endorsement. C018 concerns one specified observation model. It does not exclude an operational characterization using more information.

[Issue 77](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/77) tracks the smaller bound and early rejections. [Issue 71](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/71) tracks the cutoff integration. [Issue 13](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/13) tracks the operational work. [Integration 64](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/64) records the scoped handbacks and verification. See [issue 10](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/10), [review 11](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/11) and [experiment 12](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/12) for commit pins, integration and file releases. The [index](research/INDEX.md) is generated from the registry.
