# Route and outcome

13 December 2026 · Codex TLCA-14-ports · A002 · base 30a5cbc6b0ee68ce672f782926f2d6313d47bb22

The [initial outline](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/e594fcf89b15c7a3968db3608d294d8a2e5b8181/research/PLAN.md) preceded implementation. The [problem](problem.md) is fixed.

1. A001 tested the printed converse on I I. It failed. Use the displayed definition and the [source audit](../sources/README.md).
2. A002 replaced types by path marks and ports. [C002](claims/C002.md) proves extraction and reconstruction. Untouched branches do not supply hidden labels. Repeated holes share a single port.
3. [C003](claims/C003.md) checks the orders below two independently by erasure and expansion. The first separation above one uses D I.
4. [C004](claims/C004.md) removes any need to guess the partition. Child identifications forced by equal parents suffice. Conflict, cycle, escape and successful merge controls distinguish the graph conditions.
5. A003 failed to recover the least order from a normal form alone. [Q001](questions/Q001.md) is an optional further question. A003 supplied no general search bound.
6. [A004](approaches/A004.md) evaluates the untouched term in a fixed table family. [C005](claims/C005.md) is an exact representation.
7. [A005](approaches/A005.md) reopens the substantive question. Look for order obstructions directly in how terms pass, duplicate and return their inputs.

See the [table paper](../output/pdf/tables.pdf), [path note](../output/pdf/paths.pdf), [review](../reviews/tables.md) and [verification instructions](../docs/reproduction.md).

## After the table review

[C006](claims/C006.md) resolves Q001 and computes the threshold on arbitrary binary application trees sharing one projection. This is a restricted result. The next investigation asked whether the general question admits a finite alphabet on term nodes and a fixed set of forbidden walks. See [issue 10](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/10).

## Finite colouring result

[A006](approaches/A006.md) records the pre-implementation route, tests, intermediate claims and the replacement of the quotient-based endpoint after review. [C007](claims/C007.md) proves necessity and sufficiency for all terms. [E001](../experiments/records/E001.md) checks the worked examples with a separate program. See the [new paper](../output/pdf/walks.pdf), [critical review](../reviews/walks.md) and [fresh proof receipt](../results/walks-check.json). A description by reduction alone would be a different result.

## Operational work

[A007](approaches/A007.md) tests which observations can explain sharing. [C008](claims/C008.md) rules out addresses and final forms alone. [C009](claims/C009.md) reads the exact order on a two-step family and settles order two for sharing any normal abstraction by D. The next target is a reconstruction principle for arbitrary shared calls. The [checker project](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/18) separately addresses the gap between a logical structural test and executable verification.

[C010](claims/C010.md) proves the Boolean decision correct. [C011](claims/C011.md) and [C012](claims/C012.md) reduce the alphabet and free slots. [C013](claims/C013.md) extends the operational results to arbitrarily long eta expansions and gives a necessary bound for general returned calls. It leaves open the inverse construction for shared arguments.

[C014](claims/C014.md) proves preservation for arbitrary strong reduction and reversal at direct single uses, with any surrounding context. [C015](claims/C015.md) falsifies unrestricted one-use reversal. It is necessary to account for uses below other abstractions even when the step under investigation duplicates nothing.

[C016](claims/C016.md) adds exchange to beta reduction and proves exactly when the stated projection rule is valid. [C017](claims/C017.md) falsifies the proposed test of two inputs in isolation. [C018](claims/C018.md) excludes any test invariant under the specified observations in all surrounding terms. The next target is a sufficiency argument for an enriched dynamics that can exercise a binding link even when ordinary reduction never uses it.

[C019](claims/C019.md) tests the proposed repair of allowing every mixed application in the two slots of D. All four can work at zero. The original choice can still cost m+1. The proof gives a positive arity law. A further all-term criterion must explain why the same choice is required before the two uses separate.

[C020](claims/C020.md) transports the original membership through a substitution using one projection. It also proves a sharp alternative above that arity. [C021](claims/C021.md) turns every term into a beta-convertible one in which all existing redexes take exactly Pₙ, preserving and reflecting membership in every context. This reduces the operational target to evaluating that image. A proof for that image would suffice without a further general inverse for an arbitrary argument.

## Interruption and uniformity

[A008](approaches/A008.md) studies copying from an initially unannotated program, with an observer allowed to interrupt at any step. [C022](claims/C022.md) proves an exact equivalence and [C023](claims/C023.md) excludes an ignored loop. [Review](../reviews/game.md) retains the objection that two private moves directly reflect the quantifier rules. [The next test](../notes/choice.md) must retain joint use and see latent bindings without replaying those moves. Neither the colouring theorem nor the game is counted as settling that stronger target.

## From interruption to a fixed experiment

[A009](approaches/A009.md) fixes the number of private keys at each order and reserves a receiver before splitting any job. [C024](claims/C024.md) proves that one success implies robust service. [C025](claims/C025.md) proves that only a backwards replay at an idle source can need a choice. [C026](claims/C026.md) removes the nested budgets and gives a single history-free policy for all schedules.

A reader objected to defining a policy by the continuations that win. [C027](claims/C027.md) removes this dependence. At a given step budget, execute one schedule and try the finite replies. The term belongs precisely when some budget succeeds. See the [paper](../output/pdf/contact.pdf), [isolated execution](../notes/walk.md), [disagreement record](../reviews/contact.md) and [receipt](../results/contact-check.json). [A010](approaches/A010.md) asks when a negative search is conclusive.

## Stopping without colouring

[C028](claims/C028.md) bounds the charge at the one point where no jobs remain and no replay has started. [The proof](../formal/FrontierResearch/ContactCutExact.lean) gives an exact answer at every budget above the threshold, including the threshold itself. The [finite scan](../formal/FrontierResearch/ContactCutoff.lean) can stop on an earlier success.

## A smaller stopping rule and early rejection

[A011](approaches/A011.md) proves a [strictly smaller threshold](claims/C029.md) from the exact job counts and the endpoints of each transmission. [Truth clashes](claims/C030.md) apply at all orders. [The new driver](claims/C031.md) also checks order-dependent sharing and the first reduct. It retains the original input for a complete search when the preview is inconclusive. At this stage no general criterion for closing the remaining branches was available.

## Local decisions and publication

The eight steps in [A012](approaches/A012.md) under [#83](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/83) lead to [C034](claims/C034.md). Count distinct addresses after launch. Decrease counters on child replays to guarantee termination. Check every answer to certify a loss. The [bounds](claims/C035.md) and [default checker](claims/C036.md) are separate consequences. Keep the colouring theorem as independent history.

For [#98](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/98) and every future paper update, publish editable LaTeX and a matching PDF on public main. Include all local inputs, a reproducible build command and direct README links to each source and PDF. Build from clean source, inspect the render and verify files and links on GitHub before closing publication. Label unfinished results and Lean coverage explicitly.

## Information in ordinary reduction

[A013](approaches/A013.md) tests whether more detailed contextual computations can replace the machine of [C034](claims/C034.md). [C037](claims/C037.md) identifies the exact boundary for pointwise index labels. [C038](claims/C038.md) proves that adding a bounded number of exact binding queries cannot repair even one ambiguity. Preserve the [main paper](../output/pdf/local.pdf) and [companion](../output/pdf/binding.pdf) as separate results. See [archive verification](../notes/archive.md).

The remaining question is whether an operation on full binding links, simpler than the contact machine, yields an exact classifier. Any proposed rule should explain both forced sharing and the failure of the converse in [C017](claims/C017.md). No general impossibility claim follows.

## Direct use of binding links

[A014](approaches/A014.md) starts from [Q002](questions/Q002.md). For a fully applied selector, run both calls separately and compare the results. [C039](claims/C039.md) proves when this works on two fixed choices of entry. [C040](claims/C040.md) measures how many separate failure tests the same examples require. Neither result closes Q002. Keep the [working paper](../output/pdf/columns.pdf), [editable source](../paper/columns.tex) and their verification together. The next case is two arbitrary closed normal entries. Check agreement as well as disagreement before proposing a general rule.

## The two result paths

[A015](approaches/A015.md) checks what happens when the selected answers have unequal forms. The [unrestricted row sizes](claims/C041.md) and [matching arguments](claims/C042.md) use the same common-input calculation. Keep the order bound distinct from the obstruction that holds at every order. The next test fixed one input to the identity and permitted any closed normal second input at order two. See [#124](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/124). Continue to test closed pairs and shared contexts before moving to a general rule.

## Arbitrary closed normal second inputs

[A016](approaches/A016.md) uses both extreme paths of one domain. At two [C043](claims/C043.md) leaves only the identity. At three [C044](claims/C044.md) adds exactly the Church numerals. See the [paper](../output/pdf/partners.pdf), [source](../paper/partners.tex) and [proof review](../reviews/partners.md). At four the interior branches are no longer determined by these paths. Check whether they can be handled by a direct operation on terms. Retain the general target of [Q002](questions/Q002.md), including pairs without a fixed identity and arbitrary receivers.

## Following the first argument

[A017](approaches/A017.md) charges two units for entering a lambda supplied to the distinguished variable. [C045](claims/C045.md) settles the swapped input at every order. [C046](claims/C046.md) matches the bound for two nested iterates. The count cannot distinguish the identity from the swapped term, so the next direct test must compare requirements on the same input. Preserve both directions for arbitrary open terms in [Q002](questions/Q002.md). The [paper](../output/pdf/descent.pdf) and [review](../reviews/descent.md) separate the unrestricted obstruction from the restricted converse.

## One closed redex

[A018](approaches/A018.md) reduces the full question, even for open inputs, to a single closed redex whose computations have a fixed answer and two possible lengths. [C047](claims/C047.md) shows why a test of the contractum alone for membership cannot work. Seek a direct comparison of what the original body requires of the argument before the two calls separate. The [paper](../output/pdf/short.pdf) and [review](../reviews/short.md) keep this reduction separate from a decision on those redexes.

## Questions about all binding edges

[A019](approaches/A019.md) first forces [every sequence of links](claims/C048.md) to remain distinct. A bound on closed regions then rules out [fixed lists of unary answers](claims/C049.md) from the specified logic on every reachable state, even with arbitrary contexts. This leaves joint operations on full binding information open. A positive next step must do more than recover the syntax. Test it against [C047](claims/C047.md). [Paper](../output/pdf/unary.pdf) · [Review](../reviews/unary.md)

## Identical normal operands

[A020](approaches/A020.md) asks how far [C009](claims/C009.md) at two extends. [C050](claims/C050.md) gives a reversible sequence of four steps even with free variables in common. [C051](claims/C051.md) takes arbitrary open and closed terms to V V for a single closed normal form V at all n ≥ 2. For D V this works from three up. Even the two outer use paths are fixed. Test whether the second input can use its argument and still allow reversal. [Paper](../output/pdf/square.pdf) · [Review](../reviews/square.md)

## Moving an argument between calls

[A021](approaches/A021.md) tests whether changing the call before contracting the root recovers sharing. [C052](claims/C052.md) proves the first argument can move with a sharp guard. [C053](claims/C053.md) uses a function that applies its input. [C054](claims/C054.md) shows when unlimited moves have exactly the power of one erasure for sound rejection. [C055](claims/C055.md) keeps all paths, including their joins, and identifies one link a decision still has to distinguish. [Paper](../output/pdf/redirect.pdf) · [Review](../reviews/redirect.md)

Use the full index and compare what the two calls actually return. Seek a reversible operation that retains their shared binding when the returned terms themselves contain applications. Test the row obstruction and the fixed paths of [C051](claims/C051.md) before inferring any general criterion.

## Moving an unused parameter to its calls

[A022](approaches/A022.md) proves that [distribution](claims/C056.md) is reversible from order two and fails at one. [C057](claims/C057.md) puts the entire decision inside the family where the old interventions reduce to one erasure for detection. The new rule exposes any input hidden this way. [Paper](../output/pdf/padding.pdf) · [Review](../reviews/padding.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/162)

[C058](claims/C058.md) forces unboundedly many links for one certificate in this test, even with the same supplier throughout. Find a joint test that reads arbitrarily many binding links and proves both directions for a shared function using its first argument. A first check is to handle different argument types in several calls while keeping the remaining result shared.

## Arbitrarily many inputs

[A023](approaches/A023.md) proves [sharp preservation](claims/C059.md), [literal recovery](claims/C060.md), a [strict hierarchy](claims/C061.md) and an [obstruction without a width bound](claims/C062.md). A path from D S can leave a failure after a top exit exactly when S S fails. [Paper](../output/pdf/prefix.pdf) · [Review](../reviews/prefix.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/173)

Find a direct test before an exit that distinguishes D S from S S for arbitrary S, including when S S passes. Then handle other receivers. Require both directions. Test D Pₙ, D D and the open inputs of [C060](claims/C060.md). A path ending at a known obstruction is a sufficient rejection, with no general converse yet.

## Returning to the same binding

[A024](approaches/A024.md) uses the last available arrow [to preserve copying](claims/C063.md), separates the [two necessary conditions](claims/C064.md), and allows [longer copies](claims/C065.md) when called arguments expose extra lambdas. [C066](claims/C066.md) gives a direct test for a return to the same binder and proves it exact for shared projections with a variable number of identities. [Paper](../output/pdf/guard.pdf) · [Review](../reviews/guard.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/182)

Find a direct criterion for D S when S S passes but the return test is silent, then account for other receivers and simultaneous uses. Require both implications for all open and closed terms. Check whether direct observations handle obligations that concern the argument rather than the result. Keep the [separate path investigation](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/177) distinct from these claims.

## Following the first input

[A025](approaches/A025.md) combines two independent routes. [C067](claims/C067.md) settles the all-width comparison left open in A024. [C068](claims/C068.md) starts from the first position at which an opening can change a domain. Propagate the constraint down the shared type, check [the last projection](claims/C069.md), then construct [matching instances](claims/C070.md). The [proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2f13b8d83ec92333599133d1a8de6d158e81d7db) includes counterexamples to dropping the receiver premise and to the older tests at a single redex. Which direct operation can test compatibility of all first arguments, including calls under distinct intervening binders, for an arbitrary receiver? Require necessity and sufficiency for open and closed inputs.

## Simultaneous calls

[A026](approaches/A026.md) compares [two descents](claims/C071.md), follows [all the edges of a block](claims/C072.md) and proves the converse for [a graph of calls](claims/C073.md) and [one redex](claims/C074.md). [C075](claims/C075.md) rules out a bound on how many entries one must test together. [Article](../output/pdf/together.pdf) · [Review](../reviews/together.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/196)

What operation checks a whole family of uses under the same binder when neither the receiver nor the supplied arguments have a prescribed form? Test it on arbitrary open terms and prove both directions. Separate any restriction to small subfamilies from a method that can follow an unbounded number of links. Compare the receiver that grows with a cycle against a receiver fixed before the graph is chosen.

## One receiver for every order

[A027](approaches/A027.md) answers the fixed-receiver question. Use one projection to recover the same domain below four, and select either part of a pair at four and above. A [nonempty list](claims/C076.md) transfers entry by entry. This gives both the [unbounded family](claims/C077.md) and the [single-input reduction](claims/C078.md). The empty-list converse fails when the original receiver lacks an arrow type.

For one closed normal input V, decide H* V directly by operations on the binding links. Both directions on this class would cover every term at every n≥2. The joint typing predicate cannot serve as the test.

## Strong normalization on untyped terms

[A028](approaches/A028.md) first tested a [single redex](claims/C079.md) whose every direct substitution passes. Ordinary schemes could still rewrite its body. The [two inductions](claims/C080.md) cover all those steps. This [rules out](claims/C081.md) exact strong normalization tests with a bounded family of ordinary application schemes, even together with selective substitution. The broader [Q002](questions/Q002.md) remains open.

## Allowing arbitrary roots

[A029](approaches/A029.md) uses [C082](claims/C082.md) to force two families to have no step. [C083](claims/C083.md) requires one of six literal patterns for each pair of depths. [C084](claims/C084.md) closes both ends of a step. [C085](claims/C085.md) therefore excludes all finite lists of ordinary schemes even when every term must remain closed.

Can a direct operation use a matched body that refers to its own parameter? It must handle both independent and shared uses at arbitrary depth. Test conditional or higher-order steps, and distinguish them from the unconditional schemes excluded here.

## Comparing two regions

[A030](approaches/A030.md) makes two closed tables use [the same row](claims/C086.md) at one receiver, giving [equality of two words](claims/C087.md). One substitution step already loses the comparison. With private storage, [mixing local histories](claims/C088.md) and [counting over many cuts](claims/C089.md) bound communication on some equal input. With a fresh visit to one region each time, [a finite record](claims/C090.md) rules out fixed finite control. [Two comparisons](claims/C091.md) explain the exponent. Full access to separated binding links does not imply an efficient way to compare them.

[Q002](questions/Q002.md) remains open. Can we decide compatibility by comparing two positions directly and changing the term? A test must keep information that even one selective copy may destroy. It must also handle nested calls on arbitrary arguments.

## Counting skipped arguments

[A031](approaches/A031.md) supplies the first projection of arity s at every slot. A first call carries [weight s plus the pending count of its input](claims/C092.md). For nested first calls and unused lambdas, [signed walks decide membership](claims/C093.md) at every n≥2. Across different body reducts, [copying first inputs](claims/C094.md) can expose [a loop missed by the original graph](claims/C095.md). [Supplying selected occurrences](claims/C096.md) can reveal [a loop missed by all literal copies](claims/C097.md).

[Q002](questions/Q002.md) remains open. [C102](claims/C102.md) refutes sufficiency after arbitrary interleavings of selective supply, reduction and copying.

## Redirecting the last input

[A032](approaches/A032.md) proves a [substitution rule](claims/C098.md) for delayed arguments. It permits [independent reductions, copying and transfer](claims/C099.md) with possibly open suppliers. A [lower bound](claims/C100.md) on pending arguments shows that the earlier graph can [balance in five cases](claims/C102.md) even though only one passes below or at the arity.

[Redirecting the last input](claims/C101.md) gives an exact answer for a list beginning with r y and r (δ^k x). When n≤k+1 check y A and x W together for each call y A U₁ … Uₖ₋₁ W. The two endpoints must be nested first calls with unused lambdas allowed. The middle arguments can be arbitrary delayed slots. Above k+1 all such lists pass. [Article](../output/pdf/overlap.pdf) · [Proof](../formal/FrontierResearch/LastInputExact.lean#L36)

## Short and long calls

[A033](approaches/A033.md) gives [one construction](claims/C103.md) for two exact tests on lists of shared first projections of arity s. For each n≥2, count waiting arguments before supplying the projections. If every occurrence gets [fewer than n](claims/C104.md), check only the first inputs for n≤s. At n>s every list passes. [At exactly n inputs](claims/C105.md) the test can fail for any s≥n.

For longer calls [look for two uses of a shared slot](claims/C106.md) that determine each late skipped input. Add the resulting calls to the graph. This handles [arbitrarily many arguments](claims/C107.md), even for s=2. With a missing pair [either outcome is possible](claims/C108.md). [Article](../output/pdf/calls.pdf) · [Proof](../formal/FrontierResearch/LateCallExact.lean#L40)

## All lists of first projections

[A034](approaches/A034.md) answers the missing comparison question for all lists built from slots, application and unused abstraction with the same first projection of arity s at every slot. Mark position zero at the slots. Move requirements along comparisons of the original occurrences, returning across a use from offset n−1. A mark at zero of an operator activates the comparison of its input with position s. [C109](claims/C109.md) reads these comparisons from a typing. [C110](claims/C110.md) gives the converse by placing a new quantifier after each arrow.

The [bounded closure](claims/C111.md) needs no guesses. At n>s every list passes. Otherwise [balance of signed closed walks](claims/C112.md) gives an exact answer, even when [the operator is computed](claims/C113.md). [Article](../output/pdf/positions.pdf) · [Lean](../formal/FrontierResearch/TailCloseExact.lean#L35)

## Different projection arities

[A035](approaches/A035.md) covers every list built from slots, unused abstraction and applications, with a separate first projection of arity at least n at each slot. [C114](claims/C114.md) shows why length alone can fail. [C115](claims/C115.md) fixes the domain at a delayed projection. [C116](claims/C116.md) propagates each arity and whether its input is long. [C117](claims/C117.md) realizes those comparisons.

At every n≥2, [two finite closures](claims/C118.md) on the original positions decide these lists. The first propagates arities and generates equations. The second enforces agreement only at required positions. [C119](claims/C119.md) gives a family in which every equation holds and agreement fails. [Article](../output/pdf/mixed.pdf) · [Lean](../formal/FrontierResearch/MixedCloseExact.lean#L55)

[Q002](questions/Q002.md) remains open. Can the test decide lists with smaller arities too? The triple already constrains a short supplier. Explain when a short operator may vary across uses, then address arbitrary suppliers and used inner binders.

## Inlining a shared projection

[A037](approaches/A037.md) uses a [count on binding links](claims/C127.md) to decide when the proposed rewrite applies. [C128](claims/C128.md) reconstructs one shared selector under arbitrary intervening binders. [C129](claims/C129.md) retains two examples showing why the order restriction matters. The [paper](../paper/inline.tex), [PDF](../output/pdf/inline.pdf), archive and replay accompany the proof.

Two missing arguments would leave a possible generalization between lambda introductions. Determine whether those constraints can be recovered together. Keep [C125](claims/C125.md) and [the general problem](questions/Q002.md) separate.

## Publication standard

For [#129](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/129) and future updates, use the [journal article standard](../AGENTS.md#publication-standard-for-every-current-and-future-paper) throughout. Preserve earlier results and review history at their exact revisions. Distribute a [complete source package](../output/tlca14-latex.zip) alongside all PDFs. Verify the extracted package against the published copies and read back the default branch. See the [publication record](../notes/publication.md).

## Passing a common demand through the graph

15 December 2026 · [A038](approaches/A038.md) · [#271](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/271) · [Paper](../output/pdf/overlay.pdf)

[Realize a meet](claims/C130.md) at fixed trimmed interfaces, [flatten trees](claims/C131.md), then [split paths](claims/C132.md) only through slots whose first input cannot vary. The graph endpoint uses [C073](claims/C073.md) or [C122](claims/C122.md). Preparation includes [C125](claims/C125.md) and [C128](claims/C128.md). [C133](claims/C133.md) refutes the unrestricted application step and reaches the stopping condition of this attack. [Q002](questions/Q002.md) remains open.

## Sharing both sides

15 December 2026 · [A039](approaches/A039.md) · [#272](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/272)

Repair the one-edge split using a common projection. Vary both endpoint sets and the binder location, then check [rewiring](claims/C135.md), [erasure](claims/C136.md) and [two consecutive edges](claims/C137.md). This bounded attempt stops at the two-edge counterexample. [C138](claims/C138.md) requires a supplied finite path. [Q002](questions/Q002.md) retains the general question.

## Application paths

15 December 2026 · [A040](approaches/A040.md) · [#273](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273) · [Outline](../notes/scopepath.md)

Complete the converse to [C014](claims/C014.md) on lambda-free paths. Track [freshness](claims/C139.md), build the two final-edge witnesses and add [any prefix](claims/C140.md) without crossing a lambda. The [classification](claims/C141.md) decides universal safety. Criteria depending on the actual siblings remain outside this theorem.

## Joint choices and complexity

15 December 2026 · [A041](approaches/A041.md) · [#274](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/274) · [Original outline](../notes/copies.md) · [Revised route](../notes/copies-chain.md)

Independent copies and identical uses fail in opposite directions. Study the choices that a direct test must respect. [#275](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/275) gives a [scope choice](claims/C142.md) which fails at two. [#277](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/277) realizes [independent hitting sets](claims/C143.md) with shared identities. This gives [NP-completeness](claims/C144.md) for every fixed n ≥ 2 and [two restricted hardness results](claims/C145.md). [#278](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/278) excludes polynomial-size [monotone conflict tests](claims/C146.md). [#279](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/279) fixes the syntax and [determines the least order](claims/C147.md), including the empty cases. The proofs and their scope are in the [paper](../output/pdf/copies.pdf). [Q002](questions/Q002.md) still needs a direct treatment of compatible choices for arbitrary bindings.
