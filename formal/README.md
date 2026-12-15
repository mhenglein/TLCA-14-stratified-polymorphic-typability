# Lean proof map

The [displayed rule](../research/problem.md) is implemented in [Syntax](FrontierResearch/Syntax.lean#L66). The [main equivalence](FrontierResearch/ContactLocalExact.lean#L46) assumes only a positive order. Every term [launches](FrontierResearch/ContactLocalTotal.lean#L66). The [loss theorem](FrontierResearch/ContactLocalTotal.lean#L70) and [depth certificate](FrontierResearch/ContactLocalTotal.lean#L79) also need only a positive order.

## Complexity at fixed order

[Paper](../output/pdf/copies.pdf) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/a44a5f23a6d1b7c707b2044ce3ebfdb9e05536c7) · [Review](../reviews/copies.md) · [Commands](../docs/reproduction.md#complexity-at-fixed-order) · [Dependencies](../notes/copies-dependencies.md)

All names below are in `FrontierResearch.Copies`. The paper uses n ≥ 2. The chain and clause definitions take k = n−1. Both graph functions take n itself. A graph has m explicitly listed vertices numbered from 0 to m−1. Its edge list may contain repetitions or loops.

- [C142](../research/claims/C142.md). [Clause equivalence](FrontierResearch/CopiesExact.lean#L39) and [first graph](FrontierResearch/CopiesGraph.lean#L98) from order three. At two [even one isolated vertex fails](FrontierResearch/CopiesTwo.lean#L68) for this map.
- [C143](../research/claims/C143.md). The [identity lemma](FrontierResearch/CopiesJump.lean#L26) gives a common length restriction on all calls. [Read choices](FrontierResearch/CopiesChainRead.lean#L102) and [build one context](FrontierResearch/CopiesChainExact.lean#L71) prove [hitExact](FrontierResearch/CopiesChainExact.lean#L84).
- [C144](../research/claims/C144.md). [Three-colourability](FrontierResearch/CopiesThree.lean#L66) for every n ≥ 2 with [closure](FrontierResearch/CopiesChainClosed.lean#L39), [size](FrontierResearch/CopiesChainSize.lean#L63) and [both answers at two](FrontierResearch/CopiesChainChecks.lean#L14).
- [C145](../research/claims/C145.md). [Short computations](FrontierResearch/CopiesShort.lean#L46) and [fixed receiver](FrontierResearch/CopiesShort.lean#L56) with separate linear bounds.
- [C146](../research/claims/C146.md). [Clique instances](FrontierResearch/CopiesMasks.lean#L117), [closedness, size and monotonicity](FrontierResearch/CopiesMaskSize.lean#L41), [equal gate count](FrontierResearch/CopiesCircuit.lean#L103) and [a nonconstant example](FrontierResearch/CopiesMaskChecks.lean#L29).
- [C147](../research/claims/C147.md). The [group term](FrontierResearch/CopiesOrder.lean#L71), [graph term](FrontierResearch/CopiesSpectrum.lean#L8) and [two restricted terms](FrontierResearch/CopiesSpectrum.lean#L49) tested at every order without changing the syntax. [Boundary cases](FrontierResearch/CopiesSpectrumChecks.lean) include empty groups and testing the original receiver argument across order four.

The 34 modules include two definition-only files. The other 32 add 242 exact entries to the [audit](audit.json). The reductions do not depend on the certificate theorem. The NP upper bound uses [that theorem](FrontierResearch/Colouring.lean#L79) separately. Lean does not formalize the time bounds, the simulation of positive implications or the [external lower bounds](../sources/copies.md).

## Application paths

[Paper](../output/pdf/scopepath.pdf) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4490713ae64e9ea410d666d9e481234004419b5a) · [Review](../reviews/scopepath.md) · [Dependencies](../notes/scopepath-dependencies.md)

Read F for a function and A for an argument. [ScopePathWord](FrontierResearch/ScopePathWord.lean#L13) defines the path, proves substitution and one use, and lifts [C014](../research/claims/C014.md) through any surrounding context. The path itself stays within applications.

- [ScopePathTail](FrontierResearch/ScopePathTail.lean#L105) locates free atoms after s+1 arrows. [ScopePathFresh](FrontierResearch/ScopePathFresh.lean#L97) proves the needed freshness condition even when G moves.
- [ScopePathMark](FrontierResearch/ScopePathMark.lean#L56) preserves generalizations when marking the projection. [ScopePathRun](FrontierResearch/ScopePathRun.lean#L82) recovers the test. [ScopePathSupply](FrontierResearch/ScopePathSupply.lean#L44) types both kinds of receiver.
- [ScopePathPad](FrontierResearch/ScopePathPad.lean#L8) adds a chosen prefix. [ScopePathBuild](FrontierResearch/ScopePathBuild.lean#L57) proves both directions for the explicit terms. [ScopePathClass](FrontierResearch/ScopePathClass.lean#L50) gives the uniform transfer, all three exact classifications and order-two controls.

## Sharing both sides

[Article](../output/pdf/crossing.pdf) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/00c54ad9b72167fd8082034072d9eaf104b8bab3) · [Dependencies](../notes/crossing-dependencies.md) · [Review](../reviews/crossing.md)

All results concern the displayed system. At n ≥ 2, a meet at j requires j+1 ≥ n. The projection `first k` takes k+1 inputs. `Overlay.Equal` compares results at fixed trimmed interfaces and lifts to all term contexts.

- [CrossingFamily](FrontierResearch/CrossingFamily.lean) folds a nonempty finite tree. [CrossingEdge](FrontierResearch/CrossingEdge.lean#L57) treats either child and [CrossingSwitch](FrontierResearch/CrossingSwitch.lean#L11) tests C133.
- [CrossingLeaf](FrontierResearch/CrossingLeaf.lean#L68) recovers a whole open body. [CrossingScope](FrontierResearch/CrossingScope.lean#L22) keeps the common binder or substitutes locally.
- [CrossingPair](FrontierResearch/CrossingPair.lean#L73) proves both two-sided equations and endpoint invariance. [CrossingDelay](FrontierResearch/CrossingDelay.lean#L43) rules out unbounded delays at one type. [CrossingBoundary](FrontierResearch/CrossingBoundary.lean#L11) includes the two-edge obstruction, erasure and a swap.
- [CrossingGraph](FrontierResearch/CrossingGraph.lean#L42) requires a finite path and all of C132's remaining hypotheses. `Cut` and `Path` contain only source rules. No theorem produces such paths on all terms.

## Sharing an input

Use [the paper](../output/pdf/overlay.pdf) with [the scoped review](../reviews/overlay.md). At n ≥ 2, `first k` takes k+1 inputs. Environments are finite lists. `Ready` requires clean, trimmed types.

- [OverlayProfile](FrontierResearch/OverlayProfile.lean#L34) lifts equality at all trimmed interfaces to every term context. [OverlayGate](FrontierResearch/OverlayGate.lean#L74) gives the exact meet and the rule above its threshold. [OverlayLaws](FrontierResearch/OverlayLaws.lean#L53) handles lambda and one direction at application.
- [Tree.flatten](FrontierResearch/OverlayTree.lean#L96) works with arbitrary suppliers. [Paths.calls](FrontierResearch/OverlayPaths.lean#L64) and [exchange](FrontierResearch/OverlayGraph.lean#L41) split only at locked slots. The latter assumes reductions to long first projections.
- For literal projections, [graph](FrontierResearch/OverlayGraph.lean#L75) uses the existing compilation at n−2. For a common arity and slot edges, [walk](FrontierResearch/OverlayExamples.lean#L17) uses signed walks. [examplePair](FrontierResearch/OverlayExamples.lean#L43) and [delayLimit](FrontierResearch/OverlayExamples.lean#L60) check the boundaries.
- [OverlayPair](FrontierResearch/OverlayPair.lean#L67) encodes an arbitrary term with two separately successful calls. [OverlayFixed](FrontierResearch/OverlayFixed.lean#L49) uses the [earlier translation](FrontierResearch/UniversalExact.lean) and a one-entry row. Read `form`, `inputForm`, `fixed`, `fixedApart` and `controls` together. No claim about a general decision method follows.

## Inlining a shared projection

Run `(cd formal && LEAN_NUM_THREADS=1 lake build FrontierResearch.SmallCallsGuard FrontierResearch.SmallBoundaryFull)`. The new roots cover nine modules. [Paper](../output/pdf/inline.pdf) · [Review](../reviews/inline.md) · [Clean replay](../results/inline-formal.txt)

- [Argument count](FrontierResearch/SmallCallsGuard.lean#L8) · [Inductive domain](FrontierResearch/SmallCallsStep.lean#L14) · [Equivalence](FrontierResearch/SmallCallsGuard.lean#L95) · [Unique output](FrontierResearch/SmallCallsGuard.lean#L119) · [Scan controls](FrontierResearch/SmallCallsGuard.lean#L137)
- [Reduction](FrontierResearch/SmallCallsStep.lean#L54) · [Skipped arguments](FrontierResearch/SmallCallsRead.lean#L41) · [Selector](FrontierResearch/SmallCallsSupply.lean#L49) · [Reconstruction](FrontierResearch/SmallCallsRestore.lean#L30) · [Both directions](FrontierResearch/SmallCallsExact.lean#L19) · [Deterministic version](FrontierResearch/SmallCallsGuard.lean#L131)
- [Open and erased arguments](FrontierResearch/SmallCallsTests.lean#L42) · [One missing input](FrontierResearch/SmallBoundaryEdge.lean#L51) · [Full calls](FrontierResearch/SmallBoundaryFull.lean#L61)

## Local bindings

Run `(cd formal && lake build FrontierResearch.JointSupplySharpExact FrontierResearch.JointSupplyLength)`. [Proof](../notes/joint-supply-test.md) · [Examples and commands](../notes/joint-supply-examples.md) · [Review](../reviews/joint-supply.md) · [Certificates](../results/joint-supply-check.json) · [Replay](../results/joint-supply-formal.txt)

- [Compilation](FrontierResearch/JointSupplyCompile.lean#L40) · [Test](FrontierResearch/JointSupplyRules.lean#L36) · [Typability](FrontierResearch/JointSupplyDirect.lean#L38) · [Machine agreement](FrontierResearch/JointSupplyDirect.lean#L62) · [Old lists and single entry](FrontierResearch/JointSupplyInclude.lean#L36)
- [Reading](FrontierResearch/JointSupplySyntax.lean) · [Padding](FrontierResearch/JointSupplyPad.lean) · [Finite closure](FrontierResearch/JointSupplyExact.lean#L57) · [Suffix](FrontierResearch/JointSupplyOrigin.lean) · [Demand](FrontierResearch/JointSupplyDemand.lean) · [Fresh substitutions](FrontierResearch/JointSupplyNarrow.lean#L91)
- [Support](FrontierResearch/JointSupplyScope.lean) · [Shared rows](FrontierResearch/JointSupplyShare.lean) · [Necessity](FrontierResearch/JointSupplyLower.lean) · [Sufficiency](FrontierResearch/JointSupplyUpper.lean) · [Concrete verdicts](FrontierResearch/JointSupplyCertificate.lean#L92)
- [Conflict and separate calls](FrontierResearch/JointSupplyConflict.lean#L41) · [Balance](FrontierResearch/JointSupplyBalance.lean#L60) · [Second closure](FrontierResearch/JointSupplySecond.lean#L20) · [Threshold and path length](FrontierResearch/JointSupplyThreshold.lean#L71) · [Delay bound](FrontierResearch/JointSupplySharpExact.lean#L75)
- [Short paths in all contexts](FrontierResearch/JointSupplyShortExact.lean#L60) · [Decreasing weight](FrontierResearch/JointSupplyShortStep.lean#L75) · [List agreement](FrontierResearch/JointSupplyShortList.lean#L73) · [Repaired comparison](FrontierResearch/JointSupplyShortBoundary.lean#L71) · [Missing delay](FrontierResearch/JointSupplyShortDelay.lean#L33) · [All path lengths](FrontierResearch/JointSupplyLength.lean)

## Different projection arities

Run `(cd formal && lake build FrontierResearch.MixedCheckExact)`. [Paper](../output/pdf/mixed.pdf) · [Review](../reviews/mixed.md) · [Receipt](../results/mixed-check.json) · [Replay](../results/mixed-formal.txt)

- [Program](FrontierResearch/MixedPairList.lean#L18) · [Mark propagation](FrontierResearch/MixedCloseRules.lean#L18) · [Requirements](FrontierResearch/MixedCloseRules.lean#L30) · [Test](FrontierResearch/MixedCloseRules.lean#L52) · [Equivalence](FrontierResearch/MixedCloseExact.lean#L55)
- [Selected domain](FrontierResearch/MixedLockField.lean#L8) · [Rigidity](FrontierResearch/MixedLockExact.lean#L8) · [Transfer](FrontierResearch/MixedLowerReturn.lean#L8) · [Presence](FrontierResearch/MixedLowerPresent.lean#L11) · [Necessity](FrontierResearch/MixedLowerRead.lean#L51)
- [Setting a position](FrontierResearch/MixedBuildPrefix.lean#L37) · [Comparing domains](FrontierResearch/MixedBuildCompare.lean#L34) · [Supply](FrontierResearch/MixedBuildSupply.lean#L20) · [Sufficiency](FrontierResearch/MixedBuildExact.lean#L40)
- [All inputs](FrontierResearch/MixedCloseRange.lean#L34) · [Balanced paths](FrontierResearch/MixedCloseBound.lean#L39) · [Completeness](FrontierResearch/MixedCloseExact.lean#L8) · [Two lists](FrontierResearch/MixedPairExact.lean#L20) · [Balance alone fails](FrontierResearch/MixedCheckExact.lean#L24) · [Python illustration](../scripts/mixed.py)

## Forced positions

Run `(cd formal && lake build FrontierResearch.TailCheckExamples)`. [Paper](../output/pdf/positions.pdf) · [Review](../reviews/positions.md) · [Receipt](../results/positions-check.json) · [Replay](../results/positions-formal.txt)

- [Tree grammar](FrontierResearch/SpanTree.lean#L10) · [Whole program](FrontierResearch/SpanTable.lean#L11) · [Preorder comparisons](FrontierResearch/TailCloseRules.lean#L32) · [Position closure](FrontierResearch/TailCloseRules.lean#L44) · [Test](FrontierResearch/TailCloseRules.lean#L57) · [Exact theorem](FrontierResearch/TailCloseExact.lean#L35)
- [Empty-context witness](FrontierResearch/TailDemandWitness.lean#L8) · [Common openings](FrontierResearch/TailDemandProjection.lean#L8) · [First inputs](FrontierResearch/TailDemandProjection.lean#L49) · [Read a typing](FrontierResearch/TailDemandRead.lean#L68)
- [Closed suffixes](FrontierResearch/TailBuildForm.lean#L55) · [Cost](FrontierResearch/TailBuildCost.lean#L6) · [Change of use](FrontierResearch/TailBuildUse.lean#L29) · [One arrow](FrontierResearch/TailBuildArrow.lean#L24) · [Supply](FrontierResearch/TailBuildSupplier.lean#L22) · [Build a typing](FrontierResearch/TailBuildExact.lean#L32)
- [Flattening](FrontierResearch/TailCloseForest.lean#L42) · [Balanced walks](FrontierResearch/TailCloseSound.lean#L34) · [Finite range](FrontierResearch/TailCloseBound.lean#L26) · [Bound on consistent inputs](FrontierResearch/TailCloseExact.lean#L7) · [Sufficiency](FrontierResearch/TailCloseExact.lean#L13)
- [Ignored argument](FrontierResearch/TailCheckGuard.lean#L26) · [Computed operator](FrontierResearch/TailCheckExamples.lean#L15) · [Separate Python illustration](../scripts/positions.py)

## Short and long calls

Run `(cd formal && lake build FrontierResearch.SpineBoundSharp FrontierResearch.LateCallLimits)`. [Paper](../output/pdf/calls.pdf) · [Review](../reviews/calls.md) · [Receipt](../results/calls-check.json) · [Replay](../results/calls-formal.txt)

- [Count](FrontierResearch/SpineBoundRead.lean#L8) · [Extra equations](FrontierResearch/SpineBoundRead.lean#L43) · [Opening cost](FrontierResearch/SpineBoundFields.lean#L62) · [Quantifiers](FrontierResearch/SpineBoundOpen.lean#L33) · [Projection](FrontierResearch/SpineBoundBase.lean#L46) · [Early stops](FrontierResearch/SpineBoundChoose.lean#L27) · [Induction](FrontierResearch/SpineBoundBuild.lean#L43) · [Short list](FrontierResearch/SpineBoundExact.lean#L16) · [Width](FrontierResearch/SpineBoundExample.lean#L45) · [Threshold](FrontierResearch/SpineBoundSharp.lean#L22)
- [Coverage](FrontierResearch/LateCallHead.lean#L71) · [Expose](FrontierResearch/LateCallExpose.lean#L11) · [Shared context](FrontierResearch/LateCallLower.lean#L31) · [Necessity](FrontierResearch/LateCallLower.lean#L65) · [Covered list](FrontierResearch/LateCallExact.lean#L40) · [Family](FrontierResearch/LateCallFamily.lean#L81) · [Heights](FrontierResearch/LateCallHeights.lean#L62) · [Original graph](FrontierResearch/LateCallSkip.lean#L32) · [Change one input](FrontierResearch/LateCallControls.lean#L19) · [Two limits](FrontierResearch/LateCallLimits.lean#L26)

## Redirecting the last input

Run `(cd formal && lake build FrontierResearch.LastInputControls)`. [Paper](../output/pdf/overlap.pdf) · [Review](../reviews/overlap.md) · [Receipt](../results/overlap-check.json) · [Replay](../results/overlap-formal.txt)

- [Change unused domains](FrontierResearch/OverlapDomain.lean#L44) · [Recover](FrontierResearch/OverlapTransfer.lean#L21) · [Stable context](FrontierResearch/OverlapStable.lean#L26) · [Observations](FrontierResearch/OverlapPool.lean#L9) · [Keep an observation](FrontierResearch/OverlapPool.lean#L61)
- [Guaranteed count](FrontierResearch/ReserveCount.lean#L13) · [Contractions](FrontierResearch/ReserveSim.lean#L19) · [Balance](FrontierResearch/ReserveList.lean#L81) · [Three entries](FrontierResearch/OverlapFail.lean#L51) · [Boundary](FrontierResearch/OverlapControls.lean#L15)
- [Redirect](FrontierResearch/LastInputExpose.lean#L42) · [Common heights](FrontierResearch/LastInputLower.lean#L7) · [Strict bound](FrontierResearch/LastInputBound.lean#L27) · [Clear the interval](FrontierResearch/LastInputMiddle.lean#L17) · [Equivalence](FrontierResearch/LastInputExact.lean#L36) · [Five choices](FrontierResearch/LastInputControls.lean#L64)

## Counting skipped arguments

Run `(cd formal && lake build FrontierResearch.RevealFail)`. [Paper](../output/pdf/span.pdf) · [Review](../reviews/span.md) · [Receipt](../results/span-check.json) · [Replay](../results/span-formal.txt)

- [Count and evaluate](FrontierResearch/SpanTree.lean#L61) · [Read lengths](FrontierResearch/SpanMeasure.lean#L39) · [Arbitrary reducts](FrontierResearch/SpanWalk.lean#L68)
- [Choose lengths](FrontierResearch/SpanRank.lean#L41) · [Build types](FrontierResearch/SpanLine.lean#L11) · [Assemble](FrontierResearch/SpanTable.lean#L67) · [Covered skips](FrontierResearch/SpanExact.lean#L60) · [Nested calls](FrontierResearch/SpanExact.lean#L83)
- [Copy under unused lambdas](FrontierResearch/SkipChange.lean#L52) · [Align contexts](FrontierResearch/SkipSites.lean#L55) · [Second test](FrontierResearch/SkipWalk.lean#L28) · [Contrasting cases](FrontierResearch/SkipContrast.lean#L20) · [Unit weights fail](FrontierResearch/SkipControls.lean#L18)
- [Partial supply](FrontierResearch/RevealOpen.lean#L47) · [Shared induction](FrontierResearch/RevealWalk.lean#L6) · [Third test](FrontierResearch/RevealWalk.lean#L54) · [Inert copies](FrontierResearch/RevealInert.lean#L16) · [Separation](FrontierResearch/RevealFail.lean#L51)

The last two tests are necessary. The third is strictly stronger on list bodies. Its sufficiency for all lists is open.

## Communication across a closed argument

Run `(cd formal && lake build FrontierResearch.CutGridRead)`. [Paper](../output/pdf/cut.pdf) · [Review](../reviews/cut.md) · [Receipt](../results/cut-check.json) · [Replay](../results/cut-formal.txt)

- [One row](FrontierResearch/PairRow.lean#L30) at the [receiver](FrontierResearch/PairExtract.lean#L8) gives the [joint graph test](FrontierResearch/PairBuild.lean#L51).
- [Word equality](FrontierResearch/PairLists.lean#L31) · [Extra unused slots](FrontierResearch/PairMetrics.lean#L28) · [Size](FrontierResearch/PairMetrics.lean#L53) · [All copies](FrontierResearch/PairCopies.lean#L69) · [Loss after one step](FrontierResearch/PairChecks.lean#L22)
- [Mix runs](FrontierResearch/CutRun.lean#L27) · [List count](FrontierResearch/CutCount.lean#L21) · [Many boundaries](FrontierResearch/CutTraffic.lean#L65) · [Scaled family](FrontierResearch/CutScale.lean#L18) · [One message](FrontierResearch/CutScale.lean#L44)
- [Strong termination](FrontierResearch/CutVisits.lean#L79) · [Finite acceptance](FrontierResearch/CutAccept.lean#L31) · [Capacity](FrontierResearch/CutLimit.lean#L52) · [Failure at fixed width](FrontierResearch/CutLimit.lean#L64) · [Binary controls](FrontierResearch/CutGridRead.lean#L67)

The Lean theorems take the two words as separate inputs to the participants. The article gives conditions for a walk to induce these protocols. There is no general machine translation in Lean.

## Ordinary schemes at any root

Run `(cd formal && lake build FrontierResearch.ShellControls)`. [Paper](../output/pdf/shell.pdf) · [Review](../reviews/shell.md) · [Receipt](../results/shell-check.json) · [Replay](../results/shell-formal.txt)

- [All schemes](FrontierResearch/ShellRules.lean#L9) · [Hypotheses](FrontierResearch/ShellRules.lean#L22) · [Selector context](FrontierResearch/ShellProbe.lean#L22) · [Number of arguments](FrontierResearch/ShellProbe.lean#L43)
- Force [unused parameters](FrontierResearch/ShellForce.lean#L46) with long constants. Then [identify the argument](FrontierResearch/ShellQuiet.lean#L45). The resulting [pattern restriction](FrontierResearch/ShellCover.lean#L87) uses no bound on the scheme set.
- [Closed failure](FrontierResearch/ShellFailure.lean#L50) · [Passing copies](FrontierResearch/ShellCopies.lean#L67) · [Closed input transfer](FrontierResearch/ShellClosed.lean#L66) · [Necessary pattern coverage](FrontierResearch/ShellClosed.lean#L85) · [Finite lists](FrontierResearch/ShellClosed.lean#L100) · [Controls](FrontierResearch/ShellControls.lean)

## Strong normalization

Run `(cd formal && lake build FrontierResearch.OpaqueControls)`. [Paper](../output/pdf/rules.pdf) · [Review](../reviews/rules.md) · [Receipt](../results/rules-check.json) · [Replay](../results/rules-formal.txt)

- [Closed failure](FrontierResearch/OpaqueWitness.lean#L18) · [Selective steps](FrontierResearch/OpaquePartial.lean#L58) · [Rules](FrontierResearch/OpaqueRules.lean#L17) · [Hypotheses](FrontierResearch/OpaqueGeneric.lean#L12)
- [Match](FrontierResearch/OpaqueReach.lean#L78) both operands. A [generic rule](FrontierResearch/OpaqueGeneric.lean#L75) must lose one of the slots. [Lift termination](FrontierResearch/OpaqueBarrier.lean#L63) by [projecting internal steps](FrontierResearch/OpaqueRules.lean#L53) and [counting uses](FrontierResearch/OpaqueProgress.lean#L54).
- [Closed counterexample under two assumptions](FrontierResearch/OpaqueLimit.lean#L8) · [Bounded families](FrontierResearch/OpaqueLimit.lean#L22) · [Finite lists](FrontierResearch/OpaqueLimit.lean#L43) · [Controls](FrontierResearch/OpaqueControls.lean). The single-occurrence simulation in the paper is outside Lean.

## One fixed receiver

Run `(cd formal && lake build FrontierResearch.UniversalLimit)`. [Paper](../output/pdf/fixed.pdf) · [Review](../reviews/fixed.md) · [Receipt](../results/fixed-check.json) · [Replay](../results/fixed-formal.txt)

- [Definition](FrontierResearch/UniversalPair.lean#L10) · [Translation](FrontierResearch/UniversalExact.lean#L8) · [Nonempty lists](FrontierResearch/UniversalExact.lean#L24) · [Normal entries](FrontierResearch/UniversalExact.lean#L47)
- At two and three [build the shared projection](FrontierResearch/UniversalSmall.lean#L34), [expose all three parameters](FrontierResearch/UniversalBind.lean#L8) and [exchange the inputs](FrontierResearch/UniversalRead.lean#L32). From four [package a pair](FrontierResearch/UniversalBuild.lean#L35) and [choose opposite components](FrontierResearch/UniversalPair.lean#L60).
- [Empty case](FrontierResearch/UniversalLimit.lean#L17) · [Cycles](FrontierResearch/UniversalLimit.lean#L36) · [One input](FrontierResearch/UniversalLimit.lean#L60) · [Controls](FrontierResearch/UniversalLimit.lean#L64)

## Simultaneous calls

Run `(cd formal && lake build FrontierResearch.InheritControls FrontierResearch.ManyCallsLimit)`. [Paper](../output/pdf/together.pdf) · [Review](../reviews/together.md) · [Receipt](../results/together-check.json) · [Replay](../results/together-formal.txt)

- Follow [two descents](FrontierResearch/InheritWalk.lean#L8) from a self-call. The [projection](FrontierResearch/InheritProject.lean#L63) and [selected arguments](FrontierResearch/InheritInput.lean#L35) supply the [shared judgment](FrontierResearch/InheritJoint.lean#L8). [Observation](FrontierResearch/InheritWalk.lean#L42) · [Collision](FrontierResearch/InheritWalk.lean#L50) · [No converse](FrontierResearch/InheritControls.lean#L36).
- [Extract](FrontierResearch/DifferenceBlock.lean#L26) and [reuse](FrontierResearch/DifferenceBlock.lean#L46) one list of domains. At two long projections each [edge](FrontierResearch/DifferenceEdge.lean#L29) forces a unit difference. [Independent reductions](FrontierResearch/DifferenceObserve.lean#L78) preserve [zero signed weight](FrontierResearch/DifferenceCycle.lean#L105) on every closed walk. [Exact on graph programs](FrontierResearch/DifferenceWalk.lean#L72).
- [One redex](FrontierResearch/ManyCallsTerm.lean#L61) tests the family. [Factor](FrontierResearch/ManyCallsFactor.lean#L24) the active call, [recover](FrontierResearch/ManyCallsExtract.lean#L74) one shared domain and apply [the receiver theorem](FrontierResearch/ManyCallsJoint.lean#L57). The [criterion](FrontierResearch/ManyCallsBuild.lean#L46) for the redex uses only signed walks and the order. [Arbitrarily large minimal failures](FrontierResearch/ManyCallsLimit.lean#L14) and [strict reducts at zero](FrontierResearch/ManyCallsLimit.lean#L24).

## Following successive first arguments

Run `(cd formal && lake build FrontierResearch.DomainChainControls FrontierResearch.LastPathExact)`. [Paper](../output/pdf/chain.pdf) · [Readings](../reviews/chain.md) · [Clean check](../results/chain-check.json) · [Replay](../results/chain-formal.txt)

- [Fixed positions](FrontierResearch/DomainChainUse.lean#L8) propagate through the [self-use](FrontierResearch/DomainChainLink.lean#L11). At the [operand](FrontierResearch/DomainChainSupply.lean#L28) the terminal atom occurs within budget. A [call](FrontierResearch/DomainChainNext.lean#L20) and a [binder](FrontierResearch/DomainChainNext.lean#L37) each inherit the exact next domain.
- [Exchange in both directions](FrontierResearch/DomainChainSwap.lean#L44) uses disjoint paths of application edges. The [controls](FrontierResearch/DomainChainControls.lean#L12) include the missing self-call case.
- [Descent](FrontierResearch/DomainChainTrace.lean#L8) gives a [bound in any reduct](FrontierResearch/DomainChainTrace.lean#L90). The [exact family](FrontierResearch/DomainChainExact.lean#L14) starts from the (k+1)-ary projection. The [square](FrontierResearch/DomainChainIterate.lean#L49) can choose two types freely. [One generalization](FrontierResearch/DomainChainIterate.lean#L76) shares them at k+2+2h. [Separation](FrontierResearch/DomainChainExact.lean#L75).
- [Older paths](FrontierResearch/WidthPath.lean#L47) have a [precise limit](FrontierResearch/LastPathExact.lean#L28) for b=j+1 common inputs. [Wide transfers](FrontierResearch/LastPathBound.lean#L13) at n≥k+2 leave a member because the [same free slot](FrontierResearch/LastPathTyping.lean#L48) can take two roles. The [comparison](FrontierResearch/LastPathExact.lean#L56) uses the stronger step separately.

## Following a binding through reduction

Run `(cd formal && lake build FrontierResearch.TransferBoundExact FrontierResearch.RecallControls)`. [Paper](../output/pdf/guard.pdf) · [Review](../reviews/guard.md) · [Fresh replay](../results/guard-formal.txt)

- [One spare lambda](FrontierResearch/LastSlotAgreement.lean#L42) extends [the common transfer](FrontierResearch/PrefixStep.lean#L110) and [recovers arbitrary terms](FrontierResearch/LastSlotExact.lean#L25) with one fewer erasure.
- [Safe](FrontierResearch/TransferBoundSafe.lean#L16) quantifies over all changes at exactly m initial lambdas. With j+1 copied arguments the [criterion](FrontierResearch/TransferBoundExact.lean#L67) is n ≤ k+2 and j+n ≤ m for n ≥ 2. [Arity](FrontierResearch/TransferBoundArity.lean#L30) and [erasures](FrontierResearch/TransferBoundExact.lean#L26) have separate sharp examples.
- [Observations](FrontierResearch/GrowProbe.lean#L36) count j+1 inputs. [Length](FrontierResearch/GrowLength.lean#L51) controls [preservation](FrontierResearch/GrowStep.lean#L50). [Boundary examples](FrontierResearch/GrowControl.lean#L17).
- [Return paths](FrontierResearch/RecallPath.lean#L8) follow the original binding. [Rejection](FrontierResearch/RecallPath.lean#L74) is [complete for shared projections](FrontierResearch/RecallExact.lean#L83) with d identities in the inner call. The [controls](FrontierResearch/RecallControls.lean#L26) record equality, the threshold and a silent loop.

## Copying several arguments

Run `(cd formal && lake build FrontierResearch.SquarePathExact)` for all 17 new modules. [Paper](../output/pdf/prefix.pdf) · [Review](../reviews/prefix.md) · [Fresh replay](../results/prefix-formal.txt)

- [Transfer](FrontierResearch/PrefixStep.lean#L121) uses [agreement](FrontierResearch/PrefixAgreement.lean#L49) and [mirrored openings](FrontierResearch/PrefixCopy.lean#L49). The index j counts the arguments after the first copied argument. [Sharp counterexamples](FrontierResearch/PrefixSharp.lean#L93) cover every copied length.
- [The shared function](FrontierResearch/UsedForm.lean#L22) uses j+1 common inputs. [Both directions](FrontierResearch/UsedExact.lean#L54) · [First contraction](FrontierResearch/UsedExact.lean#L74) · [Broken link](FrontierResearch/UsedExact.lean#L61) · [Controls](FrontierResearch/UsedExact.lean#L94).
- [Paths](FrontierResearch/WidthPath.lean#L47) at bound j+1 [stay within erasures or pass](FrontierResearch/WidthExact.lean#L35). [Strictness](FrontierResearch/WidthExact.lean#L75) compares each positive bound with its successor.
- [Normal inputs](FrontierResearch/SelfPathExact.lean#L51) allow all exits. For [arbitrary S](FrontierResearch/SquarePathExact.lean#L64) the last step is a [top exit](FrontierResearch/SquarePathRoot.lean#L8). [Counterexample to dropping this condition](FrontierResearch/SquarePathExact.lean#L78) · [Failure for all widths](FrontierResearch/SelfPathExact.lean#L68).

## Moving an unused parameter to its calls

Run `(cd formal && lake build FrontierResearch.DistributeControls FrontierResearch.ParityLimit)`. [Paper](../output/pdf/padding.pdf) · [Review](../reviews/padding.md) · [Replay](../results/padding-formal.txt)

- [Call relation](FrontierResearch/DistributeCall.lean#L8) · [Drop a domain](FrontierResearch/DistributeType.lean#L72) · [Both directions](FrontierResearch/DistributeExact.lean#L46) · [Sharp boundary](FrontierResearch/DistributeControls.lean#L73)
- [Unpadding](FrontierResearch/PaddingExact.lean#L58) · [Spectrum](FrontierResearch/PaddingExact.lean#L63) · [First step](FrontierResearch/PaddingCollapse.lean#L44) · [Joint test](FrontierResearch/PaddingCollapse.lean#L64) · [Explicit exposure](FrontierResearch/PaddingRun.lean#L46) · [Controls](FrontierResearch/PaddingRun.lean#L66)
- [Parity of the input](FrontierResearch/ParityWord.lean#L73) · [Certificate](FrontierResearch/ParityFamily.lean#L23) · [Parity of the image](FrontierResearch/ParityLimit.lean#L26) · [Lower bound](FrontierResearch/ParityLimit.lean#L53) · [Failure to detect](FrontierResearch/ParityLimit.lean#L69)

## Moving an argument between calls

Run `(cd formal && lake build FrontierResearch.ComputedExact FrontierResearch.AdaptiveLogic)`. The [paper](../output/pdf/redirect.pdf) includes the declaration map. [Independent readings](../reviews/redirect.md) · [Provenance](../notes/computed.md)

- [Matching results](FrontierResearch/RedirectSpine.lean#L86) · [Intervening openings](FrontierResearch/RedirectSpine.lean#L93) · [Transfer](FrontierResearch/RedirectStep.lean#L117) · [Sharpness](FrontierResearch/RedirectSharp.lean#L87)
- [Supplier](FrontierResearch/ComputedSupplier.lean#L40) · [Recovery](FrontierResearch/ComputedSupplier.lean#L109) · [Spectrum](FrontierResearch/ComputedExact.lean#L65) · [First step](FrontierResearch/ComputedExact.lean#L82)
- [Collapse](FrontierResearch/BlotTest.lean#L103) · [Lower bound](FrontierResearch/BlotRows.lean#L70) · [Upper bound](FrontierResearch/BlotRows.lean#L87) · [Monadic questions](FrontierResearch/BlotLogic.lean#L87)
- [Moves](FrontierResearch/AdaptiveGraph.lean#L14) · [Exits](FrontierResearch/AdaptiveView.lean#L11) · [Graph matching](FrontierResearch/AdaptiveExact.lean#L9) · [Collision](FrontierResearch/AdaptiveExact.lean#L56) · [Questions in contexts](FrontierResearch/AdaptiveLogic.lean#L37) · [Exact link](FrontierResearch/AdaptiveLogic.lean#L63)

## Two copies of one normal form

Run `(cd formal && lake build FrontierResearch.SquareExact)` from the root. [Four steps](FrontierResearch/SquareRun.lean#L52) · [Open reversal](FrontierResearch/SquareExact.lean#L8) · [Independent copies](FrontierResearch/SquareType.lean#L48) · [Shared input](FrontierResearch/SquareType.lean#L58) · [Use paths](FrontierResearch/SquareExact.lean#L14) · [All input terms](FrontierResearch/SquareExact.lean#L47) · [Transfer](FrontierResearch/SquareExact.lean#L57) · [Controls](FrontierResearch/SquareExact.lean#L67) · [Paper](../output/pdf/square.pdf)

## Questions on the full binding graph

Run `(cd formal && lake build FrontierResearch.MonadicPair)` from the root. [Word reader](FrontierResearch/WordMiss.lean#L65) · [All returned links](FrontierResearch/WordExact.lean#L33) · [Capacity](FrontierResearch/WordCount.lean#L42) · [Query language](FrontierResearch/MonadicTree.lean#L42) · [Set quantifier](FrontierResearch/MonadicProfile.lean#L56) · [Unary impossibility](FrontierResearch/MonadicLimit.lean#L67) · [Binary information](FrontierResearch/MonadicPair.lean#L142) · [Paper](../output/pdf/unary.pdf)

## A single closed redex

Run `(cd formal && lake build FrontierResearch.HiddenExact)` from the root. [Split applications](FrontierResearch/HiddenSplit.lean#L32) · [Recover the source](FrontierResearch/HiddenLock.lean#L19) · [All strict reducts](FrontierResearch/HiddenRoot.lean#L77) · [Every path](FrontierResearch/HiddenRuns.lean#L88) · [Order formula](FrontierResearch/HiddenExact.lean#L42) · [Transfer to all terms](FrontierResearch/HiddenExact.lean#L49) · [Controls](FrontierResearch/HiddenExact.lean#L65) · [Paper](../output/pdf/short.pdf)

## Descent into first arguments

Run `(cd formal && lake build FrontierResearch.FirstExact)` from the root. [A bound in any reduct](FrontierResearch/FirstDescent.lean#L130) · [Sharing with I](FrontierResearch/FirstBlock.lean#L58) · [Swapped argument](FrontierResearch/FirstBlock.lean#L82) · [Grammar](FrontierResearch/FirstExact.lean#L13) · [Exact selector threshold](FrontierResearch/FirstExact.lean#L95) · [Boundary controls](FrontierResearch/FirstExact.lean#L112) · [Paper](../output/pdf/descent.pdf)

## Closed normal partners of the identity

Run `(cd formal && lake build FrontierResearch.ThirdExact)` from the root. The [balance equation](FrontierResearch/HeadBalance.lean#L53) applies at every order. [Order two](FrontierResearch/HeadBalance.lean#L91) and [order three](FrontierResearch/ThirdExact.lean#L31) quantify over all closed normal second entries. [Left path](FrontierResearch/ThirdLeft.lean#L90) · [Two possible shapes](FrontierResearch/ThirdShape.lean#L51) · [Grammar](FrontierResearch/ThirdNormal.lean#L76) · [First order for the numerals](FrontierResearch/ThirdExact.lean#L46) · [Controls](FrontierResearch/ThirdExact.lean#L56) · [Paper](../output/pdf/partners.pdf)

## Two shared calls

Run `(cd formal && lake build FrontierResearch.TailColumns)` to build the current test. [compareCalls](FrontierResearch/TailColumns.lean#L47) removes the earlier size requirement. The key step compares [two lengths at once](FrontierResearch/TailPair.lean#L62) for both uses. [barrier](FrontierResearch/TailGap.lean#L79) covers arbitrary arguments at the returned call. [arityBound](FrontierResearch/TailEta.lean#L37) applies to every second abstraction. The [matching case](FrontierResearch/TailEta.lean#L127) gives a sharp threshold for the closed selector program. [Row tests](FrontierResearch/TailColumns.lean#L80) · [Expansion tests](FrontierResearch/TailEta.lean#L137) · [Review](../reviews/tails.md)

From the root run `(cd formal && lake build FrontierResearch.ColumnLimitSize)`. The [earlier operational equivalence](FrontierResearch/ColumnExact.lean#L110) uses only [ordinary reduction](FrontierResearch/ColumnExact.lean#L88), the number of trailing inputs and the [two rows](FrontierResearch/ColumnRun.lean#L19) on its right side. [Concrete controls](FrontierResearch/ColumnControls.lean#L26) change a single binder link. The [earlier domain](FrontierResearch/ColumnDomain.lean#L59) survives each intervening arrow. [The common typing](FrontierResearch/ColumnNecessary.lean#L22) appears only in the proof.

The [failure model](FrontierResearch/ColumnLimit.lean) has [a sharp lower bound](FrontierResearch/ColumnLimit.lean#L73) and [matching tests](FrontierResearch/ColumnLimitExact.lean#L30). [One message](FrontierResearch/ColumnLimitExact.lean#L38) must distinguish bit strings. [Input size](FrontierResearch/ColumnLimitSize.lean#L43) grows at most linearly at fixed n. See the [scope review](../reviews/columns.md).

## Ordinary reduction

Run `(cd formal && lake build FrontierResearch.BindingLimit)` from the root. The proof uses [the displayed typing rules](FrontierResearch/Syntax.lean#L66) and [exchange](FrontierResearch/Switch.lean#L80) independently of colouring and the contact test.

- [View](FrontierResearch/BindingView.lean#L20) and [Tests](FrontierResearch/BindingTest.lean#L19) define the observations. [The receiver](FrontierResearch/BindingReceiver.lean#L81) and [the typing at two](FrontierResearch/BindingGood.lean#L41) separate a single swap.
- [boundary](FrontierResearch/BindingLimit.lean#L94) quantifies over all labels, every fixed n ≥ 2 and exact predicates on closed terms. Injective labels recover syntax. This direction is informational.
- [queryLowerBound](FrontierResearch/BindingLimit.lean#L130) quantifies over arbitrary lists of exact [input probes](FrontierResearch/BindingProbes.lean#L14). The adaptive argument in [Section 5](../output/pdf/binding.pdf#page=5) is in prose.

## Start here

From the root run `python3 scripts/standalone.py`. This generates and replays [one proof file](../scripts/standalone.py) with only Lean core. It omits the old games, clock drivers and colouring proof. Use `--emit Local.lean` to retain a new file.

1. [Launch](FrontierResearch/ContactAddress.lean#L8) runs the jobs. [Marks](FrontierResearch/ContactAddress.lean#L25) counts the distinct addresses once. [Next](FrontierResearch/ContactLocal.lean#L46) either accepts or returns all successors, possibly none.
2. [Charge drop](FrontierResearch/ContactLocalCost.lean#L88) gives [termination](FrontierResearch/ContactLocalRun.lean#L40) on every layer. [Loss](FrontierResearch/ContactCertTree.lean#L13) closes all replies. A depth certificate can [check](FrontierResearch/ContactCertTree.lean#L45) a finite loss.
3. [Erasure](FrontierResearch/ContactLocalSound.lean#L8) reduces success to a finite trace. [Reading backwards](FrontierResearch/ContactTrace.lean#L61) recovers a typing.
4. [Launch from typing](FrontierResearch/ContactAddressInit.lean#L61), [the common cut](FrontierResearch/ContactAddressCut.lean#L34) and [height](FrontierResearch/ContactHeight.lean#L88) give a fitting witness. [Preservation](FrontierResearch/ContactLocalPreserve.lean#L6) rules out a loss by [induction](FrontierResearch/ContactLocalExact.lean#L9).
5. The full build also checks [depth](FrontierResearch/ContactCost.lean#L26), [branching](FrontierResearch/ContactWidth.lean#L268) and [total positions at two](FrontierResearch/ContactCostBound.lean#L21). The cost of a bit operation, the command parser and the timing harness are outside the proofs.

## Default executable and full audit

From this directory run `lake build FrontierResearch.ContactCheck && lake env lean --run LocalCheck.lean 2 a l a 0 0 l 0`. Read [the driver](FrontierResearch/ContactCheck.lean), its [correctness theorem](FrontierResearch/ContactCheckExact.lean#L33) and the [recorded tests](../results/local-cli.txt). The sections after this one describe earlier machines.

From the repository root run `python3 scripts/check_formal.py` with Lean 4.33.1, Lake and Python 3.11 or later. Only this directory and [the script](../scripts/check_formal.py) in their original relative positions are required. Lean uses its bundled libraries.

## Earlier bound and early test

From this directory run `lake build FrontierResearch.ContactEarly && lake env lean --run EarlyExamples.lean`. [Early.verdict](FrontierResearch/ContactEarly.lean) checks contradictions on the input and at most one reduct. On a miss it uses [the smaller limit](FrontierResearch/ContactTight.lean) on the original term. See [the examples](EarlyExamples.lean) and [the proof of early rejection](../output/pdf/early.pdf).

- [Early.never](FrontierResearch/ContactEarlyExact.lean#L25) rules out every budget on a hit. [Early.exactVerdict](FrontierResearch/ContactEarlyExact.lean#L30) and [Early.agrees](FrontierResearch/ContactEarlyExact.lean#L37) justify the combined decision.
- [Walk.tightExact](FrontierResearch/ContactCutExact.lean#L8) proves completeness from this cutoff onwards. [Walk.strictlySmaller](FrontierResearch/ContactTightCompare.lean#L28) compares both bounds.
- [The interior of an opening chain](FrontierResearch/ContactCutInterior.lean#L136) is the delicate step. [The counterexample](FrontierResearch/ContactCutTests.lean#L30) shows what fails if one applies the endpoint operation at every step.
- [The isolation check](../notes/early.md) builds both parts without colouring.

## Run the original terminating machine

From this directory, run `lake build FrontierResearch.ContactCutoff && lake env lean --run CutoffExamples.lean`. The [nine-module driver](FrontierResearch/ContactCutoff.lean#L22) uses only n and the term. The [examples](CutoffExamples.lean) include the exact scan endpoint and an open term. [Rebuild the historical proof](../notes/cutoff.md) without the colouring or graph files.

- [verdictExact](FrontierResearch/ContactCutExact.lean#L29) and [rejection](FrontierResearch/ContactCutExact.lean#L39) give both answers. [cutoffExact](FrontierResearch/ContactCutExact.lean#L25) applies at every k at or above the bound. See [the proof of the cutoff](../output/pdf/cutoff.pdf).
- [Job processing](FrontierResearch/ContactCutJobs.lean#L8) reaches a board with no replay. [One simultaneous cut](FrontierResearch/ContactCutBoard.lean#L89) bounds the cost. [Responses](FrontierResearch/ContactTiming.lean#L156) and [earlier inspections](FrontierResearch/ContactTiming.lean#L140) fit the budget. [Test cases](FrontierResearch/ContactCutControls.lean) include nonterminating input terms. The machine itself terminates mathematically, with no practical runtime guarantee.

## Inspect the original budget test

[detect](FrontierResearch/ContactWalk.lean#L18) takes the order, budget and term. Read [detectExact](FrontierResearch/ContactWalkExact.lean#L86) and [stable](FrontierResearch/ContactWalkExact.lean#L96) beside [the paper](../output/pdf/contact.pdf). In `formal`, run `lake build FrontierResearch.ContactWalk && lake env lean --run WalkExamples.lean`. The [independent build](../notes/walk.md) needs only eight source modules. A failure below the proved threshold is inconclusive.

1. [Input](FrontierResearch/Input.lean) supplies the syntax, slots and key count. [ContactGame](FrontierResearch/ContactGame.lean) defines calls, probes and traffic. [ContactProgram](FrontierResearch/ContactProgram.lean) adds the jobs. [ContactChoice](FrontierResearch/ContactChoice.lean) bounds the replies.
2. [Selection](FrontierResearch/ContactWalkPick.lean), [actions](FrontierResearch/ContactWalkMove.lean), [inspection](FrontierResearch/ContactWalkSafe.lean) and the [driver](FrontierResearch/ContactWalk.lean) make the test executable. The [controls](WalkExamples.lean) require no input type information.
3. [ContactTrace](FrontierResearch/ContactTrace.lean#L49) reverses the moves. [ContactWalkPrefix](FrontierResearch/ContactWalkPrefix.lean#L45) proves safety of earlier boards even with a final-only check. [FixedFlow](FrontierResearch/FixedFlow.lean#L150), [ContactLaunch](FrontierResearch/ContactLaunch.lean#L68) and [ContactComplete](FrontierResearch/ContactComplete.lean#L6) prepare the responses. [ContactExact](FrontierResearch/ContactExact.lean#L96) handles interruptions.
4. [ContactClock](FrontierResearch/ContactClock.lean#L161) turns the strategy into a single deadline. [ContactWalkExact](FrontierResearch/ContactWalkExact.lean#L37) uses that deadline to justify the fixed schedule. Independently [ContactPolicy](FrontierResearch/ContactPolicy.lean#L118) and [ContactDecision](FrontierResearch/ContactDecision.lean#L52) prove the result for a history-free policy with lookahead.

## Read the earlier game

Start at [Accept](FrontierResearch/BatchProgram.lean#L88) and [exactRun](FrontierResearch/BatchExact.lean#L214). Compare the rules with the [paper](../output/pdf/game.pdf). This game still allows a player to choose quantifier actions. The contact machine supersedes it.

1. [BatchMachine](FrontierResearch/BatchMachine.lean) gives the board. [BatchProgram](FrontierResearch/BatchProgram.lean) adds arbitrary jobs and interruptions.
2. [BatchValue](FrontierResearch/BatchValue.lean) introduces the proof invariant. [BatchSound](FrontierResearch/BatchSound.lean) reads back a valuation. [BatchWeight](FrontierResearch/BatchWeight.lean), [BatchFresh](FrontierResearch/BatchFresh.lean) and [BatchReplay](FrontierResearch/BatchReplay.lean) justify responses in [BatchComplete](FrontierResearch/BatchComplete.lean#L155).
3. [BatchRead](FrontierResearch/BatchRead.lean#L39) inverts the private choices. [BatchForward](FrontierResearch/BatchForward.lean) prepares sends. [BatchExact](FrontierResearch/BatchExact.lean#L141) handles interruptions. The proof imports [Slots](FrontierResearch/Slots.lean), normalization and bounds independently of the colouring and graph modules.
4. [BatchChecks](FrontierResearch/BatchChecks.lean) tests scope, looping walks and thresholds. [BatchOmega](FrontierResearch/BatchOmega.lean#L109) excludes an ignored loop. See the [review](../reviews/game.md) for the remaining objection.

## Read the general reduction

[Relay](FrontierResearch/Relay.lean#L15) defines the program and the two replacements. [RelayRun](FrontierResearch/RelayRun.lean#L130) gives its path to the ordinary result. [RelayProof](FrontierResearch/RelayProof.lean#L188) states the sharp threshold inside any context. Its parameter k is the arity minus one.

[Drop](FrontierResearch/Drop.lean#L142) removes the erasing application. [Only](FrontierResearch/Only.lean#L164) states the reduction with all three conclusions. Here the compiler parameter is n−2 and first (n−1) is the first projection on n arguments.

## Other operational results

1. Compare [Deriv](FrontierResearch/Syntax.lean#L66) with the [displayed problem](../research/problem.md). [Beta](FrontierResearch/Beta.lean#L33) gives strong reduction with addresses. [Transport](FrontierResearch/Transport.lean) handles free assumptions.
2. [Composition](FrontierResearch/Composition.lean) and [Traces](FrontierResearch/Traces.lean) prove the erasure laws and the limits of observing addresses. [Passive](FrontierResearch/Passive.lean#L99) and [Active](FrontierResearch/Active.lean#L138) prove the two-count test and its order-two converse.
3. [Spine](FrontierResearch/Spine.lean#L274) gives the lower bound for a returned call, [Eta](FrontierResearch/Eta.lean#L129) the matching construction, [EtaRun](FrontierResearch/EtaRun.lean#L124) the forced steps, and [Maximal](FrontierResearch/Maximal.lean#L61) all finite and infinite path claims.
4. [Contract](FrontierResearch/Contract.lean#L69) transports the result through all strong steps. [LinearHead](FrontierResearch/LinearHead.lean#L87) inverts a class of one-use contractions. [Buried](FrontierResearch/Buried.lean#L142) gives the unbounded loss for a single use deeper in a term.
5. [Exchange](FrontierResearch/Exchange.lean#L159) permits a new operation on projection calls. [Switch](FrontierResearch/Switch.lean#L177) proves its exact range and [Mixed](FrontierResearch/Mixed.lean#L149) disproves the independent test of both inputs.
6. [Ground](FrontierResearch/Ground.lean) preserves closure. [Silent](FrontierResearch/Silent.lean#L185) defines the observations and [Contextual](FrontierResearch/Contextual.lean#L151) proves the guard lemma for all contexts. [Hidden](FrontierResearch/Hidden.lean#L75) exhibits the closed pair and rules out an invariant test at every n ≥ 2.
7. [Joint](FrontierResearch/Joint.lean#L112) proves the arity law and [the four-choice example](FrontierResearch/Joint.lean#L155). [Uniform](FrontierResearch/Uniform.lean#L162) proves the obstruction by following only first domains.

## Read the structural theorem

1. [Support](FrontierResearch/Support.lean#L80) states membership and exclusion. [Alphabet](FrontierResearch/Alphabet.lean) enumerates the colourings. [Assemble](FrontierResearch/Assemble.lean#L58) draws links. [Direct](FrontierResearch/Direct.lean#L21) gives the four failures.
2. [Normalize](FrontierResearch/Normalize.lean#L117), [Capacity](FrontierResearch/Capacity.lean#L94), [Blocks](FrontierResearch/Blocks.lean#L84) and [Local](FrontierResearch/Local.lean#L123) prove uniform bounds. [Colouring](FrontierResearch/Colouring.lean#L79) combines the directions.
3. [Saturate](FrontierResearch/Saturate.lean) computes the least closures. [Conflict](FrontierResearch/Conflict.lean#L39) and [Decide](FrontierResearch/Decide.lean#L48) give the executable decision. [OneFree](FrontierResearch/OneFree.lean#L102) reduces free slots at positive orders. Use `cd formal && lake exe check-colours` for [examples](CheckExamples.lean). No proof imports the executable.

## Trust boundary

[The audit](AxiomAudit.lean) checks the [exact lists](audit.json). Only propext, Classical.choice and Quot.sound appear across the audited declarations. The script checks replay coverage for every source module in FrontierResearch and runs `leanchecker --fresh` on the aggregate. Both use Lean’s kernel. See [reproduction details](../docs/reproduction.md).
