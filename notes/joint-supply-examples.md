# Where two first arguments must agree

14 December 2026 · [Test and proof](joint-supply-test.md) · [Issue 270](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/270)

Write `F A^j` for j applications of F to A. Write `W^j → T` for j
successive domains W ending in T. The superscript zero contributes
nothing. All entries below use the outer slots and collector of the
[theorem](joint-supply-test.md#statement).

## Sharing one function

Take outer slots X, Z, Y with arities a, b, c ≥ n ≥ 2. Put j = n−1.
The function, entry and optional extra entry are

    Sⱼ    = λx.x Y^j
    Tⱼ,d  = let f = Sⱼ in let _ = f (δ^d X) in f (δ^d Z)
    E     = X Y

| Entries | When the full machine returns true |
| --- | --- |
| Tⱼ,ⱼ₋₁ | a = b |
| Tⱼ,ⱼ alone | Always |
| Tⱼ,ⱼ and E | a = b |
| Sⱼ (δ^j X), Sⱼ (δ^j Z) and E as three entries | Always |

[Theorems](../formal/FrontierResearch/JointSupplyConflict.lean) ·
[Syntax and forced positions](../formal/FrontierResearch/JointSupplyTrial.lean) ·
[Positive derivations](../formal/FrontierResearch/JointSupplyPositive.lean)

For both shared terms the two marks reach position d of the common
input. At d = j−1 the last application in the body uses that position.
The two activated equations there would require the same argument
height to equal both suffix heights, forcing a = b. At d = j the body
stops immediately before using the marked position. The extra entry
requires X at zero, so the requirement passes along the marked route
to the common input at j. Agreement there forces a = b.

With E the equations alone are consistent, even when a ≠ b.
Here is a direct calculation. The j body operators see the first marks
only after j, j−1, …, 1 positions respectively. The delayed arguments
send no earlier marks, and the extra application puts a Y mark only
farther along X. Any backward transfer to the delayed arguments can
return to the original slots only at relative offset at least n−1,
so it cannot create another mark at zero there. The only activation
is X Y. Choose a large positive h(Y), set h(X) = h(Z) = a+h(Y),
give the common input height j+h(X) and subtract one per body
application. The shared result and both calls have height h(X).
The extra result has height h(X)−1. Extend across occurrences and
bindings by equality and across each δ by adding one.
The following [kernel-checked proof of balance and the trial alone](../formal/FrontierResearch/JointSupplySecond.lean#L20)
also works without having to list all activations.

Take [two readings](../formal/FrontierResearch/JointSupplyRows.lean)
with the same slot heights and **all** the same marks. Give Y height
b+c with one mark c at zero. Give X and Z equal height a+b+c, with
their own arity at zero and c at a. For the trial keep every flag
short. Use the union of the X and Z rows as the common result, with
j empty positions in front of it for the shared input. The extra mark
at zero need not pass backward since n ≥ 2. The [j applications](../formal/FrontierResearch/JointSupplyBands.lean)
remove the empty positions. This proves that the trial alone passes.
For E make just position zero of X long. Its suffix at a agrees with Y.

[Combining the readings](../formal/FrontierResearch/JointSupplyBalance.lean#L60)
proves balance. Give each entry its own internal vertices while identifying
the slot heights and marks. Induct on the first closure. A comparison
can use its own entry's reading to carry marks either way, including
the mark that activates it. Thus every activated equation holds in the
common heights. This argument does not identify the two sets of long
flags. The second closure passes exactly when a = b.

For sufficiency, choose a type W of Y and give X and Z types with
respectively a and b domains W ending at W. If a = b the delayed
arguments have the same type with at least j leading W domains.
One arrow for Sⱼ works. Independent copies allow two such arrows for
any a and b. This last construction works at every positive order.

There is an exact change of answer for a **fixed** term. Fix j ≥ 1
and unequal a,b with all three arities at least j+1. Test Tⱼ,ⱼ and E
at any positive order m. By failure at j+1 and monotonicity it fails
through j+1. From j+2 on, use the scheme

    ∀α. (W^j → α) → α

The level is j+2. Open separately at the types of X and Z. Thus
[threshold](../formal/FrontierResearch/JointSupplyThreshold.lean)
gives acceptance exactly when m ≥ j+2.

## Both numerical guards matter

**One fewer application.** At n = j+2 take j ≥ 0 and a,b,c ≥ n with
a ≠ b. Tⱼ,ⱼ and E pass by the same scheme. Forcing a shared input in
the graph still puts incompatible arities at the required position j.
The checked theorem `pathSharp` includes j = 0. It compares with the
specific forced graph, even when that graph has no valid compilation
by the rule at the order in question. The [short rule](joint-supply-short.md)
uses a different graph and handles these terms at every j.

**One fewer delay.** Put n = d+4 for d ≥ 0. Give X, z, w, v arities
n, n+1, n, n. Use the following two entries.

    let f = (λx. let _ = x w^d (δ^(n+1) w) w w in x)
        in let _ = f (δ^d X) in (f (δ^(d+n) z)) w^d v
    z w

The parameter path already consumes d+3 = n−1 arguments. The first
call has d delays where the rule requires d+1. The same graph compiles
at order n−1. [Sharp.sharp](../formal/FrontierResearch/JointSupplySharpExact.lean)
proves the machine accepts at n and that graph rejects at n.

For the typing, take W to be the selector type of w used in
[the construction](../formal/FrontierResearch/JointSupplySharpTypes.lean).
Set

    R = W^n → W                  U = W → W             T = W → R
    D(α) = W^d → (α → R) → W^(n−1) → T
    X has type T → W^(n−1) → T
    z has type T                 v has type U → R

The function has type ∀α. D(α) → D(α). In the discarded application
the delayed w has type α → R, and the function returns its parameter.
The level of α is d+4. Open it first at W, then at U. The second call
after d more arguments accepts v at U → R. The separate z w is typable
as well.

To see [why the graph rejects](../formal/FrontierResearch/JointSupplySharpReject.lean),
the input gets a mark n at d from X. At d+n it gets a required
mark n+1 from z, since z w calls z. The function returns its input.
After d applications of the second result the mark n is at zero and
the required mark n+1 is at n. Applying to v activates a comparison
putting its mark n at that same required position. This contradiction
depends on imposing one common input. It excludes that relaxation
of the rule only.

**Next question.** When just the first d delays are available, can one
represent the next domain separately at each first call while retaining
all equalities to later domains and to the result from occurrences of
the same generalized atom? The example demands enough freedom for
two openings of α → R and enough sharing to keep both occurrences of
D(α) synchronized within a call. The general question is [open](../research/questions/Q002.md).

## Run and verify

Use the arities including the first argument in slot insertion order.
Names obey lexical scope. `[t]` means δt, `[f,a]` means application,
`["let",x,a,b]` binds a value and `["fn",f,x,b,t]` binds f to λx.b
in t. The [additional short rule](joint-supply-short.md#try-it) uses
`["short",f,[R₁,…,Rⱼ],M]`. From the repository root the following examples give
`REJECT CYCLE` and `REJECT CONFLICT` respectively. Changing the arity
of Z to two gives `ACCEPT` for each.

```sh
slots='{"X":2,"Z":3,"Y":2}'
first='[["fn","f","x",["x","Y"],["let","_",["f","X"],["f","Z"]]]]'
second='[["fn","f","x",["x","Y"],["let","_",["f",["X"]],["f",["Z"]]]],["X","Y"]]'
python3 scripts/joint_supply.py 2 "$slots" "$first"
python3 scripts/joint_supply.py 2 "$slots" "$second"
```

To obtain a checked answer for the second example, run the following.

```sh
mkdir -p work
(cd formal && lake build FrontierResearch.JointSupplySharpExact FrontierResearch.JointSupplyLength)
python3 scripts/joint_supply_certificate.py 2 "$slots" "$second" > work/Example.lean
(cd formal && lake env lean ../work/Example.lean)
```

Inspect `terms`, `lengths` and `verdict` in the generated file. The
last statement asserts equality of `Contact.Local.decideTerm` to
`false`. The [generator](../scripts/joint_supply_certificate.py)
emits the compilation by constructors. For acceptance it supplies
[finite rows](../formal/FrontierResearch/JointSupplyCertificate.lean)
and a proof that they pass the verifier. For rejection it assumes
a solution and derives impossible length equations or [two incompatible
marks](../formal/FrontierResearch/JointSupplyDerive.lean). A generation
or checking failure supplies no evidence. The two rejection labels
describe the Python diagnosis. The Lean verdict proves the Boolean
machine answer.

The following commands replay the tests and evidence. The script
generates deterministic cases, with no random seed. Use `--seconds 0`
for proofs alone.

```sh
python3 -m unittest discover -s tests -p 'test_joint_supply.py'
(cd formal && lake env python3 ../scripts/joint_supply_replay.py --seconds 5)
python3 scripts/check_formal.py
```

The [recorded replay](../results/joint-supply-check.json) gives 100
checked machine answers, covering 62 accepts, 18 length failures and
20 conflicts of required arities. It checks 24 emitted term and graph
pairs against the symbolic examples by definitional equality, including
the intermediate terms of five short replacements. The
three `sharp` rows use the licensed compilation **one order below**
the counterexample. Additional statements in the three
proof blocks check acceptance and graph failure at the higher
order. The nine separate direct executions use `lean -M 512 --run`
with a five second wall limit per case. Three returned true, six were
`UNKNOWN` and 91 further cases had no direct run. Timing may vary.

Lean checks the emitted syntax and propositions. The Python parser,
search, fast solver and translation from named inputs to de Bruijn
syntax remain outside the proof. The [review](../reviews/joint-supply.md)
records checks and dependency scope.
