# Serving several callers at once

> Historical proposal only. The [final game](../output/pdf/game.pdf) removes arbitrary identifications, chooses fresh names deterministically, restricts passes, and admits interruptions. Read [A008](../research/approaches/A008.md) for what survived review.

13 December 2026. A007 and A008, [issue 44](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/44). Codex TLCA-14-batches, base e66ab2e6a98f6ff18727cf463fa83f343ddd1e5e. Exploratory proof outline.

## Target and test

Can an untyped machine discharge all demands on a shared argument, including later calls, without assigning types or choosing the locations inside a type where a copy will differ? Require one theorem for every finite open or closed term and n ≥ 2. The intended acceptance observation is a finite run ending in safe, terminating probes. No inference oracle, coloured input, typability test on other programs or bound on the size of a run is available to the machine. Separate mathematical exactness from the question of operational substance. In particular, a rule choosing when to share may still carry information about quantifier use.

Both initial independent readers ([issue 45](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/45)) proposed grouping callers. Neither could justify separating groups or reversing the computation. One suggested counting calls along origin paths, another tracking explicit occurrence paths. Requiring every call path to have length at most n already fails on ordinary long simply typed terms. Preselecting the positions of private data risks recovering the old colouring. Try copying only actual traffic and bounding only the traffic to a private key. The route below is a new proposal, not a conclusion endorsed by those readers.

## Instructions and acceptance

Channels and private keys are separate sets of natural numbers. Channels support equality only. Renaming channels everywhere, including identifying several, is allowed. A fresh channel may therefore be identified at once with an old one. Multiple posts persist. An idle channel has no post. The three possible replies at a channel are a call with input and return channels, a seal with a key and inner channel, or a token bearing a key. A seal hides traffic involving its own key from observers outside it. The other two messages are a replay and a probe with a budget. No message contains a list of destinations at which data may differ.

A replay (i, x, r, y) links x to y with a redirect from key i to channel r. It can take the following actions.

1. Intercept. Post token i at x and identify y with r.
2. Pass. Identify x with y and require a probe from x for i with budget zero.
3. When either end already has a call, post calls at both ends. Replay separately between their inputs and their returns with the same i and r.
4. When either end already has a seal, post seals with a common key j different from i at both ends. Require the zero probe from r for j. Continue the replay between the two inner channels.

Each move consumes the original replay. Repeated calls must agree on the input and return channels. When two seals with keys i and j and inner channels a and b occupy the same f, keep the first. Remove the second. Require the zero probe for j at f. Post a token j at a channel z and replay (i, a, z, b). This compares two private replies by calling the first with the second's key. Other incompatible replies cannot be settled.

A board can finish when all posts at each channel are identical, all remaining replays have two idle ends and every possible inspection terminates. An inspection starts at any channel. At a call it follows either input or return, at a seal it goes inside, at a token or idle channel it stops. A probe for key i with budget d must satisfy an extra check on every path. It stops successfully at a seal for i. Otherwise reaching token i requires strictly fewer than d calls along the path. A different token and silence always succeed. In particular a zero probe enforces secrecy. An infinite call chain cannot be excused by a probe stopping early.

## Proof route for arbitrary boards

In the proof only, value a channel by a locally closed type. A call at f with input a and return b means f carries the arrow from a to b. A seal with key i and inside a means f carries the universal closure of a at i. A token means the atom of its key. A replay says that replacing free atom i at x with the value at r gives the value at y. A probe bounds free occurrence level. The proof can use vacuous binders. Do not assume distinct channels carry different values.

**Reverse a run.** A finished board has a valuation. Read each channel by terminating inspection, taking the same spare atom outside every mentioned key at idle channels. This works for all dormant replays at once. Read the probes by induction on inspections. Each earlier move preserves existence backwards. For two seals, opening the first with the atom j and closing the result at j recovers the first precisely because j was absent outside. For copying a seal, substitution commutes with closing at j because it differs from i and cannot escape from the redirect. A many-to-one renaming pulls a valuation back by composition.

**Find a run.** Given a valuation identify channels carrying equal values. This is a proof strategy, not an inspection available to the machine. Duplicate calls and tokens then agree automatically. Compare any two conflicting seals. If a replay starts at atom i, intercept. If it starts at any other atom, pass. At an arrow or universal, mirror a call or seal whenever either end has a post. The constructor at the other end must then agree. Pick the fresh seal key away from both values, the redirect and i. If neither end has a post, leave the replay alone until new traffic arrives. At rest every ordinary inspection descends through strictly smaller values and every probe is safe. Idle ends need no guess about possible future calls.

To justify finiteness weight atoms and references by 1, a universal by six times the weight of its body, and an arrow by six times the sum for the two children. Closing and opening with an atom preserve weight. Charge each call or seal by the weight at its subject. Charge each replay twice the sum at its ends. Tokens and probes are free. Comparing two seals costs less than the deleted seal. Copying consumes the old replay and costs one pair of posts plus replays on strictly smaller parts. Always choose the children's existing names if present, so no administrative loop is necessary. This argument is for existence, not arbitrary runs.

## From programs to boards

Use closures with a list of channel names for the environment. A syntactic beta step binds one argument channel for all uses of a parameter. Run the supplied argument even for a discarded parameter. Run the body with that channel first and forward the result in the original environment. Other applications post a call and forward its return, and dormant abstractions offer a call and run the body under a new input. A variable forwards its channel.

A forwarding from x to y can connect them directly, publish under a seal at y (continue inside and require zero probes for the key on captured channels), or ask for a copy at x (put a seal there, probe the inside for its key with budget n and replay the inside to a new source with a fresh redirect channel). Only copies consume a positive budget. Applications and abstractions meet at the same call. Prove that this operation is sufficient for every normalized derivation and reverse it using the arbitrary-board theorem. Check whether more restrictions can remove choices that merely mirror inference. The ordinary and Lean claims must state the residual choice explicitly.

## Falsification and review

Use the ordinary redex, D I, D Pₙ, an ignored divergent argument, the concealed occurrence in C018, and the four-choice case C019. Require both existence and rejection controls. Challenge shadowing, collisions of keys and replays nested under a private reply. Compare against the primary display. An independent assessment must ask whether this still encodes too much typing information. No claim of completeness before both implications and that scope check.
