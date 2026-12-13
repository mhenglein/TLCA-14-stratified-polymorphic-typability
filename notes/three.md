# A normal partner for the identity at order three

13 December 2026 · [Issue 125](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/125) · Codex TLCA-14-three · base 9d945fb0035e934ef54568f77590e761886b520a

## Route before implementation

Keep D and the first entry I fixed. At order three, with at least two trailing selector arguments, is a closed normal second entry permitted exactly for I and the Church numerals λf.λx.fᵏ x?

1. Compare the two uses of the shared type A of I. At the function use the first domain must have a left path at least as long as A. A left path of length three or more cannot grow at order three. A path ending in a reference internal to the domain cannot grow either. In parallel, a right path with two or more arrows in the first domain, or ending in an internal reference, gives Frame 2 and prevents self-application.
2. At the arrow B → C in the reduced identity proof, either obstruction persists under later generalization. Otherwise B has at most one arrow in either direction and both terminal names are free. Quantifiers inside B would therefore be vacuous and are absent after pruning. B is a type variable or an arrow between variables. C should coincide with B since the use of the variable cannot open B and cannot generalize any of its free names.
3. Reopen the same prefix of A in the other entry. A closed normal inhabitant of B → B either returns the input or starts with a second lambda. In the second case inspect all normal inhabitants of an atom with just the function and the variable in scope. Each is the variable or the function applied to another such inhabitant. Check k = 0, arbitrary repetitions, distinct atoms and an example outside the class.
4. Type I and all numerals at ∀a.(a→a)→(a→a) and apply the earlier opening calculation. Transfer to the program by the joint selector lemma. Do not claim coverage of arbitrary first entries or higher orders.

## Result

[Third.atThree](../formal/FrontierResearch/ThirdExact.lean) proves the proposed equivalence. The left argument needs the binding to be *inside the first domain*. A reference to a leading quantifier of the whole type could open. [Third.locked](../formal/FrontierResearch/ThirdLeft.lean) therefore skips those quantifiers before counting. The two path arguments force [a single atom or an arrow between atoms](../formal/FrontierResearch/ThirdShape.lean). The [normal form proof](../formal/FrontierResearch/ThirdNormal.lean) then uses arbitrary closed normal terms, without a size bound. It permits unequal atoms in the necessity argument. Sufficiency uses equal atoms.

The classes at orders two and three are distinct for every numeral, by `numeralOrders`. The controls include zero, two, I and the excluded λf.λx.x f. The last term is closed, normal and uses both variables. The argument breaks at four since two arrows per path allow deeper and possibly quantified inputs. It leaves other first entries and receivers open.
