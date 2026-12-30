# TCS500 solution review · December 30, 2026

## The lower bound for stationary cover time

[Problem #160](https://vaclavrozhon.github.io/TCS500/#160) asks how long it takes a reversible Markov chain to visit all its states when it starts in the stationary distribution. Suppose the chain is irreducible and has n ≥ 2 states. Write H for the sum of the reciprocals of the first n−1 positive integers. The [Lean proof on Prove2Me](https://prove2.me/theorems/5c4a252c-659e-5212-96fa-19fcb0d1c2b7) establishes that the expected number of steps is at least (n−1) H. The [paper](https://hexagonmath.org/2612.08277v1) strengthens this bound by dividing it by the probability that a step changes the state.

The [reduction](https://prove2.me/submissions/52400693-e6ed-4525-a753-632c96523524) is complete. Its last two inputs are the [table certificates](https://prove2.me/submissions/e7b9d9c2-e60a-4818-8e1d-6475c4667a44) and the [bounds for indices 42 through 147](https://prove2.me/submissions/4379a030-042c-409f-9a89-57214ec1eaa1). Prove2Me accepted the last certificate on December 30. The paper appeared on December 26, which remains the date of the mathematical solution.

## Changing the order of integration

[Problem #424](https://vaclavrozhon.github.io/TCS500/#424) asks whether two iterated integrals must agree for continuous subprobability valuations. A valuation assigns a mass to each open set. [Yuxu Chen’s examples](https://chanyuxu.github.io/domain-theory/zfc-fubini-counterexamples/) use total mass one. The two inputs are a point and a Scott-open set, ordered respectively by the original order and by inclusion. The test returns 1 when the point belongs to the set and 0 otherwise.

In the [Cantor example, Theorem 6.3](https://chanyuxu.github.io/downloads/zfc-fubini-counterexamples/cantor-ideal-paper.pdf#page=16), integrating over the points first gives 1 after the second integration. Reversing the order gives a value between 1/4 and 1/2. [Ji, Xu and Zhao, Theorem 2](https://arxiv.org/pdf/2612.23893v1#page=4) obtain the pair p and 1 for every 0 < p < 1.

The [Lean statements](https://github.com/ChanYuxu/Fubini-Valuations-Lean/blob/66f549ef7d0cc0debf20ad8a9ae9a735f50e2bd1/Solution.lean#L44-L100) use the Scott topology of the componentwise order. They integrate the masses of strict upper level sets over the unit interval. The test and both inner integrals take values in that interval, so higher levels are empty. Every relevant level is open, hence taking its interior leaves it unchanged. The masses are finite and the single endpoint zero has Lebesgue measure zero. This identifies the integrals with those in the Atlas. The [external verification](https://github.com/ChanYuxu/Fubini-Valuations-Lean/actions/runs/49001154969) checks counterexamples to the universal equation. The [positive statement on Prove2Me](https://prove2.me/theorems/a324d54c-70b4-5deb-9300-fe54222993eb) remains open.

The [paper note](https://chanyuxu.github.io/Recent-Progress-on--Domain-Theory/papers/zfc-fubini-counterexamples/) is dated October 16. The [October 23 commit](https://github.com/ChanYuxu/Recent-Progress-on--Domain-Theory/commit/8b007c2cffb80e7c02fa5553a4cb00ade25a74c4) includes both Lean projects.

## Euclidean convex body chasing

In [Problem #88](https://vaclavrozhon.github.io/TCS500/#88), a player starts at the origin and moves to a point of each new convex set as it arrives. The cost is total Euclidean distance. Could a strategy in dimension d always pay at most a constant times √d times the cost of the best route chosen with advance knowledge of the entire sequence?

[Christianson’s Proposition 9](https://arxiv.org/pdf/2610.32670v2#page=14) rules this out. In dimension d = 2r + 1, let L be the distance between the two terminals in his construction. With Euclidean movement, every sequence in his distribution admits a route of cost at most √d · L. Every online strategy pays at least c r² L / (8√d) in expectation for an absolute constant c > 0. A uniform guarantee would hold in expectation as well, so its factor must be at least c r² / (8d), which grows linearly with d.

The requests are convex hulls of nonempty finite sets and hence compact. The strategy sees the current set before choosing its point, with no advance notice of the horizon. The [result for nested requests](https://arxiv.org/abs/2612.21049) concerns a narrower class of sequences. The [first version](https://arxiv.org/abs/2610.32670v1) of Christianson’s paper already included the Euclidean case.

## Recolouring one vertex at a time

In [problem #20](https://vaclavrozhon.github.io/TCS500/#20) the ends of each edge must have different colours. Pick a vertex uniformly, then choose uniformly from the colours absent from its neighbours, including its current colour. How quickly does this procedure approach the uniform distribution on proper colourings?

[Ke Shi and Shuai Shao, Theorem A](https://hexagonmath.org/pdf/2612.00325v3#page=4) give one polynomial bound for all graphs with n ≥ 1 vertices and at least two more colours than the maximum degree. Their chain P is the update above. Set the error to 1/4. The exponent and multiplicative constant are independent of the graph and palette. The [December 12 version](https://hexagonmath.org/2612.00325v2) already covers this range.

The authors’ [Lean proof](https://github.com/KeShih/proper-coloring-rapid-mixing/blob/fd8781fa590ceb9be215a4b2ae3584f6a49aa42c/endpoint/lean/Endpoint/Conclusion.lean#L10-L18) gives a [bound valid at every sufficiently large integer time](https://github.com/KeShih/proper-coloring-rapid-mixing/blob/fd8781fa590ceb9be215a4b2ae3584f6a49aa42c/endpoint/lean/Endpoint/Statement.lean#L15-L36). For some positive integer b the threshold is (n+1)^b (1 + log 4). Since n ≥ 1, the integer 3 · 2^b · n^b suffices. This fits the Atlas statement with coefficient 3 · 2^b and exponent b. For each vertex, at most one colour can produce a given destination, exactly as in the [formal transition](https://github.com/KeShih/proper-coloring-rapid-mixing/blob/fd8781fa590ceb9be215a4b2ae3584f6a49aa42c/endpoint/lean/ColoringFiveQuarters/Consequences.lean#L1272-L1283). When the destination equals the start, every vertex contributes its probability of keeping its colour. From a proper start the chain stays proper, so summing over all intermediate assignments gives the same probabilities as summing over proper ones.

## How much of a sparse matrix must we read to estimate its rank?

In [problem #277](https://vaclavrozhon.github.io/TCS500/#277), each query reveals the positions of all the ones in a row or column. The rank is computed over the two-element field. The [accepted proof](https://prove2.me/submissions/35e6a0ec-8a6f-4f8e-96ae-9c3789c80366) gives a fixed bound on the number of ones per row and column and a fixed rational error fraction for which a linear number of queries is necessary. It covers every sufficiently large dimension, adaptive queries and success probability at least two thirds on each input.

[Yuichi Yoshida, Theorem 1.4(i)](https://hexagonmath.org/pdf/2611.01037v1#page=4) stated a stronger degree-three result. The [December 1 review](solution-review-2026-12-01.md) recorded [Tan and Zhu’s question](https://arxiv.org/pdf/2611.23762v1#page=12) about the quantum code construction underlying that proof. [Zimu Li’s response of November 24](https://scirate.com/zimu-li) regards the passage from four to six dimensions and the checks of the identities as routine. He also reports a Lean proof available on request. The present assessment does not evaluate that proof. The alternative proof is independent of those steps. It uses Yoshida’s matrix reduction with a classical construction inspired by [Anqi Li](https://arxiv.org/abs/2612.16305v1).

A single parity can change rank by one. Repeating the construction in separate blocks increases the gap, but reading one block reveals the parity. The formal proof builds overlapping constraints that let two distributions of matrices differ in rank by a fixed fraction of the dimension while giving identical distributions of answers to small sets of queries. The [Lean statement](https://prove2.me/theorems/f64b4b17-77a7-51cf-90fc-37629af8f9c0) asks for some constant degree. The extra step bringing it down to three is outside this proof.

## Dates and credit in the publication list

The [publication list](https://vaclavrozhon.github.io/TCS500/progress.html#publications) shows one entry per solved problem. For [#236](https://vaclavrozhon.github.io/TCS500/#236), the [paper by Fischer, Jin, Polak and Uznański](https://arxiv.org/abs/2612.33667v1) appeared on December 20. The [Lean proof](https://prove2.me/theorems/5e6abf4d-4a8c-52b4-9851-4342f82de7d4) from December 23 is linked on that entry.

For #277, the date and credit belong to [Yuichi Yoshida’s November 25 paper](https://hexagonmath.org/2611.01037v1). Hexagon lists ChatGPT as the tool used. The December 30 Lean proof uses a different argument. OpenAI Codex developed it in a project directed by Václav Rozhoň. The date of the later verification is recorded on the card.

The Atlas now records 145 likely public solutions in 500 problems, including 64 documented Lean proofs.

## Two ways of reading the accuracy in problem #395

[Problem #395](https://vaclavrozhon.github.io/TCS500/#395) supplies the numerator and denominator on separate read-only inputs. The [Lean machine](https://github.com/vaclavrozhon/TCS500/blob/f46fd7e97b10ae7f34ab572a10148357269018fe/Atlas500/GroupA/Streams.lean#L5-L57) uses a single head on a tape containing both. The [disproof accepted on 30 December](https://prove2.me/submissions/70c0cbc2-972c-4df0-b0e3-92343e7e2272) uses this restriction. OpenAI Codex developed the proof in a project directed by Václav Rozhoň.

The difference appears even for fractions a/(2a+1). The space coefficient has argument three for all positive integers a, yet their binary representations can be arbitrarily long. Two independent heads can pass over the common length in parallel. The lower bound for the single head replays portions of a computation on longer runs of identical symbols. It relies on having just one position to align.

[Farhadi, Hajiaghayi and Mahdavi, Theorem 1.1](https://arxiv.org/pdf/2611.17248v2#page=2) give an approximation scheme. Their exponent can depend on the accuracy. The Atlas links the formal disproof on the card and leaves the public solution count and publication timeline unchanged.
