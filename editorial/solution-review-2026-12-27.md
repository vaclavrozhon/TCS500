# TCS500 solution review · December 27, 2026

Since December 20, the number of questions with a likely public solution rose from 121 to **136 of 500 (27.2%)**. Seven answers first appeared on December 21–27. Eight earlier answers entered the catalogue this week. The number of documented Lean proofs rose from 46 to **56**. The selection, numbering, statements and January 1 cutoff are unchanged.

The [Prove2Me collection](https://prove2.me/collections/tcs500-benchmark) lists 478 missions, with 29 completed and 449 open. Three completed missions add answers in this review, [#172](https://vaclavrozhon.github.io/TCS500/#172), [#236](https://vaclavrozhon.github.io/TCS500/#236) and [#347](https://vaclavrozhon.github.io/TCS500/#347). The previous review already counted #35, #41, #74, #269, #350 and #385. The other 20 completions port previously counted proofs to Prove2Me. The 22 questions without missions remain in the benchmark.

The review compares the published targets with public manuscripts, proof declarations, Palomar records and Prove2Me verdicts. Dates use the earliest matching evidence located, including arXiv submission dates and dated repository commits as proxies. A later formalization adds no second solution. The Lean total records public proof evidence, including equivalent mathematical statements in external libraries. We reviewed the declarations and their connection to the cards without independently rebuilding the ten new proof projects.

## Newly documented answers

### 2026-11-25 · [#36 · Superlinear Boolean circuit lower bounds](https://vaclavrozhon.github.io/TCS500/#36)

Daniel Weis, using a theorem of OpenAI. Yes. For N = 2w · 2^w, test whether the 2^w words of 2w bits are pairwise distinct. Return that bit followed by N−1 zeros. At other lengths return all zeros. A single polynomial-time algorithm can recognize these lengths and compare every pair. Projecting the first output of any circuit costs no gates. Weis’s lower bound on the full binary basis exceeds every linear bound along these lengths. [Paper](https://github.com/danielweis/list-distinctness-circuits/blob/7fbd6a8e2d65aef5a32d35394bb73f3741743a53/paper.pdf)

Weis gives the Boolean-circuit reduction from OpenAI’s list-distinctness theorem (Theorem 2.2). [Attribution](https://github.com/danielweis/list-distinctness-circuits/blob/7fbd6a8e2d65aef5a32d35394bb73f3741743a53/README.md) The November 25 repository commit contains both the circuit reduction and its Lean proof. The November 24 result on tensor networks supplies the input to the reduction. [Date evidence](https://github.com/danielweis/list-distinctness-circuits/commit/7fbd6a8e2d65aef5a32d35394bb73f3741743a53)

At length zero the function returns the empty string. The element-distinctness result already suffices for the length-preserving FP question. The December decision-language lower bound gives another route to the same answer.

Lean · 2026-11-25 · Weis’s cslib_superlinear and full_basis_complexity give the one-output bound on the full binary basis. The length-preserving interpretation uses zero padding and projection as described above. The source proves the bound for element distinctness. [Proof](https://github.com/danielweis/list-distinctness-circuits/blob/7fbd6a8e2d65aef5a32d35394bb73f3741743a53/CircuitLowerBound.lean#L874) · [Release](https://github.com/danielweis/list-distinctness-circuits/commit/7fbd6a8e2d65aef5a32d35394bb73f3741743a53)

[Later result on decision languages in P](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/README.md)

### 2026-12-14 · [#187 · Superpolynomial \(\mathrm{AC}^{0}[p]\)-Frege lower bounds](https://vaclavrozhon.github.io/TCS500/#187)

Mingkun Xiao with assistance from OpenAI Codex. Yes. For each prime p, Xiao fixes a different modulus q in {2,3}. Theorem 1.1 gives explicit width-three Tseitin contradictions hard at every fixed depth. Negating the clauses gives one polynomial-time constructible DNF family. A short proof of that DNF would give a short refutation by cutting its terms against the input clauses. The modular recurrence is the same in both systems. [Paper](https://arxiv.org/abs/2612.22450v1)

Xiao is the author. Section 6 credits Codex with assistance on auxiliary lemmas, verification and editing. [Attribution](https://arxiv.org/abs/2612.22450v1) The December 14 arXiv submission and the same-day Lean release predate the December 22 lower bound for the pigeonhole principle. [Date evidence](https://arxiv.org/abs/2612.22450v1)

Take b = n + 2 in Section 2. The graph and clauses are enumerable in polynomial time and use Θ(b²) variables, all occurring. Use a term for the falsifying assignment of each clause. Flatten equal adjacent connectives and use De Morgan duality for conjunction. In the disjunction calculus of Section 2.2, merging and nesting expose the inputs of each fixed axiom pattern. Excluded middle, weakening and cuts derive its constant-size propositional skeleton with substituted formulas. Modus ponens becomes a cut. Each width-three clause gives the negation of its corresponding term with bounded overhead. Cutting out the terms one by one leaves the empty disjunction. This costs a polynomial in the written size at depth d + O(1). The public Lean theorems check refutations. The translation from the benchmark’s binary Hilbert syntax is a mathematical argument here, so the Lean total excludes this card.

[Xiao, ModTree.for_every_prime and AtPrime](https://github.com/CAIMEOX/AC0P-Frege/blob/28f4fcd20026866803f4dd465e23a21c1c88f4e0/lean/ModTree/Main.lean#L56) · [Xiao, syntax and inference rules](https://github.com/CAIMEOX/AC0P-Frege/blob/28f4fcd20026866803f4dd465e23a21c1c88f4e0/lean/ModTree/Syntax.lean#L69) · [Claude, Counting Modulo a Prime Gives No Short Proof of the Pigeonhole Principle](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/frege-mod-p-pigeonhole.pdf) · [FregeModP, lower bounds for the pigeonhole principle](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds.lean#L99)

### 2026-12-14 · [#380 · Quantum entropy inequalities beyond strong subadditivity](https://vaclavrozhon.github.io/TCS500/#380)

Xuyang Peng, and Mario Berta, Marco Fanizza and Thomas C. Fraser. Yes. Peng separates the quantum entropy cone from the basic cone on twelve parties. Berta, Fanizza and Fraser give an inequality and a separating vector on five parties. Both results hold for arbitrary finite local dimensions. Either party count suffices. [Paper](https://hexagonmath.org/2612.02058v1)

Peng proves separation on twelve parties. Berta, Fanizza and Fraser give a five-party proof. The earlier 64-party draft in Fanizza’s repository has no byline. [Attribution](https://hexagonmath.org/2612.02058v1) Fanizza’s first public commit of the 64-party draft and Peng’s twelve-party preprint are both dated December 14. The date printed on the working draft is one day earlier. [Date evidence](https://github.com/fanizzamarco/quantum-entropy-cone/commit/e3675812ba1ffcd377b25c31a8718ccca38469da)

Use the common intersection and two differences to pass between submodularity and strong subadditivity on disjoint sets. Weak monotonicity with both conditioning sets empty gives nonnegativity. Changing the logarithm base scales the state vector by a positive constant. The later Lean proof uses 28 parties, which the question also permits.

Lean · 2026-12-22 · The independent 28-party proof by Claude establishes BasicInequalitiesAreIncomplete. The penalized linear form is nonnegative on states, and a table satisfying the basic inequalities gives value −1. The empty-set coordinate is zero. [Proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Main.lean#L16) · [Release](https://github.com/anthropics/crypto-notes/commit/a9d52cd52f439085d5bcb306a8c318cd258878e9)

[First public 64-party draft](https://github.com/fanizzamarco/quantum-entropy-cone/blob/e3675812ba1ffcd377b25c31a8718ccca38469da/Quantum-entropy-64-party-proof.pdf) · [Berta, Fanizza and Fraser, five-party proof and supplement](https://github.com/fanizzamarco/quantum-entropy-cone/tree/paper-v2) · [Berta, Fanizza and Fraser, preprint](https://hexagonmath.org/2612.02554v1) · [Claude, An Inequality for Quantum Entropy beyond Strong Subadditivity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/quantum-entropy-new-inequality.pdf) · [Lean definitions of the quantum and basic cones](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L42)

### 2026-12-15 · [#112 · Planar k-set growth exponent](https://vaclavrozhon.github.io/TCS500/#112)

Qiyuan (Alex) Gu with GPT-6.3 Astra. The exponent is zero. For every ε > 0, Gu bounds the number of k-sets by C(ε) n k^ε uniformly for 1 ≤ k ≤ n/2. This gives every positive exponent in the defining infimum. The uniform dependence on k is essential when k is much smaller than n. [Source](https://hexagonmath.org/2612.02442v1)

Gu credits GPT-6.3 Astra with discovering the proof under his direction and Claude Opus 5.5 with writing the manuscript and Lean formalization. [Attribution](https://hexagonmath.org/2612.02442v1)

Lean · 2026-12-20 · Halving.kSets_upper bounds the number of strictly separable k-sets by C n k^ε for every positive ε and every admissible k. This yields the infimum zero by nonnegativity. The earlier n^(1+ε) estimate alone would not give this dependence on k. [Proof](https://github.com/FireflySentinel/halving-lines/blob/50571f0146767ca3bb9b7999b49c0da9063f89b6/lean/Halving/KSets.lean#L267) · [Date](https://github.com/FireflySentinel/halving-lines/commit/50571f0146767ca3bb9b7999b49c0da9063f89b6)

### 2026-12-18 · [#167 · Black-box conversion to dominant-strategy truthfulness without expected-welfare loss](https://vaclavrozhon.github.io/TCS500/#167)

Kiarash Banihashem, MohammadTaghi Hajiaghayi and Brendan Lucier with GPT Astra. No. Theorem 1 forces a positive expected welfare loss even for independent uniform values in {1/2, 1} and deterministic binary allocation oracles. It allows a simulator to discard parts of an observed allocation and bounds only the average number of queries over the prior. Returning an observed allocation unchanged with polynomial cost on every profile would meet both weaker restrictions, contradicting the theorem. [Source](https://arxiv.org/abs/2612.35189v1)

The authors describe directing the work and checking the arguments developed with GPT Astra. Their paper links the formal proof archive. [Attribution](https://arxiv.org/abs/2612.35189v1)

Lean · 2026-12-18 · Downward/Adaptive.lean sets out the adaptive oracle model. Downward/Paper/Completion.lean proves theorem1 and corollary1. The two-value binary instances are valid inputs here, and a per-profile polynomial bound implies the prior-averaged bound in the archive. [Proof](https://github.com/kbanihashem/dsic-lean/blob/05b4ed2bdf2a85f12cc82806c71a31b1f282fa68/DownwardPaper.zip) · [Date](https://github.com/kbanihashem/dsic-lean/commit/05b4ed2bdf2a85f12cc82806c71a31b1f282fa68)

### 2026-12-18 · [#55 · Polynomial mixing of critical three-dimensional Ising dynamics](https://vaclavrozhon.github.io/TCS500/#55)

Dave Goel with Claude, ChatGPT and Gemini. Yes. Goel gives a polynomial inverse spectral gap at the cubic-lattice critical point, including free boxes and zero field. Dividing the rate-one-per-site generator by L³ gives the discrete random-site kernel minus the identity. That kernel averages conditional-expectation projections, so its spectrum is nonnegative. The log inverse minimum Gibbs mass is O(L³). The gap bound therefore gives polynomial worst-start mixing in individual updates. [Source](https://zenodo.org/records/25374729)

Goel reports that the models carried out most of the work under his supervision. The proof uses a static estimate of Tzu Chen Huang. [Attribution](https://hexagonmath.org/2612.04548v2)

The [static input](https://hexagonmath.org/2612.02399v1) is Huang’s Corollary 14.7. The [formalization described by Goel](https://hexagonmath.org/2612.04548v2) assumes the static estimate. The paper supplies a mathematical resolution using that result. The public Lean count excludes this conditional verification.

### 2026-12-20 · [#236 · Text-to-pattern Hamming distances below the square-root barrier](https://vaclavrozhon.github.io/TCS500/#236)

Nick Fischer, Ce Jin, Adam Polak and Przemysław Uznański with ChatGPT Astra 6. Yes. A deterministic word-RAM algorithm computes all exact distances in time O(n^(3/2−ε)). Grouping consecutive starts into blocks of m uses O(n/m) overlapping texts of length at most 2m. This gives O(n m^(1/2−ε)) for arbitrary pattern lengths. Deterministic correctness suffices for the Las Vegas requirement. [Source](https://arxiv.org/abs/2612.33667v1)

The authors report independently prompting ChatGPT Astra 6 and obtaining different proofs. The later public Lean proof is credited separately. [Attribution](https://arxiv.org/abs/2612.33667v1)

Lean · 2026-12-23 · Prove2Me marks TCS500.Atlas.TCS7367 proved by cecece. This is the benchmark target TCS500.Full.D.hammingAlign, which requires all exact alignments and a fixed power saving in the pattern length. [Proof](https://prove2.me/theorems/5e6abf4d-4a8c-52b4-9851-4342f82de7d4) · [Date](https://prove2.me/missions/TCS500_%23236_%C2%B7_Text-to-pattern_Hamming_distances_below_the_square-root_barrier) · [Solver history](https://prove2.me/users/cecece-a37db5cc-5277-43c0-8b43-a411de28dbde?tab=theorems)

### 2026-12-20 · [#494 · Seese’s conjecture](https://vaclavrozhon.github.io/TCS500/#494)

Sebastian Siebertz with OpenAI Codex. Yes. Corollary 2 applies to arbitrary classes of finite graphs and ordinary vertex-set MSO. If clique-width is unbounded, a fixed MSO transduction produces every finite graph. Pulling sentences back would then decide the finite-graph MSO problem. Deciding universal truth and deciding satisfiability on the class are equivalent by negation. [Paper](https://zenodo.org/records/25441719)

Siebertz describes his approach and credits Codex with the activation orders and details of the argument. [Attribution](https://github.com/sebastian-siebertz/seeses-conjecture/blob/v1.0.0/paper/Seeses-Conjecture.pdf) Zenodo dates the archived first release, including the paper and verification files, to December 20. [Date evidence](https://zenodo.org/records/25441719)

The Lean declaration finite_corollary_from_literature assumes the square-exclusion input of Dreier, Mählmann and Toruńczyk and undecidability for all finite graphs. The paper invokes these published results. The conditional formalization stays outside the Lean count.

[Conditional Lean corollary](https://github.com/sebastian-siebertz/seeses-conjecture/blob/v1.0.0/Seese/FiniteCorollary.lean#L10) · [Verification guide and literature inputs](https://github.com/sebastian-siebertz/seeses-conjecture/blob/v1.0.0/VERIFICATION.md)

### 2026-12-22 · [#287 · Decidability of PL four-sphere recognition](https://vaclavrozhon.github.io/TCS500/#287)

Claude (Anthropic). No. Theorem 1.1 turns a word in a fixed finitely presented group into a triangulated homology four-sphere. A trivial word gives the standard PL sphere. Otherwise the fundamental group contains a free subgroup of rank two. A recognizer on the promised inputs would decide an unsolvable word problem. [Paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/four-sphere-recognition-undecidable.pdf)

The paper names Claude as author. Anthropic published the manuscript and Lean project together. [Attribution](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/README.md) The December 22 repository commit contains the paper and accompanying Lean development. The commit date serves as a proxy for publication. [Date evidence](https://github.com/anthropics/crypto-notes/commit/a9d52cd52f439085d5bcb306a8c318cd258878e9)

The earlier topological result alone leaves open whether every positive instance of its reduction is PL standard. Here the positive branch is explicitly PL standard. The reduction only needs connected inputs, which are included in the promise.

Lean · 2026-12-22 · The first part of sphere_unrecognizable rules out a PL recognizer for the standard four-sphere. The finite face set and the list of facets are computably interconvertible. [Proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L99) · [Release](https://github.com/anthropics/crypto-notes/commit/a9d52cd52f439085d5bcb306a8c318cd258878e9)

[Lean project and verification instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/README.md) · [FourSphere, statement and input representation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L46) · [MacManus and Vankov, earlier topological recognition result](https://arxiv.org/abs/2612.23192v1)

### 2026-12-22 · [#381 · KRW formula-size conjecture with constant loss](https://vaclavrozhon.github.io/TCS500/#381)

Claude (Anthropic). No. For infinitely many outer arities m, Theorem 1.1 gives a nonconstant inner function for which every outer function adds at most εm to log formula size. A hardest outer function has log size at least m − o(m). For fixed ε below one, the ratio of the composed leaf size to the product therefore tends to zero along a subsequence. [Paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tight-krw-conjecture-false.pdf)

The paper names Claude as author. Anthropic published the manuscript and Lean project together. [Attribution](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/README.md) The December 22 repository commit contains the paper and accompanying Lean development. The commit date serves as a proxy for publication. [Date evidence](https://github.com/anthropics/crypto-notes/commit/a9d52cd52f439085d5bcb306a8c318cd258878e9)

Swapping the names of the inner and outer functions aligns the block convention. The conclusion concerns De Morgan leaf size. It leaves weaker forms of the composition conjecture separate.

Lean · 2026-12-22 · Specialize tight_forms_are_false to logSize and total functions with c = 0. An absolute multiplicative lower bound would give precisely the forbidden constant additive loss after taking logarithms. [Proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Tight.lean#L79) · [Release](https://github.com/anthropics/crypto-notes/commit/a9d52cd52f439085d5bcb306a8c318cd258878e9)

[Lean project and verification instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/README.md) · [KRW, formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Statements.lean#L35) · [KRW, size and composition conventions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Definitions.lean#L47) · [Ari and Mauricio Karchmer, a later counterexample](https://arxiv.org/abs/2612.41222v1)

### 2026-12-22 · [#474 · Word problem for the S-combinator](https://vaclavrozhon.github.io/TCS500/#474)

Yixuan Sun. Yes. Sun gives a terminating algorithm for conversion of any two finite closed S-terms. It searches for a common reduct or a finite disagreement. It also handles terms without a head normal form. The equivalence tested is conversion by steps in either direction at arbitrary positions. [Source](https://arxiv.org/abs/2612.37850v1)

Lean · 2026-12-22 · RTA97.correct proves the Boolean decision procedure correct for Converts, the finite undirected closure of context-closed S reduction. The input type has only S and binary application. [Proof](https://github.com/Lampese/s-word-problem/blob/4aa10cc30c7fca2a797fa5616b51addad2a63b6a/SC/Answer97.lean#L58) · [Date](https://github.com/Lampese/s-word-problem/commit/4aa10cc30c7fca2a797fa5616b51addad2a63b6a)

### 2026-12-23 · [#406 · Nearly quadratic oracle complexity for convex-body volume](https://vaclavrozhon.github.io/TCS500/#406)

Qian Peng and Peiwei Wu. No. At relative error 1/10 and success probability 2/3, Peng and Wu require Ω(n^(5/2)/log² n) membership queries in worst-case expectation. Scaling their hard bodies to unit inner radius gives outer radius O(√n), within the promise for a = 1 for large n. This rules out n² times any fixed power of log n. [Source](https://zenodo.org/records/25539610)

The authors describe leading the project with Antigravity and Codex assisting in proof exploration, checks and writing. [Attribution](https://zenodo.org/records/25539610)

The later [nearly cubic lower bound](https://hexagonmath.org/2612.07645v1) strengthens the conclusion. We use the earlier result for the date. Its Lean companion covers parts of the lower-bound argument.

### 2026-12-25 · [#172 · Planar graphs from local neighborhoods](https://vaclavrozhon.github.io/TCS500/#172)

ryo (Prove2Me). Yes. The same multiset of rooted balls at a radius depending only on ε guarantees a bijection with at most εn edge disagreements. The proved statement preserves multiplicities, permits unbounded degrees and lets the final vertex matching differ from the matching of rooted balls. [Source](https://prove2.me/theorems/eb6ca652-925d-5dea-8239-14d4aad4f01d)

Lean · 2026-12-25 · The verified target TCS500.Atlas.TCS4376 is TCS500.Full.D.planarLocal. It counts unordered edge discrepancies once and quantifies over all finite simple planar graphs. [Proof](https://prove2.me/theorems/eb6ca652-925d-5dea-8239-14d4aad4f01d) · [Date](https://prove2.me/missions/TCS500_%23172_%C2%B7_Planar_graphs_from_local_neighborhoods) · [Solver history](https://prove2.me/users/ryo-7c706804-fef5-4473-82fb-912871e8dbf1?tab=theorems&page=4)

### 2026-12-25 · [#347 · Linear-in-state-count symmetric Markov-chain identity testing](https://vaclavrozhon.github.io/TCS500/#347)

ryo (Prove2Me). Yes. The proved statement gives a single tester with at most ⌈Cn/ε⌉ transitions of one trajectory. Its guarantees hold from every starting state, even for reducible symmetric chains. Separation uses the spectral radius of the entrywise geometric mean. [Source](https://prove2.me/theorems/1541a961-33aa-5caa-a212-2ad9121fa14d)

Lean · 2026-12-25 · The verified target TCS500.Atlas.TCS3906 is TCS500.Full.D.markovIdentity. Its trajectory has the Markov product law from a fixed start, without resets or a stationary-start assumption. [Proof](https://prove2.me/theorems/1541a961-33aa-5caa-a212-2ad9121fa14d) · [Date](https://prove2.me/missions/TCS500_%23347_%C2%B7_Linear-in-state-count_symmetric_Markov-chain_identity_testing) · [Solver history](https://prove2.me/users/ryo-7c706804-fef5-4473-82fb-912871e8dbf1?tab=theorems&page=4)

### 2026-12-26 · [#160 · Stationary-start cover-time lower bound](https://vaclavrozhon.github.io/TCS500/#160)

Václav Rozhoň with OpenAI Codex (GPT-6). Yes. For an irreducible reversible chain started in stationarity, the paper gives E[C] ≥ (n−1) Hₙ₋₁ / W, where W is the stationary probability that a step changes state. Since 0 < W ≤ 1 this implies the requested bound. Section O.34 reports a full local Lean check. The public Prove2Me proof still has two outstanding numerical certificates. [Source](https://hexagonmath.org/2612.08277v1)

Rozhoň directed the project. The provenance statement credits Codex with the mathematical argument, arithmetic checks, Lean proofs and manuscript. [Attribution](https://hexagonmath.org/2612.08277v1)

The paper reports a local proof of Atlas500.GroupC.TCS7480 for all orders. The [public target](https://prove2.me/theorems/5c4a252c-659e-5212-96fa-19fcb0d1c2b7) remains open. The outstanding checks cover [orders 27–59](https://prove2.me/theorems/0d663a9e-71fb-5285-9841-51d09568b858) and [the numerical band for 43–148](https://prove2.me/theorems/16294dcc-ccd1-56d0-997c-df93c3eec96d). The paper counts on the solution timeline. A public Lean badge awaits the complete proof.

## Verification updates

The proof for [#477](https://vaclavrozhon.github.io/TCS500/#477) was already counted. A local port of the [Voronoi proof](https://github.com/mglisse/math/blob/83a9a0769d3ca5e15894bad9bd0303851e66d8a8/voronoi-lines/TCS0417.lean#L121) checked against `Atlas500.B.tcs0417` on Lean 4.33.1 with only the three standard axioms. The [Prove2Me submission](https://prove2.me/submissions/42d7dd8b-6990-4572-ad68-b25cccaa2ac7) exceeded the file size limit before compilation. Its mission remains open.

The five uncertain assessments remain unchanged. The outstanding issues concern [#77](https://vaclavrozhon.github.io/TCS500/#77) and the bridge-presentation argument, [#101](https://vaclavrozhon.github.io/TCS500/#101) and effective auxiliary-alphabet bounds, [#277](https://vaclavrozhon.github.io/TCS500/#277) and the disputed code construction, [#284](https://vaclavrozhon.github.io/TCS500/#284) and computable parameter dependence, and [#500](https://vaclavrozhon.github.io/TCS500/#500) and unrestricted polynomial-size classical readout.

## Related results that leave the question open

**[#37 · Sorting \(X + Y\)](https://vaclavrozhon.github.io/TCS500/#37)**
Okechukwu gives an always-correct algorithm with expected quadratic time on a word RAM. The question requires a deterministic worst-case quadratic bound for the specified real RAM. Mundhra’s Theorem 2.11 needs a quadratic bound on all pointer advances. Its displayed telescoping step drops nonnegative terms to obtain an upper bound. Row monotonicity alone does not justify that step. Fredman’s comparison bound and the available decision-tree results leave the uniform real-RAM running time unresolved. [Source](https://hexagonmath.org/2612.09112v1)

**[#62 · Constant-factor universally truthful auctions for submodular bidders](https://vaclavrozhon.github.io/TCS500/#62)**
The new lower bound for universally truthful auctions uses XOS valuations. The construction permits violations of diminishing returns. The authors explicitly leave the guarantee for submodular bidders open. [Source](https://hexagonmath.org/2612.08360v1)

**[#132 · Constant-factor truthful subadditive combinatorial auctions](https://vaclavrozhon.github.io/TCS500/#132)**
Lin, Shi and Xie exclude a constant guarantee for universally truthful auctions even on XOS inputs. Their argument fixes the random draw before imposing truthfulness. The card requires truthfulness only in expectation, so the lower bound does not apply. [Source](https://hexagonmath.org/2612.08360v1)

**[#140 · Frankl's union-closed sets conjecture](https://vaclavrozhon.github.io/TCS500/#140)**
Long proves that Frankl’s conjecture implies a sharp characterization of the equality case. The argument assumes the general frequency bound asked for here. [Source](https://hexagonmath.org/2612.06645v2)

**[#157 · Polylogarithmic approximation for Directed Steiner Tree](https://vaclavrozhon.github.io/TCS500/#157)**
Theorem 1 excludes deterministic polynomial-time polylogarithmic approximation under the Satisfiability Hypothesis. This question permits randomized algorithms and asks for an unconditional answer. [Source](https://arxiv.org/abs/2612.31515v1)

**[#171 · Binary codes beyond the Gilbert–Varshamov bound](https://vaclavrozhon.github.io/TCS500/#171)**
The improvement multiplies the guaranteed number of codewords by a factor of order n. After taking log₂ and dividing by n this gain is O(log n / n). The card requires a fixed positive asymptotic rate gain. [Source](https://arxiv.org/abs/2612.33935v1)

**[#233 · Exact directed maximum flow in \(O((m+n) \operatorname{polylog} n)\) time](https://vaclavrozhon.github.io/TCS500/#233)**
The new deterministic algorithm takes O(n) + m^(1+o(1)) arithmetic operations and comparisons. A subpolynomial overhead can exceed every fixed power of log n. The question also specifies word-RAM costs. [Source](https://hexagonmath.org/2612.06531v1)

**[#276 · Computability of graph Shannon capacity](https://vaclavrozhon.github.io/TCS500/#276)**
The undecidability result concerns attainment at a finite strong power when the capacity is supplied exactly. It leaves open whether the capacity itself can be approximated to any requested additive accuracy. [Source](https://hexagonmath.org/2612.07224v1)

**[#301 · Edge-exchange Gray codes for directed spanning trees](https://vaclavrozhon.github.io/TCS500/#301)**
The pivot-exchange listing covers spanning trees of undirected graphs. Orienting those trees from a root gives both directions of each available edge as options. An arbitrary directed graph can forbid just one direction, and the general arborescence question remains. [Source](https://github.com/jamesyc/proofs/tree/bb8bc80b4766320822216a3e4e48522676612a90/PivotGray)

**[#304 · Log-log amortized decrease-key in standard pairing heaps](https://vaclavrozhon.github.io/TCS500/#304)**
The abstract announces O(log log n) for decrease-key. Section 1 explicitly defers its proof to the full version. Theorem 5.16 and the conclusion of v1 establish O((log log n)² log log log n). The announced bound is still awaiting a public proof in the sources reviewed. [Source](https://arxiv.org/abs/2612.27212v1)

**[#340 · Worst-case logarithmic dynamic planar convex hulls](https://vaclavrozhon.github.io/TCS500/#340)**
The dynamic hull has linear space and logarithmic worst-case query time. Its insertion and deletion bounds are amortized. The card requires a logarithmic bound on each update. [Source](https://github.com/sxlxc/dch/tree/5d76302261dd6f31db6a94add45b697c32ca15a0)

**[#357 · Near-linear-time exact Euclidean minimum spanning trees](https://vaclavrozhon.github.io/TCS500/#357)**
Theorem 1 gives a Las Vegas algorithm for three dimensions in O(n log²⁵ n) expected time. The question requires deterministic worst-case bounds in every fixed dimension at least three. [Source](https://arxiv.org/abs/2612.39536v1)

**[#372 · Explicit binary codes with efficient list decoding up to capacity](https://vaclavrozhon.github.io/TCS500/#372)**
The field size is constant in block length but can grow with the gap to capacity. Choosing characteristic two still allows extension fields. The question fixes the alphabet at two symbols throughout. [Source](https://arxiv.org/abs/2612.40389v1)
