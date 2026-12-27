# TCS500 solution review · December 27, 2026

Nine additional questions have likely public solutions. This brings the total from 121 to **130 of 500 (26%)**. Six of the nine have a documented Lean proof, bringing that count to **52**. Four answers are dated December 15–20 and five are dated December 21–27. The 500 questions, their numbering, their statements and the January 1 cutoff are unchanged.

The [Prove2Me collection](https://prove2.me/collections/tcs500-benchmark) lists 478 missions, with nine completed and 469 open. Three completed missions add answers here, [#172](https://vaclavrozhon.github.io/TCS500/#172), [#236](https://vaclavrozhon.github.io/TCS500/#236) and [#347](https://vaclavrozhon.github.io/TCS500/#347). The previous review already counted #35, #41, #74, #269, #350 and #385. The 22 questions without missions remain in the benchmark. One of them, #112, has a public Lean proof elsewhere.

The review compares the published targets with papers, public proof sources, Palomar records and Prove2Me verdicts. Dates use the earliest matching evidence located, including arXiv submission dates and dated repository commits as proxies. A later formalization adds no second solution. The Lean count reflects public proof evidence. This review did not rerun the six new proofs locally.

## Newly documented answers

### 2026-12-15 · [#112 · Planar k-set growth exponent](https://vaclavrozhon.github.io/TCS500/#112)

Qiyuan (Alex) Gu with GPT-6.3 Astra. The exponent is zero. For every ε > 0, Gu bounds the number of k-sets by C(ε) n k^ε uniformly for 1 ≤ k ≤ n/2. This gives every positive exponent in the defining infimum. The uniform dependence on k is essential when k is much smaller than n. [Source](https://hexagonmath.org/2612.02442v1)

Gu credits GPT-6.3 Astra with discovering the proof under his direction and Claude Opus 5.5 with writing the manuscript and Lean formalization. [Attribution](https://hexagonmath.org/2612.02442v1)

Lean · 2026-12-20 · Halving.kSets_upper bounds the number of strictly separable k-sets by C n k^ε for every positive ε and every admissible k. This yields the infimum zero by nonnegativity. The earlier n^(1+ε) estimate alone would not give this dependence on k. [Proof](https://github.com/FireflySentinel/halving-lines/blob/50571f0146767ca3bb9b7999b49c0da9063f89b6/lean/Halving/KSets.lean#L267) · [Date](https://github.com/FireflySentinel/halving-lines/commit/50571f0146767ca3bb9b7999b49c0da9063f89b6)

### 2026-12-18 · [#55 · Polynomial mixing of critical three-dimensional Ising dynamics](https://vaclavrozhon.github.io/TCS500/#55)

Dave Goel with Claude, ChatGPT and Gemini. Yes. Goel gives a polynomial inverse spectral gap at the cubic-lattice critical point, including free boxes and zero field. Dividing the rate-one-per-site generator by L³ gives the discrete random-site kernel minus the identity. That kernel averages conditional-expectation projections, so its spectrum is nonnegative. The log inverse minimum Gibbs mass is O(L³). The gap bound therefore gives polynomial worst-start mixing in individual updates. [Source](https://zenodo.org/records/25374729)

Goel reports that the models carried out most of the work under his supervision. The proof uses a static estimate of Tzu Chen Huang. [Attribution](https://hexagonmath.org/2612.04548v2)

The [static input](https://hexagonmath.org/2612.02399v1) is Huang’s Corollary 14.7. The [formalization described by Goel](https://hexagonmath.org/2612.04548v2) assumes the static estimate. The paper supplies a mathematical resolution using that result. The public Lean count excludes this conditional verification.

### 2026-12-18 · [#167 · Black-box conversion to dominant-strategy truthfulness without expected-welfare loss](https://vaclavrozhon.github.io/TCS500/#167)

Kiarash Banihashem, MohammadTaghi Hajiaghayi and Brendan Lucier with GPT Astra. No. Theorem 1 forces a positive expected welfare loss even for independent uniform values in {1/2, 1} and deterministic binary allocation oracles. It allows a simulator to discard parts of an observed allocation and bounds only the average number of queries over the prior. Returning an observed allocation unchanged with polynomial cost on every profile would meet both weaker restrictions, contradicting the theorem. [Source](https://arxiv.org/abs/2612.35189v1)

The authors describe directing the work and checking the arguments developed with GPT Astra. Their paper links the formal proof archive. [Attribution](https://arxiv.org/abs/2612.35189v1)

Lean · 2026-12-18 · Downward/Adaptive.lean sets out the adaptive oracle model. Downward/Paper/Completion.lean proves theorem1 and corollary1. The two-value binary instances are valid inputs here, and a per-profile polynomial bound implies the prior-averaged bound in the archive. [Proof](https://github.com/kbanihashem/dsic-lean/blob/05b4ed2bdf2a85f12cc82806c71a31b1f282fa68/DownwardPaper.zip) · [Date](https://github.com/kbanihashem/dsic-lean/commit/05b4ed2bdf2a85f12cc82806c71a31b1f282fa68)

### 2026-12-20 · [#236 · Text-to-pattern Hamming distances below the square-root barrier](https://vaclavrozhon.github.io/TCS500/#236)

Nick Fischer, Ce Jin, Adam Polak and Przemysław Uznański with ChatGPT Astra 6. Yes. A deterministic word-RAM algorithm computes all exact distances in time O(n^(3/2−ε)). Grouping consecutive starts into blocks of m uses O(n/m) overlapping texts of length at most 2m. This gives O(n m^(1/2−ε)) for arbitrary pattern lengths. Deterministic correctness suffices for the Las Vegas requirement. [Source](https://arxiv.org/abs/2612.33667v1)

The authors report independently prompting ChatGPT Astra 6 and obtaining different proofs. The later public Lean proof is credited separately. [Attribution](https://arxiv.org/abs/2612.33667v1)

Lean · 2026-12-23 · Prove2Me marks TCS500.Atlas.TCS7367 proved by cecece. This is the benchmark target TCS500.Full.D.hammingAlign, which requires all exact alignments and a fixed power saving in the pattern length. [Proof](https://prove2.me/theorems/5e6abf4d-4a8c-52b4-9851-4342f82de7d4) · [Date](https://prove2.me/missions/TCS500_%23236_%C2%B7_Text-to-pattern_Hamming_distances_below_the_square-root_barrier) · [Solver history](https://prove2.me/users/cecece-a37db5cc-5277-43c0-8b43-a411de28dbde?tab=theorems)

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
