# TCS500 solution review · December 20, 2026

This update adds 19 likely public solutions to the previous 102. Seven of the 19 have documented Lean proofs. The timeline now contains 121 of 500 problems (24.2%), including 46 with Lean proofs. Fourteen of these answers are dated December 14–20. Five are from December 12–13. A paper and a later formalization count once.

The review compared the benchmark with GitHub submissions, the Prove2Me collection, Palomar registrations, arXiv and Hexagon papers, and public proof repositories. The date is the earliest matching evidence found. A dated preprint submission or repository commit can serve as a proxy. The public-solution assessment is an editorial judgment. A Lean entry denotes an available formal proof. Local kernel replay is identified explicitly.

## Newly documented answers

### 2026-12-12 · [#34 · Conjunctive-query containment under bag semantics](https://vaclavrozhon.github.io/TCS500/#34)

Ruiyang Chen. No. Containment is undecidable already for Boolean queries, where the answer is the multiplicity of the empty output tuple. Such queries are allowed on this card, so a decider here would solve that restricted problem. Reijo Jaakkola also supplied a direct Lean proof against the benchmark machine model. [Source](https://github.com/Crykkkk/math/blob/3075afae29b43fb649e9905bd6183f7265a6246b/preprints/bag-containment/paper.pdf) · [Jaakkola’s direct proof](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/8fc5b8b906334d809d98173125695b61a042a1ed/cqc-lean/CQC/Final/Main.lean#L43)

Amplify.main includes completeness for Boolean bag containment. The TCS500 review also compiled Jaakkola’s CQC.not_bagContainment on Lean 4.37.0-rc2 and replayed the 53 modules including the final type check. The result uses only propext, Classical.choice and Quot.sound. [Lean proof](https://github.com/Crykkkk/math/blob/3075afae29b43fb649e9905bd6183f7265a6246b/supplements/entropy/lean/Amplify/Complete.lean#L26)

### 2026-12-12 · [#241 · Decidability of unconditional entropy inequalities](https://vaclavrozhon.github.io/TCS500/#241)

Ruiyang Chen. No. A machine and its input can be encoded in one homogeneous inequality with integer coefficients. The inequality holds for all joint laws of finite-valued variables exactly when the computation does not halt. Integer coefficients are a special case of the allowed rational coefficients. No conditional premises are needed. [Source](https://github.com/Crykkkk/math/blob/3075afae29b43fb649e9905bd6183f7265a6246b/preprints/bag-containment/paper.pdf)

Amplify.entropy_complete establishes co-r.e.-completeness for EncodedInequality.Valid. The integer tests suffice for the negative result with rational input. [Lean proof](https://github.com/Crykkkk/math/blob/3075afae29b43fb649e9905bd6183f7265a6246b/supplements/entropy/lean/Amplify/Complete.lean#L23)

### 2026-12-12 · [#448 · Recursive teaching dimension conjecture](https://vaclavrozhon.github.io/TCS500/#448)

Zhengbin Chen, Yunsen Liang and Xinyu Wang. No. For arbitrarily large VC dimension d, every concept in the constructed finite class needs at least a constant times d² labeled examples to distinguish it. Even the first step of recursive teaching therefore exceeds any universal linear bound. [Source](https://arxiv.org/abs/2612.20212v1)

Fabricio Benevides, Arthur da Cunha, Allen Ibiapina and Rafael Fernandes Moura give a separate formal construction. Every concept requires quadratically many examples. The earlier paper is credited separately. [Lean proof](https://github.com/ArthurWalraven/quadratic-no-clash-teaching/blob/390bdb0f2e65104ff21b48f1a8429ed73cb2dcec/Quadratic.lean#L18)

### 2026-12-13 · [#4 · Skolem problem](https://vaclavrozhon.github.io/TCS500/#4)

Levent Alpöge, an anonymous collaborator and Claude. Yes. One computable procedure decides whether an integer recurrence ever vanishes, with no bound on its order and no restriction on repeated roots. Reverse the coefficient list to match recStep, keep the initial values in order and reject malformed inputs before running the procedure. The same proof gives a finite description of the entire zero set. [Source](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html#SkolemProblemProved)

SkolemProblemProof.theoremProved includes SkolemDecidable. Andrew Sutherland reports that all statement comparisons and kernel checks for this target passed on the original release. The linked file is the readable edition. [Lean proof](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/03-effective-mordell-skolem-ridout/src/Statements/SkolemProblemProved.lean)

### 2026-12-13 · [#313 · Linear non-redundancy for the BCK predicate](https://vaclavrozhon.github.io/TCS500/#313)

a1gaoshanlaiyige. No. There are instances on n variables with order n log n / log log n constraints, each with a private witness. Removing any one constraint admits its witness as a new solution. The predicate consists of exactly the five nonidentity permutations on the card. [Source](https://github.com/a1gaoshanlaiyige/bck-nonredundancy/blob/690fc55ba8ea65151879bbd76f1f1ee1ec91ff0f/bck-is-not-linear.md)

The all_large_strong integer bound gives an unbounded ratio of indispensable constraints to variables. The December 16 formalization also gives the asymptotic constants. [Lean proof](https://github.com/a1gaoshanlaiyige/bck-nonredundancy/blob/220504b0ffce7c69818164b97cac07d4a76c7921/LogBound.lean#L271)

### 2026-12-14 · [#146 · Single-exponential dependence on dimension for integer programming](https://vaclavrozhon.github.io/TCS500/#146)

Divesh Aggarwal and Aditya Morolia, and independently Jason Luo. Yes. Aggarwal and Morolia give a deterministic algorithm with single-exponential dependence on dimension. Luo’s mixed-integer algorithm also gives the stated bit bound by declaring every variable integral and using the feasibility case. Neither requires bounded coefficients beyond the input encoding. [Source](https://hexagonmath.org/2612.01866v1) · [Luo’s algorithm](https://arxiv.org/abs/2612.22721v1)

### 2026-12-14 · [#156 · Polynomial kernel for Edge Multiway Cut](https://vaclavrozhon.github.io/TCS500/#156)

Zimo Sheng and Mingyu Xiao. Yes. Theorem 1.2 gives a deterministic polynomial-time reduction to Edge Multiway Cut with O(k⁶) vertices and edges, independent of the number of terminals. Relabeling the vertices and capping the deletion budget by the edge count gives polynomial encoding length. A deterministic kernel succeeds on every random tape. [Source](https://arxiv.org/abs/2612.22821v1)

### 2026-12-14 · [#311 · Positive-rate binary codes against adversarial deletions](https://vaclavrozhon.github.io/TCS500/#311)

Rikuya Hamai. The threshold is √2 − 1. Hamai proves subexponential code size even at the threshold, with the deletion budget rounded down. The earlier construction of Bukh, Guruswami and Håstad gives positive rate for every strictly smaller fraction. Together these identify the supremum exactly. [Source](https://arxiv.org/abs/2612.22047v1) · [Earlier construction](https://arxiv.org/abs/1507.01719)

### 2026-12-14 · [#385 · Wait-free exact FIFO queues in Common$_{2}$](https://vaclavrozhon.github.io/TCS500/#385)

Laxman Dhulipala, Matěj Kripner and Goran Žužić. Yes. For n processes, a deterministic algorithm implements an exact wait-free queue with O(n) steps per call using registers and test-and-set bits. Any process can enqueue or dequeue. The order of overlapping calls may depend on later events, as ordinary linearizability permits. Toru Tanaka also supplies a direct proof against the TCS500 declaration. [Source](https://arxiv.org/abs/2612.22825v1) · [Tanaka’s proof](https://hexagonmath.org/2612.02981v1)

The arXiv ancillary package proves common2 and the fixed-process implementation. A second proof, CommonTwoCheck.solves, directly targets AtlasA.Shared.TCS3416. Palomar verifies Tanaka’s standalone queue construction. [Lean proof](https://arxiv.org/src/2612.22825v1/anc/lean.zip)

### 2026-12-14 · [#477 · Near-quadratic Voronoi complexity of lines in three dimensions](https://vaclavrozhon.github.io/TCS500/#477)

GPT-6.3-Astra, published by Marc Glisse. Yes. For every ε > 0 the number of connected components of exact nearest-line strata is $O_\varepsilon(n^{2+\varepsilon})$, including unbounded components. The proof covers arbitrary lines. The benchmark comparison maps its representatives injectively into the counted features, so imposing regularity preserves the bound. [Source](https://github.com/mglisse/math/blob/83a9a0769d3ca5e15894bad9bd0303851e66d8a8/voronoi-lines/README.md)

Atlas500.B.tcs0417_yes uses the benchmark module GroupB.Continuous unchanged and derives its conclusion from Voronoi.line_voronoi_upper. We compared the source against the statement without running a local replay. [Lean proof](https://github.com/mglisse/math/blob/83a9a0769d3ca5e15894bad9bd0303851e66d8a8/voronoi-lines/TCS0417.lean#L121)

### 2026-12-14 · [#496 · First-order convergence to local minimax optima](https://vaclavrozhon.github.io/TCS500/#496)

Yixuan Chen, Kangning Cui, Jeonseong Kim and Wei Tang. Yes. Theorem 10 gives a deterministic gradient method with the supplied Lipschitz bound. Every convergent run ends at a strict local minimax point and every such point attracts a neighborhood. Each round produces two iterates with finitely many gradient queries and arithmetic operations. This is stronger than the almost-everywhere requirement. [Source](https://arxiv.org/abs/2612.22308v1)

### 2026-12-15 · [#356 · Linear bound in the flatness theorem](https://vaclavrozhon.github.io/TCS500/#356)

Zhao Song and Xinzhi Zhang. Yes. The classical flatness theorem in this paper gives width at most 2n for a convex body whose interior contains no lattice point. This is the linear bound requested here. Wang and Xue give a second proof with the sharper upper bound 2n/(n+1)^(1/n). [Source](https://arxiv.org/abs/2612.24261v1) · [Wang and Xue](https://arxiv.org/abs/2612.28987v1)

### 2026-12-15 · [#438 · Fixed-accuracy proper online reinforcement learning with spanning capacity](https://vaclavrozhon.github.io/TCS500/#438)

Gaoyuan Li, Yunsen Liang, Hongqi Shan and Xinyu Wang. No. At error 0.01 and failure probability 1/3, Corollary 1 gives families requiring H raised to a power of order log H / log log H episodes. They use binary actions, spanning capacity at most H and at most 2^H policies. The proposed polynomial would be only polynomial in H on these instances. [Source](https://arxiv.org/abs/2612.24588v1)

### 2026-12-15 · [#478 · Uniform convergence under Dobrushin dependence](https://vaclavrozhon.github.io/TCS500/#478)

Zhengbin Chen, Yunsen Liang and Xinyu Wang. Yes. Theorem 1.1 uses total variation, the maximum incoming row sum, a common marginal and measurability of the uniform deviation on the full product space. It proves the stated VC bound with a constant proportional to 1/√(1−a), without a factor depending on the class size. [Source](https://arxiv.org/abs/2612.24970v1)

### 2026-12-16 · [#234 · Logarithmic randomized online labeling](https://vaclavrozhon.github.io/TCS500/#234)

Michael A. Bender, Alex Conway, Hanna Komlós, Michal Koucký, William Kuszmaul and Michael E. Saks. Yes. Set the slack parameter in Theorem 1 to one. Starting empty, at most n items occupy 2n slots and the expected amortized movement cost is O(log n) per insertion or deletion against a fixed update sequence. Charging a constant for the update itself preserves the claimed total bound. [Source](https://hexagonmath.org/2612.02563v1)

### 2026-12-16 · [#464 · Satisfiability with two variables and one transitive relation](https://vaclavrozhon.github.io/TCS500/#464)

Jakub Michaliszyn. Yes. The paper decides unrestricted satisfiability in double-exponential space for two variables with equality and one designated transitive relation. Its undecidability result requires access to a relation together with its exact reflexive transitive closure, which this card does not provide. [Source](https://arxiv.org/abs/2612.26503v1)

### 2026-12-16 · [#498 · Optimal exponent for sequential binary calibration](https://vaclavrozhon.github.io/TCS500/#498)

Zhen Zou. Section 6.3 gives an answer within 0.01. Put t = 2^8192 and let F(t) be the finite rational linear-program optimum defined there. Then (⌊log₂ F(t)⌋ + 51)/8192 has error at most 51/8192. Section 2 allows a preannounced finite prediction grid. The formula is finite but impractical to evaluate. [Source](https://arxiv.org/abs/2612.26869v1) · [Partial formalization](https://github.com/aSleepyTree/sequential-calibration-exponent)

For the adaptive game, Section 2 shows that announcing a finite grid leaves the infimum unchanged. Theorem 1 identifies the exponent with E. The extra 1 inside the logarithm on the card does not change it since the lower bound grows polynomially up to logarithmic factors. In Section 6.3 let $F(t)=\max_{n^2m\le t} nU(n,m)$, where each $U(n,m)$ is the rational program on word probabilities and prefix masses. For $t=2^{8192}$ we have $D(t)=8193<2^{14}$. The theorem gives

$$\log_2 F(t)\le8192E\le\log_2 F(t)+31+5\log_2 D(t)<\log_2 F(t)+101.$$

With $j=\lfloor\log_2 F(t)\rfloor$, the rational $(j+51)/8192$ therefore has absolute error at most $51/8192<0.01$. The number is specified by a fixed finite maximization entirely independent of calibration strategies. It has not been numerically evaluated. The companion formalization covers parts of the paper. We do not mark this deduction as Lean-verified.

### 2026-12-19 · [#264 · Polynomial-time exact optimization of random asymmetric TSP](https://vaclavrozhon.github.io/TCS500/#264)

Ian D’Ambrosio. Yes, according to Theorem 1. The algorithm is exact on every input, using exhaustive search if capped enumeration fails. For independent uniform directed costs the fallback is rare enough to give a fixed polynomial time bound with probability tending to one. The bound uses additions, comparisons and integer bookkeeping. [Source](https://doi.org/10.5281/zenodo.25404983)

### 2026-12-20 · [#293 · Constant-factor randomized direct sums for total Boolean functions](https://vaclavrozhon.github.io/TCS500/#293)

Shiwei Chen. No. Theorem 1 constructs total Boolean functions whose block cost divided by the number of copies times their single-copy cost tends to zero. The public-coin protocol caps communication on every execution and recovers the whole output vector with worst-case error tending to zero. This defeats any constant uniform over functions and block lengths. [Source](https://hexagonmath.org/2612.04917v1)

## Scope checks

**[#101](https://vaclavrozhon.github.io/TCS500/#101)** Salek and Smith characterize the region by a stationary single-letter formula. Their construction allows auxiliary alphabets of unbounded size. The paper explicitly leaves open an effective bound on this size for a requested accuracy. We have not established that this meets the card’s exclusion of unevaluated limiting characterizations. [Source](https://arxiv.org/abs/2612.20853v1)

**[#161](https://vaclavrozhon.github.io/TCS500/#161)** The December counting algorithm gives additive accuracy inverse-polylogarithmic in the input size. A DNF can have exponentially small positive acceptance probability. The additive estimate does not provide the required relative approximation for those inputs. [Source](https://hexagonmath.org/2612.02266v1)

**[#179](https://vaclavrozhon.github.io/TCS500/#179)** The verified SkolemPositivity result covers simple recurrences and several other classes. The positivity decision in SkolemProblem requires a separable characteristic polynomial with nonzero constant coefficient. This card permits repeated roots and unrestricted order. Deciding whether a term is zero does not decide whether some term is negative. [Source](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html#SkolemPositivityProved)

**[#193](https://vaclavrozhon.github.io/TCS500/#193)** A growing additive gap between the configuration LP and the integral optimum rules out constant-error rounding relative to that LP. This card compares an algorithm with the integral optimum itself. The gap does not preclude such an algorithm. [Source](https://arxiv.org/abs/2612.24601v1)

**[#209](https://vaclavrozhon.github.io/TCS500/#209)** Undecidability of exact validity for an unrestricted linear entropy inequality does not by itself settle approximation of the optimum under degree constraints. In particular, deciding an exact sign is stronger than producing approximations with a prescribed positive error. [Source](https://github.com/Crykkkk/math/blob/3075afae29b43fb649e9905bd6183f7265a6246b/preprints/universal-images/paper.pdf)

**[#261](https://vaclavrozhon.github.io/TCS500/#261)** Lee gives a deterministic running time with exponent k log* k + O(k). This improves on factorial dependence, but log* k is unbounded, so this estimate does not give a fixed constant times k in the exponent. [Source](https://hexagonmath.org/2612.01896v1)

**[#272](https://vaclavrozhon.github.io/TCS500/#272)** The new general upper bound grows as O(log log n). The card asks for a constant uniform in the size of the network. [Source](https://hexagonmath.org/2612.03959v1)

The [bibliography for #488](https://vaclavrozhon.github.io/TCS500/#488) now includes the [parallel result by mt0-svg](https://doi.org/10.5281/zenodo.24115413). Rajaraman’s earlier result remains the basis for the original negative answer.

## Local verification of #34

We used Reijo Jaakkola’s [published project](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/8fc5b8b906334d809d98173125695b61a042a1ed/cqc-lean) with Lean 4.37.0-rc2 and Mathlib af91b10639455980660a841248276e69b23846b7. We compared BitMachine, Relational and Databases with the [pinned TCS500 modules](https://github.com/vaclavrozhon/TCS500/tree/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupD). The only differences were two import paths. All 52 project modules in the dependency closure compiled from source. An additional file imported CQC.Final.Main and checked the type directly. All 53 modules passed leanchecker replay. The axiom report lists propext, Classical.choice and Quot.sound.

~~~lean
import CQC.Final.Main
#print axioms CQC.not_bagContainment
example : ¬ TCS500.Full.D.bagContainment := CQC.not_bagContainment
~~~
