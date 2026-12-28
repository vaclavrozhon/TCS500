# TCS-2861 · Local Lean development

The target on [Prove2Me](https://prove2.me/theorems/3fc53bd2-0374-5a6e-9446-d710821a1b70) is `Atlas500.GroupC.TCS2861`. Its statement is an existence assertion about a **single oracle Turing machine**. [MatroidSampler.lean](MatroidSampler.lean) proves `theorem solution : Atlas500.GroupC.TCS2861` with no extra premises. Lean reports only `propext`, `Classical.choice` and `Quot.sound` as dependencies of the final proof. The result covers every admissible rational point, including boundary points. The clock accounts for bit operations, oracle calls, and all retries.

## Source, dependencies and build

`Reduction.lean` is the self-contained proof source above the platform definitions and Mathlib imports. The first import is the platform preamble `Definitions.Def_TCS500_C_Algorithms`. The eleven unmodified `Definitions/` modules are local copies from the theorem's dependency tree. Lean is 4.33.1. The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`.

With this toolchain and the build paths for this Mathlib and its dependencies on `LEAN_PATH`, run `bash check.sh` here. It builds definitions and proof modules, regenerates the combined file with `bundle.py`, checks that file and runs `Inspect.lean`. The latter reports the important signatures and 595 axiom checks, ending with the final theorem. The 370 modules include short introductions that are omitted from the combined source to meet the platform file size limit. The independent-variable names in the statements follow the definitions in the source. There are no added axioms, admitted statements or unproved placeholder declarations.

## What the proof establishes

* `BasisSampling.exists_regressive_law` in Regression proves the full existence of a law on the actual finite subsets from the platform's matroid and feasibility hypotheses. The proof does not assume a rank oracle, strict slacks, positive rank, positive coordinates, or the absence of coloops. The input witness in `Promised` is used in the proof of feasibility bounds. It is not part of the sampling rule.
* `Rank` derives rank and the prefix increments from the independent-set axioms. `Greedy` proves feasibility. `Exchange` pairs adjacent positions and proves the set inclusion. `Weights` treats zero slacks by fixing the tight prefixes of a reference order. The reference exists by maximizing the number of tight prefixes. `MaxChain` only requires that no compatible order refines it, which covers any chain obtained by the splitting procedure in the paper. `Regression` normalizes, pushes the weights onto subsets and proves Proposition 2.3. As in the platform statement, tests are increasing functions on all subsets evaluated after erasing the distinguished element. A test on subsets omitting that element extends by erasure.
* `BasisSampling.Walk.finite_walk_correction` in FiniteWalk proves the relative error bound and correctness of the exact correction on **any** finite chain with the stated stationary flow, cut and minimum-mass bounds. Here W is the nonlazy stationary flow. The cut sum counts both directions, so a lower bound of phi times the smaller mass for the directed lazy flow becomes 4 phi times that mass. `Cuts` proves the level-set bound by finite induction and constructs a weighted median. `Gap` and `Mixing` give the energy bound and square contraction. `Precision` checks the explicit step bound. `Correction` proves normalization and the mixture identity. The result assumes neither a spectral-gap theorem nor an unproved bound on the error at the final step.
* `Clocks` derives safety of every terminating path and equality of the supremum probabilities from a finite-time upper bound on the mass of each output word, the law and the bound on prefix sums of time tails. In particular a single bad word on a terminating path has strictly positive finite-clock mass. A strict deficit at an output would force a positive deficit in total termination probability at every time, contradicting the tail bound.
* `BasisSampling.reduce_to_machine` in Machine has conclusion **exactly** `Atlas500.GroupC.TCS2861` under `Implements M a b`. It uses the official `oRun`, query interface, input coding and clocks. It proves all required claims from that implementation premise, with the marginal and WNR proof independent of the premise.

## A compiled oracle program

The program reads a sequence of masks. A mask is a length-n string with exactly one true bit, at the element's index. In the first stack the masks are concatenated in the proposed order. In the second stack the initial candidate is n false bits. The two remaining stacks are empty. `Pass.ready` specifies this state and permits either value of the reply bit.

* `ClockStep` derives one-step recurrences from the official finite random tape. A test is either the running-time sum or the probability of one specified word. `StackCode` and `StackRun` implement each instruction by two machine transitions, with a proof about all cells at and to the right of each head. The first transition changes head positions and interacts with the oracle. The second completes any pushes.
* `Budget` proves that nonnegative local bounds on both fair branches give the corresponding bounds at every finite clock. The proof uses induction on the clock, so cycles and rejection loops need no separate termination premise. `Flow`, `Control` and `Deterministic` prove the rules for concatenation, tests, loops and deterministic costs.
* In `GreedyPass`, the machine scans one mask and the current candidate together. It sends their union to the oracle and keeps both possible answers in reverse order. Then it restores the chosen candidate and consumes the next mask. In `OracleGreedy`, `Pass.greedy_exec` proves that the final output is the encoding of the greedy basis for every order. The pass uses exactly (4n+4)n+1+(2n+1) controller instructions, including output. The uniform upper bound for machine time also includes the final halt test.
* `SampleOrders` defines `Samples` with an arbitrary nonnegative continuation cost for each permutation. The theorem `sampler_correct` converts those bounds to the exact output-word and time estimates needed in the official model. Theorem `BasisSampling.Program.reduce_to_orders` takes one uniform four-stack program satisfying this specification on all promised inputs and yields the original `Atlas500.GroupC.TCS2861`.

## Turning an approximate sampler into an exact one

Write L for the length of the actual encoded input, n for the ground set size and N for n + L + 2. A compatible order respects the chosen maximal chain of tight sets. Only compatible orders belong to the walk state space.

* `SlackSize`, `MinMass` and `OrderCorrection` use the product of the input denominators to bound all positive slacks away from zero. The normalized probability of every compatible order is at least 2 raised to minus four times N squared. For a flow with conductance at least 1/(65536 N³), the finite mixing estimate then gives a concrete number of steps for the required relative error.
* `LengthProduct` and `InputCube` give an actual four-stack program. It pads the word with two bits, counts the padded length, multiplies that count twice by the length by scanning the word, and removes the padding. It leaves the original word on stack 1 and q = (L + 2)³ marks on stack 0. No extra input is needed.
* `RareCoin` and `MixProgram` take the correction branch precisely when the q fair bits are all successes. Both branches start with the unchanged input and empty scratch stacks. If the ordinary law is ν and the intended law is μ, the correction law places mass (μ(i) − (1 − δ)ν(i))/δ on order i, where δ = 2⁻ᑫ. The proof checks nonnegative masses, the exact output law and the continuation bounds.
* `RareCost` and `PrecisionProgram` bound the expected number of official machine steps, including setup and all coin tests. The cost of the rare branch can be a polynomial in L times 2 raised to K(L + 2)² for any fixed natural number K. The program does not need K. The inequality K m² ≤ K³ + m³ with m = L + 2 bounds its discounted contribution by a polynomial.

The conditional theorem `BasisSampling.Program.Rare.reduce_to_branches` has the precise conclusion `Atlas500.GroupC.TCS2861`. Its hypothesis `Branches` requires a suitable flow, an initial law, and two fixed programs with proved sampling and time bounds for all promised instances. The proof composes these programs with the unary counter, coin selection, and greedy oracle pass, and compiles the result to the required machine.

## Computing and sampling the residual table

The table for the final correction is now explicit, given a common denominator B and integer entries for the transition probabilities of the non-lazy walk. This part takes a single reference order as its initial state. The law and all counts refer to the full space of compatible orders.

* `TargetCounts` clears the same denominator in every slack. For an order i, let z(i) be the product of those positive integers over its free positions. An integer proportional to the desired probability of i is the product of all z(j) with j different from i. The normalization is their sum M. Its bit length is at most 1 + n² + 2N²·2^(n²), using N = n + L + 2.
* `WalkCounts` and `RepairCounts` evaluate the finite chain. After T steps the common denominator for the lazy walk is D = (2B)^T. If the stationary and finite-time numerators for a state are a and b, its correction numerator is 2^q·D·a − (2^q − 1)·M·b, with denominator MD. The proof shows this is nonnegative, the sum is MD and the number of fair bits per attempt is at most n² + 2N²·2^(n²) + (1 + h)T whenever B ≤ 2^h.
* `UniformBits`, `Rejection` and `IntegerDraw` handle all integer tables. Split a range of size W into consecutive intervals of the prescribed integer lengths. Draw the smallest number of bits covering W, reject codes at least W and repeat on rejection. Zero weights and W = 1 are included. Lean checks the bit generator, the unbounded loop and its expected cost, conditional on correct initialization and deterministic decoding.
* `RepairProgram` proves `BasisSampling.Program.BitsDraw.reduce_to_data`. The hypotheses are given explicitly in `BitsDraw.Data`. One ordinary program draws from the law of the walk. Two deterministic programs initialize the integer sampler and decode or reset a trial. The uniformity quantifier on all three programs precedes the instance. The other hypothesis is a reversible flow with the specified lower bound and exact transition counts. These programs and the flow have yet to be constructed.

## Combining blocks at a tight prefix

In the manuscript the blocks are sampled independently. Two formal arguments handle the entire space of compatible orders. The first, described here, updates a single block per step. The second uses simultaneous gap coordinates and is proved through the mixing bound below. All three choices have the same target distribution. Their transition probabilities need not agree.

* `Splice` cuts a compatible order into two parts at any reference prefix with zero slack. Each part keeps the positions outside its own interval fixed. Joining the parts gives the inverse map. `BlockLaw` factors the unnormalized weights and their sum, proving exact independence after normalization.
* `BlockCut` converts a conductance guarantee into a comparison of two disagreement probabilities. Color every state black or white. Compare two independent samples with the endpoints of a stationary step. For a comparison constant K, twice the first disagreement probability is at most K times the second.
* `Hybrid` and `TensorFlow` combine two such walks. For constants K and L choose a coordinate with probabilities K/(K+L) and L/(K+L), and update only that coordinate. For independent product samples (x,y) and (u,v), a change of color between the two implies a change on the way via (u,y). Summing the two resulting bounds gives comparison constant K+L. The conversion back to conductance costs a factor of two just once.
* `TensorCounts` and `BlockTree` compute the new transition counts and control their bit length. `BlockAssembly` recursively splits the interval and handles singleton blocks. Its theorem `Pieces.global_chain` assumes walk data only on nontrivial intervals between consecutive tight prefixes. It constructs a flow meeting the joint specification. This is a mathematical existence proof. It provides no implementation time estimate for obtaining the leaf data or the decomposition.

## Uniform volume and order probabilities

A fixed reference order gives coordinates for the whole instance, with one coordinate for each position where its prefix has strictly positive slack. A score vector induces a coordinate by subtracting the next score from the current one. The scores may jump at the other positions, where the compatible orders must use the same prefix set.

* `GapModel` and `Coordinates` prove summation by parts for all linear functionals whose coefficients sum to zero on every tight reference prefix. The difference between the incidence vector of a greedy basis and the input probabilities has this property. So does each free gap functional. A change of coordinates between orders has integer entries and an integer inverse.
* `CellDet`, `PolarSupport` and `CellImage` identify each order cell with the linear image of the nonnegative unit simplex. Greediness reduces every support inequality in the cell to the one for its own basis. The absolute determinant is the product of reciprocal prefix slacks.
* `CellCover`, `CellTies` and `CellNull` prove that the cells cover the body and that two distinct cells intersect only on a set of volume zero. Swapping an adjacent inversion changes just one prefix. Any pair reversed by two compatible orders lies in the same block in both orders. Their scores would have to tie, and the corresponding gap vanishes on a proper linear subspace.
* `CellVolume` and `VolumeLaw` use Lebesgue measure in the reference coordinates. The body is compact and its volume is positive. For every set of compatible orders, the volume of the corresponding union divided by the volume of the body equals its probability under `stationary`. The theorem `Polar.uniform_law` includes the zero-dimensional case. It does not assume a geometric walk.

## Computing the tight chain and improving the coordinates

* `Submodular` derives submodularity of rank and slack from the given independent-set axioms. The minimum of the slack plus the penalty for omitting i plus the penalty for including j is positive exactly when every tight set containing i contains j. The penalties are one each. The minimized function is submodular.
* `TightSets` identifies the elements forced by i with the least tight set containing i. Tight sets are exactly unions of these principal sets that contain all requirements of their members. `ClassOrder` orders elements by the number they force, breaking ties by the least label with the same set of requirements. `MaximalOrder` proves that this order has a maximal chain of tight prefixes. The construction uses n² submodular minima and a sort.
* `Rays` and `FrameTest` use a matrix V whose columns are chosen vertices of cells. In the new coordinates the body contains the nonnegative unit simplex. Once no single replacement more than doubles the absolute determinant, it also lies inside the cube of radius two. `FrameSize` and `Rounding` prove a limit of 3N² successful replacements from the reference cell and nonvanishing of every determinant along the way.
* `Search` and `SearchCorrect` reduce each column test to minimizing two submodular functions, one per sign. The functions range over all subsets. A negative value can occur on a set which is no compatible prefix. Sorting its indicator gives an order in which at least one column achieves the required improvement. The proofs include instances with several tight blocks.

These arguments establish the mathematical search criteria. No efficient implementation of the minimization routine on the specified tapes is assumed in these lemmas.

## Conductance and mixing for the actual order law

`GeometricWalk.lean` proves `Polar.walk_accuracy` from the platform's matroid and feasibility hypotheses. The selected order of tight classes and the chosen coordinate matrix work for every starting distribution and every q. With N = n + L + 2, the nonlazy stationary flow satisfies `Walk.Flow` with φ = 1/(65536 N³). After the prescribed number of lazy steps the relative error at every compatible order is at most 2^(-q), and the residual is a probability law giving the exact mixture identity. This proof includes the geometric estimate and works with zero free positions as well.

* `Slices` through `BrunnMinkowski` prove the multiplicative Brunn–Minkowski inequality for arbitrary compact sets in real coordinate space. Match the volume fractions of two parallel cuts and add the estimates. Compactness gives a finite list of cuts separating every distant pair. Compare the remaining small pieces to their bounding boxes and let the size of the margin decrease to zero.
* `Separation`, `CubeOverlap` and `Quiet` apply this inequality in the contracted body. Two points from opposite sides, each sending at most a quarter of its proposal cube across the cut, must be far apart. Their closed sets leave a quantitatively bounded region between them.
* `Proposal`, `Crossing` and `FlowSum` measure ordered pairs (x,y) where y lies in the shifted cube at x. Swapping the pair reverses the displacement. The product measure is additive across cells and admits a lower bound from every measurable set with large outgoing sections.
* `NormalizeFlow` through `TileFlow` construct the stationary flow for any convex tiled body with the required inner and outer inclusions. `RoundedVolume` verifies these hypotheses in the actual order partition. The dimension parameter N is an upper bound on the number of free positions. It is also the parameter in the earlier finite mixing proof.


## Exact transition counts

* `RationalForms` through `RationalVolume` prove rationality by dimension induction. A line parallel to the first axis intersects a compact polytope in an interval or the empty set. At a nonempty slice the two heights are affine in the remaining coordinates, with finitely many candidates. Identical functions count once. Distinct functions agree only on a null set. Integrating a power over the interval turns it into a difference of powers of these heights. The next integral is over a lower-dimensional region, cut out by substituting the candidate height into every original constraint. The induction includes constant coordinates and lower-dimensional polytopes.
* `RationalTiles` and `RationalWalk` apply the integral formula to individual tiles and displaced pairs. They give a rational matrix for the same walk as the mixing theorem. `CanonicalCounts` uses reduced fractions for every entry, then takes the product of their denominators. The resulting integer table agrees with the geometric probabilities.
* `MachineInterface` specializes the reduction to this table, the maximal order obtained from the forced sets and a stable choice of coordinates. Its premise still asks for three fixed programs and uniform time bounds over all instances.

## An executable volume calculation

`Exact.Compute.volumeOf` takes a finite set of rational rows, one constant and one coefficient per coordinate, each denoting a nonnegative affine function on the feasible region. It returns a rational number. If the region lies in the cube [−2,2] in all coordinates then `volumeOf_eq` identifies this number with its volume. The proof covers empty and lower-dimensional inputs. `compute` also handles a product of affine factors as integrand. A slice expands each factor into its leading term and a term independent of the first variable. Each product goes down one dimension with at most one more factor. Rows that define identical heights are identified by their coefficients.

Let n be the dimension and m an upper bound on the number of input rows. Assume that the absolute value of each numerator and each positive denominator is at most 2^b. The theorem `volume_bits` shows that the same bound holds for the output fraction with b replaced by

    (b+1) · 2^((n+m+4)(n+1)).

`ScalarBits` through `ComputeBits` prove the bounds inductively. There are at most m+1 candidate heights on either side. Each recursive call has at most m constraints with coefficient bound 4b+2 in place of b. The depth plus the number of remaining factors never exceeds n. This gives at most 2^n terms per expansion. The bit bound concerns reduced rationals. A running-time proof for the machine still requires an implementation of these operations.


## Entries, denominators and trial sizes

`InputRows` through `TileVolume` construct the inequalities delimiting a rounded tile at any enumeration of the free axes. `CubeInputs` and `PairInputs` form a second system with two copies of the axes. For each of d coordinates the positive proposal moves between one and three radii. Its acceptable pairs therefore have at most 4d+2 defining inequalities. The variable order may be chosen arbitrarily. `pairQ_eq` identifies the result of the executable volume calculation with the exact transfer in the geometric walk.

`ExplicitMatrix` computes a row using the volume of its own tile and the transfers in both directions. The normalizing volume of the whole body cancels. The diagonal includes a rejected move. `Polar.counted_matrix` in MatrixSize identifies the resulting matrix of integers and the denominator with those used by the repair table. The construction of the rational inequalities still uses the mathematical rank and order data. These are not available as primitive operations of the target machine.

`BitScale`, `VolumeScale`, `TrialSize` and `DecoderClock` track exact integer sizes. For an input string of length L the number of fair bits in a single trial is at most 2^(624(L+2)²). This includes the repeated matrix-vector updates and final correction. `pay_decoder` charges the entire retry loop once bounds for deterministic preparation and decoding are supplied. The bound is deliberately loose.

## Comparing affine forms from random bits

`BinaryTest` implements a sign test on a grid cell. It either gives the correct answer for the entire cell or requests more bits. In particular a constant zero form is always settled. `ShortIntervals` fixes all coordinates except one whose coefficient has maximum absolute value. At most 2d+1 digits of that coordinate are unresolved. `GridCount` proves that at resolution b in d dimensions at most a fraction (2d+1)/b of cells remain unresolved per test. Summing that bound over all candidate forms permits adaptive paths without any assumption of independence between tests.

## From real coordinates to fair bits

`GridBoxes` through `ExpectedStage` treat a decision tree whose tests compare rational affine functions with zero. With m random coordinates and depth D, the chance of needing more than D + 2m + l bits per coordinate is at most 2⁻ˡ. The proof sums over the at most 2ᴰ possible comparisons, including ones on other paths. It consequently works even when earlier comparisons influence the choice of later ones. A polynomial cost at each resolution has a finite expected total, with an explicit bound in `expected_bound`.

`GridRefine` through `TreeSample` connect the successive grid resolutions to a fair-bit controller. Each unresolved prefix has equally likely children. Conditional volume gives the value of an output test, while the remaining sum of costs bounds the clock. The controller reads one fresh bit per coordinate until the deterministic evaluator settles the current path. That evaluator is a hypothesis of `sample_tree`.

## The ordinary walk as a decision tree

`Spacings` through `TileSample` prove that sorting d independent uniform coordinates and taking their successive differences gives normalized volume on the simplex. Each sorting region is congruent to every other, ties have zero volume, and taking partial sums has determinant one. An invertible linear map then samples a prescribed tile. In dimension zero this produces the unique empty vector.

`CubeSample` through `BoundaryRule` give the displacement from a second group of coordinates. Translating the displacement by the sampled point has exactly the volume law in `transfer`. Outside the body we retain the old order. On a shared face we may pick any incident tile, since such proposals have probability zero.

`ComparisonBatch` through `OneStep` prove that a single lazy step takes at most d² + (n+1)² + 3 affine comparisons. The first d² comparisons sort the simplex sample. The next (n+1)² compare the n scores and zero. These determine an order with all required gaps nonnegative. One test checks the cost. The two remaining tests select a direction and decide whether to hold. The resulting probabilities match the kernel used in the convergence proof.

`PlanComposition` through `WalkPlan` prove the law after any finite number of steps. Each step reads a disjoint group of 2d+2 coordinates. `PolynomialClock` through `PlanDraw` bound the threshold using the actual encoded input length. `RepeatedPlan`, `WalkRule` and `DeterministicRoutines` then give the precise sufficient conditions for the two branches. The tree describes which comparisons are made. Its size may be exponential, so listing the tree would give no polynomial-time implementation.

## The algorithms used by the controller

`Polar.reduce_to_routines` has the exact target `Atlas500.GroupC.TCS2861` under `Polar.Routines`. It separates four deterministic operations on the specified controller.

1. Initialize a grid evaluator for the ordinary walk from the input.
2. Update the evaluator using a fresh digit vector and return a ready order if the tests are settled.
3. Prepare the integer correction table and the width of one rejection trial.
4. Decode a trial, either returning a ready order or restoring the state for a retry.

The first two need polynomial clocks in the input length and current precision. The last two may use the exponential budgets in `Routines`. The final section describes the implementations used to discharge these hypotheses.

## Computing a maximal tight chain

Suppose an integer submodular function on n elements has values of absolute value at most 2^B. Submodularity says that the sum of its values on two sets is at least the sum on their union and intersection. `Minimize.minimize` returns a global minimizer for n ≥ 1. Its outer loop runs exactly `rounds n (n+B+2)` times. This equals 32 n⁵ ((2n+B+3)n+1).

The idea behind `GreedyNormal` through `SubsetOracle` is to sort a query point in the unit cube in decreasing coordinate order. Adding elements in that order gives n+1 prefix values. Their successive differences are the coefficients of an affine lower bound tight at every prefix. At the query point the bound is a convex combination of the prefix values. If a set improves on every prefix, its indicator therefore lies strictly below the query, with a gap of at least one. A whole box of side 2^−(n+B+2) beside the indicator keeps at least half the gap. A violated coordinate supplies the cut when the point lies outside the cube.

`EllipsoidCut` through `SeparationOracle` shrink an ellipsoid keeping this box until a good prefix has been seen. The matrix and center numerators are integers with a common denominator. Rounding the normal on a fixed grid makes the growth of these integers independent of the objective. `StateBits` bounds their bit lengths and that of the unrounded normal at every iteration. `CachedMinimum` proves that an iterative implementation storing each row in a vector gives the same answer.

`QueryRank` computes a subset's rank by one pass of independence queries. `ComputeForced` uses the common input denominator and two membership penalties to test whether every tight set containing i must contain j. `ComputeOrder` obtains a maximal chain from this matrix of n² tests. None of these functions takes the feasible distribution as computational input. The polynomial bounds on the number of updates and integer lengths still have to be converted into a clock for the oracle machine.

## Choosing coordinates and evaluating the walk

The starting matrix consists of one column for each free prefix length. Replacing a column is useful when it more than doubles the absolute determinant. Testing every ordering would be too expensive. `IntegerTest` through `ComputeFrame` turn this question into two integer submodular minimizations for each column. The sign of a test at a minimizing set tells us whether an improving column exists. Sorting the set within the tight blocks provides a list of candidates. A single pass finds a successful candidate whenever the test succeeds. After at most 3N² improvements the frame has the required conditioning, where N is the input length plus the ground set size plus two.

To compare determinants, the algorithm first clears the denominators of the individual columns. `DetDerivative` through `DetBits` derive an integer recurrence from the determinant of I − XM for an integer matrix M and a formal variable X. One matrix multiplication and one exact scalar division give the next coefficient and the next matrix. `tableDet` stores these matrices explicitly. In `ChosenFrame`, the theorem `computed_accuracy` applies the mixing and correction bounds to a frame obtained from independence queries alone.

The tree in the law of the walk can have exponentially many branches. In `WalkEvaluator`, the theorem `path_probe` proves that its response to a finite prefix is given by the sequential function `successive` applied to `stepAt`. For each move the first batch of comparisons gives the ranks of the random coordinates. Their sorted differences give a point in the current simplex. Adding the displacement in the original coordinates cancels the inverse change of coordinates. The second batch ranks the scores of the ground elements. Sorting inside each tight block proposes a new tile. One inequality checks whether to enter the tile. A test that cannot yet be decided returns a request for more digits. The identity covers these requests as well as successful outputs.

The deterministic routines have since been reduced to two computations on words. The two tasks and their status are given below.

## The two word computations

In `Tape.Computes`, the index records any admissible instance and the randomness read so far. The controller must be the same for every index. Its running time and its output length are bounded by polynomials in the specified size parameter. A suffix on a spare stack is preserved. This permits composition, including a subcomputation that retains part of its input for later use.

* `Ordinary.Task` asks for the evaluator on the instance followed by rows of fresh bits. It must either return the masks of a chosen order or preserve the data and ask for another row. The time bound is polynomial in the input length and the number of rows.
* `Repair.Task` asks for one tagged computation. The first call returns the number of bits for a trial. The second takes the trial bits and either returns masks or requests a retry. Here the size parameter is 2 raised to the square of the padded input length. The small probability of this branch pays for the larger time bound.

`BootGrid` and `JoinWords` implement initialization and the accumulation of rows. `EnumerateOrders` proves that the list used for the correction contains each compatible order exactly once. `PairWords`, `ConditionalWord`, `TraceLoop` and `QueryWord` supply actual machines for combining two results, branching, iteration and an independence query. In [TwoComputations.lean](TwoComputations.lean), `Tape.sufficient` derives the official conclusion from the two tasks. The following sections explain how both tasks are proved.

## Input and arithmetic on the machine

The model encodes the number of elements and each numerator and denominator with a length prefix. The random tape history follows immediately. `InputScan` proves that a single controller recovers the ground set size, an arbitrary rational field and the trailing data. `InputParts` applies this result to the two actual word formats, including both correction tags.

The difference between a number and its bit length matters for the clock. Reading the ground set size in unary is affordable because there is an input field for each element. A denominator can be exponentially larger than the entire input length. `BinaryNatural` through `BinaryDivision` implement addition, subtraction, comparison, multiplication and long division directly in binary. Each loop has a polynomial clock and preserves the caller's saved data. `GcdSteps` proves that after two Euclidean divisions the second argument has at most half its former value. `GcdProgram` uses that estimate to compute the greatest common divisor in polynomial time. `SignedDivision` handles negative input and division by zero according to Lean's conventions.

The programs in `FractionProgram` reduce the fraction after each arithmetic operation. The bounds for reduced numerators and denominators therefore apply to the stored values.

## Computing the coordinate system from the input

An order is stored as a table giving the position of each element. The machine finds the maximal chain by querying the independent sets, computing ranks and minimizing an integer submodular function for each pair of elements. The minimization program in [MinimumProgram.lean](MinimumProgram.lean) updates an integer ellipsoid and returns a minimizing prefix. The bounds cover the number of updates and the bit lengths of the intermediate entries. Neither the order nor a minimization oracle is part of the input.

One column is specified by an order and a prefix length. To try a replacement, the machine minimizes a second integer function. Its value requires two determinants, one with the proposed column and one without. [DetProgram.lean](DetProgram.lean) implements the integer recurrence for these determinants. [TrialProgram.lean](TrialProgram.lean) constructs the trial column and tests the volume ratio by integer comparisons. A scan from right to left retains the earliest successful trial in the specified order. If no trial succeeds, subsequent scans leave the state unchanged.

[ConditionProgram.lean](ConditionProgram.lean) proves that both input formats give the exact column table used by the geometric proof. The two results are `Ordinary.columns` and `Repair.columns`. The cost of the common computation is polynomial in the size of the original encoded input when that word is used as the input tape. The two applications also account for extracting the word from each branch's longer tape.

## Ordinary walk on the tapes

[OrdinaryProgram.lean](OrdinaryProgram.lean) proves `Ordinary.task`. Given the input followed by the random digits read so far, the machine reconstructs the path, stops at an unresolved comparison, or returns the masks of the final order. Each refinement runs in polynomial time in the lengths of its two inputs. The earlier bound on the tail of the refinement count therefore applies to the actual computation.

## Exact correction on the tapes

[RepairReduction.lean](RepairReduction.lean) proves `Repair.task` given an algorithm for a single transition probability. The machine lists admissible orders, computes their integer weights, clears the denominators of the transition matrix and iterates integer counts from the starting order. It can therefore compute the width of a trial. To decode a trial it scans the list once, keeping a running total and the order assigned to the trial so far. A zero weight leaves the answer unchanged. The trial is rejected if the trial integer is at least the final total.

[VolumeReduction.lean](VolumeReduction.lean) isolates the final implication to the official statement. The two inputs of `sufficient_volumes` ask for exact rational computations on the tapes. They concern the volume of one tile and the volume of pairs of points in two specified tiles that are within one displacement of each other. The allowed time is polynomial in 2^((L+2)^2), where L is the length of the encoded instance.

[IntegralPath.lean](IntegralPath.lean) proves that the rational volume routine is the sum of scores of finitely many paths. An integer specifies all the choices of a path. One step selects the upper or lower endpoint, one of the inequalities or a wall, and a term from each affine factor. Only the first occurrence of an endpoint contributes. This permits fixed slots for the inequalities even if two of them become identical during projection.

[IntegralSize.lean](IntegralSize.lean) bounds all intermediate coefficients and path indices. [VolumeProgram.lean](VolumeProgram.lean) gives an actual algorithm on the tapes. The inner loop has as many iterations as the dimension, and the outer loop uses the explicit path count. The allowance for the expensive branch covers both the number of paths and the lengths of all the intermediate words.

[SingleRegion.lean](SingleRegion.lean) generates the inequalities of a tile. [JointRegion.lean](JointRegion.lean) joins two such lists and adds bounds on the displacement in every free coordinate. These two programs prove the remaining hypotheses of `sufficient_volumes`. The top-level theorem [solution](MatroidSampler.lean) applies that result with both proofs. It has exactly the type `Atlas500.GroupC.TCS2861`.
