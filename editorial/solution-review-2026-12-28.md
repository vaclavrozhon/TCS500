# TCS500 solution review · December 28, 2026

One earlier result brings the number of likely public solutions to **137 of 500 (27.4%)**. Of these, **56** have public Lean proof evidence. The first version of this review counted the former question at #418. The December 27 revision of that mission explicitly supersedes the global kernel requirement, so we have removed both its solution and its Lean entry from the current totals. The selection, problem numbers and January 1 cutoff are unchanged.

## 2026-10-23 · [#312 · Efficient characterization of instance-optimal identity testing](https://vaclavrozhon.github.io/TCS500/#312)

**Yes.** Given a reference distribution q and a radius ε, the goal is to estimate how many independent samples a test needs to distinguish q from any distribution at total variation distance strictly greater than ε. Both errors must be at most one third. Even a constant change in ε can change the answer by an unbounded factor. [Canonne, Open Question 1](https://proceedings.mlr.press/v247/canonne24a/canonne24a.pdf#page=5)

[Xi Qin, Theorems 2.1, 2.3 and 7.1](https://doi.org/10.5281/zenodo.23584756) gives two-sided bounds at the original radius. For explicit rational input, a deterministic algorithm brackets the scale F between positive rationals L and U with U ≤ 2L in polynomial bit time whenever 0 < ε < 1. Returning ⌈L⌉ loses at most another factor of two relative to ⌈F⌉. [Pahan Dewasurendra, Theorem 1 and Section 7](https://andotheror.github.io/p/instance-optimal-identity-testing-at-the-exact-radius.pdf) gives a later solution directly on the listed alphabet. [December 21 archive](https://doi.org/10.5281/zenodo.25467727)

**The alphabet matters.** Qin allows extra labels of reference mass zero even for finite support. Let m be the smallest listed probability, including zeros. The largest possible distance on the given alphabet is 1 − m, attained by a point mass at a least likely label. Convexity gives the upper bound. If ε ≥ 1 − m, the alternative is empty and the evaluator returns zero. This also covers a singleton alphabet and ε = 1. Otherwise at least one sample is necessary.

When m = 0, merge all zero-mass labels into one listed zero-mass label. This preserves the distance to q and independence of the samples. In the other direction, a test on the enlarged alphabet works by restriction. When m > 0, restriction still gives the upper bound. The lower-bound priors in Sections 4 and 5 use the original support except for the last case of Theorem 5.2.

In that case the mass R outside the largest atom satisfies Δ = ε − R ≥ R/2 > 0. The scale in (43) is within constant factors of 1/Δ. Pick a least likely label j and put

    z = min{2ε, (ε + 1 − m)/2},    t = z/(1 − m),    p = (1 − t)q + t δⱼ,

where δⱼ is the point mass at j. Then 0 < t < 1 and the distance between p and q is exactly z. In particular ε < z ≤ 2ε ≤ 6Δ. The distance between their n-sample laws is at most nz by coupling. Both error guarantees together require distance at least 1/3, giving n ≥ 1/(18Δ). This supplies the remaining lower bound on the fixed alphabet.

This entry records a mathematical solution. The review found no public Lean proof covering both the statistical bounds and the uniform polynomial-time evaluator.

## Correction · [#418 · Linear conditional-information bounds for VC learning](https://vaclavrozhon.github.io/TCS500/#418)

**The revised question remains open in this review.** On December 27, [mission #418](https://prove2.me/missions/e5810500-a662-41ce-8d84-070ec55c03db) replaced the [former kernel statement](https://prove2.me/theorems/6117e02f-6984-5197-83c8-e96f2239b594) with [TCS5847Completed](https://prove2.me/theorems/645bb2c7-ddd6-5df2-99cb-00165d292dbf). Both spaces are standard Borel. Choose one learner A before the data law, with the empirical guarantee on every sample. For each law P, there must exist a Borel kernel K that agrees with A as a probability measure on almost every sample under the product law Pⁿ and satisfies the information bound. K can depend on P. The accuracy requirement still applies to A even on the exceptional samples.

An analytic set can be non-Borel and still be measurable after completion for every probability law. Detecting the analytic range in the example below therefore gives no contradiction to the new requirement. The [scope comparison](https://itsdavis.com/solved-conjectures/results/steinke-zakynthinou-agnostic-vc/scope/) also distinguishes the separate obstruction using a hypothesis space outside the standard Borel setting.

**Historical result of November 22 for the former target.** The [Solved Conjectures Project, Proposition 6.4](https://itsdavis.com/solved-conjectures/files/results/steinke-zakynthinou-agnostic-vc/paper.pdf#page=8) rules out the empirical guarantee alone. Its [first manuscript](https://github.com/1337isnot1337/solved-conjectures/commit/856b55059f91a53bd30eb20c1bf7671c31774307) already contains the standard Borel example.

Take a continuous map f from Baire space (infinite sequences of natural numbers) to itself whose range is not Borel. The instance space consists of two copies of Baire space. Besides the zero classifier, include one classifier for each sequence u, positive exactly at (0, f(u)) and (1, u). The second point identifies u. Evaluation is jointly Borel. A singleton can be shattered. Two points in one copy cannot both receive label one, and a positive label in the second copy fixes the entire classifier. Thus the VC dimension is one.

For any proposed constant c > 0, take an integer n > max{1, c²}. Repeat the point (0, x) with label one n times. If x lies in the range of f, the best empirical loss is zero, so the learner must predict one there with positive probability since c/√n < 1. Outside the range, every proper classifier predicts zero. Joint measurability and the probability kernel make this success probability a Borel function of x. Its positivity set would be the non-Borel range of f, a contradiction.

The argument uses a single measurable probability kernel and accuracy on **every deterministic sample**. It does not settle variants with only finite domains or measurability after completion under each input law. [Steinke and Zakynthinou, Conjecture 6](https://proceedings.mlr.press/v125/steinke20b.html) · [Scope of the result](https://itsdavis.com/solved-conjectures/results/steinke-zakynthinou-agnostic-vc/scope/)

**Lean.** [AgnosticVC.exists_standardBorel_vcOne_no_accurateKernel](https://github.com/1337isnot1337/solved-conjectures/blob/5bc0d6a223adfea55b073bfea735d9aadfe479b6/lean/Conjectures/AgnosticVC/BorelExample.lean#L188) gives injectivity, joint measurability, exact VC dimension one and impossibility for every excess below one. The preceding theorem treats c/√n explicitly. We checked these statements against the former target and the [successful public build, axiom audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44985489887) for that revision. This is an external proof in the authors’ formalization. We did not independently rebuild it.
