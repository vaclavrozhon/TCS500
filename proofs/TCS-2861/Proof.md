# Exact weakly negatively regressive sampling of matroid bases

Let $M$ be a matroid on $[n]$ given by an independence oracle and let $p$ be a rational point of its base polytope. There is one fair-bit machine whose output is a basis $B$ and whose law satisfies

$$
\Pr(i\in B)=p_i,\qquad
\mathbb E[\mathbf 1_{\{i\in B\}} f(B\setminus\{i\})]
\le p_i\,\mathbb E[f(B\setminus\{i\})]
$$

for every $i$ and every increasing real-valued function $f$ of the other elements. Writing $L$ for the input length, the expected running time is bounded by a fixed polynomial in $n+L$. Every terminating run returns a basis.

The key is to sample an order and run the greedy basis algorithm. We choose the probability of an order so that moving one element one place to the right cancels a term in the desired inequality. The same probabilities are volumes of simplices. This gives an efficient approximation, which we can correct exactly on a rare branch.

**The law.** Write $r(S)$ for rank and put

$$
s(S)=r(S)-\sum_{j\in S}p_j.
$$

Feasibility makes every slack nonnegative. Fix a maximal chain of sets of zero slack, including the empty and full sets. Use the orders having all these sets as prefixes. At every other prefix length the slack is strictly positive by maximality. Give an order $\pi$ weight

$$
w(\pi)=\prod_{k}\frac1{s(S_k(\pi))},
$$

where $S_k$ is the prefix of length $k$ and the product omits lengths fixed by the chain. Normalize the weights and let $B$ be the greedy basis in this order.

**Cancellation.** When we read $i$, the change in slack is exactly its greedy inclusion indicator minus $p_i$. Multiply this identity by the weight and the value of $f$. Sum over the orders. A positive endpoint term at length $k$ pairs with a negative endpoint term in the order obtained by moving $i$ past the next element. Only the prefix of length $k$ changes. The slack cancels its reciprocal, so the two coefficients agree. After deleting $i$, the old greedy basis is contained in the new one. Thus monotonicity makes the pair contribute at most zero. Unpaired endpoints have zero slack. This proves the inequality, and the two constant functions $1$ and $-1$ give equality of the marginals.

**Sampling the orders.** Use gaps between consecutive scores as coordinates, omitting the fixed lengths. In the coordinates of a given order, the gaps are nonnegative and their scalar product with the prefix slacks is at most one. Changes between these coordinate systems have absolute determinant one. These simplices therefore have volumes proportional to the weights and partition a convex body up to null sets. The proof uses a common coordinate system for all the blocks. Submodular minimization and determinant comparisons construct a well-conditioned frame using only the allowed queries and integer operations.

A step starts with a uniform point in the current simplex and proposes a small displacement in a cube, with both directions used in the transition law. A volume expansion bound gives inverse polynomial conductance for the lazy chain. Together with a lower bound on the least stationary mass this gives pointwise relative error at most $\delta$ after polynomially many steps. Adaptive comparisons of progressively longer random prefixes implement the walk. The tail bound for unresolved comparisons gives a polynomial expected bit cost.

**Exactness.** Write $\mu$ for the target order law and $\nu$ for the finite walk law. Set $q=(L+2)^3$ and $\delta=2^{-q}$. With probability $1-\delta$ run the walk. On the other branch sample from

$$
R=\frac{\mu-(1-\delta)\nu}{\delta}.
$$

Indeed, $\nu\le (1+\delta)\mu$ pointwise, so $R$ is nonnegative and has mass one. Its mixture with the ordinary branch is exactly $\mu$.

The correction enumerates orders, computes rational transition probabilities by integrating affine factors over bounded polytopes, and iterates integer counts. Each projection records the first occurrence of every endpoint, so identical constraints cause no overcounting. After clearing denominators the machine samples an integer interval by fair bits and rejection. The work on this branch is polynomial in $2^{(L+2)^2}$. Multiplication by its probability $\delta$ bounds its contribution to the expected time. The proof implements these operations on the specified tapes and includes query preparation, output writing, and the cost of unsuccessful trials.
