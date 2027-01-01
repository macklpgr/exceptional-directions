# Planar projections at half dimension

The declarations below are in `Exceptional` and extend the finite incidence supplement. Start with **`Dimension.lean`**.

## Principal results

For $0<t<2$ and $0<\alpha<1$, both theorems give a uniform $b>0$. The exceptional directions at threshold $t/2+b$ have packing dimension at most $\alpha$. At $t/2$ their packing dimension is zero.

- **`theoremMeasures`** (Theorem 2) assumes `IncidenceRange t`. It applies to every Borel probability on the plane with $t\le$ `lowerDim μ`, the infimum of Mathlib's `dimH` over positive Borel sets. The projected dimension `dmu` takes a separate infimum over these sets for each direction.
- **`theoremSets`** (Theorem 1) assumes `IncidenceRange t` and `AnalyticFrostman`. It applies to every `AnalyticSet K` with $t\le$ `dimH K`. **`orthogonal_bounds`** in `Angles.lean` gives one common margin for measures and sets with `FrostSource K t`, without needing the analytic-set principle for the latter.

`orth θ` is scalar projection onto the unit vector $(\sin\theta,\cos\theta)$ for $-\pi/2\le\theta<\pi/2$. This uses real angle representatives and the ordinary metric. `packingDim` is defined by the paper's countable-cover convention. It takes the infimum of nonnegative exponents $v$ for which each piece has covers by at most $C 2^{mv}$ closed intervals of length $2^{-m}$ at every level, with $C$ depending on the piece. Level zero ensures boundedness. `packingDim_le` proves equivalence with the strict-exponent test `PackLe` for nonnegative thresholds. No identification with a packing-measure definition or quotient-space metric is formalized.

## Proof map

- **Lemma 6** runs through `Retention.lean`, `Rescale.lean` and `Prune.lean`. `retained_strips` constructs disjoint measurable pieces of total mass above $0.97$ and bounds every normalized image measure. The pieces represent the retained set by their union. Eight-mesh transverse windows and nearby cover endpoints replace exact descendant counts. `rescaled_bound` handles every radius in the required interval.
- **Lemma 5 and Section 5** use `magnify` in `Magnify.lean` and `uniform_packing` in `Packing.lean`. Maximization allows translated half-open intervals of dyadic length. The resulting directions and retained strips feed the released `no_dyadic_strips`.
- **Lemma 4** uses `heavy_dimension` in `Density.lean` (Vitali selection), `local_packing` in `Restriction.lean` (countably many open patches), and `Charts.lean` (shears and translations). `Projection.lean` combines these for all real slopes. `Angles.lean` transfers the bounds by arctangent and includes the omitted horizontal direction as a singleton.
- **Corollary 8** is `translates` in `Consequences.lean`. Under both external inputs at $t=1$, it allows closed $B$ of packing dimension at most $1/2$ and arbitrary $T$, assuming $B$ contains a translate of $xT$ for every $x\in[0,1]$.

## External inputs and limits

`IncidenceRange t` requires the supplement's `RenWang t κ` for every $0<\kappa<\min(1,t,2-t)$, with $\varepsilon=\kappa/8$. The incidence theorem and its translation to that interface remain external.

`AnalyticFrostman` requires that for every analytic planar set and every positive exponent strictly below its Hausdorff dimension there is a probability charging the set in outer measure with a global power bound of that exponent on balls. This combines the Davies and Frostman inputs. Source balls here use the product maximum metric. The finite incidence argument uses Euclidean disks.

Neither external theorem is proved here. The graph corollary is excluded. The headline declarations include `#print axioms` checks.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
