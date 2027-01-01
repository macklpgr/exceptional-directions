# Planar projections at half dimension

Lean verification of the finite projection lemma (Section 2), the transverse estimates used in Section 4, assuming the rescaled ball bound and the common strip argument (Section 5). All declarations are in `Exceptional`.

## Finite incidence

`Incidence.lean` proves **`finite_incidence`**. Given positive $t,\kappa$ and the discrete incidence estimate below, there is a $\rho>0$ such that, for each fixed $L\ge1$ and all sufficiently large $n$, the following cannot coexist at $\delta=2^{-n}$.

1. A planar probability with $\mu(B(z,r))\le\delta^{-\rho}r^t$ for $\delta\le r\le1$.
2. A nonempty finite $\delta$-separated $D\subset(-1,1)$ with $|D\cap I|\le L|I|^\kappa |D|$ for intervals of length at least $\delta$.
3. For each $c\in D$, a subset of the half-open unit square of mass at least $1/3$ whose image under $y+cx$ is covered by at most $\delta^{-t/2-\kappa/8}$ intervals of length $\delta$.

The proof allows mass outside the square and uses outer measure for the witness sets. Balls are open Euclidean disks. Covers use closed intervals specified by left endpoints.

`Grid.lean` counts directions meeting each square, allowing a different witness point per direction. Popular squares carry at least $1/5$ of the mass. A dyadic threshold $w$ gives a family $P$ with $30nw|P|\ge1$. **`configuration`** then constructs $\lceil |D|/6\rceil$ distinct incident tubes per square, proves both ball-count estimates and bounds the union by $2B|D|$ for cover size $B$. Each closed covering interval meets at most two half-open bins.

### External input

`RenWang t κ` is an explicit hypothesis, specializing Ren and Wang, *Furstenberg sets estimate in the plane*, Theorem 4.1, as quoted in the paper. For $0<t<2$ and $0<\kappa<\min(1,t,2-t)$ the required instance has $\varepsilon=\kappa/8$. It supplies $\xi,K>0$ such that at all sufficiently fine dyadic scales,
$$
M\delta^{-(t+\kappa)/2+\varepsilon}\le K\left|\bigcup_{Q\in P} T(Q)\right|.
$$
Here `RWAt` requires a nonempty family of grid squares in the unit square and $M>0$ incident parameter squares per spatial square with slopes in $[-1,1)$. The fractions meeting any radius-$r$ disk are bounded by $\delta^{-\xi}r^s$ for $\delta\le r\le1$, with $s=t$ for the spatial family and $s=\kappa$ for each assigned family. The external theorem and its translation to this interface are outside the verification.

## Transverse estimate

`Transverse.lean` proves **`pair_disk`** and **`single_coordinate`**. For $|a|\le1$, $U\ge1$ and $U|u-a|\ge1$, the joint preimage of two length-$r$ intervals under $p_a,p_u$ lies in a disk of radius $6Ur$. With $\mu(B(z,r))\le Fr^{t-\eta}$ at all radii, a piece in one level-$\ell$ strip whose transverse image has a cover by $V$ intervals of length $2^{-\ell}$ has mass at most $VF(6U2^{-\ell})^{t-\eta}$.

**`strips_of_transverse`** supplies the `Strips` hypothesis below from measurable pieces in the specified strips, retained mass above $0.97$ and $V\le C2^{(t/2+\eta)\ell}$. It suffices to take $H\ge CF(6U)^{t-\eta}$.

## Common strip

`Strips.lean` proves **`select_strip`** independently of Ren and Wang. The rescaled directions $c$ obey the separation and interval bounds above. For strip width $\lambda$, the original direction is $a_0+\lambda c$ and the fine intervals have length $\lambda\delta$. Given measurable strip pieces of total mass above $0.97$, individual weights at most $W$, and measurable direction witnesses of mass above $0.99$ with fine covers $C_c$, the condition $25W|C_c|\le B$ suffices. One positive strip retains a strict majority of the directions, increases the distribution constant by at most a factor of two, and gives rescaled covers of size at most $B$ on sets of normalized mass at least $1/3$. The proof checks fivefold overlap, weighted selection, the affine projection identity and the normalized pushforward.

**`no_dyadic_strips`** combines this with the finite lemma. Write $N$ for the Lean variable `n` and $m=\ell+N$ for the original level. For sufficiently large $N$, it derives the budget $25W|C_c|\le 2^{N(t/2+\kappa/8)}$ from
$$
W=H2^{-t\ell/2+2\eta m},\qquad |C_c|\le H2^{(t/2+\eta)m},
\qquad N\ge\alpha m/2,\qquad 40\eta/\alpha<\kappa/8.
$$
Under the incidence hypothesis this rules out such data if every positive strip satisfies the Section 4 ball bound after rescaling. That ball bound and the construction of the retained pieces are inputs. The common restrictions, choice of scale, dimension arguments and corollaries are also outside this proof.

## Offline replay

Use Lean 4.37.1 and an existing built package tree with mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From this directory, with `PACKAGES` set to the absolute path of that tree's `.lake/packages` directory, run

```sh
./replay.sh "$PACKAGES"
```

The script uses the standard elan toolchain location or the executable specified by `LEAN_BIN`. It requests niceness 10, runs Lean with `-j1 -DwarningAsError=true`, and removes its temporary build directory on exit. No Lake invocation or downloads are needed. The main results include `#print axioms` checks. Expected dependencies are `propext`, `Classical.choice` and `Quot.sound`.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
