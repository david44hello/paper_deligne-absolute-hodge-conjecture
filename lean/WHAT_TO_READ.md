# Why the ratio is 7/3

At scale N write H = 2^(3N) and Q = 2^(10N). A 2-adic integer x passes when some nonzero integer pair (a,b) satisfies

```text
max(|a|, |b|) < H,       a + bx = 0 modulo Q.
```

In [Theorem 4.1, Step 3](https://doi.org/10.5281/zenodo.25167382) take the even indices n = 2i and set N = Bi, where B is the paper's fixed positive integer. These are exactly the resulting bounds. Dropping a finite prefix makes the starting scale at least two. The ratio (i+1)/i is then eventually below 7/3. The [comparison](RegistryChallenge.lean) extends that implication to sparse sampling and proves sharpness in the opposite strict regime. The two new conclusions concern scalar arithmetic only.

## When the slopes stabilize

At successive scales N and M, suppose the pairs (a,b) and (c,d) both pass. Eliminating x shows that Q divides ad − cb in the 2-adic integers. Mathlib's `PadicInt.pow_p_dvd_int_iff` transfers divisibility to the integers. If 3M < 7N, integral exponents give

```text
|ad − cb| < 2^(3N + 3M + 1) ≤ Q.
```

Thus ad = cb. Also b cannot vanish, since a nonzero multiple of Q would be too large. Iterate to get a single slope on the tail. For a fixed pair (a,b) on this slope and a later pair (c,d) at scale M, the identity d(a + bx) = b(c + dx) gives divisibility by 2^(10M). The valuation of d is less than 3M. If a + bx were nonzero, its valuation would exceed 7M for arbitrarily large M. Hence x = −a/b. Conversely a rational x has a fixed nonzero integer relation and eventually meets the height bound.

See `Short.det`, `Short.precision`, `subcritical` and `rational_short` in the [solution](RegistrySolution.lean).

## When the slopes can keep changing

Now require 3M > 7N at every step. Maintain coprime integers (a,b) with 3H/4 ≤ b < H, b odd and |a| ≤ b. Start with (1,H−1). Put K = 2^(3M) and choose the next denominator d in either [3K/4,7K/8) or [7K/8,K), according to the next bit.

1. **Fit the residue.** Choose z = Q for a ≥ 0 and z = −Q otherwise. Bézout gives a solution of ad = z modulo b. Since b is odd, an odd representative occurs in every interval of 2b consecutive integers. Each chosen eighth has length K/8 ≥ 2b. Set c = (ad − z)/b.
2. **Preserve the bounds.** The gap implies HK ≥ 2Q. Hence bd ≥ 9HK/16 > Q. The two terms ad and z have the same weak sign and both have magnitude at most bd. Thus |c| ≤ d. Any common divisor of c and d divides z, and d is odd. This proves primitivity at the new scale.
3. **Realize a path.** Each congruence defines a nonempty closed subset of the 2-adic integers since the denominator is a unit. The determinant identity ad − cb = z gives nesting. Mathlib's compactness of the 2-adic integers supplies a common point. A rational point would have a fixed short pair at all late scales. The same-scale determinant estimate would then force consecutive determinants to vanish, contradicting their exact magnitude Q.
4. **Read the bits back.** At a common point, two primitive pairs at the same scale have zero determinant. Their positive denominators must coincide, so the eighth containing that denominator recovers the bit. Classical choice of a point for each path therefore gives an injection.

See `coded_denominator`, `next_slope`, `point_exists`, `common_den` and `supercritical`. The theorem makes no general classification at equality or for mixed schedules. It does not identify the irrational examples with Hodge classes or motives.

## Separate supporting results

The [catalog](AbsoluteHodge/Paper/Statements.lean) and [claim map](CLAIM_MAP.tsv) contain 20 supporting mathematical results, five examples inhabiting the input structures and five deductions from [explicit inputs](AbsoluteHodge/Defs/Inputs.lean). These 30 declarations are outside the comparison. In particular, the supporting deduction for Theorem 1.1 takes short relations and the equality of the two residue measurements as inputs. The paper supplies the geometric construction, pullbacks, comparison maps and descent arguments. The examples show that the interfaces can be inhabited. They do not prove those inputs for all varieties.

The [audit](PrintAxioms.lean) reports the dependencies of all 31 named results. The permitted axioms are propositional extensionality, classical choice and quotient soundness. See [How to verify](README.md). For extended comparison run `lake comparator --paranoid`. For separate replay of the library and solution run `bash scripts/kernel_replay.sh` with ripgrep, GNU time and the checkers installed. This uses the default and paranoid Lean checkers, Lean4Lean, NanoDa, con-leche and con-ron. It excludes the independent statement module.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
