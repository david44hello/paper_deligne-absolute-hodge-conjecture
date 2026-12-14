# A sharp sampling threshold for dyadic rationality

How often must a 2-adic integer satisfy a short linear congruence to force rationality? At scale N, the integer coefficients a, b must be nonzero as a pair and both smaller in absolute value than 2^(3N). The test asks that a + bx vanish modulo 2^(10N).

Lean proves a dichotomy for strictly increasing natural scales starting at least at two. If successive ratios are eventually below 7/3, passing all sufficiently late tests characterizes rationality. If every ratio exceeds 7/3, an injective family of irrational examples indexed by infinite binary sequences passes every test. Thus doubling the scale still detects rationality, while tripling it admits a continuum of irrational examples.

[Paper](https://doi.org/10.5281/zenodo.25167382) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The single comparison extends the scalar argument in Step 3 of Theorem 4.1. The paper supplies the geometric argument for the original relations. The comparison makes no assertion about the Absolute Hodge Conjecture or the geometric origin of the irrational examples.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
