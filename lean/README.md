# Dyadic rationality from sparse short relations

See [the paper](https://doi.org/10.5281/zenodo.25167382), Theorem 4.1, Step 3.

The [single comparison](RegistryChallenge.lean) extends the paper's scalar test on even indices. For strictly increasing natural scales starting at least at two, eventual success characterizes rationality if successive ratios are eventually below 7/3. If every ratio exceeds 7/3, Lean constructs an injective family of irrational 2-adic integers indexed by all infinite binary sequences, each passing every sample.

The [guide](WHAT_TO_READ.md) explains the strict bounds and the 30 separate supporting declarations. The comparison excludes the geometric construction of the short relations and the Absolute Hodge Conjecture.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads the pinned dependencies. The independent statement has one intentional comparison placeholder. The solution and supporting library have none. The command checks the axiom dependencies of 31 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` here to compare the solution with the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
