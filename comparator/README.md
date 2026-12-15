<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Independent Statement Comparison (`comparator/`)

This directory holds the independent comparison target for the Lean 4 formalization under `../lean/`:

- `Challenge.lean` — standalone `sorry`-stubbed statements for all 30 mapped declarations (`AbsoluteHodge.pullback_reduction_from_number_field` through `AbsoluteHodge.prop_5_1_paired_flag_generation`), importing only `AbsoluteHodge.Defs.Core` and `AbsoluteHodge.Defs.Inputs` with zero inline tactics in any theorem signature.
- `comparator.json` — configuration for `lake comparator` naming `challenge_module` (`Challenge`), `solution_module` (`AbsoluteHodge`), all 30 `theorem_names`, and the three permitted kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

To verify exact definitional signature matching and permitted kernel axioms against `../lean/`, run `lake comparator` against `comparator.json` in an environment where both `Challenge` and `AbsoluteHodge` are built.
