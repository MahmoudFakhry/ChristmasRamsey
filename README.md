# A Christmas Miracle
## An 18.73438331492ᵏ upper bound for three-colour Ramsey numbers

Mahmoud Fakhry, University of Nevada, Reno

For positive orders a, b, c, the logarithm of the three-colour Ramsey number is at most 0.9767868385(a + b + c) + C for one absolute constant C. Consequently the diagonal exponential growth rate is strictly below 18.73438331492. The bound holds for all sufficiently large k. The proof gives no explicit starting order.

The comparison uses additional two-colour supports and a translated polynomial to improve the estimate at equal orders. See Theorem 1 of [the manuscript](ChristmasMiracle.pdf).

### Reproducing this port

The paper describes the earlier Lean 4.35.0 project. This repository uses Lean 4.37.1. ChristmasChallenge.lean contains the statements with intentional holes. ChristmasSolution.lean proves them. The solution includes 114 unchanged modules from the CC BY 4.0 port credited below. They are built as local sources. The challenge imports Mathlib alone.

| Result | Earlier declaration in RefinedRamsey | Submitted declaration |
|---|---|---|
| Uniform estimate | all_orders | ChristmasRamsey.uniform |
| Growth and strict rounding | limiting | ChristmasRamsey.growth |
| Finite colouring threshold | finite_colouring | ChristmasRamsey.diagonal |

The uniform theorem exhibits a winning order, so the least winning order satisfies its upper bound. The diagonal theorem uses the floor of the exponential threshold. The strict asymptotic inequality follows from the strict margin in the growth theorem.

Run from the project root with the pinned toolchain and manifest.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import ChristmasSolution
#print axioms ChristmasRamsey.uniform
#print axioms ChristmasRamsey.growth
#print axioms ChristmasRamsey.diagonal
LEAN
```

Each declaration should list only propext, Classical.choice and Quot.sound. On Linux with bubblewrap run `bash scripts/verify-comparator.sh` for the independent comparison.

### Attribution

This project adapts Nikita Lebedev’s [simultaneous affine bounds](https://github.com/Farland-science/three-color-ramsey/tree/14e2e58d7da575c55e327aeb27f26e245f74dd4c) and uses his [Lean 4.37.1 port](https://github.com/Farland-science/three-color-ramsey/tree/dc307427f06f22a2e295e8b32c5641366d1895e8), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Changes include comparison constants, additional supports, translated polynomial estimates, certificates, module organization and statement interfaces. No endorsement is implied. The project licence does not change the terms of external sources or dependencies. The automation and review disclosures are in formalization.yaml.
