# Limiting Proportions of Fix-Free and Symmetric Prefix Length Spectra at a Fixed Kraft Sum

<!-- Palomar badge placeholder: insert after registration -->
<!-- Palomar Registry ID: PALOMAR-YYYY-MM-DD-NNNNNN v1 -->

Standalone Lean 4 (v4.29.1) formalization accompanying the paper *"Limiting Proportions of Fix-Free and Symmetric Prefix Length Spectra at a Fixed Kraft Sum"*.

## Build and Verification

```bash
lake exe cache get
lake build
```

All exported theorems in `Solution.lean` match `Challenge.lean` (see `comparator.json`), contain zero `sorry` and zero `native_decide`, and depend only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Paper Alignment

| Paper Result | Declaration in `Challenge.lean` |
|---|---|
| Theorem 1.1 (exponential convergence & strict separation) | `FixFreeSpec.main_rates` |
| Theorem 1.1 (residue-class limits & half-Kraft full density) | `FixFreeSpec.paper_main_residue_limits` |
| Theorem 1.2(i) (general $q$-ary pointwise full-density criterion) | `FixFreeSpec.full_density_criterion` |
| Theorem 1.2(ii) (general $q$-ary strict $3/4$ conjecture equivalence) | `FixFreeSpec.qary_three_quarters_criterion` |
| Theorem 1.2(iii) (strict rate loss above $3/4$) | `FixFreeSpec.strict_loss_above_three_quarters` |
| Theorem 1.3 (Kraft-equality boundary for symmetric prefix codes) | `FixFreeSpec.unit_boundary_cumulative` |
| Proposition 1.4(i) (first-palindrome capacity dichotomy) | `FixFreeSpec.pal_capacity_dichotomy` |
| Proposition 1.4(ii) (explicit Perron root enclosures) | `FixFreeSpec.perron_root_enclosures` |
| Proposition 1.4(iii) (quantitative separation lower bound) | `FixFreeSpec.quantitative_ratio_gap` |

## License

Licensed under Apache-2.0 (see `LICENSE`).
