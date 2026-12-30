# Erdős Problem #107 (Happy Ending / Convex Polygons) — Standalone Lean 4.37.1 Partial Formalization (v1.0.0)

Self-contained Lean 4.37.1 formalization (5 modules, 36 verified theorems, standard axioms `{propext, Classical.choice, Quot.sound}` only) establishing verified partial structural bounds for **Erdős Problem #107 (Happy Ending / Convex Polygons)**.

> **Scope & Epistemic Honesty:** This release does **not** claim full settlement of Erdős Problem #107. All theorems are verified directly by the Lean 4.37.1 kernel with zero unproven placeholders and zero external axioms.

## Verified Modules

| Module | Theorems | Highlight |
| :--- | :---: | :--- |
| `Erdos107/AffineThreshold.lean` | 14 | `affine_quotient_gt_of_neg_pos` |
| `Erdos107/OrderedThreshold.lean` | 4 | `card_finset_chain_le` |
| `Erdos107/RankImplication.lean` | 10 | `rankOK_iff_exists_threshold` |
| `Erdos107/GuardedReachability.lean` | 7 | `active_reachable_mono` |
| `Erdos107/SupportInterpolation.lean` | 1 | `interpolate` |

## Build

```bash
lake build
```
