# Exact Maximum Determinants of Sparse Zero-One Matrices

Jin Xu · [Preprint v1](https://doi.org/10.5281/zenodo.25629519) · [PDF](https://zenodo.org/records/25629519/preview/main.pdf)

This independent proof snapshot contains the Lean sources of the v1 archive, with a comparison interface and no manuscript files. Run `lake exe cache get`, `lake build` and `lake comparator --json` using Lean 4.37.1 on Linux with bubblewrap. Mathlib and its dependencies are pinned in the manifest. The workflow runs the official full mechanical preflight. It does not register the project.

[Challenge.lean](Challenge.lean) imports only Mathlib and gives the definitions and statements to audit. Its intentional proof placeholders stand for the results to be checked. [Solution.lean](Solution.lean) imports the actual development, which does not use Challenge. The top-level proof module is [SparseDet.lean](SparseDet.lean). A reader should check the statement index against the paper. No search table is required to prove the theorems.

## Scope

The 192 comparisons cover all 29 groups in the preprint's statement index. They include 189 public results of this project and the three stated inputs concerning the density-three bound. In the main namespace, start with `upper`, `envelope`, `exact_maximum`, `prescribed_maximum`, `support_iff`, `plateau_iff`, `first_order`, `prescribed_first`, `uniform_gap` and `near_iff`. The budget counts all ones including diagonal entries. A completed sequence in `Peels` always ends with no unit line. The gap constant is not asserted to be optimal.

## Attribution

- Original code and comparison interface © 2026 Jin Xu, [MIT](LICENSE). OpenAI Codex assisted the research, proofs, code, writing and verification setup.
- The 37 modules in [SparseComponent](SparseComponent) and their corresponding definitions and statements in the comparison interface are from [John Tripodo's Lean development](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/tree/08a617e59bf0759ac97d20a3e35b14be9715e522), © 2026 John Tripodo, [MIT](SparseComponent/LICENSE). See also [the density theorem](https://hexagonmath.org/2610.00457v2).
- The preprint gives the mathematical background, including the [earlier exponential bound and low-degree method](https://doi.org/10.1016/j.laa.2022.03.020).

## Statement index

| Group | Paper | Lean targets |
| --- | --- | --- |
| U | Abstract, Thm 1, (1)–(2) | `SparseDet.upper`, `SparseDet.envelope`, `SparseDet.high_bound` |
| L | Abstract, Thm 1, §1.1, §3.3 | `SparseDet.pad`, `SparseDet.Realizes.add`, `SparseDet.Realizes.repeat`, `SparseDet.triangle_data`, `SparseDet.triangle_realizes`, `SparseDet.theta_data`, `SparseDet.theta_realizes`, `SparseDet.construct`, `SparseDet.attain`, `SparseDet.exact_maximum` |
| P | Abstract, Thm 1, §3.3 | `SparseDet.Realizes.padTo`, `SparseDet.one_extra`, `SparseDet.two_extra`, `SparseDet.four_extra`, `SparseDet.attain_exact`, `SparseDet.prescribed_maximum` |
| A301370 | §1 after (2) | `SparseDet.signed_witness`, `SparseDet.full_two`, `SparseDet.twice_order` |
| A | §1.1, §2, Lemma 6 | `SparseDet.best_pos`, `SparseDet.best_period`, `SparseDet.best_mono`, `SparseDet.best_three`, `SparseDet.best_pair`, `SparseDet.best_mul`, `SparseDet.best_strict`, `SparseDet.rise_iff`, `SparseDet.best_strict_four`, `SparseDet.best_strict_six`, `SparseDet.remainder_three`, `SparseDet.remainder_pair` |
| C | §2, (4), Lemma 7 | `SparseDet.edge_ge_of_det`, `SparseDet.general_edgeCount_minor`, `SparseDet.remaining_budget`, `SparseDet.second_neighbor`, `SparseDet.two_neighbors_only`, `SparseDet.pair_expansion`, `SparseDet.unit_step`, `SparseDet.peel_one`, `SparseDet.forced_branch`, `SparseDet.square_branch`, `SparseDet.middle_line`, `SparseDet.adjacent_lines`, `SparseDet.low_bound` |
| D | §3.1, (5)–(6), §4 | `SparseDet.deficit_pos`, `SparseDet.dense_slope`, `SparseDet.dense_log`, `SparseDet.dense_regular_round`, `SparseDet.log_successor_gap`, `SparseDet.dense_exception_round`, `SparseDet.dense_log_round`, `SparseDet.dense_bound`, `SparseDet.dense_required_loss`, `SparseDet.dense_loss_exact`, `SparseDet.tight_dense_cost`, `SparseDet.dense_eq_main`, `SparseDet.dense_eq`, `SparseDet.dense_joined`, `SparseComponent.TotalOnes.determinant_total_ones`, `SparseComponent.TotalOnes.determinant_total_ones_equality_iff`, `SparseComponent.TotalOnes.minimum_degree_log_bound` |
| O | §3.2 | `SparseDet.det_row_difference_le`, `SparseDet.cubic_overlap`, `SparseDet.exclude_overlap`, `SparseDet.triples_bound`, `SparseDet.no_tiny_eq` |
| S | §3.3, (7)–(8) | `SparseDet.all_three`, `SparseDet.cubic_cap`, `SparseDet.small_log`, `SparseDet.cubic_moments`, `SparseDet.cubic_logs`, `SparseDet.small_log_sum`, `SparseDet.cubic_small_strict`, `SparseDet.cubic_small`, `SparseDet.no_cubic_eq` |
| R | §4 opening | `SparseDet.Tight.ne`, `SparseDet.Tight.tr`, `SparseDet.Joined.tr`, `SparseDet.efficient_cost`, `SparseDet.Tight.unit`, `SparseDet.no_square_two` |
| R6 | §4 Lemma 8 | `SparseDet.rowDegree_minor`, `SparseDet.columnDegree_minor`, `SparseDet.two_neighbor` |
| R7 | §4 Lemma 9 | `SparseDet.center_step`, `SparseDet.center_degrees`, `SparseDet.cycle_eq`, `SparseDet.center_eq`, `SparseDet.cycle_bound` |
| R8 | §4 Lemma 10 | `SparseDet.support_balance`, `SparseDet.joined_minor`, `SparseDet.joined_min`, `SparseDet.after_pair`, `SparseDet.pair_sizes`, `SparseDet.two_sizes`, `SparseDet.joined_types`, `SparseDet.triangle_shape`, `SparseDet.theta_shape`, `SparseDet.triangle_equiv`, `SparseDet.theta_equiv`, `SparseDet.seven_shape` |
| F | §1.1, §4, §6 | `SparseDet.fano_binary`, `SparseDet.fano_gram`, `SparseDet.plane_det`, `SparseDet.fano_det`, `SparseDet.fano_realizes`, `SparseDet.construct_all` |
| E | Abstract, Thm 2, §4 | `SparseDet.colour_card`, `SparseDet.split_support_blocks`, `SparseDet.split_support`, `SparseDet.tight_split`, `SparseDet.units_at_zero`, `SparseDet.tight_partition`, `SparseDet.tight_counts`, `SparseDet.product_iff`, `SparseDet.abs_det_units`, `SparseDet.reindexed_data`, `SparseDet.BlockCounts.sound`, `SparseDet.tight_iff_partition`, `SparseDet.equality_iff` |
| X | §5, §6 | `SparseDet.sign_bound`, `SparseDet.bordered_bound`, `SparseDet.small_order`, `SparseDet.seven_realizes`, `SparseDet.seven_signed` |
| N | Abstract, Thm 4, (3), §6 | `SparseDet.attain_iff_blocks`, `SparseDet.threshold_efficient`, `SparseDet.first_order` |
| T | §1 opening examples, §2 difference table, §6 order table | `SparseDet.seven_gate`, `SparseDet.differences_table`, `SparseDet.orders_table` |
| PEEL | §1.1, §5 | `SparseDet.peeling_exists`, `SparseDet.Peels.data` |
| REG | §5, proof of Thm 3 | `SparseDet.exclude_low_square`, `SparseDet.SquareFreeAtTwo.permute`, `SparseDet.regular_four`, `SparseDet.regular_minimum`, `SparseDet.regular_seven` |
| ERASE | §5, Lemma 11 | `SparseDet.eraseOne_apply`, `SparseDet.eraseOne_binary`, `SparseDet.eraseOne_cost`, `SparseDet.eraseOne_det_sub`, `SparseDet.eraseOne_det`, `SparseDet.pair_sign`, `SparseDet.exceptional_row_zero`, `SparseDet.odd_row_erase` |
| SIX | §1.1, §5 | `SparseDet.Bridge.det`, `SparseDet.size_three_block`, `SparseDet.twin_triangles`, `SparseDet.bridge_of_erasure`, `SparseDet.bridge_canonical_data`, `SparseDet.bridge_iff_canonical` |
| FIVE | §1.1, §5 | `SparseDet.five_rows`, `SparseDet.five_star`, `SparseDet.five_values`, `SparseDet.starFive_data`, `SparseDet.crossFive_data`, `SparseDet.twinFive_data`, `SparseDet.five_distinct`, `SparseDet.five_sort`, `SparseDet.five_cross`, `SparseDet.five_twin`, `SparseDet.FiveShape.value`, `SparseDet.five_shape` |
| FLAT | Abstract, Thm 3, §§1.1,5 | `SparseDet.PlateauEnd.value`, `SparseDet.plateau_iff`, `SparseDet.support_iff` |
| NP | Abstract, Thm 4, §§1.2,6 | `SparseDet.prescribed_first` |
| INV | Abstract, §6, Lemma 12 | `SparseDet.clear_reverse`, `SparseDet.clear_transpose`, `SparseDet.clear_lift`, `SparseDet.clear_border`, `SparseDet.clear_unit`, `SparseDet.clears_of_abs_det_dvd`, `SparseDet.Clears.submatrix`, `SparseDet.Clears.direct_sum`, `SparseDet.BlockCounts.clears` |
| GL | §6, (9), proof of Thm 5 | `SparseDet.gap_step`, `SparseDet.gap_quantum`, `SparseDet.gap_branch`, `SparseDet.gap_forced`, `SparseDet.gap_low` |
| GD | §6, proof of Thm 5 | `SparseDet.cubic_divides`, `SparseDet.gap_dense` |
| G | Abstract, Thm 5, §§1.2,6 | `SparseDet.gap_at`, `SparseDet.uniform_gap`, `SparseDet.near_iff`, `SparseDet.below_threshold`, `SparseDet.prescribed_below` |
