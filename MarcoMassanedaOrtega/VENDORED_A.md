# Vendored files (portA)

Source: `MR2006561/MarcoMassanedaOrtega/`. All files became modules with
`@[expose] public noncomputable section`; `import OrtegaCerdaMultipliers` and `Bridge` were removed.

## `Doubling/Basic.lean` (from `Doubling/Basic.lean`)

Dropped: `massRadius_nonneg`, `massRadius_le_add_dist` (the statements of
`AnalysisToolkit.massRadius_nonneg`, `AnalysisToolkit.massRadius_le_add_dist`, which replace them).
`rhoClosedBall` of the source `Basic.lean` is not ported (nothing uses it here).
Added: `IsDoublingMeasure.isUnifLocDoublingMeasure` (bridge to the common library).

| source | replacement |
|---|---|
| `OC.measure_sphere_plane` | `IsUnifLocDoublingMeasure.measure_sphere_eq_zero` |
| `OC.measure_eq_zero_of_isPorous_plane`, `OC.isPorous_line` | `IsPorous.measure_eq_zero`, `isPorous_setOf_sub_mem` |
| `OC.IsLocDoublingM.measure_closedBall` | `IsUnifLocDoublingMeasure.measure_closedBall_eq_measure_ball` |
| `OC.continuous_measure_ball_plane` | `IsUnifLocDoublingMeasure.continuous_measure_ball` |
| `OC.IsLocDoublingM.massRadiusM_pos`, `…measure_ball_massRadiusM` | `massRadius_pos`, `measure_ball_massRadius` |
| `OC.measure_ball_lt_one_of_lt_massRadiusM` | `measure_ball_lt_one_of_lt_massRadius` |
| `OC.lipschitzWith_massRadiusM` | `lipschitzWith_massRadius` |
| `massRadius_antitone_measure` (proof) | `massRadius_anti` |
| `OC.rpow_logb_comm` | private copy (the library's is private) |
| `IsSubharmonicWeight` fields `finite_of_compact`, `carried`, `laplacian_eq` | `measure_lt_top`, `measure_compl`, `integral_mul_laplacian` |
