import Mathlib

noncomputable def nsitEntropyBound (v : ℝ) : ℝ :=
  3 - 2 * Real.log (1 + Real.sqrt (1 - 4*v)) / Real.log 2

def wishpool_target_prop : Prop :=
  StrictMonoOn nsitEntropyBound (Set.Icc (0:ℝ) (1/4)) ∧
  ContinuousOn nsitEntropyBound (Set.Icc (0:ℝ) (1/4)) ∧
  nsitEntropyBound 0 = 1 ∧ nsitEntropyBound (1/4) = 3
