import Target
import Mathlib

theorem wishpool_solution : wishpool_target_prop := by
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have argumentContinuous : Continuous (fun v : ℝ => 1 + Real.sqrt (1 - 4 * v)) := by
    fun_prop
  have logContinuous : Continuous (fun v : ℝ => Real.log (1 + Real.sqrt (1 - 4 * v))) := by
    refine Real.continuousOn_log.comp_continuous argumentContinuous ?_
    intro v
    have positive : 0 < 1 + Real.sqrt (1 - 4 * v) := by positivity
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using positive.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy xy
    have rootLT : Real.sqrt (1 - 4 * y) < Real.sqrt (1 - 4 * x) :=
      Real.sqrt_lt_sqrt (by linarith [hy.2]) (by linarith)
    have logLT := Real.log_lt_log (by positivity : 0 < 1 + Real.sqrt (1 - 4 * y))
      (show 1 + Real.sqrt (1 - 4 * y) < 1 + Real.sqrt (1 - 4 * x) by linarith)
    have divided := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left logLT (by norm_num : (0 : ℝ) < 2)) logTwoPos
    unfold nsitEntropyBound
    linarith
  · exact (continuous_const.sub ((continuous_const.mul logContinuous).div_const _)).continuousOn
  · norm_num [nsitEntropyBound]
  · norm_num [nsitEntropyBound]
