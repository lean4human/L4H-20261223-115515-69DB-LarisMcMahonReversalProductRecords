import Target
import Rows
import RepdigitAudit

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨reversal_table, reversal_first_indices, reversal_repdigit_finite, ?_⟩
  decide +kernel
