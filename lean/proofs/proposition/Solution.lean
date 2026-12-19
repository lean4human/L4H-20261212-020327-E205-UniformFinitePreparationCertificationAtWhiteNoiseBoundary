import Target
import FrozenBridge

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro d m hd _
  dsimp only
  intro M hM hsum hbad
  exact WhiteNoise.finite_index_witness M hd hM hsum hbad
