import JointRegion

/-! Exact sampling for every matroid and every feasible rational input.
The two volume computations are uniform and run within the allowance
of the rare branch. The resulting controller and polynomial are
independent of the ground set, oracle and input point. -/

open BasisSampling.Program.Tape

theorem solution : Atlas500.GroupC.TCS2861 :=
  sufficient_volumes implement_tile implement_joint
