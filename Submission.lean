import FtpEvalBench.NSchanuel_schanuel_conjecture
import Affine.AuxEnd

namespace Submission

theorem solution : Problem.Target := by
  intro n z h
  exact Schanuel.AuxEnd.statement n z h

end Submission
