module

public import Library.Numerics.Float64.LogSumExp.Program
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Exp.Program
public meta import Library.Numerics.Float64.Log.Program
public meta import Library.Numerics.Float64.LogSumExp.Program

@[expose] public section

namespace Library.Numerics.Float64.LogSumExp

verified_compile (exports := [logistic, log1pexp, logsumexp]) compiled := [
  Library.Numerics.Float64.Exp.specialCase, Library.Numerics.Float64.Exp.expCore,
  Library.Numerics.Float64.Exp.expWith, Library.Numerics.Float64.Log.logNear1,
  Library.Numerics.Float64.Log.logCore, Library.Numerics.Float64.Log.logWith,
  Library.Numerics.Float64.Log1p.log1pTail, Library.Numerics.Float64.Log1p.log1p,
  logisticWith, logistic, log1pexpWith, log1pexp, scan, sumShiftedWith, logsumexpWith, logsumexp]

end Library.Numerics.Float64.LogSumExp
