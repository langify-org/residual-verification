-- 1. Algebra: language-independent verification contracts & combinators
import Residual.Algebra.Cert
import Residual.Algebra.Tool
import Residual.Algebra.SpecGraph

-- 2. Kernel: orthogonal semantic micro-calculi (each has zero internal imports)
import Residual.Kernel.RefTy
import Residual.Kernel.Boundary
import Residual.Kernel.Affine
import Residual.Kernel.Effect

-- 3. Bridge: cross-layer instantiations connecting Kernel models to Algebra contracts
import Residual.Bridge.SealLocalizer
import Residual.Bridge.ModularBoundary
import Residual.Bridge.EffectBridge
import Residual.Bridge.ValueEffect
import Residual.Bridge.ContractBridge
import Residual.Bridge.SymArith

-- 4. Audit: anti-rot counterexamples & concrete regression scenarios
import Residual.Audit.AlgebraCounterexamples
import Residual.Audit.KernelCounterexamples
import Residual.Audit.BridgeCounterexamples
import Residual.Audit.Scenarios
