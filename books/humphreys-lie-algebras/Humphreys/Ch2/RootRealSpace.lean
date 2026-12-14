/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The rational and real root spaces of a Cartan subalgebra (§8.5) -/

open LieAlgebra LieModule
open scoped TensorProduct

namespace HumphreysCh2

variable {F L : Type*} [Field F] [CharZero F]
  [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

/-- **Humphreys §8.5 (p. 40):** The `ℚ`-subspace `E_ℚ` of `H*` spanned over `ℚ` by the roots `Φ`. -/
noncomputable def rootRationalSpan (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    Submodule ℚ (Module.Dual F H) :=
  Submodule.span ℚ (Set.range (fun α : H.root => (α.1 : Module.Dual F H)))

/-- The real Euclidean space `E = ℝ ⊗_ℚ E_ℚ` (Humphreys §8.5, p. 40). -/
abbrev rootRealSpace (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    Type _ :=
  ℝ ⊗[ℚ] rootRationalSpan H

/-- Embedding of a root `α ∈ H.root` into `E_ℚ = rootRationalSpan H`. -/
noncomputable def rootToRational (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α : H.root) : rootRationalSpan H :=
  ⟨(α.1 : Module.Dual F H), Submodule.subset_span ⟨α, rfl⟩⟩

/-- Embedding `α ↦ 1 ⊗ₜ α` of the roots `Φ = H.root` into the real Euclidean space `E = ℝ ⊗_ℚ E_ℚ`. -/
noncomputable def rootToReal (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α : H.root) : rootRealSpace H :=
  (1 : ℝ) ⊗ₜ[ℚ] rootToRational H α

end HumphreysCh2
