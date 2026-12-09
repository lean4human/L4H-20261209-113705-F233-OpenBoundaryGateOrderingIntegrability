import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
The operator definitions follow TrureTuring's OpenIntegrableCircuitIntegrability
module (Apache-2.0). The auxiliary site is `none`, and physical site `i + 1`
of the paper is `some i` in an operator with an auxiliary factor.
-/

open scoped BigOperators

noncomputable def OpenCircuit.oneOp {Sites Local : Type*} [DecidableEq Sites] [Fintype Local]
    (i : Sites) (B : Matrix Local Local ℂ) : Module.End ℂ ((Sites → Local) → ℂ) where
  toFun f x := ∑ p, B (x i) p * f (Function.update x i p)
  map_add' f g := by funext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext x; simp [Finset.mul_sum, mul_left_comm, mul_assoc]

noncomputable def OpenCircuit.twoOp {Sites Local : Type*} [DecidableEq Sites] [Fintype Local]
    (i j : Sites) (R : Matrix (Local × Local) (Local × Local) ℂ) :
    Module.End ℂ ((Sites → Local) → ℂ) where
  toFun f x := ∑ p, R (x i, x j) p * f (Function.update (Function.update x i p.1) j p.2)
  map_add' f g := by funext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext x; simp [Finset.mul_sum, mul_left_comm, mul_assoc]

noncomputable def OpenCircuit.checkedR {Local : Type*} [Fintype Local] [DecidableEq Local]
    (R : Matrix (Local × Local) (Local × Local) ℂ) : Matrix (Local × Local) (Local × Local) ℂ :=
  (Equiv.prodComm _ _).toPEquiv.toMatrix * R

noncomputable def OpenCircuit.partialTraceLeft {A B : Type*} [Fintype A]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b d => ∑ a, joint (a, b) (a, d)

/-- Trace over the auxiliary factor without normalization. -/
noncomputable def OpenCircuit.partialTrace {Sites Local : Type*} [Fintype Sites] [DecidableEq Sites]
    [Fintype Local] [DecidableEq Local] (F : Module.End ℂ ((Option Sites → Local) → ℂ)) :
    Module.End ℂ ((Sites → Local) → ℂ) :=
  (LinearMap.toMatrixAlgEquiv' (R := ℂ)).symm
    (OpenCircuit.partialTraceLeft
      (Matrix.reindex (Equiv.piOptionEquivProd (β := fun _ : Option Sites => Local))
        (Equiv.piOptionEquivProd (β := fun _ : Option Sites => Local))
        (LinearMap.toMatrixAlgEquiv' (R := ℂ) F)))

noncomputable def OpenCircuit.leftGate {Sites Local : Type*} [Fintype Sites] [DecidableEq Sites]
    [Fintype Local] [DecidableEq Local] (KL : Matrix Local Local ℂ) (p : Sites)
    (C : Matrix (Local × Local) (Local × Local) ℂ) : Module.End ℂ ((Sites → Local) → ℂ) :=
  OpenCircuit.partialTrace
    (OpenCircuit.oneOp none KL * OpenCircuit.twoOp (some p) none (OpenCircuit.checkedR C))

/-- The explicit double-row transfer matrix on `N + 1` physical sites. -/
noncomputable def OpenCircuit.transfer (N D : ℕ)
    (R : ℂ → ℂ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (KR KL : ℂ → Matrix (Fin D) (Fin D) ℂ) (u : ℂ) (θ : Fin (N + 1) → ℂ) :
    Module.End ℂ ((Fin (N + 1) → Fin D) → ℂ) :=
  OpenCircuit.partialTrace (OpenCircuit.oneOp none (KL u) *
    (((List.range (N + 1)).reverse.map fun i =>
      OpenCircuit.twoOp none (some (Fin.ofNat (N + 1) i)) (R u (θ (Fin.ofNat (N + 1) i)))).prod) *
    OpenCircuit.oneOp none (KR u) *
    ((List.range (N + 1)).map fun i =>
      OpenCircuit.twoOp (some (Fin.ofNat (N + 1) i)) none (R (θ (Fin.ofNat (N + 1) i)) (-u))).prod)

/-- Labels `0` and `N + 1` denote the right and left reflection gates. -/
noncomputable def OpenCircuit.gate (N D : ℕ)
    (R : ℂ → ℂ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (KR KL : ℂ → Matrix (Fin D) (Fin D) ℂ) (κ : ℂ) :
    ℕ → Module.End ℂ ((Fin (N + 1) → Fin D) → ℂ)
  | 0 => OpenCircuit.oneOp 0 (KR κ)
  | i + 1 => if i = N then OpenCircuit.leftGate (KL κ) (Fin.last N) (R κ (-κ))
    else OpenCircuit.twoOp (Fin.ofNat (N + 1) i) (Fin.ofNat (N + 1) (i + 1))
      (OpenCircuit.checkedR (R κ (-κ)))

/-- Multiplication is in operator order, so the rightmost factor acts first. -/
noncomputable def OpenCircuit.circuitProduct (N D : ℕ)
    (R : ℂ → ℂ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (KR KL : ℂ → Matrix (Fin D) (Fin D) ℂ) (κ : ℂ) (π : Equiv.Perm (Fin (N + 2))) :
    Module.End ℂ ((Fin (N + 1) → Fin D) → ℂ) :=
  (List.ofFn fun i => OpenCircuit.gate N D R KR KL κ (π i).val).prod

/-- García Fernández–Paletta–Retore, arXiv:2607.02093v1, §3.1.2, with the
pairwise transfer commutation of Eq. (12) used as the integrable-model property. -/
def wishpool_target_prop : Prop :=
  ∀ (N D : ℕ) (R : ℂ → ℂ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (KR KL : ℂ → Matrix (Fin D) (Fin D) ℂ) (g : ℂ → ℂ) (κ : ℂ), 1 ≤ N →
    (∀ u, R u u = g u • (Equiv.prodComm _ _).toPEquiv.toMatrix) →
    g κ ≠ 0 → g (-κ) ≠ 0 →
    ∀ π : Equiv.Perm (Fin (N + 2)), ∃ θ : Fin (N + 1) → ℂ, ∃ c : ℂ,
      (∀ i, θ i = κ ∨ θ i = -κ) ∧ c ≠ 0 ∧
      OpenCircuit.circuitProduct N D R KR KL κ π = c • OpenCircuit.transfer N D R KR KL κ θ ∧
      ((∀ u v, Commute (OpenCircuit.transfer N D R KR KL u θ)
          (OpenCircuit.transfer N D R KR KL v θ)) →
        ∀ u, Commute (OpenCircuit.circuitProduct N D R KR KL κ π)
          (OpenCircuit.transfer N D R KR KL u θ))
