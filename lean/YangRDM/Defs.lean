import Mathlib

/-!
# Yang's conjecture on fermionic reduced density matrices: definitions

This file contains every definition that occurs in the final statements (`Main.lean`).
It depends only on Mathlib.

* `Fk ι` is the fermionic Fock space over the orbitals `ι`. The basis vector labelled by the finite
  set `S = {i₁ < ⋯ < i_N}` is the Slater determinant `e_{i₁} ∧ ⋯ ∧ e_{i_N}`.
* `ann i` is the annihilator of the orbital `i`.
* `IsState N ρ` says that `ρ` is a density operator (positive, trace one) on the `N`-particle space.
* `rdm K ρ` is the matrix of the `K`-particle reduced density matrix in the Slater basis of `∧^K`,
  `γ_{I,J} = Tr (ρ a_J^* a_I)`, normalised so that its trace is `N choose K`.
* `yang K n m` is Yang's value for `N = 2 n` particles in `M = 2 m` orbitals.
* `eigs ι K N` is the set of all eigenvalues of all `K`-particle reduced density matrices of
  `N`-particle states, so its greatest element is the largest possible value of `λ_max(γ^(K))`.
-/

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Fock space over the orbitals `ι`: a vector gives an amplitude to every set of occupied orbitals. -/
abbrev Fk (ι : Type*) [Fintype ι] [LinearOrder ι] := EuclideanSpace ℂ (Finset ι)

/-- the sign `(-1)^#{j ∈ S : j < i}` -/
noncomputable def sg (i : ι) (S : Finset ι) : ℂ := (-1) ^ (S.filter (· < i)).card

/-- The annihilator of orbital `i`: `(a_i f)(S) = (-1)^#{j ∈ S : j < i} f(S ∪ {i})` for `i ∉ S`,
and `0` for `i ∈ S`. -/
noncomputable def ann (i : ι) : Fk ι →ₗ[ℂ] Fk ι where
  toFun f := WithLp.toLp 2 fun S => if i ∈ S then 0 else sg i S * f (insert i S)
  map_add' f g := by
    ext S; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' z f := by
    ext S; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- `f` has exactly `N` particles: its amplitude vanishes on every set whose size is not `N`. -/
def IsN (N : ℕ) (f : Fk ι) : Prop := ∀ S : Finset ι, S.card ≠ N → f S = 0

/-- `ρ` is an `N`-particle state: a positive operator of trace one whose range consists of
`N`-particle vectors. -/
structure IsState (N : ℕ) (ρ : Fk ι →ₗ[ℂ] Fk ι) : Prop where
  pos : ρ.IsPositive
  trace_one : LinearMap.trace ℂ (Fk ι) ρ = 1
  particles : ∀ f, IsN N (ρ f)

/-- The `K`-element sets of orbitals, which label the Slater basis of `∧^K`. -/
abbrev Sl (ι : Type*) (K : ℕ) := {I : Finset ι // I.card = K}

/-- The product `a_{i₁} ⋯ a_{i_K}` for `I = {i₁ < ⋯ < i_K}`. -/
noncomputable def annI {K : ℕ} (I : Sl ι K) : Fk ι →ₗ[ℂ] Fk ι :=
  (List.ofFn fun j : Fin K => ann (I.1.orderEmbOfFin I.2 j)).prod

/-- The `K`-particle reduced density matrix, `γ_{I,J} = Tr (ρ a_J^* a_I)`. -/
noncomputable def rdm (K : ℕ) (ρ : Fk ι →ₗ[ℂ] Fk ι) : Matrix (Sl ι K) (Sl ι K) ℂ := fun I J =>
  LinearMap.trace ℂ (Fk ι) (ρ ∘ₗ LinearMap.adjoint (annI J) ∘ₗ annI I)

/-- Yang's value for `K` particles out of `N = 2 n` in `M = 2 m` orbitals. For `K = 2 k` it is
`C(n,k) C(m-n+k,k) / C(m,k)` and for `K = 2 k + 1` it is `C(n-1,k) C(m-n+k,k) / C(m-1,k)`. -/
noncomputable def yang (K n m : ℕ) : ℝ :=
  if Even K then (n.choose (K / 2) : ℝ) * ((m - n + K / 2).choose (K / 2) : ℝ) / (m.choose (K / 2) : ℝ)
  else ((n - 1).choose (K / 2) : ℝ) * ((m - n + K / 2).choose (K / 2) : ℝ) / ((m - 1).choose (K / 2) : ℝ)

/-- All eigenvalues of all `K`-particle reduced density matrices of `N`-particle states. -/
def eigs (ι : Type*) [Fintype ι] [LinearOrder ι] (K N : ℕ) : Set ℝ :=
  {l | ∃ ρ : Fk ι →ₗ[ℂ] Fk ι, IsState N ρ ∧ ∃ x : Sl ι K → ℂ, x ≠ 0 ∧ (rdm K ρ).mulVec x = (l : ℂ) • x}

end YangRDM
