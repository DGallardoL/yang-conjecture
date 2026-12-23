import YangRDM.Legs

/-!
# Audit

This file restates the main results with every value written out, for the orbitals `0, …, M - 1`,
and it records the axioms used by every theorem quoted in the article. The commands
`#guard_msgs` make the build fail if one of these lists ever changes.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The definitions describe the usual objects -/

/-- The annihilators satisfy the canonical anticommutation relations. -/
theorem ann_anticommute (i j : ι) :
    ann i * ann j + ann j * ann i = (0 : Fk ι →ₗ[ℂ] Fk ι) ∧
      ann i * star (ann j) + star (ann j) * ann i = if i = j then (1 : Fk ι →ₗ[ℂ] Fk ι) else 0 :=
  ⟨car_ann.anti i j, car_ann.car i j⟩

theorem trace_star (X : Fk ι →ₗ[ℂ] Fk ι) :
    LinearMap.trace ℂ (Fk ι) (star X) = (starRingEnd ℂ) (LinearMap.trace ℂ (Fk ι) X) := by
  let b := stdOrthonormalBasis ℂ (Fk ι)
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_star_right, inner_conj_symm]

/-- A reduced density matrix is Hermitian. -/
theorem rdm_isHermitian {K N : ℕ} {ρ : Fk ι →ₗ[ℂ] Fk ι} (hρ : IsState N ρ) : (rdm K ρ).IsHermitian := by
  ext I J
  have hs : star ρ = ρ := by rw [LinearMap.star_eq_adjoint]; exact hρ.pos.adjoint_eq
  have e : ∀ I J : Sl ι K, rdm K ρ I J = LinearMap.trace ℂ (Fk ι) (ρ * (star (annI J) * annI I)) := by
    intro I J; rw [LinearMap.star_eq_adjoint]; rfl
  rw [Matrix.conjTranspose_apply, e, e, Complex.star_def, ← trace_star, star_mul, star_mul, star_star, hs,
    LinearMap.trace_mul_comm]

/-- A reduced density matrix is positive semidefinite. Hence all its eigenvalues are real, and the set
`eigs` contains all of them. -/
theorem rdm_posSemidef {K N : ℕ} {ρ : Fk ι →ₗ[ℂ] Fk ι} (hρ : IsState N ρ) : (rdm K ρ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨rdm_isHermitian hρ, fun x => ?_⟩
  obtain ⟨d, μ, u, hμ, _, _, _, ht⟩ := trace_state hρ (TT (star x))
  rw [rdm_quad, ht]
  have : 0 ≤ ∑ k, μ k * ‖TT (star x) (u k)‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hμ k) (by positivity)
  exact_mod_cast this

/-! ### The main results with explicit values -/

/-- `K = 3`: the greatest eigenvalue of a three-particle reduced density matrix of `N = 2 n` fermions
in `M = 2 m` orbitals is `(n - 1) (m - n + 1) / (m - 1)`. -/
theorem three_explicit {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    IsGreatest {l : ℝ | ∃ ρ : Fk (Fin (2 * m)) →ₗ[ℂ] Fk (Fin (2 * m)), IsState (2 * n) ρ ∧
        ∃ x : Sl (Fin (2 * m)) 3 → ℂ, x ≠ 0 ∧ (rdm 3 ρ).mulVec x = (l : ℂ) • x}
      (((n : ℝ) - 1) * ((m : ℝ) - n + 1) / ((m : ℝ) - 1)) := by
  have h := yang_three (ι := Fin (2 * m)) (by simp) hn hnm
  rwa [yang_three_value (by omega) hnm] at h

/-- `K = 4`: the greatest eigenvalue of a four-particle reduced density matrix of `N = 2 n` fermions
in `M = 2 m` orbitals is `n (n - 1) (m - n + 1) (m - n + 2) / (2 m (m - 1))`. -/
theorem four_explicit {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    IsGreatest {l : ℝ | ∃ ρ : Fk (Fin (2 * m)) →ₗ[ℂ] Fk (Fin (2 * m)), IsState (2 * n) ρ ∧
        ∃ x : Sl (Fin (2 * m)) 4 → ℂ, x ≠ 0 ∧ (rdm 4 ρ).mulVec x = (l : ℂ) • x}
      ((n : ℝ) * (n - 1) * ((m : ℝ) - n + 1) * ((m : ℝ) - n + 2) / (2 * m * ((m : ℝ) - 1))) := by
  have h := yang_four (ι := Fin (2 * m)) (by simp) hn hnm
  rwa [yang_four_value hnm] at h

/-- `K = 2`, every `N` and every `M`: the greatest eigenvalue of a two-particle reduced density matrix of
`N` fermions in `M` orbitals is `⌊N/2⌋ (⌊(M-N)/2⌋ + 1) / (⌊N/2⌋ + ⌊(M-N)/2⌋)`. -/
theorem two_explicit {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    IsGreatest {l : ℝ | ∃ ρ : Fk (Fin M) →ₗ[ℂ] Fk (Fin M), IsState N ρ ∧
        ∃ x : Sl (Fin M) 2 → ℂ, x ≠ 0 ∧ (rdm 2 ρ).mulVec x = (l : ℂ) • x}
      (((N / 2 : ℕ) : ℝ) * (((M - N) / 2 : ℕ) + 1) / ((N / 2 : ℕ) + ((M - N) / 2 : ℕ))) := by
  have h := two_all (ι := Fin M) hN (by simpa using hNM)
  rw [Fintype.card_fin] at h
  exact h

/-- `K = 3`, `N` odd or `M` even: the greatest eigenvalue of a three-particle reduced density matrix of `N` fermions
in `M` orbitals is `⌊(N-1)/2⌋ (⌊(M-N)/2⌋ + 1) / (⌊(N-1)/2⌋ + ⌊(M-N)/2⌋)`. -/
theorem three_all_explicit {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M) (h : Odd N ∨ Even M) :
    IsGreatest {l : ℝ | ∃ ρ : Fk (Fin M) →ₗ[ℂ] Fk (Fin M), IsState N ρ ∧
        ∃ x : Sl (Fin M) 3 → ℂ, x ≠ 0 ∧ (rdm 3 ρ).mulVec x = (l : ℂ) • x}
      ((((N - 1) / 2 : ℕ) : ℝ) * (((M - N) / 2 : ℕ) + 1) / (((N - 1) / 2 : ℕ) + ((M - N) / 2 : ℕ))) := by
  have h1 := three_all (ι := Fin M) hN (by simpa using hNM) (by simpa using h)
  rw [Fintype.card_fin] at h1
  exact h1

/-- The three legs `K`, `L = N - K`, `J = M - N`, of any parity. If one of them is at most `2`, or one is `3` and the
two others are not both odd, or one is `4` and the two others are even, then the greatest eigenvalue of a `K`-particle
reduced density matrix of `N = K + L` fermions in `M = K + L + J` orbitals is
`(k+l)! (k+j)! (l+j)! / (k! l! j! (k+l+j)!)` with `k = ⌊K/2⌋`, `l = ⌊L/2⌋`, `j = ⌊J/2⌋`. -/
theorem legs_explicit {K L J : ℕ}
    (h : (K ≤ 2 ∨ L ≤ 2 ∨ J ≤ 2) ∨
      ((K = 3 ∧ ¬(Odd L ∧ Odd J)) ∨ (L = 3 ∧ ¬(Odd K ∧ Odd J)) ∨ (J = 3 ∧ ¬(Odd K ∧ Odd L))) ∨
      ((K = 4 ∧ Even L ∧ Even J) ∨ (L = 4 ∧ Even K ∧ Even J) ∨ (J = 4 ∧ Even K ∧ Even L))) :
    IsGreatest {l : ℝ | ∃ ρ : Fk (Fin (K + L + J)) →ₗ[ℂ] Fk (Fin (K + L + J)), IsState (K + L) ρ ∧
        ∃ x : Sl (Fin (K + L + J)) K → ℂ, x ≠ 0 ∧ (rdm K ρ).mulVec x = (l : ℂ) • x}
      (((K / 2 + L / 2).factorial : ℝ) * ((K / 2 + J / 2).factorial : ℝ) * ((L / 2 + J / 2).factorial : ℝ) /
        (((K / 2).factorial : ℝ) * ((L / 2).factorial : ℝ) * ((J / 2).factorial : ℝ)
          * ((K / 2 + L / 2 + J / 2).factorial : ℝ))) := by
  refine yang_legs (ι := Fin (K + L + J)) (by simp) ?_
  simp only [Known, ← Nat.not_odd_iff_even] at *
  tauto

/-! ### Axioms -/

/-- info: 'YangRDM.ann_anticommute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ann_anticommute

/-- info: 'YangRDM.rdm_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rdm_trace

/-- info: 'YangRDM.rdm_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rdm_posSemidef

/-- info: 'YangRDM.yang_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_two

/-- info: 'YangRDM.yang_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_three

/-- info: 'YangRDM.yang_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_four

/-- info: 'YangRDM.three_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_explicit

/-- info: 'YangRDM.four_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_explicit

/-- info: 'YangRDM.yang_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_attained

/-- info: 'YangRDM.yang_even_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_even_of_odd

/-- info: 'YangRDM.yang_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_swap

/-- info: 'YangRDM.yang_even_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_even_cases

/-- info: 'YangRDM.yang_odd_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_odd_cases

/-- info: 'YangRDM.two_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_explicit

/-- info: 'YangRDM.two_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_all

/-- info: 'YangRDM.yang_two_holes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_two_holes

/-- info: 'YangRDM.yang_legs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms yang_legs

/-- info: 'YangRDM.legs_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms legs_explicit

/-- info: 'YangRDM.three_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_all

/-- info: 'YangRDM.three_all_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_all_explicit

/-- info: 'YangRDM.attained_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms attained_all

/-- info: 'YangRDM.eigs_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eigs_step

/-- info: 'YangRDM.bdN_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bdN_of_top

/-- info: 'YangRDM.lift_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_gen

/-- info: 'YangRDM.BdN.swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BdN.swap

/-- info: 'YangRDM.BdN.holes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BdN.holes

/-- info: 'YangRDM.norm_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_identity

/-- info: 'YangRDM.norm_identity_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_identity_star

/-- info: 'YangRDM.Crit.trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crit.trial

/-- info: 'YangRDM.tensor_tri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tensor_tri

/-- info: 'YangRDM.tensor_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tensor_ker

/-- info: 'YangRDM.bd_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bd_six

/-- info: 'YangRDM.scalar_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalar_main

/-- info: 'YangRDM.step_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_general

/-- info: 'YangRDM.bd_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bd_main

/-- info: 'YangRDM.pair_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_step

end YangRDM
