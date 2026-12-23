import YangRDM.Vec

/-!
# Critical triples: consequences, rotation of the one-particle basis, existence of maximisers
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- A stationary pair `(c, Ψ)` for `‖T_c Ψ‖²`, with value `lam` and normalised image `χ`. -/
structure Crit (a : ι → (H →ₗ[ℂ] H)) (c : ι → ι → ι → ℂ) (χ Ψ : H) (lam n : ℝ) : Prop where
  car : CAR a
  asym : Asym c
  nc : nsqC c = 1
  nχ : ‖χ‖ = 1
  nΨ : ‖Ψ‖ = 1
  pos : 0 < lam
  sec : Sec a n Ψ
  TΨ : opT c a Ψ = ((√lam : ℝ) : ℂ) • χ
  Tχ : (star (opT c a)) χ = ((√lam : ℝ) : ℂ) • Ψ
  X : ∀ i j k, ⟪χ, a i (a j (a k Ψ))⟫ = ((√lam : ℝ) : ℂ) * (starRingEnd ℂ) (c i j k)

variable {a : ι → (H →ₗ[ℂ] H)} {c : ι → ι → ι → ℂ} {χ Ψ : H} {lam n : ℝ}

namespace Crit

theorem sqrt_ne (hc : Crit a c χ Ψ lam n) : ((√lam : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr hc.pos).ne'

theorem sqrt_mul (hc : Crit a c χ Ψ lam n) : ((√lam : ℝ) : ℂ) * ((√lam : ℝ) : ℂ) = (lam : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hc.pos.le

theorem T_chi (hc : Crit a c χ Ψ lam n) : opT c a χ = 0 := by
  have h1 := congrArg (fun Z : H →ₗ[ℂ] H => Z Ψ) (opT_sq (c := c) hc.car)
  simp only [mul_apply_eq_comp, hc.TΨ, map_smul, LinearMap.zero_apply] at h1
  exact (smul_eq_zero.mp h1).resolve_left hc.sqrt_ne

theorem Tstar_psi (hc : Crit a c χ Ψ lam n) : (star (opT c a)) Ψ = 0 := by
  have h0 := congrArg star (opT_sq (c := c) hc.car)
  rw [star_mul, star_zero] at h0
  have h1 := congrArg (fun Z : H →ₗ[ℂ] H => Z χ) h0
  simp only [mul_apply_eq_comp, hc.Tχ, map_smul, LinearMap.zero_apply] at h1
  exact (smul_eq_zero.mp h1).resolve_left hc.sqrt_ne

theorem chi_eq (hc : Crit a c χ Ψ lam n) : χ = (((√lam : ℝ) : ℂ))⁻¹ • opT c a Ψ := by
  rw [hc.TΨ, smul_smul, inv_mul_cancel₀ hc.sqrt_ne, one_smul]

theorem sec_chi (hc : Crit a c χ Ψ lam n) : Sec a (n - 3) χ := by
  rw [hc.chi_eq]; exact (hc.sec.low (low_opT hc.car)).smul _

theorem inner_psi (hc : Crit a c χ Ψ lam n) (z : H) : ((√lam : ℝ) : ℂ) * ⟪Ψ, z⟫ = ⟪χ, opT c a z⟫ := by
  have h1 : ⟪(star (opT c a)) χ, z⟫ = ⟪χ, opT c a z⟫ := inner_star_left _ _ _
  rw [hc.Tχ, inner_smul_left, Complex.conj_ofReal] at h1
  exact h1

/-- `g_Ψ = g_χ + g_φ`. -/
theorem gram (hc : Crit a c χ Ψ lam n) (i j : ι) : ⟪a i Ψ, a j Ψ⟫ = ⟪a i χ, a j χ⟫ + gm c i j := by
  apply mul_left_cancel₀ hc.sqrt_ne
  have e0 : ⟪a i Ψ, a j Ψ⟫ = ⟪Ψ, (star (a i)) (a j Ψ)⟫ := (inner_star_right _ _ _).symm
  have e1 := congrArg (fun Z : H →ₗ[ℂ] H => Z (a j Ψ)) (opT_star hc.car hc.asym i)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply] at e1
  have e2 := congrArg (fun Z : H →ₗ[ℂ] H => Z Ψ) (a_opT (c := c) hc.car j)
  simp only [mul_apply_eq_comp, LinearMap.neg_apply] at e2
  have e3 : opT c a (a j Ψ) = - (((√lam : ℝ) : ℂ) • a j χ) := by
    rw [← map_smul, ← hc.TΨ, e2, neg_neg]
  have e4 : ⟪χ, opA c a i (a j Ψ)⟫ = ((√lam : ℝ) : ℂ) * gm c i j := by
    rw [opA_apply, inner_smul_right, inner_sum, gm]
    simp only [inner_sum, inner_smul_right, hc.X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    rw [← hc.asym.rot j k m]; ring
  rw [e0, hc.inner_psi, e1, e3, inner_sub_right, e4, map_neg, map_smul, inner_neg_right,
    inner_smul_right, inner_star_right]
  ring

theorem inner_psi_opA (hc : Crit a c χ Ψ lam n) (i j : ι) :
    ⟪(star (a j)) χ, opA c a i Ψ⟫ = ((√lam : ℝ) : ℂ) * gm c i j := by
  rw [inner_star_left, opA_apply, map_smul, inner_smul_right, gm]
  simp only [map_sum, inner_sum, inner_smul_right, hc.X, Finset.mul_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

theorem inner_opA_star (hc : Crit a c χ Ψ lam n) (i j : ι) :
    ⟪(star (opA c a i)) χ, a j Ψ⟫ = ((√lam : ℝ) : ℂ) * gm c i j := by
  rw [inner_star_left, opA_apply, inner_smul_right, gm]
  simp only [inner_sum, inner_smul_right, hc.X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [← hc.asym.rot j k m]; ring

end Crit

/-! ### change of the one-particle basis -/

noncomputable def rotA (U : ι → ι → ℂ) (a : ι → (H →ₗ[ℂ] H)) (p : ι) : H →ₗ[ℂ] H := ∑ i, U p i • a i
noncomputable def rotC (U : ι → ι → ℂ) (c : ι → ι → ι → ℂ) (p q r : ι) : ℂ :=
  ∑ k, (starRingEnd ℂ) (U r k) * ∑ j, (starRingEnd ℂ) (U q j) * ∑ i, (starRingEnd ℂ) (U p i) * c i j k

variable {U : ι → ι → ℂ}

theorem contract_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) (f : ι → ℂ) (y : ι → M) :
    ∑ r, (∑ k, (starRingEnd ℂ) (U r k) * f k) • (∑ k, U r k • y k) = ∑ k, f k • y k := by
  have h1 : ∀ r, (∑ k, (starRingEnd ℂ) (U r k) * f k) • (∑ k, U r k • y k)
      = ∑ k, ∑ l, (f k * ((starRingEnd ℂ) (U r k) * U r l)) • y l := by
    intro r
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]; congr 1; ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, hU]
  simp

theorem contract_mul
    (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) (x y : ι → (H →ₗ[ℂ] H)) :
    ∑ p, (∑ i, U p i • x i) * (∑ j, (starRingEnd ℂ) (U p j) • y j) = ∑ i, x i * y i := by
  have h1 : ∀ p, (∑ i, U p i • x i) * (∑ j, (starRingEnd ℂ) (U p j) • y j)
      = ∑ i, ∑ j, ((starRingEnd ℂ) (U p j) * U p i) • (x i * y j) := by
    intro p
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, mul_comm (U p i)]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hU]
  simp

theorem opB_rot (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) (p q : ι) :
    opB (rotC U c) (rotA U a) p q
      = ∑ j, (starRingEnd ℂ) (U q j) • ∑ i, (starRingEnd ℂ) (U p i) • opB c a i j := by
  simp only [opB, rotC, rotA]
  rw [contract_smul hU]
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

theorem opA_rot (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) (p : ι) :
    opA (rotC U c) (rotA U a) p = ∑ i, (starRingEnd ℂ) (U p i) • opA c a i := by
  simp only [opA, opB_rot hU]
  simp only [rotA]
  rw [contract_mul hU]
  simp only [Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

theorem opT_rot (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) :
    opT (rotC U c) (rotA U a) = opT c a := by
  simp only [opT, opA_rot hU]
  simp only [rotA]
  rw [contract_mul hU]

theorem star_rotA (p : ι) : star (rotA U a p) = ∑ i, (starRingEnd ℂ) (U p i) • star (a i) := by
  simp [rotA, star_sum, star_smul]

theorem num_rot (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) :
    num (rotA U a) = num a := by
  have h1 := congrArg star (contract_mul hU (fun i => star (a i)) (fun i => star (star (a i))))
  have hU' : ∀ i j, ∑ p, (starRingEnd ℂ) (star (U p i)) * star (U p j) = if i = j then 1 else 0 := by
    intro i j
    have := congrArg (starRingEnd ℂ) (hU i j)
    rw [map_sum] at this
    simp only [map_mul, Complex.conj_conj] at this
    simp only [Complex.star_def, Complex.conj_conj]
    rw [this]; split_ifs <;> simp
  have := contract_mul (U := fun p i => star (U p i)) hU' (fun i => star (a i)) (fun i => a i)
  simp only [Complex.star_def, Complex.conj_conj] at this
  rw [num, num, ← this]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [star_rotA, rotA]

theorem car_rot (h : CAR a) (hU' : ∀ p q, ∑ i, U p i * (starRingEnd ℂ) (U q i) = if p = q then 1 else 0) :
    CAR (rotA U a) where
  anti p q := by
    have e1 : rotA U a p * rotA U a q = ∑ i, ∑ j, (U p i * U q j) • (a i * a j) := by
      simp only [rotA, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      rw [Finset.sum_comm]
    have e2 : rotA U a q * rotA U a p = ∑ i, ∑ j, (U p i * U q j) • (a j * a i) := by
      simp only [rotA, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (U q j)]
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← smul_add, h.anti, smul_zero]
  car p q := by
    have e1 : rotA U a p * star (rotA U a q)
        = ∑ i, ∑ j, (U p i * (starRingEnd ℂ) (U q j)) • (a i * star (a j)) := by
      rw [star_rotA]
      simp only [rotA, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      rw [Finset.sum_comm]
    have e2 : star (rotA U a q) * rotA U a p
        = ∑ i, ∑ j, (U p i * (starRingEnd ℂ) (U q j)) • (star (a j) * a i) := by
      rw [star_rotA]
      simp only [rotA, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm ((starRingEnd ℂ) (U q j))]
    rw [e1, e2, ← Finset.sum_add_distrib]
    have e3 : ∀ i, ∑ j, (U p i * (starRingEnd ℂ) (U q j)) • (a i * star (a j))
        + ∑ j, (U p i * (starRingEnd ℂ) (U q j)) • (star (a j) * a i)
        = (U p i * (starRingEnd ℂ) (U q i)) • (1 : H →ₗ[ℂ] H) := by
      intro i
      rw [← Finset.sum_add_distrib]
      simp only [← smul_add, h.car]
      simp
    simp only [e3]
    rw [← Finset.sum_smul, hU']
    split_ifs <;> simp

theorem rotC_eq (p q r : ι) : rotC U c p q r = ∑ k, ∑ j, ∑ i, (starRingEnd ℂ) (U r k)
    * ((starRingEnd ℂ) (U q j) * ((starRingEnd ℂ) (U p i) * c i j k)) := by
  simp only [rotC, Finset.mul_sum]

theorem asym_rot (hc : Asym c) : Asym (rotC U c) where
  h12 p q r := by
    rw [rotC_eq, rotC_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc.h12 i j k]; ring
  h23 p q r := by
    rw [rotC_eq, rotC_eq, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc.h23 i k j]; ring

theorem parseval
    (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) (f g : ι → ℂ) :
    ∑ r, (∑ k, (starRingEnd ℂ) (U r k) * f k) * (starRingEnd ℂ) (∑ k, (starRingEnd ℂ) (U r k) * g k)
      = ∑ k, f k * (starRingEnd ℂ) (g k) := by
  have h := contract_smul (M := ℂ) hU f (fun k => (starRingEnd ℂ) (g k))
  simp only [smul_eq_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, Complex.conj_conj]

theorem gm_rot
    (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) (p q : ι) :
    gm (rotC U c) p q = ∑ i, ∑ j, (starRingEnd ℂ) (U p i) * U q j * gm c i j := by
  have e1 : ∀ s, ∑ r, rotC U c p s r * (starRingEnd ℂ) (rotC U c q s r)
      = ∑ k, (∑ j, (starRingEnd ℂ) (U s j) * ∑ i, (starRingEnd ℂ) (U p i) * c i j k)
        * (starRingEnd ℂ) (∑ j, (starRingEnd ℂ) (U s j) * ∑ i, (starRingEnd ℂ) (U q i) * c i j k) := by
    intro s
    simp only [rotC]
    exact parseval hU _ _
  have e2 : ∑ s, ∑ r, rotC U c p s r * (starRingEnd ℂ) (rotC U c q s r)
      = ∑ k, ∑ j, (∑ i, (starRingEnd ℂ) (U p i) * c i j k)
        * (starRingEnd ℂ) (∑ i, (starRingEnd ℂ) (U q i) * c i j k) := by
    simp only [e1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => parseval hU _ _
  rw [gm, e2]
  have e3 : ∀ k j, (∑ i, (starRingEnd ℂ) (U p i) * c i j k) * (starRingEnd ℂ) (∑ i, (starRingEnd ℂ) (U q i) * c i j k)
      = ∑ i, ∑ i', (starRingEnd ℂ) (U p i) * U q i' * (c i j k * (starRingEnd ℂ) (c i' j k)) := by
    intro k j
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [map_mul, Complex.conj_conj]; ring
  simp only [e3, gm, Finset.mul_sum]
  have swap4 : ∀ f : ι → ι → ι → ι → ℂ, ∑ k, ∑ j, ∑ i, ∑ i', f k j i i' = ∑ i, ∑ i', ∑ j, ∑ k, f k j i i' := by
    intro f
    calc ∑ k, ∑ j, ∑ i, ∑ i', f k j i i' = ∑ k, ∑ i, ∑ j, ∑ i', f k j i i' :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ i', f k j i i' := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ i', ∑ j, f k j i i' :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, ∑ i', ∑ k, ∑ j, f k j i i' := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ i', ∑ j, ∑ k, f k j i i' :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_comm
  rw [swap4]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### unitary matrices and the rotated critical triple -/

theorem num_rot' (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) {n : ℝ} {x : H}
    (hx : Sec a n x) : Sec (rotA U a) n x := by
  unfold Sec at *; rw [num_rot hU]; exact hx

theorem nsqC_rot (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) :
    nsqC (rotC U c) = nsqC c := by
  have h1 : ∀ c : ι → ι → ι → ℂ, nsqC c = (1 / 3 : ℂ) * ∑ i, gm c i i := by
    intro c
    simp only [nsqC, gm, ← Finset.mul_sum]
    rw [← mul_assoc]
    norm_num
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, h1]
  congr 1
  simp only [gm_rot hU]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hU]
  simp

theorem crit_rot (h : Crit a c χ Ψ lam n)
    (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0)
    (hU' : ∀ p q, ∑ i, U p i * (starRingEnd ℂ) (U q i) = if p = q then 1 else 0) :
    Crit (rotA U a) (rotC U c) χ Ψ lam n where
  car := car_rot h.car hU'
  asym := asym_rot h.asym
  nc := by rw [nsqC_rot hU, h.nc]
  nχ := h.nχ
  nΨ := h.nΨ
  pos := h.pos
  sec := num_rot' hU h.sec
  TΨ := by rw [opT_rot hU, h.TΨ]
  Tχ := by rw [opT_rot hU, h.Tχ]
  X p q r := by
    simp only [rotA, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, inner_sum,
      inner_smul_right, h.X]
    rw [rotC_eq]
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

theorem gm_conj (i j : ι) : (starRingEnd ℂ) (gm c i j) = gm c j i := by
  simp only [gm, map_mul, map_sum, Complex.conj_conj, map_div₀, map_one, map_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- There is a unitary change of basis which makes the one-particle matrix of the three-form diagonal. -/
theorem exists_diag (c : ι → ι → ι → ℂ) :
    ∃ U : ι → ι → ℂ, (∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) ∧
      (∀ p q, ∑ i, U p i * (starRingEnd ℂ) (U q i) = if p = q then 1 else 0) ∧
      ∀ p q, p ≠ q → gm (rotC U c) p q = 0 := by
  let G : Matrix ι ι ℂ := Matrix.of fun i j => gm c i j
  have hG : G.IsHermitian := by
    ext i j
    simp [G, Matrix.conjTranspose_apply, gm_conj]
  let V : Matrix ι ι ℂ := (hG.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV1 : star V * V = 1 := (Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.2)
  have hV2 : V * star V = 1 := (Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.2)
  have hD : star V * G * V = Matrix.diagonal (fun i => ((hG.eigenvalues i : ℝ) : ℂ)) := by
    have h1 := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    have h2 : G = V * Matrix.diagonal (fun i => ((hG.eigenvalues i : ℝ) : ℂ)) * star V := h1
    calc star V * G * V = star V * (V * Matrix.diagonal (fun i => ((hG.eigenvalues i : ℝ) : ℂ)) * star V) * V := by
          rw [← h2]
      _ = (star V * V) * Matrix.diagonal (fun i => ((hG.eigenvalues i : ℝ) : ℂ)) * (star V * V) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun p i => V i p, ?_, ?_, ?_⟩
  · intro i j
    have := congrFun (congrFun hV2 j) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
    simp only [eq_comm (a := i)]
    rw [← this]
    exact Finset.sum_congr rfl fun p _ => by rw [mul_comm]; rfl
  · intro p q
    have := congrFun (congrFun hV1 q) p
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
    simp only [eq_comm (a := p)]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl
  · intro p q hpq
    rw [gm_rot]
    · have := congrFun (congrFun hD p) q
      rw [Matrix.diagonal_apply_ne _ hpq, Matrix.mul_apply] at this
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul] at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [G, Matrix.of_apply, Complex.star_def]
      ring
    · intro i j
      have := congrFun (congrFun hV2 j) i
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
      simp only [eq_comm (a := i)]
      rw [← this]
      exact Finset.sum_congr rfl fun p _ => by rw [mul_comm]; rfl

end YangRDM
