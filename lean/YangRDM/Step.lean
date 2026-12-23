import YangRDM.Exist
import YangRDM.Scalar
import YangRDM.Tensor

/-!
# Base cases `N = 4`, `N = M`, the trial-vector inequality and the general induction step
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {c : ι → ι → ι → ℂ} {χ Ψ : H} {lam n : ℝ}

theorem sum_gm (c : ι → ι → ι → ℂ) : ∑ i, gm c i i = 3 * nsqC c := by
  simp only [nsqC, gm, ← Finset.mul_sum]
  rw [← mul_assoc]
  norm_num
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem gm_diag (c : ι → ι → ι → ℂ) (i : ι) : gm c i i = (((1 / 2) * ∑ k, ∑ m, ‖c i k m‖ ^ 2 : ℝ) : ℂ) := by
  simp only [gm]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => Complex.mul_conj' _

theorem gm_diag_re_nonneg (c : ι → ι → ι → ℂ) (i : ι) : 0 ≤ (gm c i i).re := by
  rw [gm_diag, Complex.ofReal_re]; positivity

theorem gm_diag_eq (c : ι → ι → ι → ℂ) (i : ι) : gm c i i = (((gm c i i).re : ℝ) : ℂ) := by
  rw [gm_diag, Complex.ofReal_re]

namespace Crit

theorem norm_smul_sqrt (hc : Crit a c χ Ψ lam n) (x : H) : ‖((√lam : ℝ) : ℂ) • x‖ ^ 2 = lam * ‖x‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hc.pos.le]

theorem ident_chi (hc : Crit a c χ Ψ lam n) :
    ∑ i, ‖opA c a i χ‖ ^ 2 = lam - 1 + (1 / 2) * ∑ i, ∑ j, ‖opB c a i j χ‖ ^ 2 := by
  have h := norm_identity hc.car hc.asym hc.nc χ
  rw [hc.Tχ, hc.T_chi, hc.norm_smul_sqrt, hc.nχ, hc.nΨ, norm_zero] at h
  linarith

theorem ident_psi (hc : Crit a c χ Ψ lam n) :
    ∑ i, ‖opA c a i Ψ‖ ^ 2 = lam - 1 + (1 / 2) * ∑ i, ∑ j, ‖opB c a i j Ψ‖ ^ 2 := by
  have h := norm_identity hc.car hc.asym hc.nc Ψ
  rw [hc.Tstar_psi, hc.TΨ, hc.norm_smul_sqrt, hc.nχ, hc.nΨ, norm_zero] at h
  linarith

theorem sum_l (hc : Crit a c χ Ψ lam n) : ∑ i, (gm c i i).re = 3 := by
  have h := congrArg Complex.re (sum_gm c)
  rw [hc.nc, Complex.re_sum] at h
  simpa using h

theorem norm_a_psi (hc : Crit a c χ Ψ lam n) (i : ι) : ‖a i Ψ‖ ^ 2 = ‖a i χ‖ ^ 2 + (gm c i i).re := by
  have h := congrArg Complex.re (hc.gram i i)
  rw [inner_self', inner_self', Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

/-- the trial vector `A_i Ψ - k √λ a_i* χ` tested against the bound for two particles fewer -/
theorem trial (hc : Crit a c χ Ψ lam n) {Y : ℝ} (hb : Bd a (n - 2) Y) (i : ι) (k : ℝ) :
    (1 - k) ^ 2 * ‖opA c a i χ‖ ^ 2 ≤ Y * (‖opA c a i Ψ‖ ^ 2 / lam - (gm c i i).re
      + (k ^ 2 * (1 - ‖a i Ψ‖ ^ 2) + (1 - k) ^ 2 * (gm c i i).re)) := by
  have hpos := hc.pos
  let z : ℂ := (k : ℂ) * ((√lam : ℝ) : ℂ)
  let v : H := opA c a i Ψ - z • (star (a i)) χ
  have hnc : nsqR c = 1 := by have := hc.nc; rw [nsqC_eq] at this; exact_mod_cast this
  have hv : Sec a (n - 2) v := by
    refine (hc.sec.low (low_opA hc.car i)).sub (Sec.smul ?_ z)
    have := hc.sec_chi.low (low_a hc.car i).star
    have e : n - 3 - -1 = n - 2 := by ring
    rwa [e] at this
  have hT : opT c a v = ((√lam : ℝ) : ℂ) • (((1 - k : ℝ) : ℂ) • opA c a i χ) := by
    have e1 := congrArg (fun Z : H →ₗ[ℂ] H => Z Ψ) (opT_opA (c := c) hc.car i)
    have e2 := congrArg (fun Z : H →ₗ[ℂ] H => Z χ) (opT_star hc.car hc.asym i)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply] at e1 e2
    rw [hc.TΨ, map_smul] at e1
    rw [hc.T_chi, map_zero, sub_zero] at e2
    simp only [v, map_sub, map_smul, e1, e2, z]
    rw [smul_smul, ← sub_smul]
    congr 1
    push_cast; ring
  have hN : ‖v‖ ^ 2 = ‖opA c a i Ψ‖ ^ 2 - 2 * k * lam * (gm c i i).re
      + k ^ 2 * lam * (1 - ‖a i Ψ‖ ^ 2 + (gm c i i).re) := by
    have e1 : (⟪opA c a i Ψ, z • (star (a i)) χ⟫).re = k * lam * (gm c i i).re := by
      have e0 := hc.inner_psi_opA i i
      have e3 : ⟪opA c a i Ψ, (star (a i)) χ⟫ = ((√lam : ℝ) : ℂ) * gm c i i := by
        rw [← inner_conj_symm, e0, map_mul, Complex.conj_ofReal, gm_conj]
      rw [inner_smul_right, e3]
      have : z * (((√lam : ℝ) : ℂ) * gm c i i) = ((k * lam : ℝ) : ℂ) * gm c i i := by
        simp only [z]
        rw [show (k : ℂ) * ((√lam : ℝ) : ℂ) * (((√lam : ℝ) : ℂ) * gm c i i)
          = (k : ℂ) * (((√lam : ℝ) : ℂ) * ((√lam : ℝ) : ℂ)) * gm c i i by ring, hc.sqrt_mul]
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    have e4 : ‖z • (star (a i)) χ‖ ^ 2 = k ^ 2 * lam * (1 - ‖a i Ψ‖ ^ 2 + (gm c i i).re) := by
      have e5 : ‖z‖ ^ 2 = k ^ 2 * lam := by
        simp only [z, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt hpos.le]
      have e6 := norm_a_add hc.car i χ
      rw [hc.nχ] at e6
      have e7 := hc.norm_a_psi i
      rw [norm_smul, mul_pow, e5]
      congr 1
      linarith
    rw [show v = opA c a i Ψ - z • (star (a i)) χ from rfl, norm_sub_sq', e1, e4]
    ring
  have hB := hb c hc.asym v hv
  rw [hT, hc.norm_smul_sqrt, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hnc,
    mul_one, hN] at hB
  have h2 : lam * ((1 - k) ^ 2 * ‖opA c a i χ‖ ^ 2) ≤ lam * (Y * (‖opA c a i Ψ‖ ^ 2 / lam - (gm c i i).re
      + (k ^ 2 * (1 - ‖a i Ψ‖ ^ 2) + (1 - k) ^ 2 * (gm c i i).re))) := by
    refine hB.trans (le_of_eq ?_)
    field_simp
    ring
  exact le_of_mul_le_mul_left h2 hpos

end Crit

/-! ### base cases -/

theorem bd_four (h : CAR a) : Bd a 4 1 := by
  refine bd_of_crit h zero_le_one fun c χ Ψ lam hc _ => ?_
  have h0 : ∀ i, opA c a i χ = 0 := fun i =>
    (hc.sec_chi.low (low_opA hc.car i)).eq_zero (by norm_num)
  have h1 := hc.ident_chi
  simp only [h0, norm_zero] at h1
  have h2 : 0 ≤ (1 / 2) * ∑ i, ∑ j, ‖opB c a i j χ‖ ^ 2 := by positivity
  simp at h1
  linarith

theorem bd_full (h : CAR a) (hn : n = Fintype.card ι) : Bd a n 1 := by
  refine bd_of_crit h zero_le_one fun c χ Ψ lam hc _ => ?_
  have h0 : ∀ i, (star (a i)) Ψ = 0 := by
    have h1 := hc.sec.sum_norm_star hc.car
    rw [hn, sub_self, zero_mul, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h1
    intro i
    simpa using h1 i (Finset.mem_univ i)
  have h1 : ∀ p q, ⟪a p Ψ, a q Ψ⟫ = if p = q then 1 else 0 := by
    intro p q
    have e1 := congrArg (fun Z : H →ₗ[ℂ] H => ⟪Ψ, Z Ψ⟫) (hc.car.car q p)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, h0, map_zero, zero_add, inner_star_right] at e1
    rw [e1]
    split_ifs with h2 h3 h3
    · rw [one_apply_eq_self, inner_self', hc.nΨ]; norm_num
    · exact (h3 h2.symm).elim
    · exact (h2 h3.symm).elim
    · simp
  have h2 : (1 / 2) * ∑ i, ∑ j, ‖opB c a i j Ψ‖ ^ 2 = 3 := by
    have e1 := sum_opB (a := a) hc.asym Ψ
    simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e1
    rw [sum_gm, hc.nc] at e1
    have : (((1 / 2) * ∑ i, ∑ j, ‖opB c a i j Ψ‖ ^ 2 : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by
      rw [e1]; norm_num
    exact_mod_cast this
  have h3 : ∀ i, (star (opA c a i)) Ψ = 0 := by
    intro i
    rw [star_opA]
    simp [LinearMap.sum_apply, h0]
  have h4 := norm_identity_star hc.car hc.asym hc.nc Ψ
  simp only [h3, norm_zero, hc.nΨ] at h4
  have h5 := hc.ident_psi
  simp at h4
  linarith

/-! ### the general step -/

theorem step_general {A B : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hcard : (Fintype.card ι : ℝ) = 2 * (A + B + 1) + 2) (heven : Even (Fintype.card ι))
    (hn : n = 2 * A + 4) (h : CAR a)
    (hprev : ∀ U : ι → ι → ℂ, (∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) →
      (∀ p q, ∑ i, U p i * (starRingEnd ℂ) (U q i) = if p = q then 1 else 0) →
      Bd (rotA U a) (n - 2) (A * (B + 2) / (A + B + 1))) :
    Bd a n ((A + 1) * (B + 1) / (A + B + 1)) := by
  refine bd_of_crit h (by positivity) fun c χ Ψ lam hc0 _ => ?_
  obtain ⟨U, hU, hU', hdiag⟩ := exists_diag c
  have hc := crit_rot hc0 hU hU'
  have hb := hprev U hU hU'
  set a' := rotA U a with ha'
  set c' := rotC U c with hc'
  have hnc : nsqR c' = 1 := by have := hc.nc; rw [nsqC_eq] at this; exact_mod_cast this
  have h6 : ∑ i, ∑ j, ∑ k, ‖c' i j k‖ ^ 2 = 6 := by unfold nsqR at hnc; linarith
  let l : ι → ℝ := fun i => (gm c' i i).re
  let g : ι → ℝ := fun i => 1 - ‖a' i Ψ‖ ^ 2
  have hG : ∀ i j, (1 / 2 : ℂ) * ∑ k, ∑ m, c' i k m * (starRingEnd ℂ) (c' j k m)
      = if i = j then (l i : ℂ) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij; exact gm_diag_eq c' i
    · exact hdiag i j hij
  have hl : ∀ i, 0 ≤ l i := fun i => gm_diag_re_nonneg c' i
  have hc3 : 3 ≤ Fintype.card ι := by
    have : (3 : ℝ) ≤ Fintype.card ι := by rw [hcard]; linarith
    exact_mod_cast this
  have quad : ∀ x : H, (1 / 2) * ∑ i, ∑ j, ‖opB c' a' i j x‖ ^ 2 = ∑ p, l p * ‖a' p x‖ ^ 2 := by
    intro x
    have e1 := sum_opB (a := a') hc.asym x
    have e2 : ∀ p, ∑ q, gm c' q p * ⟪a' p x, a' q x⟫ = ((l p * ‖a' p x‖ ^ 2 : ℝ) : ℂ) := by
      intro p
      rw [Finset.sum_eq_single p]
      · rw [inner_self', gm_diag_eq]; push_cast; rfl
      · intro q _ hq; rw [hdiag q p hq, zero_mul]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    simp only [e2] at e1
    exact_mod_cast e1
  have hs1 : 0 < A * B + 3 * A + B := by positivity
  refine YangRDM.scalar_main A B (√(A * (B + 2) / (A * B + 3 * A + B))) hA hB (Real.sqrt_nonneg _) ?_ hcard
    l g hl ?_ ?_ hc.sum_l ?_ (tensor_tri c' hc.asym.h12 hc.asym.h23 h6 hc3 l hl hG)
    (tensor_ker c' hc.asym.h12 hc.asym.h23 h6 heven l hl hG) lam hc.pos ?_
  · rw [Real.sq_sqrt (by positivity)]; field_simp
  · intro i
    have := norm_a_add hc.car i Ψ
    rw [hc.nΨ] at this
    have h2 : 0 ≤ ‖(star (a' i)) Ψ‖ ^ 2 := by positivity
    simp only [g]; linarith
  · intro i
    have := hc.norm_a_psi i
    have h2 : 0 ≤ ‖a' i χ‖ ^ 2 := by positivity
    simp only [g, l]; linarith
  · have := hc.sec.sum_norm
    rw [hc.nΨ] at this
    simp only [g, Finset.sum_sub_distrib, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard, hn]; ring
  · intro k hk0 hk1
    have hs0 : 0 ≤ B * √(A * (B + 2) / (A * B + 3 * A + B)) / (B + 1) := by positivity
    have e1 : ∑ i, ‖opA c' a' i χ‖ ^ 2 = lam - 1 + ∑ i, l i * (1 - l i - g i) := by
      rw [hc.ident_chi, quad]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hc.norm_a_psi i
      simp only [g, l]
      rw [show ‖a' i χ‖ ^ 2 = ‖a' i Ψ‖ ^ 2 - (gm c' i i).re by linarith]; ring
    have e2 : ∑ i, ‖opA c' a' i Ψ‖ ^ 2 = lam + 2 - ∑ i, l i * g i := by
      rw [hc.ident_psi, quad]
      have : ∑ i, l i * g i = 3 - ∑ p, l p * ‖a' p Ψ‖ ^ 2 := by
        rw [← hc.sum_l, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [g, l]; ring
      rw [this]; ring
    rw [← e1, Finset.mul_sum]
    calc ∑ i, (B * √(A * (B + 2) / (A * B + 3 * A + B)) / (B + 1)) ^ 2 * ‖opA c' a' i χ‖ ^ 2
        ≤ ∑ i, (1 - k i) ^ 2 * ‖opA c' a' i χ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_left₀ hs0 (hk1 i) 2
      _ ≤ ∑ i, (A * (B + 2) / (A + B + 1)) * (‖opA c' a' i Ψ‖ ^ 2 / lam - l i
            + ((k i) ^ 2 * g i + (1 - k i) ^ 2 * l i)) :=
          Finset.sum_le_sum fun i _ => hc.trial hb i (k i)
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, e2,
            show ∑ i, l i = 3 from hc.sum_l]
          congr 2
          have := hc.pos.ne'
          field_simp
          ring

end YangRDM
