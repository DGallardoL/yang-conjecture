import YangRDM.Crit

/-!
# Existence of maximisers and the stationarity equations
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- squared norm of the three-form, `(1/6) ∑ |c i j k|²` -/
noncomputable def nsqR (c : ι → ι → ι → ℂ) : ℝ := (1 / 6) * ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2

/-- `‖T_c Ψ‖² ≤ Y ‖c‖² ‖Ψ‖²` for all three-forms `c` and all `Ψ` in the `n`-particle sector. -/
def Bd (a : ι → (H →ₗ[ℂ] H)) (n Y : ℝ) : Prop :=
  ∀ c : ι → ι → ι → ℂ, Asym c → ∀ Ψ : H, Sec a n Ψ → ‖opT c a Ψ‖ ^ 2 ≤ Y * nsqR c * ‖Ψ‖ ^ 2

variable {a : ι → (H →ₗ[ℂ] H)} {c : ι → ι → ι → ℂ} {χ Ψ : H} {lam n : ℝ}

theorem nsqC_eq (c : ι → ι → ι → ℂ) : nsqC c = ((nsqR c : ℝ) : ℂ) := by
  simp only [nsqC, nsqR]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.conj_mul']

theorem nsqR_nonneg (c : ι → ι → ι → ℂ) : 0 ≤ nsqR c := by unfold nsqR; positivity

theorem opT_apply (c : ι → ι → ι → ℂ) (a : ι → (H →ₗ[ℂ] H)) (x : H) :
    opT c a x = (1 / 6 : ℂ) • ∑ i, ∑ j, ∑ k, c i j k • a i (a j (a k x)) := by
  simp only [opT, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp, opA_apply, map_smul,
    map_sum, ← Finset.smul_sum, smul_smul]
  norm_num

theorem opT_smul_c (z : ℂ) : opT (fun i j k => z * c i j k) a = z • opT c a := by
  ext x
  simp only [LinearMap.smul_apply, opT_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

theorem opT_add_c (c d : ι → ι → ι → ℂ) : opT (fun i j k => c i j k + d i j k) a = opT c a + opT d a := by
  ext x
  simp only [LinearMap.add_apply, opT_apply, ← smul_add, ← Finset.sum_add_distrib, add_smul]

theorem norm_eq_zero_of_sq {x : H} (h : ‖x‖ ^ 2 ≤ 0) : x = 0 := by
  have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
  exact norm_eq_zero.mp this

theorem norm_sub_sq' (x y : H) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, y⟫).re + ‖y‖ ^ 2 := by
  have := @norm_sub_sq ℂ H _ _ _ x y
  simpa using this

/-- A normalised pair realising the optimal constant is a critical triple. -/
theorem crit_of_max (h : CAR a) (hb : Bd a n lam) (pos : 0 < lam) (hc : Asym c) (nc : nsqR c = 1)
    (sec : Sec a n Ψ) (nΨ : ‖Ψ‖ = 1) (nχ : ‖χ‖ = 1) (TΨ : opT c a Ψ = ((√lam : ℝ) : ℂ) • χ) :
    Crit a c χ Ψ lam n := by
  have hs : 0 < √lam := Real.sqrt_pos.mpr pos
  have hss : √lam * √lam = lam := Real.mul_self_sqrt pos.le
  have hsne : ((√lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hχsec : Sec a (n - 3) χ := by
    have : χ = (((√lam : ℝ) : ℂ))⁻¹ • opT c a Ψ := by
      rw [TΨ, smul_smul, inv_mul_cancel₀ hsne, one_smul]
    rw [this]; exact (sec.low (low_opT h)).smul _
  have hχχ : ⟪χ, χ⟫ = 1 := by rw [inner_self', nχ]; norm_num
  have norm_le : ∀ c' : ι → ι → ι → ℂ, Asym c' → ∀ Φ : H, Sec a n Φ →
      ‖opT c' a Φ‖ ≤ √lam * √(nsqR c') * ‖Φ‖ := by
    intro c' hc' Φ hΦ
    have h1 := hb c' hc' Φ hΦ
    have h2 : (√lam * √(nsqR c') * ‖Φ‖) ^ 2 = lam * nsqR c' * ‖Φ‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt pos.le, Real.sq_sqrt (nsqR_nonneg _)]
    exact le_of_sq_le_sq (by rw [h2]; exact h1) (by positivity)
  have Tχ : (star (opT c a)) χ = ((√lam : ℝ) : ℂ) • Ψ := by
    set Ψ₁ := (star (opT c a)) χ with hΨ₁
    have hsec1 : Sec a n Ψ₁ := by
      have := hχsec.low (low_opT (c := c) h).star
      simpa using this
    have e1 : ⟪Ψ₁, Ψ⟫ = ((√lam : ℝ) : ℂ) := by
      rw [hΨ₁, inner_star_left, TΨ, inner_smul_right, hχχ, mul_one]
    have e2 : ‖Ψ₁‖ ^ 2 ≤ √lam * ‖Ψ₁‖ := by
      have h1 : ((‖Ψ₁‖ ^ 2 : ℝ) : ℂ) = ⟪χ, opT c a Ψ₁⟫ := by
        rw [← inner_self']
        conv_lhs => rw [hΨ₁]
        rw [inner_star_left]
      have h2 : ‖Ψ₁‖ ^ 2 ≤ ‖opT c a Ψ₁‖ := by
        have h3 := norm_inner_le_norm (𝕜 := ℂ) χ (opT c a Ψ₁)
        rw [← h1, nχ, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
        exact h3
      have h4 := norm_le c hc Ψ₁ hsec1
      rw [nc, Real.sqrt_one, mul_one] at h4
      exact h2.trans h4
    have e3 : ‖Ψ₁‖ ≤ √lam := by
      by_contra hcon
      push Not at hcon
      nlinarith [norm_nonneg Ψ₁]
    have e4 : ‖Ψ₁ - ((√lam : ℝ) : ℂ) • Ψ‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq', inner_smul_right, e1, norm_smul, nΨ]
      have : (((√lam : ℝ) : ℂ) * ((√lam : ℝ) : ℂ)).re = lam := by
        rw [← Complex.ofReal_mul, hss, Complex.ofReal_re]
      rw [this, Complex.norm_real, Real.norm_of_nonneg hs.le]
      nlinarith [norm_nonneg Ψ₁]
    exact sub_eq_zero.mp (norm_eq_zero_of_sq e4)
  refine ⟨h, hc, by rw [nsqC_eq, nc]; norm_num, nχ, nΨ, pos, sec, TΨ, Tχ, ?_⟩
  -- the three-body amplitude
  let η : ι → ι → ι → ℂ := fun i j k => (starRingEnd ℂ) ⟪χ, a i (a j (a k Ψ))⟫
  have hswap : ∀ i j (x : H), a i (a j x) = - a j (a i x) := by
    intro i j x
    have := congrArg (fun Z : H →ₗ[ℂ] H => Z x) (h.swap i j)
    simpa using this
  have hη : Asym η := by
    constructor
    · intro i j k
      simp only [η]
      rw [hswap i j, inner_neg_right, map_neg]
    · intro i j k
      simp only [η]
      rw [hswap j k, map_neg, inner_neg_right, map_neg]
  have inner_T : ∀ c' : ι → ι → ι → ℂ, ⟪χ, opT c' a Ψ⟫
      = (1 / 6 : ℂ) * ∑ i, ∑ j, ∑ k, c' i j k * (starRingEnd ℂ) (η i j k) := by
    intro c'
    rw [opT_apply, inner_smul_right, inner_sum]
    simp only [inner_sum, inner_smul_right, η, Complex.conj_conj]
  have f1 : ⟪χ, opT η a Ψ⟫ = ((nsqR η : ℝ) : ℂ) := by
    rw [inner_T, nsqR]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_conj']
  have f2 : nsqR η ≤ √lam * √(nsqR η) := by
    have h3 := norm_inner_le_norm (𝕜 := ℂ) χ (opT η a Ψ)
    rw [f1, nχ, one_mul, Complex.norm_real, Real.norm_of_nonneg (nsqR_nonneg _)] at h3
    have h4 := norm_le η hη Ψ sec
    rw [nΨ, mul_one] at h4
    exact h3.trans h4
  have f3 : nsqR η ≤ lam := by
    have g1 := Real.mul_self_sqrt (nsqR_nonneg η)
    have g2 := Real.sqrt_nonneg (nsqR η)
    have g3 : √(nsqR η) ≤ √lam := by
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith
  have f4 : (1 / 6 : ℂ) * ∑ i, ∑ j, ∑ k, c i j k * (starRingEnd ℂ) (η i j k) = ((√lam : ℝ) : ℂ) := by
    rw [← inner_T, TΨ, inner_smul_right, hχχ, mul_one]
  have f5 : (1 / 6) * ∑ i, ∑ j, ∑ k, ‖η i j k - ((√lam : ℝ) : ℂ) * c i j k‖ ^ 2 ≤ 0 := by
    have g1 : ∀ i j k, ‖η i j k - ((√lam : ℝ) : ℂ) * c i j k‖ ^ 2
        = ‖η i j k‖ ^ 2 - 2 * √lam * (c i j k * (starRingEnd ℂ) (η i j k)).re + lam * ‖c i j k‖ ^ 2 := by
      intro i j k
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal, hss]
      have : (η i j k * (starRingEnd ℂ) (((√lam : ℝ) : ℂ) * c i j k)).re
          = √lam * (c i j k * (starRingEnd ℂ) (η i j k)).re := by
        rw [map_mul, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [this]; ring
    have g2 : (1 / 6) * ∑ i, ∑ j, ∑ k, (c i j k * (starRingEnd ℂ) (η i j k)).re = √lam := by
      have := congrArg Complex.re f4
      rw [Complex.ofReal_re] at this
      rw [← this, show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      simp only [Complex.re_sum]
    simp only [g1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have g3 : (1 / 6) * ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2 = 1 := nc
    have g4 : (1 / 6) * ∑ i, ∑ j, ∑ k, ‖η i j k‖ ^ 2 = nsqR η := rfl
    nlinarith
  have f6 : ∀ i j k, η i j k = ((√lam : ℝ) : ℂ) * c i j k := by
    have g0 : ∑ i, ∑ j, ∑ k, ‖η i j k - ((√lam : ℝ) : ℂ) * c i j k‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    intro i j k
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at g0
    have g1 := g0 i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at g1
    have g2 := g1 j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at g2
    have g3 := g2 k (Finset.mem_univ k)
    have g4 : ‖η i j k - ((√lam : ℝ) : ℂ) * c i j k‖ = 0 := by simpa using g3
    exact sub_eq_zero.mp (norm_eq_zero.mp g4)
  intro i j k
  have := congrArg (starRingEnd ℂ) (f6 i j k)
  simp only [η, Complex.conj_conj, map_mul, Complex.conj_ofReal] at this
  exact this

end YangRDM
