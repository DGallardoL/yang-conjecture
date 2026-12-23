import YangRDM.Six

/-!
# Six particles: inequalities for one pair of three-forms
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {c d : ι → ι → ι → ℂ} {Ω χ Ψ : H} {lam n : ℝ}

/-! ### consequences for one pair -/

/-- squared Hilbert-Schmidt norm of a one-particle matrix -/
noncomputable def hs (X : ι → ι → ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

theorem hs_nonneg (X : ι → ι → ℂ) : 0 ≤ hs X := by unfold hs; positivity

/-- one-particle matrix of the six-particle state -/
noncomputable def gW (a : ι → (H →ₗ[ℂ] H)) (Ψ : H) (i j : ι) : ℂ := ⟪a i Ψ, a j Ψ⟫

theorem crit_nsqC (hc : Crit a c χ Ψ lam n) : nsqC c = 1 := hc.nc

theorem polar (u w : ℂ) : (((starRingEnd ℂ) u) * w).re = (1 / 4) * (‖u + w‖ ^ 2 - ‖u - w‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem para (u w : ℂ) : ‖u‖ ^ 2 + ‖w‖ ^ 2 = (1 / 2) * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
  ring

/-- `(1/2) ∑ ‖B_ij x‖²` as a trace -/
theorem half_opB (hc : Asym c) (x : H) :
    (1 / 2) * ∑ i, ∑ j, ‖opB c a i j x‖ ^ 2
      = ∑ p, ∑ q, ((starRingEnd ℂ) (gm c p q) * ⟪a p x, a q x⟫).re := by
  have h := congrArg Complex.re (sum_opB (a := a) hc x)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [gm_conj]

/-- a linear combination of annihilators is a contraction up to the length of the coefficients -/
theorem norm_lin_le (h : CAR a) (u : ι → ℂ) (x : H) :
    ‖∑ j, u j • a j x‖ ^ 2 ≤ (∑ j, ‖u j‖ ^ 2) * ‖x‖ ^ 2 := by
  let b : H →ₗ[ℂ] H := ∑ j, u j • a j
  have hb : b x = ∑ j, u j • a j x := by simp [b, LinearMap.sum_apply]
  have hs : star b = ∑ j, (starRingEnd ℂ) (u j) • star (a j) := by simp [b, star_sum, star_smul]
  have e1 : b * star b + star b * b = ((∑ j, ‖u j‖ ^ 2 : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) := by
    have f1 : b * star b = ∑ i, ∑ j, (u i * (starRingEnd ℂ) (u j)) • (a i * star (a j)) := by
      rw [hs]; simp only [b, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      rw [Finset.sum_comm]
    have f2 : star b * b = ∑ i, ∑ j, (u i * (starRingEnd ℂ) (u j)) • (star (a j) * a i) := by
      rw [hs]; simp only [b, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm ((starRingEnd ℂ) (u j))]
    rw [f1, f2, ← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [← smul_add, h.car]
    simp [Complex.mul_conj']
  have e2 := congrArg (fun Z : H →ₗ[ℂ] H => ⟪x, Z x⟫) e1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
    one_apply_eq_self] at e2
  rw [inner_mul_star, inner_star_mul, inner_self'] at e2
  have e3 : ‖(star b) x‖ ^ 2 + ‖b x‖ ^ 2 = (∑ j, ‖u j‖ ^ 2) * ‖x‖ ^ 2 := by exact_mod_cast e2
  rw [← hb]
  have : 0 ≤ ‖(star b) x‖ ^ 2 := by positivity
  linarith

namespace Pair

variable (h : CAR a) (v : Vac a Ω)

theorem w_eq (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) (i j : ι) :
    gW a Ψ i j = gm c i j + gm d i j := by
  rw [gW, hp.l.gram, gram_phi h v hp.r.asym, add_comm]

/-- `c₁₂`, first form -/
theorem c12_l (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) :
    (1 / 2) * ∑ i, ∑ j, ‖opB c a i j (phi a Ω d)‖ ^ 2
      = (1 / 4) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j) := by
  rw [half_opB hp.l.asym]
  simp only [gram_phi h v hp.r.asym, polar, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, hp.w_eq h v]

theorem c12_r (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) :
    (1 / 2) * ∑ i, ∑ j, ‖opB d a i j (- phi a Ω c)‖ ^ 2
      = (1 / 4) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j) := by
  rw [half_opB hp.r.asym]
  have e : ∀ p q, ((starRingEnd ℂ) (gm d p q) * ⟪a p (- phi a Ω c), a q (- phi a Ω c)⟫).re
      = (1 / 4) * (‖gW a Ψ p q‖ ^ 2 - ‖gm c p q - gm d p q‖ ^ 2) := by
    intro p q
    rw [map_neg, map_neg, inner_neg_neg, gram_phi h v hp.l.asym, polar, hp.w_eq h v,
      add_comm (gm d p q), norm_sub_rev]
  simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]

theorem bpsi_l (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) :
    (1 / 2) * ∑ i, ∑ j, ‖opB c a i j Ψ‖ ^ 2
      = hs (gm c) + (1 / 4) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j) := by
  rw [half_opB hp.l.asym]
  have e : ∀ p q, ((starRingEnd ℂ) (gm c p q) * ⟪a p Ψ, a q Ψ⟫).re
      = ‖gm c p q‖ ^ 2 + (1 / 4) * (‖gW a Ψ p q‖ ^ 2 - ‖gm c p q - gm d p q‖ ^ 2) := by
    intro p q
    have := hp.w_eq h v p q
    unfold gW at this ⊢
    rw [this, mul_add, Complex.add_re, polar (gm c p q) (gm d p q), Complex.conj_mul']
    norm_cast
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]

theorem bpsi_r (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) :
    (1 / 2) * ∑ i, ∑ j, ‖opB d a i j Ψ‖ ^ 2
      = hs (gm d) + (1 / 4) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j) := by
  rw [half_opB hp.r.asym]
  have e : ∀ p q, ((starRingEnd ℂ) (gm d p q) * ⟪a p Ψ, a q Ψ⟫).re
      = ‖gm d p q‖ ^ 2 + (1 / 4) * (‖gW a Ψ p q‖ ^ 2 - ‖gm c p q - gm d p q‖ ^ 2) := by
    intro p q
    have := hp.w_eq h v p q
    unfold gW at this ⊢
    rw [this, add_comm (gm c p q), mul_add, Complex.add_re, polar (gm d p q) (gm c p q),
      Complex.conj_mul', norm_sub_rev (gm c p q)]
    norm_cast
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]

/-- the trial inequality summed over all orbitals with a uniform coefficient -/
theorem _root_.YangRDM.trial_sum (hc : Crit a c χ Ψ lam 6) (h : CAR a) {e C₁ C₂ : ℝ}
    (hcard : (Fintype.card ι : ℝ) = 2 * e + 6)
    (h1 : (1 / 2) * ∑ i, ∑ j, ‖opB c a i j χ‖ ^ 2 = C₁) (h2 : (1 / 2) * ∑ i, ∑ j, ‖opB c a i j Ψ‖ ^ 2 = C₂)
    (k : ℝ) :
    (1 - k) ^ 2 * (lam - 1 + C₁) ≤ (lam - 1 + C₂) / lam - 3 + (k ^ 2 * (2 * e) + (1 - k) ^ 2 * 3) := by
  have hb4 : Bd a (6 - 2) 1 := by have := bd_four h; norm_num; exact this
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hc.trial hb4 i k
  rw [← Finset.mul_sum, ← Finset.mul_sum, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, hc.ident_chi, hc.ident_psi, h1, h2, hc.sum_l, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hc.sum_l, Finset.sum_sub_distrib, hc.sec.sum_norm, hc.nΨ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at s
  refine s.trans (le_of_eq ?_)
  ring

theorem _root_.YangRDM.scalar_three {lam p x S₁ S₂ e : ℝ} (hpos : 0 < lam) (he : 0 < e)
    (hS : S₁ + S₂ = (1 / 2) * (p + x))
    (k1 : (1 - 1 / (e + 1)) ^ 2 * (lam - 1 + (1 / 4) * (p - x)) ≤ (lam - 1 + (S₁ + (1 / 4) * (p - x))) / lam - 3
      + ((1 / (e + 1)) ^ 2 * (2 * e) + (1 - 1 / (e + 1)) ^ 2 * 3))
    (k2 : (1 - 1 / (e + 1)) ^ 2 * (lam - 1 + (1 / 4) * (p - x)) ≤ (lam - 1 + (S₂ + (1 / 4) * (p - x))) / lam - 3
      + ((1 / (e + 1)) ^ 2 * (2 * e) + (1 - 1 / (e + 1)) ^ 2 * 3)) :
    (lam - 1 + (1 / 4) * (p - x)) * (e ^ 2 / (e + 1) ^ 2 * lam - 1) + lam * ((4 * e + 3) / (e + 1) ^ 2)
      ≤ (1 / 4) * (p + x) := by
  have hr : (1 - 1 / (e + 1)) ^ 2 = e ^ 2 / (e + 1) ^ 2 := by
    have : 1 - 1 / (e + 1) = e / (e + 1) := by field_simp; ring
    rw [this, div_pow]
  have hk : (1 / (e + 1)) ^ 2 * (2 * e) + (1 - 1 / (e + 1)) ^ 2 * 3 - 3 = - ((4 * e + 3) / (e + 1) ^ 2) := by
    field_simp; ring
  set R := lam - 1 + (1 / 4) * (p - x) with hR
  set r := e ^ 2 / (e + 1) ^ 2 with hrdef
  set κ := (4 * e + 3) / (e + 1) ^ 2 with hκ
  have m1 := mul_le_mul_of_nonneg_left k1 hpos.le
  have m2 := mul_le_mul_of_nonneg_left k2 hpos.le
  have f1 : ∀ S : ℝ, lam * ((lam - 1 + (S + (1 / 4) * (p - x))) / lam - 3
      + ((1 / (e + 1)) ^ 2 * (2 * e) + (1 - 1 / (e + 1)) ^ 2 * 3)) = (R + S) - lam * κ := by
    intro S
    have g1 : lam * ((lam - 1 + (S + (1 / 4) * (p - x))) / lam) = R + S := by
      rw [mul_div_cancel₀ _ hpos.ne', hR]; ring
    calc _ = lam * ((lam - 1 + (S + (1 / 4) * (p - x))) / lam)
          + lam * ((1 / (e + 1)) ^ 2 * (2 * e) + (1 - 1 / (e + 1)) ^ 2 * 3 - 3) := by ring
      _ = _ := by rw [g1, hk]; ring
  rw [f1] at m1 m2
  rw [hr] at m1 m2
  linarith

/-- inequality (iii): trial vectors against the bound for four particles -/
theorem ineq_three (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) {e : ℝ} (he : 0 < e)
    (hcard : (Fintype.card ι : ℝ) = 2 * e + 6) :
    (lam - 1 + (1 / 4) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j)) * (e ^ 2 / (e + 1) ^ 2 * lam - 1)
      + lam * ((4 * e + 3) / (e + 1) ^ 2)
      ≤ (1 / 4) * (hs (gW a Ψ) + hs fun i j => gm c i j - gm d i j) := by
  have hpar : hs (gm c) + hs (gm d) = (1 / 2) * (hs (gW a Ψ) + hs fun i j => gm c i j - gm d i j) := by
    simp only [hs, hp.w_eq h v, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => para _ _
  exact scalar_three hp.l.pos he hpar
    (trial_sum hp.l h hcard (hp.c12_l h v) (hp.bpsi_l h v) _)
    (trial_sum hp.r h hcard (hp.c12_r h v) (hp.bpsi_r h v) _)

end Pair

end YangRDM
