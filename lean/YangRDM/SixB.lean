import YangRDM.SixA

/-!
# Six particles: the second inequality, rotated pairs and the bound
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {c d : ι → ι → ι → ℂ} {Ω χ Ψ : H} {lam n : ℝ}

theorem norm_add_sq' (x y : H) : ‖x + y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := by
  have := parallelogram_law_with_norm ℂ x y
  nlinarith

theorem crit_sum_star (hc : Crit a c χ Ψ lam n) :
    ∑ i, ‖(star (opA c a i)) χ‖ ^ 2 = lam + 2 - (1 / 2) * ∑ i, ∑ j, ‖opB c a i j χ‖ ^ 2 := by
  have h1 := norm_identity_star hc.car hc.asym hc.nc χ
  rw [hc.ident_chi, hc.nχ] at h1
  rw [h1]; ring

namespace Pair

/-- `A^c_i* φ_d - A^d_i* φ_c = √λ a_i Ψ` -/
theorem diff (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) (i : ι) :
    (star (opA c a i)) (phi a Ω d) - (star (opA d a i)) (phi a Ω c) = ((√lam : ℝ) : ℂ) • a i Ψ := by
  have e1 := congrArg (fun Z : H →ₗ[ℂ] H => Z (phi a Ω d)) (a_star_opT h hp.l.asym i)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply] at e1
  rw [hp.l.Tχ, map_smul, a_phi h v hp.r.asym] at e1
  have e2 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) Ω) (opT_opA' h c d i)
  simp only [star_mul, mul_apply_eq_comp] at e2
  rw [e1, ← e2]; rfl

/-- inequality (i) -/
theorem ineq_one (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) :
    lam * (1 + (1 / 2) * hs fun i j => gm c i j - gm d i j)
      ≤ 4 - (1 / 2) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j) := by
  have hpos := hp.l.pos
  have hss := hp.l.sqrt_mul
  let P : ι → H := fun i => (star (opA c a i)) (phi a Ω d)
  let Q : ι → H := fun i => (star (opA d a i)) (phi a Ω c)
  let δ : ι → ι → ℂ := fun i j => gm c i j - gm d i j
  let y : ι → H := fun i => ((√lam : ℝ) : ℂ) • ∑ j, (starRingEnd ℂ) (δ i j) • a j Ψ
  have h1 : ∀ i j, ⟪P i + Q i, a j Ψ⟫ = ((√lam : ℝ) : ℂ) * δ i j := by
    intro i j
    have f1 := hp.l.inner_opA_star i j
    have f2 := hp.r.inner_opA_star i j
    rw [map_neg, inner_neg_left] at f2
    have f3 : ⟪Q i, a j Ψ⟫ = - (((√lam : ℝ) : ℂ) * gm d i j) := by rw [← f2, neg_neg]
    rw [inner_add_left, f3]
    simp only [P, δ]
    rw [f1]; ring
  have h2 : ∀ i, (⟪P i + Q i, y i⟫).re = lam * ∑ j, ‖δ i j‖ ^ 2 := by
    intro i
    have : ⟪P i + Q i, y i⟫ = ((lam * ∑ j, ‖δ i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [y, inner_smul_right, inner_sum, h1]
      push_cast
      rw [← hss, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.conj_mul']; ring
    rw [this, Complex.ofReal_re]
  have h3 : ∀ i, ‖y i‖ ^ 2 ≤ lam * ∑ j, ‖δ i j‖ ^ 2 := by
    intro i
    simp only [y]
    rw [hp.l.norm_smul_sqrt]
    have := norm_lin_le h (fun j => (starRingEnd ℂ) (δ i j)) Ψ
    rw [hp.l.nΨ, one_pow, mul_one] at this
    simp only [RCLike.norm_conj] at this
    exact mul_le_mul_of_nonneg_left this hpos.le
  have h4 : ∀ i, lam * ∑ j, ‖δ i j‖ ^ 2 ≤ 2 * ‖P i‖ ^ 2 + 2 * ‖Q i‖ ^ 2 - lam * ‖a i Ψ‖ ^ 2 := by
    intro i
    have g1 : 0 ≤ ‖P i + Q i - y i‖ ^ 2 := by positivity
    rw [norm_sub_sq', h2, norm_add_sq'] at g1
    have g2 : P i - Q i = ((√lam : ℝ) : ℂ) • a i Ψ := hp.diff h v i
    rw [g2, hp.l.norm_smul_sqrt] at g1
    have := h3 i
    linarith
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
  have s1 : ∑ i, ‖P i‖ ^ 2 = lam + 2 - (1 / 4) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j) := by
    rw [← hp.c12_l h v]; exact crit_sum_star hp.l
  have s2 : ∑ i, ‖Q i‖ ^ 2 = lam + 2 - (1 / 4) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j) := by
    rw [← hp.c12_r h v, ← crit_sum_star hp.r]
    exact Finset.sum_congr rfl fun i _ => by rw [map_neg, norm_neg]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, s1, s2, hp.l.sec.sum_norm, hp.l.nΨ] at h5
  have s3 : ∑ i, ∑ j, ‖δ i j‖ ^ 2 = hs fun i j => gm c i j - gm d i j := rfl
  rw [s3] at h5
  linarith

end Pair

/-! ### rotated pairs -/

/-- mixed one-particle matrix of two three-forms -/
noncomputable def tm (c d : ι → ι → ι → ℂ) (i j : ι) : ℂ :=
  (1 / 2 : ℂ) * ∑ k, ∑ m, c i k m * (starRingEnd ℂ) (d j k m)

theorem tm_self : tm c c = gm c := rfl

theorem tm_conj (i j : ι) : (starRingEnd ℂ) (tm c d i j) = tm d c j i := by
  simp only [tm, map_mul, map_sum, Complex.conj_conj, map_div₀, map_one, map_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

noncomputable def comb (z w : ℂ) (c d : ι → ι → ι → ℂ) (i j k : ι) : ℂ := z * c i j k + w * d i j k

theorem asym_comb (hc : Asym c) (hd : Asym d) (z w : ℂ) : Asym (comb z w c d) where
  h12 i j k := by simp only [comb]; rw [hc.h12 i j k, hd.h12 i j k]; ring
  h23 i j k := by simp only [comb]; rw [hc.h23 i j k, hd.h23 i j k]; ring

theorem opT_comb (z w : ℂ) : opT (comb z w c d) a = z • opT c a + w • opT d a := by
  have := opT_add_c (a := a) (fun i j k => z * c i j k) (fun i j k => w * d i j k)
  rw [opT_smul_c, opT_smul_c] at this
  exact this

theorem phi_comb (z w : ℂ) :
    phi a Ω (comb z w c d) = (starRingEnd ℂ) z • phi a Ω c + (starRingEnd ℂ) w • phi a Ω d := by
  simp only [phi, opT_comb, star_add, star_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Complex.star_def]

theorem gm_comb (z w : ℂ) (i j : ι) :
    gm (comb z w c d) i j = z * (starRingEnd ℂ) z * gm c i j + w * (starRingEnd ℂ) w * gm d i j
      + z * (starRingEnd ℂ) w * tm c d i j + w * (starRingEnd ℂ) z * tm d c i j := by
  have hS : ∀ (u : ℂ) (f : ι → ι → ℂ), u * ((1 / 2 : ℂ) * ∑ k, ∑ m, f k m)
      = (1 / 2 : ℂ) * ∑ k, ∑ m, u * f k m := by
    intro u f; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [gm, tm, hS, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (fun z : ℂ => (1 / 2 : ℂ) * z) ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [comb, map_add, map_mul]; ring

/-- a unitary rotation of the pair gives another pair with the same six-particle state -/
theorem Pair.rot (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) (hb : Bd a 6 lam) (z w : ℂ)
    (hzw : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    Pair a Ω (comb z w c d) (comb (-(starRingEnd ℂ) w) ((starRingEnd ℂ) z) c d) Ψ lam := by
  have hc := hp.l.asym
  have hd := hp.r.asym
  have horth : ⟪phi a Ω c, phi a Ω d⟫ = 0 := by
    rw [inner_phi, hp.l.T_chi, inner_zero_right]
  have horth' : ⟪phi a Ω d, phi a Ω c⟫ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have n1 : ‖phi a Ω c‖ ^ 2 = 1 := by rw [norm_phi h v hc, crit_nsqR hp.l]
  have n2 : ‖phi a Ω d‖ ^ 2 = 1 := by rw [norm_phi h v hd, crit_nsqR hp.r]
  have hnorm : ∀ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 → ‖phi a Ω (comb z w c d)‖ ^ 2 = 1 := by
    intro z w hzw
    have e : ((‖phi a Ω (comb z w c d)‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self', phi_comb]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, horth, horth',
        inner_self', n1, n2, Complex.conj_conj]
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj']; ring
    rw [← hzw]; exact_mod_cast e
  have hzw' : ‖-(starRingEnd ℂ) w‖ ^ 2 + ‖(starRingEnd ℂ) z‖ ^ 2 = 1 := by
    rw [norm_neg, RCLike.norm_conj, RCLike.norm_conj]; linarith
  have m1 := hnorm z w hzw
  have m2 := hnorm _ _ hzw'
  have one_of_sq : ∀ x : H, ‖x‖ ^ 2 = 1 → ‖x‖ = 1 := by
    intro x hx; nlinarith [norm_nonneg x]
  have a1 := asym_comb hc hd z w
  have a2 := asym_comb hc hd (-(starRingEnd ℂ) w) ((starRingEnd ℂ) z)
  have t1 : opT c a Ψ = ((√lam : ℝ) : ℂ) • phi a Ω d := hp.l.TΨ
  have t2 : opT d a Ψ = ((√lam : ℝ) : ℂ) • - phi a Ω c := hp.r.TΨ
  refine ⟨?_, ?_⟩
  · refine crit_of_max h hb hp.l.pos a1 (by rw [← norm_phi h v a1, m1]) hp.l.sec hp.l.nΨ (one_of_sq _ m2) ?_
    rw [opT_comb, phi_comb]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, t1, t2, map_neg, Complex.conj_conj]
    module
  · refine crit_of_max h hb hp.l.pos a2 (by rw [← norm_phi h v a2, m2]) hp.l.sec hp.l.nΨ
      (by rw [norm_neg]; exact one_of_sq _ m1) ?_
    rw [opT_comb, phi_comb]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, t1, t2]
    module

/-- `∑ |t_ij|² = ∑ ‖A^c_i φ_d‖²` -/
theorem Pair.hs_tm (hp : Pair a Ω c d Ψ lam) (h : CAR a) (v : Vac a Ω) :
    hs (tm c d) = lam - 1 + (1 / 4) * (hs (gW a Ψ) - hs fun i j => gm c i j - gm d i j) := by
  rw [← hp.c12_l h v, ← hp.l.ident_chi, hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have s1 : Sec a 1 (opA c a i (phi a Ω d)) := by
    have := (sec_phi (d := d) h v).low (low_opA (c := c) h i)
    norm_num at this; exact this
  have e1 := s1.sum_norm
  rw [one_mul] at e1
  rw [← e1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have s0 : Sec a 0 (a j (opA c a i (phi a Ω d))) := by
    have := s1.low (low_a h j)
    rwa [sub_self] at this
  rw [v.norm_zero' s0]
  congr 2
  rw [opA_apply, map_smul, inner_smul_right, tm]
  refine congrArg (fun z : ℂ => (1 / 2 : ℂ) * z) ?_
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, amp h v hp.r.asym]

theorem para_conj (T : ι → ι → ℂ) :
    (hs fun i j => T i j + (starRingEnd ℂ) (T j i)) + (hs fun i j => T i j - (starRingEnd ℂ) (T j i))
      = 4 * hs T := by
  have e : ∀ i j, ‖T i j + (starRingEnd ℂ) (T j i)‖ ^ 2 + ‖T i j - (starRingEnd ℂ) (T j i)‖ ^ 2
      = 2 * ‖T i j‖ ^ 2 + 2 * ‖T j i‖ ^ 2 := by
    intro i j
    have := para (T i j) ((starRingEnd ℂ) (T j i))
    rw [RCLike.norm_conj] at this
    linarith
  simp only [hs, ← Finset.sum_add_distrib, e]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ‖T j i‖ ^ 2)]
  ring

/-- the averaged inequalities give the bound -/
theorem scalar_six {lam p x₁ x₂ x₃ e : ℝ} (hpos : 0 < lam) (hp0 : 0 ≤ p) (he : 0 < e)
    (hx : x₁ + x₂ + x₃ = 4 * (lam - 1) + p)
    (i1 : lam * (1 + (1 / 2) * x₁) ≤ 4 - (1 / 2) * (p - x₁))
    (i2 : lam * (1 + (1 / 2) * x₂) ≤ 4 - (1 / 2) * (p - x₂))
    (i3 : lam * (1 + (1 / 2) * x₃) ≤ 4 - (1 / 2) * (p - x₃))
    (j1 : (lam - 1 + (1 / 4) * (p - x₁)) * (e ^ 2 / (e + 1) ^ 2 * lam - 1)
      + lam * ((4 * e + 3) / (e + 1) ^ 2) ≤ (1 / 4) * (p + x₁))
    (j2 : (lam - 1 + (1 / 4) * (p - x₂)) * (e ^ 2 / (e + 1) ^ 2 * lam - 1)
      + lam * ((4 * e + 3) / (e + 1) ^ 2) ≤ (1 / 4) * (p + x₂))
    (j3 : (lam - 1 + (1 / 4) * (p - x₃)) * (e ^ 2 / (e + 1) ^ 2 * lam - 1)
      + lam * ((4 * e + 3) / (e + 1) ^ 2) ≤ (1 / 4) * (p + x₃)) :
    lam ≤ 2 * (e + 1) / (e + 2) := by
  set r := e ^ 2 / (e + 1) ^ 2 with hr
  set κ := (4 * e + 3) / (e + 1) ^ 2 with hκ
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; nlinarith
  have hx3 : x₃ = 4 * (lam - 1) + p - x₁ - x₂ := by linarith
  subst hx3
  have a1 : (lam + 2) * (4 * lam + p - 10) ≤ 0 := by nlinarith
  have a2 : p ≤ 10 - 4 * lam := by
    by_contra hcon
    have : 0 < (lam + 2) * (4 * lam + p - 10) := mul_pos (by linarith) (by linarith)
    linarith
  have a3 : 0 ≤ p * (3 - r * lam) + 6 * lam - 6 - r * lam * (4 * lam - 4) - 6 * lam * κ := by nlinarith
  have a4 : 0 ≤ 3 - r * lam := by nlinarith
  have a5 : p * (3 - r * lam) ≤ (10 - 4 * lam) * (3 - r * lam) := mul_le_mul_of_nonneg_right a2 a4
  have a6 : lam * (1 + r + κ) ≤ 4 := by nlinarith
  have a7 : 1 + r + κ = 2 * (e + 2) / (e + 1) := by rw [hr, hκ]; field_simp; ring
  rw [a7] at a6
  rw [le_div_iff₀ (by positivity)]
  have a8 : lam * (2 * (e + 2) / (e + 1)) * (e + 1) ≤ 4 * (e + 1) := mul_le_mul_of_nonneg_right a6 (by positivity)
  have a9 : lam * (2 * (e + 2) / (e + 1)) * (e + 1) = 2 * (lam * (e + 2)) := by field_simp
  linarith

/-- `N = 6`, `M = 2e + 6` -/
theorem bd_six (h : CAR a) (v : Vac a Ω) {e : ℝ} (he : 0 < e) (hcard : (Fintype.card ι : ℝ) = 2 * e + 6) :
    Bd a 6 (2 * (e + 1) / (e + 2)) := by
  refine bd_of_crit h (by positivity) fun c χ Ψ lam hc hb => ?_
  have hχ : Sec a 3 χ := by have := hc.sec_chi; norm_num at this; exact this
  obtain ⟨d, hd, hdn, rfl⟩ := exists_phi h v hχ hc.nχ
  have hp := pair_of_crit h v hb hd hdn hc
  set s : ℂ := (((√2)⁻¹ : ℝ) : ℂ) with hs_def
  have hs2 : s * s = 1 / 2 := by
    rw [hs_def, ← Complex.ofReal_mul]
    have : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [this]; push_cast; rfl
  have hsc : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  have hsn : ‖s‖ ^ 2 = 1 / 2 := by
    rw [hs_def, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp2 := hp.rot h v hb s s (by rw [hsn]; norm_num)
  have hp3 := hp.rot h v hb s (s * Complex.I) (by rw [norm_mul, Complex.norm_I, mul_one, hsn]; norm_num)
  have e2 : ∀ i j, gm (comb s s c d) i j - gm (comb (-(starRingEnd ℂ) s) ((starRingEnd ℂ) s) c d) i j
      = tm c d i j + (starRingEnd ℂ) (tm c d j i) := by
    intro i j
    rw [gm_comb, gm_comb, tm_conj, map_neg, hsc, hsc]
    linear_combination (2 * tm c d i j + 2 * tm d c i j) * hs2
  have e3 : ∀ i j, gm (comb s (s * Complex.I) c d) i j
        - gm (comb (-(starRingEnd ℂ) (s * Complex.I)) ((starRingEnd ℂ) s) c d) i j
      = (-Complex.I) * (tm c d i j - (starRingEnd ℂ) (tm c d j i)) := by
    intro i j
    rw [gm_comb, gm_comb, tm_conj]
    simp only [map_neg, map_mul, hsc, Complex.conj_I]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (2 * Complex.I * tm d c i j - 2 * Complex.I * tm c d i j) * hs2
      + (s * s * gm c i j - s * s * gm d i j) * hI
  have hx : (hs fun i j => gm c i j - gm d i j)
      + (hs fun i j => gm (comb s s c d) i j - gm (comb (-(starRingEnd ℂ) s) ((starRingEnd ℂ) s) c d) i j)
      + (hs fun i j => gm (comb s (s * Complex.I) c d) i j
        - gm (comb (-(starRingEnd ℂ) (s * Complex.I)) ((starRingEnd ℂ) s) c d) i j)
      = 4 * (lam - 1) + hs (gW a Ψ) := by
    have x3 : (hs fun i j => (-Complex.I) * (tm c d i j - (starRingEnd ℂ) (tm c d j i)))
        = hs fun i j => tm c d i j - (starRingEnd ℂ) (tm c d j i) := by
      simp only [hs, norm_mul, norm_neg, Complex.norm_I, one_mul]
    simp only [e2, e3]
    rw [x3, add_assoc, para_conj, hp.hs_tm h v]; ring
  exact scalar_six hc.pos (hs_nonneg _) he hx (hp.ineq_one h v) (hp2.ineq_one h v) (hp3.ineq_one h v)
    (hp.ineq_three h v he hcard) (hp2.ineq_three h v he hcard) (hp3.ineq_three h v he hcard)

end YangRDM
