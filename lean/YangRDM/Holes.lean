import YangRDM.Step

/-!
# The two-hole case `N = M - 2`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {c : ι → ι → ι → ℂ} {n : ℝ}

theorem car_dual (h : CAR a) : CAR (fun i => star (a i)) where
  anti i j := by
    have := congrArg star (h.anti j i)
    simpa [star_add, star_mul] using this
  car i j := by
    have := h.car j i
    rw [star_star, add_comm, this]
    simp only [eq_comm]

/-- the reversed conjugate tensor -/
noncomputable def dualC (c : ι → ι → ι → ℂ) (i j k : ι) : ℂ := (starRingEnd ℂ) (c k j i)

theorem asym_dual (hc : Asym c) : Asym (dualC c) where
  h12 i j k := by simp only [dualC]; rw [hc.h23 k j i, map_neg]
  h23 i j k := by simp only [dualC]; rw [hc.h12 k j i, map_neg]

theorem nsqR_dual : nsqR (dualC c) = nsqR c := by
  simp only [nsqR, dualC, RCLike.norm_conj]
  congr 1
  calc ∑ i, ∑ j, ∑ k, ‖c k j i‖ ^ 2 = ∑ i, ∑ k, ∑ j, ‖c k j i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ‖c k j i‖ ^ 2 := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, ‖c k j i‖ ^ 2 := Finset.sum_congr rfl fun k _ => Finset.sum_comm

theorem opT_expand (c : ι → ι → ι → ℂ) (a : ι → (H →ₗ[ℂ] H)) :
    opT c a = (1 / 6 : ℂ) • ∑ i, ∑ j, ∑ k, c i j k • (a i * a j * a k) := by
  ext x
  rw [opT_apply]
  simp [LinearMap.sum_apply]

theorem star_opT_dual (c : ι → ι → ι → ℂ) (a : ι → (H →ₗ[ℂ] H)) :
    star (opT (dualC c) (fun i => star (a i))) = opT c a := by
  rw [opT_expand, opT_expand]
  have e : (star (1 / 6 : ℂ)) = 1 / 6 := by simp
  rw [star_smul, e]
  congr 1
  simp only [star_sum, star_smul, star_mul, star_star, dualC, Complex.star_def, Complex.conj_conj]
  calc ∑ i, ∑ j, ∑ k, c k j i • (a k * (a j * a i)) = ∑ i, ∑ k, ∑ j, c k j i • (a k * (a j * a i)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, c k j i • (a k * (a j * a i)) := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, c k j i • (a k * (a j * a i)) := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem num_dual (h : CAR a) : num (fun i => star (a i)) = (Fintype.card ι : ℂ) • (1 : H →ₗ[ℂ] H) - num a := by
  have e : ∀ i, star (star (a i)) * star (a i) = 1 - star (a i) * a i := by
    intro i
    have := h.car i i
    rw [star_star, ite_eq_left rfl] at *
    exact eq_sub_of_add_eq this
  simp only [num, e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ]

theorem sec_dual (h : CAR a) {x : H} (hx : Sec a n x) : Sec (fun i => star (a i)) (Fintype.card ι - n) x := by
  unfold Sec at *
  rw [num_dual h, LinearMap.sub_apply, hx, LinearMap.smul_apply, one_apply_eq_self, ← sub_smul]
  push_cast; rfl

/-- homogeneous version of the two-hole tensor inequality -/
theorem two_hole_hom (D : ℝ) (hD : 2 ≤ D) (hcard : (Fintype.card ι : ℝ) = 2 * D + 2)
    (heven : Even (Fintype.card ι)) (hc : Asym c) (h6 : ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2 = 6)
    (β : ι → ι → ℂ) (hβ : ∀ i j, β i j = - β j i) :
    ∑ i, ‖(1 / 2 : ℂ) * ∑ j, ∑ k, c i j k * β j k‖ ^ 2
      - (1 / 2) * ∑ i, ∑ j, ∑ m, ‖∑ k, c i j k * β m k‖ ^ 2
      ≤ (1 - 2 / D) * ((1 / 2) * ∑ i, ∑ j, ‖β i j‖ ^ 2) := by
  set b : ℝ := (1 / 2) * ∑ i, ∑ j, ‖β i j‖ ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  by_cases h0 : b = 0
  · have g0 : ∑ i, ∑ j, ‖β i j‖ ^ 2 = 0 := by linarith
    have hz : ∀ i j, β i j = 0 := by
      intro i j
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at g0
      have g1 := g0 i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at g1
      simpa using g1 j (Finset.mem_univ j)
    simp [hz, h0]
  have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm h0)
  let z : ℂ := (((√b)⁻¹ : ℝ) : ℂ)
  have hz : ‖z‖ ^ 2 = b⁻¹ := by
    simp only [z, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg b)), inv_pow]
    rw [Real.sq_sqrt hb0]
  have h2 := two_hole_tensor D hD hcard heven c hc.h12 hc.h23 (fun i j => z * β i j)
    (fun i j => by rw [hβ i j]; ring) h6 (by
      simp only [norm_mul, mul_pow, hz, ← Finset.mul_sum]
      have : ∑ i, ∑ j, ‖β i j‖ ^ 2 = 2 * b := by rw [hb]; ring
      rw [this]; field_simp)
  have e1 : ∀ i, (1 / 2 : ℂ) * ∑ j, ∑ k, c i j k * (z * β j k) = z * ((1 / 2 : ℂ) * ∑ j, ∑ k, c i j k * β j k) := by
    intro i
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∀ i j m, ∑ k, c i j k * (z * β m k) = z * ∑ k, c i j k * β m k := by
    intro i j m
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e2, norm_mul, mul_pow, hz, ← Finset.mul_sum] at h2
  have h3 : b * (b⁻¹ * ∑ i, ‖(1 / 2 : ℂ)‖ ^ 2 * ‖∑ j, ∑ k, c i j k * β j k‖ ^ 2) =
      ∑ i, ‖(1 / 2 : ℂ)‖ ^ 2 * ‖∑ j, ∑ k, c i j k * β j k‖ ^ 2 := by field_simp
  have h4 : b * (b⁻¹ * ∑ i, ∑ j, ∑ m, ‖∑ k, c i j k * β m k‖ ^ 2) =
      ∑ i, ∑ j, ∑ m, ‖∑ k, c i j k * β m k‖ ^ 2 := by field_simp
  simp only [norm_mul, mul_pow]
  have h5 := mul_le_mul_of_nonneg_left h2 hb0
  simp only [← Finset.mul_sum] at h3 h4 h5 ⊢
  nlinarith

theorem parseval_basis {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℂ H) (x : H) :
    ‖x‖ ^ 2 = ∑ t, ‖⟪e t, x⟫‖ ^ 2 := (e.sum_sq_norm_inner_right x).symm

/-- `N = M - 2` -/
theorem bd_two_holes (h : CAR a) {D : ℝ} (hD : 2 ≤ D) (hcard : (Fintype.card ι : ℝ) = 2 * D + 2)
    (heven : Even (Fintype.card ι)) (hn : n = Fintype.card ι - 2) : Bd a n (2 - 2 / D) := by
  refine bd_of_pairs ?_
  rintro ⟨c, Ψ⟩ ⟨hc, hnc, hΨ, hΨ1⟩
  simp only at hc hnc hΨ hΨ1 ⊢
  set b : ι → (H →ₗ[ℂ] H) := fun i => star (a i) with hb
  set d := dualC c with hd
  have hbc : CAR b := car_dual h
  have hda : Asym d := asym_dual hc
  have hdn : nsqR d = 1 := by rw [hd, nsqR_dual, hnc]
  have hdC : nsqC d = 1 := by rw [nsqC_eq, hdn]; norm_num
  have h6 : ∑ i, ∑ j, ∑ k, ‖d i j k‖ ^ 2 = 6 := by unfold nsqR at hdn; linarith
  have hS : Sec b 2 Ψ := by
    have := sec_dual h hΨ
    rwa [hn, sub_sub_cancel] at this
  have hT0 : opT d b Ψ = 0 := (hS.low (low_opT hbc)).eq_zero (by norm_num)
  have hid := norm_identity hbc hda hdC Ψ
  rw [hT0, star_opT_dual, norm_zero, hΨ1] at hid
  let e := stdOrthonormalBasis ℂ H
  let β : Fin (Module.finrank ℂ H) → ι → ι → ℂ := fun t j k => ⟪e t, b j (b k Ψ)⟫
  have hβ : ∀ t i j, β t i j = - β t j i := by
    intro t i j
    have := congrArg (fun Z : H →ₗ[ℂ] H => Z Ψ) (hbc.swap i j)
    simp only [mul_apply_eq_comp, LinearMap.neg_apply] at this
    simp only [β]
    rw [this, inner_neg_right]
  have hA : ∀ i, ‖opA d b i Ψ‖ ^ 2 = ∑ t, ‖(1 / 2 : ℂ) * ∑ j, ∑ k, d i j k * β t j k‖ ^ 2 := by
    intro i
    rw [parseval_basis e]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [opA_apply, inner_smul_right, inner_sum]
    simp only [inner_sum, inner_smul_right, β]
  have hB : ∀ i j, ‖opB d b i j Ψ‖ ^ 2 = ∑ t, ∑ m, ‖∑ k, d i j k * β t m k‖ ^ 2 := by
    intro i j
    have h1 : Sec b 1 (opB d b i j Ψ) := by
      have := hS.low (low_opB (c := d) hbc i j)
      norm_num at this; exact this
    have h2 := h1.sum_norm
    rw [one_mul] at h2
    rw [← h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [parseval_basis e]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [opB, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, inner_sum,
      inner_smul_right, β]
  have hN : ∑ t, ((1 / 2) * ∑ j, ∑ k, ‖β t j k‖ ^ 2) = 1 := by
    rw [← Finset.mul_sum]
    have h1 : ∑ t, ∑ j, ∑ k, ‖β t j k‖ ^ 2 = ∑ k, ∑ j, ‖b j (b k Ψ)‖ ^ 2 := by
      calc ∑ t, ∑ j, ∑ k, ‖β t j k‖ ^ 2 = ∑ t, ∑ k, ∑ j, ‖β t j k‖ ^ 2 :=
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = ∑ k, ∑ t, ∑ j, ‖β t j k‖ ^ 2 := Finset.sum_comm
        _ = ∑ k, ∑ j, ∑ t, ‖β t j k‖ ^ 2 := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            (parseval_basis e _).symm
    have h2 : ∀ k, ∑ j, ‖b j (b k Ψ)‖ ^ 2 = ‖b k Ψ‖ ^ 2 := by
      intro k
      have h3 : Sec b 1 (b k Ψ) := by
        have := hS.low (low_a hbc k)
        norm_num at this; exact this
      rw [h3.sum_norm, one_mul]
    rw [h1]
    simp only [h2]
    rw [hS.sum_norm, hΨ1]; norm_num
  have key := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
    two_hole_hom D hD hcard heven hda h6 (β t) (hβ t)
  rw [← Finset.mul_sum, hN, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  have s1 : ∑ i, ‖opA d b i Ψ‖ ^ 2 = ∑ t, ∑ i, ‖(1 / 2 : ℂ) * ∑ j, ∑ k, d i j k * β t j k‖ ^ 2 := by
    simp only [hA]; exact Finset.sum_comm
  have s2 : ∑ i, ∑ j, ‖opB d b i j Ψ‖ ^ 2 = ∑ t, ∑ i, ∑ j, ∑ m, ‖∑ k, d i j k * β t m k‖ ^ 2 := by
    simp only [hB]
    calc ∑ i, ∑ j, ∑ t, ∑ m, ‖∑ k, d i j k * β t m k‖ ^ 2
        = ∑ i, ∑ t, ∑ j, ∑ m, ‖∑ k, d i j k * β t m k‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [s1, s2] at hid
  linarith

end YangRDM
