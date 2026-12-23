import YangRDM.Step

/-!
# Six particles: the average over three rotated pairs of three-forms
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the zero-particle sector is spanned by the unit vector `Ω` -/
structure Vac (a : ι → (H →ₗ[ℂ] H)) (Ω : H) : Prop where
  norm : ‖Ω‖ = 1
  sec : Sec a 0 Ω
  span : ∀ x, Sec a 0 x → ∃ z : ℂ, x = z • Ω

variable {a : ι → (H →ₗ[ℂ] H)} {c d : ι → ι → ι → ℂ} {Ω χ Ψ : H} {lam n : ℝ}

/-- the three-particle state of a three-form -/
noncomputable def phi (a : ι → (H →ₗ[ℂ] H)) (Ω : H) (d : ι → ι → ι → ℂ) : H := (star (opT d a)) Ω

theorem opT_opB' (h : CAR a) (c d : ι → ι → ι → ℂ) (i j : ι) :
    opT c a * opB d a i j = - (opB d a i j * opT c a) := by
  conv_lhs => rw [opB]
  conv_rhs => rw [opB]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_neg_distrib, ← smul_neg]
  exact Finset.sum_congr rfl fun k _ => by rw [a_opT h, neg_neg]

theorem opT_opA' (h : CAR a) (c d : ι → ι → ι → ℂ) (i : ι) :
    opT c a * opA d a i = opA d a i * opT c a := by
  conv_lhs => rw [opA]
  conv_rhs => rw [opA]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : opT c a * a j = - (a j * opT c a) := by rw [a_opT h, neg_neg]
  rw [← mul_assoc, h1, neg_mul, mul_assoc, opT_opB' h, mul_neg, neg_neg, mul_assoc]

/-! ### vacuum expectations -/

namespace Vac

theorem inner_zero (v : Vac a Ω) {x y : H} (hx : Sec a 0 x) (hy : Sec a 0 y) :
    ⟪x, y⟫ = (starRingEnd ℂ) ⟪Ω, x⟫ * ⟪Ω, y⟫ := by
  obtain ⟨z, rfl⟩ := v.span x hx
  obtain ⟨w, rfl⟩ := v.span y hy
  simp only [inner_smul_left, inner_smul_right, inner_self', v.norm]
  push_cast; ring_nf

theorem norm_zero' (v : Vac a Ω) {x : H} (hx : Sec a 0 x) : ‖x‖ ^ 2 = ‖⟪Ω, x⟫‖ ^ 2 := by
  have h := v.inner_zero hx hx
  rw [inner_self', Complex.conj_mul'] at h
  exact_mod_cast h

theorem a_omega (v : Vac a Ω) (i : ι) : a i Ω = 0 := v.sec.a_eq_zero i

end Vac

theorem inner_num {x y : H} (hy : Sec a n y) : ∑ i, ⟪a i x, a i y⟫ = (n : ℂ) * ⟪x, y⟫ := by
  have h : ⟪x, num a y⟫ = ∑ i, ⟪a i x, a i y⟫ := by
    rw [num, LinearMap.sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_apply_eq_comp, inner_star_right]
  rw [← h, hy, inner_smul_right]

theorem Vac.inner_one (v : Vac a Ω) (h : CAR a) {x y : H} (hx : Sec a 1 x) (hy : Sec a 1 y) :
    ⟪x, y⟫ = ∑ i, (starRingEnd ℂ) ⟪Ω, a i x⟫ * ⟪Ω, a i y⟫ := by
  have h1 := inner_num (x := x) hy
  rw [Complex.ofReal_one, one_mul] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => v.inner_zero ?_ ?_
  · have := hx.low (low_a h i); rwa [sub_self] at this
  · have := hy.low (low_a h i); rwa [sub_self] at this

theorem Vac.inner_two (v : Vac a Ω) (h : CAR a) {x y : H} (hx : Sec a 2 x) (hy : Sec a 2 y) :
    ⟪x, y⟫ = (1 / 2 : ℂ) * ∑ k, ∑ l, (starRingEnd ℂ) ⟪Ω, a l (a k x)⟫ * ⟪Ω, a l (a k y)⟫ := by
  have h1 := inner_num (x := x) hy
  have h2 : ∀ k, ⟪a k x, a k y⟫ = ∑ l, (starRingEnd ℂ) ⟪Ω, a l (a k x)⟫ * ⟪Ω, a l (a k y)⟫ := by
    intro k
    refine v.inner_one h ?_ ?_
    · have := hx.low (low_a h k); norm_num at this; exact this
    · have := hy.low (low_a h k); norm_num at this; exact this
  simp only [← h2, h1]
  push_cast; ring

/-! ### the state of a three-form -/

theorem a_star_opT (h : CAR a) (hd : Asym d) (i : ι) :
    a i * star (opT d a) = star (opA d a i) - star (opT d a) * a i := by
  have := congrArg star (opT_star h hd i)
  simpa [star_mul, star_sub] using this

theorem a_star_opA (h : CAR a) (hd : Asym d) (i j : ι) :
    a j * star (opA d a i) = star (opA d a i) * a j - star (opB d a i j) := by
  have := congrArg star (opA_star h hd i j)
  simpa [star_mul, star_sub] using this

theorem a_star_opB (h : CAR a) (i j k : ι) :
    a k * star (opB d a i j) = (starRingEnd ℂ) (d i j k) • 1 - star (opB d a i j) * a k := by
  have := congrArg star (opB_star (c := d) h i j k)
  simpa [star_mul, star_sub, star_smul] using this

theorem a_phi (h : CAR a) (v : Vac a Ω) (hd : Asym d) (i : ι) : a i (phi a Ω d) = (star (opA d a i)) Ω := by
  have := congrArg (fun Z : H →ₗ[ℂ] H => Z Ω) (a_star_opT h hd i)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, v.a_omega, map_zero, sub_zero] at this
  exact this

theorem amp (h : CAR a) (v : Vac a Ω) (hd : Asym d) (i j k : ι) :
    ⟪Ω, a i (a j (a k (phi a Ω d)))⟫ = (starRingEnd ℂ) (d i j k) := by
  have e1 := congrArg (fun Z : H →ₗ[ℂ] H => Z Ω) (a_star_opA h hd k j)
  have e2 := congrArg (fun Z : H →ₗ[ℂ] H => Z Ω) (a_star_opB (d := d) h k j i)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, v.a_omega, map_zero, sub_zero, zero_sub,
    LinearMap.smul_apply, one_apply_eq_self] at e1 e2
  rw [a_phi h v hd, e1, map_neg, e2, inner_neg_right, inner_smul_right, inner_self', v.norm,
    hd.h13 i j k, map_neg]
  simp

theorem sec_phi (h : CAR a) (v : Vac a Ω) : Sec a 3 (phi a Ω d) := by
  have := v.sec.low (low_opT (c := d) h).star
  norm_num at this; exact this

theorem inner_phi (y : H) : ⟪phi a Ω d, y⟫ = ⟪Ω, opT d a y⟫ := inner_star_left _ _ _

theorem inner_phi_phi (h : CAR a) (v : Vac a Ω) (hd : Asym d) (c : ι → ι → ι → ℂ) :
    ⟪phi a Ω c, phi a Ω d⟫ = (1 / 6 : ℂ) * ∑ i, ∑ j, ∑ k, c i j k * (starRingEnd ℂ) (d i j k) := by
  rw [inner_phi, opT_apply, inner_smul_right, inner_sum]
  simp only [inner_sum, inner_smul_right, amp h v hd]

theorem norm_phi (h : CAR a) (v : Vac a Ω) (hd : Asym d) : ‖phi a Ω d‖ ^ 2 = nsqR d := by
  have h1 := inner_phi_phi h v hd d
  rw [inner_self', nsqR] at *
  have h2 : ((‖phi a Ω d‖ ^ 2 : ℝ) : ℂ) = (((1 / 6) * ∑ i, ∑ j, ∑ k, ‖d i j k‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1]; push_cast
    refine congrArg (fun z : ℂ => (1 / 6 : ℂ) * z) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_conj']
  exact_mod_cast h2

theorem gram_phi (h : CAR a) (v : Vac a Ω) (hd : Asym d) (i j : ι) :
    ⟪a i (phi a Ω d), a j (phi a Ω d)⟫ = gm d i j := by
  have hs : ∀ i, Sec a 2 (a i (phi a Ω d)) := by
    intro i
    have := (sec_phi (d := d) h v).low (low_a h i)
    norm_num at this; exact this
  rw [v.inner_two h (hs i) (hs j), gm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [amp h v hd, amp h v hd, Complex.conj_conj, hd.h13 l k i, hd.h13 l k j, map_neg]
  ring

/-- every three-particle state comes from a three-form -/
theorem exists_phi (h : CAR a) (v : Vac a Ω) (hχ : Sec a 3 χ) (nχ : ‖χ‖ = 1) :
    ∃ d, Asym d ∧ nsqR d = 1 ∧ phi a Ω d = χ := by
  have hswap : ∀ i j (x : H), a i (a j x) = - a j (a i x) := by
    intro i j x
    have := congrArg (fun Z : H →ₗ[ℂ] H => Z x) (h.swap i j)
    simpa using this
  let d : ι → ι → ι → ℂ := fun i j k => (starRingEnd ℂ) ⟪Ω, a i (a j (a k χ))⟫
  have hd : Asym d := by
    constructor
    · intro i j k; simp only [d]; rw [hswap i j, inner_neg_right, map_neg]
    · intro i j k; simp only [d]; rw [hswap j k, map_neg, inner_neg_right, map_neg]
  have h2 : ∀ k, Sec a 2 (a k χ) := fun k => by
    have := hχ.low (low_a h k); norm_num at this; exact this
  have h1 : ∀ j k, Sec a 1 (a j (a k χ)) := fun j k => by
    have := (h2 k).low (low_a h j); norm_num at this; exact this
  have h0 : ∀ i j k, Sec a 0 (a i (a j (a k χ))) := fun i j k => by
    have := (h1 j k).low (low_a h i); norm_num at this; exact this
  have hn : nsqR d = 1 := by
    have e1 : ∀ i j k, ‖d i j k‖ ^ 2 = ‖a i (a j (a k χ))‖ ^ 2 := by
      intro i j k; simp only [d, RCLike.norm_conj]; exact (v.norm_zero' (h0 i j k)).symm
    unfold nsqR
    simp only [e1]
    have e2 : ∑ i, ∑ j, ∑ k, ‖a i (a j (a k χ))‖ ^ 2 = ∑ k, ∑ j, ∑ i, ‖a i (a j (a k χ))‖ ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, ‖a i (a j (a k χ))‖ ^ 2 = ∑ i, ∑ k, ∑ j, ‖a i (a j (a k χ))‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ‖a i (a j (a k χ))‖ ^ 2 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [e2]
    simp only [(h1 _ _).sum_norm, one_mul, (h2 _).sum_norm, ← Finset.mul_sum, hχ.sum_norm, nχ]
    norm_num
  refine ⟨d, hd, hn, ?_⟩
  have e3 : ⟪phi a Ω d, χ⟫ = 1 := by
    rw [inner_phi, opT_apply, inner_smul_right, inner_sum]
    simp only [inner_sum, inner_smul_right]
    have e4 : nsqC d = 1 := by rw [nsqC_eq, hn]; norm_num
    refine Eq.trans ?_ e4
    rw [nsqC]
    refine congrArg (fun z : ℂ => (1 / 6 : ℂ) * z) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [d, Complex.conj_conj]; ring
  have e5 : ‖phi a Ω d - χ‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq', norm_phi h v hd, hn, e3, nχ]; norm_num
  exact sub_eq_zero.mp (norm_eq_zero_of_sq e5)

/-! ### a pair of three-forms with the same six-particle state -/

structure Pair (a : ι → (H →ₗ[ℂ] H)) (Ω : H) (c d : ι → ι → ι → ℂ) (Ψ : H) (lam : ℝ) : Prop where
  l : Crit a c (phi a Ω d) Ψ lam 6
  r : Crit a d (- phi a Ω c) Ψ lam 6

theorem crit_nsqR (hc : Crit a c χ Ψ lam n) : nsqR c = 1 := by
  have := hc.nc; rw [nsqC_eq] at this; exact_mod_cast this

/-- the partner of the first three-form is automatically critical -/
theorem pair_of_crit (h : CAR a) (v : Vac a Ω) (hb : Bd a 6 lam) (hd : Asym d) (hdn : nsqR d = 1)
    (hc : Crit a c (phi a Ω d) Ψ lam 6) : Pair a Ω c d Ψ lam := by
  refine ⟨hc, ?_⟩
  have hs : 0 < √lam := Real.sqrt_pos.mpr hc.pos
  have hss : √lam * √lam = lam := Real.mul_self_sqrt hc.pos.le
  have hφ : ‖phi a Ω c‖ = 1 := by
    have := norm_phi h v hc.asym
    rw [crit_nsqR hc] at this
    nlinarith [norm_nonneg (phi a Ω c)]
  refine crit_of_max h hb hc.pos hd hdn hc.sec hc.nΨ (by rw [norm_neg, hφ]) ?_
  -- `T_d* φ_c = - T_c* φ_d = - √λ Ψ`
  have e1 : (star (opT d a)) (phi a Ω c) = - (((√lam : ℝ) : ℂ) • Ψ) := by
    rw [← hc.Tχ]
    have e0 : opT c a * opT d a = - (opT d a * opT c a) := by
      conv_lhs => rw [show opT d a = (1 / 3 : ℂ) • ∑ i, a i * opA d a i from rfl]
      conv_rhs => rw [show opT d a = (1 / 3 : ℂ) • ∑ i, a i * opA d a i from rfl]
      simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ← smul_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : opT c a * a j = - (a j * opT c a) := by rw [a_opT h, neg_neg]
      rw [← mul_assoc, h1, neg_mul, mul_assoc, opT_opA' h, mul_assoc]
    have e2 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) Ω) e0
    simp only [star_mul, star_neg, mul_apply_eq_comp, LinearMap.neg_apply] at e2
    exact e2
  have e3 : ⟪phi a Ω c, opT d a Ψ⟫ = - ((√lam : ℝ) : ℂ) := by
    rw [← inner_star_left, e1, inner_neg_left, inner_smul_left, inner_self', hc.nΨ, Complex.conj_ofReal]
    simp
  have e4 : ‖opT d a Ψ‖ ^ 2 ≤ lam := by
    have := hb d hd Ψ hc.sec
    rwa [hdn, hc.nΨ, mul_one, one_pow, mul_one] at this
  have e5 : ‖opT d a Ψ - ((√lam : ℝ) : ℂ) • (- phi a Ω c)‖ ^ 2 ≤ 0 := by
    have e6 : ⟪opT d a Ψ, ((√lam : ℝ) : ℂ) • (- phi a Ω c)⟫ = ((lam : ℝ) : ℂ) := by
      rw [inner_smul_right, inner_neg_right, ← inner_conj_symm, e3, map_neg, Complex.conj_ofReal, neg_neg]
      exact_mod_cast hss
    rw [norm_sub_sq', e6, hc.norm_smul_sqrt, norm_neg, hφ, Complex.ofReal_re]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero_of_sq e5)

end YangRDM
