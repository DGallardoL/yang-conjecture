import YangRDM.CAR

/-!
# Fermionic operators acting on a finite-dimensional Hilbert space
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem inner_star_left (A : H →ₗ[ℂ] H) (x y : H) : ⟪(star A) x, y⟫ = ⟪x, A y⟫ := by
  rw [LinearMap.star_eq_adjoint]; exact LinearMap.adjoint_inner_left A y x

theorem inner_star_right (A : H →ₗ[ℂ] H) (x y : H) : ⟪x, (star A) y⟫ = ⟪A x, y⟫ := by
  rw [LinearMap.star_eq_adjoint]; exact LinearMap.adjoint_inner_right A x y

theorem inner_self' (x : H) : ⟪x, x⟫ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem inner_star_mul (A : H →ₗ[ℂ] H) (x : H) : ⟪x, (star A * A) x⟫ = ((‖A x‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply_eq_comp, inner_star_right, inner_self']

theorem inner_mul_star (A : H →ₗ[ℂ] H) (x : H) :
    ⟪x, (A * star A) x⟫ = ((‖(star A) x‖ ^ 2 : ℝ) : ℂ) := by
  have := inner_star_mul (star A) x
  rwa [star_star] at this

/-! ### the number operator and particle-number sectors -/

/-- number operator -/
noncomputable def num (a : ι → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H := ∑ i, star (a i) * a i

/-- `X` lowers the particle number by `k`. -/
def Low (a : ι → (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) (k : ℝ) : Prop :=
  num a * X = X * num a - (k : ℂ) • X

variable {a : ι → (H →ₗ[ℂ] H)} {c : ι → ι → ι → ℂ}

theorem low_a (h : CAR a) (j : ι) : Low a (a j) 1 := by
  have key : ∀ i, star (a i) * a i * a j = a j * (star (a i) * a i) - (if j = i then 1 else 0) * a i := by
    intro i
    rw [← mul_assoc (a j), h.swap' j i, sub_mul, mul_assoc, h.swap i j, mul_neg, mul_assoc]
    abel
  unfold Low num
  simp only [Finset.sum_mul, Finset.mul_sum, key, Finset.sum_sub_distrib]
  simp [ite_mul]

theorem Low.sum {κ : Type*} (s : Finset κ) {X : κ → (H →ₗ[ℂ] H)} {k : ℝ} (hX : ∀ i ∈ s, Low a (X i) k) :
    Low a (∑ i ∈ s, X i) k := by
  unfold Low at *
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hX

theorem Low.smul {X : H →ₗ[ℂ] H} {k : ℝ} (hX : Low a X k) (z : ℂ) : Low a (z • X) k := by
  unfold Low at *
  rw [mul_smul_comm, hX, smul_mul_assoc, smul_sub, smul_comm]

theorem Low.mul {X Y : H →ₗ[ℂ] H} {k l : ℝ} (hX : Low a X k) (hY : Low a Y l) : Low a (X * Y) (k + l) := by
  unfold Low at *
  rw [← mul_assoc, hX, sub_mul, mul_assoc, hY, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
  push_cast
  rw [add_smul]
  abel

theorem star_num : star (num a) = num a := by
  simp [num, star_sum, star_mul]

theorem Low.star {X : H →ₗ[ℂ] H} {k : ℝ} (hX : Low a X k) : Low a (star X) (-k) := by
  unfold Low at *
  have := congrArg Star.star hX
  rw [star_mul, star_sub, star_mul, star_num, star_smul] at this
  have e : (Star.star (k : ℂ)) = (k : ℂ) := Complex.conj_ofReal k
  rw [e] at this
  rw [this]
  push_cast
  rw [neg_smul]
  abel

theorem low_opB (h : CAR a) (i j : ι) : Low a (opB c a i j) 1 :=
  Low.sum _ fun k _ => (low_a h k).smul _
theorem low_opA (h : CAR a) (i : ι) : Low a (opA c a i) 2 := by
  have := (Low.sum (a := a) univ fun j _ => (low_a h j).mul (low_opB (c := c) h i j)).smul (1 / 2 : ℂ)
  norm_num at this
  simpa [opA] using this
theorem low_opT (h : CAR a) : Low a (opT c a) 3 := by
  have := (Low.sum (a := a) univ fun j _ => (low_a h j).mul (low_opA (c := c) h j)).smul (1 / 3 : ℂ)
  norm_num at this
  simpa [opT] using this

/-- `x` has `n` particles -/
def Sec (a : ι → (H →ₗ[ℂ] H)) (n : ℝ) (x : H) : Prop := num a x = (n : ℂ) • x

theorem Sec.low {X : H →ₗ[ℂ] H} {k n : ℝ} {x : H} (hx : Sec a n x) (hX : Low a X k) : Sec a (n - k) (X x) := by
  unfold Sec Low at *
  have := congrArg (fun Z : H →ₗ[ℂ] H => Z x) hX
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply] at this
  rw [this, hx, map_smul]
  push_cast
  rw [sub_smul]

theorem Sec.sub {n : ℝ} {x y : H} (hx : Sec a n x) (hy : Sec a n y) : Sec a n (x - y) := by
  unfold Sec at *; rw [map_sub, hx, hy, smul_sub]
theorem Sec.add {n : ℝ} {x y : H} (hx : Sec a n x) (hy : Sec a n y) : Sec a n (x + y) := by
  unfold Sec at *; rw [map_add, hx, hy, smul_add]
theorem Sec.smul {n : ℝ} {x : H} (hx : Sec a n x) (z : ℂ) : Sec a n (z • x) := by
  unfold Sec at *; rw [map_smul, hx, smul_comm]

theorem sum_norm_a (x : H) : ((∑ i, ‖a i x‖ ^ 2 : ℝ) : ℂ) = ⟪x, num a x⟫ := by
  rw [num, LinearMap.sum_apply, inner_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (inner_star_mul (a i) x).symm

theorem Sec.sum_norm {n : ℝ} {x : H} (hx : Sec a n x) : ∑ i, ‖a i x‖ ^ 2 = n * ‖x‖ ^ 2 := by
  have h1 := sum_norm_a (a := a) x
  rw [hx, inner_smul_right, inner_self'] at h1
  exact_mod_cast h1

theorem Sec.eq_zero {n : ℝ} {x : H} (hx : Sec a n x) (hn : n < 0) : x = 0 := by
  have h1 := hx.sum_norm
  have h2 : 0 ≤ ∑ i, ‖a i x‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  by_contra hne
  have : 0 < ‖x‖ ^ 2 := by positivity
  nlinarith

theorem Sec.a_eq_zero {x : H} (hx : Sec a 0 x) (i : ι) : a i x = 0 := by
  have h1 := hx.sum_norm
  rw [zero_mul, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h1
  have := h1 i (Finset.mem_univ i)
  simpa using this

theorem norm_a_add (h : CAR a) (i : ι) (x : H) : ‖a i x‖ ^ 2 + ‖(star (a i)) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 := congrArg (fun Z : H →ₗ[ℂ] H => ⟪x, Z x⟫) (h.car i i)
  simp only [LinearMap.add_apply, inner_add_right, ite_true, one_apply_eq_self] at h1
  rw [inner_mul_star, inner_star_mul, inner_self'] at h1
  have h2 : ‖(star (a i)) x‖ ^ 2 + ‖a i x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  linarith

theorem Sec.sum_norm_star (h : CAR a) {n : ℝ} {x : H} (hx : Sec a n x) :
    ∑ i, ‖(star (a i)) x‖ ^ 2 = (Fintype.card ι - n) * ‖x‖ ^ 2 := by
  have : ∀ i, ‖(star (a i)) x‖ ^ 2 = ‖x‖ ^ 2 - ‖a i x‖ ^ 2 := fun i => by linarith [norm_a_add h i x]
  simp only [this, Finset.sum_sub_distrib, hx.sum_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### the two quadratic identities as norm identities -/

theorem opA_apply (i : ι) (x : H) :
    opA c a i x = (1 / 2 : ℂ) • ∑ j, ∑ k, c i j k • a j (a k x) := by
  simp [opA, opB, LinearMap.sum_apply, Finset.mul_sum]

theorem norm_identity (h : CAR a) (hc : Asym c) (hn : nsqC c = 1) (x : H) :
    ‖(star (opT c a)) x‖ ^ 2 + ‖opT c a x‖ ^ 2
      = ‖x‖ ^ 2 - (1 / 2) * (∑ i, ∑ j, ‖opB c a i j x‖ ^ 2) + ∑ i, ‖opA c a i x‖ ^ 2 := by
  have h1 := congrArg (fun Z : H →ₗ[ℂ] H => ⟪x, Z x⟫) (anticomm_opT h hc)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    inner_add_right, inner_sub_right, inner_smul_right, inner_sum, inner_mul_star, inner_star_mul,
    one_apply_eq_self, inner_self', hn, one_mul] at h1
  have h2 : (((‖(star (opT c a)) x‖ ^ 2 + ‖opT c a x‖ ^ 2 : ℝ)) : ℂ)
      = ((‖x‖ ^ 2 - (1 / 2) * (∑ i, ∑ j, ‖opB c a i j x‖ ^ 2) + ∑ i, ‖opA c a i x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at h1 ⊢
    exact h1
  exact_mod_cast h2

theorem norm_identity_star (h : CAR a) (hc : Asym c) (hn : nsqC c = 1) (x : H) :
    ∑ i, ‖(star (opA c a i)) x‖ ^ 2
      = ∑ i, ‖opA c a i x‖ ^ 2 + 3 * ‖x‖ ^ 2 - ∑ i, ∑ j, ‖opB c a i j x‖ ^ 2 := by
  have h1 := congrArg (fun Z : H →ₗ[ℂ] H => ⟪x, Z x⟫) (comm_opA h hc)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    inner_add_right, inner_sub_right, inner_smul_right, inner_sum, inner_mul_star, inner_star_mul,
    one_apply_eq_self, inner_self', hn, mul_one] at h1
  have h2 : ((∑ i, ‖(star (opA c a i)) x‖ ^ 2 : ℝ) : ℂ)
      = ((∑ i, ‖opA c a i x‖ ^ 2 + 3 * ‖x‖ ^ 2 - ∑ i, ∑ j, ‖opB c a i j x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at h1 ⊢
    exact h1
  exact_mod_cast h2

/-- one-particle matrix of the three-form -/
noncomputable def gm (c : ι → ι → ι → ℂ) (i j : ι) : ℂ :=
  (1 / 2 : ℂ) * ∑ k, ∑ m, c i k m * (starRingEnd ℂ) (c j k m)

theorem sum_opB (hc : Asym c) (x : H) :
    (((1 / 2) * ∑ i, ∑ j, ‖opB c a i j x‖ ^ 2 : ℝ) : ℂ) = ∑ p, ∑ q, gm c q p * ⟪a p x, a q x⟫ := by
  have h1 : ∀ i j, ((‖opB c a i j x‖ ^ 2 : ℝ) : ℂ)
      = ∑ p, ∑ q, (starRingEnd ℂ) (c p i j) * c q i j * ⟪a p x, a q x⟫ := by
    intro i j
    rw [← inner_self']
    simp only [opB, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_smul_left, inner_smul_right, hc.rot p i j, hc.rot q i j]; ring
  have h2 : (((1 / 2) * ∑ i, ∑ j, ‖opB c a i j x‖ ^ 2 : ℝ) : ℂ)
      = (1 / 2 : ℂ) * ∑ i, ∑ j, ((‖opB c a i j x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h2]
  simp only [h1, gm, Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ f : ι → ι → ι → ι → ℂ, ∑ i, ∑ j, ∑ p, ∑ q, f i j p q = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q := by
    intro f
    calc ∑ i, ∑ j, ∑ p, ∑ q, f i j p q = ∑ i, ∑ p, ∑ j, ∑ q, f i j p q :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ j, ∑ q, f i j p q := Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ q, ∑ j, f i j p q :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q := Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [e1]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end YangRDM
