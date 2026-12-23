import Mathlib

/-!
# Finite antisymmetric tensors

Elementary inequalities for complex antisymmetric two- and three-tensors on a finite index set,
written with plain sums over ordered indices.

Auxiliary results (namespace `YangRDM.Tensor`):
* `three_form_le` (L1): `½ ∑_km |∑_p u_p c_pkm|² ≤ (1/6) (∑ |c|²) (∑ |u|²)`;
* `two_form_le` (L2): `∑_j |∑_i u_i X_ij|² ≤ ½ (∑ |X|²) (∑ |u|²)`;
* `quad_form`: the quadratic form of a diagonal one-body matrix;
* `cut_sum`, `cut_row`: norms after deleting all entries that contain a given index;
* `trace_sq_le`: `|tr W|² ≤ (card - 2) ‖W‖²` if `W` annihilates two orthonormal vectors.

Main results (namespace `YangRDM`): `exists_second_kernel`, `tensor_tri`, `tensor_ker`,
`two_hole_tensor`.
-/

namespace YangRDM.Tensor
open Finset
open scoped ComplexConjugate

/-! ### Sums of squares, Cauchy–Schwarz, exchange of sums -/

section aux
variable {κ : Type*} [Fintype κ]

/-- `∑ |a|²` as a complex number. -/
lemma cast_sum1 (a : κ → ℂ) :
    ((∑ x, ‖a x‖ ^ 2 : ℝ) : ℂ) = ∑ x, a x * conj (a x) := by
  push_cast
  exact Finset.sum_congr rfl fun x _ => (Complex.mul_conj' _).symm

lemma cast_sum2 (a : κ → κ → ℂ) :
    ((∑ x, ∑ y, ‖a x y‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ y, a x y * conj (a x y) := by
  push_cast
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    (Complex.mul_conj' _).symm

lemma cast_sum3 (a : κ → κ → κ → ℂ) :
    ((∑ x, ∑ y, ∑ z, ‖a x y z‖ ^ 2 : ℝ) : ℂ)
      = ∑ x, ∑ y, ∑ z, a x y z * conj (a x y z) := by
  push_cast
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => (Complex.mul_conj' _).symm

/-- Cauchy–Schwarz for single sums. -/
lemma cs1 (a b : κ → ℂ) :
    ‖∑ x, a x * b x‖ ^ 2 ≤ (∑ x, ‖a x‖ ^ 2) * ∑ x, ‖b x‖ ^ 2 := by
  have h1 : ‖∑ x, a x * b x‖ ≤ ∑ x, ‖a x‖ * ‖b x‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun x _ => norm_mul _ _
  calc ‖∑ x, a x * b x‖ ^ 2 ≤ (∑ x, ‖a x‖ * ‖b x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Cauchy–Schwarz for double sums. -/
lemma cs2 (a b : κ → κ → ℂ) :
    ‖∑ i, ∑ j, a i j * b i j‖ ^ 2
      ≤ (∑ i, ∑ j, ‖a i j‖ ^ 2) * ∑ i, ∑ j, ‖b i j‖ ^ 2 := by
  have h := cs1 (fun x : κ × κ => a x.1 x.2) (fun x => b x.1 x.2)
  simpa only [Fintype.sum_prod_type] using h

/-- Cauchy–Schwarz for triple sums. -/
lemma cs3 (a b : κ → κ → κ → ℂ) :
    ‖∑ i, ∑ j, ∑ k, a i j k * b i j k‖ ^ 2
      ≤ (∑ i, ∑ j, ∑ k, ‖a i j k‖ ^ 2) * ∑ i, ∑ j, ∑ k, ‖b i j k‖ ^ 2 := by
  have h := cs1 (fun x : κ × κ × κ => a x.1 x.2.1 x.2.2) (fun x => b x.1 x.2.1 x.2.2)
  simpa only [Fintype.sum_prod_type] using h

/-- Cyclic renaming of the indices of a triple sum. -/
lemma sum_cyc {M : Type*} [AddCommMonoid M] (F : κ → κ → κ → M) :
    ∑ p, ∑ k, ∑ m, F k m p = ∑ p, ∑ k, ∑ m, F p k m := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- Exchange of two pairs of summation indices. -/
lemma sum_comm22 {M : Type*} [AddCommMonoid M] (F : κ → κ → κ → κ → M) :
    ∑ k, ∑ m, ∑ p, ∑ q, F k m p q = ∑ p, ∑ q, ∑ k, ∑ m, F k m p q := by
  calc ∑ k, ∑ m, ∑ p, ∑ q, F k m p q
      = ∑ k, ∑ p, ∑ m, ∑ q, F k m p q :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ p, ∑ k, ∑ m, ∑ q, F k m p q := Finset.sum_comm
    _ = ∑ p, ∑ k, ∑ q, ∑ m, F k m p q :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ k, ∑ m, F k m p q :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm

/-! ### Two-form inequality (L2) -/

lemma anti_pair (g : κ → κ → ℂ) (hg : ∀ i j, g i j = - g j i) (u y : κ → ℂ) :
    ∑ i, ∑ j, g i j * conj (conj (u i) * y j - conj (u j) * y i)
      = 2 * ∑ j, (∑ i, u i * g i j) * conj (y j) := by
  have h1 : ∀ i j, g i j * conj (conj (u i) * y j - conj (u j) * y i)
      = u i * g i j * conj (y j) + u j * g j i * conj (y i) := by
    intro i j
    rw [hg j i]
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  have h2 : ∑ i, ∑ j, u j * g j i * conj (y i) = ∑ i, ∑ j, u i * g i j * conj (y j) :=
    Finset.sum_comm
  have h3 : ∑ i, ∑ j, u i * g i j * conj (y j) = ∑ j, (∑ i, u i * g i j) * conj (y j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  simp only [h1, Finset.sum_add_distrib]
  rw [h2, h3]
  ring

/-- An antisymmetric bilinear form vanishes on the diagonal. -/
lemma anti_quad (g : κ → κ → ℂ) (hg : ∀ i j, g i j = - g j i) (u : κ → ℂ) :
    ∑ i, ∑ j, u i * u j * g i j = 0 := by
  have h : ∑ i, ∑ j, u i * u j * g i j = - ∑ i, ∑ j, u i * u j * g i j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hg j i]; ring
  linear_combination (1 / 2 : ℂ) * h

/-- **Lemma L2.** For an antisymmetric matrix `X` and any vector `u`,
`∑_j |∑_i u_i X_ij|² ≤ ½ (∑_ij |X_ij|²) (∑_i |u_i|²)`. -/
lemma two_form_le (X : κ → κ → ℂ) (hX : ∀ i j, X i j = - X j i) (u : κ → ℂ) :
    ∑ j, ‖∑ i, u i * X i j‖ ^ 2
      ≤ (1 / 2) * (∑ i, ∑ j, ‖X i j‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : κ → ℂ, y = fun j => ∑ i, u i * X i j := ⟨_, rfl⟩
  have hyj : ∀ j, ∑ i, u i * X i j = y j := fun j => by rw [hy]
  simp only [hyj]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ i, ‖u i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j, ‖y j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ i, ∑ j, ‖X i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : κ → κ → ℂ, f = fun i j => conj (u i) * y j - conj (u j) * y i :=
    ⟨_, rfl⟩
  have hfa : ∀ i j, f i j = - f j i := by intro i j; rw [hf]; ring
  have hNc : (N : ℂ) = ∑ i, u i * conj (u i) := by rw [hN]; exact cast_sum1 _
  have hSc : (S : ℂ) = ∑ j, y j * conj (y j) := by rw [hS]; exact cast_sum1 _
  have huy : ∑ i, u i * y i = 0 := by
    rw [← anti_quad X hX u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hyj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e1 : ∑ i, ∑ j, X i j * conj (f i j) = 2 * (S : ℂ) := by
    have := anti_pair X hX u y
    simp only [hyj] at this
    rw [hSc, ← this, hf]
  have hfu : ∀ j, ∑ i, u i * f i j = N * y j := by
    intro j
    have : ∀ i, u i * f i j = (u i * conj (u i)) * y j - (u i * y i) * conj (u j) := by
      intro i; rw [hf]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [huy, ← hNc]; ring
  have e2 : (∑ i, ∑ j, ‖f i j‖ ^ 2 : ℝ) = 2 * (N * S) := by
    have h : ((∑ i, ∑ j, ‖f i j‖ ^ 2 : ℝ) : ℂ) = ((2 * (N * S) : ℝ) : ℂ) := by
      rw [cast_sum2]
      have := anti_pair f hfa u y
      simp only [hfu] at this
      have h2 : ∑ i, ∑ j, f i j * conj (f i j)
          = ∑ i, ∑ j, f i j * conj (conj (u i) * y j - conj (u j) * y i) := by
        rw [hf]
      rw [h2, this]
      push_cast
      rw [hSc]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact_mod_cast h
  have h := cs2 X (fun i j => conj (f i j))
  rw [e1] at h
  simp only [RCLike.norm_conj] at h
  rw [e2, ← hQ] at h
  have hn : ‖(2 * (S : ℂ))‖ ^ 2 = 4 * S ^ 2 := by
    have : (2 * (S : ℂ)) = ((2 * S : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [hn] at h
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hN, ← hS, ← hQ]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · by_contra hcon
    push Not at hcon
    nlinarith

/-! ### Three-form inequality (L1) -/

lemma cyc_pair (g : κ → κ → κ → ℂ) (hg : ∀ p k m, g p k m = g k m p) (u : κ → ℂ)
    (y : κ → κ → ℂ) :
    ∑ p, ∑ k, ∑ m, g p k m *
        conj (conj (u p) * y k m + conj (u k) * y m p + conj (u m) * y p k)
      = 3 * ∑ k, ∑ m, (∑ p, u p * g p k m) * conj (y k m) := by
  obtain ⟨F, hF⟩ : ∃ F : κ → κ → κ → ℂ,
      F = fun p k m => u p * g p k m * conj (y k m) := ⟨_, rfl⟩
  have h1 : ∀ p k m, g p k m *
        conj (conj (u p) * y k m + conj (u k) * y m p + conj (u m) * y p k)
      = F p k m + F k m p + F m p k := by
    intro p k m
    rw [hF]
    simp only [map_add, map_mul, Complex.conj_conj]
    rw [← hg p k m, hg m p k]
    ring
  have h2 : ∑ p, ∑ k, ∑ m, F k m p = ∑ p, ∑ k, ∑ m, F p k m := sum_cyc F
  have h3 : ∑ p, ∑ k, ∑ m, F m p k = ∑ p, ∑ k, ∑ m, F p k m :=
    (sum_cyc fun p k m => F m p k).symm
  have h4 : ∑ p, ∑ k, ∑ m, F p k m
      = ∑ k, ∑ m, (∑ p, u p * g p k m) * conj (y k m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Finset.sum_mul]
  simp only [h1, Finset.sum_add_distrib]
  rw [h2, h3, h4]
  ring

/-- **Lemma L1.** For an antisymmetric three-tensor `c` and any vector `u`,
`½ ∑_km |∑_p u_p c_pkm|² ≤ (1/6) (∑_pkm |c_pkm|²) (∑_p |u_p|²)`. -/
lemma three_form_le (c : κ → κ → κ → ℂ) (h12 : ∀ i j k, c i j k = - c j i k)
    (h23 : ∀ i j k, c i j k = - c i k j) (u : κ → ℂ) :
    (1 / 2) * ∑ k, ∑ m, ‖∑ p, u p * c p k m‖ ^ 2
      ≤ (1 / 6) * (∑ p, ∑ k, ∑ m, ‖c p k m‖ ^ 2) * ∑ p, ‖u p‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : κ → κ → ℂ, y = fun k m => ∑ p, u p * c p k m := ⟨_, rfl⟩
  have hyj : ∀ k m, ∑ p, u p * c p k m = y k m := fun k m => by rw [hy]
  simp only [hyj]
  have hcyc : ∀ p k m, c p k m = c k m p := fun p k m => by
    rw [h12 p k m, h23 k p m, neg_neg]
  have hya : ∀ k m, y k m = - y m k := by
    intro k m
    rw [← hyj, ← hyj, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [h23 p k m]; ring
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ i, ‖u i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k, ∑ m, ‖y k m‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ p, ∑ k, ∑ m, ‖c p k m‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : κ → κ → κ → ℂ, f = fun p k m =>
      conj (u p) * y k m + conj (u k) * y m p + conj (u m) * y p k := ⟨_, rfl⟩
  have hfc : ∀ p k m, f p k m = f k m p := by intro p k m; rw [hf]; ring
  have hNc : (N : ℂ) = ∑ i, u i * conj (u i) := by rw [hN]; exact cast_sum1 _
  have hSc : (S : ℂ) = ∑ k, ∑ m, y k m * conj (y k m) := by rw [hS]; exact cast_sum2 _
  have huy : ∀ m, ∑ k, u k * y k m = 0 := by
    intro m
    rw [← anti_quad (fun p k => c p k m) (fun p k => h12 p k m) u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hyj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e1 : ∑ p, ∑ k, ∑ m, c p k m * conj (f p k m) = 3 * (S : ℂ) := by
    have := cyc_pair c hcyc u y
    simp only [hyj] at this
    rw [hSc, ← this, hf]
  have hfu : ∀ k m, ∑ p, u p * f p k m = N * y k m := by
    intro k m
    have : ∀ p, u p * f p k m = (u p * conj (u p)) * y k m - conj (u k) * (u p * y p m)
        + conj (u m) * (u p * y p k) := by
      intro p
      rw [hf, hya p m]
      ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [huy, huy, ← hNc]
    ring
  have e2 : (∑ p, ∑ k, ∑ m, ‖f p k m‖ ^ 2 : ℝ) = 3 * (N * S) := by
    have h : ((∑ p, ∑ k, ∑ m, ‖f p k m‖ ^ 2 : ℝ) : ℂ) = ((3 * (N * S) : ℝ) : ℂ) := by
      rw [cast_sum3]
      have := cyc_pair f hfc u y
      simp only [hfu] at this
      have h2 : ∑ p, ∑ k, ∑ m, f p k m * conj (f p k m)
          = ∑ p, ∑ k, ∑ m, f p k m *
            conj (conj (u p) * y k m + conj (u k) * y m p + conj (u m) * y p k) := by
        rw [hf]
      rw [h2, this]
      push_cast
      rw [hSc]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact_mod_cast h
  have h := cs3 c (fun p k m => conj (f p k m))
  rw [e1] at h
  simp only [RCLike.norm_conj] at h
  rw [e2, ← hQ] at h
  have hn : ‖(3 * (S : ℂ))‖ ^ 2 = 9 * S ^ 2 := by
    have : (3 * (S : ℂ)) = ((3 * S : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [hn] at h
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hN, ← hS, ← hQ]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · by_contra hcon
    push Not at hcon
    nlinarith

/-- A nonzero vector can be rescaled to a unit vector. -/
lemma exists_scale_unit (v : κ → ℂ) (hv : v ≠ 0) :
    ∃ a : ℂ, ∑ k, (a * v k) * conj (a * v k) = 1 := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ p, ‖v p‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨p₀, hp₀⟩ : ∃ p, v p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext hcon)
  have hSpos : 0 < S := by
    rw [hS]
    exact Finset.sum_pos' (fun p _ => sq_nonneg _)
      ⟨p₀, Finset.mem_univ _, by have := norm_pos_iff.mpr hp₀; positivity⟩
  refine ⟨((Real.sqrt S)⁻¹ : ℝ), ?_⟩
  have h1 : ∀ k, (((Real.sqrt S)⁻¹ : ℝ) : ℂ) * v k * conj ((((Real.sqrt S)⁻¹ : ℝ) : ℂ) * v k)
      = ((S⁻¹ : ℝ) : ℂ) * (v k * conj (v k)) := by
    intro k
    rw [map_mul, Complex.conj_ofReal]
    have : (S⁻¹ : ℝ) = (Real.sqrt S)⁻¹ * (Real.sqrt S)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hSpos.le]
    rw [this, Complex.ofReal_mul]
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [← cast_sum1, ← hS, ← Complex.ofReal_mul, inv_mul_cancel₀ hSpos.ne', Complex.ofReal_one]

end aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An antisymmetric complex matrix of odd size is singular. -/
lemma det_eq_zero_of_odd {n : Type*} [Fintype n] [DecidableEq n] (hodd : Odd (Fintype.card n))
    (M : Matrix n n ℂ) (hM : M.transpose = - M) : M.det = 0 := by
  have h : M.det = - M.det := by
    conv_lhs => rw [← Matrix.det_transpose, hM, Matrix.det_neg, hodd.neg_one_pow]
    ring
  linear_combination (1 / 2 : ℂ) * h

/-- A matrix whose rowsare orthogonal to two orthonormal vectors satisfies
`|tr W|² ≤ (card - 2) ‖W‖²`. -/
lemma trace_sq_le (W : ι → ι → ℂ) (v w : ι → ℂ)
    (hv : ∑ k, v k * conj (v k) = 1) (hw : ∑ k, w k * conj (w k) = 1)
    (hvw : ∑ k, conj (v k) * w k = 0)
    (hWv : ∀ m, ∑ j, W m j * v j = 0) (hWw : ∀ m, ∑ j, W m j * w j = 0) :
    ‖∑ m, W m m‖ ^ 2 ≤ (∑ m, ∑ j, ‖W m j‖ ^ 2) * ((Fintype.card ι : ℝ) - 2) := by
  obtain ⟨P, hP⟩ : ∃ P : ι → ι → ℂ, P = fun m j =>
      (if m = j then 1 else 0) - v j * conj (v m) - w j * conj (w m) := ⟨_, rfl⟩
  have hwv : ∑ k, conj (w k) * v k = 0 := by
    have := congrArg conj hvw
    rw [map_sum, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, Complex.conj_conj, mul_comm]
  have h1 : ∑ m, ∑ j, W m j * P m j = ∑ m, W m m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have : ∀ j, W m j * P m j = (if m = j then W m j else 0)
        - (W m j * v j) * conj (v m) - (W m j * w j) * conj (w m) := by
      intro j
      rw [hP]
      by_cases h : m = j
      · simp only [h, ite_true]; ring
      · simp only [h, ite_false]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hWv, hWw]
    simp
  have h2 : (∑ m, ∑ j, ‖P m j‖ ^ 2 : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    have key : ((∑ m, ∑ j, ‖P m j‖ ^ 2 : ℝ) : ℂ) = (((Fintype.card ι : ℝ) - 2 : ℝ) : ℂ) := by
      rw [cast_sum2]
      have : ∀ m j, P m j * conj (P m j)
          = (if m = j then 1 - 2 * (v m * conj (v m)) - 2 * (w m * conj (w m)) else 0)
            + (v m * conj (v m)) * (v j * conj (v j)) + (w m * conj (w m)) * (w j * conj (w j))
            + (conj (v m) * w m) * (conj (w j) * v j)
            + (conj (w m) * v m) * (conj (v j) * w j) := by
        intro m j
        rw [hP]
        by_cases h : m = j
        · subst h
          simp only [ite_true, map_sub, map_mul, map_one, Complex.conj_conj]; ring
        · simp only [h, ite_false, map_sub, map_mul, map_zero, Complex.conj_conj]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hw, hvw, hwv]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hv, hw, mul_one, mul_zero, Finset.sum_const_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      push_cast
      ring
    exact_mod_cast key
  have h := cs2 W P
  rwa [h1, h2] at h

/-! ### One-body matrix and quadratic form -/

lemma occ_eq (c : ι → ι → ι → ℂ) (l : ι → ℝ)
    (hG : ∀ i j, (1 / 2 : ℂ) * ∑ k, ∑ m, c i k m * (starRingEnd ℂ) (c j k m)
      = if i = j then (l i : ℂ) else 0) (i : ι) :
    (1 / 2) * ∑ k, ∑ m, ‖c i k m‖ ^ 2 = l i := by
  have h := hG i i
  rw [ite_eq_left rfl, ← cast_sum2] at h
  have h' : (((1 / 2) * ∑ k, ∑ m, ‖c i k m‖ ^ 2 : ℝ) : ℂ) = (l i : ℂ) := by
    rw [← h]; push_cast; rfl
  exact_mod_cast h'

/-- The quadratic form of the one-body matrix. -/
lemma quad_form (c : ι → ι → ι → ℂ) (l : ι → ℝ)
    (hG : ∀ i j, (1 / 2 : ℂ) * ∑ k, ∑ m, c i k m * (starRingEnd ℂ) (c j k m)
      = if i = j then (l i : ℂ) else 0) (u : ι → ℂ) :
    (1 / 2) * ∑ k, ∑ m, ‖∑ p, u p * c p k m‖ ^ 2 = ∑ p, ‖u p‖ ^ 2 * l p := by
  have h1 : ∀ k m, (∑ p, u p * c p k m) * conj (∑ p, u p * c p k m)
      = ∑ p, ∑ q, u p * conj (u q) * (c p k m * conj (c q k m)) := by
    intro k m
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul]; ring
  have h2 : ∀ p q, ∑ k, ∑ m, c p k m * conj (c q k m) = 2 * if p = q then (l p : ℂ) else 0 := by
    intro p q
    rw [← hG p q]; ring
  have key : ∑ k, ∑ m, (∑ p, u p * c p k m) * conj (∑ p, u p * c p k m)
      = 2 * ∑ p, u p * conj (u p) * (l p : ℂ) := by
    simp only [h1]
    rw [sum_comm22, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [← Finset.mul_sum, h2]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h3 : (((1 / 2) * ∑ k, ∑ m, ‖∑ p, u p * c p k m‖ ^ 2 : ℝ) : ℂ)
      = ((∑ p, ‖u p‖ ^ 2 * l p : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, cast_sum2, key]
    push_cast
    rw [← mul_assoc]
    norm_num
    exact Finset.sum_congr rfl fun p _ => by rw [Complex.mul_conj']
  exact_mod_cast h3

/-! ### Removing one index from a three-tensor -/

/-- The tensor `c` with all entries containing the index `i` set to zero. -/
def cut (i : ι) (c : ι → ι → ι → ℂ) : ι → ι → ι → ℂ :=
  fun p k m => if p = i ∨ k = i ∨ m = i then 0 else c p k m

omit [Fintype ι] in
lemma cut_anti12 (i : ι) (c : ι → ι → ι → ℂ) (h12 : ∀ i j k, c i j k = - c j i k) (p k m : ι) :
    cut i c p k m = - cut i c k p m := by
  unfold cut
  by_cases h : p = i ∨ k = i ∨ m = i
  · have h' : k = i ∨ p = i ∨ m = i := by tauto
    rw [ite_eq_left h, ite_eq_left h', neg_zero]
  · have h' : ¬ (k = i ∨ p = i ∨ m = i) := by tauto
    rw [ite_eq_right h, ite_eq_right h', h12]

omit [Fintype ι] in
lemma cut_anti23 (i : ι) (c : ι → ι → ι → ℂ) (h23 : ∀ i j k, c i j k = - c i k j) (p k m : ι) :
    cut i c p k m = - cut i c p m k := by
  unfold cut
  by_cases h : p = i ∨ k = i ∨ m = i
  · have h' : p = i ∨ m = i ∨ k = i := by tauto
    rw [ite_eq_left h, ite_eq_left h', neg_zero]
  · have h' : ¬ (p = i ∨ m = i ∨ k = i) := by tauto
    rw [ite_eq_right h, ite_eq_right h', h23]

section anti
variable (c : ι → ι → ι → ℂ) (h12 : ∀ i j k, c i j k = - c j i k)
  (h23 : ∀ i j k, c i j k = - c i k j)
include h12 h23

omit [Fintype ι] [DecidableEq ι] in
lemma anti_cyc (p k m : ι) : c p k m = c k m p := by
  rw [h12 p k m, h23 k p m, neg_neg]

omit [Fintype ι] [DecidableEq ι] h23 in
lemma anti_zero12 (p m : ι) : c p p m = 0 := by
  have := h12 p p m
  linear_combination (1 / 2 : ℂ) * this

omit [Fintype ι] [DecidableEq ι] h12 in
lemma anti_zero23 (p m : ι) : c p m m = 0 := by
  have := h23 p m m
  linear_combination (1 / 2 : ℂ) * this

omit [Fintype ι] [DecidableEq ι] in
lemma anti_zero13 (p m : ι) : c p m p = 0 := by
  rw [← anti_cyc c h12 h23]
  exact anti_zero12 c h12 p m

end anti

/-- Squared norm of the cut tensor: the entries containing `i` are removed. -/
lemma cut_sum (c : ι → ι → ι → ℂ) (h12 : ∀ i j k, c i j k = - c j i k)
    (h23 : ∀ i j k, c i j k = - c i k j) (i : ι) :
    ∑ p, ∑ k, ∑ m, ‖cut i c p k m‖ ^ 2
      = ∑ p, ∑ k, ∑ m, ‖c p k m‖ ^ 2 - 3 * ∑ k, ∑ m, ‖c i k m‖ ^ 2 := by
  have h1 : ∀ p k m, ‖cut i c p k m‖ ^ 2 = ‖c p k m‖ ^ 2
      - (if p = i then ‖c i k m‖ ^ 2 else 0) - (if k = i then ‖c i m p‖ ^ 2 else 0)
      - (if m = i then ‖c i p k‖ ^ 2 else 0) := by
    intro p k m
    unfold cut
    by_cases hp : p = i <;> by_cases hk : k = i <;> by_cases hm : m = i
    · subst hp; subst hk; subst hm; simp [anti_zero12 c h12]
    · subst hp; subst hk; simp [anti_zero12 c h12, anti_zero13 c h12 h23, hm]
    · subst hp; subst hm; simp [anti_zero12 c h12, anti_zero13 c h12 h23, hk]
    · subst hp; simp [hk, hm]
    · subst hk; subst hm; simp [anti_zero12 c h12, anti_zero23 c h23, anti_zero13 c h12 h23, hp]
    · subst hk; simp [hp, hm, anti_cyc c h12 h23 p k m]
    · subst hm; simp [hp, hk, ← anti_cyc c h12 h23 m p k]
    · simp [hp, hk, hm]
  have h2 : ∑ p, ∑ k, ∑ m, (if p = i then ‖c i k m‖ ^ 2 else 0)
      = ∑ k, ∑ m, ‖c i k m‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  have h3 : ∑ p, ∑ k, ∑ m, (if k = i then ‖c i m p‖ ^ 2 else 0)
      = ∑ k, ∑ m, ‖c i k m‖ ^ 2 := by
    rw [← h2]
    exact sum_cyc fun p k m => if p = i then ‖c i k m‖ ^ 2 else 0
  have h4 : ∑ p, ∑ k, ∑ m, (if m = i then ‖c i p k‖ ^ 2 else 0)
      = ∑ k, ∑ m, ‖c i k m‖ ^ 2 := by
    rw [← h2]
    exact (sum_cyc fun p k m => if m = i then ‖c i p k‖ ^ 2 else 0).symm
  simp only [h1, Finset.sum_sub_distrib]
  rw [h2, h3, h4]
  ring

/-- A row of the cut tensor. -/
lemma cut_row (c : ι → ι → ι → ℂ) (h12 : ∀ i j k, c i j k = - c j i k)
    (h23 : ∀ i j k, c i j k = - c i k j) (i j : ι) (hij : i ≠ j) :
    ∑ k, ∑ m, ‖cut i c j k m‖ ^ 2
      = ∑ k, ∑ m, ‖c j k m‖ ^ 2 - 2 * ∑ k, ‖c i j k‖ ^ 2 := by
  have h1 : ∀ k m, ‖cut i c j k m‖ ^ 2 = ‖c j k m‖ ^ 2
      - (if k = i then ‖c i j m‖ ^ 2 else 0) - (if m = i then ‖c i j k‖ ^ 2 else 0) := by
    intro k m
    have hj : ¬ j = i := fun h => hij h.symm
    unfold cut
    by_cases hk : k = i <;> by_cases hm : m = i
    · subst hk; subst hm; simp [anti_zero23 c h23, anti_zero13 c h12 h23]
    · subst hk; simp [hj, hm, h12 j k m]
    · subst hm; simp [hj, hk, ← anti_cyc c h12 h23 m j k]
    · simp [hj, hk, hm]
  have h2 : ∑ k, ∑ m, (if k = i then ‖c i j m‖ ^ 2 else 0) = ∑ k, ‖c i j k‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  have h3 : ∑ k, ∑ m, (if m = i then ‖c i j k‖ ^ 2 else 0) = ∑ k, ‖c i j k‖ ^ 2 := by
    simp
  simp only [h1, Finset.sum_sub_distrib]
  rw [h2, h3]
  ring

/-- Inclusion–exclusion: `l_i + l_j - ∑_k |c_ijk|² ≤ 1`. -/
lemma pair_count (c : ι → ι → ι → ℂ) (h12 : ∀ i j k, c i j k = - c j i k)
    (h23 : ∀ i j k, c i j k = - c i k j)
    (hc : ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2 = 6) (l : ι → ℝ)
    (hocc : ∀ i, (1 / 2) * ∑ k, ∑ m, ‖c i k m‖ ^ 2 = l i) (i j : ι) (hij : i ≠ j) :
    l i + l j - ∑ k, ‖c i j k‖ ^ 2 ≤ 1 := by
  have h := three_form_le (cut i c) (cut_anti12 i c h12) (cut_anti23 i c h23)
    (fun p => if p = j then 1 else 0)
  have h1 : ∀ k m, ∑ p, (if p = j then (1 : ℂ) else 0) * cut i c p k m = cut i c j k m := by
    intro k m; simp
  have h2 : ∑ p, ‖(if p = j then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  simp only [h1] at h
  rw [h2, cut_sum c h12 h23, cut_row c h12 h23 i j hij, hc] at h
  linarith [hocc i, hocc j]

end YangRDM.Tensor

namespace YangRDM
open Finset Tensor
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An antisymmetric matrix of even size with a nonzero kernel vector `v` has a second kernel
vector orthogonal to `v`. -/
theorem exists_second_kernel (heven : Even (Fintype.card ι)) (γ : ι → ι → ℂ)
    (hγ : ∀ i j, γ i j = - γ j i) (v : ι → ℂ) (hv : v ≠ 0)
    (h0 : ∀ j, ∑ k, γ j k * v k = 0) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ (∀ j, ∑ k, γ j k * w k = 0) ∧ ∑ k, (starRingEnd ℂ) (v k) * w k = 0 := by
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ, M = Matrix.fromBlocks
      (Matrix.of γ) (Matrix.of fun j _ => conj (v j)) (Matrix.of fun _ k => - conj (v k)) 0 :=
    ⟨_, rfl⟩
  have hM : M.transpose = - M := by
    rw [hMdef]
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simpa using hγ b a
    · simp
    · simp
    · simp
  have hodd : Odd (Fintype.card (ι ⊕ Unit)) := by
    rw [Fintype.card_sum, Fintype.card_unit]
    exact heven.add_one
  have hdet : M.det = 0 := det_eq_zero_of_odd hodd M hM
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hA : ∀ j, ∑ k, γ j k * x (Sum.inl k) + conj (v j) * x (Sum.inr ()) = 0 := by
    intro j
    have := congrFun hx (Sum.inl j)
    rw [hMdef] at this
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using this
  have hB : ∑ k, conj (v k) * x (Sum.inl k) = 0 := by
    have := congrFun hx (Sum.inr ())
    rw [hMdef] at this
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using this
  have hS : x (Sum.inr ()) * ∑ j, v j * conj (v j) = 0 := by
    have h1 : ∑ j, v j * (∑ k, γ j k * x (Sum.inl k) + conj (v j) * x (Sum.inr ())) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hA j, mul_zero]
    have h2 : ∑ j, v j * ∑ k, γ j k * x (Sum.inl k) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ∀ j, v j * (γ j k * x (Sum.inl k)) = - x (Sum.inl k) * (γ k j * v j) := by
        intro j; rw [hγ j k]; ring
      simp only [this, ← Finset.mul_sum]
      rw [h0 k, mul_zero]
    simp only [mul_add, Finset.sum_add_distrib] at h1
    rw [h2, zero_add] at h1
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hvpos : ∑ j, v j * conj (v j) ≠ 0 := by
    intro h
    apply hv
    have h1 : ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h]; push_cast
      exact Finset.sum_congr rfl fun x _ => (Complex.mul_conj' _).symm
    have h2 : (∑ j, ‖v j‖ ^ 2 : ℝ) = 0 := by exact_mod_cast h1
    funext j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖v j‖).mp h2 j
      (Finset.mem_univ j)
    simpa using h3
  have ht : x (Sum.inr ()) = 0 := (mul_eq_zero.mp hS).resolve_right hvpos
  refine ⟨fun k => x (Sum.inl k), ?_, ?_, hB⟩
  · intro hw
    apply hx0
    funext a
    rcases a with a | a
    · exact congrFun hw a
    · exact ht
  · intro j
    have := hA j
    rwa [ht, mul_zero, add_zero] at this

/-- If the one-body matrix of a normalised antisymmetric three-tensor is diagonal with entries `l`,
then for `i ≠ j` some third index carries at least `l i + l j - 1`. -/
theorem tensor_tri (c : ι → ι → ι → ℂ) (h12 : ∀ i j k, c i j k = - c j i k)
    (h23 : ∀ i j k, c i j k = - c i k j)
    (hc : ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2 = 6) (hcard : 3 ≤ Fintype.card ι)
    (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hG : ∀ i j, (1 / 2 : ℂ) * ∑ k, ∑ m, c i k m * (starRingEnd ℂ) (c j k m)
      = if i = j then (l i : ℂ) else 0) :
    ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ l i + l j - 1 ≤ l k := by
  intro i j hij
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ∑ k, ‖c i j k‖ ^ 2 := ⟨_, rfl⟩
  have hcount : l i + l j - n ≤ 1 := by
    rw [hn]; exact pair_count c h12 h23 hc l (occ_eq c l hG) i j hij
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  -- the largest occupation outside `{i, j}`
  have hne : (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have hsub : (Finset.univ : Finset ι) ⊆ {i, j} := by
      intro k hk
      have := hcon hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h1 := Finset.card_le_card hsub
    have h2 : ({i, j} : Finset ι).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ l hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  refine ⟨k, hk.1, hk.2, ?_⟩
  -- the quadratic form at `u_p = conj c_ijp`
  have hq := quad_form c l hG (fun p => conj (c i j p))
  simp only [RCLike.norm_conj] at hq
  have hup : ∑ p, ‖c i j p‖ ^ 2 * l p ≤ n * l k := by
    rw [hn, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hpi : p = i
    · subst hpi; simp [anti_zero13 c h12 h23]
    · by_cases hpj : p = j
      · subst hpj; simp [anti_zero23 c h23]
      · exact mul_le_mul_of_nonneg_left (hmax p ⟨hpi, hpj⟩) (sq_nonneg _)
  have hent : ∀ k m, (k = i ∧ m = j) ∨ (k = j ∧ m = i) →
      ‖∑ p, conj (c i j p) * c p k m‖ ^ 2 = n ^ 2 := by
    intro k m hkm
    have h1 : ∑ p, conj (c i j p) * c i j p = (n : ℂ) := by
      rw [hn, cast_sum1]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : ∀ p, c p k m = c k m p := fun p => anti_cyc c h12 h23 p k m
      simp only [this]
      rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · have : ∀ p, c p k m = - c m k p := fun p => by
        rw [anti_cyc c h12 h23 p k m, h12]
      simp only [this, mul_neg, Finset.sum_neg_distrib, norm_neg]
      rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hlow : 2 * n ^ 2 ≤ ∑ k, ∑ m, ‖∑ p, conj (c i j p) * c p k m‖ ^ 2 := by
    have h1 : ∑ m, ‖∑ p, conj (c i j p) * c p i m‖ ^ 2
        + ∑ m, ‖∑ p, conj (c i j p) * c p j m‖ ^ 2
        ≤ ∑ k, ∑ m, ‖∑ p, conj (c i j p) * c p k m‖ ^ 2 := by
      rw [← Finset.sum_pair (f := fun k => ∑ m, ‖∑ p, conj (c i j p) * c p k m‖ ^ 2) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => Finset.sum_nonneg fun m _ => sq_nonneg _
    have h2 : n ^ 2 ≤ ∑ m, ‖∑ p, conj (c i j p) * c p i m‖ ^ 2 := by
      rw [← hent i j (Or.inl ⟨rfl, rfl⟩)]
      exact Finset.single_le_sum (f := fun m => ‖∑ p, conj (c i j p) * c p i m‖ ^ 2)
        (fun m _ => sq_nonneg _) (Finset.mem_univ j)
    have h3 : n ^ 2 ≤ ∑ m, ‖∑ p, conj (c i j p) * c p j m‖ ^ 2 := by
      rw [← hent j i (Or.inr ⟨rfl, rfl⟩)]
      exact Finset.single_le_sum (f := fun m => ‖∑ p, conj (c i j p) * c p j m‖ ^ 2)
        (fun m _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hfin : n * n ≤ n * l k := by nlinarith
  rcases hn0.eq_or_lt with h0 | h0
  · linarith [hl k]
  · have := le_of_mul_le_mul_left hfin h0
    linarith

/-- If the one-body matrix of a normalised antisymmetric three-tensor on an even number of indices
is diagonal with entries `l`, then for every `i` some other index carries at most `1 - l i`. -/
theorem tensor_ker (c : ι → ι → ι → ℂ) (h12 : ∀ i j k, c i j k = - c j i k)
    (h23 : ∀ i j k, c i j k = - c i k j)
    (hc : ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2 = 6) (heven : Even (Fintype.card ι))
    (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hG : ∀ i j, (1 / 2 : ℂ) * ∑ k, ∑ m, c i k m * (starRingEnd ℂ) (c j k m)
      = if i = j then (l i : ℂ) else 0) :
    ∀ i, ∃ k, k ≠ i ∧ l k ≤ 1 - l i := by
  have _ := hl
  intro i
  have hv : (fun k => if k = i then (1 : ℂ) else 0) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  obtain ⟨y, hy0, hyker, hyorth⟩ := exists_second_kernel heven (fun j k => c i j k)
    (fun j k => h23 i j k) (fun k => if k = i then (1 : ℂ) else 0) hv
    (fun j => by simp [anti_zero13 c h12 h23])
  have hyi : y i = 0 := by simpa using hyorth
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ p, ‖y p‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨p₀, hp₀⟩ : ∃ p, y p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hy0 (funext hcon)
  have hSpos : 0 < S := by
    rw [hS]
    exact Finset.sum_pos' (fun p _ => sq_nonneg _)
      ⟨p₀, Finset.mem_univ _, by have := norm_pos_iff.mpr hp₀; positivity⟩
  have hne : (Finset.univ.filter fun k => k ≠ i).Nonempty :=
    ⟨p₀, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rintro rfl
      exact hp₀ hyi⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ l hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmin
  refine ⟨k, hk, ?_⟩
  have hlow : S * l k ≤ ∑ p, ‖y p‖ ^ 2 * l p := by
    rw [hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : p = i
    · rw [hp, hyi]; simp
    · exact mul_le_mul_of_nonneg_left (hmin p hp) (sq_nonneg _)
  have hcut : ∀ k m, ∑ p, y p * c p k m = ∑ p, y p * cut i c p k m := by
    intro k m
    by_cases hki : k = i
    · have h1 : ∑ p, y p * cut i c p k m = 0 :=
        Finset.sum_eq_zero fun p _ => by unfold cut; simp [hki]
      rw [h1, ← hyker m, hki]
      exact Finset.sum_congr rfl fun p _ => by rw [anti_cyc c h12 h23 p i m, mul_comm]
    · by_cases hmi : m = i
      · have h1 : ∑ p, y p * cut i c p k m = 0 :=
          Finset.sum_eq_zero fun p _ => by unfold cut; simp [hmi]
        rw [h1, ← neg_eq_zero, ← hyker k, ← Finset.sum_neg_distrib, hmi]
        exact Finset.sum_congr rfl fun p _ => by
          rw [anti_cyc c h12 h23 p k i, h12 k i p]; ring
      · refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p = i
        · rw [hp, hyi]; ring
        · unfold cut; simp [hp, hki, hmi]
  have hq := quad_form c l hG y
  have hL := three_form_le (cut i c) (cut_anti12 i c h12) (cut_anti23 i c h23) y
  simp only [← hcut] at hL
  rw [hq, cut_sum c h12 h23, hc, ← hS] at hL
  have hocc := occ_eq c l hG i
  have h6 : (1 / 6) * (6 - 3 * ∑ k, ∑ m, ‖c i k m‖ ^ 2) = 1 - l i := by linarith
  rw [h6] at hL
  have : S * l k ≤ S * (1 - l i) := by linarith
  exact le_of_mul_le_mul_left this hSpos

/-- The two-hole inequality for a normalised antisymmetric three-tensor `c` and a normalised
antisymmetric two-tensor `β` on `2 D + 2` indices. -/
theorem two_hole_tensor (D : ℝ) (hD : 2 ≤ D) (hcard : (Fintype.card ι : ℝ) = 2 * D + 2)
    (heven : Even (Fintype.card ι))
    (c : ι → ι → ι → ℂ) (h12 : ∀ i j k, c i j k = - c j i k) (h23 : ∀ i j k, c i j k = - c i k j)
    (β : ι → ι → ℂ) (hβ : ∀ i j, β i j = - β j i)
    (hc : ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2 = 6) (hβ1 : ∑ i, ∑ j, ‖β i j‖ ^ 2 = 2) :
    1 + ∑ i, ‖(1 / 2 : ℂ) * ∑ j, ∑ k, c i j k * β j k‖ ^ 2
      - (1 / 2) * ∑ i, ∑ j, ∑ m, ‖∑ k, c i j k * β m k‖ ^ 2 ≤ 2 - 2 / D := by
  have _ := hβ
  obtain ⟨z, hz⟩ : ∃ z : ι → ℂ, z = fun i => (1 / 2 : ℂ) * ∑ j, ∑ k, c i j k * β j k :=
    ⟨_, rfl⟩
  have hzi : ∀ i, (1 / 2 : ℂ) * ∑ j, ∑ k, c i j k * β j k = z i := fun i => by rw [hz]
  simp only [hzi]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ i, ‖z i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (1 / 2) * ∑ i, ∑ j, ∑ m, ‖∑ k, c i j k * β m k‖ ^ 2 :=
    ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hR, ← hT]
  have hDpos : 0 < D := by linarith
  have h2D : 2 / D ≤ 1 := by rw [div_le_one hDpos]; exact hD
  rcases hR0.eq_or_lt with h0 | hRpos
  · rw [← h0]; linarith
  have hRc : (R : ℂ) = ∑ i, z i * conj (z i) := by rw [hR]; exact cast_sum1 _
  -- the contraction `γ = ∑_i conj z_i c_i..`
  obtain ⟨γ, hγdef⟩ : ∃ γ : ι → ι → ℂ, γ = fun j k => ∑ i, conj (z i) * c i j k := ⟨_, rfl⟩
  have hγjk : ∀ j k, ∑ i, conj (z i) * c i j k = γ j k := fun j k => by rw [hγdef]
  have hγa : ∀ j k, γ j k = - γ k j := by
    intro j k
    rw [← hγjk, ← hγjk, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [h23 i j k]; ring
  have htr : ∑ j, ∑ k, γ j k * β j k = 2 * (R : ℂ) := by
    have h1 : ∑ j, ∑ k, γ j k * β j k = ∑ j, ∑ k, ∑ i, conj (z i) * (c i j k * β j k) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← hγjk, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← sum_cyc fun j k i => conj (z i) * (c i j k * β j k), hRc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Finset.mul_sum]
    have : ∑ j, ∑ k, c i j k * β j k = 2 * z i := by rw [← hzi]; ring
    rw [this]; ring
  have hn2R : ‖(2 * (R : ℂ))‖ ^ 2 = 4 * R ^ 2 := by
    have : (2 * (R : ℂ)) = ((2 * R : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  -- `R ≤ 1`
  have hγle : ∑ j, ∑ k, ‖γ j k‖ ^ 2 ≤ 2 * R := by
    have := three_form_le c h12 h23 (fun i => conj (z i))
    simp only [hγjk, RCLike.norm_conj, hc, ← hR] at this
    linarith
  have hR1 : R ≤ 1 := by
    have h := cs2 γ β
    rw [htr, hβ1, hn2R] at h
    nlinarith
  -- the matrix `W`
  obtain ⟨W, hW⟩ : ∃ W : ι → ι → ℂ, W = fun m j => ∑ k, γ j k * β m k := ⟨_, rfl⟩
  have hWmj : ∀ m j, W m j = ∑ k, γ j k * β m k := fun m j => by rw [hW]
  have hWle : ∑ m, ∑ j, ‖W m j‖ ^ 2 ≤ R * T := by
    have h1 : ∀ m, ∑ j, ‖W m j‖ ^ 2
        ≤ (1 / 2) * (∑ i, ∑ j, ‖∑ k, c i j k * β m k‖ ^ 2) * R := by
      intro m
      have h := two_form_le (fun i j => ∑ k, c i j k * β m k) (by
        intro i j
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [h12 i j k]; ring) (fun i => conj (z i))
      have e : ∀ j, ∑ i, conj (z i) * ∑ k, c i j k * β m k = W m j := by
        intro j
        rw [hWmj]
        simp only [← hγjk, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      simp only [e, RCLike.norm_conj, ← hR] at h
      exact h
    calc ∑ m, ∑ j, ‖W m j‖ ^ 2
        ≤ ∑ m, (1 / 2) * (∑ i, ∑ j, ‖∑ k, c i j k * β m k‖ ^ 2) * R :=
          Finset.sum_le_sum fun m _ => h1 m
      _ = R * T := by
          rw [← Finset.sum_mul, ← Finset.mul_sum,
            sum_cyc fun i j m => ‖∑ k, c i j k * β m k‖ ^ 2, ← hT, mul_comm]
  have hWtr : ∑ m, W m m = 2 * (R : ℂ) := by rw [← htr, hW]
  -- the two kernel vectors of `γ`
  have hker : ∀ v : ι → ℂ, (∀ j, ∑ k, γ j k * v k = 0) → ∀ m, ∑ j, W m j * v j = 0 := by
    intro v hv m
    have h1 : ∀ j, W m j * v j = ∑ k, - β m k * (γ k j * v j) := by
      intro j
      rw [hWmj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [hγa j k]; ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, hv k, mul_zero]
  have hv0 : (fun k => conj (z k)) ≠ 0 := by
    intro h
    have h1 : ∀ k, ‖z k‖ ^ 2 = 0 := by
      intro k
      have h2 : conj (z k) = 0 := congrFun h k
      have h3 : z k = 0 := by simpa using h2
      rw [h3]; simp
    rw [hR] at hRpos
    simp only [h1, Finset.sum_const_zero, lt_irrefl] at hRpos
  have hvker : ∀ j, ∑ k, γ j k * conj (z k) = 0 := by
    intro j
    rw [← anti_quad (fun i k => c i j k) (fun i k => by
      rw [anti_cyc c h12 h23 i j k, anti_cyc c h12 h23 j k i, h12 k i j,
        anti_cyc c h12 h23 k j i, anti_cyc c h12 h23 j i k, h23 i k j]) (fun k => conj (z k)),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hγjk, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨w, hw0, hwker, hworth⟩ :=
    exists_second_kernel heven γ hγa (fun k => conj (z k)) hv0 hvker
  obtain ⟨a, ha⟩ := exists_scale_unit _ hv0
  obtain ⟨b, hb⟩ := exists_scale_unit w hw0
  have htrle := trace_sq_le W (fun k => a * conj (z k)) (fun k => b * w k) ha hb
    (by
      have : ∀ k, conj (a * conj (z k)) * (b * w k)
          = conj a * b * (conj (conj (z k)) * w k) := by
        intro k; rw [map_mul]; ring
      simp only [this, ← Finset.mul_sum]
      rw [hworth, mul_zero])
    (fun m => by
      have : ∀ j, W m j * (a * conj (z j)) = a * (W m j * conj (z j)) := fun j => by ring
      simp only [this, ← Finset.mul_sum]
      rw [hker _ hvker m, mul_zero])
    (fun m => by
      have : ∀ j, W m j * (b * w j) = b * (W m j * w j) := fun j => by ring
      simp only [this, ← Finset.mul_sum]
      rw [hker _ hwker m, mul_zero])
  rw [hWtr, hn2R, hcard] at htrle
  -- `2 R ≤ D T`
  have h1 : 4 * R ^ 2 ≤ (R * T) * (2 * D) := by
    refine htrle.trans ?_
    have : (2 * D + 2 - 2 : ℝ) = 2 * D := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hWle (by linarith)
  have h2 : 2 * R ≤ D * T := by
    have : (2 * R) * (2 * R) ≤ (2 * R) * (D * T) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h3 : 2 / D * R ≤ T := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]; linarith
  nlinarith

end YangRDM
