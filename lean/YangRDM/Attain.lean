import YangRDM.KLift

/-!
# Uniform pair states attain Yang's value for every `K`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {n : ℝ} {K : ℕ} {Ω : H}

/-! ### antisymmetric arrays embed isometrically -/

/-- antisymmetric coefficient arrays -/
def Alt (v : (Fin K → ι) → ℂ) : Prop :=
  ∀ (t : Fin K → ι) (τ : Equiv.Perm (Fin K)), v (t ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * v t

theorem alt_asymm (v : (Fin K → ι) → ℂ) : Alt (asymm v) := fun t τ => asymm_perm v t τ

/-- fix the last index -/
def last (v : (Fin (K + 1) → ι) → ℂ) (i : ι) (t : Fin K → ι) : ℂ := v (Fin.snoc t i)

theorem slice_eq_last {v : (Fin (K + 1) → ι) → ℂ} (hv : Alt v) (i : ι) (t : Fin K → ι) :
    slice v i t = (-1 : ℂ) ^ K * last v i t := by
  have h1 := hv (Fin.cons i t) (finRotate (K + 1))
  have h2 : (Fin.cons i t : Fin (K + 1) → ι) ∘ (finRotate (K + 1)) = Fin.snoc t i :=
    (Fin.snoc_eq_cons_rotate t i).symm
  rw [h2, sign_finRotate] at h1
  unfold slice last
  rw [h1, ← mul_assoc]
  push_cast
  rw [← mul_pow]; norm_num

/-- extend a permutation by fixing the first index -/
theorem alt_slice {v : (Fin (K + 1) → ι) → ℂ} (hv : Alt v) (i : ι) : Alt (slice v i) := by
  intro t τ
  have h1 := hv (Fin.cons i t) (Equiv.Perm.decomposeFin.symm (0, τ))
  have h2 : (Fin.cons i t : Fin (K + 1) → ι) ∘ (Equiv.Perm.decomposeFin.symm (0, τ)) = Fin.cons i (t ∘ τ) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp
  rw [h2, Equiv.Perm.decomposeFin.symm_sign] at h1
  simpa [slice] using h1

theorem alt_last {v : (Fin (K + 1) → ι) → ℂ} (hv : Alt v) (i : ι) : Alt (last v i) := by
  intro t τ
  have h0 : ((-1 : ℂ) ^ K) * ((-1 : ℂ) ^ K) = 1 := by rw [← mul_pow]; norm_num
  have h1 : ∀ s, last v i s = (-1 : ℂ) ^ K * slice v i s := by
    intro s; rw [slice_eq_last hv, ← mul_assoc, h0, one_mul]
  rw [h1, h1, alt_slice hv i t τ]; ring

theorem opN_smul_arr (z : ℂ) (v : (Fin K → ι) → ℂ) : opN a (fun t => z * v t) = z • opN a v := by
  simp only [opN, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun t _ => by congr 1; ring

theorem opN_zero (v : (Fin 0 → ι) → ℂ) : opN a v = v default • (1 : H →ₗ[ℂ] H) := by
  simp [opN, mon_zero]

/-- commuting a creator through a `K`-body annihilator -/
theorem opN_star_a (h : CAR a) : ∀ {K : ℕ} {v : (Fin (K + 1) → ι) → ℂ}, Alt v → ∀ i : ι,
    opN a v * star (a i) = opN a (last v i) + ((-1 : ℂ) ^ (K + 1)) • (star (a i) * opN a v) := by
  intro K
  induction K with
  | zero =>
    intro v _ i
    have e1 : opN a v = ∑ j, v (Fin.cons j default) • a j := by
      simp [opN, sum_cons, mon_cons, mon_zero]
    have e2 : last v i default = v (Fin.cons i default) := by
      unfold last; congr 1; funext t; fin_cases t; rfl
    rw [opN_zero, e2, e1]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h.swap', smul_sub,
      Finset.sum_sub_distrib]
    simp [sub_eq_add_neg]
  | succ K ih =>
    intro v hv i
    have hL : ((K : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (K + 1).succ_ne_zero
    have e1 : ∀ j, last (slice v j) i = slice (last v i) j := by
      intro j; funext t
      simp only [last, slice]
      rw [Fin.cons_snoc_eq_snoc_cons]
    have e2 : ∀ j, a j * opN a (slice v j) * star (a i)
        = a j * opN a (slice (last v i) j)
          + ((-1 : ℂ) ^ (K + 1)) • ((if j = i then 1 else 0) * opN a (slice v j))
          + ((-1 : ℂ) ^ (K + 1 + 1)) • (star (a i) * (a j * opN a (slice v j))) := by
      intro j
      rw [mul_assoc, ih (alt_slice hv j) i, e1, mul_add, mul_smul_comm, ← mul_assoc (a j) (star _),
        h.swap' j i, sub_mul, smul_sub, pow_succ (-1 : ℂ) (K + 1), mul_neg_one, neg_smul, mul_assoc]
      abel
    have e3 : opN a (slice v i) = ((-1 : ℂ) ^ (K + 1)) • opN a (last v i) := by
      rw [← opN_smul_arr]
      congr 1; funext t; exact slice_eq_last hv i t
    have e4 : ∑ j, ((if j = i then (1 : H →ₗ[ℂ] H) else 0) * opN a (slice v j)) = opN a (slice v i) := by
      simp [ite_mul]
    have e5 : ∑ j, a j * opN a (slice (last v i) j) = ((K : ℂ) + 1) • opN a (last v i) := by
      have hK1 : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast K.succ_ne_zero
      rw [opN_succ (last v i), smul_smul, mul_one_div, div_self hK1, one_smul]
    have h0 : ((-1 : ℂ) ^ (K + 1)) * ((-1 : ℂ) ^ (K + 1)) = 1 := by rw [← mul_pow]; norm_num
    conv_lhs => rw [opN_succ]
    conv_rhs => rw [opN_succ v]
    simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, e2, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.mul_sum, e4, e5, e3]
    rw [smul_smul, h0, one_smul]
    push_cast
    rw [show ∀ X Y : H →ₗ[ℂ] H, (1 / ((K : ℂ) + 1 + 1)) • (((K : ℂ) + 1) • X + X + ((-1 : ℂ) ^ (K + 1 + 1)) • Y)
      = X + ((-1 : ℂ) ^ (K + 1 + 1)) • (1 / ((K : ℂ) + 1 + 1)) • Y from ?_]
    intro X Y
    have e6 : ((K : ℂ) + 1) • X + X = ((K : ℂ) + 1 + 1) • X := by module
    rw [smul_add, e6, smul_smul, one_div, inv_mul_cancel₀ hL, one_smul, smul_comm]

theorem mon_snoc (t : Fin K → ι) (i : ι) : mon a (Fin.snoc t i : Fin (K + 1) → ι) = mon a t * a i := by
  unfold mon
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp

/-- the `K`-body amplitude of the state created by an antisymmetric array -/
theorem amp_gen (h : CAR a) (w : Vac a Ω) : ∀ {K : ℕ} {v : (Fin K → ι) → ℂ}, Alt v → ∀ t,
    ⟪Ω, mon a t ((star (opN a v)) Ω)⟫ = (starRingEnd ℂ) (v t) := by
  intro K
  induction K with
  | zero =>
    intro v _ t
    rw [opN_zero, mon_zero, star_smul, star_one, LinearMap.smul_apply, one_apply_eq_self,
      one_apply_eq_self, inner_smul_right, inner_self', w.norm, Subsingleton.elim t default]
    simp
  | succ K ih =>
    intro v hv t
    have e0 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) Ω) (opN_star_a h hv (t (Fin.last K)))
    simp only [star_mul, star_star, star_add, star_smul, LinearMap.add_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, w.a_omega, map_zero, smul_zero, add_zero] at e0
    have e1 : mon a t = mon a (Fin.init t) * a (t (Fin.last K)) := by
      conv_lhs => rw [← Fin.snoc_init_self t]
      exact mon_snoc _ _
    rw [e1, mul_apply_eq_comp, e0, ih (alt_last hv _)]
    unfold last
    rw [Fin.snoc_init_self]

theorem norm_star_opN (h : CAR a) (w : Vac a Ω) {v : (Fin K → ι) → ℂ} (hv : Alt v) :
    ‖(star (opN a v)) Ω‖ ^ 2 = nsqN v := by
  have e1 : ((‖(star (opN a v)) Ω‖ ^ 2 : ℝ) : ℂ) = ((nsqN v : ℝ) : ℂ) := by
    rw [← inner_self', inner_star_left, nsqN]
    conv_lhs => rw [opN]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]
    rw [show (star ((1 / (K.factorial : ℂ)) • ∑ t, v t • mon a t)) Ω = (star (opN a v)) Ω from rfl]
    simp only [amp_gen h w hv, Complex.mul_conj']
    push_cast; rfl
  exact_mod_cast e1

end YangRDM
