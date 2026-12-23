import YangRDM.KForm

/-!
# The consecutive-degree inequality for every `K`, and Yang's bound for `K = 2, 3, 4`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {n : ℝ} {K : ℕ}

/-- rotate the first index -/
noncomputable def rotS (U : ι → ι → ℂ) (v : (Fin (K + 1) → ι) → ℂ) (p : ι) (t : Fin K → ι) : ℂ :=
  ∑ i, (starRingEnd ℂ) (U p i) * slice v i t

theorem opN_rotS (U : ι → ι → ℂ) (v : (Fin (K + 1) → ι) → ℂ) (p : ι) :
    opN a (rotS U v p) = ∑ i, (starRingEnd ℂ) (U p i) • opN a (slice v i) := by
  simp only [opN, rotS, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1; ring

theorem sum_nsqN_rotS {U : ι → ι → ℂ}
    (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) (v : (Fin (K + 1) → ι) → ℂ) :
    ∑ p, nsqN (rotS U v p) = ((K : ℝ) + 1) * nsqN v := by
  have key : ∀ t, ∑ p, ‖rotS U v p t‖ ^ 2 = ∑ i, ‖slice v i t‖ ^ 2 := by
    intro t
    have h1 := parseval hU (fun i => slice v i t) (fun i => slice v i t)
    simp only [Complex.mul_conj'] at h1
    exact_mod_cast h1
  rw [← nsqN_succ]
  simp only [nsqN, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i t => ‖slice v i t‖ ^ 2)]
  exact Finset.sum_congr rfl fun t _ => key t

/-- adjoint form of a `K`-body bound -/
theorem BdN.adj (h : CAR a) {C : ℝ} (hC : 0 ≤ C) (hb : BdN a K n C) (v : (Fin K → ι) → ℂ) {x : H}
    (hx : Sec a (n - K) x) : ‖(star (opN a v)) x‖ ^ 2 ≤ C * nsqN v * ‖x‖ ^ 2 := by
  set y := (star (opN a v)) x with hy
  have hs : Sec a n y := by
    have := hx.low (low_opN h v).star
    simpa using this
  have h1 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖opN a v y‖ := by
    have e1 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪x, opN a v y⟫ := by
      rw [← inner_self']
      conv_lhs => rw [hy]
      rw [inner_star_left]
    have e2 := norm_inner_le_norm (𝕜 := ℂ) x (opN a v y)
    rwa [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e2
  have h2 := hb v y hs
  have hv := nsqN_nonneg v
  by_cases h0 : ‖y‖ = 0
  · have : 0 ≤ C * nsqN v * ‖x‖ ^ 2 := by positivity
    rw [h0, zero_pow two_ne_zero]; exact this
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  have h3 : (‖y‖ ^ 2) ^ 2 ≤ ‖x‖ ^ 2 * (C * nsqN v * ‖y‖ ^ 2) := by
    calc (‖y‖ ^ 2) ^ 2 ≤ (‖x‖ * ‖opN a v y‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = ‖x‖ ^ 2 * ‖opN a v y‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (C * nsqN v * ‖x‖ ^ 2) * ‖y‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h4 hpos

theorem lift_star_gen (h : CAR a) {C : ℝ} (hC : 0 ≤ C) (hb : BdN a K n C) (hn : 0 ≤ n)
    (hpos : 0 < Fintype.card ι) (v : (Fin (K + 1) → ι) → ℂ) {x : H} (hx : Sec a (n - (K + 1)) x) :
    ‖(star (opN a v)) x‖ ^ 2
      ≤ C * (n * (Fintype.card ι - n + (K + 1)) / ((K + 1) * Fintype.card ι)) * nsqN v * ‖x‖ ^ 2 := by
  obtain ⟨U, hU, hU', hflat⟩ := exists_flat hpos a x
  set M : ℝ := (Fintype.card ι : ℝ) with hM
  set L : ℝ := (K : ℝ) + 1 with hL
  have hLpos : 0 < L := by positivity
  have hLC : ((L : ℝ) : ℂ) = (K : ℂ) + 1 := by rw [hL]; push_cast; rfl
  have hLC0 : ((L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast hpos
  have hcar := car_rot h hU'
  set a' := rotA U a with ha'
  let w := rotS U v
  let F : H := (star (opN a v)) x
  let u : ι → H := fun p => (star (opN a (w p))) ((star (a' p)) x)
  have hQ : opN a v = (((L : ℝ) : ℂ))⁻¹ • ∑ p, a' p * opN a (w p) := by
    rw [opN_succ, hLC, one_div]; congr 1
    simp only [w, opN_rotS, ha', rotA]
    exact (contract_mul hU a (fun i => opN a (slice v i))).symm
  have hF : ((L : ℝ) : ℂ) • F = ∑ p, u p := by
    simp only [F, u, hQ, star_smul, star_sum, star_mul, LinearMap.smul_apply, LinearMap.sum_apply,
      mul_apply_eq_comp, smul_smul]
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_inv_cancel₀ hLC0, one_smul]
  have hFsec : Sec a' n F := by
    have := hx.low (low_opN h v).star
    have e : n - (K + 1) - -((K + 1 : ℕ) : ℝ) = n := by push_cast; ring
    rw [e] at this
    exact num_rot' hU this
  have hx' : Sec a' (n - (K + 1)) x := num_rot' hU hx
  have hkill : ∀ p, (star (a' p)) (u p) = 0 := by
    intro p
    have e1 : opN a (w p) * a' p = ((-1 : ℂ) ^ K) • (a' p * opN a (w p)) := by
      have e0 : a' p * opN a (w p) = ((-1 : ℂ) ^ K) • (opN a (w p) * a' p) := by
        simp only [ha', rotA, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [a_opN h, smul_comm]
      rw [e0, smul_smul, ← mul_pow]; norm_num
    have e2 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) ((star (a' p)) x)) e1
    simp only [star_mul, star_smul, mul_apply_eq_comp, LinearMap.smul_apply] at e2
    have e3 : (star (a' p)) ((star (a' p)) x) = 0 := by
      have f1 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) x) (hcar.anti p p)
      simp only [star_add, star_mul, star_zero, LinearMap.add_apply, mul_apply_eq_comp,
        LinearMap.zero_apply] at f1
      have f2 : (2 : ℂ) • (star (a' p)) ((star (a' p)) x) = 0 := by rw [two_smul]; exact f1
      exact (smul_eq_zero.mp f2).resolve_left two_ne_zero
    rw [e3, map_zero, smul_zero] at e2
    exact e2
  have hproj : ∀ p, (star (a' p)) (a' p (u p)) = u p := by
    intro p
    have e1 := congrArg (fun Z : H →ₗ[ℂ] H => Z (u p)) (hcar.car p p)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hkill, map_zero, zero_add, ite_true,
      one_apply_eq_self] at e1
    exact e1
  have hnu : ∀ p, ‖a' p (u p)‖ ^ 2 = ‖u p‖ ^ 2 := by
    intro p
    have := norm_a_add hcar p (u p)
    rw [hkill, norm_zero] at this
    linarith
  have hinner : ∀ p, ⟪u p, F⟫ = ⟪a' p (u p), a' p F⟫ := by
    intro p
    conv_lhs => rw [← hproj p]
    rw [inner_star_left]
  have hT : ∀ p, ‖(star (a' p)) x‖ ^ 2 = (1 - (n - L) / M) * ‖x‖ ^ 2 := by
    intro p
    have e1 := norm_a_add hcar p x
    have e2 := hflat p
    rw [hx.sum_norm] at e2
    have : ‖(star (a' p)) x‖ ^ 2 = ‖x‖ ^ 2 - (n - L) * ‖x‖ ^ 2 / M := by rw [hL, ← e2]; linarith
    rw [this]; ring
  have hstar : ∀ p, Sec a (n - K) ((star (a' p)) x) := by
    intro p
    have := hx'.low (low_a hcar p).star
    have e : n - ((K : ℝ) + 1) - -1 = n - K := by ring
    rw [e] at this
    unfold Sec at *; rwa [num_rot hU] at this
  have hu : ∑ p, ‖u p‖ ^ 2 ≤ C * (L * nsqN v) * ((1 - (n - L) / M) * ‖x‖ ^ 2) := by
    calc ∑ p, ‖u p‖ ^ 2 ≤ ∑ p, C * nsqN (w p) * ((1 - (n - L) / M) * ‖x‖ ^ 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← hT p]
          exact hb.adj h hC (w p) (hstar p)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, sum_nsqN_rotS hU]
  have h4 : L * ‖F‖ ^ 2 ≤ ∑ p, ‖a' p (u p)‖ * ‖a' p F‖ := by
    have e1 : ((L * ‖F‖ ^ 2 : ℝ) : ℂ) = ∑ p, ⟪a' p (u p), a' p F⟫ := by
      simp only [← hinner]
      rw [← sum_inner, ← hF, inner_smul_left, inner_self', Complex.conj_ofReal]
      push_cast; rfl
    have e2 := norm_sum_le Finset.univ fun p => ⟪a' p (u p), a' p F⟫
    rw [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e2
    exact e2.trans (Finset.sum_le_sum fun p _ => norm_inner_le_norm _ _)
  have h5 : (L * ‖F‖ ^ 2) ^ 2 ≤ (∑ p, ‖u p‖ ^ 2) * (n * ‖F‖ ^ 2) := by
    calc (L * ‖F‖ ^ 2) ^ 2 ≤ (∑ p, ‖a' p (u p)‖ * ‖a' p F‖) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ ≤ (∑ p, ‖a' p (u p)‖ ^ 2) * ∑ p, ‖a' p F‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by rw [hFsec.sum_norm]; simp only [hnu]
  have hq : 0 ≤ nsqN v := nsqN_nonneg v
  have e2 : C * (n * (M - n + L) / (L * M)) * nsqN v * ‖x‖ ^ 2
      = n / L ^ 2 * (C * (L * nsqN v) * ((1 - (n - L) / M) * ‖x‖ ^ 2)) := by field_simp; ring
  change ‖F‖ ^ 2 ≤ _
  rw [e2]
  by_cases h0 : ‖F‖ = 0
  · have e1 : 0 ≤ C * (L * nsqN v) * ((1 - (n - L) / M) * ‖x‖ ^ 2) := le_trans (by positivity) hu
    rw [h0, zero_pow two_ne_zero]; positivity
  have hFpos : 0 < ‖F‖ ^ 2 := by positivity
  set Z := C * (L * nsqN v) * ((1 - (n - L) / M) * ‖x‖ ^ 2) with hZ
  have h6 : (L * ‖F‖ ^ 2) ^ 2 ≤ Z * (n * ‖F‖ ^ 2) := h5.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have h7 : (L ^ 2 * ‖F‖ ^ 2) * ‖F‖ ^ 2 ≤ (n * Z) * ‖F‖ ^ 2 := by nlinarith
  have h8 : L ^ 2 * ‖F‖ ^ 2 ≤ n * Z := le_of_mul_le_mul_right h7 hFpos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Consecutive degrees.** A `K`-body bound `C` on the `n`-particle sector gives the
`(K+1)`-body bound `C n (M - n + K + 1) / ((K + 1) M)`. -/
theorem lift_gen (h : CAR a) {C : ℝ} (hC : 0 ≤ C) (hb : BdN a K n C) (hn : 0 ≤ n)
    (hpos : 0 < Fintype.card ι) (hnM : n ≤ Fintype.card ι + (K + 1)) :
    BdN a (K + 1) n (C * (n * (Fintype.card ι - n + (K + 1)) / ((K + 1) * Fintype.card ι))) := by
  intro v Ψ hΨ
  set Q := C * (n * (Fintype.card ι - n + (K + 1)) / ((K + 1) * Fintype.card ι)) * nsqN v with hQ
  have hMpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
  have hQ0 : 0 ≤ Q := by
    have hq := nsqN_nonneg v
    have : 0 ≤ (Fintype.card ι : ℝ) - n + (K + 1) := by linarith
    positivity
  set y := opN a v Ψ with hy
  have hs : Sec a (n - (K + 1)) y := by
    have := hΨ.low (low_opN h v)
    push_cast at this; exact this
  have h1 := lift_star_gen h hC hb hn hpos v hs
  have h2 : ‖y‖ ^ 2 ≤ ‖(star (opN a v)) y‖ * ‖Ψ‖ := by
    have e1 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪(star (opN a v)) y, Ψ⟫ := by rw [inner_star_left, ← hy, inner_self']
    have e2 := norm_inner_le_norm (𝕜 := ℂ) ((star (opN a v)) y) Ψ
    rwa [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e2
  by_cases h0 : ‖y‖ = 0
  · rw [h0, zero_pow two_ne_zero]; positivity
  have hpos' : 0 < ‖y‖ ^ 2 := by positivity
  have h3 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (Q * ‖Ψ‖ ^ 2) * ‖y‖ ^ 2 := by
    calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖(star (opN a v)) y‖ * ‖Ψ‖) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = ‖(star (opN a v)) y‖ ^ 2 * ‖Ψ‖ ^ 2 := by ring
      _ ≤ (Q * ‖y‖ ^ 2) * ‖Ψ‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hpos'

/-! ### degrees one, two, three and four -/

theorem bdN_one (h : CAR a) : BdN a 1 n 1 := by
  intro v Ψ _
  have e1 : opN a v Ψ = ∑ i, v (Fin.cons i default) • a i Ψ := by
    simp [opN, sum_cons, mon_cons, mon_zero, LinearMap.sum_apply]
  have e2 : nsqN v = ∑ i, ‖v (Fin.cons i default)‖ ^ 2 := by
    simp [nsqN, sum_cons]
  rw [e1, e2, one_mul]
  exact norm_lin_le h _ _

/-- three-index tensor of a coefficient array -/
def arr3 (v : (Fin 3 → ι) → ℂ) (i j k : ι) : ℂ := v (Fin.cons i (Fin.cons j (Fin.cons k default)))

theorem opN_three (v : (Fin 3 → ι) → ℂ) : opN a v = opT (arr3 v) a := by
  ext x
  rw [opT_apply]
  have : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  simp [opN, sum_cons, mon_cons, mon_zero, LinearMap.sum_apply, arr3, this]

theorem nsqN_three (v : (Fin 3 → ι) → ℂ) : nsqN v = nsqR (arr3 v) := by
  have : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  simp [nsqN, nsqR, sum_cons, arr3, this]

theorem arr3_asymm (v : (Fin 3 → ι) → ℂ) : Asym (arr3 (asymm v)) where
  h12 i j k := by
    have h := asymm_perm v (Fin.cons j (Fin.cons i (Fin.cons k default))) (Equiv.swap (0 : Fin 3) 1)
    have e : (Fin.cons j (Fin.cons i (Fin.cons k default)) : Fin 3 → ι) ∘ (Equiv.swap (0 : Fin 3) 1)
        = Fin.cons i (Fin.cons j (Fin.cons k default)) := by
      funext t; fin_cases t <;> rfl
    rw [e, Equiv.Perm.sign_swap (by decide)] at h
    simp only [arr3]; rw [h]; simp
  h23 i j k := by
    have h := asymm_perm v (Fin.cons i (Fin.cons k (Fin.cons j default))) (Equiv.swap (1 : Fin 3) 2)
    have e : (Fin.cons i (Fin.cons k (Fin.cons j default)) : Fin 3 → ι) ∘ (Equiv.swap (1 : Fin 3) 2)
        = Fin.cons i (Fin.cons j (Fin.cons k default)) := by
      funext t; fin_cases t <;> rfl
    rw [e, Equiv.Perm.sign_swap (by decide)] at h
    simp only [arr3]; rw [h]; simp

theorem bdN_three (h : CAR a) {C : ℝ} (hC : 0 ≤ C) (hb : Bd a n C) : BdN a 3 n C := by
  intro v Ψ hΨ
  rw [← opN_asymm h v, opN_three]
  refine (hb _ (arr3_asymm v) Ψ hΨ).trans ?_
  rw [← nsqN_three]
  have := nsqN_asymm v
  gcongr

/-- Yang's value for `K = 2k`, `N = 2n`, `M = 2m` -/
noncomputable def yangE (k n m : ℕ) : ℝ := (n.choose k : ℝ) * ((m - n + k).choose k : ℝ) / (m.choose k : ℝ)

/-- Yang's value for `K = 2k + 1`, `N = 2n`, `M = 2m` -/
noncomputable def yangO (k n m : ℕ) : ℝ :=
  ((n - 1).choose k : ℝ) * ((m - n + k).choose k : ℝ) / ((m - 1).choose k : ℝ)

theorem yangE_nonneg (k n m : ℕ) : 0 ≤ yangE k n m := by unfold yangE; positivity
theorem yangO_nonneg (k n m : ℕ) : 0 ≤ yangO k n m := by unfold yangO; positivity

theorem yang_step {k n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hkm : k + 1 ≤ m) :
    yangE (k + 1) n m = yangO k n m * ((2 * n : ℝ) * (2 * m - 2 * n + (((2 * k + 1 : ℕ) : ℝ) + 1))
      / ((((2 * k + 1 : ℕ) : ℝ) + 1) * (2 * m))) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  have e1 : ((n + 1).choose (k + 1) : ℝ) * (k + 1) = (n + 1) * (n.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  have e2 : ((d + k + 1).choose (k + 1) : ℝ) * (k + 1) = (d + k + 1) * ((d + k).choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (d + k) k).symm
  have e3 : ((n + d + 1).choose (k + 1) : ℝ) * (k + 1) = (n + d + 1) * ((n + d).choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (n + d) k).symm
  have p0 : 0 < ((n + d).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have p1 : 0 < ((n + d + 1).choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hk : (0 : ℝ) < k + 1 := by positivity
  unfold yangE yangO
  rw [show n + d + 1 - (n + 1) + (k + 1) = d + k + 1 by omega, show n + d + 1 - (n + 1) + k = d + k by omega,
    show n + 1 - 1 = n by omega, show n + d + 1 - 1 = n + d by omega]
  have f1 : ((n + 1).choose (k + 1) : ℝ) = (n + 1) * (n.choose k : ℝ) / (k + 1) := by
    rw [eq_div_iff hk.ne', e1]
  have f2 : ((d + k + 1).choose (k + 1) : ℝ) = (d + k + 1) * ((d + k).choose k : ℝ) / (k + 1) := by
    rw [eq_div_iff hk.ne', e2]
  have f3 : ((n + d + 1).choose (k + 1) : ℝ) = (n + d + 1) * ((n + d).choose k : ℝ) / (k + 1) := by
    rw [eq_div_iff hk.ne', e3]
  rw [f1, f2, f3]
  push_cast
  have : (0 : ℝ) < n + d + 1 := by positivity
  field_simp
  ring

/-- **Every even degree follows from the preceding odd degree.** -/
theorem even_of_odd (h : CAR a) {k n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hkm : k + 1 ≤ m) (hb : BdN a (2 * k + 1) (2 * n) (yangO k n m)) :
    BdN a (2 * k + 2) (2 * n) (yangE (k + 1) n m) := by
  have hcardR : (Fintype.card ι : ℝ) = 2 * m := by rw [hcard]; push_cast; ring
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have := lift_gen h (yangO_nonneg k n m) hb (by positivity) (by omega)
    (by rw [hcardR]; push_cast; linarith)
  rw [hcardR, ← yang_step hn hnm hkm] at this
  exact this

theorem yangO_one {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) : yangO 1 n m = Y3 n m := by
  unfold yangO Y3
  rw [Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right, Nat.cast_sub hn,
    Nat.cast_sub (hn.trans hnm)]
  push_cast [Nat.cast_sub hnm]; ring

variable {Ω : H}

theorem yang_bd_two (h : CAR a) {n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hn : 1 ≤ n) (hnm : n ≤ m) :
    BdN a 2 (2 * n) (yangE 1 n m) := by
  refine even_of_odd (k := 0) h hcard hn hnm (by omega) ?_
  have : yangO 0 n m = 1 := by simp [yangO]
  rw [this]; exact bdN_one h

theorem yang_bd_three (h : CAR a) (v : Vac a Ω) {n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hn : 1 ≤ n)
    (hnm : n ≤ m) : BdN a 3 (2 * n) (yangO 1 n m) := by
  refine bdN_three h (yangO_nonneg _ _ _) ?_
  rcases Nat.eq_or_lt_of_le hn with h1 | h2
  · -- two particles: nothing to annihilate
    subst h1
    intro c hc Ψ hΨ
    have h0 : opT c a Ψ = 0 := (hΨ.low (low_opT h)).eq_zero (by norm_num)
    rw [h0, norm_zero, zero_pow two_ne_zero]
    have := yangO_nonneg 1 1 m
    have := nsqR_nonneg c
    positivity
  · rw [yangO_one hn hnm]
    exact bd_main hcard n h2 hnm a Ω h v

theorem yang_bd_four (h : CAR a) (v : Vac a Ω) {n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hn : 1 ≤ n)
    (hnm : n ≤ m) (hm : 2 ≤ m) : BdN a 4 (2 * n) (yangE 2 n m) :=
  even_of_odd (k := 1) h hcard hn hnm (by omega) (yang_bd_three h v hcard hn hnm)

end YangRDM
