import YangRDM.Induct

/-!
# From three-forms to four-forms

If `‖T_c Ψ‖² ≤ C ‖c‖² ‖Ψ‖²` holds for all three-forms on the `n`-particle sector, then
`‖T_φ Ψ‖² ≤ C n (M - n + 4) / (4 M) ‖φ‖² ‖Ψ‖²` holds for all four-forms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {n : ℝ}

/-! ### orthonormal bases in which a state has constant occupations -/

theorem exists_diag_herm (G : ι → ι → ℂ) (hG : ∀ i j, (starRingEnd ℂ) (G i j) = G j i) :
    ∃ U : ι → ι → ℂ, (∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) ∧
      (∀ p q, ∑ i, U p i * (starRingEnd ℂ) (U q i) = if p = q then 1 else 0) ∧
      ∀ p q, p ≠ q → ∑ i, ∑ j, (starRingEnd ℂ) (U p i) * U q j * G i j = 0 := by
  let G' : Matrix ι ι ℂ := Matrix.of fun i j => G i j
  have hG' : G'.IsHermitian := by
    ext i j
    simp [G', Matrix.conjTranspose_apply, hG]
  let V : Matrix ι ι ℂ := (hG'.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV1 : star V * V = 1 := (Matrix.mem_unitaryGroup_iff'.mp hG'.eigenvectorUnitary.2)
  have hV2 : V * star V = 1 := (Matrix.mem_unitaryGroup_iff.mp hG'.eigenvectorUnitary.2)
  have hD : star V * G' * V = Matrix.diagonal (fun i => ((hG'.eigenvalues i : ℝ) : ℂ)) := by
    have h1 := hG'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    have h2 : G' = V * Matrix.diagonal (fun i => ((hG'.eigenvalues i : ℝ) : ℂ)) * star V := h1
    calc star V * G' * V = star V * (V * Matrix.diagonal (fun i => ((hG'.eigenvalues i : ℝ) : ℂ)) * star V) * V := by
          rw [← h2]
      _ = (star V * V) * Matrix.diagonal (fun i => ((hG'.eigenvalues i : ℝ) : ℂ)) * (star V * V) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun p i => V i p, ?_, ?_, ?_⟩
  · intro i j
    have := congrFun (congrFun hV2 j) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
    simp only [eq_comm (a := i)]
    rw [← this]
    exact Finset.sum_congr rfl fun p _ => by rw [mul_comm]; rfl
  · intro p q
    have := congrFun (congrFun hV1 q) p
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
    simp only [eq_comm (a := p)]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl
  · intro p q hpq
    have := congrFun (congrFun hD p) q
    rw [Matrix.diagonal_apply_ne _ hpq, Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul] at this
    rw [Finset.sum_comm] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [G', Matrix.of_apply, Complex.star_def]
    ring

/-- a unitary matrix all of whose entries have the same modulus -/
theorem exists_flat_unitary (hpos : 0 < Fintype.card ι) :
    ∃ W : ι → ι → ℂ, (∀ i j, ∑ p, (starRingEnd ℂ) (W p i) * W p j = if i = j then 1 else 0) ∧
      (∀ p q, ∑ i, W p i * (starRingEnd ℂ) (W q i) = if p = q then 1 else 0) ∧
      ∀ p q, ‖W p q‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  set M := Fintype.card ι with hM
  have : NeZero M := ⟨hpos.ne'⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hpos
  have e : ι ≃ ZMod M := Fintype.equivOfCardEq (by rw [ZMod.card])
  let ψ := ZMod.stdAddChar (N := M)
  let s : ℂ := (((√(M : ℝ))⁻¹ : ℝ) : ℂ)
  have hsn : ‖s‖ ^ 2 = 1 / (M : ℝ) := by
    simp only [s, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow]
    rw [Real.sq_sqrt hMR.le, one_div]
  have hss : (starRingEnd ℂ) s * s = 1 / (M : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, hsn]; push_cast; rfl
  have orth : ∀ b : ZMod M, ∑ p : ι, ψ (e p * b) = if b = 0 then (M : ℂ) else 0 := by
    intro b
    have h1 := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar M)
    rw [ZMod.card, Nat.cast_ite, Nat.cast_zero] at h1
    rw [← h1]
    exact Fintype.sum_equiv e _ _ fun p => rfl
  have conjψ : ∀ x, (starRingEnd ℂ) (ψ x) = ψ (-x) := fun x => (AddChar.map_neg_eq_conj ψ x).symm
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨fun p q => s * ψ (e p * e q), ?_, ?_, ?_⟩
  · intro i j
    have : ∀ p, (starRingEnd ℂ) (s * ψ (e p * e i)) * (s * ψ (e p * e j))
        = 1 / (M : ℂ) * ψ (e p * (e j - e i)) := by
      intro p
      rw [map_mul (starRingEnd ℂ), conjψ, ← hss, mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]; ring
    simp only [this, ← Finset.mul_sum, orth, sub_eq_zero, e.injective.eq_iff, eq_comm (a := j)]
    split_ifs <;> simp [hMC]
  · intro p q
    have : ∀ i, (s * ψ (e p * e i)) * (starRingEnd ℂ) (s * ψ (e q * e i))
        = 1 / (M : ℂ) * ψ (e i * (e p - e q)) := by
      intro i
      rw [map_mul (starRingEnd ℂ), conjψ, ← hss, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm (e i) (e p),
        mul_comm (e i) (e q)]; ring
    simp only [this, ← Finset.mul_sum, orth, sub_eq_zero, e.injective.eq_iff]
    split_ifs <;> simp [hMC]
  · intro p q
    rw [norm_mul, mul_pow, hsn, AddChar.norm_apply, one_pow, mul_one]

theorem rotA_rotA (W V : ι → ι → ℂ) (a : ι → (H →ₗ[ℂ] H)) :
    rotA W (rotA V a) = rotA (fun p i => ∑ q, W p q * V q i) a := by
  funext p
  simp only [rotA, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem inner_rotA (U : ι → ι → ℂ) (a : ι → (H →ₗ[ℂ] H)) (x : H) (p q : ι) :
    ⟪rotA U a p x, rotA U a q x⟫ = ∑ i, ∑ j, (starRingEnd ℂ) (U p i) * U q j * ⟪a i x, a j x⟫ := by
  simp only [rotA, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right]; ring

/-- There is an orthonormal basis of orbitals in which all occupations of `x` agree. -/
theorem exists_flat (hpos : 0 < Fintype.card ι) (a : ι → (H →ₗ[ℂ] H)) (x : H) :
    ∃ U : ι → ι → ℂ, (∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) ∧
      (∀ p q, ∑ i, U p i * (starRingEnd ℂ) (U q i) = if p = q then 1 else 0) ∧
      ∀ p, ‖rotA U a p x‖ ^ 2 = (∑ i, ‖a i x‖ ^ 2) / (Fintype.card ι : ℝ) := by
  obtain ⟨V, hV, hV', hd⟩ := exists_diag_herm (fun i j => ⟪a i x, a j x⟫) (fun i j => inner_conj_symm _ _)
  obtain ⟨W, hW, hW', hflat⟩ := exists_flat_unitary (ι := ι) hpos
  refine ⟨fun p i => ∑ q, W p q * V q i, ?_, ?_, ?_⟩
  · intro i j
    have := contract_smul (M := ℂ) hW (fun q => (starRingEnd ℂ) (V q i)) (fun q => V q j)
    simp only [smul_eq_mul, hV] at this
    rw [← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]; simp only [map_mul]
  · intro p q
    have := parseval (U := fun i q => (starRingEnd ℂ) (V q i)) (fun q q' => by
      have := hV' q q'
      simpa [Complex.conj_conj] using this) (fun q => W p q) (fun q' => W q q')
    simp only [Complex.conj_conj] at this
    rw [← hW' p q, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · congr 1
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · intro p
    rw [← rotA_rotA]
    have h1 := inner_rotA W (rotA V a) x p p
    have h2 : ∀ i, ∑ j, (starRingEnd ℂ) (W p i) * W p j * ⟪rotA V a i x, rotA V a j x⟫
        = ((1 / (Fintype.card ι : ℝ) * ‖rotA V a i x‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [inner_self', Complex.conj_mul', ← Complex.ofReal_pow, hflat]; push_cast; rfl
      · intro j _ hj
        rw [inner_rotA V a x i j, hd i j (Ne.symm hj), mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [h2] at h1
    rw [inner_self', ← Complex.ofReal_sum] at h1
    have h3 : ‖rotA W (rotA V a) p x‖ ^ 2 = ∑ i, 1 / (Fintype.card ι : ℝ) * ‖rotA V a i x‖ ^ 2 := by
      exact_mod_cast h1
    have h4 : ∑ i, ‖rotA V a i x‖ ^ 2 = ∑ i, ‖a i x‖ ^ 2 := by
      have e1 := sum_norm_a (a := rotA V a) x
      rw [num_rot hV, ← sum_norm_a] at e1
      exact_mod_cast e1
    rw [h3, ← Finset.mul_sum, h4]; ring

/-! ### four-forms -/

/-- Totally antisymmetric four-index tensors. -/
structure Asym4 (φ : ι → ι → ι → ι → ℂ) : Prop where
  h12 : ∀ i j k l, φ i j k l = - φ j i k l
  h23 : ∀ i j k l, φ i j k l = - φ i k j l
  h34 : ∀ i j k l, φ i j k l = - φ i j l k

theorem Asym4.slice {φ : ι → ι → ι → ι → ℂ} (hφ : Asym4 φ) (i : ι) : Asym (φ i) :=
  ⟨fun j k l => hφ.h23 i j k l, fun j k l => hφ.h34 i j k l⟩

/-- the annihilator of a four-form, `(1/24) ∑ φ i j k l a_i a_j a_k a_l` -/
noncomputable def opQ (φ : ι → ι → ι → ι → ℂ) (a : ι → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H :=
  (1 / 4 : ℂ) • ∑ i, a i * opT (φ i) a

/-- squared norm of a four-form -/
noncomputable def nsqQ (φ : ι → ι → ι → ι → ℂ) : ℝ := (1 / 24) * ∑ i, ∑ j, ∑ k, ∑ l, ‖φ i j k l‖ ^ 2

theorem nsqQ_eq (φ : ι → ι → ι → ι → ℂ) : ∑ i, nsqR (φ i) = 4 * nsqQ φ := by
  simp only [nsqR, nsqQ, ← Finset.mul_sum]; ring

/-- rotate the first index of a four-form -/
noncomputable def rot1 (U : ι → ι → ℂ) (φ : ι → ι → ι → ι → ℂ) (p j k l : ι) : ℂ :=
  ∑ i, (starRingEnd ℂ) (U p i) * φ i j k l

theorem opT_rot1 (U : ι → ι → ℂ) (φ : ι → ι → ι → ι → ℂ) (p : ι) :
    opT (rot1 U φ p) a = ∑ i, (starRingEnd ℂ) (U p i) • opT (φ i) a := by
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, opT_apply, Finset.smul_sum, smul_smul, rot1,
    Finset.sum_smul]
  calc ∑ j, ∑ k, ∑ l, ∑ i, (1 / 6 * ((starRingEnd ℂ) (U p i) * φ i j k l)) • a j (a k (a l x))
      = ∑ j, ∑ k, ∑ i, ∑ l, (1 / 6 * ((starRingEnd ℂ) (U p i) * φ i j k l)) • a j (a k (a l x)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ l, (1 / 6 * ((starRingEnd ℂ) (U p i) * φ i j k l)) • a j (a k (a l x)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (1 / 6 * ((starRingEnd ℂ) (U p i) * φ i j k l)) • a j (a k (a l x)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => ?_
        congr 1; ring

theorem asym_rot1 {φ : ι → ι → ι → ι → ℂ} (hφ : Asym4 φ) (U : ι → ι → ℂ) (p : ι) : Asym (rot1 U φ p) where
  h12 j k l := by
    simp only [rot1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ.h23 i j k l]; ring
  h23 j k l := by
    simp only [rot1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ.h34 i j k l]; ring

theorem sum_nsqR_rot1 {U : ι → ι → ℂ}
    (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) (φ : ι → ι → ι → ι → ℂ) :
    ∑ p, nsqR (rot1 U φ p) = 4 * nsqQ φ := by
  have key : ∀ j k l, ∑ p, ‖rot1 U φ p j k l‖ ^ 2 = ∑ i, ‖φ i j k l‖ ^ 2 := by
    intro j k l
    have h1 := parseval hU (fun i => φ i j k l) (fun i => φ i j k l)
    simp only [Complex.mul_conj'] at h1
    exact_mod_cast h1
  rw [← nsqQ_eq]
  simp only [nsqR, ← Finset.mul_sum]
  congr 1
  have swap : ∀ f : ι → ι → ι → ι → ℝ, ∑ p, ∑ j, ∑ k, ∑ l, f p j k l = ∑ j, ∑ k, ∑ l, ∑ p, f p j k l := by
    intro f
    calc ∑ p, ∑ j, ∑ k, ∑ l, f p j k l = ∑ j, ∑ p, ∑ k, ∑ l, f p j k l := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ p, ∑ l, f p j k l := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [swap (fun p j k l => ‖rot1 U φ p j k l‖ ^ 2), swap (fun i j k l => ‖φ i j k l‖ ^ 2)]
  simp only [key]

/-- adjoint form of the three-body bound -/
theorem Bd.adj (h : CAR a) {C : ℝ} (hC : 0 ≤ C) (hb : Bd a n C) {c : ι → ι → ι → ℂ} (hc : Asym c) {x : H}
    (hx : Sec a (n - 3) x) : ‖(star (opT c a)) x‖ ^ 2 ≤ C * nsqR c * ‖x‖ ^ 2 := by
  set y := (star (opT c a)) x with hy
  have hs : Sec a n y := by
    have := hx.low (low_opT (c := c) h).star
    simpa using this
  have h1 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖opT c a y‖ := by
    have e1 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪x, opT c a y⟫ := by
      rw [← inner_self']
      conv_lhs => rw [hy]
      rw [inner_star_left]
    have e2 := norm_inner_le_norm (𝕜 := ℂ) x (opT c a y)
    rwa [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e2
  have h2 := hb c hc y hs
  by_cases h0 : ‖y‖ = 0
  · have : 0 ≤ C * nsqR c * ‖x‖ ^ 2 := by have := nsqR_nonneg c; positivity
    rw [h0, zero_pow two_ne_zero]; exact this
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  have h3 : (‖y‖ ^ 2) ^ 2 ≤ ‖x‖ ^ 2 * (C * nsqR c * ‖y‖ ^ 2) := by
    calc (‖y‖ ^ 2) ^ 2 ≤ (‖x‖ * ‖opT c a y‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = ‖x‖ ^ 2 * ‖opT c a y‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (C * nsqR c * ‖x‖ ^ 2) * ‖y‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h4 hpos

theorem low_opQ (h : CAR a) (φ : ι → ι → ι → ι → ℂ) : Low a (opQ φ a) 4 := by
  have := (Low.sum (a := a) univ fun i _ => (low_a h i).mul (low_opT (c := φ i) h)).smul (1 / 4 : ℂ)
  norm_num at this
  simpa [opQ] using this

/-- the consecutive-degree inequality, for the creator of a four-form -/
theorem lift_star (h : CAR a) {C : ℝ} (hC : 0 ≤ C) (hb : Bd a n C) (hn : 0 ≤ n)
    (hpos : 0 < Fintype.card ι) {φ : ι → ι → ι → ι → ℂ} (hφ : Asym4 φ) {x : H} (hx : Sec a (n - 4) x) :
    ‖(star (opQ φ a)) x‖ ^ 2
      ≤ C * (n * (Fintype.card ι - n + 4) / (4 * Fintype.card ι)) * nsqQ φ * ‖x‖ ^ 2 := by
  obtain ⟨U, hU, hU', hflat⟩ := exists_flat hpos a x
  set M : ℝ := (Fintype.card ι : ℝ) with hM
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast hpos
  have hcar := car_rot h hU'
  set a' := rotA U a with ha'
  let ψ := rot1 U φ
  let F : H := (star (opQ φ a)) x
  let u : ι → H := fun p => (star (opT (ψ p) a)) ((star (a' p)) x)
  have hQ : opQ φ a = (1 / 4 : ℂ) • ∑ p, a' p * opT (ψ p) a := by
    rw [opQ]; congr 1
    simp only [ψ, opT_rot1, ha', rotA]
    exact (contract_mul hU a (fun i => opT (φ i) a)).symm
  have hF : (4 : ℂ) • F = ∑ p, u p := by
    simp only [F, u, hQ, star_smul, star_sum, star_mul, LinearMap.smul_apply, LinearMap.sum_apply,
      mul_apply_eq_comp, smul_smul]
    norm_num
  have hFsec : Sec a' n F := by
    have := hx.low (low_opQ h φ).star
    have e : n - 4 - -4 = n := by ring
    rw [e] at this
    exact num_rot' hU this
  have hx' : Sec a' (n - 4) x := num_rot' hU hx
  -- the rotated creator kills `u p`
  have hkill : ∀ p, (star (a' p)) (u p) = 0 := by
    intro p
    have e1 : a' p * opT (ψ p) a = - (opT (ψ p) a * a' p) := by
      simp only [ha', rotA, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        ← Finset.sum_neg_distrib, ← smul_neg]
      exact Finset.sum_congr rfl fun i _ => by rw [a_opT h]
    have e2 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) ((star (a' p)) x)) e1
    simp only [star_mul, star_neg, mul_apply_eq_comp, LinearMap.neg_apply] at e2
    have e3 : (star (a' p)) ((star (a' p)) x) = 0 := by
      have f1 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) x) (hcar.anti p p)
      simp only [star_add, star_mul, star_zero, LinearMap.add_apply, mul_apply_eq_comp,
        LinearMap.zero_apply] at f1
      have f2 : (2 : ℂ) • (star (a' p)) ((star (a' p)) x) = 0 := by rw [two_smul]; exact f1
      exact (smul_eq_zero.mp f2).resolve_left two_ne_zero
    rw [e3, map_zero] at e2
    exact neg_eq_zero.mp e2.symm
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
  -- sizes
  have hT : ∀ p, ‖(star (a' p)) x‖ ^ 2 = (1 - (n - 4) / M) * ‖x‖ ^ 2 := by
    intro p
    have e1 := norm_a_add hcar p x
    have e2 := hflat p
    rw [hx.sum_norm] at e2
    have : ‖(star (a' p)) x‖ ^ 2 = ‖x‖ ^ 2 - (n - 4) * ‖x‖ ^ 2 / M := by rw [← e2]; linarith
    rw [this]; ring
  have hstar : ∀ p, Sec a (n - 3) ((star (a' p)) x) := by
    intro p
    have := hx'.low (low_a hcar p).star
    have e : n - 4 - -1 = n - 3 := by ring
    rw [e] at this
    unfold Sec at *; rwa [num_rot hU] at this
  have hu : ∑ p, ‖u p‖ ^ 2 ≤ C * (4 * nsqQ φ) * ((1 - (n - 4) / M) * ‖x‖ ^ 2) := by
    calc ∑ p, ‖u p‖ ^ 2 ≤ ∑ p, C * nsqR (ψ p) * ((1 - (n - 4) / M) * ‖x‖ ^ 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← hT p]
          exact hb.adj h hC (asym_rot1 hφ U p) (hstar p)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, sum_nsqR_rot1 hU]
  -- Cauchy-Schwarz
  have h4 : 4 * ‖F‖ ^ 2 ≤ ∑ p, ‖a' p (u p)‖ * ‖a' p F‖ := by
    have e1 : ((4 * ‖F‖ ^ 2 : ℝ) : ℂ) = ∑ p, ⟪a' p (u p), a' p F⟫ := by
      simp only [← hinner]
      rw [← sum_inner, ← hF, inner_smul_left, inner_self', map_ofNat (starRingEnd ℂ) 4]
      push_cast; rfl
    have e2 := norm_sum_le Finset.univ fun p => ⟪a' p (u p), a' p F⟫
    rw [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e2
    exact e2.trans (Finset.sum_le_sum fun p _ => norm_inner_le_norm _ _)
  have h5 : (4 * ‖F‖ ^ 2) ^ 2 ≤ (∑ p, ‖u p‖ ^ 2) * (n * ‖F‖ ^ 2) := by
    calc (4 * ‖F‖ ^ 2) ^ 2 ≤ (∑ p, ‖a' p (u p)‖ * ‖a' p F‖) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ ≤ (∑ p, ‖a' p (u p)‖ ^ 2) * ∑ p, ‖a' p F‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by rw [hFsec.sum_norm]; simp only [hnu]
  have hq : 0 ≤ nsqQ φ := by unfold nsqQ; positivity
  change ‖F‖ ^ 2 ≤ _
  by_cases h0 : ‖F‖ = 0
  · -- the right-hand side is nonnegative
    have e1 : 0 ≤ C * (4 * nsqQ φ) * ((1 - (n - 4) / M) * ‖x‖ ^ 2) :=
      le_trans (by positivity) hu
    have e2 : C * (n * (M - n + 4) / (4 * M)) * nsqQ φ * ‖x‖ ^ 2
        = n / 16 * (C * (4 * nsqQ φ) * ((1 - (n - 4) / M) * ‖x‖ ^ 2)) := by field_simp; ring
    rw [h0, e2, zero_pow two_ne_zero]; positivity
  have hFpos : 0 < ‖F‖ ^ 2 := by positivity
  have h6 : (4 * ‖F‖ ^ 2) ^ 2 ≤ (C * (4 * nsqQ φ) * ((1 - (n - 4) / M) * ‖x‖ ^ 2)) * (n * ‖F‖ ^ 2) :=
    h5.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have h7 : ‖F‖ ^ 2 * ‖F‖ ^ 2 ≤ (C * (n * (M - n + 4) / (4 * M)) * nsqQ φ * ‖x‖ ^ 2) * ‖F‖ ^ 2 := by
    have e2 : C * (n * (M - n + 4) / (4 * M)) * nsqQ φ * ‖x‖ ^ 2
        = n / 16 * (C * (4 * nsqQ φ) * ((1 - (n - 4) / M) * ‖x‖ ^ 2)) := by field_simp; ring
    rw [e2]; nlinarith
  exact le_of_mul_le_mul_right h7 hFpos

/-- the consecutive-degree inequality, for the annihilator of a four-form -/
theorem lift (h : CAR a) {C : ℝ} (hC : 0 ≤ C) (hb : Bd a n C) (hn : 0 ≤ n)
    (hpos : 0 < Fintype.card ι) (hnM : n ≤ Fintype.card ι + 4) {φ : ι → ι → ι → ι → ℂ} (hφ : Asym4 φ)
    {Ψ : H} (hΨ : Sec a n Ψ) :
    ‖opQ φ a Ψ‖ ^ 2 ≤ C * (n * (Fintype.card ι - n + 4) / (4 * Fintype.card ι)) * nsqQ φ * ‖Ψ‖ ^ 2 := by
  set K := C * (n * (Fintype.card ι - n + 4) / (4 * Fintype.card ι)) * nsqQ φ with hK
  have hMpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
  have hK0 : 0 ≤ K := by
    have hq : 0 ≤ nsqQ φ := by unfold nsqQ; positivity
    have : 0 ≤ (Fintype.card ι : ℝ) - n + 4 := by linarith
    positivity
  set y := opQ φ a Ψ with hy
  have hs : Sec a (n - 4) y := hΨ.low (low_opQ h φ)
  have h1 := lift_star h hC hb hn hpos hφ hs
  have h2 : ‖y‖ ^ 2 ≤ ‖(star (opQ φ a)) y‖ * ‖Ψ‖ := by
    have e1 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪(star (opQ φ a)) y, Ψ⟫ := by rw [inner_star_left, ← hy, inner_self']
    have e2 := norm_inner_le_norm (𝕜 := ℂ) ((star (opQ φ a)) y) Ψ
    rwa [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e2
  by_cases h0 : ‖y‖ = 0
  · rw [h0, zero_pow two_ne_zero]; positivity
  have hpos' : 0 < ‖y‖ ^ 2 := by positivity
  have h3 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (K * ‖Ψ‖ ^ 2) * ‖y‖ ^ 2 := by
    calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖(star (opQ φ a)) y‖ * ‖Ψ‖) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = ‖(star (opQ φ a)) y‖ ^ 2 * ‖Ψ‖ ^ 2 := by ring
      _ ≤ (K * ‖y‖ ^ 2) * ‖Ψ‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hpos'

end YangRDM
