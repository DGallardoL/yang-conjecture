import YangRDM.PairState
import YangRDM.Fock

/-!
# Reduced density matrices and operator bounds

The eigenvalues of `rdm K ρ` are controlled by `BdN ann K N C`, and conversely.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {K N : ℕ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the operator of a coefficient vector on the Slater basis -/
noncomputable def TT (y : Sl ι K → ℂ) : Fk ι →ₗ[ℂ] Fk ι := ∑ I, y I • annI I

theorem annI_eq (I : Sl ι K) : annI I = mon ann (I.1.orderEmbOfFin I.2) := rfl

/-! ### the Slater basis -/

theorem star_ann_single {i : ι} {S : Finset ι} (hi : i ∉ S) :
    (star (ann i : Fk ι →ₗ[ℂ] Fk ι)) (EuclideanSpace.single S 1) = sg i S • EuclideanSpace.single (insert i S) 1 := by
  rw [star_ann]
  ext T
  rw [cre_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, PiLp.single_apply]
  by_cases h : i ∈ T
  · rw [ite_eq_left h]
    by_cases h2 : T.erase i = S
    · have h3 : T = insert i S := by rw [← h2, Finset.insert_erase h]
      rw [h2, ite_eq_left rfl, ite_eq_left h3]
    · have h3 : T ≠ insert i S := by rintro rfl; exact h2 (Finset.erase_insert hi)
      rw [ite_eq_right h2, ite_eq_right h3, mul_zero, mul_zero]
  · have h3 : T ≠ insert i S := by rintro rfl; exact h (Finset.mem_insert_self i S)
    rw [ite_eq_right h, ite_eq_right h3, mul_zero]

theorem norm_sg (i : ι) (S : Finset ι) : ‖sg i S‖ = 1 := by unfold sg; simp

/-- creators acting on the vacuum give a basis vector, up to a sign -/
theorem star_mon_vacuum : ∀ {K : ℕ} (t : Fin K → ι), Function.Injective t →
    ∃ c : ℂ, ‖c‖ = 1 ∧ (star (mon (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) t)) vacuum
      = c • EuclideanSpace.single (univ.image t) 1 := by
  intro K
  induction K with
  | zero =>
    intro t _
    refine ⟨1, by simp, ?_⟩
    rw [mon_zero, star_one, one_apply_eq_self, one_smul]
    simp [vacuum]
  | succ K ih =>
    intro t ht
    have hi : Function.Injective (Fin.init t) := by
      intro p q hpq
      exact Fin.castSucc_injective K (ht hpq)
    obtain ⟨c, hc, e⟩ := ih (Fin.init t) hi
    have hmem : t (Fin.last K) ∉ univ.image (Fin.init t) := by
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      exact (Fin.castSucc_lt_last j).ne (ht hj)
    have himg : univ.image t = insert (t (Fin.last K)) (univ.image (Fin.init t)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) j
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨_, rfl⟩
        · exact ⟨j.castSucc, rfl⟩
    refine ⟨c * sg (t (Fin.last K)) (univ.image (Fin.init t)), by rw [norm_mul, hc, norm_sg, one_mul], ?_⟩
    have e1 : mon ann t = mon (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) (Fin.init t) * ann (t (Fin.last K)) := by
      conv_lhs => rw [← Fin.snoc_init_self t]
      exact mon_snoc _ _
    rw [e1, star_mul, mul_apply_eq_comp, e, map_smul, star_ann_single hmem, smul_smul, himg]

/-- the vectors `a_I^* Ω` are orthonormal -/
theorem orthonormal_annI :
    Orthonormal ℂ fun I : Sl ι K => (star (annI I : Fk ι →ₗ[ℂ] Fk ι)) vacuum := by
  have h1 : ∀ I : Sl ι K, ∃ c : ℂ, ‖c‖ = 1 ∧ (star (annI I : Fk ι →ₗ[ℂ] Fk ι)) vacuum
      = c • EuclideanSpace.single I.1 1 := by
    intro I
    obtain ⟨c, hc, e⟩ := star_mon_vacuum (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2).injective
    rw [Finset.image_orderEmbOfFin_univ] at e
    exact ⟨c, hc, e⟩
  choose c hc e using h1
  rw [orthonormal_iff_ite]
  intro I J
  rw [e, e, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases h : I = J
  · subst h
    simp [Complex.conj_mul', hc]
  · have : I.1 ≠ J.1 := fun h' => h (Subtype.ext h')
    simp [h, this]

theorem star_TT_vacuum (y : Sl ι K → ℂ) :
    (star (TT y)) vacuum = ∑ I, (starRingEnd ℂ) (y I) • (star (annI I : Fk ι →ₗ[ℂ] Fk ι)) vacuum := by
  simp [TT, star_sum, LinearMap.sum_apply]

theorem norm_star_TT (y : Sl ι K → ℂ) : ‖(star (TT y)) (vacuum : Fk ι)‖ ^ 2 = ∑ I, ‖y I‖ ^ 2 := by
  have e1 : ((‖(star (TT y)) (vacuum : Fk ι)‖ ^ 2 : ℝ) : ℂ) = ((∑ I, ‖y I‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_self', star_TT_vacuum, orthonormal_annI.inner_sum]
    simp only [Complex.conj_conj, Complex.mul_conj']
    push_cast; rfl
  exact_mod_cast e1

/-- the coefficients are the vacuum amplitudes -/
theorem coeff_TT (y : Sl ι K → ℂ) (I : Sl ι K) :
    ⟪(star (TT y)) (vacuum : Fk ι), (star (annI I)) vacuum⟫ = y I := by
  rw [star_TT_vacuum, sum_inner]
  simp only [inner_smul_left, Complex.conj_conj, orthonormal_iff_ite.mp orthonormal_annI]
  simp

/-! ### the two descriptions of a `K`-body annihilator -/

theorem isForm_mon : ∀ {K : ℕ} (t : Fin K → ι), IsForm (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) K (mon ann t) := by
  intro K
  induction K with
  | zero => intro t; rw [mon_zero]; exact isForm_one
  | succ K ih =>
    intro t
    rw [← Fin.cons_self_tail t, mon_cons]
    exact (ih _).cons _

theorem IsForm.smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {a : ι → (H →ₗ[ℂ] H)} {X : H →ₗ[ℂ] H} (hX : IsForm a K X) (z : ℂ) : IsForm a K (z • X) := by
  obtain ⟨v, rfl⟩ := hX
  exact ⟨fun t => z * v t, opN_smul_arr z v⟩

theorem isForm_TT (y : Sl ι K → ℂ) : IsForm (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) K (TT y) :=
  IsForm.sum _ fun _ _ => (isForm_mon _).smul _

/-- a form is given by an antisymmetric array, whose norm is that of `T^* Ω` -/
theorem form_alt {X : Fk ι →ₗ[ℂ] Fk ι} (hX : IsForm ann K X) :
    ∃ v : (Fin K → ι) → ℂ, opN ann v = X ∧ nsqN v = ‖(star X) vacuum‖ ^ 2 := by
  obtain ⟨w, rfl⟩ := hX
  refine ⟨asymm w, opN_asymm car_ann w, ?_⟩
  rw [← norm_star_opN car_ann vac_ann (alt_asymm w), opN_asymm car_ann]

theorem mon_mem_span (t : Fin K → ι) :
    mon ann t ∈ Submodule.span ℂ (Set.range (annI : Sl ι K → (Fk ι →ₗ[ℂ] Fk ι))) := by
  by_cases ht : Function.Injective t
  · let I : Sl ι K := ⟨univ.image t, by rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]⟩
    have h1 : ∀ j, ∃ s, I.1.orderEmbOfFin I.2 s = t j := by
      intro j
      have : t j ∈ Set.range (I.1.orderEmbOfFin I.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem t (Finset.mem_univ j))
      exact this
    choose s hs using h1
    have hsi : Function.Injective s := fun p q hpq => ht (by rw [← hs p, ← hs q, hpq])
    let σ : Equiv.Perm (Fin K) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hsi)
    have e1 : t = (I.1.orderEmbOfFin I.2) ∘ σ := by funext j; exact (hs j).symm
    rw [e1, mon_perm car_ann]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, t i = t j ∧ i ≠ j := by
      simpa [Function.Injective] using ht
    have e1 : t ∘ (Equiv.swap i j) = t := by
      funext k
      simp only [Function.comp_apply]
      rcases eq_or_ne k i with rfl | h1
      · rw [Equiv.swap_apply_left, hij]
      rcases eq_or_ne k j with rfl | h2
      · rw [Equiv.swap_apply_right, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have e2 := mon_perm (car_ann (ι := ι)) t (Equiv.swap i j)
    rw [e1, Equiv.Perm.sign_swap hne] at e2
    have e3 : (2 : ℂ) • mon (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) t = 0 := by
      rw [two_smul]; nth_rewrite 1 [e2]; simp
    rw [(smul_eq_zero.mp e3).resolve_left two_ne_zero]
    exact Submodule.zero_mem _

theorem form_TT (v : (Fin K → ι) → ℂ) : ∃ y : Sl ι K → ℂ, TT y = opN ann v := by
  have h : opN ann v ∈ Submodule.span ℂ (Set.range (annI : Sl ι K → (Fk ι →ₗ[ℂ] Fk ι))) :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (mon_mem_span t))
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp h

/-- The operator bound in the Slater basis. -/
theorem bdN_iff {C : ℝ} (hC : 0 ≤ C) : BdN (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) K N C ↔
    ∀ (y : Sl ι K → ℂ) (Ψ : Fk ι), IsN N Ψ → ‖TT y Ψ‖ ^ 2 ≤ C * (∑ I, ‖y I‖ ^ 2) * ‖Ψ‖ ^ 2 := by
  constructor
  · intro h y Ψ hΨ
    obtain ⟨v, e1, e2⟩ := form_alt (isForm_TT y)
    rw [← e1, ← norm_star_TT, ← e2]
    exact h v Ψ ((sec_iff N Ψ).mpr hΨ)
  · intro h v Ψ hΨ
    obtain ⟨y, e⟩ := form_TT v
    have h1 := h y Ψ ((sec_iff N Ψ).mp hΨ)
    rw [← norm_star_TT, e, ← opN_asymm car_ann v, norm_star_opN car_ann vac_ann (alt_asymm v),
      opN_asymm car_ann] at h1
    refine h1.trans ?_
    have := nsqN_asymm v
    gcongr

/-! ### density operators -/

/-- diagonalising the density operator -/
theorem trace_state {ρ : Fk ι →ₗ[ℂ] Fk ι} (hρ : IsState N ρ) (B : Fk ι →ₗ[ℂ] Fk ι) :
    ∃ (d : ℕ) (μ : Fin d → ℝ) (e : Fin d → Fk ι), (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1 ∧ (∀ k, ‖e k‖ = 1) ∧
      (∀ k, μ k ≠ 0 → IsN N (e k)) ∧
      LinearMap.trace ℂ (Fk ι) (ρ * (star B * B)) = ((∑ k, μ k * ‖B (e k)‖ ^ 2 : ℝ) : ℂ) := by
  have hs := hρ.pos.isSymmetric
  refine ⟨Module.finrank ℂ (Fk ι), hs.eigenvalues rfl, hs.eigenvectorBasis rfl,
    hρ.pos.nonneg_eigenvalues rfl, ?_, fun k => (hs.eigenvectorBasis rfl).orthonormal.1 k, ?_, ?_⟩
  · have h1 := hρ.trace_one
    rw [hs.trace_eq_sum_eigenvalues rfl] at h1
    exact Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact h1)
  · intro k hk S hS
    have h1 := hρ.particles (hs.eigenvectorBasis rfl k) S hS
    rw [hs.apply_eigenvectorBasis rfl k, PiLp.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left fun h2 => hk (Complex.ofReal_injective h2)
  · rw [LinearMap.trace_eq_sum_inner _ (hs.eigenvectorBasis rfl)]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    change ⟪hs.eigenvectorBasis rfl k, ρ ((star B * B) (hs.eigenvectorBasis rfl k))⟫ = _
    rw [← hs, hs.apply_eigenvectorBasis rfl k, inner_smul_left, inner_star_mul]
    simp

/-- the quadratic form of the reduced density matrix -/
theorem rdm_quad (ρ : Fk ι →ₗ[ℂ] Fk ι) (x : Sl ι K → ℂ) :
    star x ⬝ᵥ (rdm K ρ).mulVec x
      = LinearMap.trace ℂ (Fk ι) (ρ * (star (TT (star x)) * TT (star x))) := by
  have e1 : ρ * (star (TT (star x)) * TT (star x))
      = ∑ I, ∑ J, ((starRingEnd ℂ) (x I) * x J) • (ρ ∘ₗ LinearMap.adjoint (annI J) ∘ₗ annI I) := by
    simp only [TT, star_sum, star_smul, Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, LinearMap.star_eq_adjoint, Finset.smul_sum, smul_smul]
    rfl
  rw [e1]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, rdm, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [Complex.star_def]; ring

theorem star_dot_self (x : Sl ι K → ℂ) : star x ⬝ᵥ x = ((∑ I, ‖x I‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

theorem sum_sq_pos {x : Sl ι K → ℂ} (hx : x ≠ 0) : 0 < ∑ I, ‖x I‖ ^ 2 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨I, Finset.mem_univ I, by
    have : 0 < ‖x I‖ := norm_pos_iff.mpr hI
    positivity⟩

/-- **From the operator bound to eigenvalues.** -/
theorem eig_le {C : ℝ} (hC : 0 ≤ C) (hb : BdN (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) K N C) {l : ℝ}
    (hl : l ∈ eigs ι K N) : l ≤ C := by
  obtain ⟨ρ, hρ, x, hx, e⟩ := hl
  obtain ⟨d, μ, u, hμ, hμ1, hu, huN, ht⟩ := trace_state hρ (TT (star x))
  have h1 := rdm_quad (K := K) ρ x
  rw [e, dotProduct_smul, star_dot_self, ht, smul_eq_mul] at h1
  have h2 : l * ∑ I, ‖x I‖ ^ 2 = ∑ k, μ k * ‖TT (star x) (u k)‖ ^ 2 := by exact_mod_cast h1
  have h3 : ∑ k, μ k * ‖TT (star x) (u k)‖ ^ 2 ≤ ∑ k, μ k * (C * ∑ I, ‖x I‖ ^ 2) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : μ k = 0
    · rw [hk]; simp
    · have h4 := (bdN_iff hC).mp hb (star x) (u k) (huN k hk)
      rw [hu k] at h4
      simp only [Pi.star_apply, norm_star, one_pow, mul_one] at h4
      exact mul_le_mul_of_nonneg_left h4 (hμ k)
  rw [← Finset.sum_mul, hμ1, one_mul, ← h2] at h3
  exact le_of_mul_le_mul_right h3 (sum_sq_pos hx)

/-! ### pure states -/

/-- the projector-type operator `f ↦ ⟨Ψ, f⟩ Ψ` -/
noncomputable def pureSt (Ψ : Fk ι) : Fk ι →ₗ[ℂ] Fk ι where
  toFun f := ⟪Ψ, f⟫ • Ψ
  map_add' f g := by rw [inner_add_right, add_smul]
  map_smul' z f := by rw [inner_smul_right, mul_smul, RingHom.id_apply]

theorem pureSt_apply (Ψ f : Fk ι) : pureSt Ψ f = ⟪Ψ, f⟫ • Ψ := rfl

theorem trace_pure (Ψ : Fk ι) (X : Fk ι →ₗ[ℂ] Fk ι) : LinearMap.trace ℂ (Fk ι) (pureSt Ψ * X) = ⟪Ψ, X Ψ⟫ := by
  let b := stdOrthonormalBasis ℂ (Fk ι)
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [mul_apply_eq_comp, pureSt_apply, inner_smul_right]
  have e : ∀ i, ⟪Ψ, X (b i)⟫ * ⟪b i, Ψ⟫ = ⟪(star X) Ψ, b i⟫ * ⟪b i, Ψ⟫ := by
    intro i; rw [inner_star_left]
  simp only [e]
  rw [b.sum_inner_mul_inner, inner_star_left]

theorem isState_pure {Ψ : Fk ι} (h1 : ‖Ψ‖ = 1) (hN : IsN N Ψ) : IsState N (pureSt Ψ) where
  pos := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pureSt_apply, pureSt_apply, inner_smul_left, inner_smul_right, inner_conj_symm]; ring
    · rw [pureSt_apply, inner_smul_left, inner_conj_symm, ← inner_conj_symm Ψ x, Complex.mul_conj']
      have : (0 : ℝ) ≤ ‖⟪x, Ψ⟫‖ ^ 2 := by positivity
      exact_mod_cast this
  trace_one := by
    have := trace_pure Ψ 1
    rw [mul_one] at this
    rw [this, one_apply_eq_self, inner_self', h1]; simp
  particles f S hS := by rw [pureSt_apply, PiLp.smul_apply, hN S hS, smul_zero]

theorem rdm_pure (Ψ : Fk ι) (I J : Sl ι K) : rdm K (pureSt Ψ) I J = ⟪annI J Ψ, annI I Ψ⟫ := by
  have := trace_pure Ψ (star (annI J) * annI I)
  rw [mul_apply_eq_comp, inner_star_right] at this
  exact this

/-- a criterion for eigenvectors -/
theorem mem_eigs {Ψ : Fk ι} (hΨ : Ψ ≠ 0) (hN : IsN N Ψ) {T : Fk ι →ₗ[ℂ] Fk ι} (hT : IsForm ann K T)
    (hT0 : (star T) vacuum ≠ 0) {l : ℝ}
    (h : ∀ I : Sl ι K, ⟪annI I Ψ, T Ψ⟫ = ((l * ‖Ψ‖ ^ 2 : ℝ) : ℂ) * ⟪(star T) (vacuum : Fk ι), (star (annI I)) vacuum⟫) :
    l ∈ eigs ι K N := by
  obtain ⟨v, rfl⟩ := hT
  obtain ⟨y, hy⟩ := form_TT v
  rw [← hy] at h hT0
  have hpos : 0 < ‖Ψ‖ := norm_pos_iff.mpr hΨ
  have hne : (‖Ψ‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  let Φ : Fk ι := ((‖Ψ‖ : ℂ))⁻¹ • Ψ
  have hΦ1 : ‖Φ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hΦN : IsN N Φ := fun S hS => by rw [PiLp.smul_apply, hN S hS, smul_zero]
  refine ⟨pureSt Φ, isState_pure hΦ1 hΦN, star y, ?_, ?_⟩
  · intro h0
    apply hT0
    have h1 : ∑ I, ‖y I‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun I _ => ?_
      have h2 := congrFun h0 I
      simp only [Pi.star_apply, Pi.zero_apply, star_eq_zero] at h2
      rw [h2]; simp
    rw [← norm_star_TT] at h1
    exact norm_eq_zero.mp (by simpa using h1)
  · funext I
    have e1 : (rdm K (pureSt Φ)).mulVec (star y) I = ⟪TT y Φ, annI I Φ⟫ := by
      simp only [Matrix.mulVec, dotProduct, rdm_pure, TT, LinearMap.sum_apply, LinearMap.smul_apply,
        sum_inner, inner_smul_left, Pi.star_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun J _ => mul_comm _ _
    have e2 : ⟪annI I Φ, TT y Φ⟫ = (l : ℂ) * y I := by
      simp only [Φ, map_smul, inner_smul_left, inner_smul_right, h I, coeff_TT]
      rw [map_inv₀, Complex.conj_ofReal]
      push_cast
      field_simp
    rw [e1, ← inner_conj_symm, e2, Pi.smul_apply, Pi.star_apply, map_mul (starRingEnd ℂ), Complex.conj_ofReal,
      smul_eq_mul, Complex.star_def]

/-- **From eigenvalues back to the operator bound.** -/
theorem bdN_of_eigs {C : ℝ} (hC : 0 ≤ C) (h : ∀ l ∈ eigs ι K N, l ≤ C) :
    BdN (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) K N C := by
  rw [bdN_iff hC]
  intro y Ψ hΨ
  by_cases h0 : Ψ = 0
  · subst h0; simp
  have hpos : 0 < ‖Ψ‖ := norm_pos_iff.mpr h0
  have hne : (‖Ψ‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  let Φ : Fk ι := ((‖Ψ‖ : ℂ))⁻¹ • Ψ
  have hΦ1 : ‖Φ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hΦN : IsN N Φ := fun S hS => by rw [PiLp.smul_apply, hΨ S hS, smul_zero]
  have hst := isState_pure hΦ1 hΦN
  let G := rdm K (pureSt Φ)
  let B : Matrix (Sl ι K) (Sl ι K) ℂ := (C : ℂ) • (1 : Matrix (Sl ι K) (Sl ι K) ℂ) - G
  have hG : G.IsHermitian := by
    ext I J
    rw [Matrix.conjTranspose_apply]
    change star (rdm K (pureSt Φ) J I) = rdm K (pureSt Φ) I J
    rw [rdm_pure, rdm_pure, Complex.star_def, inner_conj_symm]
  have hB : B.IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hG
    ext I J
    rw [Matrix.conjTranspose_apply]
    by_cases hij : I = J
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hps : B.PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro k
    let w : Sl ι K → ℂ := (hB.eigenvectorBasis k).ofLp
    have hw : B.mulVec w = (hB.eigenvalues k : ℂ) • w := by
      have := hB.mulVec_eigenvectorBasis k
      rw [this]; ext I; simp [w]
    have hw0 : w ≠ 0 := by
      intro h1
      have h2 := hB.eigenvectorBasis.orthonormal.1 k
      have h3 : hB.eigenvectorBasis k = 0 := by ext I; exact congrFun h1 I
      rw [h3, norm_zero] at h2
      exact zero_ne_one h2
    have h4 : C - hB.eigenvalues k ∈ eigs ι K N := by
      refine ⟨pureSt Φ, hst, w, hw0, ?_⟩
      have h5 : G.mulVec w = (C : ℂ) • w - B.mulVec w := by
        simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
      change G.mulVec w = _
      rw [h5, hw, ← sub_smul]; push_cast; rfl
    have := h _ h4
    simp only [Pi.zero_apply]
    linarith
  have h6 := hps.dotProduct_mulVec_nonneg (star y)
  have e1 : star (star y) ⬝ᵥ B.mulVec (star y)
      = ((C * ∑ I, ‖y I‖ ^ 2 - ‖TT y Φ‖ ^ 2 : ℝ) : ℂ) := by
    have e2 : star (star y) ⬝ᵥ G.mulVec (star y) = ((‖TT y Φ‖ ^ 2 : ℝ) : ℂ) := by
      change star (star y) ⬝ᵥ (rdm K (pureSt Φ)).mulVec (star y) = _
      rw [rdm_quad, star_star, trace_pure, inner_star_mul]
    have e3 : star (star y) ⬝ᵥ star y = ((∑ I, ‖y I‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_dot_self]; simp
    simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      e2, e3, smul_eq_mul]
    push_cast; rfl
  rw [e1] at h6
  have h7 : 0 ≤ C * ∑ I, ‖y I‖ ^ 2 - ‖TT y Φ‖ ^ 2 := by exact_mod_cast h6
  have e4 : ‖TT y Ψ‖ ^ 2 = ‖TT y Φ‖ ^ 2 * ‖Ψ‖ ^ 2 := by
    simp only [Φ, map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    field_simp
  rw [e4]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end YangRDM
