import YangRDM.Lift

/-!
# `K`-particle annihilators for every `K`

A coefficient array `v : (Fin K → ι) → ℂ` gives the operator
`opN a v = (1/K!) ∑ t, v t • a (t 0) a (t 1) ⋯ a (t (K-1))`.
No antisymmetry of `v` is assumed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {n : ℝ} {K : ℕ}

theorem sum_cons {M : Type*} [AddCommMonoid M] (f : (Fin (K + 1) → ι) → M) :
    ∑ t, f t = ∑ i, ∑ t' : Fin K → ι, f (Fin.cons i t') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => ι) _ _ fun p => rfl).symm

/-- ordered product `a (t 0) * a (t 1) * ⋯` -/
noncomputable def mon (a : ι → (H →ₗ[ℂ] H)) (t : Fin K → ι) : H →ₗ[ℂ] H := (List.ofFn fun i => a (t i)).prod

theorem mon_cons (i : ι) (t : Fin K → ι) : mon a (Fin.cons i t : Fin (K + 1) → ι) = a i * mon a t := by
  simp [mon, List.ofFn_succ]

theorem mon_zero (t : Fin 0 → ι) : mon a t = 1 := by simp [mon]

noncomputable def opN (a : ι → (H →ₗ[ℂ] H)) (v : (Fin K → ι) → ℂ) : H →ₗ[ℂ] H :=
  (1 / (K.factorial : ℂ)) • ∑ t, v t • mon a t

noncomputable def nsqN (v : (Fin K → ι) → ℂ) : ℝ := (1 / (K.factorial : ℝ)) * ∑ t, ‖v t‖ ^ 2

theorem nsqN_nonneg (v : (Fin K → ι) → ℂ) : 0 ≤ nsqN v := by unfold nsqN; positivity

/-- `‖T_v Ψ‖² ≤ C ‖v‖² ‖Ψ‖²` for all coefficient arrays of degree `K` and all `n`-particle states -/
def BdN (a : ι → (H →ₗ[ℂ] H)) (K : ℕ) (n C : ℝ) : Prop :=
  ∀ v : (Fin K → ι) → ℂ, ∀ Ψ : H, Sec a n Ψ → ‖opN a v Ψ‖ ^ 2 ≤ C * nsqN v * ‖Ψ‖ ^ 2

/-- the coefficient array with its first index fixed -/
def slice (v : (Fin (K + 1) → ι) → ℂ) (i : ι) (t : Fin K → ι) : ℂ := v (Fin.cons i t)

theorem opN_succ (v : (Fin (K + 1) → ι) → ℂ) :
    opN a v = (1 / ((K : ℂ) + 1)) • ∑ i, a i * opN a (slice v i) := by
  have hK : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
  have hK1 : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast K.succ_ne_zero
  simp only [opN, sum_cons, mon_cons, mul_smul_comm, ← Finset.smul_sum, smul_smul, Finset.mul_sum, slice]
  congr 1
  rw [Nat.factorial_succ]; push_cast; field_simp

theorem nsqN_succ (v : (Fin (K + 1) → ι) → ℂ) : ∑ i, nsqN (slice v i) = ((K : ℝ) + 1) * nsqN v := by
  have hK : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
  have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
  simp only [nsqN, sum_cons, ← Finset.mul_sum, slice]
  rw [Nat.factorial_succ]; push_cast; field_simp

/-! ### parity, particle number -/

theorem a_mon (h : CAR a) (i : ι) : ∀ {K : ℕ} (t : Fin K → ι),
    a i * mon a t = ((-1 : ℂ) ^ K) • (mon a t * a i) := by
  intro K
  induction K with
  | zero => intro t; simp [mon_zero]
  | succ K ih =>
    intro t
    rw [← Fin.cons_self_tail t, mon_cons, ← mul_assoc, h.swap i (t 0), neg_mul, mul_assoc, ih, mul_smul_comm,
      pow_succ, mul_neg_one, neg_smul, mul_assoc]

theorem a_opN (h : CAR a) (i : ι) (v : (Fin K → ι) → ℂ) : a i * opN a v = ((-1 : ℂ) ^ K) • (opN a v * a i) := by
  simp only [opN, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, a_mon h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [smul_smul]
  congr 1; ring

theorem low_mon (h : CAR a) : ∀ {K : ℕ} (t : Fin K → ι), Low a (mon a t) K := by
  intro K
  induction K with
  | zero => intro t; rw [mon_zero]; unfold Low; simp
  | succ K ih =>
    intro t
    rw [← Fin.cons_self_tail t, mon_cons]
    have := (low_a h (t 0)).mul (ih (Fin.tail t))
    have e : (1 : ℝ) + (K : ℝ) = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at this; exact this

theorem low_opN (h : CAR a) (v : (Fin K → ι) → ℂ) : Low a (opN a v) K :=
  (Low.sum _ fun t _ => (low_mon h t).smul _).smul _

/-! ### permutations -/

/-- the monomials as values of an alternating map -/
theorem mon_perm (h : CAR a) (t : Fin K → ι) (σ : Equiv.Perm (Fin K)) :
    mon a (t ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • mon a t := by
  let f : (ι → ℂ) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
    { toFun := fun x => ∑ i, x i • a i
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun z x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hf : ∀ x, f x * f x = 0 := by
    intro x
    have e1 : f x * f x = ∑ i, ∑ j, (x i * x j) • (a i * a j) := by
      change (∑ i, x i • a i) * (∑ i, x i • a i) = _
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      rw [Finset.sum_comm]
    have e2 : f x * f x = ∑ i, ∑ j, (x i * x j) • (a j * a i) := by
      rw [e1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (x j)]
    have e3 : f x * f x + f x * f x = 0 := by
      nth_rewrite 1 [e1]
      rw [e2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← smul_add, h.anti, smul_zero]
    have e4 : (2 : ℂ) • (f x * f x) = 0 := by rw [two_smul]; exact e3
    exact (smul_eq_zero.mp e4).resolve_left two_ne_zero
  let L : ExteriorAlgebra ℂ (ι → ℂ) →ₐ[ℂ] (H →ₗ[ℂ] H) := ExteriorAlgebra.lift ℂ ⟨f, hf⟩
  let g := L.toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ K (M := ι → ℂ))
  have hg : ∀ s : Fin K → ι, g (fun i => Pi.single (s i) 1) = mon a s := by
    intro s
    have e0 : ∀ i, f (Pi.single i 1) = a i := by
      intro i
      change ∑ j, (Pi.single i 1 : ι → ℂ) j • a j = a i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [g, L, LinearMap.compAlternatingMap_apply, ExteriorAlgebra.ιMulti_apply,
      AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn, Function.comp_def,
      ExteriorAlgebra.lift_ι_apply, e0, mon]
  have h1 := g.map_perm (fun i => (Pi.single (t i) 1 : ι → ℂ)) σ
  rw [hg t] at h1
  have h2 : g ((fun i => (Pi.single (t i) 1 : ι → ℂ)) ∘ σ) = mon a (t ∘ σ) := hg (t ∘ σ)
  rw [h2] at h1
  rw [h1, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

/-- antisymmetrisation of a coefficient array -/
noncomputable def asymm (v : (Fin K → ι) → ℂ) (t : Fin K → ι) : ℂ :=
  (1 / (K.factorial : ℂ)) * ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (t ∘ σ)

theorem sum_perm {M : Type*} [AddCommMonoid M] (f : (Fin K → ι) → M) (σ : Equiv.Perm (Fin K)) :
    ∑ t, f (t ∘ σ) = ∑ t, f t :=
  Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι)) _ _ fun t => by
    congr 1

theorem sign_sq (σ : Equiv.Perm (Fin K)) : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem norm_sign (σ : Equiv.Perm (Fin K)) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem opN_asymm (h : CAR a) (v : (Fin K → ι) → ℂ) : opN a (asymm v) = opN a v := by
  have hK : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
  unfold opN
  congr 1
  have key : ∀ σ : Equiv.Perm (Fin K), ∑ t, (((Equiv.Perm.sign σ : ℤ) : ℂ) * v (t ∘ σ)) • mon a t
      = ∑ t, v t • mon a t := by
    intro σ
    rw [← sum_perm (fun t => v t • mon a t) σ]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mon_perm h, smul_smul, mul_comm]
  have e1 : ∀ t, asymm v t • mon a t = (1 / (K.factorial : ℂ)) •
      ∑ σ : Equiv.Perm (Fin K), (((Equiv.Perm.sign σ : ℤ) : ℂ) * v (t ∘ σ)) • mon a t := by
    intro t; rw [asymm, mul_smul, Finset.sum_smul]
  simp only [e1]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, one_div, inv_mul_cancel₀ hK, one_smul]

theorem nsqN_asymm (v : (Fin K → ι) → ℂ) : nsqN (asymm v) ≤ nsqN v := by
  have hK : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  unfold nsqN
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∀ t, ‖asymm v t‖ ^ 2 ≤ (1 / (K.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin K), ‖v (t ∘ σ)‖ ^ 2 := by
    intro t
    have e1 : ‖asymm v t‖ ≤ (1 / (K.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin K), ‖v (t ∘ σ)‖ := by
      unfold asymm
      rw [norm_mul]
      have : ‖(1 / (K.factorial : ℂ))‖ = 1 / (K.factorial : ℝ) := by simp
      rw [this]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
      exact Finset.sum_congr rfl fun σ _ => by rw [norm_mul, norm_sign, one_mul]
    have e2 : (∑ σ : Equiv.Perm (Fin K), ‖v (t ∘ σ)‖) ^ 2
        ≤ (K.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin K), ‖v (t ∘ σ)‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin K))))
        (f := fun σ => ‖v (t ∘ σ)‖)
      simpa [Finset.card_univ, Fintype.card_perm] using this
    calc ‖asymm v t‖ ^ 2 ≤ ((1 / (K.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin K), ‖v (t ∘ σ)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) e1 2
      _ = (1 / (K.factorial : ℝ)) ^ 2 * (∑ σ : Equiv.Perm (Fin K), ‖v (t ∘ σ)‖) ^ 2 := by ring
      _ ≤ (1 / (K.factorial : ℝ)) ^ 2 * ((K.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin K), ‖v (t ∘ σ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by field_simp
  calc ∑ t, ‖asymm v t‖ ^ 2 ≤ ∑ t, (1 / (K.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin K), ‖v (t ∘ σ)‖ ^ 2 :=
        Finset.sum_le_sum fun t _ => h1 t
    _ = ∑ t, ‖v t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [sum_perm (fun t => ‖v t‖ ^ 2), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp

theorem asymm_perm (v : (Fin K → ι) → ℂ) (t : Fin K → ι) (τ : Equiv.Perm (Fin K)) :
    asymm v (t ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * asymm v t := by
  have e : ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (t ∘ σ)
      = ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) * v (t ∘ (τ * σ : Equiv.Perm (Fin K))) :=
    (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl).symm
  unfold asymm
  rw [e, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.Perm.sign_mul]
  push_cast
  rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul]
  rfl

end YangRDM
