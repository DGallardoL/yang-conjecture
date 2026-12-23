import YangRDM.PairScalar
import YangRDM.Dual

/-!
# Two-body annihilators for every particle number and every number of orbitals

One pair of orbitals of the normal form is split off at a time. The result is the sharp bound
`fF 1 ⌊(N-2)/2⌋ ⌊(M-N)/2⌋` for `K = 2`, for all `N` and `M`, even or odd.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

section abstract
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {a : ι → (H →ₗ[ℂ] H)} {b : κ → (H →ₗ[ℂ] H)} {K : ℕ} {N : ℝ}

/-! ### splitting off two orbitals -/

/-- the orbitals different from `i₀` and `i₁` -/
abbrev Rest (i₀ i₁ : ι) := {i : ι // i ≠ i₀ ∧ i ≠ i₁}

theorem sum_split {M : Type*} [AddCommMonoid M] {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (g : ι → M) :
    ∑ i, g i = g i₀ + g i₁ + ∑ k : Rest i₀ i₁, g k := by
  rw [← Finset.add_sum_erase univ g (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (univ.erase i₀) g (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩), ← add_assoc]
  congr 1
  refine Finset.sum_subtype _ (fun x => ?_) g
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact and_comm

theorem card_rest {i₀ i₁ : ι} (hne : i₀ ≠ i₁) : Fintype.card (Rest i₀ i₁) + 2 = Fintype.card ι := by
  have h1 := sum_split hne (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
  omega

/-- an operator that anticommutes with every `b j` passes a `K`-body annihilator up to a sign -/
theorem anti_opN {X : H →ₗ[ℂ] H} (hX : ∀ j, X * b j = - (b j * X)) (v : (Fin K → κ) → ℂ) :
    X * opN b v = ((-1 : ℂ) ^ K) • (opN b v * X) := by
  have hm : ∀ {K : ℕ} (t : Fin K → κ), X * mon b t = ((-1 : ℂ) ^ K) • (mon b t * X) := by
    intro K
    induction K with
    | zero => intro t; simp [mon_zero]
    | succ K ih =>
      intro t
      rw [← Fin.cons_self_tail t, mon_cons, ← mul_assoc, hX, neg_mul, mul_assoc, ih, mul_smul_comm,
        pow_succ, mul_neg_one, neg_smul, mul_assoc]
  simp only [opN, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, hm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [smul_smul]
  congr 1; ring

theorem anti2_opN {X Y : H →ₗ[ℂ] H} (hX : ∀ j, X * b j = - (b j * X)) (hY : ∀ j, Y * b j = - (b j * Y))
    (v : (Fin K → κ) → ℂ) : X * Y * opN b v = opN b v * (X * Y) := by
  rw [mul_assoc, anti_opN hY, mul_smul_comm, ← mul_assoc, anti_opN hX, smul_mul_assoc, smul_smul, ← mul_pow,
    mul_assoc]
  norm_num

theorem norm_a_le (h : CAR a) (i : ι) (x : H) : ‖a i x‖ ≤ ‖x‖ := by
  have := norm_a_add h i x
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖(star (a i)) x‖])

theorem norm_star_a_le (h : CAR a) (i : ι) (x : H) : ‖(star (a i)) x‖ ≤ ‖x‖ := by
  have := norm_a_add h i x
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖a i x‖])

theorem CAR.sq (h : CAR a) (i : ι) : a i * a i = 0 := by
  have h1 := h.anti i i
  have h2 : (2 : ℂ) • (a i * a i) = 0 := by rw [two_smul]; exact h1
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- the four occupation patterns of two orbitals -/
theorem norm_four (h : CAR a) (i₀ i₁ : ι) (z : H) :
    ‖(a i₀ * a i₁) z‖ ^ 2 + ‖(star (a i₀) * a i₁) z‖ ^ 2 + ‖(a i₀ * star (a i₁)) z‖ ^ 2
      + ‖(star (a i₀) * star (a i₁)) z‖ ^ 2 = ‖z‖ ^ 2 := by
  have h1 := norm_a_add h i₁ z
  have h2 := norm_a_add h i₀ (a i₁ z)
  have h3 := norm_a_add h i₀ ((star (a i₁)) z)
  simp only [mul_apply_eq_comp]
  linarith

/-- number operator of the remaining orbitals -/
theorem num_split {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (x : H) :
    num (a ∘ (Subtype.val : Rest i₀ i₁ → ι)) x = num a x - (star (a i₀)) (a i₀ x) - (star (a i₁)) (a i₁ x) := by
  have h1 := sum_split hne (fun i => (star (a i)) (a i x))
  simp only [num, LinearMap.sum_apply, mul_apply_eq_comp, Function.comp_apply]
  rw [h1]; abel

section sectors
variable (h : CAR a) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
include h hne

theorem ap_swap (i j : ι) (z : H) : a i (a j z) = - a j (a i z) := by
  have := congrArg (fun Z : H →ₗ[ℂ] H => Z z) (h.swap i j)
  simpa only [mul_apply_eq_comp, LinearMap.neg_apply] using this

omit hne in
theorem ap_car {i j : ι} (hij : i ≠ j) (z : H) : a i ((star (a j)) z) = - (star (a j)) (a i z) := by
  have := congrArg (fun Z : H →ₗ[ℂ] H => Z z) (h.swap' i j)
  simpa only [mul_apply_eq_comp, LinearMap.sub_apply, hij, ite_false, zero_sub, LinearMap.neg_apply] using this

omit hne in
theorem ap_sq (i : ι) (z : H) : a i (a i z) = 0 := by
  have := congrArg (fun Z : H →ₗ[ℂ] H => Z z) (h.sq i)
  simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using this

omit hne in
theorem ap_star_a_star (i : ι) (z : H) : (star (a i)) (a i ((star (a i)) z)) = (star (a i)) z := by
  have h1 := congrArg (fun Z : H →ₗ[ℂ] H => Z ((star (a i)) z)) (h.car i i)
  have h2 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) z) (h.sq i)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, ite_true, one_apply_eq_self, star_mul, star_zero,
    LinearMap.zero_apply] at h1 h2
  rwa [h2, map_zero, zero_add] at h1

theorem sec_11 {x : H} (hx : Sec a N x) :
    Sec (a ∘ (Subtype.val : Rest i₀ i₁ → ι)) (N - 2) ((a i₀ * a i₁) x) := by
  have h1 : Sec a (N - 2) (a i₀ (a i₁ x)) := by
    have := (hx.low (low_a h i₁)).low (low_a h i₀)
    have e : N - 1 - 1 = N - 2 := by ring
    rwa [e] at this
  unfold Sec at *
  have e1 : a i₁ (a i₀ (a i₁ x)) = 0 := by rw [ap_swap h hne i₁ i₀, ap_sq h, map_zero, neg_zero]
  rw [num_split hne, mul_apply_eq_comp, h1, ap_sq h, e1]
  simp

theorem sec_10 {x : H} (hx : Sec a N x) :
    Sec (a ∘ (Subtype.val : Rest i₀ i₁ → ι)) (N - 1) ((a i₀ * star (a i₁)) x) := by
  have h1 : Sec a N (a i₀ ((star (a i₁)) x)) := by
    have := (hx.low (low_a h i₁).star).low (low_a h i₀)
    have e : N - -1 - 1 = N := by ring
    rwa [e] at this
  unfold Sec at *
  have e2 : (star (a i₁)) (a i₁ (a i₀ ((star (a i₁)) x))) = a i₀ ((star (a i₁)) x) := by
    rw [ap_swap h hne i₁ i₀, map_neg, ← ap_car h hne, ap_star_a_star h]
  rw [num_split hne, mul_apply_eq_comp, h1, ap_sq h, e2, map_zero, sub_zero]
  push_cast; rw [sub_smul, one_smul]

theorem sec_01 {x : H} (hx : Sec a N x) :
    Sec (a ∘ (Subtype.val : Rest i₀ i₁ → ι)) (N - 1) ((star (a i₀) * a i₁) x) := by
  have h1 : Sec a N ((star (a i₀)) (a i₁ x)) := by
    have := (hx.low (low_a h i₁)).low (low_a h i₀).star
    have e : N - 1 - -1 = N := by ring
    rwa [e] at this
  unfold Sec at *
  have e2 : a i₁ ((star (a i₀)) (a i₁ x)) = 0 := by rw [ap_car h hne.symm, ap_sq h, map_zero, neg_zero]
  rw [num_split hne, mul_apply_eq_comp, h1, ap_star_a_star h, e2, map_zero, sub_zero]
  push_cast; rw [sub_smul, one_smul]

theorem sec_00 {x : H} (hx : Sec a N x) :
    Sec (a ∘ (Subtype.val : Rest i₀ i₁ → ι)) N ((star (a i₀) * star (a i₁)) x) := by
  have h1 : Sec a (N + 2) ((star (a i₀)) ((star (a i₁)) x)) := by
    have := (hx.low (low_a h i₁).star).low (low_a h i₀).star
    have e : N - -1 - -1 = N + 2 := by ring
    rwa [e] at this
  unfold Sec at *
  have e2 : (star (a i₁)) (a i₁ ((star (a i₀)) ((star (a i₁)) x))) = (star (a i₀)) ((star (a i₁)) x) := by
    have s : ∀ z, (star (a i₁)) ((star (a i₀)) z) = - (star (a i₀)) ((star (a i₁)) z) := by
      intro z
      have := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) z) (h.swap i₀ i₁)
      simpa only [star_mul, star_neg, mul_apply_eq_comp, LinearMap.neg_apply] using this
    rw [ap_car h hne.symm, map_neg, s, neg_neg, ap_star_a_star h]
  rw [num_split hne, mul_apply_eq_comp, h1, ap_star_a_star h, e2]
  push_cast; rw [add_smul, two_smul]; abel

end sectors

/-- there is no state with more particles than orbitals -/
theorem Sec.eq_zero_of_card (h : CAR a) {x : H} (hx : Sec a N x) (hN : (Fintype.card ι : ℝ) < N) : x = 0 := by
  have h1 := hx.sum_norm_star h
  have h2 : 0 ≤ ∑ i, ‖(star (a i)) x‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  by_contra hne
  have : 0 < ‖x‖ ^ 2 := by positivity
  nlinarith

/-- **One pair of orbitals.** `T = T' + μ a₁ a₀`, with `T'` a two-body annihilator of the other orbitals. -/
theorem pair_step (h : CAR a) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) {L J : ℕ}
    (hcard : 2 + L + J = Fintype.card ι)
    (ih : ∀ L' J' : ℕ, 2 + L' + J' = Fintype.card (Rest i₀ i₁) →
      BdN (a ∘ (Subtype.val : Rest i₀ i₁ → ι)) 2 ((2 + L' : ℕ) : ℝ) (fF 1 (L' / 2) (J' / 2)))
    (v : (Fin 2 → Rest i₀ i₁) → ℂ) {μ : ℝ} (hμ : 0 ≤ μ) {Ψ : H} (hΨ : Sec a ((2 + L : ℕ) : ℝ) Ψ) :
    ‖(opN (a ∘ (Subtype.val : Rest i₀ i₁ → ι)) v + (μ : ℂ) • (a i₁ * a i₀)) Ψ‖ ^ 2
      ≤ fF 1 (L / 2) (J / 2) * (nsqN v + μ ^ 2) * ‖Ψ‖ ^ 2 := by
  set b := a ∘ (Subtype.val : Rest i₀ i₁ → ι) with hb
  have hbc : CAR b := h.comp Subtype.val_injective
  have hcr := card_rest hne
  set T' := opN b v with hT'
  set F := fF 1 (L / 2) (J / 2) with hF
  have hF0 : 0 ≤ F := (fF_pos _ _ _).le
  have hv0 := nsqN_nonneg v
  set t := √(nsqN v) with ht
  have ht2 : t ^ 2 = nsqN v := Real.sq_sqrt hv0
  -- commutation with the operators of the pair
  have c0 : ∀ j, a i₀ * b j = - (b j * a i₀) := fun j => h.swap _ _
  have c1 : ∀ j, a i₁ * b j = - (b j * a i₁) := fun j => h.swap _ _
  have c0' : ∀ j, star (a i₀) * b j = - (b j * star (a i₀)) := fun j => by
    have := h.swap' j.1 i₀
    rw [ite_eq_right j.2.1, zero_sub] at this
    rw [show b j = a j.1 from rfl, this, neg_neg]
  have c1' : ∀ j, star (a i₁) * b j = - (b j * star (a i₁)) := fun j => by
    have := h.swap' j.1 i₁
    rw [ite_eq_right j.2.2, zero_sub] at this
    rw [show b j = a j.1 from rfl, this, neg_neg]
  have ap : ∀ {X Y : H →ₗ[ℂ] H}, (∀ j, X * b j = - (b j * X)) → (∀ j, Y * b j = - (b j * Y)) →
      ∀ x, (X * Y) (T' x) = T' ((X * Y) x) := by
    intro X Y hX hY x
    have := congrArg (fun Z : H →ₗ[ℂ] H => Z x) (anti2_opN hX hY v)
    simpa only [mul_apply_eq_comp] using this
  set z := (T' + (μ : ℂ) • (a i₁ * a i₀)) Ψ with hz
  have hz' : z = T' Ψ + (μ : ℂ) • a i₁ (a i₀ Ψ) := by
    rw [hz, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  -- the four components of `z`
  have z11 : (a i₀ * a i₁) z = T' ((a i₀ * a i₁) Ψ) := by
    have e : (a i₀ * a i₁) (a i₁ (a i₀ Ψ)) = 0 := by rw [mul_apply_eq_comp, ap_sq h, map_zero]
    rw [hz', map_add, ap c0 c1, map_smul, e, smul_zero, add_zero]
  have z01 : (star (a i₀) * a i₁) z = T' ((star (a i₀) * a i₁) Ψ) := by
    have e : (star (a i₀) * a i₁) (a i₁ (a i₀ Ψ)) = 0 := by rw [mul_apply_eq_comp, ap_sq h, map_zero]
    rw [hz', map_add, ap c0' c1, map_smul, e, smul_zero, add_zero]
  have z10 : (a i₀ * star (a i₁)) z = T' ((a i₀ * star (a i₁)) Ψ) := by
    have e : (a i₀ * star (a i₁)) (a i₁ (a i₀ Ψ)) = 0 := by
      rw [mul_apply_eq_comp, ap_car h hne, ap_swap h hne i₀ i₁, ap_sq h]; simp
    rw [hz', map_add, ap c0 c1', map_smul, e, smul_zero, add_zero]
  have z00 : (star (a i₀) * star (a i₁)) z
      = T' ((star (a i₀) * star (a i₁)) Ψ) + (μ : ℂ) • (star (a i₀) * star (a i₁)) (a i₁ (a i₀ Ψ)) := by
    rw [hz', map_add, ap c0' c1', map_smul]
  have nz := norm_four h i₀ i₁ z
  have nΨ := norm_four h i₀ i₁ Ψ
  rw [z11, z01, z10] at nz
  set x11 := (a i₀ * a i₁) Ψ with hx11
  set x01 := (star (a i₀) * a i₁) Ψ with hx01
  set x10 := (a i₀ * star (a i₁)) Ψ with hx10
  set x00 := (star (a i₀) * star (a i₁)) Ψ with hx00
  have s11 : Sec b ((2 + L : ℕ) - 2 : ℝ) x11 := sec_11 h hne hΨ
  have s10 : Sec b ((2 + L : ℕ) - 1 : ℝ) x10 := sec_10 h hne hΨ
  have s01 : Sec b ((2 + L : ℕ) - 1 : ℝ) x01 := sec_01 h hne hΨ
  have s00 : Sec b ((2 + L : ℕ) : ℝ) x00 := sec_00 h hne hΨ
  have hRcard : (Fintype.card (Rest i₀ i₁) : ℝ) = L + J := by
    have : Fintype.card (Rest i₀ i₁) = L + J := by omega
    rw [this]; push_cast; ring
  -- singly occupied patterns
  have single : ∀ x, Sec b ((2 + L : ℕ) - 1 : ℝ) x → ‖T' x‖ ^ 2 ≤ F * t ^ 2 * ‖x‖ ^ 2 := by
    intro x hx
    have hrhs : 0 ≤ F * t ^ 2 * ‖x‖ ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos L with hL | hL
    · have : T' x = 0 := (hx.low (low_opN hbc v)).eq_zero (by rw [hL]; norm_num)
      rw [this, norm_zero, zero_pow two_ne_zero]; exact hrhs
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · have : x = 0 := hx.eq_zero_of_card hbc (by rw [hRcard, hJ]; push_cast; linarith)
      rw [this, map_zero, norm_zero, zero_pow two_ne_zero]; positivity
    have h1 := ih (L - 1) (J - 1) (by omega) v x (by
      have e : ((2 + (L - 1) : ℕ) : ℝ) = (2 + L : ℕ) - 1 := by push_cast [Nat.cast_sub hL]; ring
      rw [e]; exact hx)
    refine h1.trans ?_
    rw [ht2]
    have : fF 1 ((L - 1) / 2) ((J - 1) / 2) ≤ F := fF_mono le_rfl (by omega) (by omega)
    gcongr
  -- both orbitals occupied
  have both : ‖T' x11‖ ^ 2 ≤ rr (L / 2) 1 (J / 2) * F * (t ^ 2 * ‖x11‖ ^ 2) := by
    have hrhs : 0 ≤ rr (L / 2) 1 (J / 2) * F * (t ^ 2 * ‖x11‖ ^ 2) := by
      have := rr_nonneg (L / 2) 1 (J / 2); positivity
    rcases Nat.lt_or_ge L 2 with hL | hL
    · have hL' : (L : ℝ) < 2 := by exact_mod_cast hL
      have : T' x11 = 0 := (s11.low (low_opN hbc v)).eq_zero (by push_cast; linarith)
      rw [this, norm_zero, zero_pow two_ne_zero]; exact hrhs
    have h1 := ih (L - 2) J (by omega) v x11 (by
      have e : ((2 + (L - 2) : ℕ) : ℝ) = (2 + L : ℕ) - 2 := by push_cast [Nat.cast_sub hL]; ring
      rw [e]; exact s11)
    obtain ⟨l, hl⟩ : ∃ l, L / 2 = l + 1 := ⟨L / 2 - 1, by omega⟩
    have e1 : fF 1 ((L - 2) / 2) (J / 2) = rr (L / 2) 1 (J / 2) * F := by
      rw [hF, fF_swap12 1 (L / 2), fF_swap12 1 ((L - 2) / 2), show (L - 2) / 2 = l by omega, hl]
      exact fF_pred l 1 (J / 2)
    rw [e1, ← ht2] at h1
    linarith
  -- both orbitals empty
  have none : ‖T' x00‖ ^ 2 ≤ rr (J / 2) 1 (L / 2) * F * (t ^ 2 * ‖x00‖ ^ 2) := by
    have hrhs : 0 ≤ rr (J / 2) 1 (L / 2) * F * (t ^ 2 * ‖x00‖ ^ 2) := by
      have := rr_nonneg (J / 2) 1 (L / 2); positivity
    rcases Nat.lt_or_ge J 2 with hJ | hJ
    · have hJ' : (J : ℝ) < 2 := by exact_mod_cast hJ
      have : x00 = 0 := s00.eq_zero_of_card hbc (by rw [hRcard]; push_cast; linarith)
      rw [this, map_zero, norm_zero, zero_pow two_ne_zero]
      have := rr_nonneg (J / 2) 1 (L / 2); positivity
    have h1 := ih L (J - 2) (by omega) v x00 s00
    obtain ⟨j, hj⟩ : ∃ j, J / 2 = j + 1 := ⟨J / 2 - 1, by omega⟩
    have e1 : fF 1 (L / 2) ((J - 2) / 2) = rr (J / 2) 1 (L / 2) * F := by
      rw [hF, fF_swap13 1 (L / 2) (J / 2), fF_swap13 1 (L / 2) ((J - 2) / 2), show (J - 2) / 2 = j by omega, hj,
        fF_swap23 j, fF_swap23 (j + 1)]
      exact fF_pred j 1 (L / 2)
    rw [e1, ← ht2] at h1
    linarith
  -- the coupling term
  have coup : ‖(star (a i₀) * star (a i₁)) z‖ ≤ ‖T' x00‖ + μ * ‖x11‖ := by
    rw [z00]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ]
    refine mul_le_mul_of_nonneg_left ?_ hμ
    rw [mul_apply_eq_comp]
    refine (norm_star_a_le h _ _).trans ((norm_star_a_le h _ _).trans (le_of_eq ?_))
    rw [hx11, mul_apply_eq_comp, ap_swap h hne i₀ i₁, norm_neg]
  have hone : rr 1 (L / 2) (J / 2) * F = 1 := by
    rw [hF, ← fF_pred 0 (L / 2) (J / 2)]
    unfold fF
    have f : ∀ x : ℕ, (x.factorial : ℝ) ≠ 0 := fun x => by exact_mod_cast x.factorial_ne_zero
    have h1 := f (L / 2); have h2 := f (J / 2); have h3 := f (L / 2 + J / 2)
    simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
    field_simp
  have key := pair_scalar 1 (L / 2) (J / 2) (A := ‖T' x00‖) (B := μ * ‖x11‖) (C := ‖T' x11‖) (F := F) (p := t)
    (q := μ) (r := ‖x00‖) (s := ‖x11‖) hF0 (Real.sqrt_nonneg _) hμ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (by positivity) none (by rw [hone, one_mul, mul_pow]) both
  have k1 := single x10 s10
  have k2 := single x01 s01
  have k3 : ‖(star (a i₀) * star (a i₁)) z‖ ^ 2 ≤ (‖T' x00‖ + μ * ‖x11‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) coup 2
  have k4 : 0 ≤ F * μ ^ 2 * (‖x10‖ ^ 2 + ‖x01‖ ^ 2) := by positivity
  rw [← nz, ← nΨ, ← ht2]
  nlinarith

end abstract
end YangRDM
