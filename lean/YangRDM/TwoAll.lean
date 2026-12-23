import YangRDM.PairNormal

/-!
# `K = 2` for all `N` and `M`, and the family `M = N + 2` for every `K`

* `two_all`: for all `2 ≤ N ≤ M`, of any parity, the greatest eigenvalue of a two-particle reduced density
  matrix is `⌊N/2⌋ (⌊(M-N)/2⌋ + 1) / (⌊N/2⌋ + ⌊(M-N)/2⌋)`.
* `fF_eq_yang`: Yang's value is `fF ⌊K/2⌋ ⌊(N-K)/2⌋ ((M-N)/2)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

/-! ### the values -/

theorem fF_yangE {k n m : ℕ} (hk : k ≤ n) (hnm : n ≤ m) : yangE k n m = fF k (n - k) (m - n) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = k + i := ⟨n - k, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = k + i + d := ⟨m - (k + i), by omega⟩
  have f : ∀ x : ℕ, (x.factorial : ℝ) ≠ 0 := fun x => by exact_mod_cast x.factorial_ne_zero
  rw [yangE, fF, show k + i - k = i by omega, show k + i + d - (k + i) = d by omega,
    Nat.cast_choose ℝ (show k ≤ k + i by omega), Nat.cast_choose ℝ (show k ≤ d + k by omega),
    Nat.cast_choose ℝ (show k ≤ k + i + d by omega), show k + i - k = i by omega, show d + k - k = d by omega,
    show k + i + d - k = i + d by omega, show d + k = k + d by omega]
  have h1 := f k; have h2 := f i; have h3 := f d; have h4 := f (k + i); have h5 := f (k + d)
  have h6 := f (i + d); have h7 := f (k + i + d)
  field_simp

theorem fF_yangO {k n m : ℕ} (hk : k + 1 ≤ n) (hnm : n ≤ m) : yangO k n m = fF k (n - 1 - k) (m - n) := by
  have h1 : yangO k n m = yangE k (n - 1) (m - 1) := by
    unfold yangO yangE; rw [show m - 1 - (n - 1) = m - n by omega]
  rw [h1, fF_yangE (by omega) (by omega), show m - 1 - (n - 1) = m - n by omega]

/-- the two-body value in closed form -/
theorem fF_one (b c : ℕ) : fF 1 b c = ((b : ℝ) + 1) * (c + 1) / (b + c + 1) := by
  have f : ∀ x : ℕ, (x.factorial : ℝ) ≠ 0 := fun x => by exact_mod_cast x.factorial_ne_zero
  have h1 := f b; have h2 := f c; have h3 := f (b + c)
  have h4 : (b : ℝ) + c + 1 ≠ 0 := by positivity
  unfold fF
  rw [show 1 + b = b + 1 by ring, show 1 + c = c + 1 by ring, show b + 1 + c = b + c + 1 by ring,
    Nat.factorial_succ b, Nat.factorial_succ c, Nat.factorial_succ (b + c), Nat.factorial_one]
  push_cast
  field_simp

/-! ### pair states with one filled orbital -/

section abstract
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {a : ι → (H →ₗ[ℂ] H)} {K : ℕ} {Ω : H}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the eigenvalue equation for `n` uniform pairs and one filled orbital `x` -/
theorem even_eq_filled (h : CAR a) (w : Vac a Ω) {f : κ ⊕ κ → ι} (hf : Function.Injective f) {x : ι}
    (hx : ∀ p, x ≠ f p) {n k : ℕ} (hk : k ≤ n) (hn : n ≤ Fintype.card κ) (t : Fin (2 * k) → ι) :
    ⟪mon a t (pst (a ∘ f) ((star (a x)) Ω) n), (pairOp (a ∘ f) ^ k) (pst (a ∘ f) ((star (a x)) Ω) n)⟫
      = ((lad (Fintype.card κ) (n - k) k * lad (Fintype.card κ) k (n - k) : ℝ) : ℂ)
        * ⟪(star (pairOp (a ∘ f) ^ k)) Ω, (star (mon a t)) Ω⟫ := by
  have hb := h.comp hf
  set x₀ := (star (a x)) Ω with hx₀
  have hs : Sec (a ∘ f) 0 x₀ := sec_zero_of_kill fun p => by
    rw [Function.comp_apply, hx₀, ap_car h (Ne.symm (hx p)), w.a_omega, map_zero, neg_zero]
  have e1 := pair_pow_pst hb hs (n - k) k (by omega)
  have e2 := pair_pow_pst hb hs k (n - k) (by omega)
  rw [Nat.sub_add_cancel hk] at e1
  rw [Nat.add_sub_cancel' hk] at e2
  have e3 : (star (mon a t)) x₀ = (star (a x)) ((star (mon a t)) Ω) := by
    have := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) Ω) (a_mon h x t)
    simp only [star_mul, star_smul, mul_apply_eq_comp, LinearMap.smul_apply] at this
    rw [this, pow_mul]; simp
  have e4 : a x ((star (a x)) (pst (a ∘ f) Ω k)) = pst (a ∘ f) Ω k := by
    have c1 := congrArg (fun Z : H →ₗ[ℂ] H => Z (pst (a ∘ f) Ω k)) (h.car x x)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, ite_true, one_apply_eq_self] at c1
    have c2 : a x (pst (a ∘ f) Ω k) = 0 := by rw [a_pst h f hx, w.a_omega]; simp [pst]
    rwa [c2, map_zero, add_zero] at c1
  rw [e1, inner_smul_right, ← inner_star_right, star_mon_pst h, ← star_pow_pst (a ∘ f) _ (n - k),
    inner_star_right, e2, inner_real_smul, star_pow_pst, e3, hx₀, ← star_a_pst h, inner_star_right, e4]
  push_cast; ring

end abstract

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- the common part of the two attainment proofs for even `K` -/
theorem attained_even_of {k n D N : ℕ} (hk : k ≤ n) (hnD : n ≤ D) {f : Fin D ⊕ Fin D → ι}
    (hf : Function.Injective f) {x₀ : Fk ι} (hs : Sec ((ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) ∘ f) 0 x₀)
    (hx0 : ‖x₀‖ ^ 2 = 1) (hN : Sec (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) N (pst (ann ∘ f) x₀ n))
    (heq : ∀ t : Fin (2 * k) → ι, inner ℂ (mon ann t (pst (ann ∘ f) x₀ n)) ((pairOp (ann ∘ f) ^ k) (pst (ann ∘ f) x₀ n))
      = ((lad (Fintype.card (Fin D)) (n - k) k * lad (Fintype.card (Fin D)) k (n - k) : ℝ) : ℂ)
        * inner ℂ ((star (pairOp ((ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) ∘ f) ^ k)) (vacuum : Fk ι)) ((star (mon ann t)) vacuum)) :
    yangE k n D ∈ eigs ι (2 * k) N := by
  set b : Fin D ⊕ Fin D → (Fk ι →ₗ[ℂ] Fk ι) := ann ∘ f with hbdef
  have hb : CAR b := car_ann.comp hf
  have hD : Fintype.card (Fin D) = D := Fintype.card_fin D
  have hs0 : Sec b 0 (vacuum : Fk ι) := sec_zero_of_kill fun p => vac_ann.a_omega _
  have hv : ‖(vacuum : Fk ι)‖ = 1 := vac_ann.norm
  have n0 : ‖pst b (vacuum : Fk ι) k‖ ^ 2 = lad D 0 k := by
    have := norm_pst hb hs0 0 k (by rw [hD]; omega)
    rw [hD, Nat.zero_add] at this
    rw [this]; simp [pst, hv]
  have n1 : ‖pst b x₀ k‖ ^ 2 = lad D 0 k := by
    have := norm_pst hb hs 0 k (by rw [hD]; omega)
    rw [hD, Nat.zero_add] at this
    rw [this]; simp [pst, hx0]
  have n2 : ‖pst b x₀ n‖ ^ 2 = lad D k (n - k) * lad D 0 k := by
    have := norm_pst hb hs k (n - k) (by rw [hD]; omega)
    rw [hD, Nat.add_sub_cancel' hk] at this
    rw [this, n1]
  have p1 : 0 < lad D 0 k := lad_pos (by omega)
  have p2 : 0 < lad D k (n - k) := lad_pos (by omega)
  refine mem_eigs (Ψ := pst b x₀ n) (T := pairOp b ^ k) ?_ ((sec_iff N _).mp hN) (isForm_pair_pow f k) ?_
    fun I => ?_
  · intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at n2; linarith [mul_pos p2 p1]
  · rw [star_pow_pst]; intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at n0; linarith
  · rw [annI_eq]
    have := heq (I.1.orderEmbOfFin I.2)
    rw [hD] at this
    refine this.trans ?_
    congr 2
    rw [n2, lad_ratio hk hnD, yangE]; ring

/-- **Even `K`, every `N` and `M`**: the value `fF k ⌊(N-K)/2⌋ ⌊(M-N)/2⌋` is an eigenvalue. -/
theorem attained_even_all {k N : ℕ} (hkN : 2 * k ≤ N) (hNM : N ≤ Fintype.card ι) :
    fF k ((N - 2 * k) / 2) ((Fintype.card ι - N) / 2) ∈ eigs ι (2 * k) N := by
  rcases Nat.even_or_odd' N with ⟨n, rfl | rfl⟩
  · -- `n` pairs among `⌊M/2⌋`
    set D := Fintype.card ι / 2 with hD
    have hle : Fintype.card (Fin D ⊕ Fin D) ≤ Fintype.card ι := by simp; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    have e : fF k ((2 * n - 2 * k) / 2) ((Fintype.card ι - 2 * n) / 2) = yangE k n D := by
      rw [fF_yangE (by omega) (by omega), show (2 * n - 2 * k) / 2 = n - k by omega,
        show (Fintype.card ι - 2 * n) / 2 = D - n by omega]
    rw [e]
    refine attained_even_of (by omega) (by omega) f.injective (x₀ := vacuum)
      (sec_zero_of_kill fun p => vac_ann.a_omega _) (by rw [vac_ann.norm, one_pow]) ?_ fun t => ?_
    · have := sec_pst' car_ann f (vac_ann (ι := ι)).sec n
      have e : (0 : ℝ) + 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rwa [e] at this
    · exact even_eq car_ann vac_ann f.injective (by omega) (by rw [Fintype.card_fin]; omega) t
  · -- one filled orbital and `n` pairs among `⌊(M-1)/2⌋`
    set D := (Fintype.card ι - 1) / 2 with hD
    have hle : Fintype.card ((Fin D ⊕ Fin D) ⊕ Unit) ≤ Fintype.card ι := by simp; omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle
    let f : Fin D ⊕ Fin D → ι := fun p => g (Sum.inl p)
    have hf : Function.Injective f := fun p q hpq => Sum.inl_injective (g.injective hpq)
    let x : ι := g (Sum.inr ())
    have hx : ∀ p, x ≠ f p := fun p h => by have := g.injective h; simp at this
    have e : fF k ((2 * n + 1 - 2 * k) / 2) ((Fintype.card ι - (2 * n + 1)) / 2) = yangE k n D := by
      rw [fF_yangE (by omega) (by omega), show (2 * n + 1 - 2 * k) / 2 = n - k by omega,
        show (Fintype.card ι - (2 * n + 1)) / 2 = D - n by omega]
    rw [e]
    refine attained_even_of (by omega) (by omega) hf (x₀ := (star (ann x)) vacuum)
      (sec_zero_of_kill fun p => ?_) ?_ ?_ fun t => ?_
    · rw [Function.comp_apply, ap_car car_ann (Ne.symm (hx p)), vac_ann.a_omega, map_zero, neg_zero]
    · rw [norm_star_a_kill car_ann (vac_ann.a_omega x), vac_ann.norm, one_pow]
    · have := sec_pst' car_ann f ((vac_ann (ι := ι)).sec.low (low_a car_ann x).star) n
      have e : (0 - -1 : ℝ) + 2 * (n : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [e] at this
    · exact even_eq_filled car_ann vac_ann hf hx (by omega) (by rw [Fintype.card_fin]; omega) t

/-- **`K = 2` for every `N` and every `M`**, of either parity: the greatest eigenvalue of a two-particle reduced
density matrix of `N` fermions in `M` orbitals is `⌊N/2⌋ (⌊(M-N)/2⌋ + 1) / (⌊N/2⌋ + ⌊(M-N)/2⌋)`. -/
theorem two_all {N : ℕ} (hN : 2 ≤ N) (hNM : N ≤ Fintype.card ι) :
    IsGreatest (eigs ι 2 N) (((N / 2 : ℕ) : ℝ) * (((Fintype.card ι - N) / 2 : ℕ) + 1)
      / ((N / 2 : ℕ) + ((Fintype.card ι - N) / 2 : ℕ))) := by
  have e : ((N / 2 : ℕ) : ℝ) * (((Fintype.card ι - N) / 2 : ℕ) + 1) / ((N / 2 : ℕ) + ((Fintype.card ι - N) / 2 : ℕ))
      = fF 1 ((N - 2) / 2) ((Fintype.card ι - N) / 2) := by
    have h1 : ((N / 2 : ℕ) : ℝ) = (((N - 2) / 2 : ℕ) : ℝ) + 1 := by
      have : N / 2 = (N - 2) / 2 + 1 := by omega
      rw [this]; push_cast; ring
    rw [fF_one, h1]; congr 1; ring
  rw [e]
  refine ⟨attained_even_all (k := 1) (by omega) hNM, fun l hl => ?_⟩
  have h2 := bdN_two_all (Fintype.card ι) (a := (ann : ι → (Fk ι →ₗ[ℂ] Fk ι))) car_ann rfl (N - 2)
    (Fintype.card ι - N) (by omega)
  rw [show 2 + (N - 2) = N by omega] at h2
  exact eig_le (fF_pos _ _ _).le h2 hl

end YangRDM
