import YangRDM.Rdm

/-!
# Yang's states attain Yang's value for every `K ≤ N`

For even `K` the state is `n` uniform pairs on `m` pair modes. For odd `K` it is `n - 1` uniform pairs
on `m - 1` pair modes with the last pair mode filled.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

section abstract
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {a : ι → (H →ₗ[ℂ] H)} {K : ℕ} {Ω : H}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem CAR.comp (h : CAR a) {f : κ' → ι} (hf : Function.Injective f) : CAR (a ∘ f) where
  anti i j := h.anti _ _
  car i j := by
    have := h.car (f i) (f j)
    simp only [Function.comp_apply, this, hf.eq_iff]

theorem isForm_pair_mul (f : κ ⊕ κ → ι) {X : H →ₗ[ℂ] H} (hX : IsForm a K X) :
    IsForm a (K + 2) (pairOp (a ∘ f) * X) := by
  rw [pairOp, Finset.sum_mul]
  refine IsForm.sum _ fun p _ => ?_
  rw [mul_assoc]
  exact (hX.cons _).cons _

theorem isForm_pair_pow (f : κ ⊕ κ → ι) : ∀ k : ℕ, IsForm a (2 * k) (pairOp (a ∘ f) ^ k) := by
  intro k
  induction k with
  | zero => rw [pow_zero]; exact isForm_one
  | succ k ih => rw [pow_succ']; exact isForm_pair_mul f ih

theorem comm_a_pair (h : CAR a) (f : κ ⊕ κ → ι) (i : ι) : Commute (a i) (pairOp (a ∘ f)) := by
  unfold pairOp
  refine Commute.sum_right _ _ _ fun p _ => ?_
  change a i * (a (f (Sum.inr p)) * a (f (Sum.inl p))) = a (f (Sum.inr p)) * a (f (Sum.inl p)) * a i
  rw [← mul_assoc, h.swap i (f (Sum.inr p)), neg_mul, mul_assoc, h.swap i (f (Sum.inl p)), mul_neg, neg_neg,
    mul_assoc]

theorem comm_mon_pair (h : CAR a) (f : κ ⊕ κ → ι) : ∀ {K : ℕ} (t : Fin K → ι),
    Commute (mon a t) (pairOp (a ∘ f)) := by
  intro K
  induction K with
  | zero => intro t; rw [mon_zero]; exact Commute.one_left _
  | succ K ih =>
    intro t
    rw [← Fin.cons_self_tail t, mon_cons]
    exact (comm_a_pair h f _).mul_left (ih _)

/-- creators of pairs commute with any product of creators -/
theorem star_mon_pst (h : CAR a) (f : κ ⊕ κ → ι) (t : Fin K → ι) (j : ℕ) (x : H) :
    (star (mon a t)) (pst (a ∘ f) x j) = pst (a ∘ f) ((star (mon a t)) x) j := by
  have e1 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) x) ((comm_mon_pair h f t).pow_right j).eq
  simp only [star_mul, star_pow, mul_apply_eq_comp] at e1
  exact e1.symm

/-- an annihilator outside the paired orbitals commutes with the creators of pairs -/
theorem comm_a_star_pair (h : CAR a) (f : κ ⊕ κ → ι) {i : ι} (hi : ∀ p, i ≠ f p) :
    Commute (a i) (star (pairOp (a ∘ f))) := by
  rw [star_pairOp]
  refine Commute.sum_right _ _ _ fun p _ => ?_
  change a i * (star (a (f (Sum.inl p))) * star (a (f (Sum.inr p))))
    = star (a (f (Sum.inl p))) * star (a (f (Sum.inr p))) * a i
  rw [← mul_assoc, h.swap' i, ite_eq_right (hi _), zero_sub, neg_mul, mul_assoc, h.swap' i,
    ite_eq_right (hi _), zero_sub, mul_neg, neg_neg, mul_assoc]

theorem a_pst (h : CAR a) (f : κ ⊕ κ → ι) {i : ι} (hi : ∀ p, i ≠ f p) (x : H) (j : ℕ) :
    a i (pst (a ∘ f) x j) = pst (a ∘ f) (a i x) j := by
  have e1 := congrArg (fun Z : H →ₗ[ℂ] H => Z x) ((comm_a_star_pair h f hi).pow_right j).eq
  simp only [mul_apply_eq_comp] at e1
  exact e1

theorem star_a_pst (h : CAR a) (f : κ ⊕ κ → ι) (i : ι) (x : H) (j : ℕ) :
    (star (a i)) (pst (a ∘ f) x j) = pst (a ∘ f) ((star (a i)) x) j := by
  have e1 := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) x) ((comm_a_pair h f i).pow_right j).eq
  simp only [star_mul, star_pow, mul_apply_eq_comp] at e1
  exact e1.symm

theorem star_pow_pst (b : κ ⊕ κ → (H →ₗ[ℂ] H)) (x : H) (k : ℕ) : (star (pairOp b ^ k)) x = pst b x k := by
  rw [star_pow]; rfl

theorem sec_pst' (h : CAR a) (f : κ ⊕ κ → ι) {N : ℝ} {x : H} (hx : Sec a N x) : ∀ j : ℕ,
    Sec a (N + 2 * j) (pst (a ∘ f) x j) := by
  have hl : Low a (pairOp (a ∘ f)) 2 := by
    have := Low.sum (a := a) univ fun p _ => (low_a h (f (Sum.inr p : κ ⊕ κ))).mul (low_a h (f (Sum.inl p)))
    norm_num at this
    exact this
  intro j
  induction j with
  | zero => simpa [pst] using hx
  | succ j ih =>
    rw [pst_succ]
    have := ih.low hl.star
    have e : N + 2 * (j : ℝ) - -2 = N + 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rwa [e] at this

theorem sec_zero_of_kill {b : κ' → (H →ₗ[ℂ] H)} {x : H} (hx : ∀ p, b p x = 0) : Sec b 0 x := by
  unfold Sec num
  simp [LinearMap.sum_apply, hx]

theorem inner_real_smul (r : ℝ) (x y : H) : ⟪((r : ℝ) : ℂ) • x, y⟫ = (r : ℂ) * ⟪x, y⟫ := by
  rw [inner_smul_left, Complex.conj_ofReal]

/-- the eigenvalue equation for `n` uniform pairs -/
theorem even_eq (h : CAR a) (w : Vac a Ω) {f : κ ⊕ κ → ι} (hf : Function.Injective f) {n k : ℕ} (hk : k ≤ n)
    (hn : n ≤ Fintype.card κ) (t : Fin (2 * k) → ι) :
    ⟪mon a t (pst (a ∘ f) Ω n), (pairOp (a ∘ f) ^ k) (pst (a ∘ f) Ω n)⟫
      = ((lad (Fintype.card κ) (n - k) k * lad (Fintype.card κ) k (n - k) : ℝ) : ℂ)
        * ⟪(star (pairOp (a ∘ f) ^ k)) Ω, (star (mon a t)) Ω⟫ := by
  have hb := h.comp hf
  have hs : Sec (a ∘ f) 0 Ω := sec_zero_of_kill fun p => w.a_omega _
  have e1 := pair_pow_pst hb hs (n - k) k (by omega)
  have e2 := pair_pow_pst hb hs k (n - k) (by omega)
  rw [Nat.sub_add_cancel hk] at e1
  rw [Nat.add_sub_cancel' hk] at e2
  rw [e1, inner_smul_right, ← inner_star_right, star_mon_pst h, ← star_pow_pst (a ∘ f) _ (n - k),
    inner_star_right, e2, inner_real_smul, star_pow_pst]
  push_cast; ring

/-- the eigenvalue equation for `n` uniform pairs and one filled pair mode `{x, y}` -/
theorem odd_eq (h : CAR a) (w : Vac a Ω) {f : κ ⊕ κ → ι} (hf : Function.Injective f) {x y : ι} (hxy : x ≠ y)
    (hx : ∀ p, x ≠ f p) (hy : ∀ p, y ≠ f p) {n k : ℕ} (hk : k ≤ n)
    (hn : n ≤ Fintype.card κ) (t : Fin (2 * k + 1) → ι) :
    ⟪mon a t (pst (a ∘ f) ((star (a x)) ((star (a y)) Ω)) n),
        (a x * pairOp (a ∘ f) ^ k) (pst (a ∘ f) ((star (a x)) ((star (a y)) Ω)) n)⟫
      = ((lad (Fintype.card κ) (n - k) k * lad (Fintype.card κ) k (n - k) : ℝ) : ℂ)
        * ⟪(star (a x * pairOp (a ∘ f) ^ k)) Ω, (star (mon a t)) Ω⟫ := by
  have hb := h.comp hf
  have sw : ∀ (i j : ι) (z : H), a i ((star (a j)) z) = (if i = j then z else 0) - (star (a j)) (a i z) := by
    intro i j z
    have := congrArg (fun Z : H →ₗ[ℂ] H => Z z) (h.swap' i j)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply] at this
    rw [this]; congr 1; split_ifs <;> simp
  set x₀ := (star (a x)) ((star (a y)) Ω) with hx₀
  have hs : Sec (a ∘ f) 0 x₀ := sec_zero_of_kill fun p => by
    simp only [Function.comp_apply, hx₀]
    rw [sw, sw, w.a_omega, ite_eq_right (Ne.symm (hx p)), ite_eq_right (Ne.symm (hy p))]
    simp
  have e1 := pair_pow_pst hb hs (n - k) k (by omega)
  have e2 := pair_pow_pst hb hs k (n - k) (by omega)
  rw [Nat.sub_add_cancel hk] at e1
  rw [Nat.add_sub_cancel' hk] at e2
  have e3 : a x x₀ = (star (a y)) Ω := by
    rw [hx₀, sw, sw, w.a_omega, ite_eq_left rfl, ite_eq_right hxy]; simp
  -- the vector `u = T^* Ω`
  have e4 : (star (a x * pairOp (a ∘ f) ^ k)) Ω = pst (a ∘ f) ((star (a x)) Ω) k := by
    rw [star_mul, mul_apply_eq_comp, star_pow_pst]
  have e5 : pst (a ∘ f) x₀ k = - (star (a y)) (pst (a ∘ f) ((star (a x)) Ω) k) := by
    have s1 : x₀ = - (star (a y)) ((star (a x)) Ω) := by
      have := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) Ω) (h.swap y x)
      simp only [star_mul, star_neg, mul_apply_eq_comp, LinearMap.neg_apply] at this
      exact this
    rw [star_a_pst h, s1]
    simp only [pst, map_neg]
  have e6 : (star (mon a t)) ((star (a y)) Ω) = - (star (a y)) ((star (mon a t)) Ω) := by
    have := congrArg (fun Z : H →ₗ[ℂ] H => (star Z) Ω) (a_mon h y t)
    simp only [star_mul, star_smul, mul_apply_eq_comp, LinearMap.smul_apply] at this
    rw [this]
    have hodd : ((-1 : ℂ)) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hodd]; simp
  have e7 : a y (pst (a ∘ f) ((star (a x)) Ω) k) = 0 := by
    rw [a_pst h f hy, sw, w.a_omega, ite_eq_right (Ne.symm hxy)]
    simp [pst]
  rw [mul_apply_eq_comp, e1, map_smul, a_pst h f hx, e3, inner_smul_right, ← inner_star_right, star_mon_pst h,
    ← star_pow_pst (a ∘ f) _ (n - k), inner_star_right, e2, inner_real_smul, e4, e5, e6, inner_neg_neg,
    inner_star_right, sw, e7, ite_eq_left rfl, map_zero, sub_zero]
  push_cast; ring

end abstract

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem norm_star_a_kill {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {a : ι → (H →ₗ[ℂ] H)} (h : CAR a) {i : ι} {x : H}
    (hx : a i x = 0) : ‖(star (a i)) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have := norm_a_add h i x
  rw [hx, norm_zero] at this
  linarith

/-- `K = 2 k`: Yang's value is an eigenvalue. -/
theorem attained_even {k n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hk : k ≤ n) (hnm : n ≤ m) :
    yangE k n m ∈ eigs ι (2 * k) (2 * n) := by
  let g : (Fin m ⊕ Fin m) ≃ ι := Fintype.equivOfCardEq (by simp [hcard]; ring)
  let b : Fin m ⊕ Fin m → (Fk ι →ₗ[ℂ] Fk ι) := ann ∘ g
  have hb : CAR b := car_ann.comp g.injective
  have hs : Sec b 0 (vacuum : Fk ι) := sec_zero_of_kill fun p => vac_ann.a_omega _
  have hD : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hv : ‖(vacuum : Fk ι)‖ = 1 := vac_ann.norm
  have n1 : ‖pst b (vacuum : Fk ι) k‖ ^ 2 = lad m 0 k := by
    have := norm_pst hb hs 0 k (by rw [hD]; omega)
    rw [hD, Nat.zero_add] at this
    rw [this]; simp [pst, hv]
  have n2 : ‖pst b (vacuum : Fk ι) n‖ ^ 2 = lad m k (n - k) * lad m 0 k := by
    have := norm_pst hb hs k (n - k) (by rw [hD]; omega)
    rw [hD, Nat.add_sub_cancel' hk] at this
    rw [this, n1]
  have p1 : 0 < lad m 0 k := lad_pos (by omega)
  have p2 : 0 < lad m k (n - k) := lad_pos (by omega)
  refine mem_eigs (Ψ := pst b vacuum n) (T := pairOp b ^ k) ?_ ?_ (isForm_pair_pow g k) ?_ fun I => ?_
  · intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at n2; linarith [mul_pos p2 p1]
  · rw [← sec_iff]
    have := sec_pst' car_ann g (vac_ann (ι := ι)).sec n
    have e : (0 : ℝ) + 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rwa [e] at this
  · rw [star_pow_pst]; intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at n1; linarith
  · rw [annI_eq]
    have := even_eq car_ann vac_ann g.injective hk (by rw [hD]; exact hnm) (I.1.orderEmbOfFin I.2)
    rw [hD] at this
    refine this.trans ?_
    congr 2
    rw [n2, lad_ratio hk hnm, yangE]; ring

/-- `K = 2 k + 1`: Yang's value is an eigenvalue. -/
theorem attained_odd {k n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hk : k + 1 ≤ n) (hnm : n ≤ m) :
    yangO k n m ∈ eigs ι (2 * k + 1) (2 * n) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk : k ≤ n := by omega
  have hnm : n ≤ m := by omega
  let g : ((Fin m ⊕ Fin m) ⊕ Bool) ≃ ι := Fintype.equivOfCardEq (by simp [hcard]; ring)
  let f : Fin m ⊕ Fin m → ι := fun p => g (Sum.inl p)
  have hf : Function.Injective f := fun p q hpq => Sum.inl_injective (g.injective hpq)
  let x : ι := g (Sum.inr true)
  let y : ι := g (Sum.inr false)
  have hxy : x ≠ y := fun h => by have := g.injective h; simp at this
  have hx : ∀ p, x ≠ f p := fun p h => by have := g.injective h; simp at this
  have hy : ∀ p, y ≠ f p := fun p h => by have := g.injective h; simp at this
  let b : Fin m ⊕ Fin m → (Fk ι →ₗ[ℂ] Fk ι) := ann ∘ f
  have hb : CAR b := car_ann.comp hf
  have hD : Fintype.card (Fin m) = m := Fintype.card_fin m
  have sw : ∀ (i j : ι) (z : Fk ι), i ≠ j → ann i ((star (ann j)) z) = - (star (ann j)) (ann i z) := by
    intro i j z hij
    have := congrArg (fun Z : Fk ι →ₗ[ℂ] Fk ι => Z z) (car_ann.swap' i j)
    simp only [mul_apply_eq_comp, hij, ite_false, zero_sub] at this
    exact this
  let x₀ : Fk ι := (star (ann x)) ((star (ann y)) vacuum)
  have hs : Sec b 0 x₀ := sec_zero_of_kill fun p => by
    change ann (f p) ((star (ann x)) ((star (ann y)) vacuum)) = 0
    rw [sw _ _ _ (Ne.symm (hx p)), sw _ _ _ (Ne.symm (hy p)), vac_ann.a_omega]; simp
  have hx0 : ‖x₀‖ ^ 2 = 1 := by
    change ‖(star (ann x)) ((star (ann y)) vacuum)‖ ^ 2 = 1
    rw [norm_star_a_kill car_ann (by rw [sw _ _ _ hxy, vac_ann.a_omega]; simp),
      norm_star_a_kill car_ann (vac_ann.a_omega y), vac_ann.norm, one_pow]
  have n1 : ‖pst b x₀ k‖ ^ 2 = lad m 0 k := by
    have := norm_pst hb hs 0 k (by rw [hD]; omega)
    rw [hD, Nat.zero_add] at this
    rw [this]; simp [pst, hx0]
  have n2 : ‖pst b x₀ n‖ ^ 2 = lad m k (n - k) * lad m 0 k := by
    have := norm_pst hb hs k (n - k) (by rw [hD]; omega)
    rw [hD, Nat.add_sub_cancel' hk] at this
    rw [this, n1]
  have p1 : 0 < lad m 0 k := lad_pos (by omega)
  have p2 : 0 < lad m k (n - k) := lad_pos (by omega)
  refine mem_eigs (Ψ := pst b x₀ n) (T := ann x * pairOp b ^ k) ?_ ?_ ((isForm_pair_pow f k).cons x) ?_ fun I => ?_
  · intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at n2; linarith [mul_pos p2 p1]
  · rw [← sec_iff]
    have hs0 : Sec ann (0 - -1 - -1) x₀ :=
      ((vac_ann (ι := ι)).sec.low (low_a car_ann y).star).low (low_a car_ann x).star
    have := sec_pst' car_ann f hs0 n
    have e : (0 - -1 - -1 : ℝ) + 2 * (n : ℝ) = ((2 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
    rwa [e] at this
  · -- `T^* Ω` has norm `lad m 0 k`
    rw [star_mul, mul_apply_eq_comp, star_pow_pst]
    have hs' : Sec b 0 ((star (ann x)) (vacuum : Fk ι)) := sec_zero_of_kill fun p => by
      change ann (f p) ((star (ann x)) vacuum) = 0
      rw [sw _ _ _ (Ne.symm (hx p)), vac_ann.a_omega]; simp
    have n3 := norm_pst hb hs' 0 k (by rw [hD]; omega)
    rw [hD, Nat.zero_add] at n3
    have n4 : ‖pst b ((star (ann x)) (vacuum : Fk ι)) 0‖ ^ 2 = 1 := by
      change ‖(star (ann x)) (vacuum : Fk ι)‖ ^ 2 = 1
      rw [norm_star_a_kill car_ann (vac_ann.a_omega x), vac_ann.norm, one_pow]
    rw [n4, mul_one] at n3
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at n3; linarith
  · rw [annI_eq]
    have := odd_eq car_ann vac_ann hf hxy hx hy hk (by rw [hD]; exact hnm) (I.1.orderEmbOfFin I.2)
    rw [hD] at this
    refine this.trans ?_
    congr 2
    rw [n2, lad_ratio hk hnm, yangO]
    rw [show n + 1 - 1 = n by omega, show m + 1 - 1 = m by omega, show m + 1 - (n + 1) = m - n by omega]
    ring

end YangRDM
