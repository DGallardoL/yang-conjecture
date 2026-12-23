import YangRDM.Main

/-!
# All parities: the three legs `K`, `N - K`, `M - N`

* `attained_all`: for all `K ≤ N ≤ M`, of any parity, `fF ⌊K/2⌋ ⌊(N-K)/2⌋ ⌊(M-N)/2⌋` is an eigenvalue of `γ^(K)` for
  some state.
* `bdN_of_top`: a bound for `N + 1` particles in `M + 1` orbitals holds for `N` particles in `M` orbitals.
* `yang_legs`: this value is the greatest eigenvalue if one of the numbers `K`, `N - K`, `M - N` is at most `2`, or if
  one of them is `3` and the two others are not both odd, or if one of them is `4` and the two others are even.
* `three_all`: the greatest eigenvalue for `K = 3` when `N` is odd or `M` is even.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

/-! ### pair states for odd `K` -/

section abstract
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {a : ι → (H →ₗ[ℂ] H)} {K : ℕ} {Ω : H}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the eigenvalue equation for `n` uniform pairs and one filled orbital `x`, odd degree -/
theorem odd_eq_filled (h : CAR a) (w : Vac a Ω) {f : κ ⊕ κ → ι} (hf : Function.Injective f) {x : ι}
    (hx : ∀ p, x ≠ f p) {n k : ℕ} (hk : k ≤ n) (hn : n ≤ Fintype.card κ) (t : Fin (2 * k + 1) → ι) :
    ⟪mon a t (pst (a ∘ f) ((star (a x)) Ω) n), (a x * pairOp (a ∘ f) ^ k) (pst (a ∘ f) ((star (a x)) Ω) n)⟫
      = ((lad (Fintype.card κ) (n - k) k * lad (Fintype.card κ) k (n - k) : ℝ) : ℂ)
        * ⟪(star (a x * pairOp (a ∘ f) ^ k)) Ω, (star (mon a t)) Ω⟫ := by
  have hb := h.comp hf
  set x₀ := (star (a x)) Ω with hx₀
  have hs : Sec (a ∘ f) 0 x₀ := sec_zero_of_kill fun p => by
    rw [Function.comp_apply, hx₀, ap_car h (Ne.symm (hx p)), w.a_omega, map_zero, neg_zero]
  have e1 := pair_pow_pst hb hs (n - k) k (by omega)
  have e2 := pair_pow_pst hb hs k (n - k) (by omega)
  rw [Nat.sub_add_cancel hk] at e1
  rw [Nat.add_sub_cancel' hk] at e2
  have e3 : a x x₀ = Ω := by
    have c1 := congrArg (fun Z : H →ₗ[ℂ] H => Z Ω) (h.car x x)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, ite_true, one_apply_eq_self] at c1
    rwa [w.a_omega, map_zero, add_zero] at c1
  have e4 : (star (a x * pairOp (a ∘ f) ^ k)) Ω = pst (a ∘ f) x₀ k := by
    rw [star_mul, mul_apply_eq_comp, star_pow_pst]
  rw [mul_apply_eq_comp, e1, map_smul, a_pst h f hx, e3, inner_smul_right, ← inner_star_right, star_mon_pst h,
    ← star_pow_pst (a ∘ f) _ (n - k), inner_star_right, e2, inner_real_smul, e4]
  push_cast; ring

end abstract

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- the common part of the two attainment proofs for odd `K` -/
theorem attained_odd_of {k n D N : ℕ} (hk : k ≤ n) (hnD : n ≤ D) {f : Fin D ⊕ Fin D → ι}
    (hf : Function.Injective f) {x : ι} (hx : ∀ p, x ≠ f p) {x₀ : Fk ι}
    (hs : Sec ((ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) ∘ f) 0 x₀) (hx0 : ‖x₀‖ ^ 2 = 1)
    (hN : Sec (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) N (pst (ann ∘ f) x₀ n))
    (heq : ∀ t : Fin (2 * k + 1) → ι,
      inner ℂ (mon ann t (pst (ann ∘ f) x₀ n)) ((ann x * pairOp (ann ∘ f) ^ k) (pst (ann ∘ f) x₀ n))
      = ((lad (Fintype.card (Fin D)) (n - k) k * lad (Fintype.card (Fin D)) k (n - k) : ℝ) : ℂ)
        * inner ℂ ((star (ann x * pairOp ((ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) ∘ f) ^ k)) (vacuum : Fk ι))
            ((star (mon ann t)) vacuum)) :
    yangE k n D ∈ eigs ι (2 * k + 1) N := by
  set b : Fin D ⊕ Fin D → (Fk ι →ₗ[ℂ] Fk ι) := ann ∘ f with hbdef
  have hb : CAR b := car_ann.comp hf
  have hD : Fintype.card (Fin D) = D := Fintype.card_fin D
  have hs0 : Sec b 0 ((star (ann x)) (vacuum : Fk ι)) := sec_zero_of_kill fun p => by
    rw [hbdef, Function.comp_apply, ap_car car_ann (Ne.symm (hx p)), vac_ann.a_omega, map_zero, neg_zero]
  have hv : ‖(star (ann x)) (vacuum : Fk ι)‖ ^ 2 = 1 := by
    rw [norm_star_a_kill car_ann (vac_ann.a_omega x), vac_ann.norm, one_pow]
  have n0 : ‖pst b ((star (ann x)) (vacuum : Fk ι)) k‖ ^ 2 = lad D 0 k := by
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
  refine mem_eigs (Ψ := pst b x₀ n) (T := ann x * pairOp b ^ k) ?_ ((sec_iff N _).mp hN)
    ((isForm_pair_pow f k).cons x) ?_ fun I => ?_
  · intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at n2; linarith [mul_pos p2 p1]
  · rw [star_mul, mul_apply_eq_comp, star_pow_pst]
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at n0; linarith
  · rw [annI_eq]
    have := heq (I.1.orderEmbOfFin I.2)
    rw [hD] at this
    refine this.trans ?_
    congr 2
    rw [n2, lad_ratio hk hnD, yangE]; ring

/-- **Odd `K`, every `N` and `M`**: the value `fF k ⌊(N-K)/2⌋ ⌊(M-N)/2⌋` is an eigenvalue. -/
theorem attained_odd_all {k N : ℕ} (hkN : 2 * k + 1 ≤ N) (hNM : N ≤ Fintype.card ι) :
    fF k ((N - (2 * k + 1)) / 2) ((Fintype.card ι - N) / 2) ∈ eigs ι (2 * k + 1) N := by
  rcases Nat.even_or_odd' N with ⟨n, rfl | rfl⟩
  · -- two filled orbitals and `n - 1` pairs among `⌊(M-2)/2⌋`
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    set D := (Fintype.card ι - 2) / 2 with hD
    have hle : Fintype.card ((Fin D ⊕ Fin D) ⊕ Bool) ≤ Fintype.card ι := by simp; omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle
    let f : Fin D ⊕ Fin D → ι := fun p => g (Sum.inl p)
    have hf : Function.Injective f := fun p q hpq => Sum.inl_injective (g.injective hpq)
    let x : ι := g (Sum.inr true)
    let y : ι := g (Sum.inr false)
    have hxy : x ≠ y := fun h => by have := g.injective h; simp at this
    have hx : ∀ p, x ≠ f p := fun p h => by have := g.injective h; simp at this
    have hy : ∀ p, y ≠ f p := fun p h => by have := g.injective h; simp at this
    have e : fF k ((2 * (n + 1) - (2 * k + 1)) / 2) ((Fintype.card ι - 2 * (n + 1)) / 2) = yangE k n D := by
      rw [fF_yangE (by omega) (by omega), show (2 * (n + 1) - (2 * k + 1)) / 2 = n - k by omega,
        show (Fintype.card ι - 2 * (n + 1)) / 2 = D - n by omega]
    rw [e]
    refine attained_odd_of (by omega) (by omega) hf hx (x₀ := (star (ann x)) ((star (ann y)) vacuum))
      (sec_zero_of_kill fun p => ?_) ?_ ?_ fun t => ?_
    · rw [Function.comp_apply, ap_car car_ann (Ne.symm (hx p)), ap_car car_ann (Ne.symm (hy p)), vac_ann.a_omega]
      simp
    · rw [norm_star_a_kill car_ann (by rw [ap_car car_ann hxy, vac_ann.a_omega]; simp),
        norm_star_a_kill car_ann (vac_ann.a_omega y), vac_ann.norm, one_pow]
    · have := sec_pst' car_ann f (((vac_ann (ι := ι)).sec.low (low_a car_ann y).star).low (low_a car_ann x).star) n
      have e : (0 - -1 - -1 : ℝ) + 2 * (n : ℝ) = ((2 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
      rwa [e] at this
    · exact odd_eq car_ann vac_ann hf hxy hx hy (by omega) (by rw [Fintype.card_fin]; omega) t
  · -- one filled orbital and `n` pairs among `⌊(M-1)/2⌋`
    set D := (Fintype.card ι - 1) / 2 with hD
    have hle : Fintype.card ((Fin D ⊕ Fin D) ⊕ Unit) ≤ Fintype.card ι := by simp; omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle
    let f : Fin D ⊕ Fin D → ι := fun p => g (Sum.inl p)
    have hf : Function.Injective f := fun p q hpq => Sum.inl_injective (g.injective hpq)
    let x : ι := g (Sum.inr ())
    have hx : ∀ p, x ≠ f p := fun p h => by have := g.injective h; simp at this
    have e : fF k ((2 * n + 1 - (2 * k + 1)) / 2) ((Fintype.card ι - (2 * n + 1)) / 2) = yangE k n D := by
      rw [fF_yangE (by omega) (by omega), show (2 * n + 1 - (2 * k + 1)) / 2 = n - k by omega,
        show (Fintype.card ι - (2 * n + 1)) / 2 = D - n by omega]
    rw [e]
    refine attained_odd_of (by omega) (by omega) hf hx (x₀ := (star (ann x)) vacuum)
      (sec_zero_of_kill fun p => ?_) ?_ ?_ fun t => ?_
    · rw [Function.comp_apply, ap_car car_ann (Ne.symm (hx p)), vac_ann.a_omega, map_zero, neg_zero]
    · rw [norm_star_a_kill car_ann (vac_ann.a_omega x), vac_ann.norm, one_pow]
    · have := sec_pst' car_ann f ((vac_ann (ι := ι)).sec.low (low_a car_ann x).star) n
      have e : (0 - -1 : ℝ) + 2 * (n : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [e] at this
    · exact odd_eq_filled car_ann vac_ann hf hx (by omega) (by rw [Fintype.card_fin]; omega) t

/-- **Lower bound for all `K ≤ N ≤ M`, of any parity.** -/
theorem attained_all {K N : ℕ} (hK : K ≤ N) (hNM : N ≤ Fintype.card ι) :
    fF (K / 2) ((N - K) / 2) ((Fintype.card ι - N) / 2) ∈ eigs ι K N := by
  rcases Nat.even_or_odd' K with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega]; exact attained_even_all hK hNM
  · rw [show (2 * k + 1) / 2 = k by omega]; exact attained_odd_all hK hNM

/-! ### one more orbital, filled -/

/-- the inclusion of the old orbitals -/
def inc : ι ↪ WithTop ι := ⟨WithTop.some, WithTop.coe_injective⟩

theorem inc_apply (i : ι) : inc i = (i : WithTop ι) := rfl

/-- the occupied orbitals other than the new one -/
def dn (S : Finset (WithTop ι)) : Finset ι := univ.filter fun i => (i : WithTop ι) ∈ S

theorem mem_dn {S : Finset (WithTop ι)} {i : ι} : i ∈ dn S ↔ (i : WithTop ι) ∈ S := by simp [dn]

/-- add the new orbital -/
def up (T : Finset ι) : Finset (WithTop ι) := insert ⊤ (T.map inc)

theorem dn_up (T : Finset ι) : dn (up T) = T := by
  ext i; simp [mem_dn, up, inc_apply]

theorem up_dn {S : Finset (WithTop ι)} (hS : ⊤ ∈ S) : up (dn S) = S := by
  ext x
  induction x using WithTop.recTopCoe with
  | top => simp [up, hS]
  | coe i => simp [up, mem_dn, inc_apply]

theorem card_dn {S : Finset (WithTop ι)} (hS : ⊤ ∈ S) : S.card = (dn S).card + 1 := by
  conv_lhs => rw [← up_dn hS, up]
  rw [card_insert_of_notMem (by simp [inc_apply]), card_map]

theorem dn_insert (i : ι) (S : Finset (WithTop ι)) : dn (insert (i : WithTop ι) S) = insert i (dn S) := by
  ext j; simp [mem_dn]

theorem sg_dn (i : ι) (S : Finset (WithTop ι)) : sg (i : WithTop ι) S = sg i (dn S) := by
  have e : S.filter (· < (i : WithTop ι)) = ((dn S).filter (· < i)).map inc := by
    ext x
    induction x using WithTop.recTopCoe with
    | top => simp [inc_apply]
    | coe j => simp [mem_dn, inc_apply]
  unfold sg
  rw [e, card_map]

/-- `f ↦ f ∧ e_⊤` up to a sign: the new orbital is filled -/
noncomputable def addTop : Fk ι →ₗ[ℂ] Fk (WithTop ι) where
  toFun f := WithLp.toLp 2 fun S => if ⊤ ∈ S then f (dn S) else 0
  map_add' f g := by ext S; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' z f := by ext S; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem addTop_apply (f : Fk ι) (S : Finset (WithTop ι)) : addTop f S = if ⊤ ∈ S then f (dn S) else 0 := rfl

theorem ann_addTop (i : ι) (f : Fk ι) : ann (i : WithTop ι) (addTop f) = addTop (ann i f) := by
  ext S
  rw [ann_apply, addTop_apply, addTop_apply, ann_apply, dn_insert, sg_dn]
  have h1 : ⊤ ∈ insert (i : WithTop ι) S ↔ ⊤ ∈ S := by simp
  simp only [h1, mem_dn]
  split_ifs <;> simp

theorem norm_addTop (f : Fk ι) : ‖addTop f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have e : ∀ S : Finset (WithTop ι), ‖addTop f S‖ ^ 2 = if ⊤ ∈ S then ‖f (dn S)‖ ^ 2 else 0 := by
    intro S; rw [addTop_apply]; split_ifs <;> simp
  simp only [e]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun S _ => dn S) (fun T _ => up T) ?_ ?_ ?_ ?_ ?_
  · intro S _; exact mem_univ _
  · intro T _; simp [up]
  · intro S hS; exact up_dn (mem_filter.mp hS).2
  · intro T _; exact dn_up T
  · intro S _; rfl

theorem mon_addTop : ∀ {K : ℕ} (t : Fin K → ι) (f : Fk ι),
    mon ann (fun j => (t j : WithTop ι)) (addTop f) = addTop (mon ann t f) := by
  intro K
  induction K with
  | zero => intro t f; simp [mon_zero]
  | succ K ih =>
    intro t f
    have e : (fun j => (t j : WithTop ι)) = Fin.cons (t 0 : WithTop ι) (fun j => (Fin.tail t j : WithTop ι)) := by
      funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.tail]
    rw [e, mon_cons, mul_apply_eq_comp, ih, ann_addTop]
    conv_rhs => rw [← Fin.cons_self_tail t, mon_cons, mul_apply_eq_comp]

/-- **Monotonicity**: a bound for `N + 1` particles in `M + 1` orbitals holds for `N` particles in `M` orbitals. -/
theorem bdN_of_top {K N : ℕ} {C : ℝ}
    (hb : BdN (ann : WithTop ι → (Fk (WithTop ι) →ₗ[ℂ] Fk (WithTop ι))) K ((N + 1 : ℕ) : ℝ) C) :
    BdN (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) K (N : ℝ) C := by
  intro v Ψ hΨ
  let g : (Fin K → ι) → (Fin K → WithTop ι) := fun t j => (t j : WithTop ι)
  have hg : Function.Injective g := fun s t hst => by
    funext j; exact WithTop.coe_injective (congrFun hst j)
  let v' : (Fin K → WithTop ι) → ℂ := Function.extend g v 0
  have hv1 : ∀ t, v' (g t) = v t := fun t => hg.extend_apply v 0 t
  have hv2 : ∀ s, s ∉ Set.range g → v' s = 0 := fun s hs => by
    exact Function.extend_apply' v (0 : (Fin K → WithTop ι) → ℂ) s hs
  have h2 : nsqN v' = nsqN v := by
    unfold nsqN
    congr 1
    exact (Fintype.sum_of_injective g hg (fun t => ‖v t‖ ^ 2) (fun s => ‖v' s‖ ^ 2)
      (fun s hs => by rw [hv2 s hs]; simp) fun t => by rw [hv1]).symm
  have h3 : opN ann v' (addTop Ψ) = addTop (opN ann v Ψ) := by
    have e1 : opN (ann : WithTop ι → (Fk (WithTop ι) →ₗ[ℂ] Fk (WithTop ι))) v'
        = (1 / (K.factorial : ℂ)) • ∑ t : Fin K → ι, v t • mon ann (g t) := by
      unfold opN
      congr 1
      exact (Fintype.sum_of_injective g hg (fun t => v t • mon ann (g t)) (fun s => v' s • mon ann s)
        (fun s hs => by rw [hv2 s hs, zero_smul]) fun t => by rw [hv1]).symm
    rw [e1, opN]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mon_addTop]
  have h4 : Sec (ann : WithTop ι → (Fk (WithTop ι) →ₗ[ℂ] Fk (WithTop ι))) ((N + 1 : ℕ) : ℝ) (addTop Ψ) := by
    rw [sec_iff]
    intro S hS
    rw [addTop_apply]
    split_ifs with h
    · refine (sec_iff N Ψ).mp hΨ _ fun h' => hS ?_
      rw [card_dn h, h']
    · rfl
  have h5 := hb v' (addTop Ψ) h4
  rwa [h3, norm_addTop, norm_addTop, h2] at h5

/-! ### the three legs -/

/-- the bound for the legs `K`, `L`, `J`, for the annihilators and for the creators -/
def LegBd (ι : Type*) [Fintype ι] [LinearOrder ι] (K L J : ℕ) : Prop :=
  BdN (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) K ((K + L : ℕ) : ℝ) (fF (K / 2) (L / 2) (J / 2)) ∧
    BdN (fun i => star (ann i : Fk ι →ₗ[ℂ] Fk ι)) K ((K + L : ℕ) : ℝ) (fF (K / 2) (L / 2) (J / 2))

/-- exchange of the first two legs -/
theorem LegBd.swap {K L J : ℕ} (h : LegBd ι K L J) : LegBd ι L K J := by
  have h1 := BdN.swap car_ann vac_ann (fF_pos _ _ _).le h.1
  have h2 := BdN.swap (car_dual car_ann) vac_dual (fF_pos _ _ _).le h.2
  rw [add_comm K L, fF_swap12] at h1 h2
  exact ⟨h1, h2⟩

/-- exchange of the last two legs: particles become holes -/
theorem LegBd.holes {K L J : ℕ} (hcard : Fintype.card ι = K + L + J) (h : LegBd ι K J L) : LegBd ι K L J := by
  have e : (Fintype.card ι : ℝ) - ((K + J : ℕ) : ℝ) + K = ((K + L : ℕ) : ℝ) := by rw [hcard]; push_cast; ring
  have h1 := BdN.holes car_ann (fF_pos _ _ _).le h.2
  have h2 := BdN.holes (a := fun i => star (ann i : Fk ι →ₗ[ℂ] Fk ι)) (car_dual car_ann) (fF_pos _ _ _).le
    (by simpa only [star_star] using h.1)
  rw [e, fF_swap23] at h1 h2
  exact ⟨h1, h2⟩

/-- the cases that are known for the first leg -/
def Known (K L J : ℕ) : Prop := K ≤ 2 ∨ (K = 3 ∧ (Even L ∨ Even J)) ∨ (K = 4 ∧ Even L ∧ Even J)

theorem fF_zero (b c : ℕ) : fF 0 b c = 1 := by
  have h1 : ((b.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  have h2 : ((c.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
  have h3 : (((b + c).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (b + c).factorial_ne_zero
  unfold fF
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
  field_simp

/-- `K = 3` with `L` odd and `J` even, for any family with a vacuum -/
theorem three_even {a : ι → (Fk ι →ₗ[ℂ] Fk ι)} {Ω : Fk ι} (h : CAR a) (w : Vac a Ω) {L J : ℕ}
    (hcard : Fintype.card ι = 3 + L + J) (hL : Odd L) (hJ : Even J) :
    BdN a 3 ((3 + L : ℕ) : ℝ) (fF 1 (L / 2) (J / 2)) := by
  obtain ⟨l, rfl⟩ := hL
  obtain ⟨j, rfl⟩ := hJ
  have h1 := yang_bd_three h w (n := l + 2) (m := l + 2 + j) (by omega) (by omega) (by omega)
  rw [fF_yangO (by omega) (by omega), show l + 2 - 1 - 1 = l by omega, show l + 2 + j - (l + 2) = j by omega] at h1
  rw [show (2 * l + 1) / 2 = l by omega, show (j + j) / 2 = j by omega,
    show ((3 + (2 * l + 1) : ℕ) : ℝ) = 2 * ((l + 2 : ℕ) : ℝ) by push_cast; ring]
  exact h1

/-- `K = 3` with `L` and `J` even -/
theorem three_odd {L J : ℕ} (hcard : Fintype.card ι = 3 + L + J) (hL : Even L) (hJ : Even J) :
    BdN (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) 3 ((3 + L : ℕ) : ℝ) (fF 1 (L / 2) (J / 2)) := by
  have hcard' : Fintype.card (WithTop ι) = 3 + (L + 1) + J := by
    have : Fintype.card (WithTop ι) = Fintype.card ι + 1 := Fintype.card_option
    omega
  have h1 := three_even (ι := WithTop ι) car_ann vac_ann hcard' hL.add_one hJ
  rw [show (L + 1) / 2 = L / 2 by obtain ⟨l, rfl⟩ := hL; omega] at h1
  exact bdN_of_top h1

theorem legBd_of_known {K L J : ℕ} (hcard : Fintype.card ι = K + L + J) (h : Known K L J) : LegBd ι K L J := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, hL, hJ⟩
  · interval_cases K
    · constructor <;> · rw [fF_zero, Nat.zero_add]; exact bdN_zero
    · constructor
      · rw [show 1 / 2 = 0 by rfl, fF_zero]; exact bdN_one car_ann
      · rw [show 1 / 2 = 0 by rfl, fF_zero]; exact bdN_one (car_dual car_ann)
    · exact ⟨bdN_two_all _ car_ann rfl L J hcard.symm, bdN_two_all _ (car_dual car_ann) rfl L J hcard.symm⟩
  · rcases Nat.even_or_odd L with hL | hL <;> rcases Nat.even_or_odd J with hJ | hJ
    · refine ⟨three_odd hcard hL hJ, ?_⟩
      have e : (Fintype.card ι : ℝ) - ((3 + J : ℕ) : ℝ) + (3 : ℕ) = ((3 + L : ℕ) : ℝ) := by rw [hcard]; push_cast; ring
      have h2 := BdN.holes (a := fun i => star (ann i : Fk ι →ₗ[ℂ] Fk ι)) (car_dual car_ann) (fF_pos _ _ _).le
        (by simpa only [star_star] using three_odd (ι := ι) (by omega) hJ hL)
      rw [e, fF_swap23] at h2
      exact h2
    · exact LegBd.holes hcard ⟨three_even car_ann vac_ann (by omega) hJ hL,
        three_even (car_dual car_ann) vac_dual (by omega) hJ hL⟩
    · exact ⟨three_even car_ann vac_ann hcard hL hJ, three_even (car_dual car_ann) vac_dual hcard hL hJ⟩
    · exact absurd h (by simp [Nat.not_even_iff_odd, hL, hJ])
  · obtain ⟨l, rfl⟩ := hL
    obtain ⟨j, rfl⟩ := hJ
    have e : ((4 + (l + l) : ℕ) : ℝ) = 2 * ((l + 2 : ℕ) : ℝ) := by push_cast; ring
    have hc : Fintype.card ι = 2 * (l + 2 + j) := by omega
    have e2 : fF (4 / 2) ((l + l) / 2) ((j + j) / 2) = yangE 2 (l + 2) (l + 2 + j) := by
      rw [fF_yangE (by omega) (by omega)]; congr 1 <;> omega
    rw [LegBd, e, e2]
    exact ⟨yang_bd_four car_ann vac_ann hc (by omega) (by omega) (by omega),
      yang_bd_four (car_dual car_ann) vac_dual hc (by omega) (by omega) (by omega)⟩

/-- **The maximum in terms of the three legs `K`, `L = N - K`, `J = M - N`, of any parity.** If one leg is at most `2`,
or one leg is `3` and the two others are not both odd, or one leg is `4` and the two others are even, then the greatest
eigenvalue of a `K`-particle reduced density matrix is `fF ⌊K/2⌋ ⌊L/2⌋ ⌊J/2⌋`. -/
theorem yang_legs {K L J : ℕ} (hcard : Fintype.card ι = K + L + J)
    (h : Known K L J ∨ Known L K J ∨ Known J K L) :
    IsGreatest (eigs ι K (K + L)) (fF (K / 2) (L / 2) (J / 2)) := by
  have hb : LegBd ι K L J := by
    rcases h with h | h | h
    · exact legBd_of_known hcard h
    · exact (legBd_of_known (by omega) h).swap
    · exact (legBd_of_known (by omega) h).swap.holes hcard
  refine ⟨?_, fun l hl => eig_le (fF_pos _ _ _).le hb.1 hl⟩
  have h1 := attained_all (ι := ι) (K := K) (N := K + L) (by omega) (by omega)
  rwa [show K + L - K = L by omega, show Fintype.card ι - (K + L) = J by omega] at h1

/-! ### `K = 3` -/

/-- **`K = 3`, all `N` and `M` except `N` even with `M` odd**: the greatest eigenvalue of a three-particle reduced
density matrix is `⌊(N-1)/2⌋ (⌊(M-N)/2⌋ + 1) / (⌊(N-1)/2⌋ + ⌊(M-N)/2⌋)`. -/
theorem three_all {N : ℕ} (hN : 3 ≤ N) (hNM : N ≤ Fintype.card ι) (hpar : Odd N ∨ Even (Fintype.card ι)) :
    IsGreatest (eigs ι 3 N) ((((N - 1) / 2 : ℕ) : ℝ) * (((Fintype.card ι - N) / 2 : ℕ) + 1)
      / (((N - 1) / 2 : ℕ) + ((Fintype.card ι - N) / 2 : ℕ))) := by
  have e : (((N - 1) / 2 : ℕ) : ℝ) * (((Fintype.card ι - N) / 2 : ℕ) + 1)
      / (((N - 1) / 2 : ℕ) + ((Fintype.card ι - N) / 2 : ℕ)) = fF (3 / 2) ((N - 3) / 2) ((Fintype.card ι - N) / 2) := by
    have h1 : (((N - 1) / 2 : ℕ) : ℝ) = (((N - 3) / 2 : ℕ) : ℝ) + 1 := by
      have : (N - 1) / 2 = (N - 3) / 2 + 1 := by omega
      rw [this]; push_cast; ring
    rw [show 3 / 2 = 1 by rfl, fF_one, h1]; congr 1; ring
  have h2 := yang_legs (ι := ι) (K := 3) (L := N - 3) (J := Fintype.card ι - N) (by omega)
    (Or.inl (Or.inr (Or.inl ⟨rfl, by
      rcases Nat.even_or_odd (N - 3) with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        have hN' : Even N := by obtain ⟨r, hr⟩ := h; exact ⟨r + 2, by omega⟩
        exact (Nat.even_sub hNM).mpr ⟨fun _ => hN', fun _ => hpar.resolve_left (Nat.not_odd_iff_even.mpr hN')⟩⟩)))
  rw [e]
  rwa [show 3 + (N - 3) = N by omega] at h2

end YangRDM
