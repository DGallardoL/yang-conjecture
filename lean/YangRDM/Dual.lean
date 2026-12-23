import YangRDM.YangState

/-!
# Two symmetries

With `N = K + L` particles and `J` holes, the best constant depends symmetrically on `K`, `L`
(`BdN.swap`), and on `L`, `J` (`BdN.holes`, particle-hole duality).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

section abstract
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {a : ι → (H →ₗ[ℂ] H)} {K L : ℕ} {Ω : H}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem eq_zero_of_amp (w : Vac a Ω) (h : CAR a) : ∀ {L : ℕ} {z : H}, Sec a L z →
    (∀ t : Fin L → ι, ⟪Ω, mon a t z⟫ = 0) → z = 0 := by
  intro L
  induction L with
  | zero =>
    intro z hz h0
    have h1 := h0 default
    rw [mon_zero, one_apply_eq_self] at h1
    have h2 := w.norm_zero' (x := z) (by simpa using hz)
    rw [h1, norm_zero, zero_pow two_ne_zero] at h2
    exact norm_eq_zero.mp (by simpa using h2)
  | succ L ih =>
    intro z hz h0
    have h1 : ∀ i, a i z = 0 := by
      intro i
      refine ih ?_ fun t => ?_
      · have := hz.low (low_a h i)
        have e : ((L + 1 : ℕ) : ℝ) - 1 = L := by push_cast; ring
        rwa [e] at this
      · have := h0 (Fin.snoc t i)
        rwa [mon_snoc, mul_apply_eq_comp] at this
    have h2 := hz.sum_norm
    simp only [h1, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero] at h2
    have h3 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have h4 : ‖z‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2.symm with h5 | h5
      · exact absurd h5 h3.ne'
      · exact h5
    exact norm_eq_zero.mp (by simpa using h4)

/-- every vector with `L` particles is created from the vacuum by an `L`-body operator -/
theorem exists_form (w : Vac a Ω) (h : CAR a) {x : H} (hx : Sec a L x) :
    ∃ v : (Fin L → ι) → ℂ, Alt v ∧ (star (opN a v)) Ω = x := by
  let v : (Fin L → ι) → ℂ := fun t => (starRingEnd ℂ) ⟪Ω, mon a t x⟫
  have hv : Alt v := by
    intro t σ
    simp only [v]
    rw [mon_perm h, LinearMap.smul_apply, inner_smul_right, map_mul (starRingEnd ℂ)]
    congr 1
  refine ⟨v, hv, ?_⟩
  have hy : Sec a L ((star (opN a v)) Ω) := by
    have := w.sec.low (low_opN h v).star
    simpa using this
  have h0 := eq_zero_of_amp w h (hy.sub hx) fun t => by
    rw [map_sub, inner_sub_right, amp_gen h w hv]
    simp [v]
  exact sub_eq_zero.mp h0

theorem mon_opN (h : CAR a) (w : (Fin L → ι) → ℂ) : ∀ {K : ℕ} (t : Fin K → ι),
    mon a t * opN a w = ((-1 : ℂ) ^ (K * L)) • (opN a w * mon a t) := by
  intro K
  induction K with
  | zero => intro t; simp [mon_zero]
  | succ K ih =>
    intro t
    rw [← Fin.cons_self_tail t, mon_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, a_opN h, smul_mul_assoc,
      smul_smul, mul_assoc]
    congr 1
    rw [← pow_add]; congr 1; ring

theorem opN_comm (h : CAR a) (v : (Fin K → ι) → ℂ) (w : (Fin L → ι) → ℂ) :
    opN a v * opN a w = ((-1 : ℂ) ^ (K * L)) • (opN a w * opN a v) := by
  conv_lhs => rw [opN]
  conv_rhs => rw [opN.eq_def a v]
  simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, mon_opN h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [smul_smul]
  congr 1; ring

theorem norm_star_star (h : CAR a) (v : (Fin K → ι) → ℂ) (w : (Fin L → ι) → ℂ) (x : H) :
    ‖(star (opN a v)) ((star (opN a w)) x)‖ = ‖(star (opN a w)) ((star (opN a v)) x)‖ := by
  have := congrArg (fun Z : H →ₗ[ℂ] H => ‖(star Z) x‖) (opN_comm h w v)
  simp only [star_mul, star_smul, mul_apply_eq_comp, LinearMap.smul_apply, norm_smul, star_pow, star_neg,
    star_one, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
  exact this

/-- from the bound on the adjoints back to `BdN` -/
theorem BdN.of_adj (h : CAR a) {n C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (v : (Fin K → ι) → ℂ) (x : H), Sec a (n - K) x → ‖(star (opN a v)) x‖ ^ 2 ≤ C * nsqN v * ‖x‖ ^ 2) :
    BdN a K n C := by
  intro v Ψ hΨ
  set y := opN a v Ψ with hy
  have hs : Sec a (n - K) y := hΨ.low (low_opN h v)
  have hv := nsqN_nonneg v
  have h1 := hb v y hs
  have h2 : ‖y‖ ^ 2 ≤ ‖(star (opN a v)) y‖ * ‖Ψ‖ := by
    have e1 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪(star (opN a v)) y, Ψ⟫ := by rw [inner_star_left, ← hy, inner_self']
    have e2 := norm_inner_le_norm (𝕜 := ℂ) ((star (opN a v)) y) Ψ
    rwa [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e2
  by_cases h0 : ‖y‖ = 0
  · rw [h0, zero_pow two_ne_zero]; positivity
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  have h3 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (C * nsqN v * ‖Ψ‖ ^ 2) * ‖y‖ ^ 2 := by
    calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖(star (opN a v)) y‖ * ‖Ψ‖) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = ‖(star (opN a v)) y‖ ^ 2 * ‖Ψ‖ ^ 2 := by ring
      _ ≤ (C * nsqN v * ‖y‖ ^ 2) * ‖Ψ‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hpos

/-- **Exchange of the two factors**: a bound in degree `K` for `K + L` particles holds in degree `L`. -/
theorem BdN.swap (h : CAR a) (w : Vac a Ω) {C : ℝ} (hC : 0 ≤ C) (hb : BdN a K ((K + L : ℕ) : ℝ) C) :
    BdN a L ((K + L : ℕ) : ℝ) C := by
  refine BdN.of_adj h hC fun v x hx => ?_
  have eK : ((K + L : ℕ) : ℝ) - L = K := by push_cast; ring
  have eL : ((K + L : ℕ) : ℝ) - K = L := by push_cast; ring
  rw [eK] at hx
  obtain ⟨u, hu, rfl⟩ := exists_form w h hx
  have h1 : Sec a (((K + L : ℕ) : ℝ) - K) ((star (opN a v)) Ω) := by
    rw [eL]
    have := w.sec.low (low_opN h v).star
    simpa using this
  have h2 := hb.adj h hC u h1
  rw [norm_star_star h v u, norm_star_opN h w hu]
  have h3 : ‖(star (opN a v)) Ω‖ ^ 2 ≤ nsqN v := by
    rw [← opN_asymm h v, norm_star_opN h w (alt_asymm v)]
    exact nsqN_asymm v
  have h4 := nsqN_nonneg u
  calc _ ≤ C * nsqN u * ‖(star (opN a v)) Ω‖ ^ 2 := h2
    _ ≤ C * nsqN u * nsqN v := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem star_mon : ∀ {K : ℕ} (t : Fin K → ι), star (mon a t) = mon (fun i => star (a i)) (t ∘ Fin.rev) := by
  intro K
  induction K with
  | zero => intro t; rw [mon_zero, mon_zero, star_one]
  | succ K ih =>
    intro t
    have e : t ∘ Fin.rev = Fin.snoc ((Fin.tail t) ∘ Fin.rev) (t 0) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp [Fin.tail, Fin.rev_castSucc]
    rw [e, mon_snoc, ← ih, ← star_mul, ← mon_cons, Fin.cons_self_tail]

/-- **Particle-hole duality**: a bound for the dual family gives a bound for the original one. -/
theorem BdN.holes (h : CAR a) {n C : ℝ} (hC : 0 ≤ C) (hb : BdN (fun i => star (a i)) K n C) :
    BdN a K (Fintype.card ι - n + K) C := by
  refine BdN.of_adj h hC fun v x hx => ?_
  have e0 : (Fintype.card ι : ℝ) - n + K - K = Fintype.card ι - n := by ring
  rw [e0] at hx
  have hx' : Sec (fun i => star (a i)) n x := by
    have := sec_dual h hx
    simpa using this
  let v' : (Fin K → ι) → ℂ := fun t => (starRingEnd ℂ) (v (t ∘ Fin.rev))
  have hrev : ∀ {M : Type} [AddCommMonoid M] (f : (Fin K → ι) → M), ∑ t, f (t ∘ Fin.rev) = ∑ t, f t :=
    fun f => sum_perm f Fin.revPerm
  have e1 : star (opN a v) = opN (fun i => star (a i)) v' := by
    simp only [opN, star_smul, star_sum, star_mon]
    have e2 : star (1 / (K.factorial : ℂ)) = 1 / (K.factorial : ℂ) := by simp
    rw [e2]
    congr 1
    refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl ι)) _ _ fun t => ?_
    have e3 : (Equiv.arrowCongr Fin.revPerm (Equiv.refl ι)) t = t ∘ Fin.rev := by
      funext j; simp [Equiv.arrowCongr]
    have e4 : (t ∘ Fin.rev) ∘ Fin.rev = t := by funext j; simp
    rw [e3]
    simp only [v', e4, Complex.star_def]
  have e5 : nsqN v' = nsqN v := by
    simp only [nsqN, v', RCLike.norm_conj]
    congr 1
    exact hrev fun t => ‖v t‖ ^ 2
  rw [e1, ← e5]
  exact hb v' x hx'

theorem bdN_zero : BdN a 0 (K : ℝ) 1 := by
  intro v Ψ _
  rw [opN_zero]
  simp [nsqN, norm_smul, mul_pow]

end abstract

/-! ### the filled state is the vacuum of the dual family -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem vac_dual : Vac (fun i => star (ann i : Fk ι →ₗ[ℂ] Fk ι)) (EuclideanSpace.single univ 1) where
  norm := by simp
  sec := by
    refine sec_zero_of_kill fun i => ?_
    rw [star_ann]
    ext S
    rw [cre_apply]
    split_ifs with hi
    · rw [PiLp.single_apply, ite_eq_right (Finset.erase_ne_self.mpr hi ∘ fun h => ?_), mul_zero]
      · rfl
      · exact (Finset.notMem_erase i S (h ▸ Finset.mem_univ i)).elim
    · rfl
  span x hx := by
    have h1 : ∀ i, (star (ann i : Fk ι →ₗ[ℂ] Fk ι)) x = 0 := fun i => hx.a_eq_zero i
    refine ⟨x univ, ?_⟩
    ext S
    rw [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hS : S = univ
    · subst hS; simp
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
        by_contra hcon
        push Not at hcon
        exact hS (Finset.eq_univ_iff_forall.mpr hcon)
      have h2 := congrArg (fun g : Fk ι => g (insert i S)) (h1 i)
      simp only [star_ann, cre_apply, Finset.mem_insert_self, ite_true, Finset.erase_insert hi] at h2
      rw [ite_eq_right hS, mul_zero]
      have h3 : sg i S ≠ 0 := by unfold sg; exact pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp h2).resolve_left h3

end YangRDM
