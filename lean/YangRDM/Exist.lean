import YangRDM.Max

/-!
# The optimal constant is attained
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {c : ι → ι → ι → ℂ} {χ Ψ : H} {lam n : ℝ}

/-- normalised pairs (three-form, `n`-particle state) -/
def Pairs (a : ι → (H →ₗ[ℂ] H)) (n : ℝ) : Set ((ι → ι → ι → ℂ) × H) :=
  {p | Asym p.1 ∧ nsqR p.1 = 1 ∧ Sec a n p.2 ∧ ‖p.2‖ = 1}

theorem continuous_nsqR : Continuous (nsqR (ι := ι)) := by
  unfold nsqR; fun_prop

theorem isClosed_pairs : IsClosed (Pairs a n) := by
  have e1 : IsClosed {p : (ι → ι → ι → ℂ) × H | Asym p.1} := by
    have : {p : (ι → ι → ι → ℂ) × H | Asym p.1}
        = {p | ∀ i j k, p.1 i j k = - p.1 j i k} ∩ {p | ∀ i j k, p.1 i j k = - p.1 i k j} := by
      ext p; exact ⟨fun h => ⟨h.h12, h.h23⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [this]
    refine IsClosed.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => ?_
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => ?_
      exact isClosed_eq (by fun_prop) (by fun_prop)
  have e2 : IsClosed {p : (ι → ι → ι → ℂ) × H | nsqR p.1 = 1} :=
    isClosed_eq (continuous_nsqR.comp continuous_fst) continuous_const
  have e3 : IsClosed {p : (ι → ι → ι → ℂ) × H | Sec a n p.2} := by
    have hn : Continuous (num a) := LinearMap.continuous_of_finiteDimensional _
    exact isClosed_eq (hn.comp continuous_snd) (continuous_const.smul continuous_snd)
  have e4 : IsClosed {p : (ι → ι → ι → ℂ) × H | ‖p.2‖ = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have : Pairs a n = {p | Asym p.1} ∩ ({p | nsqR p.1 = 1} ∩ ({p | Sec a n p.2} ∩ {p | ‖p.2‖ = 1})) := by
    ext p; rfl
  rw [this]
  exact e1.inter (e2.inter (e3.inter e4))

theorem norm_le_of_nsqR (hc : nsqR c = 1) : ‖c‖ ≤ 3 := by
  have h0 : ∀ i j k, ‖c i j k‖ ≤ 3 := by
    intro i j k
    have h1 : ‖c i j k‖ ^ 2 ≤ ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2 := by
      calc ‖c i j k‖ ^ 2 ≤ ∑ k, ‖c i j k‖ ^ 2 :=
            Finset.single_le_sum (f := fun k => ‖c i j k‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ k)
        _ ≤ ∑ j, ∑ k, ‖c i j k‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ∑ k, ‖c i j k‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ‖c i j k‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ i)
    unfold nsqR at hc
    nlinarith [norm_nonneg (c i j k)]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k => h0 i j k

theorem isCompact_pairs : IsCompact (Pairs a n) := by
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  refine Metric.isCompact_of_isClosed_isBounded isClosed_pairs ?_
  refine (Metric.isBounded_closedBall (x := (0 : (ι → ι → ι → ℂ) × H)) (r := 3)).subset ?_
  intro p hp
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (norm_le_of_nsqR hp.2.1) (by rw [hp.2.2.2]; norm_num)

theorem continuous_opT : Continuous fun p : (ι → ι → ι → ℂ) × H => ‖opT p.1 a p.2‖ ^ 2 := by
  have ha : ∀ i, Continuous (a i) := fun i => LinearMap.continuous_of_finiteDimensional _
  simp only [opT_apply]
  fun_prop

theorem nsqR_smul (z : ℂ) (c : ι → ι → ι → ℂ) : nsqR (fun i j k => z * c i j k) = ‖z‖ ^ 2 * nsqR c := by
  simp only [nsqR, norm_mul, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem Asym.smul (hc : Asym c) (z : ℂ) : Asym (fun i j k => z * c i j k) where
  h12 i j k := by rw [hc.h12 i j k]; ring
  h23 i j k := by rw [hc.h23 i j k]; ring

theorem eq_zero_of_nsqR (h : nsqR c = 0) : ∀ i j k, c i j k = 0 := by
  have g0 : ∑ i, ∑ j, ∑ k, ‖c i j k‖ ^ 2 = 0 := by unfold nsqR at h; linarith
  intro i j k
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at g0
  have g1 := g0 i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at g1
  have g2 := g1 j (Finset.mem_univ j)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at g2
  have g3 := g2 k (Finset.mem_univ k)
  simpa using g3

/-- a bound on normalised pairs is a bound on all pairs -/
theorem bd_of_pairs {Y : ℝ} (hY : ∀ p ∈ Pairs a n, ‖opT p.1 a p.2‖ ^ 2 ≤ Y) : Bd a n Y := by
  intro c hc Ψ hΨ
  by_cases h0 : nsqR c = 0
  · have := eq_zero_of_nsqR h0
    have h1 : opT c a Ψ = 0 := by rw [opT_apply]; simp [this]
    rw [h1, h0]; simp
  by_cases h1 : Ψ = 0
  · subst h1; simp
  have p0 : 0 < nsqR c := lt_of_le_of_ne (nsqR_nonneg c) (Ne.symm h0)
  have p1 : 0 < ‖Ψ‖ := norm_pos_iff.mpr h1
  have s0 : 0 < √(nsqR c) := Real.sqrt_pos.mpr p0
  let z : ℂ := (((√(nsqR c))⁻¹ : ℝ) : ℂ)
  let w : ℂ := (((‖Ψ‖)⁻¹ : ℝ) : ℂ)
  have hz : ‖z‖ ^ 2 = (nsqR c)⁻¹ := by
    simp only [z, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr s0.le), inv_pow]
    rw [Real.sq_sqrt p0.le]
  have hw : ‖w‖ = ‖Ψ‖⁻¹ := by
    simp only [w, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr p1.le)]
  have hmem : ((fun i j k => z * c i j k), w • Ψ) ∈ Pairs a n := by
    refine ⟨hc.smul z, ?_, hΨ.smul w, ?_⟩
    · change nsqR (fun i j k => z * c i j k) = 1
      rw [nsqR_smul, hz, inv_mul_cancel₀ p0.ne']
    · change ‖w • Ψ‖ = 1
      rw [norm_smul, hw, inv_mul_cancel₀ p1.ne']
  have h2 := hY _ hmem
  simp only [opT_smul_c, LinearMap.smul_apply, map_smul, norm_smul, mul_pow, hz, hw] at h2
  have h3 : ‖opT c a Ψ‖ ^ 2 = (nsqR c * ‖Ψ‖ ^ 2) * (‖Ψ‖⁻¹ ^ 2 * ((nsqR c)⁻¹ * ‖opT c a Ψ‖ ^ 2)) := by
    field_simp
  rw [h3]
  have h4 : (nsqR c * ‖Ψ‖ ^ 2) * (‖Ψ‖⁻¹ ^ 2 * ((nsqR c)⁻¹ * ‖opT c a Ψ‖ ^ 2)) ≤ (nsqR c * ‖Ψ‖ ^ 2) * Y :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- Either every cubic annihilator vanishes on the sector, or the optimal constant is attained by a
critical triple. -/
theorem bd_or_crit (h : CAR a) (n : ℝ) :
    Bd a n 0 ∨ ∃ c χ Ψ lam, Crit a c χ Ψ lam n ∧ Bd a n lam := by
  by_cases hne : (Pairs a n).Nonempty
  · obtain ⟨p, hp, hmax⟩ := isCompact_pairs.exists_isMaxOn hne continuous_opT.continuousOn
    have hb : Bd a n (‖opT p.1 a p.2‖ ^ 2) := bd_of_pairs fun q hq => hmax hq
    by_cases h0 : ‖opT p.1 a p.2‖ = 0
    · left; rw [h0] at hb; simpa using hb
    right
    have hpos : 0 < ‖opT p.1 a p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hs : √(‖opT p.1 a p.2‖ ^ 2) = ‖opT p.1 a p.2‖ := Real.sqrt_sq (norm_nonneg _)
    have hne' : ((‖opT p.1 a p.2‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    refine ⟨p.1, (((‖opT p.1 a p.2‖ : ℝ) : ℂ))⁻¹ • opT p.1 a p.2, p.2, ‖opT p.1 a p.2‖ ^ 2, ?_, hb⟩
    refine crit_of_max h hb (by positivity) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 ?_ ?_
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h0]
    · rw [hs, smul_smul, mul_inv_cancel₀ hne', one_smul]
  · left
    refine bd_of_pairs fun p hp => (hne ⟨p, hp⟩).elim

/-- To prove a bound it suffices to bound the value of critical triples that realise the optimum. -/
theorem bd_of_crit (h : CAR a) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ c χ Ψ lam, Crit a c χ Ψ lam n → Bd a n lam → lam ≤ Y) : Bd a n Y := by
  have mono : ∀ lam, lam ≤ Y → Bd a n lam → Bd a n Y := by
    intro lam hle hb c hc Ψ hΨ
    refine (hb c hc Ψ hΨ).trans ?_
    have := mul_nonneg (nsqR_nonneg c) (sq_nonneg ‖Ψ‖)
    nlinarith
  rcases bd_or_crit h n with hb | ⟨c, χ, Ψ, lam, hcr, hb⟩
  · exact mono 0 hY0 hb
  · exact mono lam (hY c χ Ψ lam hcr hb) hb

end YangRDM
