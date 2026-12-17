module

public import RiemannMasullo.Ch14_ZerosHecke.Sec1
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A paired Blaschke criterion for the positive-width identity

This isolates a receiving-rail estimate that would imply condition (1) of
Theorem 14.1.0.1 in the edition of 7 December 2026.
-/

@[expose] public noncomputable section

open Filter NumberField Set Topology
open scoped BigOperators NumberField.AdeleRing

namespace RiemannMasullo.Isolated

/-- The negative log modulus of one Blaschke factor on the real receiving rail. -/
private def pairedPrefixBlaschkeLog (y γ a : ℝ) : ℝ :=
  (1 / 2) * Real.log (((a + y)^2 + γ^2) / ((a - y)^2 + γ^2))

/-- At scale `a`, a single reflected logarithm tends to twice the
horizontal distance of the row from the rail. -/
private theorem tendsto_mul_pairedPrefixBlaschkeLog (y γ : ℝ) :
    Tendsto (fun a : ℝ ↦ a * pairedPrefixBlaschkeLog y γ a) atTop (𝓝 (2 * y)) := by
  let g (a : ℝ) := 4 * a * y / ((a - y)^2 + γ^2)
  have hy : Tendsto (fun a : ℝ ↦ 1 - y * a⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul y)
  have hg : Tendsto (fun a : ℝ ↦ γ * a⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul γ
  have hd : Tendsto (fun a : ℝ ↦ (1 - y * a⁻¹)^2 + (γ * a⁻¹)^2) atTop (𝓝 1) := by
    simpa only [one_pow, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hy.pow 2).add (hg.pow 2)
  have hscaled : Tendsto (fun a : ℝ ↦ a * g a) atTop (𝓝 (4 * y)) := by
    have h := (tendsto_const_nhds (x := 4 * y)).div hd one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have he : (a - y)^2 + γ^2 = a^2 * ((1 - y * a⁻¹)^2 + (γ * a⁻¹)^2) := by
      field_simp [ha.ne']
    dsimp [g]
    rw [← mul_div_assoc, he, show a * (4 * a * y) = a^2 * (4 * y) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]
  have h := (Real.tendsto_mul_log_one_add_of_tendsto hscaled).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (4 * y) = 2 * y by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop y] with a ha
  have hay : 0 < a - y := sub_pos.mpr ha
  have he : 1 + g a = ((a + y)^2 + γ^2) / ((a - y)^2 + γ^2) := by
    dsimp [g]
    field_simp [show (a - y)^2 + γ^2 ≠ 0 by positivity]
    ring
  change (1 / 2 : ℝ) * (a * Real.log (1 + g a)) =
    a * ((1 / 2) * Real.log (((a + y)^2 + γ^2) / ((a - y)^2 + γ^2)))
  rw [he]
  ring

/-- The difference between the two receiving-rail Blaschke logarithms for a right exterior zero. -/
noncomputable def pairedExteriorLogLoss (b d γ a : ℝ) : ℝ :=
  let logAt (y : ℝ) := (1 / 2 : ℝ) * Real.log (((a + y)^2 + γ^2) / ((a - y)^2 + γ^2))
  logAt (d + b) - logAt (d - b)

private theorem tendsto_mul_pairedExteriorLogLoss
    (b d γ : ℝ) :
    Tendsto (fun a : ℝ ↦ a * pairedExteriorLogLoss b d γ a) atTop (𝓝 (4 * b)) := by
  have hp := tendsto_mul_pairedPrefixBlaschkeLog (d + b) γ
  have hm := tendsto_mul_pairedPrefixBlaschkeLog (d - b) γ
  have h := hp.sub hm
  rw [show 2 * (d + b) - 2 * (d - b) = 4 * b by ring] at h
  simpa only [pairedExteriorLogLoss, pairedPrefixBlaschkeLog, mul_sub] using h

private theorem harmonicPrefix_eventually_ge_of_positive_weighted_limit
    {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * u n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, c / 4 * Real.log (n + 1) ≤ ∑ j ∈ Finset.range n, u j := by
  have hev : ∀ᶠ j in atTop, c / 2 < ((j + 1 : ℕ) : ℝ) * u j :=
    hu.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hk⟩ := eventually_atTop.1 hev
  let v (j : ℕ) : ℝ := c / 2 * (((j + 1 : ℕ) : ℝ)⁻¹)
  have hv (j : ℕ) (hj : k ≤ j) : v j ≤ u j := by
    have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h := (div_lt_iff₀ hjp).2 (by simpa [mul_comm] using hk j hj)
    exact le_of_lt (by simpa [v, div_eq_mul_inv] using h)
  let C : ℝ := ∑ j ∈ Finset.range k, (v j - u j)
  have hp (n : ℕ) (hn : k ≤ n) :
      (∑ j ∈ Finset.range n, v j) - C ≤ ∑ j ∈ Finset.range n, u j := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Finset.sum_range_add, Finset.sum_range_add]
    dsimp [C]
    rw [Finset.sum_sub_distrib]
    have htail : (∑ j ∈ Finset.range r, v (k + j)) ≤ ∑ j ∈ Finset.range r, u (k + j) :=
      Finset.sum_le_sum fun j _ ↦ hv (k + j) (Nat.le_add_right k j)
    linarith
  have hsum (n : ℕ) : (∑ j ∈ Finset.range n, v j) = c / 2 * (harmonic n : ℝ) := by
    simp [v, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
  have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hlarge : ∀ᶠ n in atTop, C / (c / 4) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    hlog.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop k, hlarge] with n hn hnlarge
  have hl := log_add_one_le_harmonic n
  have hab := (div_le_iff₀ (by linarith : 0 < c / 4)).1 hnlarge
  have hmult := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ c / 2)
  have hs := hp n hn
  rw [hsum] at hs
  rw [Nat.cast_add, Nat.cast_one] at hl hab hmult
  linarith

private theorem pairedExteriorLogLoss_harmonicPrefix
    {b ell : ℝ} (hb : 0 < b) (hell : 0 < ell) (d γ : ℝ)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hscale : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹)) :
    ∀ᶠ n : ℕ in atTop, (4 * b * ell⁻¹) / 4 * Real.log (n + 1) ≤
      ∑ j ∈ Finset.range n, pairedExteriorLogLoss b d γ (a j) := by
  have hrow := (tendsto_mul_pairedExteriorLogLoss b d γ).comp ha
  have h := hscale.mul hrow
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * pairedExteriorLogLoss b d γ (a n))
      atTop (𝓝 (4 * b * ell⁻¹)) := by
    rw [mul_comm (4 * b) ell⁻¹]
    refine h.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0] with n hn
    dsimp [Function.comp_def]
    field_simp [hn.ne']
  exact harmonicPrefix_eventually_ge_of_positive_weighted_limit (by positivity) hlim

section

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F

private theorem explicitFormulaCompletedHeckeL_order_reflect (χ : PontryaginDual C𝔽) (s : ℂ) :
    meromorphicOrderAt (explicitFormulaCompletedHeckeL χ⁻¹) (1 - s) =
      meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) s := by
  let L := explicitFormulaCompletedHeckeL χ
  let Ldual := explicitFormulaCompletedHeckeL χ⁻¹
  have hL := explicitFormulaCompletedHeckeL_spec χ
  have hLdual := explicitFormulaCompletedHeckeL_spec χ⁻¹
  obtain ⟨ε, hε, hεne, hFE⟩ :=
    completedHeckeL_continuation_functionalEquation χ L Ldual hL.1 hL.2 hLdual.1 hLdual.2
  have hcomp : meromorphicOrderAt (fun z ↦ Ldual (1 - z)) s =
      meromorphicOrderAt Ldual (1 - s) := by
    simpa [Function.comp_def] using
      meromorphicOrderAt_comp_of_deriv_ne_zero (f := Ldual)
        (show AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) s by fun_prop)
        (show deriv (fun z : ℂ ↦ 1 - z) s ≠ 0 by simp)
  rw [show (fun z ↦ Ldual (1 - z)) = ε * L from funext hFE,
    meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt s) (hεne s)] at hcomp
  exact hcomp.symm

/-- At arbitrarily narrow widths, an asymptotically linear receiving sequence admits a
sublogarithmic upper bound, along a cofinal subsequence, for each exterior row's prefix loss. -/
def PairedLogPrefixBound (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (α : ℝ), 0 < α →
    ∃ b ∈ Ioo 0 α, ∃ ell > 0, ∃ t : ℝ, ∃ a : ℕ → ℝ,
      Tendsto a atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹) ∧
      ∃ D : ℕ → ℝ,
        (∀ z : ℂ, 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) z →
          b < z.re - 1 / 2 → ∀ᶠ n in atTop,
            (∑ j ∈ Finset.range n, pairedExteriorLogLoss b (z.re - 1 / 2) (z.im - t) (a j)) ≤ D n) ∧
        (∀ ε > 0, ∃ᶠ n : ℕ in atTop, D n ≤ ε * Real.log (n + 1))

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: A cofinally sublogarithmic scalar majorant for the harmonic prefix of
every omitted paired Blaschke loss implies the positive-width identity. An upper
bound for the December §9.2 determinant comparison would supply this estimate. -/
theorem positiveWidthIdentity_of_pairedLogPrefix
    (hcomparison : PairedLogPrefixBound F) :
    GRHCriterion.positiveWidthIdentity F := by
  apply GRHCriterion.positiveWidthIdentity_of_zerosOnCriticalLine F
  have hright (χ : PontryaginDual C𝔽) (z : ℂ)
      (hz : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) z) :
      z.re ≤ 1 / 2 := by
    by_contra! hbad
    obtain ⟨b, hb, ell, hell, t, a, ha, hscale, D, hlower, hupper⟩ :=
      hcomparison χ (z.re - 1 / 2) (sub_pos.mpr hbad)
    let c : ℝ := (4 * b * ell⁻¹) / 4
    have hc : 0 < c := by
      dsimp [c]
      positivity [hb.1]
    have hrow : ∀ᶠ n : ℕ in atTop, c * Real.log (n + 1) ≤ D n := by
      filter_upwards [pairedExteriorLogLoss_harmonicPrefix hb.1 hell (z.re - 1 / 2) (z.im - t)
        a ha hscale, hlower z hz hb.2] with n hn hD
      exact hn.trans hD
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log ((n : ℝ) + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact Real.log_pos (by exact_mod_cast show 1 < n + 1 by omega)
    obtain ⟨n, hn, hL, hP⟩ := ((hupper (c / 2) (by linarith)).and_eventually
      (hrow.and hpos)).exists
    nlinarith [mul_pos (show 0 < c / 2 by linarith) hP]
  intro χ z hz
  have href : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ⁻¹) (1 - z) :=
    (explicitFormulaCompletedHeckeL_order_reflect χ z).symm ▸ hz
  have hleft := hright χ⁻¹ (1 - z) href
  rw [Complex.sub_re, Complex.one_re] at hleft
  linarith [hright χ z hz]

end

end RiemannMasullo.Isolated
