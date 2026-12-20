module

public import RiemannMasullo.Ch14_ZerosHecke.Sec1
public import RiemannMasullo.Ch11_TraceSpectral.Sec4a
public import RiemannMasullo.AppA_AlgebraicNT.Sec5a
import RiemannMasullo.Ch14_ZerosHecke.Comparisons
import RiemannMasullo.AppA_AlgebraicNT.Sec2
import RiemannMasullo.Ch08_SchauderBasesZeta.Sec1b
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.CompactOpen
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.Units
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Reductions for the positive-width identity

This isolates receiving-rail and wide ordinate estimates, and the half-twisted
geometric comparison for condition (1) of Theorem 14.1.0.1 in the edition of
7 December 2026.
-/

@[expose] public noncomputable section

open Filter IsDedekindDomain NumberField Set Topology
open scoped BigOperators NNReal NumberField.AdeleRing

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

private theorem harmonicPrefix_eventually_ge_of_lt_weighted_limit
    {u : ℕ → ℝ} {c₀ c : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ < c)
    (hu : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * u n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, c₀ * Real.log (n + 1) ≤ ∑ j ∈ Finset.range n, u j := by
  let d := (c₀ + c) / 2
  have hgap : 0 < d - c₀ := by dsimp [d]; linarith
  have hev : ∀ᶠ j in atTop, d < ((j + 1 : ℕ) : ℝ) * u j :=
    hu.eventually (Ioi_mem_nhds (by dsimp [d]; linarith))
  obtain ⟨k, hk⟩ := eventually_atTop.1 hev
  let v (j : ℕ) : ℝ := d * (((j + 1 : ℕ) : ℝ)⁻¹)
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
  have hsum (n : ℕ) : (∑ j ∈ Finset.range n, v j) = d * (harmonic n : ℝ) := by
    simp [v, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
  have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hlarge : ∀ᶠ n in atTop, C / (d - c₀) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    hlog.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop k, hlarge] with n hn hnlarge
  have hl := log_add_one_le_harmonic n
  have hab := (div_le_iff₀ hgap).1 hnlarge
  have hmult := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ d)
  have hs := hp n hn
  rw [hsum] at hs
  rw [Nat.cast_add, Nat.cast_one] at hl hab hmult
  linarith

private theorem harmonicPrefix_eventually_ge_of_positive_weighted_limit
    {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * u n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, c / 4 * Real.log (n + 1) ≤ ∑ j ∈ Finset.range n, u j :=
  harmonicPrefix_eventually_ge_of_lt_weighted_limit (by positivity) (by linarith) hu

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

section PairedResolvent

/-- The sum of the real parts of the two resolvents at the shifted exterior zero. -/
def pairedExteriorResolventRow (b d γ a : ℝ) : ℝ :=
  (a + (d + b)) / ((a + (d + b)) ^ 2 + γ ^ 2) +
    (a + (d - b)) / ((a + (d - b)) ^ 2 + γ ^ 2)

private theorem pairedExteriorResolventRow_nonneg {b d a : ℝ}
    (hb : 0 < b) (hd : b < d) (ha : 0 < a) (γ : ℝ) :
    0 ≤ pairedExteriorResolventRow b d γ a := by
  unfold pairedExteriorResolventRow
  have hp : 0 ≤ a + (d + b) := by linarith
  have hm : 0 ≤ a + (d - b) := by linarith
  positivity

private theorem tendsto_mul_shiftedResolvent (y γ : ℝ) :
    Tendsto (fun a : ℝ ↦ a * ((a + y) / ((a + y) ^ 2 + γ ^ 2))) atTop (𝓝 1) := by
  have hy : Tendsto (fun a : ℝ ↦ 1 + y * a⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul y)
  have hg : Tendsto (fun a : ℝ ↦ γ * a⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul γ
  have hd : Tendsto (fun a : ℝ ↦ (1 + y * a⁻¹)^2 + (γ * a⁻¹)^2) atTop (𝓝 1) := by
    simpa only [one_pow, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hy.pow 2).add (hg.pow 2)
  have h := hy.div hd one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hn : a * (a + y) = a^2 * (1 + y * a⁻¹) := by field_simp [ha.ne']
  have he : (a + y)^2 + γ^2 = a^2 * ((1 + y * a⁻¹)^2 + (γ * a⁻¹)^2) := by
    field_simp [ha.ne']
  rw [← mul_div_assoc, hn, he, mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]
  rfl

private theorem tendsto_mul_pairedExteriorResolventRow (b d γ : ℝ) :
    Tendsto (fun a : ℝ ↦ a * pairedExteriorResolventRow b d γ a) atTop (𝓝 2) := by
  simpa only [pairedExteriorResolventRow, mul_add, one_add_one_eq_two] using
    (tendsto_mul_shiftedResolvent (d + b) γ).add (tendsto_mul_shiftedResolvent (d - b) γ)

private theorem tendsto_normalized_shiftedResolvent (y γ : ℝ) (t : ℝ → ℝ) :
    Tendsto (fun a : ℝ ↦ ((a ^ 2 + (t a) ^ 2) / a) *
      ((a + y) / ((a + y) ^ 2 + (γ - t a) ^ 2))) atTop (𝓝 1) := by
  let Q (a : ℝ) := a ^ 2 + (t a) ^ 2
  have haQ : Tendsto (fun a : ℝ ↦ a / Q a) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      dsimp [Q]
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      have hQ : 0 < Q a := by dsimp [Q]; positivity
      rw [inv_eq_one_div, div_le_div_iff₀ hQ ha]
      dsimp [Q]
      nlinarith [sq_nonneg (t a)]
  have hQinv : Tendsto (fun a : ℝ ↦ 1 / Q a) atTop (𝓝 0) := by
    have h := (haQ.mul (tendsto_inv_atTop_zero :
      Tendsto (fun a : ℝ ↦ a⁻¹) atTop (𝓝 0)))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    field_simp [ha.ne']
  have htQ : Tendsto (fun a : ℝ ↦ t a / Q a) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hQ : 0 < Q a := by dsimp [Q]; positivity
    rw [abs_div, abs_of_pos hQ, inv_eq_one_div, div_le_div_iff₀ hQ ha]
    dsimp [Q]
    nlinarith [sq_nonneg (a - |t a|), sq_abs (t a), sq_nonneg (t a)]
  have hn : Tendsto (fun a : ℝ ↦ 1 + y * a⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul y)
  have hd : Tendsto (fun a : ℝ ↦
      1 + (2 * y) * (a / Q a) + (y ^ 2 + γ ^ 2) * (1 / Q a) -
        (2 * γ) * (t a / Q a)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero, sub_zero] using
      (((tendsto_const_nhds.add (haQ.const_mul (2 * y))).add
        (hQinv.const_mul (y ^ 2 + γ ^ 2))).sub (htQ.const_mul (2 * γ)))
  have h := hn.div hd one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (|y| + 1)] with a ha
  have ha0 : 0 < a := by linarith [abs_nonneg y]
  have hay : 0 < a + y := by linarith [neg_abs_le y]
  have hQ : 0 < Q a := by dsimp [Q]; positivity
  have hD : 0 < (a + y) ^ 2 + (γ - t a) ^ 2 := by positivity
  have hden : 1 + (2 * y) * (a / Q a) + (y ^ 2 + γ ^ 2) * (1 / Q a) -
      (2 * γ) * (t a / Q a) = ((a + y) ^ 2 + (γ - t a) ^ 2) / Q a := by
    field_simp [hQ.ne']
    dsimp [Q]
    ring
  change (1 + y * a⁻¹) /
      (1 + (2 * y) * (a / Q a) + (y ^ 2 + γ ^ 2) * (1 / Q a) -
        (2 * γ) * (t a / Q a)) =
    (Q a / a) * ((a + y) / ((a + y) ^ 2 + (γ - t a) ^ 2))
  rw [hden]
  field_simp [ha0.ne', hQ.ne', hD.ne']

private theorem tendsto_normalized_pairedExteriorResolventRow (b d γ : ℝ) (t : ℝ → ℝ) :
    Tendsto (fun a : ℝ ↦ ((a ^ 2 + (t a) ^ 2) / a) *
      pairedExteriorResolventRow b d (γ - t a) a) atTop (𝓝 2) := by
  simpa only [pairedExteriorResolventRow, mul_add, one_add_one_eq_two] using
    (tendsto_normalized_shiftedResolvent (d + b) γ t).add
      (tendsto_normalized_shiftedResolvent (d - b) γ t)

private theorem pairedExteriorLogLoss_prefix_le_resolvent
    {b ell : ℝ} (hb : 0 < b) (hell : 0 < ell) (d γ : ℝ)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hscale : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹)) :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range n, pairedExteriorLogLoss b d γ (a j)) ≤
        3 * b * ∑ j ∈ Finset.range n, pairedExteriorResolventRow b d γ (a j) := by
  have hraw : Tendsto (fun x : ℝ ↦
      x * (3 * b * pairedExteriorResolventRow b d γ x - pairedExteriorLogLoss b d γ x))
      atTop (𝓝 (2 * b)) := by
    have h := ((tendsto_mul_pairedExteriorResolventRow b d γ).const_mul (3 * b)).sub
      (tendsto_mul_pairedExteriorLogLoss b d γ)
    rw [show 3 * b * 2 - 4 * b = 2 * b by ring] at h
    convert h using 1
    ext x
    ring
  have h := hscale.mul (hraw.comp ha)
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
    (3 * b * pairedExteriorResolventRow b d γ (a n) - pairedExteriorLogLoss b d γ (a n)))
    atTop (𝓝 (ell⁻¹ * (2 * b))) := by
    refine h.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0] with n hn
    dsimp [Function.comp_def]
    field_simp [hn.ne']
  have hc : 0 < ell⁻¹ * (2 * b) := by positivity
  filter_upwards [harmonicPrefix_eventually_ge_of_positive_weighted_limit hc hlim] with n hn
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hp : 0 ≤ (ell⁻¹ * (2 * b)) / 4 * Real.log (n + 1) := mul_nonneg (by positivity) hl
  linarith

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "divHecke" => fun (χ : PontryaginDual C𝔽) =>
  MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ
local notation "ExteriorZeros(" χ "," b ")" =>
  {z : ℂ // 0 < divHecke χ z ∧ b < Complex.re z - 1 / 2}

private theorem meromorphicOrderAt_eq_divHecke (χ : PontryaginDual C𝔽) (s : ℂ) :
    meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) s = (divHecke χ s : WithTop ℤ) := by
  obtain ⟨hm, hL⟩ := explicitFormulaCompletedHeckeL_spec χ
  have ht : meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) 2 ≠ ⊤ := by
    intro htop
    have hp : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) 2 := by simp [htop]
    have := completedHeckeL_continuation_zeros χ _ hm hL (by norm_num : 0 < (2 : ℂ).re) hp
    norm_num at this
  have horder := WithTop.coe_untop₀_of_ne_top
    (hm.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ _) (mem_univ s) ht)
  rw [MeromorphicOn.divisor_apply hm.meromorphicOn (mem_univ s)]
  exact horder.symm

private theorem divHecke_pos_of_order_pos (χ : PontryaginDual C𝔽) (s : ℂ)
    (hs : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) s) :
    0 < divHecke χ s := by
  rw [meromorphicOrderAt_eq_divHecke χ s] at hs
  exact WithTop.coe_lt_coe.mp hs

private theorem shiftedResolvent_le_decay {a c : ℝ} (ha : 0 < a)
    (hac : a ≤ c) (hca : c ≤ a + 1) (y t : ℝ) :
    c / (c ^ 2 + (y - t) ^ 2) ≤
      ((a + 1) * (2 * ((1 + |t|) ^ 2 / a ^ 2 + 1))) / (1 + |y|) ^ 2 := by
  have hc : 0 < c := ha.trans_le hac
  have ha2 : 0 < a^2 := by positivity
  have hden : 0 < c^2 + (y - t)^2 := by positivity
  have hy : 0 < (1 + |y|)^2 := by positivity
  have htri : |y| ≤ |t| + |y - t| := by
    calc
      |y| = |(y - t) + t| := by rw [sub_add_cancel]
      _ ≤ |y - t| + |t| := abs_add_le _ _
      _ = |t| + |y - t| := add_comm _ _
  have hsq : (1 + |y|)^2 ≤ 2 * ((1 + |t|)^2 + (y - t)^2) := by
    calc
      _ ≤ (1 + |t| + |y - t|)^2 := by
        exact pow_le_pow_left₀ (by positivity) (by linarith only [htri]) 2
      _ ≤ _ := by nlinarith [sq_nonneg (1 + |t| - |y - t|), sq_abs (y - t)]
  let q := (1 + |t|)^2 / a^2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqac : (1 + |t|)^2 ≤ q * c^2 := by
    calc
      _ = q * a^2 := by dsimp [q]; field_simp
      _ ≤ _ := by gcongr
  apply (div_le_div_iff₀ hden hy).2
  calc
    c * (1 + |y|)^2 ≤ (a + 1) * (2 * ((1 + |t|)^2 + (y - t)^2)) :=
      mul_le_mul hca hsq (by positivity) (by positivity)
    _ ≤ (a + 1) * (2 * ((q + 1) * (c^2 + (y - t)^2))) := by
      gcongr
      nlinarith [mul_nonneg hq (sq_nonneg (y - t)), sq_nonneg c]
    _ = _ := by dsimp [q]; ring

/-- The multiplicity-weighted sum of the exterior resolvent rows on a positive receiving rail. -/
def pairedExteriorResolventTrace (χ : PontryaginDual C𝔽) (b t a : ℝ) : ℝ :=
  ∑' z : ExteriorZeros(χ, b), ((divHecke χ z.val) : ℝ) *
    pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a

/-- The companion zero count bounds the multiplicity-weighted resolvent series. -/
theorem summable_pairedExteriorResolventTrace (χ : PontryaginDual C𝔽)
    {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    Summable (fun z : ExteriorZeros(χ, b) ↦ ((divHecke χ z.val) : ℝ) *
      pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a) := by
  let i : ExteriorZeros(χ, b) → {z : ℂ // 0 < divHecke χ z} :=
    fun z ↦ ⟨z.val, z.property.1⟩
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun u : {u : ℂ // 0 < divHecke χ u} ↦ u.val) h
  let K := (a + 1) * (2 * ((1 + |t|) ^ 2 / a ^ 2 + 1))
  have hs := (explicitFormulaCompletedHeckeL_summable_divisor_div_sq χ).comp_injective hi
  have hmajor := hs.mul_left (2 * K)
  refine Summable.of_nonneg_of_le (fun z ↦ ?_) (fun z ↦ ?_) hmajor
  · have hm : (0 : ℝ) ≤ (divHecke χ z.val : ℝ) := by exact_mod_cast z.property.1.le
    exact mul_nonneg hm (pairedExteriorResolventRow_nonneg hb z.property.2 ha _)
  · have hd := z.property.2
    have hstrip := explicitFormulaCompletedHeckeL_zero_re_mem χ z.property.1
    have hp := shiftedResolvent_le_decay (c := a + (z.val.re - 1 / 2 + b))
      ha (by linarith) (by linarith [hstrip.2]) z.val.im t
    have hm := shiftedResolvent_le_decay (c := a + (z.val.re - 1 / 2 - b))
      ha (by linarith) (by linarith [hstrip.2]) z.val.im t
    have hr : pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a ≤
        2 * K / (1 + |z.val.im|)^2 := by
      dsimp [pairedExteriorResolventRow]
      rw [mul_div_assoc, two_mul]
      exact add_le_add hp hm
    have hz : (0 : ℝ) ≤ (divHecke χ z.val : ℝ) := by exact_mod_cast z.property.1.le
    calc
      _ ≤ (divHecke χ z.val : ℝ) * (2 * K / (1 + |z.val.im|)^2) :=
        mul_le_mul_of_nonneg_left hr hz
      _ = _ := by dsimp [i, Function.comp_def]; ring

private theorem shiftedResolvent_center_le_symm {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (γ t : ℝ) :
    (a ^ 2 / (a ^ 2 + t ^ 2)) * (2 * (c / (c ^ 2 + γ ^ 2))) ≤
      c / (c ^ 2 + (γ - t) ^ 2) + c / (c ^ 2 + (γ + t) ^ 2) := by
  have hc : 0 < c := ha.trans_le hac
  have hscale : a ^ 2 / (a ^ 2 + t ^ 2) ≤ c ^ 2 / (c ^ 2 + t ^ 2) := by
    refine (div_le_div_iff₀ (by positivity) (by positivity)).2 ?_
    have hsq : a ^ 2 ≤ c ^ 2 := by gcongr
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg t)]
  refine (mul_le_mul_of_nonneg_right hscale (by positivity)).trans ?_
  let D₀ := c ^ 2 + γ ^ 2
  let Dt := c ^ 2 + t ^ 2
  let Dminus := c ^ 2 + (γ - t) ^ 2
  let Dplus := c ^ 2 + (γ + t) ^ 2
  have h₀ : 0 < D₀ := by dsimp [D₀]; positivity
  have ht : 0 < Dt := by dsimp [Dt]; positivity
  have hminus : 0 < Dminus := by dsimp [Dminus]; positivity
  have hplus : 0 < Dplus := by dsimp [Dplus]; positivity
  change (c ^ 2 / Dt) * (2 * (c / D₀)) ≤ c / Dminus + c / Dplus
  rw [div_add_div _ _ hminus.ne' hplus.ne']
  have hleft : (c ^ 2 / Dt) * (2 * (c / D₀)) = (c ^ 2 * (2 * c)) / (Dt * D₀) := by
    field_simp [ht.ne', h₀.ne']
  rw [hleft]
  refine (div_le_div_iff₀ (mul_pos ht h₀) (mul_pos hminus hplus)).2 ?_
  have hdiff : (c * Dplus + Dminus * c) * (Dt * D₀) - (c ^ 2 * (2 * c)) * (Dminus * Dplus) =
      2 * c * γ ^ 2 * t ^ 2 * (5 * c ^ 2 + γ ^ 2 + t ^ 2) := by
    dsimp [D₀, Dt, Dminus, Dplus]
    ring
  apply sub_nonneg.mp
  rw [hdiff]
  positivity

private theorem pairedExteriorResolventRow_center_le_symm {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : b < d) (γ t : ℝ) :
    (a ^ 2 / (a ^ 2 + t ^ 2)) * (2 * pairedExteriorResolventRow b d γ a) ≤
      pairedExteriorResolventRow b d (γ - t) a +
        pairedExteriorResolventRow b d (γ + t) a := by
  have hp := shiftedResolvent_center_le_symm (c := a + (d + b)) ha (by linarith) γ t
  have hm := shiftedResolvent_center_le_symm (c := a + (d - b)) ha (by linarith) γ t
  unfold pairedExteriorResolventRow
  convert add_le_add hp hm using 1 <;> ring

/-- At each positive scale, the normalized symmetric pair of receiving ordinates
bounds the centered trace. The underlying zero divisor need not be symmetric. -/
theorem pairedExteriorResolventTrace_center_le_normalizedSymm (χ : PontryaginDual C𝔽)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    a * pairedExteriorResolventTrace χ b 0 a ≤
      ((a ^ 2 + t ^ 2) / a) *
        ((pairedExteriorResolventTrace χ b t a + pairedExteriorResolventTrace χ b (-t) a) / 2) := by
  let f (u : ℝ) (z : ExteriorZeros(χ, b)) := (divHecke χ z.val : ℝ) *
    pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - u) a
  have hs (u : ℝ) : Summable (f u) := summable_pairedExteriorResolventTrace χ hb ha u
  let K := (a ^ 2 / (a ^ 2 + t ^ 2)) * 2
  have hterm (z : ExteriorZeros(χ, b)) : K * f 0 z ≤ f t z + f (-t) z := by
    have hm : (0 : ℝ) ≤ (divHecke χ z.val : ℝ) := by exact_mod_cast z.property.1.le
    have h := mul_le_mul_of_nonneg_left
      (pairedExteriorResolventRow_center_le_symm ha hb z.property.2 z.val.im t) hm
    simpa only [K, f, sub_zero, sub_neg_eq_add, mul_add, mul_assoc, mul_left_comm] using h
  have hsum := (hs 0).mul_left K |>.tsum_le_tsum hterm ((hs t).add (hs (-t)))
  rw [(hs 0).tsum_mul_left K, (hs t).tsum_add (hs (-t))] at hsum
  change K * pairedExteriorResolventTrace χ b 0 a ≤
    pairedExteriorResolventTrace χ b t a + pairedExteriorResolventTrace χ b (-t) a at hsum
  have hfactor : 0 ≤ (a ^ 2 + t ^ 2) / a / 2 := by positivity
  calc
    a * pairedExteriorResolventTrace χ b 0 a =
        ((a ^ 2 + t ^ 2) / a / 2) * (K * pairedExteriorResolventTrace χ b 0 a) := by
      have hden : 0 < a ^ 2 + t ^ 2 := by positivity
      dsimp [K]
      field_simp [ha.ne', hden.ne']
    _ ≤ _ := by
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hsum hfactor

/-- A cofinal upper bound at symmetric moving ordinates is equivalent to the
centered upper bound with the same constant. -/
theorem normalizedSymmPairedResolventTrace_bound_iff (χ : PontryaginDual C𝔽)
    {b c : ℝ} (hb : 0 < b) :
    (∃ t : ℝ → ℝ, ∃ᶠ a : ℝ in atTop, ((a ^ 2 + (t a) ^ 2) / a) *
        ((pairedExteriorResolventTrace χ b (t a) a +
          pairedExteriorResolventTrace χ b (-t a) a) / 2) ≤ c) ↔
      ∃ᶠ a : ℝ in atTop, a * pairedExteriorResolventTrace χ b 0 a ≤ c := by
  constructor
  · rintro ⟨t, h⟩
    exact (h.and_eventually (eventually_gt_atTop (0 : ℝ))).mono fun a ⟨hle, ha⟩ ↦
      (pairedExteriorResolventTrace_center_le_normalizedSymm χ ha hb (t a)).trans hle
  · intro h
    refine ⟨fun _ ↦ 0, (h.and_eventually (eventually_gt_atTop (0 : ℝ))).mono ?_⟩
    intro a ⟨hle, ha⟩
    have hnorm : (a ^ 2 + (0 : ℝ) ^ 2) / a = a := by
      rw [zero_pow (by decide : 2 ≠ 0), add_zero]
      field_simp [ha.ne']
    simpa only [hnorm, neg_zero, add_self_div_two] using hle

private theorem pairedExteriorResolventRow_le_trace (χ : PontryaginDual C𝔽)
    {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (t : ℝ) (z : ExteriorZeros(χ, b)) :
    pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a ≤
      pairedExteriorResolventTrace χ b t a := by
  have hnon (r : ExteriorZeros(χ, b)) :
      0 ≤ pairedExteriorResolventRow b (r.val.re - 1 / 2) (r.val.im - t) a :=
    pairedExteriorResolventRow_nonneg hb r.property.2 ha _
  have hm : (1 : ℝ) ≤ (divHecke χ z.val : ℝ) := by
    exact_mod_cast (Int.add_one_le_iff.mpr z.property.1 : 0 + 1 ≤ divHecke χ z.val)
  calc
    pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a =
        1 * pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a := by rw [one_mul]
    _ ≤ ((divHecke χ z.val) : ℝ) *
        pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a :=
      mul_le_mul_of_nonneg_right hm (hnon z)
    _ ≤ _ := (summable_pairedExteriorResolventTrace χ hb ha t).le_tsum z (fun r _ ↦
      mul_nonneg (by exact_mod_cast r.property.1.le) (hnon r))

/-- For arbitrarily narrow widths, the prefix of the summed exterior resolvent rows is
cofinally sublogarithmic along a positive asymptotically linear receiving sequence. -/
def PairedResolventPrefixBound (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (α : ℝ), 0 < α →
    ∃ b ∈ Ioo 0 α, ∃ ell > 0, ∃ t : ℝ, ∃ a : ℕ → ℝ,
      (∀ j, 0 < a j) ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹) ∧
      ∀ ε > 0, ∃ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.range n, pairedExteriorResolventTrace χ b t (a j)) ≤
          ε * Real.log (n + 1)

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: A cofinally sublogarithmic prefix of the positive exterior resolvent
sum implies the positive-width identity. -/
theorem positiveWidthIdentity_of_pairedResolventPrefix
    (hcomparison : PairedResolventPrefixBound F) :
    GRHCriterion.positiveWidthIdentity F := by
  apply positiveWidthIdentity_of_pairedLogPrefix
  intro χ α hα
  obtain ⟨b, hb, ell, hell, t, a, hpos, ha, hscale, hupper⟩ := hcomparison χ α hα
  let D (n : ℕ) := 3 * b * ∑ j ∈ Finset.range n, pairedExteriorResolventTrace χ b t (a j)
  refine ⟨b, hb, ell, hell, t, a, ha, hscale, D, ?_, ?_⟩
  · intro z hz hzb
    let r : ExteriorZeros(χ, b) := ⟨z, divHecke_pos_of_order_pos χ z hz, hzb⟩
    filter_upwards [pairedExteriorLogLoss_prefix_le_resolvent hb.1 hell
      (z.re - 1 / 2) (z.im - t) a ha hscale] with n hn
    refine hn.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity [hb.1]))
    exact pairedExteriorResolventRow_le_trace χ hb.1 (hpos j) t r
  · intro ε hε
    have hc : 0 < 3 * b := by positivity [hb.1]
    refine (hupper (ε / (3 * b)) (div_pos hε hc)).mono ?_
    intro n hn
    dsimp [D]
    calc
      _ ≤ 3 * b * ((ε / (3 * b)) * Real.log (n + 1)) := mul_le_mul_of_nonneg_left hn hc.le
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']

private theorem twiceExteriorMultiplicity_le_of_pairedResolventTrace
    (χ : PontryaginDual C𝔽) {b c : ℝ} (hb : 0 < b) (t scale : ℝ → ℝ)
    (hscale : ∀ᶠ a : ℝ in atTop, 0 ≤ scale a)
    (hrow : ∀ z : ExteriorZeros(χ, b), Tendsto (fun a : ℝ ↦ scale a *
      pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t a) a) atTop (𝓝 2))
    (hupper : ∃ᶠ a : ℝ in atTop, scale a * pairedExteriorResolventTrace χ b (t a) a ≤ c)
    (s : Finset ExteriorZeros(χ, b)) :
    2 * ∑ z ∈ s, (divHecke χ z.val : ℝ) ≤ c := by
  let u (a : ℝ) := ∑ z ∈ s, (divHecke χ z.val : ℝ) *
    (scale a * pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t a) a)
  have hlim : Tendsto u atTop (𝓝 (2 * ∑ z ∈ s, (divHecke χ z.val : ℝ))) := by
    have h := tendsto_finsetSum s fun z _ ↦
      (hrow z).const_mul (divHecke χ z.val : ℝ)
    simpa only [u, Finset.mul_sum, mul_comm (divHecke χ _ : ℝ) 2] using h
  have hle : ∀ᶠ a : ℝ in atTop, u a ≤ scale a * pairedExteriorResolventTrace χ b (t a) a := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hscale] with a ha hsa
    calc
      u a = scale a * ∑ z ∈ s, (divHecke χ z.val : ℝ) *
          pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t a) a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((summable_pairedExteriorResolventTrace χ hb ha (t a)).sum_le_tsum s
          (fun z _ ↦ mul_nonneg (by exact_mod_cast z.property.1.le)
            (pairedExteriorResolventRow_nonneg hb z.property.2 ha _))) hsa
  by_contra! hbad
  have hlow := hlim.eventually (lt_mem_nhds hbad)
  obtain ⟨a, ha, halow, hale⟩ := (hupper.and_eventually (hlow.and hle)).exists
  exact halow.not_ge (hale.trans ha)

/-- A cofinal upper bound on the scaled exterior resolvent trace bounds twice the
multiplicity of every finite exterior subset. The receiving scale is a single real
variable tending to infinity, with no restriction on the spacing of the good scales. -/
theorem twiceExteriorMultiplicity_le_of_scaledPairedResolventTrace
    (χ : PontryaginDual C𝔽) {b c : ℝ} (hb : 0 < b) (t : ℝ)
    (hupper : ∃ᶠ a : ℝ in atTop, a * pairedExteriorResolventTrace χ b t a ≤ c)
    (s : Finset ExteriorZeros(χ, b)) :
    2 * ∑ z ∈ s, (divHecke χ z.val : ℝ) ≤ c := by
  exact twiceExteriorMultiplicity_le_of_pairedResolventTrace χ hb (fun _ ↦ t) id
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ha ↦ ha.le)
    (fun z ↦ tendsto_mul_pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t)) hupper s

/-- At a moving ordinate `t a`, normalization by `(a ^ 2 + (t a) ^ 2) / a` gives
the same multiplicity bound. This holds for arbitrary receiving paths. -/
theorem twiceExteriorMultiplicity_le_of_normalizedPairedResolventTrace
    (χ : PontryaginDual C𝔽) {b c : ℝ} (hb : 0 < b) (t : ℝ → ℝ)
    (hupper : ∃ᶠ a : ℝ in atTop,
      ((a ^ 2 + (t a) ^ 2) / a) * pairedExteriorResolventTrace χ b (t a) a ≤ c)
    (s : Finset ExteriorZeros(χ, b)) :
    2 * ∑ z ∈ s, (divHecke χ z.val : ℝ) ≤ c := by
  apply twiceExteriorMultiplicity_le_of_pairedResolventTrace χ hb t
    (fun a ↦ (a ^ 2 + (t a) ^ 2) / a) _ _ hupper s
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    positivity
  · intro z
    exact tendsto_normalized_pairedExteriorResolventRow b (z.val.re - 1 / 2) z.val.im t

private theorem positiveWidthIdentity_of_noRightExterior
    (hright : ∀ (χ : PontryaginDual C𝔽) (z : ℂ),
      0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) z → z.re ≤ 1 / 2) :
    GRHCriterion.positiveWidthIdentity F := by
  apply GRHCriterion.positiveWidthIdentity_of_zerosOnCriticalLine F
  intro χ z hz
  have href : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ⁻¹) (1 - z) :=
    (explicitFormulaCompletedHeckeL_order_reflect χ z).symm ▸ hz
  have hleft := hright χ⁻¹ (1 - z) href
  rw [Complex.sub_re, Complex.one_re] at hleft
  linarith [hright χ z hz]

private theorem positiveWidthIdentity_of_finiteExteriorMultiplicity
    (hcomparison : ∀ (χ : PontryaginDual C𝔽) (α : ℝ), 0 < α →
      ∃ b ∈ Ioo 0 α, ∃ c < 2, ∀ s : Finset ExteriorZeros(χ, b),
        2 * ∑ z ∈ s, (divHecke χ z.val : ℝ) ≤ c) :
    GRHCriterion.positiveWidthIdentity F := by
  apply positiveWidthIdentity_of_noRightExterior
  intro χ z hz
  by_contra! hbad
  obtain ⟨b, hb, c, hc, hcount⟩ := hcomparison χ (z.re - 1 / 2) (sub_pos.mpr hbad)
  let r : ExteriorZeros(χ, b) := ⟨z, divHecke_pos_of_order_pos χ z hz, hb.2⟩
  have h := hcount {r}
  rw [Finset.sum_singleton] at h
  have hm : (1 : ℝ) ≤ (divHecke χ r.val : ℝ) := by
    exact_mod_cast (Int.add_one_le_iff.mpr r.property.1 : 0 + 1 ≤ divHecke χ r.val)
  linarith

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: At arbitrarily narrow widths, a cofinal bound strictly below the mass of one
row for the scaled exterior resolvent trace implies the positive-width identity. -/
theorem positiveWidthIdentity_of_scaledPairedResolventTrace
    (hcomparison : ∀ (χ : PontryaginDual C𝔽) (α : ℝ), 0 < α →
      ∃ b ∈ Ioo 0 α, ∃ t : ℝ, ∃ c < 2, ∃ᶠ a : ℝ in atTop,
        a * pairedExteriorResolventTrace χ b t a ≤ c) :
    GRHCriterion.positiveWidthIdentity F := by
  apply positiveWidthIdentity_of_finiteExteriorMultiplicity
  intro χ α hα
  obtain ⟨b, hb, t, c, hc, hbound⟩ := hcomparison χ α hα
  exact ⟨b, hb, c, hc, twiceExteriorMultiplicity_le_of_scaledPairedResolventTrace χ hb.1 t hbound⟩

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: The normalized trace criterion also yields the positive-width identity
when the comparison is available along moving receiving ordinates. -/
theorem positiveWidthIdentity_of_normalizedPairedResolventTrace
    (hcomparison : ∀ (χ : PontryaginDual C𝔽) (α : ℝ), 0 < α →
      ∃ b ∈ Ioo 0 α, ∃ t : ℝ → ℝ, ∃ c < 2, ∃ᶠ a : ℝ in atTop,
        ((a ^ 2 + (t a) ^ 2) / a) * pairedExteriorResolventTrace χ b (t a) a ≤ c) :
    GRHCriterion.positiveWidthIdentity F := by
  apply positiveWidthIdentity_of_finiteExteriorMultiplicity
  intro χ α hα
  obtain ⟨b, hb, t, c, hc, hbound⟩ := hcomparison χ α hα
  exact ⟨b, hb, c, hc,
    twiceExteriorMultiplicity_le_of_normalizedPairedResolventTrace χ hb.1 t hbound⟩

private theorem two_mul_scale_div_le_pairedExteriorResolventRow {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : b < d) (γ : ℝ) :
    2 * a / (a * (a + d) + γ ^ 2) ≤ pairedExteriorResolventRow b d γ a := by
  have hterm (y : ℝ) (hy : 0 ≤ y) :
      a / (a * (a + y) + γ ^ 2) ≤ (a + y) / ((a + y) ^ 2 + γ ^ 2) := by
    refine (div_le_div_iff₀ (by positivity) (by positivity)).2 ?_
    nlinarith only [mul_nonneg hy (sq_nonneg γ)]
  let D := a * (a + d) + γ ^ 2
  let B := a * b
  have hdpos : 0 < d := hb.trans hd
  have hdif : 0 ≤ d - b := sub_nonneg.mpr hd.le
  have hplus : D + B = a * (a + (d + b)) + γ ^ 2 := by dsimp [D, B]; ring
  have hminus : D - B = a * (a + (d - b)) + γ ^ 2 := by dsimp [D, B]; ring
  have hD : 0 < D := by dsimp [D]; positivity
  have hp : 0 < D + B := by rw [hplus]; positivity
  have hm : 0 < D - B := by rw [hminus]; positivity
  calc
    2 * a / D ≤ a / (D + B) + a / (D - B) := by
      rw [div_add_div _ _ hp.ne' hm.ne']
      refine (div_le_div_iff₀ hD (mul_pos hp hm)).2 ?_
      nlinarith only [mul_nonneg ha.le (sq_nonneg B)]
    _ ≤ _ := by
      rw [hplus, hminus, pairedExteriorResolventRow]
      exact add_le_add (hterm (d + b) (by positivity)) (hterm (d - b) hdif)

private theorem two_lt_offset_mul_pairedExteriorResolventRow {a b d h γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : b < d)
    (hlarge : γ ^ 2 < a * (h - d)) :
    2 < (a + h) * pairedExteriorResolventRow b d γ a := by
  have hdpos : 0 < d := hb.trans hd
  have hD : 0 < a * (a + d) + γ ^ 2 := by positivity
  have hnum : a * (a + d) + γ ^ 2 < (a + h) * a := by
    nlinarith only [hlarge]
  have hah : 0 < a + h := by
    by_contra! hbad
    exact (mul_nonpos_of_nonpos_of_nonneg hbad ha.le).not_gt (hD.trans hnum)
  calc
    2 < (a + h) * (2 * a / (a * (a + d) + γ ^ 2)) := by
      rw [← mul_div_assoc]
      exact (lt_div_iff₀ hD).2 (by nlinarith only [hnum])
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (two_mul_scale_div_le_pairedExteriorResolventRow ha hb hd γ) hah.le

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: The centered exterior trace can be tested at the endpoint `2`
after a scale offset slightly larger than one half. The widths may vary with
the receiving scales. -/
theorem positiveWidthIdentity_of_offsetPairedResolventTrace
    (offset : ℝ → ℝ)
    (hoffset : Tendsto (fun a : ℝ ↦ a * (offset a - 1 / 2)) atTop atTop)
    (hcomparison : ∀ (χ : PontryaginDual C𝔽) (α : ℝ), 0 < α →
      ∃ᶠ a : ℝ in atTop, ∃ b ∈ Ioo 0 α,
        (a + offset a) * pairedExteriorResolventTrace χ b 0 a ≤ 2) :
    GRHCriterion.positiveWidthIdentity F := by
  apply positiveWidthIdentity_of_noRightExterior
  intro χ z hz
  by_contra! hbad
  have hd : 0 < z.re - 1 / 2 := sub_pos.mpr hbad
  have hgood := hcomparison χ (z.re - 1 / 2) hd
  have hlarge := hoffset.eventually (eventually_gt_atTop (z.im ^ 2))
  obtain ⟨a, ⟨b, hb, htrace⟩, ha, hag⟩ :=
    (hgood.and_eventually ((eventually_gt_atTop (0 : ℝ)).and hlarge)).exists
  let r : ExteriorZeros(χ, b) := ⟨z, divHecke_pos_of_order_pos χ z hz, hb.2⟩
  have hstrip := explicitFormulaCompletedHeckeL_zero_re_mem χ r.property.1
  have hdmax : z.re - 1 / 2 ≤ 1 / 2 := by linarith [hstrip.2]
  have hlarge' : z.im ^ 2 < a * (offset a - (z.re - 1 / 2)) :=
    hag.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hdmax _) ha.le)
  have hrow := two_lt_offset_mul_pairedExteriorResolventRow ha hb.1 hb.2 hlarge'
  have hmul : 0 ≤ a + offset a := by
    have hpos : 0 < a * (offset a - 1 / 2) := (sq_nonneg z.im).trans_lt hag
    have hh := pos_of_mul_pos_right hpos ha.le
    linarith
  have hle := mul_le_mul_of_nonneg_left (pairedExteriorResolventRow_le_trace χ hb.1 ha 0 r) hmul
  have hle' : (a + offset a) * pairedExteriorResolventRow b (z.re - 1 / 2) z.im a ≤
      (a + offset a) * pairedExteriorResolventTrace χ b 0 a := by
    simpa only [r, sub_zero] using hle
  exact htrace.not_gt (hrow.trans_le hle')


/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: Strict nonvanishing at the right boundary permits the constant offset
one half at the centered resolvent endpoint `2`. -/
theorem positiveWidthIdentity_of_halfOffsetPairedResolventTrace
    (hcomparison : ∀ (χ : PontryaginDual C𝔽) (α : ℝ), 0 < α →
      ∃ᶠ a : ℝ in atTop, ∃ b ∈ Ioo 0 α,
        (a + 1 / 2) * pairedExteriorResolventTrace χ b 0 a ≤ 2) :
    GRHCriterion.positiveWidthIdentity F := by
  apply positiveWidthIdentity_of_noRightExterior
  intro χ z hz
  by_contra! hbad
  have hd : 0 < z.re - 1 / 2 := sub_pos.mpr hbad
  have hspec := explicitFormulaCompletedHeckeL_spec χ
  have hlt : z.re < 1 := completedHeckeL_continuation_zeros χ _ hspec.1 hspec.2
    (by linarith) hz
  have hgap : 0 < 1 / 2 - (z.re - 1 / 2) := by linarith
  have hlarge : ∀ᶠ a : ℝ in atTop, z.im ^ 2 < a * (1 / 2 - (z.re - 1 / 2)) :=
    (eventually_gt_atTop (z.im ^ 2 / (1 / 2 - (z.re - 1 / 2)))).mono fun _ h ↦
      (div_lt_iff₀ hgap).mp h
  obtain ⟨a, ⟨b, hb, htrace⟩, ha, hag⟩ :=
    ((hcomparison χ (z.re - 1 / 2) hd).and_eventually
      ((eventually_gt_atTop (0 : ℝ)).and hlarge)).exists
  let r : ExteriorZeros(χ, b) := ⟨z, divHecke_pos_of_order_pos χ z hz, hb.2⟩
  have hrow := two_lt_offset_mul_pairedExteriorResolventRow ha hb.1 hb.2 hag
  have hle := mul_le_mul_of_nonneg_left (pairedExteriorResolventRow_le_trace χ hb.1 ha 0 r)
    (by positivity : 0 ≤ a + 1 / 2)
  exact htrace.not_gt (hrow.trans_le (by simpa only [r, sub_zero] using hle))

private theorem tendsto_weighted_pairedExteriorResolventRow
    {ell : ℝ} (b d γ : ℝ) (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hscale : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹)) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * pairedExteriorResolventRow b d γ (a n))
      atTop (𝓝 (2 * ell⁻¹)) := by
  have h := hscale.mul ((tendsto_mul_pairedExteriorResolventRow b d γ).comp ha)
  rw [mul_comm ell⁻¹ (2 : ℝ)] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0] with n hn
  dsimp [Function.comp_def]
  field_simp [hn.ne']

/-- Each unit of exterior multiplicity contributes at least `2 / ell` to any
cofinal logarithmic upper bound on the positive resolvent prefix. -/
theorem exteriorMultiplicity_le_of_pairedResolventPrefix
    (χ : PontryaginDual C𝔽) {b ell c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (t : ℝ) (a : ℕ → ℝ) (hpos : ∀ j, 0 < a j) (ha : Tendsto a atTop atTop)
    (hscale : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹))
    (hupper : ∃ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range n, pairedExteriorResolventTrace χ b t (a j)) ≤
        c * Real.log (n + 1))
    (s : Finset ExteriorZeros(χ, b)) :
    (2 * ell⁻¹) * (∑ z ∈ s, (divHecke χ z.val : ℝ)) ≤ c := by
  by_contra! hbad
  let w (z : ExteriorZeros(χ, b)) : ℝ := divHecke χ z.val
  let u (j : ℕ) : ℝ := ∑ z ∈ s, w z *
    pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) (a j)
  let d : ℝ := (2 * ell⁻¹) * ∑ z ∈ s, w z
  have hd : c < d := hbad
  let q := (c + d) / 2
  have hcq : c < q := by dsimp [q]; linarith
  have hqd : q < d := by dsimp [q]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * u n) atTop (𝓝 d) := by
    have h := tendsto_finsetSum s fun z _ ↦
      (tendsto_weighted_pairedExteriorResolventRow b (z.val.re - 1 / 2)
        (z.val.im - t) a ha hscale).const_mul (w z)
    simpa only [u, d, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using h
  have hrow := harmonicPrefix_eventually_ge_of_lt_weighted_limit (hc.trans hcq.le) hqd hlim
  have hsum (n : ℕ) :
      ∑ j ∈ Finset.range n, u j ≤ ∑ j ∈ Finset.range n, pairedExteriorResolventTrace χ b t (a j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (summable_pairedExteriorResolventTrace χ hb (hpos j) t).sum_le_tsum s
      (fun z _ ↦ mul_nonneg (by dsimp [w]; exact_mod_cast z.property.1.le)
        (pairedExteriorResolventRow_nonneg hb z.property.2 (hpos j) _))
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log ((n : ℝ) + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Real.log_pos (by exact_mod_cast show 1 < n + 1 by omega)
  obtain ⟨n, hn, hl, hp⟩ := (hupper.and_eventually (hrow.and hlog)).exists
  exact (not_lt_of_ge ((hl.trans (hsum n)).trans hn)) (mul_lt_mul_of_pos_right hcq hp)

/-- A cofinal logarithmic upper bound on the positive resolvent prefix forces
the exterior divisor to have finite support. -/
theorem finite_exteriorZeros_of_pairedResolventPrefix
    (χ : PontryaginDual C𝔽) {b ell c : ℝ} (hb : 0 < b) (hell : 0 < ell) (hc : 0 ≤ c)
    (t : ℝ) (a : ℕ → ℝ) (hpos : ∀ j, 0 < a j) (ha : Tendsto a atTop atTop)
    (hscale : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹))
    (hupper : ∃ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range n, pairedExteriorResolventTrace χ b t (a j)) ≤
        c * Real.log (n + 1)) :
    Finite ExteriorZeros(χ, b) := by
  classical
  apply not_infinite_iff_finite.mp
  intro hinfinite
  let _ : Infinite ExteriorZeros(χ, b) := hinfinite
  have hp : 0 < 2 * ell⁻¹ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (c / (2 * ell⁻¹))
  obtain ⟨s, hs⟩ := Finset.exists_card_eq (α := ExteriorZeros(χ, b)) k
  have hm : (k : ℝ) ≤ ∑ z ∈ s, (divHecke χ z.val : ℝ) := by
    calc
      _ = ∑ _z ∈ s, (1 : ℝ) := by simp [hs]
      _ ≤ _ := Finset.sum_le_sum fun z _ ↦ by
        exact_mod_cast (Int.add_one_le_iff.mpr z.property.1 : 0 + 1 ≤ divHecke χ z.val)
  have hc' := exteriorMultiplicity_le_of_pairedResolventPrefix χ hb hc t a hpos ha hscale hupper s
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm hp.le).trans hc'))
    (by simpa [mul_comm] using (div_lt_iff₀ hp).mp hk)

/-- At arbitrarily narrow widths the summed resolvent prefix has a cofinal logarithmic
upper bound with coefficient strictly below the contribution of one exterior row. -/
def PairedResolventPrefixStrictBound (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (α : ℝ), 0 < α →
    ∃ b ∈ Ioo 0 α, ∃ ell > 0, ∃ t : ℝ, ∃ a : ℕ → ℝ,
      (∀ j, 0 < a j) ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹) ∧
      ∃ c ∈ Ico 0 (2 * ell⁻¹), ∃ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.range n, pairedExteriorResolventTrace χ b t (a j)) ≤
          c * Real.log (n + 1)

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: A cofinal logarithmic upper bound below the one-row coefficient
already implies the positive-width identity. -/
theorem positiveWidthIdentity_of_pairedResolventPrefixStrict
    (hcomparison : PairedResolventPrefixStrictBound F) :
    GRHCriterion.positiveWidthIdentity F := by
  classical
  apply positiveWidthIdentity_of_pairedResolventPrefix
  intro χ α hα
  obtain ⟨b, hb, ell, hell, t, a, hpos, ha, hscale, c, hc, hupper⟩ := hcomparison χ α hα
  let _ : IsEmpty ExteriorZeros(χ, b) := ⟨fun z ↦ by
    have hm : (1 : ℝ) ≤ (divHecke χ z.val : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr z.property.1 : 0 + 1 ≤ divHecke χ z.val)
    have h := exteriorMultiplicity_le_of_pairedResolventPrefix χ hb.1 hc.1
      t a hpos ha hscale hupper {z}
    rw [Finset.sum_singleton] at h
    have hrow : 2 * ell⁻¹ ≤ (2 * ell⁻¹) * (divHecke χ z.val : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * ell⁻¹)
    exact (not_lt_of_ge (hrow.trans h)) hc.2⟩
  refine ⟨b, hb, ell, hell, t, a, hpos, ha, hscale, ?_⟩
  intro ε hε
  apply (Eventually.of_forall ?_).frequently
  intro n
  have hn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa [pairedExteriorResolventTrace] using mul_nonneg hε.le hn

open MeasureTheory

private theorem continuous_shiftedResolvent (c γ : ℝ) (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ c / (c ^ 2 + (γ - t) ^ 2)) := by
  refine continuous_const.div
    (continuous_const.add ((continuous_const.sub continuous_id).pow 2)) ?_
  intro t
  change c ^ 2 + (γ - t) ^ 2 ≠ 0
  exact ne_of_gt (show 0 < c ^ 2 + (γ - t) ^ 2 by positivity)

private theorem shiftedResolvent_intervalIntegral (c γ T : ℝ) (hc : 0 < c) :
    (∫ t in -T..T, c / (c ^ 2 + (γ - t) ^ 2)) =
      Real.arctan ((T - γ) / c) + Real.arctan ((T + γ) / c) := by
  let f (t : ℝ) := Real.arctan ((t - γ) / c)
  have hderiv (t : ℝ) : HasDerivAt f (c / (c ^ 2 + (γ - t) ^ 2)) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - γ) / c) (1 / c) t :=
      ((hasDerivAt_id t).sub_const γ).div_const c
    have h := (Real.hasDerivAt_arctan ((t - γ) / c)).comp t hlin
    have hden : 0 < c ^ 2 + (γ - t) ^ 2 := by positivity
    have hden' : 1 + ((t - γ) / c) ^ 2 = (c ^ 2 + (γ - t) ^ 2) / c ^ 2 := by
      field_simp [hc.ne']
      ring
    have heq : 1 / (1 + ((t - γ) / c) ^ 2) * (1 / c) =
        c / (c ^ 2 + (γ - t) ^ 2) := by
      rw [hden']
      field_simp [hc.ne', hden.ne']
    rw [heq] at h
    exact h
  have hint : IntervalIntegrable (fun t : ℝ ↦ c / (c ^ 2 + (γ - t) ^ 2)) volume (-T) T :=
    (continuous_shiftedResolvent c γ hc).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint]
  dsimp [f]
  rw [show -T - γ = -(T + γ) by ring, neg_div, Real.arctan_neg, sub_neg_eq_add]

private theorem tendsto_arctan_ordinateWindow {a : ℝ → ℝ} (y c : ℝ)
    (hpos : 0 ≤ y) (ha : ∀ T > 0, 0 < a T)
    (hscale : Tendsto (fun T ↦ a T / T) atTop (𝓝 0)) :
    Tendsto (fun T ↦ Real.arctan ((T + c) / (a T + y))) atTop (𝓝 (Real.pi / 2)) := by
  have hn : Tendsto (fun T ↦ a T / T + y / T) atTop (𝓝 0) := by
    simpa only [add_zero, id_eq] using hscale.add (tendsto_id.const_div_atTop y)
  have hd : Tendsto (fun T : ℝ ↦ 1 + c / T) atTop (𝓝 1) := by
    simpa only [add_zero, id_eq] using tendsto_const_nhds.add (tendsto_id.const_div_atTop c)
  have hsmall : Tendsto (fun T ↦ (a T + y) / (T + c)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := hn.div hd one_ne_zero
      simp only [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-c)] with T hT hcT
      have hTc : 0 < T + c := by linarith
      change (a T / T + y / T) / (1 + c / T) = (a T + y) / (T + c)
      have hden : 1 + c / T = (T + c) / T := by field_simp
      rw [← add_div, hden]
      field_simp [hT.ne', hTc.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-c)] with T hT hcT
      change 0 < (a T + y) / (T + c)
      exact div_pos (add_pos_of_pos_of_nonneg (ha T hT) hpos) (by linarith)
  have hbig : Tendsto (fun T ↦ (T + c) / (a T + y)) atTop atTop := by
    have h := hsmall.inv_tendsto_nhdsGT_zero
    change Tendsto (fun T ↦ ((a T + y) / (T + c))⁻¹) atTop atTop at h
    simpa only [inv_div] using h
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hbig

private theorem tendsto_shiftedResolvent_ordinateWindow {a : ℝ → ℝ} (y γ : ℝ)
    (hpos : 0 ≤ y) (ha : ∀ T > 0, 0 < a T)
    (hscale : Tendsto (fun T ↦ a T / T) atTop (𝓝 0)) :
    Tendsto (fun T ↦ ∫ t in -T..T,
      (a T + y) / ((a T + y) ^ 2 + (γ - t) ^ 2)) atTop (𝓝 Real.pi) := by
  have h := (tendsto_arctan_ordinateWindow y (-γ) hpos ha hscale).add
    (tendsto_arctan_ordinateWindow y γ hpos ha hscale)
  rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [shiftedResolvent_intervalIntegral _ _ _ (add_pos_of_pos_of_nonneg (ha T hT) hpos),
    sub_eq_add_neg]

private theorem tendsto_pairedExteriorResolvent_ordinateWindow {a : ℝ → ℝ}
    {b d : ℝ} (hb : 0 < b) (hd : b < d) (γ : ℝ)
    (ha : ∀ T > 0, 0 < a T)
    (hscale : Tendsto (fun T ↦ a T / T) atTop (𝓝 0)) :
    Tendsto (fun T ↦ ∫ t in -T..T,
      pairedExteriorResolventRow b d (γ - t) (a T)) atTop (𝓝 (2 * Real.pi)) := by
  have hp : 0 ≤ d + b := by linarith
  have hm : 0 ≤ d - b := by linarith
  have h := (tendsto_shiftedResolvent_ordinateWindow (d + b) γ hp ha hscale).add
    (tendsto_shiftedResolvent_ordinateWindow (d - b) γ hm ha hscale)
  rw [← two_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hcont (r : ℝ) (hr : 0 ≤ r) :
      Continuous (fun t : ℝ ↦ (a T + r) / ((a T + r) ^ 2 + (γ - t) ^ 2)) :=
    continuous_shiftedResolvent _ _ (add_pos_of_pos_of_nonneg (ha T hT) hr)
  simp only [pairedExteriorResolventRow, intervalIntegral.integral_add
    ((hcont _ hp).intervalIntegrable _ _) ((hcont _ hm).intervalIntegrable _ _)]

private def exteriorOrdinateRow (χ : PontryaginDual C𝔽) (b a : ℝ)
    (z : ExteriorZeros(χ, b)) (t : ℝ) : ℝ :=
  (divHecke χ z.val : ℝ) * pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a

private theorem exteriorOrdinateRow_nonneg (χ : PontryaginDual C𝔽) {b a : ℝ}
    (hb : 0 < b) (ha : 0 < a) (z : ExteriorZeros(χ, b)) (t : ℝ) :
    0 ≤ exteriorOrdinateRow χ b a z t := by
  unfold exteriorOrdinateRow
  exact mul_nonneg (by exact_mod_cast z.property.1.le)
    (pairedExteriorResolventRow_nonneg hb z.property.2 ha _)

private theorem continuous_exteriorOrdinateRow (χ : PontryaginDual C𝔽) {b a : ℝ}
    (hb : 0 < b) (ha : 0 < a) (z : ExteriorZeros(χ, b)) :
    Continuous (exteriorOrdinateRow χ b a z) := by
  have hplus : 0 < a + (z.val.re - 1 / 2 + b) := by linarith [z.property.2]
  have hminus : 0 < a + (z.val.re - 1 / 2 - b) := by linarith [z.property.2]
  unfold exteriorOrdinateRow pairedExteriorResolventRow
  exact continuous_const.mul
    ((continuous_shiftedResolvent _ _ hplus).add (continuous_shiftedResolvent _ _ hminus))

private theorem pairedExteriorResolventTrace_continuousOn (χ : PontryaginDual C𝔽)
    {b a T : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ContinuousOn (fun t ↦ pairedExteriorResolventTrace χ b t a) (Icc (-T) T) := by
  let i : ExteriorZeros(χ, b) → {z : ℂ // 0 < divHecke χ z} :=
    fun z ↦ ⟨z.val, z.property.1⟩
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun u : {u : ℂ // 0 < divHecke χ u} ↦ u.val) h
  let K := (a + 1) * (2 * ((1 + T) ^ 2 / a ^ 2 + 1))
  have hs := (explicitFormulaCompletedHeckeL_summable_divisor_div_sq χ).comp_injective hi
  have hmajor := hs.mul_left (2 * K)
  refine continuousOn_tsum (fun z ↦ (continuous_exteriorOrdinateRow χ hb ha z).continuousOn)
    hmajor (fun z t ht ↦ ?_)
  have hd := z.property.2
  have hstrip := explicitFormulaCompletedHeckeL_zero_re_mem χ z.property.1
  have hp := shiftedResolvent_le_decay (c := a + (z.val.re - 1 / 2 + b))
    ha (by linarith) (by linarith [hstrip.2]) z.val.im t
  have hm := shiftedResolvent_le_decay (c := a + (z.val.re - 1 / 2 - b))
    ha (by linarith) (by linarith [hstrip.2]) z.val.im t
  have hK : (a + 1) * (2 * ((1 + |t|) ^ 2 / a ^ 2 + 1)) ≤ K := by
    dsimp [K]
    have ht' : |t| ≤ T := abs_le.mpr ht
    gcongr
  change ‖exteriorOrdinateRow χ b a z t‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (exteriorOrdinateRow_nonneg χ hb ha z t)]
  have hrow : pairedExteriorResolventRow b (z.val.re - 1 / 2) (z.val.im - t) a ≤
      2 * K / (1 + |z.val.im|)^2 := by
    dsimp [pairedExteriorResolventRow]
    rw [mul_div_assoc, two_mul]
    exact add_le_add (hp.trans (by gcongr)) (hm.trans (by gcongr))
  have hz : (0 : ℝ) ≤ (divHecke χ z.val : ℝ) := by exact_mod_cast z.property.1.le
  calc
    _ ≤ (divHecke χ z.val : ℝ) * (2 * K / (1 + |z.val.im|)^2) :=
      mul_le_mul_of_nonneg_left hrow hz
    _ = _ := by dsimp [i, Function.comp_def]; ring

/-- The receiving-center integral normalized by the mass of one paired row. -/
def pairedExteriorResolventOrdinateIntegral (χ : PontryaginDual C𝔽) (b T a : ℝ) : ℝ :=
  (∫ t in -T..T, pairedExteriorResolventTrace χ b t a) / (2 * Real.pi)

private theorem exteriorOrdinateSubset_le_integral (χ : PontryaginDual C𝔽)
    {b a T : ℝ} (hb : 0 < b) (ha : 0 < a) (hT : 0 ≤ T)
    (s : Finset ExteriorZeros(χ, b)) :
    (∑ z ∈ s, ∫ t in -T..T, exteriorOrdinateRow χ b a z t) ≤
      ∫ t in -T..T, pairedExteriorResolventTrace χ b t a := by
  have hcont (z : ExteriorZeros(χ, b)) := continuous_exteriorOrdinateRow χ hb ha z
  have hT' : -T ≤ T := by linarith
  rw [← intervalIntegral.integral_finsetSum (fun z _ ↦ (hcont z).intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on hT'
    ((continuous_finsetSum _ fun z _ ↦ hcont z).intervalIntegrable _ _)
    ((pairedExteriorResolventTrace_continuousOn χ hb ha).intervalIntegrable_of_Icc hT') ?_
  intro t _
  exact (summable_pairedExteriorResolventTrace χ hb ha t).sum_le_tsum s
    (fun z _ ↦ exteriorOrdinateRow_nonneg χ hb ha z t)

/-- Every cofinal constant upper bound on the wide ordinate integral bounds the full
multiplicity of each finite subset of exterior zeros. -/
theorem exteriorMultiplicity_le_of_pairedResolventOrdinateIntegral
    (χ : PontryaginDual C𝔽) {b c : ℝ} (hb : 0 < b)
    (a : ℝ → ℝ) (ha : ∀ T > 0, 0 < a T)
    (hscale : Tendsto (fun T ↦ a T / T) atTop (𝓝 0))
    (hupper : ∃ᶠ T in atTop, pairedExteriorResolventOrdinateIntegral χ b T (a T) ≤ c)
    (s : Finset ExteriorZeros(χ, b)) :
    ∑ z ∈ s, (divHecke χ z.val : ℝ) ≤ c := by
  let u (T : ℝ) := (∑ z ∈ s, ∫ t in -T..T, exteriorOrdinateRow χ b (a T) z t) / (2 * Real.pi)
  have hlim_row (z : ExteriorZeros(χ, b)) : Tendsto
      (fun T ↦ ∫ t in -T..T, exteriorOrdinateRow χ b (a T) z t) atTop
      (𝓝 ((divHecke χ z.val : ℝ) * (2 * Real.pi))) := by
    simpa only [exteriorOrdinateRow, intervalIntegral.integral_const_mul] using
      (tendsto_pairedExteriorResolvent_ordinateWindow hb z.property.2 z.val.im ha
        hscale).const_mul (divHecke χ z.val : ℝ)
  have hlim' := tendsto_finsetSum s fun z _ ↦ hlim_row z
  have hlim : Tendsto u atTop (𝓝 (∑ z ∈ s, (divHecke χ z.val : ℝ))) := by
    have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simpa only [u, ← Finset.sum_mul, mul_div_cancel_right₀ _ hp] using
      hlim'.div_const (2 * Real.pi)
  by_contra! hbad
  have ht := hlim.eventually (lt_mem_nhds hbad)
  have hle : ∀ᶠ T in atTop, u T ≤ pairedExteriorResolventOrdinateIntegral χ b T (a T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_le_div_of_nonneg_right
      (exteriorOrdinateSubset_le_integral χ hb (ha T hT) hT.le s) (by positivity)
  obtain ⟨T, hT, hlow, hle⟩ := (hupper.and_eventually (ht.and hle)).exists
  exact hlow.not_ge (hle.trans hT)

/-- A wide ordinate integral strictly below one excludes all right exterior zeros. -/
theorem isEmpty_exteriorZeros_of_pairedResolventOrdinateIntegral
    (χ : PontryaginDual C𝔽) {b c : ℝ} (hb : 0 < b) (hc : c < 1)
    (a : ℝ → ℝ) (ha : ∀ T > 0, 0 < a T)
    (hscale : Tendsto (fun T ↦ a T / T) atTop (𝓝 0))
    (hupper : ∃ᶠ T in atTop, pairedExteriorResolventOrdinateIntegral χ b T (a T) ≤ c) :
    IsEmpty ExteriorZeros(χ, b) := by
  classical
  refine ⟨fun z ↦ ?_⟩
  have h := exteriorMultiplicity_le_of_pairedResolventOrdinateIntegral χ hb a ha hscale hupper {z}
  rw [Finset.sum_singleton] at h
  have hm : (1 : ℝ) ≤ (divHecke χ z.val : ℝ) := by
    exact_mod_cast (Int.add_one_le_iff.mpr z.property.1 : 0 + 1 ≤ divHecke χ z.val)
  exact hc.not_ge (hm.trans h)

/-- The wide ordinate criterion uses a sublinear receiving scale and a cofinal upper
bound below the mass of one row at each arbitrarily narrow width. -/
def PairedResolventOrdinateBound (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (α : ℝ), 0 < α →
    ∃ b ∈ Ioo 0 α, ∃ a : ℝ → ℝ, (∀ T > 0, 0 < a T) ∧
      Tendsto (fun T ↦ a T / T) atTop (𝓝 0) ∧
      ∃ c < 1, ∃ᶠ T in atTop, pairedExteriorResolventOrdinateIntegral χ b T (a T) ≤ c

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: The wide ordinate integral criterion implies the positive-width identity. -/
theorem positiveWidthIdentity_of_pairedResolventOrdinate
    (hcomparison : PairedResolventOrdinateBound F) :
    GRHCriterion.positiveWidthIdentity F := by
  apply GRHCriterion.positiveWidthIdentity_of_zerosOnCriticalLine F
  have hright (χ : PontryaginDual C𝔽) (z : ℂ)
      (hz : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) z) :
      z.re ≤ 1 / 2 := by
    by_contra! hbad
    obtain ⟨b, hb, a, ha, hscale, c, hc, hupper⟩ :=
      hcomparison χ (z.re - 1 / 2) (sub_pos.mpr hbad)
    exact (isEmpty_exteriorZeros_of_pairedResolventOrdinateIntegral χ hb.1 hc
      a ha hscale hupper).false ⟨z, divHecke_pos_of_order_pos χ z hz, hb.2⟩
  intro χ z hz
  have href : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ⁻¹) (1 - z) :=
    (explicitFormulaCompletedHeckeL_order_reflect χ z).symm ▸ hz
  have hleft := hright χ⁻¹ (1 - z) href
  rw [Complex.sub_re, Complex.one_re] at hleft
  linarith [hright χ z hz]

private theorem gaussian_le_invSq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Real.exp (-(y / a)^2) ≤ (2 * (1 + a^2)) / (1 + |y|)^2 := by
  have hsq : (1 + |y|)^2 ≤ 2 * (1 + y^2) := by
    nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have heq : y^2 = a^2 * (y / a)^2 := by
    field_simp [ha.ne']
  have hmajor : (1 + |y|)^2 ≤ 2 * (1 + a^2) * (1 + (y / a)^2) := by
    calc
      _ ≤ 2 * (1 + y^2) := hsq
      _ ≤ _ := by rw [heq]; nlinarith [sq_nonneg a, sq_nonneg (y / a)]
  have hexp : 1 + (y / a)^2 ≤ Real.exp ((y / a)^2) := by
    simpa [add_comm] using Real.add_one_le_exp ((y / a)^2)
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  simpa only [one_mul] using hmajor.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- The sum of the positive exterior depths, weighted by the Gaussian at scale `a`. -/
def gaussianExteriorDepth (χ : PontryaginDual C𝔽) (b a : ℝ) : ℝ :=
  ∑' z : ExteriorZeros(χ, b), (divHecke χ z.val : ℝ) * (z.val.re - (1 / 2 + b)) *
    Real.exp (-(z.val.im / a)^2)

/-- The inverse-square divisor count suffices for summability of the Gaussian depth sum. -/
theorem summable_gaussianExteriorDepth (χ : PontryaginDual C𝔽) {b a : ℝ}
    (hb : 0 < b) (ha : 0 < a) :
    Summable (fun z : ExteriorZeros(χ, b) ↦ (divHecke χ z.val : ℝ) *
      (z.val.re - (1 / 2 + b)) * Real.exp (-(z.val.im / a)^2)) := by
  let i : ExteriorZeros(χ, b) → {z : ℂ // 0 < divHecke χ z} := fun z ↦ ⟨z.val, z.property.1⟩
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun u : {z : ℂ // 0 < divHecke χ z} ↦ u.val) h
  have hs := ((explicitFormulaCompletedHeckeL_summable_divisor_div_sq χ).comp_injective hi).mul_left
    (2 * (1 + a^2))
  refine Summable.of_nonneg_of_le (fun z ↦ ?_) (fun z ↦ ?_) hs
  · have hm : (0 : ℝ) ≤ (divHecke χ z.val : ℝ) := by exact_mod_cast z.property.1.le
    have hd : 0 ≤ z.val.re - (1 / 2 + b) := by linarith [z.property.2]
    exact mul_nonneg (mul_nonneg hm hd) (Real.exp_pos _).le
  · have hm : (0 : ℝ) ≤ (divHecke χ z.val : ℝ) := by exact_mod_cast z.property.1.le
    have hd : z.val.re - (1 / 2 + b) ≤ 1 := by
      linarith [(explicitFormulaCompletedHeckeL_zero_re_mem χ z.property.1).2]
    calc
      _ ≤ (divHecke χ z.val : ℝ) * Real.exp (-(z.val.im / a)^2) := by
        simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hm)
          (Real.exp_pos _).le
      _ ≤ (divHecke χ z.val : ℝ) * ((2 * (1 + a^2)) / (1 + |z.val.im|)^2) :=
        mul_le_mul_of_nonneg_left (gaussian_le_invSq ha _) hm
      _ = _ := by dsimp [i, Function.comp_def]; ring

private theorem gaussianWeightedRow_tendsto_mass (y mass : ℝ) :
    Tendsto (fun a : ℝ ↦ mass * Real.exp (-(y / a)^2)) atTop (𝓝 mass) := by
  have hratio : Tendsto (fun a : ℝ ↦ y / a) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul y
  have harg := (hratio.pow 2).neg
  simpa only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero,
    Real.exp_zero, mul_one] using
    (Real.continuous_exp.continuousAt.tendsto.comp harg).const_mul mass

/-- An upper bound tending to zero along cofinally many Gaussian scales excludes every
right exterior zero at the fixed receiving width. -/
theorem isEmpty_rightZeros_of_gaussianExteriorDepth (χ : PontryaginDual C𝔽) {b : ℝ}
    (hb : 0 < b) (upper : ℝ → ℝ) (hlim : Tendsto upper atTop (𝓝 0))
    (hupper : ∃ᶠ a : ℝ in atTop, gaussianExteriorDepth χ b a ≤ upper a) :
    IsEmpty ExteriorZeros(χ, b) := by
  refine ⟨fun z ↦ ?_⟩
  let mass : ℝ := (divHecke χ z.val : ℝ) * (z.val.re - (1 / 2 + b))
  have hm : 0 < mass := by
    apply mul_pos
    · exact_mod_cast z.property.1
    · linarith [z.property.2]
  have hrow := gaussianWeightedRow_tendsto_mass z.val.im mass
  have hsmall := hlim.eventually (gt_mem_nhds (half_pos hm))
  have hlarge := hrow.eventually (lt_mem_nhds (half_lt_self hm))
  obtain ⟨a, haupper, hasmall, halarge, ha⟩ :=
    (hupper.and_eventually (hsmall.and (hlarge.and (eventually_gt_atTop (0 : ℝ))))).exists
  have hle : mass * Real.exp (-(z.val.im / a)^2) ≤ gaussianExteriorDepth χ b a :=
    (summable_gaussianExteriorDepth χ hb ha).le_tsum z (fun w _ ↦ by
      have hm' : (0 : ℝ) ≤ (divHecke χ w.val : ℝ) := by exact_mod_cast w.property.1.le
      have hd' : 0 ≤ w.val.re - (1 / 2 + b) := by linarith [w.property.2]
      exact mul_nonneg (mul_nonneg hm' hd') (Real.exp_pos _).le)
  exact (halarge.trans_le (hle.trans haupper)).not_gt hasmall

/-- The receiving width can vary across the cofinal set of scales. -/
def GaussianExteriorDepthBound (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (α : ℝ), 0 < α →
    ∃ upper : ℝ → ℝ, Tendsto upper atTop (𝓝 0) ∧
      ∃ᶠ a : ℝ in atTop, ∃ b ∈ Ioo 0 α, gaussianExteriorDepth χ b a ≤ upper a

/-- An upper bound over arbitrarily narrow, possibly varying widths excludes all right exterior
zeros. A fixed exterior zero gives a uniformly positive depth whenever `b` stays below half its
distance from the critical line. -/
theorem noRightExterior_of_gaussianExteriorDepthBound
    (hcomparison : GaussianExteriorDepthBound F) (χ : PontryaginDual C𝔽) (s : ℂ)
    (hs : 0 < divHecke χ s) : s.re ≤ 1 / 2 := by
  by_contra! hbad
  let α : ℝ := (s.re - 1 / 2) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨upper, hlim, hupper⟩ := hcomparison χ α hα
  let mass : ℝ := (divHecke χ s : ℝ) * α
  have hm : 0 < mass := mul_pos (by exact_mod_cast hs) hα
  have hrow := gaussianWeightedRow_tendsto_mass s.im mass
  have hsmall := hlim.eventually (gt_mem_nhds (half_pos hm))
  have hlarge := hrow.eventually (lt_mem_nhds (half_lt_self hm))
  obtain ⟨a, ⟨b, hb, haupper⟩, hasmall, halarge, ha⟩ :=
    (hupper.and_eventually (hsmall.and (hlarge.and (eventually_gt_atTop (0 : ℝ))))).exists
  let z : ExteriorZeros(χ, b) := ⟨s, hs, by dsimp [α] at hb; linarith [hb.2]⟩
  have hz : (0 : ℝ) ≤ (divHecke χ s : ℝ) := by exact_mod_cast hs.le
  have hle : mass * Real.exp (-(s.im / a)^2) ≤ gaussianExteriorDepth χ b a := by
    calc
      _ ≤ (divHecke χ z.val : ℝ) * (z.val.re - (1 / 2 + b)) *
          Real.exp (-(z.val.im / a)^2) := by
        change _ ≤ (divHecke χ s : ℝ) * (s.re - (1 / 2 + b)) * _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hb.2, show α = (s.re - 1 / 2) / 2 from rfl]) hz)
          (Real.exp_pos _).le
      _ ≤ _ := (summable_gaussianExteriorDepth χ hb.1 ha).le_tsum z (fun w _ ↦ by
        have hm' : (0 : ℝ) ≤ (divHecke χ w.val : ℝ) := by exact_mod_cast w.property.1.le
        have hd' : 0 ≤ w.val.re - (1 / 2 + b) := by linarith [w.property.2]
        exact mul_nonneg (mul_nonneg hm' hd') (Real.exp_pos _).le)
  exact (halarge.trans_le (hle.trans haupper)).not_gt hasmall

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: A cofinal upper tending to zero for the Gaussian exterior depth sum,
at arbitrarily narrow receiving widths, gives the positive-width identity. -/
theorem positiveWidthIdentity_of_gaussianExteriorDepthBound
    (hcomparison : GaussianExteriorDepthBound F) :
    GRHCriterion.positiveWidthIdentity F := by
  apply positiveWidthIdentity_of_noRightExterior
  intro χ z hz
  exact noRightExterior_of_gaussianExteriorDepthBound hcomparison χ z
    (divHecke_pos_of_order_pos χ z hz)

end PairedResolvent

section Rational

open Complex MeasureTheory
open scoped ComplexConjugate Real

private abbrev thetaPair := HurwitzZeta.hurwitzEvenFEPair 0

private theorem thetaKernel_real_nonneg (u : ℝ) (hu : 0 < u) : 0 ≤ (thetaPair.f_modif u).re := by
  have hlarge (v : ℝ) (hv : 1 < v) : 0 ≤ (thetaPair.f_modif v).re := by
    have hsum := HurwitzZeta.hasSum_int_evenKernel₀ 0 (zero_lt_one.trans hv)
    have hnn := hsum.nonneg (fun n ↦ by split <;> positivity)
    simpa [WeakFEPair.f_modif, WeakFEPair.f, thetaPair, HurwitzZeta.hurwitzEvenFEPair,
      indicator_of_mem (mem_Ioi.mpr hv), indicator_of_notMem (notMem_Ioo_of_ge hv.le)] using hnn
  rcases lt_trichotomy u 1 with h | rfl | h
  · have hinv : 1 < 1 / u := (lt_one_div one_pos hu).2 (by simpa using h)
    have hr := thetaPair.hf_modif_FE (1 / u) (one_div_pos.mpr hu)
    have hg : thetaPair.g_modif = thetaPair.f_modif := by
      simp [WeakFEPair.f_modif, WeakFEPair.g_modif, thetaPair, HurwitzZeta.hurwitzEvenFEPair,
        HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
    rw [hg] at hr
    rw [show 1 / (1 / u) = u by simp] at hr
    rw [hr]
    simpa only [smul_eq_mul, show thetaPair.ε = 1 by rfl, one_mul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] using
      mul_nonneg (Real.rpow_nonneg (one_div_pos.mpr hu).le thetaPair.k) (hlarge _ hinv)
  · simp [WeakFEPair.f_modif]
  · exact hlarge u h

private def thetaIntegrand (s u : ℝ) : ℂ := (u : ℂ) ^ ((s : ℂ) / 2 - 1) • thetaPair.f_modif u

private theorem thetaIntegrand_int (s : ℝ) : IntegrableOn (thetaIntegrand s) (Ioi 0) :=
  (thetaPair.isStrongFEPair_toStrongFEPair.hasMellin ((s : ℂ) / 2)).1

private theorem thetaIntegrand_re {u : ℝ} (hu : 0 < u) (s : ℝ) :
    (thetaIntegrand s u).re = u ^ (s / 2 - 1) * (thetaPair.f_modif u).re := by
  unfold thetaIntegrand
  rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow hu.le,
    smul_eq_mul]
  simp [mul_re]

private theorem completedRiemannZeta₀_ofReal_re_le_endpoints (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (completedRiemannZeta₀ (s : ℂ)).re ≤
      (completedRiemannZeta₀ 0).re + (completedRiemannZeta₀ 1).re := by
  have hform (s : ℝ) : (completedRiemannZeta₀ (s : ℂ)).re =
      (∫ u in Ioi (0 : ℝ), (thetaIntegrand s u).re) / 2 := by
    have hI : (∫ u in Ioi (0 : ℝ), (thetaIntegrand s u).re) =
        (∫ u in Ioi (0 : ℝ), thetaIntegrand s u).re := integral_re (thetaIntegrand_int s)
    rw [hI]
    change ((∫ u in Ioi (0 : ℝ), thetaIntegrand s u) / (2 : ℂ)).re = _
    rw [div_eq_mul_inv, ← ofReal_ofNat, ← ofReal_inv, div_eq_mul_inv]
    simp [mul_re]
  have hineq :
      ∫ u in Ioi (0 : ℝ), (thetaIntegrand s u).re ≤
        ∫ u in Ioi (0 : ℝ), (thetaIntegrand 0 u).re + (thetaIntegrand 1 u).re := by
    refine setIntegral_mono_on (thetaIntegrand_int s).re
      ((thetaIntegrand_int 0).re.add (thetaIntegrand_int 1).re) measurableSet_Ioi ?_
    intro u hu
    have hu0 : 0 < u := hu
    simp only [thetaIntegrand_re hu0]
    by_cases h : 1 ≤ u
    · refine le_add_of_nonneg_of_le (mul_nonneg (Real.rpow_nonneg hu0.le _)
        (thetaKernel_real_nonneg u hu0)) ?_
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h (by linarith))
        (thetaKernel_real_nonneg u hu0)
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (Real.rpow_nonneg hu0.le _)
        (thetaKernel_real_nonneg u hu0))
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hu0 (le_of_not_ge h) (by linarith)) (thetaKernel_real_nonneg u hu0)
  have hI0 : IntegrableOn (fun u ↦ (thetaIntegrand 0 u).re) (Ioi 0) := (thetaIntegrand_int 0).re
  have hI1 : IntegrableOn (fun u ↦ (thetaIntegrand 1 u).re) (Ioi 0) := (thetaIntegrand_int 1).re
  rw [integral_add hI0 hI1] at hineq
  rw [hform s, ← ofReal_zero, ← ofReal_one, hform 0, hform 1]
  linarith

/-- Riemann zeta has no real zeros in the open unit interval. -/
private theorem riemannZeta_ofReal_ne_zero_in_unit (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    riemannZeta (s : ℂ) ≠ 0 := by
  have htheta := completedRiemannZeta₀_ofReal_re_le_endpoints s h0.le h1.le
  have hp : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have ht1 : (completedRiemannZeta₀ 1).re < 3 / 2 := by
    rw [completedRiemannZeta₀_one]
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_log (by linarith : 0 ≤ 4 * Real.pi),
      ← ofReal_sub, ← ofReal_ofNat, ← ofReal_div, ← ofReal_one, ← ofReal_add, ofReal_re]
    linarith [Real.log_nonneg hp, Real.eulerMascheroniConstant_lt_two_thirds]
  have ht0 : (completedRiemannZeta₀ 0).re < 3 / 2 := by
    have heq : completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1 := by
      simpa only [sub_self] using completedRiemannZeta₀_one_sub 1
    rwa [heq]
  have hrec : 4 ≤ 1 / s + 1 / (1 - s) := by
    have h : 0 < 1 - s := by linarith
    have heq : 1 / s + 1 / (1 - s) = 1 / (s * (1 - s)) := by
      field_simp [h0.ne', h.ne']
      ring
    rw [heq]
    exact (le_div_iff₀ (mul_pos h0 h)).2 (by nlinarith [sq_nonneg (s - 1 / 2)])
  have hc : (completedRiemannZeta (s : ℂ)).re < 0 := by
    rw [completedRiemannZeta_eq, ← ofReal_one, ← ofReal_div, ← ofReal_sub, ← ofReal_div]
    simp only [sub_re, ofReal_re]
    linarith
  intro hz
  have hsn : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  have hγ : Gammaℝ (s : ℂ) ≠ 0 := by
    exact Gammaℝ_ne_zero_of_re_pos (by simpa using h0)
  have hzc := (div_eq_zero_iff.mp ((riemannZeta_def_of_ne_zero hsn).symm.trans hz)).resolve_right hγ
  rw [hzc, zero_re] at hc
  exact lt_irrefl _ hc

local notation "χ₀" => (1 : PontryaginDual (IdeleClassGroup (𝓞 ℚ) ℚ))
local notation "L" => explicitFormulaCompletedHeckeL χ₀
local notation "D" => (MeromorphicOn.divisor L univ)
local notation "RightZeros(" b ")" => {z : ℂ // 0 < D z ∧ b < Complex.re z - 1 / 2}

private theorem rational_zeta_meromorphic : MeromorphicOn riemannZeta univ := by
  simpa only [DirichletCharacter.LFunction_modOne_eq] using meromorphic_dirichletLFunction
    (1 : DirichletCharacter ℂ 1)

private theorem trivialRat_order_eq_zeta {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt L s = meromorphicOrderAt riemannZeta s := by
  exact (meromorphicOrderAt_finiteHeckeL_continuation χ₀ rational_zeta_meromorphic
    (fun z ↦ (dedekindZeta_rat_eq_riemannZeta z.property).symm.trans
      (finiteHeckeL_one_eq_dedekindZeta z).symm) hs).symm

private theorem trivialRat_zeta_eq_zero {s : ℂ} (hs : 0 < s.re) (hD : 0 < D s) :
    riemannZeta s = 0 := by
  have ho : 0 < meromorphicOrderAt riemannZeta s := by
    rw [← trivialRat_order_eq_zeta hs, meromorphicOrderAt_eq_divHecke]
    exact_mod_cast hD
  have hlim := tendsto_zero_of_meromorphicOrderAt_pos ho
  have hs1 : s ≠ 1 := by
    intro hz
    subst s
    have hsub : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ z - 1) 1 := by fun_prop
      have hlim' : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] (1 : ℂ)) (𝓝 ((1 : ℂ) - 1)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using hlim'
    exact zero_ne_one (tendsto_nhds_unique (by simpa using hsub.mul hlim) riemannZeta_residue_one)
  exact tendsto_nhds_unique ((analyticOn_riemannZeta s hs1).continuousAt.continuousWithinAt.tendsto) hlim

private theorem trivialRat_pos_of_zeta_eq_zero {s : ℂ} (hs : 0 < s.re) (hζ : riemannZeta s = 0) :
    0 < D s := by
  have ha := analyticOn_riemannZeta s (by intro h; exact riemannZeta_one_ne_zero (h ▸ hζ))
  have ho : 0 < meromorphicOrderAt riemannZeta s :=
    lt_of_le_of_ne ha.meromorphicOrderAt_nonneg fun h ↦
      ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h.symm hζ
  rw [← trivialRat_order_eq_zeta hs, meromorphicOrderAt_eq_divHecke] at ho
  exact_mod_cast ho

private theorem rat_no_real_divisor
    {s : ℂ} (hs : 0 < s.re) (hD : 0 < D s) : s.im ≠ 0 := by
  have hζ := trivialRat_zeta_eq_zero hs hD
  have hs1 : s.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hζ
  intro him
  have heq : (s.re : ℂ) = s := Complex.ext (by simp) (by simpa using him.symm)
  apply riemannZeta_ofReal_ne_zero_in_unit s.re hs hs1
  rwa [heq]

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: A cofinal upper slope below the contribution of a conjugate pair excludes
right exterior zeros of the trivial rational Hecke character. -/
theorem trivialRat_no_rightExterior_of_pairedResolventPrefix
    {b ell c : ℝ} (hb : 0 < b) (hell : 0 < ell) (hc : 0 ≤ c) (hstrict : c < 4 * ell⁻¹)
    (t : ℝ) (a : ℕ → ℝ) (hpos : ∀ j, 0 < a j) (ha : Tendsto a atTop atTop)
    (hscale : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / a n) atTop (𝓝 ell⁻¹))
    (hupper : ∃ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range n, pairedExteriorResolventTrace χ₀ b t (a j)) ≤
        c * Real.log (n + 1)) :
    IsEmpty RightZeros(b) := by
  classical
  refine ⟨fun z ↦ ?_⟩
  have hz : 0 < z.val.re := by linarith [z.property.2]
  have hζ := trivialRat_zeta_eq_zero hz z.property.1
  have hζc : riemannZeta (conj z.val) = 0 := by simp [riemannZeta_conj, hζ]
  let w : RightZeros(b) := ⟨conj z.val, by
    have hp : 0 < (conj z.val).re := by simpa using hz
    exact ⟨trivialRat_pos_of_zeta_eq_zero hp hζc, by simpa using z.property.2⟩⟩
  have hzw : z ≠ w := fun h ↦ rat_no_real_divisor hz z.property.1
    (Complex.conj_eq_iff_im.mp (congrArg Subtype.val h).symm)
  have h := exteriorMultiplicity_le_of_pairedResolventPrefix χ₀ hb hc t a hpos ha hscale hupper {z,w}
  rw [Finset.sum_pair hzw] at h
  have hm (r : RightZeros(b)) : (1 : ℝ) ≤ (D r.val : ℝ) := by
    exact_mod_cast (Int.add_one_le_iff.mpr r.property.1 : 0 + 1 ≤ D r.val)
  have hcomp := mul_le_mul_of_nonneg_left (add_le_add (hm z) (hm w))
    (by positivity : 0 ≤ 2 * ell⁻¹)
  have : 4 * ell⁻¹ ≤ c := by linarith only [hcomp.trans h]
  exact hstrict.not_ge this

/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: A rational resolvent prefix centered at zero with cofinal slope below four
for arbitrarily narrow widths implies the Riemann hypothesis. -/
theorem riemannHypothesis_of_trivialRat_pairedResolventPrefix_lt_four
    (hprefix : ∀ α : ℝ, 0 < α → ∃ b ∈ Ioo (0 : ℝ) α, ∃ c ∈ Ico (0 : ℝ) 4,
      ∃ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.range n, pairedExteriorResolventTrace χ₀ b 0 ((j : ℝ) + 1)) ≤
          c * Real.log (n + 1)) :
    RiemannHypothesis := by
  have hright (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
    intro hζ
    obtain ⟨b, hb, c, hc, hupper⟩ := hprefix (s.re - 1 / 2) (by linarith)
    have hp (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
    have ha : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hscale : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 ((1 : ℝ)⁻¹)) := by
      rw [inv_one]
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)) using 1
      funext n
      simp only [Nat.cast_add, Nat.cast_one, div_self (hp n).ne']
    have hempty := trivialRat_no_rightExterior_of_pairedResolventPrefix hb.1
      (by norm_num : (0 : ℝ) < 1) hc.1 (by simpa using hc.2) 0 _ hp ha hscale hupper
    exact hempty.false ⟨s, trivialRat_pos_of_zeta_eq_zero (by linarith) hζ, hb.2⟩
  intro s hz htriv h1
  have hs0 : 0 < s.re := lt_of_not_ge fun hs ↦ htriv ((riemannZeta_eq_zero_iff_of_re_nonpos hs).1 hz)
  have hs1 : s.re ≤ 1 / 2 := le_of_not_gt fun h ↦ hright s h hz
  refine le_antisymm hs1 (le_of_not_gt fun h ↦ ?_)
  have hRe : (1 / 2 : ℝ) < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hsne : s ≠ 0 := by intro hs; simp [hs] at hs0
  have hcomplete : completedRiemannZeta s = 0 := by
    simpa [riemannZeta_def_of_ne_zero hsne, Gammaℝ_ne_zero_of_re_pos hs0] using hz
  apply hright (1 - s) hRe
  rw [riemannZeta_def_of_ne_zero (show 1 - s ≠ 0 by exact sub_ne_zero.mpr h1.symm),
    completedRiemannZeta_one_sub, hcomplete, zero_div]


/-- Paper: Theorem 14.1.0.1, pp. 610–611.
Reconstruction: At arbitrarily narrow widths, a cofinal centered trace bound at four
with receiving-scale offset one half implies the rational Riemann hypothesis. -/
theorem riemannHypothesis_of_trivialRat_halfOffsetPairedResolventTrace
    (hcomparison : ∀ α : ℝ, 0 < α → ∃ᶠ a : ℝ in atTop, ∃ b ∈ Ioo (0 : ℝ) α,
        (a + 1 / 2) * pairedExteriorResolventTrace χ₀ b 0 a ≤ 4) :
    RiemannHypothesis := by
  have hright (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
    intro hζ
    have hs₁ : s.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hζ
    have hgap : 0 < 1 - s.re := sub_pos.mpr hs₁
    have hlarge : ∀ᶠ a : ℝ in atTop, s.im ^ 2 < a * (1 - s.re) :=
      (eventually_gt_atTop (s.im ^ 2 / (1 - s.re))).mono fun _ h ↦ (div_lt_iff₀ hgap).mp h
    obtain ⟨a, ⟨b, hb, htrace⟩, ha, hag⟩ :=
      ((hcomparison (s.re - 1 / 2) (sub_pos.mpr hs)).and_eventually
        ((eventually_gt_atTop (0 : ℝ)).and hlarge)).exists
    let z : RightZeros(b) := ⟨s, trivialRat_pos_of_zeta_eq_zero (by linarith) hζ, hb.2⟩
    have hζc : riemannZeta (conj s) = 0 := by simp [riemannZeta_conj, hζ]
    let w : RightZeros(b) := ⟨conj s, trivialRat_pos_of_zeta_eq_zero (by simpa using
      (show 0 < s.re by linarith)) hζc, by simpa using hb.2⟩
    have hzw : z ≠ w := fun h ↦ rat_no_real_divisor (by linarith : 0 < s.re) z.property.1
      (Complex.conj_eq_iff_im.mp (congrArg Subtype.val h).symm)
    let row (r : RightZeros(b)) :=
      pairedExteriorResolventRow b (r.val.re - 1 / 2) (r.val.im - 0) a
    have hrow : 2 < (a + 1 / 2) * row z := by
      have hg : s.im ^ 2 < a * (1 / 2 - (s.re - 1 / 2)) := by
        rw [show (1 / 2 : ℝ) - (s.re - 1 / 2) = 1 - s.re by ring]
        exact hag
      simpa only [row, z, sub_zero] using
        two_lt_offset_mul_pairedExteriorResolventRow ha hb.1 hb.2 hg
    have hroww : row w = row z := by simp [row, w, z, pairedExteriorResolventRow]
    have hrows (r : RightZeros(b)) : 0 ≤ row r :=
      pairedExteriorResolventRow_nonneg hb.1 r.property.2 ha _
    have hmult (r : RightZeros(b)) : (1 : ℝ) ≤ (D r.val : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr r.property.1 : 0 + 1 ≤ D r.val)
    have hsums := (summable_pairedExteriorResolventTrace χ₀ hb.1 ha 0).sum_le_tsum {z,w}
      (fun r _ ↦ mul_nonneg (by exact_mod_cast r.property.1.le) (hrows r))
    change (∑ r ∈ ({z,w} : Finset RightZeros(b)), (D r.val : ℝ) * row r) ≤
      pairedExteriorResolventTrace χ₀ b 0 a at hsums
    rw [Finset.sum_pair hzw] at hsums
    have hlow : row z + row w ≤ (D z.val : ℝ) * row z + (D w.val : ℝ) * row w := by
      simpa only [one_mul] using add_le_add (mul_le_mul_of_nonneg_right (hmult z) (hrows z))
        (mul_le_mul_of_nonneg_right (hmult w) (hrows w))
    have hscaled := mul_le_mul_of_nonneg_left (hlow.trans hsums)
      (by positivity : 0 ≤ a + 1 / 2)
    rw [hroww, mul_add] at hscaled
    linarith only [hrow, htrace, hscaled]
  intro s hz htriv h1
  have hs0 : 0 < s.re := lt_of_not_ge fun hs ↦ htriv ((riemannZeta_eq_zero_iff_of_re_nonpos hs).1 hz)
  have hs1 : s.re ≤ 1 / 2 := le_of_not_gt fun h ↦ hright s h hz
  refine le_antisymm hs1 (le_of_not_gt fun h ↦ ?_)
  have hRe : (1 / 2 : ℝ) < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hsne : s ≠ 0 := by intro hs; simp [hs] at hs0
  have hcomplete : completedRiemannZeta s = 0 := by
    simpa [riemannZeta_def_of_ne_zero hsne, Gammaℝ_ne_zero_of_re_pos hs0] using hz
  apply hright (1 - s) hRe
  rw [riemannZeta_def_of_ne_zero (show 1 - s ≠ 0 from sub_ne_zero.mpr h1.symm),
    completedRiemannZeta_one_sub, hcomplete, zero_div]

end Rational

section GeometricComparison

open Function MeasureTheory
open scoped NNReal Topology

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "divHecke" => fun (χ : PontryaginDual C𝔽) =>
  MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ" => ideleClassTamagawaMeasure F
local notation "vol" => ((normOneIdeleClassTamagawaMeasure F univ).toReal : ℂ)
attribute [local instance] instIdeleClassMeasurableSec4b instIdeleClassT2Sec4b
  instIdeleClassLocallyCompactSec4b
local notation "ChartChar" =>
  {ψ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, ψ (QuotientGroup.mk (canonicalIdeleNormSection F t)) = 1}
local notation "restriction" =>
  (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)

private def geometricNormSection (F : Type*) [Field F] [NumberField F] :
    ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F :=
  (⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩ :
    IdeleGroup (𝓞 F) F →ₜ* IdeleClassGroup (𝓞 F) F).comp
      ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩

private def geometricChartEquiv (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice (geometricNormSection F) χ) :
    PontryaginDual C₁ ≃ ChartChar where
  toFun ω := ⟨χ ω, hχ.2.2 ω⟩
  invFun ψ := ψ.val.comp restriction
  left_inv := hχ.2.1
  right_inv ψ := by
    apply Subtype.ext
    ext1 g
    let τ := geometricNormSection F
    let t := ideleClassNorm F g
    let k : C₁ := ⟨g / τ t, by
      change ideleClassNorm F (g / τ t) = 1
      rw [map_div, hχ.1 t, div_self']⟩
    have hg : (k : C𝔽) * τ t = g := div_mul_cancel g (τ t)
    have hrestr : χ (ψ.val.comp restriction) k = ψ.val k :=
      DFunLike.congr_fun (hχ.2.1 (ψ.val.comp restriction)) k
    have hχt : χ (ψ.val.comp restriction) (τ t) = 1 := hχ.2.2 _ t
    have hψ : ψ.val (τ t) = 1 := ψ.property t
    change χ (ψ.val.comp restriction) g = ψ.val g
    rw [← hg, map_mul, map_mul, hχt, hψ, mul_one, mul_one, hrestr]

private theorem geometricClassVolume_ne_zero : vol ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hv : 0 < (normOneIdeleClassTamagawaMeasure F univ).toReal := by
    rw [normOneIdeleClassTamagawaMeasure_volume]
    have := NumberField.classNumber_pos F
    have := NumberField.Units.regulator_pos F
    have := NumberField.Units.torsionOrder_pos F
    have := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
    rw [ENNReal.toReal_ofReal (by positivity)]
    positivity
  exact hv.ne'

private theorem nuclearityTestMellin_half_eq (φ : GRHCriterion.tests F)
    (χ : PontryaginDual C𝔽) (z : ℂ) :
    nuclearityTestMellin χ φ.val (z - 1 / 2) =
      vol * GRHCriterion.mellin φ (ideleClassNormTwist χ z) := by
  rw [GRHCriterion.mellin_eq_integral_div_volume, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (geometricClassVolume_ne_zero (F := F))]
  apply integral_congr_ae
  filter_upwards with g
  let N : ℂ := (((ideleClassNorm F g).val : ℝ≥0) : ℝ)
  have hn : N ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _))
  change φ.val.val g * ((χ g : ℂ) * N ^ (z - 1 / 2)) =
    φ.val.val g * ((χ g : ℂ) * N ^ z) * N ^ (-(1 : ℂ) / 2)
  rw [sub_eq_add_neg z, Complex.cpow_add _ _ hn, ← neg_div]
  ring

/-- Paper: Theorems 11.4.3.6 and 11.4.3.9, pp. 604–607. The negative Haar
mass of the smoothed geometric diagonal on a Chapter 14 test.
Deviation: The twist is one half, to agree with the centered Mellin evaluation. -/
def halfTwistGeometricMass (α : ℝ≥0) {s : ℝ} (hs : 1 < s)
    (φ : GRHCriterion.tests F) (U : ℕ → Set C𝔽) : ℂ :=
  -(∫ x, smoothenedHaarDiagonal U
    (projectedConvolutionGeometricHaarKernel (1 / 2) α.coe_nonneg hs φ.val) x ∂μ)

/-- Neither edge of the half-twisted strip contains a zero in the canonical norm chart. -/
def NoHalfTwistEdgeZero (α : ℝ≥0) : Prop :=
  ∀ (χ : ChartChar) (z : ℂ), 0 < divHecke χ.val z →
    |z.re - 1 / 2| ≠ (α : ℝ)

/-- Positive widths with neither edge on a chart zero accumulate at zero. -/
theorem frequently_noHalfTwistEdgeZero :
    ∃ᶠ α : ℝ≥0 in 𝓝[>] 0, NoHalfTwistEdgeZero (F := F) α := by
  classical
  let := idele_secondCountable F
  let : SecondCountableTopology C𝔽 := inferInstanceAs
    (SecondCountableTopology (IdeleGroup (𝓞 F) F ⧸ IdeleGroup.principalSubgroup (𝓞 F) F))
  have hK : IsCompact (C₁ : Set C𝔽) :=
    isCompact_iff_compactSpace.mpr (ideleClassGroup_finiteness F).2.1
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : LocallyCompactSpace C₁ := hK.isClosed.locallyCompactSpace
  let : SecondCountableTopology C₁ := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual C₁) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap C₁ Circle).secondCountableTopology
  let : Countable (PontryaginDual C₁) := countable_of_Lindelof_of_discrete
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice (geometricNormSection F)
    (canonicalIdeleNormSection_rightInverse F)
  let : Countable ChartChar := Countable.of_equiv _ (geometricChartEquiv χ hχ)
  let Z (ψ : ChartChar) := {z : ℂ // 0 < divHecke ψ.val z}
  let (ψ : ChartChar) : Countable (Z ψ) := by
    let f (z : Z ψ) := (divHecke ψ.val z.val : ℝ) / (1 + |z.val.im|) ^ 2
    have hf : Summable f := explicitFormulaCompletedHeckeL_summable_divisor_div_sq ψ.val
    have hsupp : support f = univ := eq_univ_of_forall fun z ↦
      mem_support.mpr (div_ne_zero (Int.cast_ne_zero.mpr z.property.ne') (by positivity))
    exact countable_univ_iff.mp (hsupp ▸ hf.countable_support)
  let edge (z : Σ ψ, Z ψ) : ℝ := |z.2.val.re - 1 / 2|
  have hd : Dense (range edge)ᶜ := (countable_range edge).dense_compl ℝ
  rw [Filter.frequently_iff]
  intro A hA
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hA
  obtain ⟨a, ha, hnot⟩ := hd.inter_open_nonempty (Ioo (0 : ℝ) (b : ℝ)) isOpen_Ioo
    (nonempty_Ioo.mpr (by exact_mod_cast hb))
  let w : ℝ≥0 := ⟨a, ha.1.le⟩
  refine ⟨w, hsub ⟨ha.1, ha.2⟩, ?_⟩
  intro ψ z hz he
  exact hnot ⟨⟨ψ, ⟨z, hz⟩⟩, he⟩

/-- Paper: Theorems 11.4.3.6, 11.4.3.9 and 14.1.0.1, pp. 604–610.
At an edge-free half-width, the smoothed geometric diagonal at half twist
gives the Chapter 14 spectral sum with its full multiplicities and Haar normalization. -/
theorem halfTwistGeometricMass_eq_volume_mul_spectralSum (α : ℝ≥0)
    (hEdge : NoHalfTwistEdgeZero (F := F) α) {s : ℝ} (hs : 1 < s)
    (φ : GRHCriterion.tests F) (U : ℕ → Set C𝔽)
    (hU : IsDPrimeSequence μ U) (hc : IsCompact (closure (U 0))) :
    halfTwistGeometricMass α hs φ U = vol * GRHCriterion.spectralSum α φ := by
  classical
  let τ := geometricNormSection F
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice τ
    (canonicalIdeleNormSection_rightInverse F)
  have hφ : φ.val.val 1 = 0 := by
    apply notMem_support.mp
    intro h
    have hn := φ.property (subset_tsupport _ h)
    change 1 < ideleClassNorm F 1 at hn
    rw [map_one] at hn
    exact (lt_irrefl _ hn)
  let ord (ω : PontryaginDual C₁) (z : ℂ) :=
    meromorphicOrderAt (continuedCompletedHeckeL (F := F) (χ ω)) z
  have hord (ω : PontryaginDual C₁) (z : ℂ) :
      ord ω z = (divHecke (χ ω) z : WithTop ℤ) :=
    meromorphicOrderAt_eq_divHecke (χ ω) z
  let Z := {z : PontryaginDual C₁ × ℂ // z.2.re - 1 / 2 ∈ Icc (-(α : ℝ)) α ∧
    0 < ord z.1 z.2}
  let Y := {z : ChartChar × ℂ // 0 < divHecke z.1.val z.2 ∧
    |z.2.re - 1 / 2| ≤ (α : ℝ)}
  let χEquiv := geometricChartEquiv χ hχ
  let e : Z ≃ Y := (χEquiv.prodCongr (Equiv.refl ℂ)).subtypeEquiv (fun z ↦ by
    change (z.2.re - 1 / 2 ∈ Icc (-(α : ℝ)) α ∧ 0 < ord z.1 z.2) ↔
      (0 < divHecke (χ z.1) z.2 ∧ |z.2.re - 1 / 2| ≤ (α : ℝ))
    rw [hord, mem_Icc, abs_le]
    simp only [← WithTop.coe_zero, WithTop.coe_lt_coe, and_comm])
  let e' : Y ≃ GRHCriterion.stripZeros (F := F) α :=
    ⟨fun z ↦ ⟨⟨z.val, z.property.1⟩, z.property.2⟩,
      fun z ↦ ⟨z.val.val, z.val.property, z.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let q := e.trans e'
  let term (z : Z) :=
    (spectralStripMultiplicity (α : ℝ) s (z.val.2.re - 1 / 2)
      (ord z.val.1 z.val.2).untop₀.toNat : ℂ) *
      nuclearityTestMellin (χ z.val.1) φ.val (z.val.2 - 1 / 2)
  let normalized (z : GRHCriterion.stripZeros (F := F) α) :=
    (divHecke z.val.val.1.val z.val.val.2 : ℂ) *
      GRHCriterion.mellin φ (ideleClassNormTwist z.val.val.1.val z.val.val.2)
  have ht (z : Z) : term z = vol * normalized (q z) := by
    have hz : 0 < divHecke (χ z.val.1) z.val.2 :=
      divHecke_pos_of_order_pos (χ z.val.1) z.val.2 z.property.2
    have hi : z.val.2.re - 1 / 2 ∈ Ioo (-(α : ℝ)) α := by
      have habs : |z.val.2.re - 1 / 2| ≤ (α : ℝ) := abs_le.mpr z.property.1
      exact abs_lt.mp (lt_of_le_of_ne habs (hEdge ⟨χ z.val.1, hχ.2.2 _⟩ _ hz))
    change (spectralStripMultiplicity (α : ℝ) s (z.val.2.re - 1 / 2)
        (ord z.val.1 z.val.2).untop₀.toNat : ℂ) *
        nuclearityTestMellin (χ z.val.1) φ.val (z.val.2 - 1 / 2) =
      vol * ((divHecke (χ z.val.1) z.val.2 : ℂ) *
        GRHCriterion.mellin φ (ideleClassNormTwist (χ z.val.1) z.val.2))
    rw [spectralStripMultiplicity_interior hi, hord, WithTop.untop₀_coe,
      ← Int.cast_natCast, Int.toNat_of_nonneg hz.le, nuclearityTestMellin_half_eq]
    ring
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hsum : HasSum term (halfTwistGeometricMass α hs φ U) := by
    simpa only [term, hhalf, halfTwistGeometricMass] using
      (projectedConvolution_geometricDiagonal_zeroSum_atTwist (F := F)
        (1 / 2) α.coe_nonneg hs φ.val U hU hc hφ τ χ hχ).2
  calc
    _ = ∑' z : Z, term z := hsum.tsum_eq.symm
    _ = ∑' z : Z, vol * normalized (q z) := tsum_congr ht
    _ = vol * GRHCriterion.spectralSum α φ := by
      rw [tsum_mul_left, q.tsum_eq normalized]
      rfl

/-- Paper: Theorems 11.4.3.9 and 14.1.0.1, pp. 607–611.
A half-width larger than one half gives the full Weil functional by integrating
the geometric diagonal at half twist. -/
theorem halfTwistGeometricMass_eq_volume_mul_weilSum (α : ℝ≥0)
    (hα : (1 / 2 : ℝ) < α) {s : ℝ} (hs : 1 < s)
    (φ : GRHCriterion.tests F) (U : ℕ → Set C𝔽)
    (hU : IsDPrimeSequence μ U) (hc : IsCompact (closure (U 0))) :
    halfTwistGeometricMass α hs φ U = vol * GRHCriterion.weilSum φ := by
  have hEdge : NoHalfTwistEdgeZero (F := F) α := by
    intro χ z hz
    have hz' := explicitFormulaCompletedHeckeL_zero_re_mem χ.val hz
    have h : |z.re - 1 / 2| ≤ (1 / 2 : ℝ) := abs_le.mpr
      ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    exact (h.trans_lt hα).ne
  rw [halfTwistGeometricMass_eq_volume_mul_spectralSum α hEdge hs φ U hU hc,
    GRHCriterion.spectralSum_eq_weilSum_of_half_le F hα.le]

/-- Reconstruction: for condition (1) of Theorem 14.1.0.1, pp. 610–611, it suffices to
approximate the full-width geometric mass at each Chapter 14 test along edge-free widths
tending to zero. The geometric comparison is the input awaited from Chapters 12–13. -/
theorem positiveWidthIdentity_of_halfTwistGeometricMass_approximation
    {s : ℝ} (hs : 1 < s) (U : ℕ → Set C𝔽)
    (hU : IsDPrimeSequence μ U) (hc : IsCompact (closure (U 0)))
    (hcomparison : ∀ (φ : GRHCriterion.tests F) (ε : ℝ), 0 < ε →
      ∃ᶠ α : ℝ≥0 in 𝓝[>] 0, NoHalfTwistEdgeZero (F := F) α ∧
        ‖halfTwistGeometricMass α hs φ U - halfTwistGeometricMass 1 hs φ U‖ < ε) :
    GRHCriterion.positiveWidthIdentity F := by
  apply ((GRHCriterion.criterionForGRH F).out 2 1).mp
  intro φ
  by_contra hne
  let d := ‖vol * GRHCriterion.spectralSum 0 φ - vol * GRHCriterion.weilSum φ‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    hne (mul_left_cancel₀ (geometricClassVolume_ne_zero (F := F)) h))
  have hlim : Tendsto (fun α ↦ ‖vol * GRHCriterion.spectralSum α φ -
      vol * GRHCriterion.weilSum φ‖) (𝓝[>] 0) (𝓝 d) :=
    (((GRHCriterion.tendsto_spectralSum_right_zero F φ).const_mul vol).sub
      tendsto_const_nhds).norm
  have hlarge : ∀ᶠ α : ℝ≥0 in 𝓝[>] 0,
      d / 2 < ‖vol * GRHCriterion.spectralSum α φ - vol * GRHCriterion.weilSum φ‖ :=
    hlim.eventually (Ioi_mem_nhds (half_lt_self hd))
  obtain ⟨α, ⟨hα, hsmall⟩, hbig⟩ :=
    ((hcomparison φ (d / 2) (half_pos hd)).and_eventually hlarge).exists
  rw [← halfTwistGeometricMass_eq_volume_mul_spectralSum α hα hs φ U hU hc,
    ← halfTwistGeometricMass_eq_volume_mul_weilSum 1 (by norm_num) hs φ U hU hc] at hbig
  exact (not_lt_of_ge hbig.le) hsmall

end GeometricComparison

section DedekindFactorization

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]

local notation "U[" K "]" => PontryaginDual (IdeleClassGroup (𝓞 K) K)
local notation "halfPlane" => Complex.re ⁻¹' Ioi (1 : ℝ)

/-- The completed function has no pole in the open critical strip, including
for the characters obtained by a purely imaginary norm twist. -/
private theorem continuedCompletedHeckeL_analyticAt_criticalStrip
    (χ : U[F]) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    AnalyticAt ℂ (continuedCompletedHeckeL χ) s := by
  obtain ⟨hm, he⟩ := continuedCompletedHeckeL_spec χ
  by_cases hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1
  · obtain ⟨t, ⟨_, _, _, ha⟩, _⟩ :=
      completedHeckeL_continuation_simplePoles χ _ hm he hχ
    apply ha s
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro h
      rw [h] at h₀
      simp [Complex.mul_re] at h₀
    · intro h
      rw [h] at h₁
      simp [Complex.mul_re] at h₁
  · exact (completedHeckeL_continuation_entire χ _ hm he hχ).analyticAt s

/-- The reciprocal Euler denominators associated to each character of a cyclic
Frobenius group multiply to `1 - x ^ f`. Repeating the character list for
each of the `g` primes above the base prime gives the stated power. -/
theorem cyclicEulerFactorProduct {a : ℂ} {f : ℕ} (hf : 0 < f)
    (ha : IsPrimitiveRoot a f) (x : ℂ) (g : ℕ) :
    ∏ j ∈ Finset.range (f * g), (1 - a ^ j * x) = (1 - x ^ f) ^ g := by
  classical
  have hbase : ∏ j ∈ Finset.range f, (1 - a ^ j * x) = 1 - x ^ f := by
    by_cases hx : x = 0
    · simp [hx, hf.ne']
    have hroots : ∏ j ∈ Finset.range f, (x⁻¹ - a ^ j) = (x⁻¹) ^ f - 1 := by
      have hsplit := IsAlgClosed.splits (Polynomial.X ^ f - Polynomial.C (1 : ℂ))
      have h := hsplit.eval_eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C 1 hf.ne') x⁻¹
      change _ = ((Polynomial.nthRoots f (1 : ℂ)).map (x⁻¹ - ·)).prod at h
      rw [ha.nthRoots_eq (one_pow f : (1 : ℂ) ^ f = 1), Multiset.map_map] at h
      rw [Finset.prod_eq_multiset_prod, Finset.range_val]
      simpa only [Function.comp_apply, mul_one, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] using h.symm
    calc
      _ = ∏ j ∈ Finset.range f, (x⁻¹ - a ^ j) * x := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [sub_mul, inv_mul_cancel₀ hx]
      _ = 1 - x ^ f := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hroots, sub_mul,
          ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_mul]
  induction g with
  | zero => simp
  | succ g hg =>
    rw [Nat.mul_succ, Finset.prod_range_add, hg, pow_succ]
    congr 1
    calc
      _ = ∏ j ∈ Finset.range f, (1 - a ^ j * x) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [pow_add, pow_mul, ha.pow_eq_one, one_pow, one_mul]
      _ = _ := hbase

private theorem prod_range_ite_dvd_eq {M : Type*} [CommMonoid M]
    (e n : ℕ) (he : 0 < e) (u : ℕ → M) :
    (∏ j ∈ Finset.range (e * n), if e ∣ j then u (j / e) else 1) =
      ∏ j ∈ Finset.range n, u j := by
  classical
  rw [← Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun j _ ↦ e * j)
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) he),
        dvd_mul_right e j⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left he h
  · intro j hj
    obtain ⟨hj, k, rfl⟩ := Finset.mem_filter.mp hj
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (Finset.mem_range.mp hj)), rfl⟩
  · intro j hj
    rw [Nat.mul_div_cancel_left _ he]

/-- The Euler-factor comparison at one place of a cyclic extension.
Here `e` and `f` are the ramification index and residue degree, and `g`
is the number of primes above the base place. Only character powers
divisible by `e` contribute. Their values are powers of the primitive
`f`-th root supplied by the unramified character on Frobenius. -/
theorem hasProd_cyclicLocalEulerFactors
    (χ : U[F]) (v : HeightOneSpectrum (𝓞 F))
    (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    [Fintype {w // π w = v}] {e f g : ℕ} (he : 0 < e) (hf : 0 < f)
    {a : ℂ} (ha : IsPrimitiveRoot a f)
    (hCard : Fintype.card {w // π w = v} = g)
    (hNorm : ∀ w : {w // π w = v}, w.1.asIdeal.absNorm = v.asIdeal.absNorm ^ f)
    (hUnram : ∀ j, (ideleClassNormTwist (χ ^ j) 0).IsUnramifiedAt v ↔ e ∣ j)
    (hValue : ∀ j, e ∣ j → (ideleClassNormTwist (χ ^ j) 0).localValue v = a ^ (j / e))
    (s : ℂ) :
    HasProd (fun w : {w // π w = v} ↦ (1 - (w.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (∏ j ∈ Finset.range (e * (f * g)), finiteHeckeEulerFactor (χ ^ j) v s) := by
  classical
  let x : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-s)
  have hUp (w : {w // π w = v}) : (w.1.asIdeal.absNorm : ℂ) ^ (-s) = x ^ f := by
    rw [hNorm w, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have hDown (j : ℕ) : finiteHeckeEulerFactor (χ ^ j) v s =
      if e ∣ j then (1 - a ^ (j / e) * x)⁻¹ else 1 := by
    by_cases hj : e ∣ j
    · simp [finiteHeckeEulerFactor, (hUnram j).2 hj, hValue j hj, hj, x]
    · simp [finiteHeckeEulerFactor, hj, mt (hUnram j).1 hj]
  convert hasProd_fintype
    (fun w : {w // π w = v} ↦ (1 - (w.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) using 1
  simp only [hDown, hUp, Finset.prod_const, Finset.card_univ, hCard]
  rw [prod_range_ite_dvd_eq e (f * g) he (fun k ↦ (1 - a ^ k * x)⁻¹),
    Finset.prod_inv_distrib, cyclicEulerFactorProduct hf ha x g, inv_pow]

/-- The absolutely convergent Euler products give the global factorization
once each product over the primes above a base prime matches its local
Hecke factors. The same grouping works over ramified primes. -/
theorem dedekindZeta_factorization_of_localEulerFactors
    {ι : Type*} (S : Finset ι) (χ : ι → U[F])
    (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    (hLocal : ∀ (v : HeightOneSpectrum (𝓞 F)) (s : halfPlane),
      HasProd (fun w : {w // π w = v} ↦ (1 - (w.1.asIdeal.absNorm : ℂ) ^ (-(s : ℂ)))⁻¹)
        (∏ j ∈ S, finiteHeckeEulerFactor (χ j) v s))
    (s : halfPlane) :
    dedekindZeta E s = ∏ j ∈ S, finiteHeckeL (χ j) s := by
  have hE := (Equiv.sigmaFiberEquiv π).hasProd_iff.2 (dedekindZeta_hasProd E s.property)
  have hGrouped := hE.sigma fun v ↦ hLocal v s
  have hF := hasProd_prod (s := S) fun j _ ↦ finiteHeckeL_hasProd (χ j) s
  exact hGrouped.unique hF

private theorem localValue_zero_normTwist_pow (χ : U[F]) (v : HeightOneSpectrum (𝓞 F))
    (k : ℕ) :
    (ideleClassNormTwist (χ ^ k) 0).localValue v = (ideleClassNormTwist χ 0).localValue v ^ k := by
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  let π := val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose
  let u := Units.mk0 (π : v.adicCompletion F)
    val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec.ne_zero
  change (ideleClassNormTwist (χ ^ k) 0).restrict v (u : v.adicCompletion F) =
    (ideleClassNormTwist χ 0).restrict v (u : v.adicCompletion F) ^ k
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe,
    HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  let c := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u
  change ((χ ^ k) c : ℂ) * _ ^ (0 : ℂ) = ((χ c : ℂ) * _ ^ (0 : ℂ)) ^ k
  simp only [Complex.cpow_zero, mul_one]
  rw [show (χ ^ k) c = χ c ^ k from ContinuousMonoidHom.pow_apply χ k c, Circle.coe_pow]

/-- For a candidate cyclic class field of `χ`, the local character powers
trivial on inertia and the order of the associated Frobenius value suffice
for the finite Artin factorization. The norms and number of primes above
each base prime follow from the fundamental identity for Galois extensions. -/
theorem dedekindZeta_factorization_of_cyclicLocalReciprocity
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (χ : U[F])
    (hDegree : orderOf χ = Module.finrank F E)
    (hInertia : ∀ (v : HeightOneSpectrum (𝓞 F)) (j : ℕ),
      (ideleClassNormTwist (χ ^ j) 0).IsUnramifiedAt v ↔ v.asIdeal.ramificationIdxIn (𝓞 E) ∣ j)
    (hFrobenius : ∀ v : HeightOneSpectrum (𝓞 F),
      IsPrimitiveRoot
        ((ideleClassNormTwist (χ ^ v.asIdeal.ramificationIdxIn (𝓞 E)) 0).localValue v)
        (v.asIdeal.inertiaDegIn (𝓞 E)))
    (s : halfPlane) :
    dedekindZeta E s = ∏ j ∈ Finset.range (orderOf χ), finiteHeckeL (χ ^ j) s := by
  classical
  apply dedekindZeta_factorization_of_localEulerFactors _ _ (HeightOneSpectrum.under (𝓞 F)) _ s
  intro v z
  let W := {w : HeightOneSpectrum (𝓞 E) // w.under (𝓞 F) = v}
  let overEquiv : W ≃ v.asIdeal.primesOver (𝓞 E) :=
    { toFun := fun w ↦ ⟨w.1.asIdeal, w.1.isPrime,
        ⟨congrArg HeightOneSpectrum.asIdeal w.2.symm⟩⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot w.2⟩,
        HeightOneSpectrum.ext w.2.2.over.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : Fintype (v.asIdeal.primesOver (𝓞 E)) :=
    (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 E)).fintype
  let : Fintype W := Fintype.ofEquiv _ overEquiv.symm
  let e := v.asIdeal.ramificationIdxIn (𝓞 E)
  let f := v.asIdeal.inertiaDegIn (𝓞 E)
  let g := (v.asIdeal.primesOver (𝓞 E)).ncard
  have he : 0 < e := Nat.pos_of_ne_zero
    (Ideal.ramificationIdxIn_ne_zero (B := 𝓞 E) (E ≃ₐ[F] E) (p := v.asIdeal))
  have hf : 0 < f := Nat.pos_of_ne_zero
    (Ideal.inertiaDegIn_ne_zero (B := 𝓞 E) (E ≃ₐ[F] E) (p := v.asIdeal))
  have hCard : Fintype.card W = g :=
    (Fintype.card_congr overEquiv).trans (Set.fintypeCard_eq_ncard _)
  have hIndex : e * (f * g) = orderOf χ := calc
    _ = g * (e * f) := by ac_rfl
    _ = _ := (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      v.asIdeal (𝓞 E) (E ≃ₐ[F] E)).trans ((IsGalois.card_aut_eq_finrank F E).trans hDegree.symm)
  have hNorm (w : W) : w.1.asIdeal.absNorm = v.asIdeal.absNorm ^ f := by
    let : w.1.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal w.2.symm⟩
    change w.1.asIdeal.absNorm = v.asIdeal.absNorm ^ v.asIdeal.inertiaDegIn (𝓞 E)
    rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.1.asIdeal (E ≃ₐ[F] E)]
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal).symm
  rw [← hIndex]
  refine hasProd_cyclicLocalEulerFactors χ v (HeightOneSpectrum.under (𝓞 F)) he hf
    (hFrobenius v) hCard hNorm (hInertia v) (fun j hj ↦ ?_) z
  conv_lhs => rw [← Nat.mul_div_cancel' hj, pow_mul]
  exact localValue_zero_normTwist_pow (χ ^ e) v (j / e)

/-- If the Dedekind zeta function factors into finite unitary Hecke L-functions
on the half-plane of absolute convergence, the completed zeta
multiplicity in the open strip dominates each completed Hecke multiplicity.
The archimedean factors need no conductor comparison. -/
theorem continuedCompletedHeckeL_order_le_of_dedekindZeta_factorization
    {ι : Type*} (S : Finset ι) (χ : ι → U[F]) {i : ι} (hi : i ∈ S)
    (hfactor : ∀ s : halfPlane, dedekindZeta E s = ∏ j ∈ S, finiteHeckeL (χ j) s)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    meromorphicOrderAt (continuedCompletedHeckeL (χ i)) s ≤
      meromorphicOrderAt (continuedCompletedHeckeL (1 : U[E])) s := by
  let f (j : ι) := (finiteHeckeL_exists_continuation (χ j)).choose
  have hf (j : ι) : MeromorphicNFOn (f j) univ ∧
      ∀ z : halfPlane, f j z = finiteHeckeL (χ j) z :=
    (finiteHeckeL_exists_continuation (χ j)).choose_spec
  obtain ⟨Z, hZ, hZeq⟩ := finiteHeckeL_exists_continuation (1 : U[E])
  let P (z : ℂ) := ∏ j ∈ S, f j z
  have hP : MeromorphicOn P univ := fun z hz ↦ by
    have hPfun : P = ∏ j ∈ S, f j := funext fun x ↦ (Finset.prod_apply x S f).symm
    rw [hPfun]
    exact MeromorphicAt.prod fun j _ ↦ ((hf j).1 hz).meromorphicAt
  have heq : Z =ᶠ[𝓝[≠] s] P := meromorphicContinuation_eventuallyEq
    hZ.meromorphicOn hP (fun z hz ↦ by
      rw [show Z z = finiteHeckeL (1 : U[E]) ⟨z, hz⟩ from hZeq ⟨z, hz⟩,
        finiteHeckeL_one_eq_dedekindZeta, hfactor ⟨z, hz⟩]
      exact Finset.prod_congr rfl fun j _ ↦ ((hf j).2 ⟨z, hz⟩).symm) s
  have ho (j : ι) : meromorphicOrderAt (f j) s =
      meromorphicOrderAt (continuedCompletedHeckeL (χ j)) s :=
    meromorphicOrderAt_finiteHeckeL_continuation (χ j) (hf j).1.meromorphicOn (hf j).2 h₀
  calc
    _ = meromorphicOrderAt (f i) s := (ho i).symm
    _ ≤ ∑ j ∈ S, meromorphicOrderAt (f j) s :=
      Finset.single_le_sum (fun j _ ↦ (ho j).symm ▸
        (continuedCompletedHeckeL_analyticAt_criticalStrip (χ j) h₀ h₁).meromorphicOrderAt_nonneg) hi
    _ = meromorphicOrderAt P s :=
      (meromorphicOrderAt_fun_prod fun j _ ↦ ((hf j).1 (mem_univ s)).meromorphicAt).symm
    _ = meromorphicOrderAt Z s := (meromorphicOrderAt_congr heq).symm
    _ = _ := meromorphicOrderAt_finiteHeckeL_continuation (1 : U[E]) hZ.meromorphicOn hZeq h₀

/-- The factor indexed by the character itself transfers to the Dedekind
zeta function of its cyclic class field. The displayed equality is
the classical abelian Artin factorization after the reciprocity identification. -/
theorem continuedCompletedHeckeL_zero_re_of_cyclic_dedekindZeta
    (χ : U[F]) {n : ℕ} (hn : 1 < n)
    (hfactor : ∀ s : halfPlane, dedekindZeta E s =
      ∏ j ∈ Finset.range n, finiteHeckeL (χ ^ j) s)
    (hE : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      0 < meromorphicOrderAt (continuedCompletedHeckeL (1 : U[E])) s →
        s.re = 1 / 2)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s) :
    s.re = 1 / 2 := by
  apply hE s h₀ h₁
  have hm := continuedCompletedHeckeL_order_le_of_dedekindZeta_factorization
    (Finset.range n) (fun j ↦ χ ^ j) (Finset.mem_range.mpr hn) hfactor h₀ h₁
  exact hzero.trans_le (by simpa only [pow_one] using hm)


/-- Classical input: abelian Artin factorization and Artin reciprocity.
For a finite-order character, the zeta function of the cyclic class field of its
kernel factors into the finite Hecke functions of its successive powers.
See Cogdell, L-functions and non-abelian class field theory, p. 4. -/
def FiniteOrderDedekindZetaFactorization.{u} (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (χ : U[K]), IsOfFinOrder χ →
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L),
      ∀ s : halfPlane, dedekindZeta L s =
        ∏ j ∈ Finset.range (orderOf χ), finiteHeckeL (χ ^ j) s

/-- It suffices to control the Dedekind zeta functions to obtain
the critical-line conclusion for all finite-order Hecke characters. -/
theorem finiteOrderCompletedHeckeL_zero_re_of_dedekindZeta.{u}
    {K₀ : Type u} [Field K₀] [NumberField K₀]
    (hfactor : FiniteOrderDedekindZetaFactorization K₀)
    (hDedekind : ∀ (K : Type u) [Field K] [NumberField K] (s : ℂ),
      0 < s.re → s.re < 1 → 0 < meromorphicOrderAt (continuedCompletedHeckeL (1 : U[K])) s →
        s.re = 1 / 2)
    (χ : U[K₀]) (hχ : IsOfFinOrder χ) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s) :
    s.re = 1 / 2 := by
  by_cases h : χ = 1
  · subst χ
    exact hDedekind K₀ s h₀ h₁ hzero
  · obtain ⟨L, hFL, hNL, hL⟩ := hfactor χ hχ
    let : Field L := hFL
    let : NumberField L := hNL
    have hn : 1 < orderOf χ := lt_of_le_of_ne hχ.orderOf_pos
      (fun he ↦ h (orderOf_eq_one_iff.mp he.symm))
    exact continuedCompletedHeckeL_zero_re_of_cyclic_dedekindZeta χ hn hL
      (hDedekind L) h₀ h₁ hzero

/-- The completed chart translation also holds when the source has nontrivial
finite order or nontrivial archimedean type. -/
theorem continuedCompletedHeckeL_unitary_normTwist (χ ψ : U[F]) (t : ℝ)
    (ht : ideleClassNormTwist ψ 0 = ideleClassNormTwist χ (Complex.I * (t : ℂ))) (s : ℂ) :
    continuedCompletedHeckeL ψ s = continuedCompletedHeckeL χ (s + Complex.I * (t : ℂ)) := by
  let a := Complex.I * (t : ℂ)
  let L (z : ℂ) := continuedCompletedHeckeL χ (z + a)
  have hL : MeromorphicNFOn L Set.univ := fun z _ ↦
    ((continuedCompletedHeckeL_spec χ).1 (Set.mem_univ (z + a))).comp_analyticAt
      (g := fun w : ℂ ↦ w + a) (by fun_prop)
  apply congrFun (eq_of_agree_rightHalf (continuedCompletedHeckeL_spec ψ).1 hL 1 ?_) s
  intro z hz
  have hz' : 1 < (z + a).re := by simpa [a, Complex.add_re, Complex.mul_re] using hz
  change continuedCompletedHeckeL ψ z = continuedCompletedHeckeL χ (z + a)
  rw [(continuedCompletedHeckeL_spec ψ).2 ⟨z, hz⟩,
    (continuedCompletedHeckeL_spec χ).2 ⟨z + a, hz'⟩]
  exact completedHeckeL_unitary_normTwist χ ψ t ht ⟨z, hz⟩

/-- A critical-line theorem for finite-order characters extends to unitary
characters of Galois type by translating the ordinate. -/
theorem galoisTypeCompletedHeckeL_zero_re_of_finiteOrder
    (hFinite : ∀ (χ : U[F]), IsOfFinOrder χ → ∀ {s : ℂ},
      0 < s.re → s.re < 1 → 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s →
        s.re = 1 / 2)
    (ψ : U[F]) (hψ : IsGaloisType (ideleClassNormTwist ψ 0)) {s : ℂ}
    (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) s) : s.re = 1 / 2 := by
  obtain ⟨χ, a, hχ, hrepr⟩ := hψ
  have hre : 0 = a.re := by
    rw [← Complex.zero_re, ← quasiCharacterAbscissa_ideleClassNormTwist ψ 0,
      hrepr, quasiCharacterAbscissa_ideleClassNormTwist]
  have ha : a = Complex.I * (a.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← hre]
  let b := Complex.I * (a.im : ℂ)
  have hb : (s + b).re = s.re := by simp [b, Complex.add_re, Complex.mul_re]
  have hshift : continuedCompletedHeckeL ψ = continuedCompletedHeckeL χ ∘ (· + b) :=
    funext (continuedCompletedHeckeL_unitary_normTwist χ ψ a.im (ha ▸ hrepr))
  rw [hshift, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt] at hzero
  exact hb.symm.trans (hFinite χ hχ (hb ▸ h₀) (hb ▸ h₁) hzero)

private theorem finiteOrder_of_compact_totallyDisconnected_character {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (ψ : G →ₜ* Circle) : IsOfFinOrder ψ := by
  let coeCircle : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  let c := coeCircle.comp ψ
  have hU : c ⁻¹' Metric.ball (1 : ℂ) 1 ∈ 𝓝 (1 : G) := by
    apply c.continuous.continuousAt.preimage_mem_nhds
    change Metric.ball (1 : ℂ) 1 ∈ 𝓝 (c 1)
    rw [show c 1 = (1 : ℂ) from c.map_one]
    exact Metric.ball_mem_nhds _ zero_lt_one
  obtain ⟨H, hK, hsub⟩ := exists_compact_openSubgroup_sub_mem_nhds hU
  let : CompactSpace H := isCompact_iff_compactSpace.mp hK
  let f := c.toMonoidHom.comp H.toSubgroup.subtype
  have hf : f = 1 := monoidHom_eq_one_of_compact_range_subset_ball f
    (isCompact_range (c.continuous.comp continuous_subtype_val))
    (by rintro _ ⟨z, rfl⟩; exact hsub z.property)
  let n := Nat.card (G ⧸ H.toSubgroup)
  have hn : 0 < n := Nat.card_pos
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ContinuousMonoidHom.ext ?_⟩
  intro x
  have hm : x ^ n ∈ H := (QuotientGroup.eq_one_iff (x ^ n)).mp (by
    change QuotientGroup.mk' H.toSubgroup (x ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one')
  have hx : c (x ^ n) = 1 := DFunLike.congr_fun hf (⟨x ^ n, hm⟩ : H)
  have hx' : ψ x ^ n = 1 := by
    apply Circle.ext
    change (↑(ψ (x ^ n)) : ℂ) = 1 at hx
    simpa only [map_pow, Circle.coe_one, Circle.coe_pow] using hx
  exact (ContinuousMonoidHom.pow_apply ψ n x).trans hx'

private abbrev rationalFiniteIntegralUnits := (v : HeightOneSpectrum (𝓞 ℚ)) → (v.adicCompletionIntegers ℚ)ˣ
local notation "RatC" => NumberField.IdeleClassGroup (𝓞 ℚ) ℚ

/-- The rational idele class coordinates carry the idelic norm to the projection
onto the positive real coordinate. -/
private theorem ratClassCoord_norm
    (e : (ℝ≥0ˣ × rationalFiniteIntegralUnits) ≃ₜ* RatC)
    (hE : ∀ t h, ∃ g : IdeleGroup (𝓞 ℚ) ℚ,
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (g.val.1 Rat.infinitePlace) = t.val ∧
      (∀ v, g.val.2 v = (h v).val.val) ∧ e (t, h) = QuotientGroup.mk g)
    (t : ℝ≥0ˣ) (z : rationalFiniteIntegralUnits) : ideleClassNorm ℚ (e (t,z)) = t := by
  obtain ⟨g, hi, hf, he⟩ := hE t z
  rw [he]
  change ideleNorm ℚ g = t
  apply Units.ext
  apply NNReal.coe_injective
  rw [((ideleNorm_spec ℚ).1 g).2, Fintype.prod_subsingleton _ Rat.infinitePlace]
  have hfin (v : HeightOneSpectrum (𝓞 ℚ)) : ‖g.val.2 v‖ = 1 := by
    rw [hf]
    apply Valued.toNormedField.norm_eq_one_iff.mpr
    apply (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
      (a := Units.map (v.adicCompletionIntegers ℚ).subtype.toMonoidHom (z v))).mp
    exact ⟨(z v).val.property, (z v).inv.property⟩
  rw [finprod_eq_one_of_forall_eq_one hfin, mul_one]
  have hnorm := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      Rat.isReal_infinitePlace).norm_map_of_map_zero (map_zero _) (g.val.1 Rat.infinitePlace)
  rw [← hnorm, hi]
  simp [InfinitePlace.mult, Rat.isReal_infinitePlace]

/-- Every rational unitary idèle class character is an imaginary norm twist
of a finite-order one. -/
theorem rationalUnitaryChar_isGaloisType (ψ : PontryaginDual RatC) :
    IsGaloisType (ideleClassNormTwist ψ 0) := by
  obtain ⟨e, hE⟩ := ratIdeleClassGroup_decomposition
  let ι : rationalFiniteIntegralUnits →ₜ* RatC :=
    ⟨e.toMonoidHom.comp (MonoidHom.inr _ _), e.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let ιA : ℝ≥0ˣ →ₜ* RatC :=
    ⟨e.toMonoidHom.comp (MonoidHom.inl _ _), e.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let P : RatC →ₜ* rationalFiniteIntegralUnits := ⟨(MonoidHom.snd _ _).comp e.symm.toMonoidHom,
    continuous_snd.comp e.symm.continuous⟩
  let ρ := ψ.comp ι
  let η := ρ.comp P
  let (v : HeightOneSpectrum (𝓞 ℚ)) : CompactSpace (v.adicCompletionIntegers ℚ) :=
    compactSpace_adicCompletionIntegers v
  let (v : HeightOneSpectrum (𝓞 ℚ)) : CompactSpace (v.adicCompletionIntegers ℚ)ˣ :=
    compactSpace_units_of_compactSpace _
  let (v : HeightOneSpectrum (𝓞 ℚ)) : TotallyDisconnectedSpace (v.adicCompletionIntegers ℚ)ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨n, hn, hw⟩ := (finiteOrder_of_compact_totallyDisconnected_character ρ).exists_pow_eq_one
  have hη : IsOfFinOrder η := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ContinuousMonoidHom.ext fun x ↦ ?_⟩
    rw [ContinuousMonoidHom.pow_apply]
    change ρ (P x) ^ n = 1
    rw [← ContinuousMonoidHom.pow_apply, hw]
    rfl
  let α := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (ψ.comp ιA)
  obtain ⟨a, ⟨_, hα⟩, _⟩ := existsUnique_unitaryComplexPower α (fun r ↦ Circle.norm_coe _)
  refine ⟨η, a, hη, ContinuousMonoidHom.ext fun c ↦ ?_⟩
  obtain ⟨⟨t,z⟩,rfl⟩ := e.surjective c
  have hsplit : e (t,z) = e (t,1) * e (1,z) := by rw [← map_mul]; simp
  have hEval : η (e (t,z)) = ψ (e (1,z)) := by
    change ψ (e (1,(e.symm (e (t,z))).2)) = _
    simp
  have hA : (ψ (e (t,1)) : ℂ) = (t.val : ℂ) ^ a := hα t
  change (ψ (e (t,z)) : ℂ) * _ ^ (0 : ℂ) =
    (η (e (t,z)) : ℂ) * (((ideleClassNorm ℚ (e (t,z)) : ℝ≥0) : ℝ) : ℂ) ^ a
  rw [Complex.cpow_zero, mul_one, ratClassCoord_norm e hE, hEval, hsplit,
    map_mul, Circle.coe_mul, hA, mul_comm]

/-- The Dedekind zeta critical-line assertion in all number fields gives
that assertion in every rational unitary chart once its cyclic Artin
factorization has been established. -/
theorem rationalCompletedHeckeL_zero_re_of_dedekindZeta
    (hfactor : FiniteOrderDedekindZetaFactorization ℚ)
    (hDedekind : ∀ (K : Type) [Field K] [NumberField K] (s : ℂ),
      0 < s.re → s.re < 1 → 0 < meromorphicOrderAt (continuedCompletedHeckeL
        (1 : PontryaginDual (NumberField.IdeleClassGroup (𝓞 K) K))) s → s.re = 1 / 2)
    (ψ : PontryaginDual RatC) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) s) : s.re = 1 / 2 := by
  exact galoisTypeCompletedHeckeL_zero_re_of_finiteOrder
    (fun χ hχ _ h₀ h₁ hzero ↦
      finiteOrderCompletedHeckeL_zero_re_of_dedekindZeta hfactor hDedekind
        χ hχ h₀ h₁ hzero)
    ψ (rationalUnitaryChar_isGaloisType ψ) h₀ h₁ hzero

end DedekindFactorization

end RiemannMasullo.Isolated
