module

public import RiemannMasullo.AppB_AnalyticNT.Sec4b
public import RiemannMasullo.Ch05_LocalGlobal.Sec3
import RiemannMasullo.Ch14_ZerosHecke.NormTests
import RiemannMasullo.ForMathlib.Analysis.Complex.ExpSumUniqueness
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The divisor of the Hecke L-function

This file cites §14.1 of the edition of 7 December 2026, pp. 610–612.
Theorem 14.1.0.1 compares the Weil functional on tests supported above norm
one with the contribution of the completed Hecke zeros in a closed strip.
-/

@[expose] public noncomputable section

open Classical Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NNReal

namespace RiemannMasullo.GRHCriterion

set_option quotPrecheck false

attribute [local instance] instIdeleClassT2Sec4b instIdeleClassLocallyCompactSec4b
  instIdeleClassMeasurableSec4b instNormOneIdeleClassMeasurableSec4b
  instFiniteCompletionUnitsLocallyCompactSec4b instFiniteCompletionUnitsMeasurableSec4b
  instInfiniteCompletionMeasurableSec4b

variable (F : Type*) [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "D𝔽" => BruhatCompactSupport C𝔽
local notation "V𝔽" => HeightOneSpectrum (𝓞 F)

/-- Paper: Theorem 14.1.0.1, p. 610. The test submodule A consists of those compactly
supported Bruhat tests whose closed support is contained in the open set of classes of
norm greater than one. Its carrier has the subspace topology from the Bruhat test space. -/
def tests : Submodule ℂ D𝔽 where
  carrier := {φ | tsupport φ.val ⊆ {g | 1 < ideleClassNorm F g}}
  zero_mem' := by
    change tsupport (0 : C𝔽 → ℂ) ⊆ _
    simp
  add_mem' := fun {φ ψ} hφ hψ ↦ (tsupport_add φ.val ψ.val).trans (union_subset hφ hψ)
  smul_mem' := fun a φ hφ ↦ (tsupport_smul_subset_right (fun _ ↦ a) φ.val).trans hφ

/-- Paper: Theorem 14.1.0.1, p. 610. Membership in A is the closed-support condition. -/
theorem mem_tests_iff (φ : D𝔽) :
    φ ∈ tests F ↔ tsupport φ.val ⊆ {g | 1 < ideleClassNorm F g} := Iff.rfl

/-- Paper: Theorem 14.1.0.1, p. 610. The inclusion of A into the test space induces its
topology. -/
theorem tests_isInducing : IsInducing (Subtype.val : tests F → D𝔽) := ⟨rfl⟩

variable {F}

local notation "classMeasure" => ideleClassTamagawaMeasure F
local notation "classVolume" => normOneIdeleClassTamagawaMeasure F univ
local notation "centeredWeight" =>
  (fun g : C𝔽 ↦ (((ideleClassNorm F g).val : ℝ) : ℂ) ^ (-1 / 2 : ℂ))

/-- Paper: Theorem 14.1.0.1, p. 610. The centered Mellin evaluation in (14.1.0.1)
integrates against the class measure divided by the Tamagawa volume of the norm-one group. -/
def mellin (φ : tests F) (c : HeckeCharacter (𝓞 F) F) : ℂ :=
  ∫ g, φ.val.val g * c g * centeredWeight g ∂(classVolume⁻¹ • classMeasure)

/-- Paper: Theorem 14.1.0.1, p. 610. In the normalization of the idelic explicit formula,
the reciprocal norm-one volume in (14.1.0.1) appears outside the Mellin integral. -/
theorem mellin_eq_integral_div_volume (φ : tests F) (c : HeckeCharacter (𝓞 F) F) :
    mellin φ c = (∫ g, φ.val.val g * c g * centeredWeight g ∂classMeasure) /
      ((classVolume).toReal : ℂ) := by
  simp [mellin, integral_smul_measure, Complex.real_smul, div_eq_inv_mul]

local notation "ChartChar" =>
  {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (QuotientGroup.mk (canonicalIdeleNormSection F t)) = 1}
local notation "orderAt(" χ ", " s ")" => MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ s
local notation "ChartZeros" => {p : ChartChar × ℂ // 0 < orderAt(p.1.val, p.2)}

/-- Paper: Theorem 14.1.0.1, p. 610. The index set in (14.1.0.1) selects the completed
zeros in the closed strip of half-width α.
Deviation: As in `idelicExplicitFormula`, the index uses a unitary character trivial on
a norm section and a complex coordinate. Here the section is the canonical one. -/
def stripZeros (α : ℝ≥0) : Set ChartZeros :=
  {z | |z.val.2.re - 1 / 2| ≤ (α : ℝ)}

/-- Paper: Theorem 14.1.0.1, p. 610. At width zero the index set of (14.1.0.1) consists
exactly of the critical-line zeros in (14.1.0.4). -/
theorem mem_stripZeros_zero_iff (z : ChartZeros) :
    z ∈ stripZeros (F := F) 0 ↔ z.val.2.re = 1 / 2 := by
  simp [stripZeros, sub_eq_zero]

local notation "zeroTerm(" φ ", " z ")" =>
  (orderAt((z).val.1.val, (z).val.2) : ℂ) * mellin φ (ideleClassNormTwist (z).val.1.val (z).val.2)

/-- Paper: Theorem 14.1.0.1, p. 610. The spectral sum S_α in (14.1.0.1) weights
each Mellin evaluation by the full order of the completed Hecke zero. -/
def spectralSum (α : ℝ≥0) (φ : tests F) : ℂ :=
  ∑' z : stripZeros (F := F) α, zeroTerm(φ, z.val)

local notation "unitVolume(" v ")" =>
  (finiteLocalMultiplicativeTamagawaMeasure F v (HeightOneSpectrum.adicCompletionIntegers F v).units).toReal
local notation "finiteScale(" v ")" => Real.log ((v : V𝔽).asIdeal.absNorm : ℝ) / unitVolume(v)
local notation "archMass(" w ")" => (if (w : InfinitePlace F).IsReal then (2 : ℂ) else 2 * (Real.pi : ℂ))

/-- Paper: Theorem 14.1.0.1, p. 610. The local term in (14.1.0.2) evaluates the
Connes–Weil principal value of Definition B.4.4.1 at the standard additive character on
the test pulled back by insertion at the place. For canonical measure the factor is
1/2 at a real place, 1/(2π) at a complex place, and log(qᵥ) divided by the Tamagawa
mass of the units at a finite place. -/
def localTerm (φ : tests F) : InfinitePlace F ⊕ V𝔽 → ℂ
  | .inl w => archMass(w)⁻¹ *
      infiniteConnesWeilPrincipalValue w 1 ((idelicExplicitFormula_infiniteTestMap w).choose φ.val)
  | .inr v => (finiteScale(v) : ℂ) *
      finiteConnesWeilPrincipalValue v 1 ((idelicExplicitFormula_finiteTestMap v).choose φ.val)

/-- The complex ordinary-integral formula in Definition B.4.4.1, converted to canonical scale. -/
private theorem localTerm_infinite_eq_integral_complex (w : InfinitePlace F) (hw : w.IsComplex)
    (f : BruhatCompactSupport w.Completionˣ) (hf : ∀ᶠ u in 𝓝 1, f.val u = 0) :
    infiniteConnesWeilPrincipalValue_prev w f = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ u : w.Completionˣ, f.val u * (Real.sqrt (‖u.val‖ ^ w.mult) : ℂ) /
        ((‖1 - u.val‖ ^ w.mult : ℝ) : ℂ) ∂(infiniteLocalMultiplicativeTamagawaMeasure F w) := by
  have hreal : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  rw [← infiniteConnesPrincipalValue_one_div_angularMass,
    complexConnesWeilPrincipalValue_of_apply_one_zero w hw 1 f hf.self_of_nhds]
  simp only [ite_eq_right hreal, hw.mult_eq_two, div_eq_inv_mul]

/-- Paper: Theorem 14.1.0.1, p. 610. On A the archimedean term of (14.1.0.2) is an
ordinary integral against the local measure divided by 2 at a real place and 2π at a
complex place. The local module is the usual norm raised to the place multiplicity. -/
theorem localTerm_infinite_eq_integral (φ : tests F) (w : InfinitePlace F) :
    localTerm φ (.inl w) =
      ∫ u : w.Completionˣ, φ.val.val (IdeleClassGroup.ofCompletion (𝓞 F) F w u) *
        (Real.sqrt (‖u.val‖ ^ w.mult) : ℂ) / ((‖1 - u.val‖ ^ w.mult : ℝ) : ℂ)
        ∂(ENNReal.ofReal (if w.IsReal then 2 else 2 * Real.pi)⁻¹ •
          infiniteLocalMultiplicativeTamagawaMeasure F w) := by
  let f := (idelicExplicitFormula_infiniteTestMap w).choose φ.val
  have hf (u : w.Completionˣ) :
      f.val u = φ.val.val (IdeleClassGroup.ofCompletion (𝓞 F) F w u) :=
    (idelicExplicitFormula_infiniteTestMap w).choose_spec φ.val u
  have h1 : (1 : C𝔽) ∉ tsupport (φ.val.val : C𝔽 → ℂ) := by
    intro h
    have hn := (mem_tests_iff F φ.val).mp φ.property h
    change 1 < ideleClassNorm F 1 at hn
    simp only [map_one, lt_self_iff_false] at hn
  have hzero : ∀ᶠ u in 𝓝 (1 : w.Completionˣ), f.val u = 0 := by
    have h := (continuous_ideleClass_ofCompletion F w).continuousAt
      (x := (1 : w.Completionˣ))
    rw [ContinuousAt, map_one] at h
    have hmem : (tsupport (φ.val.val : C𝔽 → ℂ))ᶜ ∈ 𝓝 (1 : C𝔽) :=
      (isClosed_tsupport _).isOpen_compl.mem_nhds h1
    exact (h.eventually hmem).mono (fun u hu ↦ (hf u).trans (image_eq_zero_of_notMem_tsupport hu))
  change archMass(w)⁻¹ * infiniteConnesWeilPrincipalValue w 1 f = _
  rw [infiniteConnesWeilPrincipalValue_one,
    inv_mul_cancel_left₀ (show archMass(w) ≠ 0 by split_ifs <;> simp [Real.pi_ne_zero])]
  simp_rw [← hf]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by split_ifs <;> positivity),
    Complex.real_smul]
  by_cases hw : w.IsReal
  · simpa only [ite_eq_left hw, hw.mult_eq_one, pow_one, Complex.ofReal_inv, Complex.ofReal_ofNat,
      one_div] using realConnesWeilPrincipalValue_of_apply_one_zero_prev w hw f hzero.self_of_nhds
  · simpa only [ite_eq_right hw, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      localTerm_infinite_eq_integral_complex w
        (InfinitePlace.not_isReal_iff_isComplex.mp hw) f hzero

/-- Paper: Theorem 14.1.0.1, p. 610. On A the finite-place term of (14.1.0.2) is an
ordinary integral with the local units given mass log(qᵥ). -/
theorem localTerm_finite_eq_integral (φ : tests F) (v : V𝔽) :
    localTerm φ (.inr v) =
      ∫ u : (v.adicCompletion F)ˣ, φ.val.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) *
        (Real.sqrt ‖u.val‖ : ℂ) / ((‖1 - u.val‖ : ℝ) : ℂ)
        ∂(ENNReal.ofReal (finiteScale(v)) • finiteLocalMultiplicativeTamagawaMeasure F v) := by
  let f := (idelicExplicitFormula_finiteTestMap v).choose φ.val
  have hf (u : (v.adicCompletion F)ˣ) :
      f.val u = φ.val.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) :=
    (idelicExplicitFormula_finiteTestMap v).choose_spec φ.val u
  have hφ : φ.val.val 1 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hn : (1 : ℝ≥0ˣ) < ideleClassNorm F 1 := (mem_tests_iff F φ.val).mp φ.property h
    rw [map_one] at hn
    exact (lt_irrefl 1) hn
  have hf₁ : f.val 1 = 0 := by rw [hf, map_one, hφ]
  have hq : (1 : ℝ) < v.asIdeal.absNorm := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hscale : 0 ≤ finiteScale(v) :=
    div_nonneg (Real.log_nonneg hq.le) ENNReal.toReal_nonneg
  change (finiteScale(v) : ℂ) * finiteConnesWeilPrincipalValue v 1 f = _
  rw [(finiteConnesWeilPrincipalValue_of_apply_one_zero v f hf₁).2,
    integral_smul_measure, ENNReal.toReal_ofReal hscale, Complex.real_smul, Complex.ofReal_div]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun u ↦
    congrArg (fun z : ℂ ↦ z * (Real.sqrt ‖u.val‖ : ℂ) / (‖1 - u.val‖ : ℂ)) (hf u))

/-- Paper: Theorem 14.1.0.1, p. 610. The Weil sum W_F in (14.1.0.2) is the sum of the
two polar Mellin evaluations minus the principal values over all places. -/
def weilSum (φ : tests F) : ℂ :=
  mellin φ 1 + mellin φ (ideleClassNormTwist 1 1) - ∑' v, localTerm φ v

/-- Paper: Theorem 14.1.0.1, p. 610. The series in (14.1.0.1) is absolutely summable
for each test in A and each nonnegative half-width. -/
theorem summable_norm_spectralTerm (α : ℝ≥0) (φ : tests F) :
    Summable (fun z : stripZeros (F := F) α ↦ ‖zeroTerm(φ, z.val)‖) := by
  let τ : ℝ≥0ˣ →ₜ* C𝔽 :=
    ⟨(QuotientGroup.mk' _).comp (canonicalIdeleNormSection F),
      continuous_quotient_mk'.comp (canonicalIdeleNormSection_continuous F)⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  have hfull := idelicExplicitFormula_summable_spectral τ hτ φ.val
  refine ((hfull.subtype (fun z : ChartZeros ↦ z ∈ stripZeros α)).div_const
    ‖((classVolume).toReal : ℂ)‖).congr fun z ↦ ?_
  simp only [Function.comp_apply, mellin_eq_integral_div_volume, norm_mul, norm_div, mul_div_assoc]

/-- Paper: Theorem 14.1.0.1, p. 610. The spectral series converges to the value S_α
specified by (14.1.0.1). -/
theorem hasSum_spectralSum (α : ℝ≥0) (φ : tests F) :
    HasSum (fun z : stripZeros (F := F) α ↦ zeroTerm(φ, z.val)) (spectralSum α φ) :=
  (summable_norm_spectralTerm α φ).of_norm.hasSum

/-- Paper: Theorem 14.1.0.1, p. 610. The sum of the norms of the local principal values
in (14.1.0.2) converges for every test in A. -/
theorem summable_norm_localTerm (φ : tests F) :
    Summable (fun v ↦ ‖localTerm φ v‖) := by
  let normReal : C𝔽 → ℝ := fun g ↦ ((ideleClassNorm F g).val : ℝ)
  have hcontinuous : Continuous normReal := NNReal.continuous_coe.comp
    (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)
  have hcompact : IsCompact (tsupport φ.val.val) := φ.val.property.2
  obtain ⟨R, hR⟩ := hcompact.bddAbove_image hcontinuous.continuousOn
  refine Summable.sum _ Summable.of_finite (summable_of_hasFiniteSupport ?_)
  refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F) ⌊R⌋₊).subset ?_
  intro v hv
  change v.asIdeal.absNorm ≤ ⌊R⌋₊
  by_contra hbound
  have hlarge : R < (v.asIdeal.absNorm : ℝ) := lt_of_not_ge fun hle ↦ hbound (Nat.le_floor hle)
  apply hv
  let test := (idelicExplicitFormula_finiteTestMap v).choose φ.val
  have htest : test = 0 := by
    refine Subtype.ext (funext fun u ↦ ?_)
    change ((idelicExplicitFormula_finiteTestMap v).choose φ.val).val u = 0
    rw [(idelicExplicitFormula_finiteTestMap v).choose_spec]
    let g := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u
    change φ.val.val g = 0
    by_contra hnonzero
    have hg : g ∈ tsupport φ.val.val := subset_tsupport _ hnonzero
    have hlower : 1 < normReal g := (mem_tests_iff F φ.val).mp φ.property hg
    have hnorm : normReal g = (v.asIdeal.absNorm : ℝ) ^ WithZero.log (Valued.v u.val) := by
      change ((ideleClassNorm F (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)).val : ℝ) = _
      rw [ideleClassNorm_ofAdicCompletion]
      change ‖u.val‖ = _
      rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _
        (Valued.v.ne_zero_iff.mpr u.ne_zero), NNReal.coe_zpow, NNReal.coe_natCast]
    have hq : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hexp : 1 ≤ WithZero.log (Valued.v u.val) := by
      by_contra! h
      exact (not_le_of_gt hlower) (hnorm.trans_le (zpow_le_one_of_nonpos₀ hq.le (by omega)))
    have hle : (v.asIdeal.absNorm : ℝ) ≤ normReal g := calc
      (v.asIdeal.absNorm : ℝ) = (v.asIdeal.absNorm : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ normReal g := hnorm ▸ zpow_le_zpow_right₀ hq.le hexp
    exact (not_le_of_gt hlarge) (hle.trans (hR ⟨g, hg, rfl⟩))
  change ‖(finiteScale(v) : ℂ) * finiteConnesWeilPrincipalValue v 1 test‖ = 0
  rw [htest, map_zero, mul_zero, norm_zero]

/-- Paper: Theorem 14.1.0.1, p. 610. Splitting the local sum in (14.1.0.2) gives the
two place sums on the right of (14.1.0.3) and (14.1.0.4). -/
theorem weilSum_eq_sub_place_sums (φ : tests F) :
    weilSum φ = mellin φ 1 + mellin φ (ideleClassNormTwist 1 1) -
      (∑ w : InfinitePlace F, localTerm φ (.inl w)) - ∑' v : V𝔽, localTerm φ (.inr v) := by
  have h := (summable_norm_localTerm φ).of_norm
  rw [weilSum, (h.comp_injective Sum.inl_injective).tsum_sum (h.comp_injective Sum.inr_injective),
    tsum_fintype, sub_add_eq_sub_sub]

/-- Paper: Theorem 14.1.0.1, p. 610. Formula (14.1.0.1) defines a continuous complex
linear functional on A with its subspace topology. -/
theorem spectralSum_continuousLinear (α : ℝ≥0) :
    ∃ S : tests F →L[ℂ] ℂ, ∀ φ, S φ = spectralSum α φ := by
  let τ : ℝ≥0ˣ →ₜ* C𝔽 := (⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩ :
    IdeleGroup (𝓞 F) F →ₜ* C𝔽).comp
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  obtain ⟨T, _, _, _, hT, _, _, _, hsum, _⟩ := idelicExplicitFormula τ hτ
  obtain ⟨S, hS, _⟩ := idelicExplicitFormula_hasSum_strongDual
    (fun z : stripZeros (F := F) α ↦ T z.val) (fun f ↦ (hsum f).subtype _)
  refine ⟨S.comp (tests F).subtypeL, fun φ ↦ ?_⟩
  change S φ.val = _
  rw [← (hS φ.val).tsum_eq]
  apply tsum_congr
  intro z
  refine (hT z.val φ.val).trans ?_
  rw [mellin_eq_integral_div_volume, div_mul_eq_mul_div, mul_div_assoc]

/-- Paper: Theorem 14.1.0.1, p. 610. Formula (14.1.0.2) defines a continuous complex
linear functional on the same space A. -/
theorem weilSum_continuousLinear :
    ∃ W : tests F →L[ℂ] ℂ, ∀ φ, W φ = weilSum φ := by
  have hM (c : HeckeCharacter (𝓞 F) F) :
      ∃ M : tests F →L[ℂ] ℂ, ∀ φ, M φ = mellin φ c := by
    obtain ⟨D, hD⟩ := idelicExplicitFormula_integralDistribution
      (fun g : C𝔽 ↦ c g * centeredWeight g)
      (c.continuous.mul (ideleClassNorm_cpow_properties (F := F) (-1 / 2)).2.2)
    refine ⟨((classVolume).toReal : ℂ)⁻¹ • D.comp (tests F).subtypeL, fun φ ↦ ?_⟩
    change ((classVolume).toReal : ℂ)⁻¹ * D φ.val = _
    simp only [hD, mellin_eq_integral_div_volume, div_eq_inv_mul, mul_assoc]
  let T : InfinitePlace F ⊕ V𝔽 → StrongDual ℂ D𝔽
    | .inl w => archMass(w)⁻¹ • (infiniteConnesWeilPrincipalValue w 1).comp
        (idelicExplicitFormula_infiniteTestMap w).choose
    | .inr v => (finiteScale(v) : ℂ) • (finiteConnesWeilPrincipalValue v 1).comp
        (idelicExplicitFormula_finiteTestMap v).choose
  have hT (f : D𝔽) : Summable (fun v ↦ ‖T v f‖) := by
    refine Summable.sum _ .of_finite (summable_of_hasFiniteSupport ?_)
    apply (idelicExplicitFormula_finite_support f
      (fun v ↦ (idelicExplicitFormula_finiteTestMap v).choose f)
      (fun v ↦ (idelicExplicitFormula_finiteTestMap v).choose_spec f)).subset
    intro v hv hz
    apply hv
    change ‖(finiteScale(v) : ℂ) * finiteConnesWeilPrincipalValue v 1
      ((idelicExplicitFormula_finiteTestMap v).choose f)‖ = 0
    rw [hz, mul_zero, norm_zero]
  obtain ⟨L, hL, _⟩ := idelicExplicitFormula_hasSum_strongDual T hT
  obtain ⟨M₀, h₀⟩ := hM 1
  obtain ⟨M₁, h₁⟩ := hM (ideleClassNormTwist 1 1)
  refine ⟨M₀ + M₁ - L.comp (tests F).subtypeL, fun φ ↦ ?_⟩
  change M₀ φ + M₁ φ - L φ.val = _
  rw [h₀, h₁, ← (hL φ.val).tsum_eq, weilSum]
  exact congrArg (_ - ·) (tsum_congr fun v ↦ by cases v <;> rfl)

variable (F)

/-- Paper: Theorem 14.1.0.1, p. 610. Condition (1), equation (14.1.0.3), is equality of
the spectral and Weil functionals at every test in A for every positive strip width. -/
def positiveWidthIdentity : Prop :=
  ∀ α : ℝ≥0, 0 < α → ∀ φ : tests F, spectralSum α φ = weilSum φ

/-- Paper: Theorem 14.1.0.1, p. 610. Condition (2), equation (14.1.0.4), is equality of
the critical-line sum and the Weil functional at every test in A. -/
def criticalLineIdentity : Prop := ∀ φ : tests F, spectralSum 0 φ = weilSum φ

/-- Paper: Theorem 14.1.0.1, p. 610. Condition (3) says that every zero of a completed
Hecke L-function has abscissa one half.
Deviation: In unitary norm-twist coordinates the abscissa is the real part of the
coordinate. Positive meromorphic order distinguishes zeros from poles. -/
def zerosOnCriticalLine : Prop :=
  ∀ (χ : PontryaginDual C𝔽) (s : ℂ),
    0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) s → s.re = 1 / 2

/-- Paper: Theorem 14.1.0.1, p. 611. The unrestricted sum over completed zeros, with
multiplicities and normalized Mellin evaluations, equals the Weil sum. -/
private theorem positiveWidthIdentity_of_zerosOnCriticalLine_fullSum (φ : tests F) :
    (∑' z : ChartZeros, zeroTerm(φ, z)) = weilSum φ := by
  let τ : ℝ≥0ˣ →ₜ* C𝔽 := (⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩ :
    IdeleGroup (𝓞 F) F →ₜ* C𝔽).comp
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  let testI := fun w : InfinitePlace F ↦ (idelicExplicitFormula_infiniteTestMap w).choose φ.val
  let testF := fun v : V𝔽 ↦ (idelicExplicitFormula_finiteTestMap v).choose φ.val
  have hF := fun v : V𝔽 ↦ (idelicExplicitFormula_finiteTestMap v).choose_spec φ.val
  have h := idelicExplicitFormula_pointwise τ (canonicalIdeleNormSection_rightInverse F) φ.val
    testI (fun w ↦ (idelicExplicitFormula_infiniteTestMap w).choose_spec φ.val) testF hF
  have hfinite : Summable (localTerm φ ∘ Sum.inr) :=
    summable_of_hasFiniteSupport <| (idelicExplicitFormula_finite_support φ.val testF hF).subset
      (support_mul_subset_right (fun v : V𝔽 ↦ (finiteScale(v) : ℂ))
        (fun v ↦ finiteConnesWeilPrincipalValue v 1 (testF v)))
  have hone (g : C𝔽) : (1 : HeckeCharacter (𝓞 F) F) g = 1 := rfl
  have hweight (g : C𝔽) : ideleClassNormTwist (1 : PontryaginDual C𝔽) 1 g * centeredWeight g =
      (((ideleClassNorm F g).val : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    have hn := Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (Units.ne_zero (ideleClassNorm F g)))
    rw [ideleClassNormTwist_one_one, show (1 / 2 : ℂ) = 1 + -1 / 2 by norm_num,
      Complex.cpow_add _ _ hn, Complex.cpow_one]
  have hinfinite : Summable (localTerm φ ∘ Sum.inl) := Summable.of_finite
  rw [weilSum, hinfinite.tsum_sum hfinite, tsum_fintype (fun w ↦ localTerm φ (.inl w)),
    sub_add_eq_sub_sub]
  convert h.tsum_eq using 1
  · apply tsum_congr
    intro z
    rw [mellin_eq_integral_div_volume]
    ring
  · simp only [mellin_eq_integral_div_volume, hone, mul_one, mul_assoc,
      hweight, add_div, testI, testF, localTerm, Complex.ofReal_div, ← div_eq_inv_mul]

/-- Paper: Theorem 14.1.0.1, pp. 610–611. A half-width of at least one half
already includes all completed Hecke zeros, so the explicit formula gives the identity
unconditionally for these widths. -/
theorem spectralSum_eq_weilSum_of_half_le {α : ℝ≥0} (hα : (1 / 2 : ℝ) ≤ α)
    (φ : tests F) : spectralSum α φ = weilSum φ := by
  have hstrip : stripZeros (F := F) α = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    have hz := explicitFormulaCompletedHeckeL_zero_re_mem z.val.1.val z.property
    change |z.val.2.re - 1 / 2| ≤ (α : ℝ)
    rw [abs_le]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [spectralSum, hstrip, tsum_univ (fun z : ChartZeros ↦ zeroTerm(φ, z))]
  exact positiveWidthIdentity_of_zerosOnCriticalLine_fullSum F φ

/-- Paper: Theorem 14.1.0.1, p. 610. Condition (3) implies the positive-width identities
(14.1.0.3). -/
theorem positiveWidthIdentity_of_zerosOnCriticalLine :
    zerosOnCriticalLine F → positiveWidthIdentity F := by
  intro hzeros α _ φ
  have hstrip : stripZeros (F := F) α = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    have hz := z.property
    rw [MeromorphicOn.divisor_apply (explicitFormulaCompletedHeckeL_spec _).1.meromorphicOn
      (mem_univ _)] at hz
    have hpos : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL z.val.1.val) z.val.2 := by
      cases ho : meromorphicOrderAt (explicitFormulaCompletedHeckeL z.val.1.val) z.val.2 with
      | top => simp
      | coe n => simpa [ho] using hz
    change |z.val.2.re - 1 / 2| ≤ (α : ℝ)
    simp [hzeros _ _ hpos]
  rw [spectralSum, hstrip, tsum_univ (fun z : ChartZeros ↦ zeroTerm(φ, z))]
  exact positiveWidthIdentity_of_zerosOnCriticalLine_fullSum F φ

/-- Paper: Theorem 14.1.0.1, p. 610. The closed-strip sum tends to the critical-line
sum as the positive half-width tends to zero. -/
theorem tendsto_spectralSum_right_zero (φ : tests F) :
    Filter.Tendsto (fun α ↦ spectralSum α φ) (𝓝[>] 0) (𝓝 (spectralSum 0 φ)) := by
  let strips := stripZeros (F := F)
  let term := fun z : ChartZeros ↦ zeroTerm(φ, z)
  have mono : Monotone strips := fun _ _ hab _ hz ↦ le_trans (α := ℝ) hz hab
  have sum_eq (α : ℝ≥0) : spectralSum α φ = ∑' z, (strips α).indicator term z :=
    tsum_subtype _ term
  have bound : Summable ((strips 1).indicator (fun z ↦ ‖term z‖)) :=
    summable_subtype_iff_indicator.mp (summable_norm_spectralTerm 1 φ)
  simp_rw [sum_eq]
  apply tendsto_tsum_of_dominated_convergence bound
  · intro z
    apply tendsto_const_nhds.congr'
    by_cases hz : z ∈ strips 0
    · filter_upwards [] with α
      rw [indicator_of_mem hz, indicator_of_mem (mono (show 0 ≤ α from zero_le) hz)]
    · let d : ℝ≥0 := ⟨|z.val.2.re - 1 / 2|, abs_nonneg _⟩
      have hd : 0 < d := lt_of_not_ge hz
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with α hα
      rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ strips α from not_le.mpr hα)]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0) < 1))]
      with α hα z
    rw [← norm_indicator_eq_indicator_norm]
    exact norm_indicator_le_of_subset (mono (le_of_lt hα)) term z

/-- Paper: Theorem 14.1.0.1, p. 610. Letting the widths in (14.1.0.3) decrease to zero
gives (14.1.0.4), the implication from (1) to (2). -/
theorem criticalLineIdentity_of_positiveWidthIdentity :
    positiveWidthIdentity F → criticalLineIdentity F := by
  intro h φ
  apply tendsto_nhds_unique (tendsto_spectralSum_right_zero F φ)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (h α hα φ).symm

/-- Paper: Theorem 14.1.0.1, p. 610. Condition (3) also gives the critical-line identity
(14.1.0.4). -/
theorem criticalLineIdentity_of_zerosOnCriticalLine :
    zerosOnCriticalLine F → criticalLineIdentity F :=
  criticalLineIdentity_of_positiveWidthIdentity F ∘ positiveWidthIdentity_of_zerosOnCriticalLine F

local notation "normSection" =>
  (⟨(QuotientGroup.mk' _).comp (canonicalIdeleNormSection F),
    continuous_quotient_mk'.comp (canonicalIdeleNormSection_continuous F)⟩ : ℝ≥0ˣ →ₜ* C𝔽)
local notation "offLine" => ↥((stripZeros (F := F) 0)ᶜ : Set ChartZeros)

/-- Subtracting the critical-line identity from the full idelic explicit formula leaves
a sum of zero over precisely the off-line zeros. -/
private theorem zerosOnCriticalLine_of_criticalLineIdentity_offLine
    (h : criticalLineIdentity F) (φ : tests F) :
    HasSum (fun z : offLine ↦ zeroTerm(φ, z.val)) 0 := by
  have hfull := idelicExplicitFormula_summable_spectral normSection
    (canonicalIdeleNormSection_rightInverse F) φ.val
  have hnorm : Summable (fun z : ChartZeros ↦ ‖zeroTerm(φ, z)‖) := by
    refine (hfull.div_const ‖((classVolume).toReal : ℂ)‖).congr fun z ↦ ?_
    simp only [mellin_eq_integral_div_volume, norm_mul, norm_div, mul_div_assoc]
  have hall := hnorm.of_norm.hasSum
  rw [positiveWidthIdentity_of_zerosOnCriticalLine_fullSum F φ] at hall
  let f := fun z : ChartZeros ↦ zeroTerm(φ, z)
  have hin : HasSum (f ∘ (Subtype.val : stripZeros (F := F) 0 → _)) (spectralSum 0 φ) :=
    hasSum_spectralSum 0 φ
  rw [h φ] at hin
  exact hin.hasSum_compl_iff.mpr (by simpa only [add_zero] using hall)

/-- The normalized characters are determined by their restriction to the norm-one classes. -/
private theorem zerosOnCriticalLine_of_criticalLineIdentity_char_eq (χ ψ : ChartChar)
    (hk : ∀ k : (ideleClassNorm F).ker, (χ.val * ψ.val⁻¹) k.val = 1) : χ = ψ := by
  apply Subtype.ext
  ext g : 1
  let t := ideleClassNorm F g
  let k := g / normSection t
  have hker : k ∈ (ideleClassNorm F).ker := by
    rw [MonoidHom.mem_ker, map_div, show ideleClassNorm F (normSection t) = t from
      canonicalIdeleNormSection_rightInverse F t, div_self']
  have he := hk ⟨k, hker⟩
  change χ.val k * (ψ.val k)⁻¹ = 1 at he
  simpa only [k, map_div, show χ.val (normSection t) = 1 from χ.property t,
    show ψ.val (normSection t) = 1 from ψ.property t, div_one] using mul_inv_eq_one.mp he

/-- A translated logarithmic profile in one character has a centered Mellin transform
given by its one-variable transform on that component and zero on every other component. -/
private theorem zerosOnCriticalLine_of_criticalLineIdentity_mellin
    (ψ χ : ChartChar) (H : ℝ → ℂ) (hd : ContDiff ℝ (⊤ : ℕ∞) H) (hc : HasCompactSupport H)
    (y : ℝ) (φ : tests F)
    (hφ : ∀ g, φ.val.val g = ((ψ.val⁻¹) g : ℂ) * H (Real.log ((ideleClassNorm F g).val : ℝ) - y))
    (s : ℂ) :
    mellin φ (ideleClassNormTwist χ.val s) =
      if χ = ψ then Complex.exp ((s - 1 / 2) * y) * ∫ x : ℝ, H x * Complex.exp ((s - 1 / 2) * x)
      else 0 := by
  let P := fun x : ℝ ↦ H (x - y)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := hd.comp (contDiff_id.sub contDiff_const)
  obtain ⟨b, hb⟩ := exists_normTest (F := F) P hP (hc.comp_homeomorph (Homeomorph.subRight y))
  have hrad := normTest_mellin P hP.continuous b hb (χ.val * ψ.val⁻¹) (s - 1 / 2)
  simp only [modulatedFourierMellin_prev, relativeVerticalStrip, preimage_univ, indicator_univ] at hrad
  rw [mellin_eq_integral_div_volume]
  have he (g : C𝔽) : φ.val.val g * ideleClassNormTwist χ.val s g * centeredWeight g =
      b.val g * ideleClassNormTwist (χ.val * ψ.val⁻¹) (s - 1 / 2) g := by
    let N : ℂ := (((ideleClassNorm F g).val : ℝ) : ℂ)
    have hn : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
    change φ.val.val g * ((χ.val g : ℂ) * N ^ s) * N ^ (-1 / 2 : ℂ) =
      b.val g * (((χ.val * ψ.val⁻¹) g : ℂ) * N ^ (s - 1 / 2))
    rw [hφ, hb, sub_eq_add_neg s, Complex.cpow_add _ _ hn, ← neg_div]
    change _ = P _ * (((χ.val g : ℂ) * ((ψ.val⁻¹) g : ℂ)) * _)
    dsimp only [P]
    ring
  simp_rw [he]
  rw [hrad]
  by_cases e : χ = ψ
  · subst χ
    simp only [mul_inv_cancel, PontryaginDual.one_apply, forall_const, ite_true, P, Circle.coe_one]
    have hshift := grh_shift_integral H hd.continuous (fun _ ↦ 1) (fun _ ↦ rfl) y (s - 1 / 2)
    simp only [mul_one] at hshift ⊢
    rw [hshift]
    have hv : 0 < (classVolume).toReal := by
      rw [normOneIdeleClassTamagawaMeasure_volume]
      have := NumberField.classNumber_pos F
      have := NumberField.Units.regulator_pos F
      have := NumberField.Units.torsionOrder_pos F
      have := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
      rw [ENNReal.toReal_ofReal (by positivity)]
      positivity
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hv.ne')
  · have hk := fun he ↦ e (zerosOnCriticalLine_of_criticalLineIdentity_char_eq F χ ψ he)
    rw [ite_eq_right e, ite_eq_right hk, zero_mul, zero_div]

/-- The completed function is nonzero in a right half-plane, so its integer divisor
retains its meromorphic order on the whole plane. -/
private theorem zerosOnCriticalLine_of_criticalLineIdentity_order
    (χ : PontryaginDual C𝔽) (s : ℂ) :
    (orderAt(χ, s) : WithTop ℤ) = meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) s := by
  obtain ⟨hm, hL⟩ := explicitFormulaCompletedHeckeL_spec χ
  have ht : meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) 2 ≠ ⊤ := by
    intro htop
    have hp : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) 2 := by simp [htop]
    have := completedHeckeL_continuation_zeros χ _ hm hL (by norm_num : 0 < (2 : ℂ).re) hp
    norm_num at this
  rw [MeromorphicOn.divisor_apply hm.meromorphicOn (mem_univ s)]
  exact WithTop.coe_untop₀_of_ne_top (hm.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ s) ht)

/-- Removing the character on the canonical section changes a zero's coordinate by a
purely imaginary translation. Both coordinates give the same Gaussian zeta integral. -/
private theorem zerosOnCriticalLine_of_criticalLineIdentity_chart
    (χ : PontryaginDual C𝔽) (s : ℂ) (hs : 0 < meromorphicOrderAt (explicitFormulaCompletedHeckeL χ) s) :
    ∃ z : ChartZeros, z.val.2.re = s.re := by
  let τ := normSection
  let n : C𝔽 →ₜ* ℝ≥0ˣ := continuousIdeleClassNorm F
  let j : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  obtain ⟨a, ⟨ha, hpow⟩, -⟩ := existsUnique_unitaryComplexPower (j.comp (χ.comp τ))
    (fun t ↦ Circle.norm_coe _)
  let η : PontryaginDual C𝔽 := χ.comp (τ.comp n)
  let ψ : PontryaginDual C𝔽 := χ / η
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  have hψ (t : ℝ≥0ˣ) : ψ (τ t) = 1 := by
    change χ (τ t) / χ (τ (ideleClassNorm F (τ t))) = 1
    rw [hτ, div_self']
  have htwist : ideleClassNormTwist χ 0 = ideleClassNormTwist ψ a := by
    ext1 g
    let N : ℂ := (((ideleClassNorm F g).val : ℝ) : ℂ)
    change (χ g : ℂ) * N ^ (0 : ℂ) = (χ g : ℂ) / (χ (τ (ideleClassNorm F g)) : ℂ) * N ^ a
    rw [Complex.cpow_zero, mul_one, ← hpow (ideleClassNorm F g)]
    exact (div_mul_cancel₀ _ (Circle.coe_ne_zero _)).symm
  have hgauss : adelicStandardGaussian_prev χ = adelicStandardGaussian_prev ψ := by
    apply adelicStandardGaussian_eq_of_restriction_prev
    ext k : 1
    change (χ k.val : ℂ) * _ ^ (0 : ℂ) =
      (χ k.val : ℂ) / (χ (τ (ideleClassNorm F k.val)) : ℂ) * _ ^ (0 : ℂ)
    rw [MonoidHom.mem_ker.mp k.property, map_one, map_one, Circle.coe_one, div_one]
  have hshift : explicitFormulaCompletedHeckeL χ =
      fun z ↦ explicitFormulaCompletedHeckeL ψ (z + a) := by
    apply eq_of_agree_rightHalf (explicitFormulaCompletedHeckeL_spec χ).1
      (fun z _ ↦ meromorphicNFAt_fun_comp_add_const_iff_meromorphicNFAt.mpr
        ((explicitFormulaCompletedHeckeL_spec ψ).1 (mem_univ (z + a)))) 1
    intro z hz
    have hw : 1 < (z + a).re := by rwa [Complex.add_re, ha, add_zero]
    rw [(explicitFormulaCompletedHeckeL_spec χ).2 ⟨z, hz⟩,
      (explicitFormulaCompletedHeckeL_spec ψ).2 ⟨z + a, hw⟩]
    have hd : (NumberField.discr F : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero F
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hd))))
    rw [← gaussianCompletedHeckeL_eq_completedHeckeL_prev χ z hz,
      ← gaussianCompletedHeckeL_eq_completedHeckeL_prev ψ (z + a) hw]
    unfold gaussianCompletedHeckeL_prev
    rw [hgauss]
    exact congrArg _ (by simpa only [zero_add, add_comm a z] using ideleClassNormTwist_add_of_eq htwist z)
  rw [hshift, meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    ← zerosOnCriticalLine_of_criticalLineIdentity_order F ψ (s + a)] at hs
  exact ⟨⟨(⟨ψ, hψ⟩, s + a), WithTop.coe_lt_coe.mp hs⟩, by simp [ha]⟩

/-- A compact smooth logarithmic profile supported in the positive half-line gives
admissible character tests at every nonnegative translate. -/
private theorem zerosOnCriticalLine_of_criticalLineIdentity_test
    (ψ : ChartChar) (H : ℝ → ℂ) (hd : ContDiff ℝ (⊤ : ℕ∞) H) (hc : HasCompactSupport H)
    (hsupp : tsupport H ⊆ Ioi 0) (y : ℝ) (hy : 0 ≤ y) :
    ∃ φ : tests F, ∀ g, φ.val.val g = ((ψ.val⁻¹) g : ℂ) *
        H (Real.log ((ideleClassNorm F g).val : ℝ) - y) := by
  obtain ⟨φ, hφ⟩ := exists_characterNormTest (F := F) ψ.val⁻¹ _
    (hd.comp (contDiff_id.sub (contDiff_const (c := y)))) (hc.comp_homeomorph (Homeomorph.subRight y))
  refine ⟨⟨φ, ?_⟩, hφ⟩
  let t (g : C𝔽) := Real.log ((ideleClassNorm F g).val : ℝ) - y
  have ht : Continuous t :=
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
      (fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne')).sub continuous_const
  have hsub : tsupport φ.val ⊆ t ⁻¹' tsupport H := by
    apply closure_minimal _ ((isClosed_tsupport H).preimage ht)
    intro g hg
    apply subset_tsupport
    exact fun hz ↦ hg ((hφ g).trans (mul_eq_zero_of_right _ hz))
  intro g hg
  have htpos : 0 < t g := hsupp (hsub hg)
  change 1 < ((ideleClassNorm F g).val : ℝ)
  apply (Real.log_pos_iff (NNReal.coe_nonneg _)).mp
  dsimp [t] at htpos
  linarith

/-- Positive translates isolate a single norm-one character. Half-line uniqueness then
forces each coefficient to vanish, but the chosen profile has a nonzero transform at the proposed zero. -/
private theorem zerosOnCriticalLine_of_criticalLineIdentity_no_offLine
    (h : criticalLineIdentity F) (z₀ : offLine) : False := by
  let ψ := z₀.val.val.1
  let w₀ := z₀.val.val.2 - 1 / 2
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let H (x : ℝ) := (β x : ℂ) * Complex.exp (-(w₀ * x))
  have hd : ContDiff ℝ (⊤ : ℕ∞) H :=
    (Complex.ofRealCLM.contDiff.comp β.contDiff).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff).neg)
  have hc : HasCompactSupport H := (β.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hsupp : tsupport H ⊆ Ioi 0 := by
    have hb : tsupport H ⊆ tsupport β :=
      closure_mono fun x hx ↦ fun he ↦ hx (by simp [H, show β x = 0 from he])
    rw [β.tsupport_eq] at hb
    intro x hx
    have hd := hb hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hd
    change -(1 / 4 : ℝ) ≤ x - 1 / 2 ∧ _ at hd
    exact show 0 < x by linarith [hd.1]
  let K (w : ℂ) := ∫ x : ℝ, H x * Complex.exp (w * x)
  let ι := {z : offLine // z.val.val.1 = ψ}
  let w (i : ι) := i.val.val.val.2 - 1 / 2
  let b (i : ι) := (orderAt(ψ.val, i.val.val.val.2) : ℂ) * K (w i)
  have hsum (y : ℝ) (hy : 0 ≤ y) : HasSum (fun i : ι ↦ b i * Complex.exp (w i * y)) 0 := by
    obtain ⟨φ, hφ⟩ := zerosOnCriticalLine_of_criticalLineIdentity_test F ψ H hd hc hsupp y hy
    have hM (z : offLine) := zerosOnCriticalLine_of_criticalLineIdentity_mellin F ψ
      z.val.val.1 H hd hc y φ hφ z.val.val.2
    let term := fun z : offLine ↦ zeroTerm(φ, z.val)
    have hsupport : support term ⊆ {z | z.val.val.1 = ψ} := by
      intro z hz
      change z.val.val.1 = ψ
      by_contra he
      exact hz (by simp only [term, hM z, ite_eq_right he, mul_zero])
    have hsub := (hasSum_subtype_iff_of_support_subset hsupport).mpr
      (zerosOnCriticalLine_of_criticalLineIdentity_offLine F h φ)
    refine hsub.congr_fun fun i ↦ ?_
    change b i * Complex.exp (w i * y) = zeroTerm(φ, i.val.val)
    have hi : i.val.val.val.1 = ψ := i.property
    rw [hM i.val, ite_eq_left hi]
    simp only [b, w, K, hi]
    ring
  have hinj : Injective w := fun i j hij ↦ Subtype.ext (Subtype.ext (Subtype.ext
    (Prod.ext (i.property.trans j.property.symm) (sub_left_inj.mp hij))))
  have hdisc (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, u ∉ range w := by
    have hd₀ :=
      (MeromorphicOn.divisor (explicitFormulaCompletedHeckeL ψ.val) univ).eq_zero_codiscreteWithin
    have hn := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hd₀) (z + 1 / 2) (mem_univ _)
    rw [compl_univ, union_empty] at hn
    have ht : Filter.Tendsto (fun u : ℂ ↦ u + 1 / 2) (𝓝[≠] z) (𝓝[≠] (z + 1 / 2)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.add continuous_const).tendsto z).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun he ↦ hu (add_right_cancel he)
    filter_upwards [ht.eventually hn] with u hu
    rintro ⟨i, rfl⟩
    have hp := i.val.val.property
    change orderAt(ψ.val, w i + 1 / 2) = 0 at hu
    rw [show w i + 1 / 2 = i.val.val.val.2 from sub_add_cancel ..] at hu
    rw [i.property] at hp
    exact hp.ne' hu
  have hre (i : ι) : (w i).re ≤ 1 / 2 := by
    have hz := (explicitFormulaCompletedHeckeL_zero_re_mem _ i.val.val.property).2
    change (i.val.val.val.2 - 1 / 2).re ≤ 1 / 2
    rw [Complex.sub_re]
    norm_num
    linarith
  have hb : Summable b := by simpa using (hsum 0 le_rfl).summable
  have hzero := eq_zero_of_hasSum_exp_eq_zero w b hinj hdisc hre hb hsum ⟨z₀, rfl⟩
  have hK : K w₀ = ((∫ x, β x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae (.of_forall fun x ↦ ?_)
    change (β x : ℂ) * Complex.exp (-(w₀ * x)) * Complex.exp (w₀ * x) = _
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hm : (orderAt(ψ.val, z₀.val.val.2) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr z₀.val.property.ne'
  exact mul_ne_zero hm (hK.trans_ne (Complex.ofReal_ne_zero.mpr β.integral_pos.ne')) hzero

/-- Paper: Theorem 14.1.0.1, p. 610. If (14.1.0.4) holds on A, every completed zero
lies on the critical line. This is the implication from (2) to (3). -/
theorem zerosOnCriticalLine_of_criticalLineIdentity :
    criticalLineIdentity F → zerosOnCriticalLine F := by
  intro h χ s hs
  obtain ⟨z, hz⟩ := zerosOnCriticalLine_of_criticalLineIdentity_chart F χ s hs
  rw [← hz, ← mem_stripZeros_zero_iff]
  by_contra hoff
  exact zerosOnCriticalLine_of_criticalLineIdentity_no_offLine F h ⟨z, hoff⟩

/-- Paper: Theorem 14.1.0.1, p. 610. The positive-width identities, the width-zero
identity, and the critical-line condition on all completed Hecke zeros are equivalent. -/
theorem criterionForGRH :
    List.TFAE [positiveWidthIdentity F, criticalLineIdentity F, zerosOnCriticalLine F] :=
  List.tfae_of_cycle (.cons_cons (criticalLineIdentity_of_positiveWidthIdentity F)
    (.cons_cons (zerosOnCriticalLine_of_criticalLineIdentity F) (.singleton _)))
    (positiveWidthIdentity_of_zerosOnCriticalLine F)

variable {F}

/-- Paper: Theorem 14.1.0.1, p. 610. Specializing condition (3) to the open critical
strip gives the completed-zero statement used to compare with the finite Hecke L-series. -/
theorem heckeL_zero_re_eq_half_of_zerosOnCriticalLine
    (h : zerosOnCriticalLine F) (χ : PontryaginDual C𝔽) (s : ℂ) (_hs₀ : 0 < s.re)
    (_hs₁ : s.re < 1) (hz : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s) :
    s.re = 1 / 2 := h χ s hz

end RiemannMasullo.GRHCriterion
