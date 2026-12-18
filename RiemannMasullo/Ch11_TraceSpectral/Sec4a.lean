module

public import RiemannMasullo.Ch11_TraceSpectral.Sec3
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Compactness.Compact
public import RiemannMasullo.AppC_LCTVS.Sec3b_HilbertSchmidtProduct
import RiemannMasullo.AppA_AlgebraicNT.Sec3
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import RiemannMasullo.Ch11_TraceSpectral.Sec1
import all RiemannMasullo.AppC_LCTVS.Sec3a
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Orthogonal projections and the spectral trace

In §11.4 the quotient is identified with the orthogonal complement of the closed twisted
theta subspace. The trace and the two Haar kernels use convolution after projection.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

section

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" =>
  (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "logNorm" => (logIdeleClassNorm F)
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 logNorm (-α) α s
local notation "Θ(" a ", " hα ", " hs ")" => globalThetaSobolev_prev F a (hStrip(hα)) hs
local notation "H(" a ", " hα ", " hs ")" => spectralSobolevQuotient F a (hStrip(hα)) hs

variable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)

local notation "W₀" => W(α, s)
local notation "Θ₀" => Θ(a, hα, hs)
local notation "H₀" => H(a, hα, hs)
local notation "Qₐ" => (Θ₀).mkQL
local notation "A(" φ ")" => hardySobolevTestAction μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs φ
local notation "Aₛ(" φ ")" => spectralConvolution (F := F) a (hStrip(hα)) hs φ
local notation "M(" hρ ")" => modulatedCutoffOperator m𝔽
  ((μ𝔽).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity (-α) α s (logNorm g))) hρ

-- Use the same norm-generated locally convex structure as in §11.3.
attribute [local instance] instSpectralQuotientPolynormableSec3

local notation "quotientNuclear(" φ ")" => IsNuclearOperator (E := H₀) (F := H₀) (Aₛ(φ))

/-- Paper: §11.2.1.1, p. 591. Orthogonal projection onto the closed twisted theta subspace. -/
def geometricProjection : W₀ →L[ℂ] W₀ :=
  (Θ₀).starProjection

/-- Paper: §11.2.1.1, p. 591. Orthogonal projection onto the complement of the closed twisted theta subspace. -/
def spectralProjection : W₀ →L[ℂ] W₀ :=
  (Θ₀).orthogonal.starProjection

local notation "Pgeom" => geometricProjection (F := F) a hα hs
local notation "Pspec" => spectralProjection (F := F) a hα hs

/-- Paper: §11.2.1.1, p. 591. The geometric projection fixes each theta vector. -/
theorem geometricProjection_apply_of_mem {u : W₀} (_hu : u ∈ Θ₀) :
    Pgeom u = u :=
  (Θ₀).starProjection_eq_self_iff.2 _hu

/-- Paper: §11.2.1.1, p. 591. The spectral projection fixes the orthogonal complement of theta. -/
theorem spectralProjection_apply_of_mem {u : W₀} (_hu : u ∈ (Θ₀).orthogonal) :
    Pspec u = u := by
  exact Submodule.starProjection_eq_self_iff.mpr _hu

/-- Paper: (11.2.1.1), p. 592. Spectral projection preserves every quotient class. -/
theorem spectralQuotient_comp_spectralProjection :
    (Qₐ).comp Pspec = Qₐ :=
  ContinuousLinearMap.ext fun u ↦ ((Submodule.Quotient.eq (Θ₀)).2 (by
    have h : u - Pspec u = (Θ₀).starProjection u :=
      sub_eq_of_eq_add ((Θ₀).starProjection_add_starProjection_orthogonal u).symm
    exact (congrArg (· ∈ Θ₀) h).mpr ((Θ₀).starProjection_apply_mem u))).symm

/-- Paper: (11.2.1.1), p. 592. Geometric projection followed by the quotient map is zero. -/
theorem spectralQuotient_comp_geometricProjection :
    (Qₐ).comp Pgeom = 0 :=
  ContinuousLinearMap.ext fun u ↦
    (Submodule.Quotient.mk_eq_zero (Θ₀)).2 ((Θ₀).starProjection_apply_mem u)

/-- Paper: §11.4.3.1, p. 603. Projecting any representative gives the unique orthogonal
representative of its class under the quotient isometry. -/
theorem spectralQuotient_orthogonalRepresentative (u : W₀) :
    let v := (Θ₀).quotientEquivOrthogonal (Qₐ u)
    (v : W₀) = Pspec u ∧
      ∀ w : (Θ₀).orthogonal, Qₐ w = Qₐ u → w = v := by
  intro v
  have hu : Qₐ u = Qₐ (Pspec u) := (Submodule.Quotient.eq (Θ₀)).2 (by
    have h : u - Pspec u = (Θ₀).starProjection u :=
      sub_eq_of_eq_add ((Θ₀).starProjection_add_starProjection_orthogonal u).symm
    exact (congrArg (· ∈ Θ₀) h).mpr ((Θ₀).starProjection_apply_mem u))
  have hv : v = ⟨Pspec u, (Θ₀).orthogonal.starProjection_apply_mem u⟩ :=
    (congrArg (Θ₀).quotientEquivOrthogonal hu).trans
      ((Θ₀).quotientEquivOrthogonal_mk _ ((Θ₀).orthogonal.starProjection_apply_mem u))
  exact ⟨congrArg Subtype.val hv, fun w hw ↦
    ((Θ₀).quotientEquivOrthogonal_mk (w : W₀) w.2).symm.trans
      (congrArg (Θ₀).quotientEquivOrthogonal hw)⟩

section Cutoffs

variable {Λ ε : ℝ} {ρ : IdeleClassGroup (𝓞 F) F → ℝ}

/-- Paper: Part IV glossary, p. 629. Geometric truncation projects onto theta and multiplies by the cutoff. -/
def geometricTruncation (hρ : IsModulatedCutoff m𝔽 Λ ε ρ) : W₀ →L[ℂ] W₀ :=
  (M(hρ)).comp Pgeom

/-- Applies a continuous linear map after a projection fixing its argument. -/
private theorem w18_comp_apply_of_fix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T P : E →L[ℂ] E) (u : E) (h : P u = u) : (T.comp P) u = T u := by
  simp [h]

/-- Paper: Part IV glossary, p. 629. On theta the geometric truncation acts by multiplication by the cutoff. -/
theorem geometricTruncation_apply_of_mem (hρ : IsModulatedCutoff m𝔽 Λ ε ρ) {u : W₀} (_hu : u ∈ Θ₀) :
    geometricTruncation a hα hs hρ u = M(hρ) u :=
  w18_comp_apply_of_fix _ _ _ (Submodule.starProjection_eq_self_iff.mpr _hu)

/-- The geometric summand in `truncatedConvolution_eq_geometric_add_spectral` projects
the output of convolution onto theta and then applies the cutoff. -/
def geometricTruncatedConvolution (hρ : IsModulatedCutoff m𝔽 Λ ε ρ) (φ : BruhatCompactSupport C𝔽) :
    W₀ →L[ℂ] W₀ :=
  (geometricTruncation a hα hs hρ).comp (A(φ))

/-- The cutoff of the spectral projection used to define spectralTruncatedConvolution for Sec4b. -/
def spectralTruncation (hρ : IsModulatedCutoff m𝔽 Λ ε ρ) : W₀ →L[ℂ] W₀ :=
  (M(hρ)).comp Pspec

/-- The cutoff of the spectral output of convolution used in Sec4b. -/
def spectralTruncatedConvolution (hρ : IsModulatedCutoff m𝔽 Λ ε ρ) (φ : BruhatCompactSupport C𝔽) :
    W₀ →L[ℂ] W₀ :=
  (spectralTruncation a hα hs hρ).comp (A(φ))

/-- Helper for `geometricTruncation_add_spectralTruncation`. -/
private theorem w18_comp_add_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T P Q : E →L[ℂ] E) (h : ∀ u, P u + Q u = u) : T.comp P + T.comp Q = T := by
  ext u
  simp [← map_add, h]

/-- Adds the two cutoff projections in the cutoff convolution identity used by Sec4b. -/
theorem geometricTruncation_add_spectralTruncation (hρ : IsModulatedCutoff m𝔽 Λ ε ρ) :
    geometricTruncation a hα hs hρ + spectralTruncation a hα hs hρ = M(hρ) :=
  w18_comp_add_comp _ _ _ fun u ↦ Submodule.starProjection_add_starProjection_orthogonal u

/-- The cutoff of convolution on spectral inputs used by Sec4b. -/
def spectralRestriction (hρ : IsModulatedCutoff m𝔽 Λ ε ρ) (φ : BruhatCompactSupport C𝔽) : W₀ →L[ℂ] W₀ :=
  (M(hρ)).comp ((A(φ)).comp Pspec)

/-- Splits cutoff convolution by its output projections for the kernel calculation in Sec4b. -/
theorem truncatedConvolution_eq_geometric_add_spectral (hρ : IsModulatedCutoff m𝔽 Λ ε ρ)
    (φ : BruhatCompactSupport C𝔽) :
    (M(hρ)).comp (A(φ)) =
      geometricTruncatedConvolution a hα hs hρ φ + spectralTruncatedConvolution a hα hs hρ φ :=
  by
  apply ContinuousLinearMap.ext
  intro u
  exact (DFunLike.congr_fun (geometricTruncation_add_spectralTruncation (F := F) a hα hs hρ)
    (A(φ) u)).symm

/-- The weighted L² norm squared is the integral of the squared pointwise norm. -/
private theorem spectralTruncatedConvolution_trace_tendsto_norm_sq (X : Type*) [MeasurableSpace X] (ν : Measure X) (v : Lp ℂ 2 ν) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂ν := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  rw [← integral_re]
  congr 1
  funext x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v x)).symm
  exact L2.integrable_inner v v

/-- Bounded pointwise-convergent multiplier symbols give strong convergence on L². -/
private theorem spectralTruncatedConvolution_trace_tendsto_multiplier (X : Type*) [MeasurableSpace X] (ν : Measure X)
    (σ : ℝ → X → ℝ) (hσ : ∀ R, Measurable (σ R)) (hbound : ∀ R x, |σ R x| ≤ 1)
    (hlim : ∀ x, Tendsto (fun R ↦ σ R x) atTop (𝓝 1))
    (P : ℝ → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (hP : ∀ R u, (P R u : X → ℂ) =ᵐ[ν] fun x ↦ (σ R x : ℂ) * u x) :
    ∀ u, Tendsto (fun R ↦ P R u) atTop (𝓝 u) := by
  intro u
  let f (R : ℝ) (x : X) : ℂ := (σ R x : ℂ) * u x - u x
  have hfbound (R : ℝ) (x : X) : ‖f R x‖ ≤ 2 * ‖u x‖ := by
    calc
      ‖f R x‖ ≤ ‖(σ R x : ℂ) * u x‖ + ‖u x‖ := norm_sub_le _ _
      _ = |σ R x| * ‖u x‖ + ‖u x‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * ‖u x‖ := by nlinarith [hbound R x, norm_nonneg (u x)]
  have hint : Integrable (fun x ↦ 4 * ‖u x‖ ^ 2) ν := by
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul 4
  have hconv : Tendsto (fun R ↦ ∫ x, ‖f R x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (F := fun R : ℝ ↦ fun x : X ↦ ‖f R x‖ ^ 2) (f := fun _ : X ↦ (0 : ℝ)) (fun x ↦ 4 * ‖u x‖ ^ 2)
      (Filter.Eventually.of_forall (fun R ↦ ((((Complex.measurable_ofReal.comp (hσ R)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable u)).sub (Lp.aestronglyMeasurable u)).norm.pow 2)))
      (Filter.Eventually.of_forall (fun R ↦ Filter.Eventually.of_forall (fun x ↦ by
        change ‖‖f R x‖ ^ 2‖ ≤ 4 * ‖u x‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hfbound R x, norm_nonneg (f R x), norm_nonneg (u x)]))) hint
      (Filter.Eventually.of_forall (fun x ↦ ?_))
    · simpa using hh
    · have hh := ((Complex.continuous_ofReal.tendsto 1).comp (hlim x)).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ u x) atTop (𝓝 (u x)))
      have hh' : Tendsto (fun R ↦ f R x) atTop (𝓝 0) := by
        simpa [f] using hh.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ u x) atTop (𝓝 (u x)))
      simpa using hh'.norm.pow 2
  have heq (R : ℝ) : ‖P R u - u‖ ^ 2 = ∫ x, ‖f R x‖ ^ 2 ∂ν := by
    rw [spectralTruncatedConvolution_trace_tendsto_norm_sq]
    apply integral_congr_ae
    filter_upwards [hP R u, Lp.coeFn_sub (P R u) u] with x hx hsub
    rw [hsub]
    change ‖P R u x - u x‖ ^ 2 = ‖f R x‖ ^ 2
    rw [hx]
  have hsquare : Tendsto (fun R ↦ ‖P R u - u‖ ^ 2) atTop (𝓝 0) := by simpa only [heq] using hconv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using hsquare.sqrt

/-- Expanding cutoffs extend to a contractive family converging strongly to the identity. -/
theorem exists_stronglyConvergent_modulatedCutoffOperators
    (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (m : G →ₜ* ℝ≥0ˣ) (ν : Measure G)
    (ε : ℝ → ℝ) (ρ : ℝ → G → ℝ)
    (hε : Tendsto (fun R ↦ ε R * R) atTop (𝓝 0))
    (hρ : ∀ᶠ R in atTop, IsModulatedCutoff m R (ε R) (ρ R)) :
    ∃ P : ℝ → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,
      (∀ R, ‖P R‖ ≤ 1) ∧ (∀ u, Tendsto (fun R ↦ P R u) atTop (𝓝 u)) ∧
      ∀ R (hcut : IsModulatedCutoff m R (ε R) (ρ R)), P R = modulatedCutoffOperator m ν hcut := by
  classical
  have heps : Tendsto ε atTop (𝓝 0) := by
    have hh := hε.mul tendsto_inv_atTop_zero
    apply (show Tendsto (fun R ↦ (ε R * R) * R⁻¹) atTop (𝓝 0) from by simpa using hh).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp
  have hl : Tendsto (fun R ↦ R⁻¹ + ε R) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.add heps
  have hu : Tendsto (fun R ↦ R - ε R) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [heps.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop (b + 1)] with R he hR
    linarith
  have hrholim (x : G) : Tendsto (fun R ↦ ρ R x) atTop (𝓝 1) := by
    have hx : 0 < ((m x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    apply tendsto_const_nhds.congr'
    filter_upwards [hρ, hl.eventually (gt_mem_nhds hx), hu.eventually_ge_atTop ((m x).val : ℝ)] with R hcut hleft hright
    exact (hcut.eq_one ⟨hleft.le, hright⟩).symm
  let σ (R : ℝ) : G → ℝ := if h : IsModulatedCutoff m R (ε R) (ρ R) then ρ R else 1
  let P (R : ℝ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
    if h : IsModulatedCutoff m R (ε R) (ρ R) then modulatedCutoffOperator m ν h else 1
  have hσ (R : ℝ) : Measurable (σ R) := by
    dsimp only [σ]
    split_ifs with h
    · exact h.measurable
    · exact measurable_const
  have hσbound (R : ℝ) (x : G) : |σ R x| ≤ 1 := by
    dsimp only [σ]
    split_ifs with h
    · exact h.abs_le_one x
    · norm_num
  have hσlim (x : G) : Tendsto (fun R ↦ σ R x) atTop (𝓝 1) := by
    apply (hrholim x).congr'
    filter_upwards [hρ] with R hR
    simp [σ, hR]
  have hPrep (R : ℝ) (u : Lp ℂ 2 ν) : (P R u : G → ℂ) =ᵐ[ν] fun x ↦ (σ R x : ℂ) * u x := by
    by_cases h : IsModulatedCutoff m R (ε R) (ρ R)
    · simpa only [P, σ, dite_eq_left h] using modulatedCutoffOperator_apply m ν h u
    · simp only [P, σ, dite_eq_right h]
      filter_upwards with x
      simp
  refine ⟨P, ?_, spectralTruncatedConvolution_trace_tendsto_multiplier G ν σ hσ hσbound hσlim P hPrep, ?_⟩
  · intro R
    dsimp only [P]
    split_ifs with h
    · exact (exists_lpCutoffMultiplier ν (ρ R) h.measurable h.abs_le_one).choose_spec.1
    · exact ContinuousLinearMap.norm_id_le
  · intro R hcut
    exact dite_eq_left hcut
/-- Nuclearity of cutoff convolution on spectral inputs, used by Sec4b. -/
theorem spectralRestriction_nuclear (hρ : IsModulatedCutoff m𝔽 Λ ε ρ)
    (φ : BruhatCompactSupport C𝔽) :
    IsNuclearOperator (spectralRestriction a hα hs hρ φ) := by
  have hφs : IsBruhatSmooth φ.val := (mem_bruhatSmoothSubmodule_iff _).mp φ.property.1
  have hc := continuous_of_bruhatSmooth hφs
  have hb := hc.bounded_above_of_compact_support (show HasCompactSupport φ.val from φ.property.2)
  have hm : IsModulation m𝔽 := ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
  have hsur : Function.Surjective m𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.2.2.2.1
  obtain ⟨hT, _, _⟩ := truncatedHardySobolevConvolution_trace_prev μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs φ.val
    hc.aemeasurable φ.property.2 hb hm hsur hφs hρ
  have hconv := hardySobolevConvolution_eq_testAction μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs φ hc.aemeasurable hb
  have hn : IsNuclearOperator ((M(hρ)).comp (A(φ))) :=
    (congrArg (fun U : W₀ →L[ℂ] W₀ ↦ IsNuclearOperator ((M(hρ)).comp U)) hconv).mp hT
  exact mul_mem_nuclearEndomorphisms_right (H := W₀) Pspec ⟨_, hn⟩

end Cutoffs

/-- Paper: Theorem 11.4.3.1, p. 603, and Theorem 11.4.3.5, p. 604. The orthogonal
representative has least norm in its quotient class. -/
theorem spectralQuotient_orthogonalRepresentative_minNorm (u v : W₀) (h : Qₐ v = Qₐ u) :
    ‖Pspec u‖ ≤ ‖v‖ ∧ (‖v‖ = ‖Pspec u‖ ↔ v = Pspec u) := by
  have hproj : Pspec v = Pspec u :=
    (spectralQuotient_orthogonalRepresentative a hα hs v).1.symm.trans
      ((congrArg (fun q ↦ ((Θ₀).quotientEquivOrthogonal q : W₀)) h).trans
        (spectralQuotient_orthogonalRepresentative a hα hs u).1)
  have hsq : ‖v‖ ^ 2 = ‖Pgeom v‖ ^ 2 + ‖Pspec u‖ ^ 2 := by
    rw [← hproj]
    exact (Θ₀).norm_sq_eq_add_norm_sq_starProjection v
  refine ⟨?_, ⟨?_, congrArg norm⟩⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hsq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · intro hv
    have hsquare : ‖Pgeom v‖ ^ 2 = 0 := by
      rw [hv] at hsq
      exact add_right_cancel (hsq.symm.trans (zero_add _).symm)
    have hz : Pgeom v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsquare)
    have hadd : Pgeom v + Pspec v = v :=
      (Θ₀).starProjection_add_starProjection_orthogonal v
    rw [hz, zero_add, hproj] at hadd
    exact hadd.symm

/-- Paper: §11.3, p. 596. Convolution preserves the geometric subspace. -/
theorem geometricProjection_convolution_geometricProjection (φ : BruhatCompactSupport C𝔽) :
    (Pgeom).comp ((A(φ)).comp Pgeom) = (A(φ)).comp Pgeom := by
  apply ContinuousLinearMap.ext
  intro u
  apply geometricProjection_apply_of_mem a hα hs
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact hardySobolevTestAction_preserves_globalTheta (F := F) a (hStrip(hα)) hs φ
    ((Θ₀).starProjection_apply_mem u)

/-- Paper: §11.3, p. 596. The spectral output depends only on the spectral input component. -/
theorem spectralProjection_convolution_spectralProjection (φ : BruhatCompactSupport C𝔽) :
    (Pspec).comp ((A(φ)).comp Pspec) = (Pspec).comp (A(φ)) := by
  apply ContinuousLinearMap.ext
  intro u
  let L := (Pspec).comp (A(φ))
  have hz : L (Pgeom u) = 0 := by
    apply Submodule.starProjection_orthogonal_apply_eq_zero
    apply (Submodule.Quotient.mk_eq_zero (Θ₀)).mp
    exact hardySobolevTestAction_preserves_globalTheta (F := F) a (hStrip(hα)) hs φ
      ((Θ₀).starProjection_apply_mem u)
  calc
    L (Pspec u) = 0 + L (Pspec u) := (zero_add _).symm
    _ = L (Pgeom u) + L (Pspec u) := congrArg (fun v : W₀ ↦ v + L (Pspec u)) hz.symm
    _ = L (Pgeom u + Pspec u) := (map_add L _ _).symm
    _ = L u := congrArg L ((Θ₀).starProjection_add_starProjection_orthogonal u)

/-- Paper: §11.3, p. 596. The block from theta to its orthogonal complement is zero. -/
theorem spectralProjection_convolution_geometricProjection (φ : BruhatCompactSupport C𝔽) :
    (Pspec).comp ((A(φ)).comp Pgeom) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Submodule.starProjection_orthogonal_apply_eq_zero
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact hardySobolevTestAction_preserves_globalTheta (F := F) a (hStrip(hα)) hs φ
    ((Θ₀).starProjection_apply_mem u)

/-- The quotient factorization of the output-projected convolution used in Sec4b and Sec4b_Isolated. -/
theorem spectralProjection_convolution_factor (φ : BruhatCompactSupport C𝔽) :
    (Pspec).comp (A(φ)) = ((Θ₀).orthogonal.subtypeL).comp
      ((Θ₀).quotientEquivOrthogonal.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Aₛ(φ)).comp Qₐ)) := by
  let sectionMap : H₀ → W₀ := fun x ↦ ((Θ₀).quotientEquivOrthogonal x).val
  have proj (w : W₀) : Pspec w = sectionMap ((Θ₀).mkQ w) := by
    have hzero : (Θ₀).mkQ (Pgeom w) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((Θ₀).starProjection_apply_mem w)
    have hsame : (Θ₀).mkQ w = (Θ₀).mkQ (Pspec w) := calc
      _ = (Θ₀).mkQ (Pgeom w + Pspec w) :=
        congrArg (Θ₀).mkQ ((Θ₀).starProjection_add_starProjection_orthogonal w).symm
      _ = _ := (map_add (Θ₀).mkQ _ _).trans (by rw [hzero, zero_add])
    have hrep := (Θ₀).quotientEquivOrthogonal_mk (Pspec w) ((Θ₀).orthogonal.starProjection_apply_mem w)
    exact (congrArg Subtype.val hrep).symm.trans (congrArg sectionMap hsame.symm)
  apply ContinuousLinearMap.ext
  intro u
  exact (proj (A(φ) u)).trans (congrArg sectionMap
    (spectralConvolution_mkQ (F := F) a (hStrip(hα)) hs φ u).symm)

/-- Nuclearity of the output compression from quotient nuclearity, used in Sec4b and Sec4b_ProjectedKernels. -/
theorem spectralProjection_convolution_nuclear (φ : BruhatCompactSupport C𝔽)
    (_hquot : quotientNuclear(φ)) :
    IsNuclearOperator ((Pspec).comp (A(φ))) := by
  rw [spectralProjection_convolution_factor]
  let e := (Θ₀).quotientEquivOrthogonal.toContinuousLinearEquiv
  exact isNuclearOperator_comp_comp _hquot Qₐ ((Θ₀).orthogonal.subtypeL.comp e.toContinuousLinearMap)
    (Subtype.val_injective.comp e.injective)


/-- Paper: (11.3.0.1), p. 596. For either weight at order greater than one, convolution
after spectral projection is nuclear and its trace equals that of convolution on the quotient. -/
theorem spectralProjection_convolution_trace (_hs₁ : 1 < s) (φ : BruhatCompactSupport C𝔽) :
    ∃ (hT : IsNuclearOperator ((A(φ)).comp Pspec)) (hquot : quotientNuclear(φ)),
      hilbertTrace (H := W₀) ⟨(A(φ)).comp Pspec, hT⟩ =
        hilbertTrace (H := H₀) ⟨Aₛ(φ), hquot⟩ := by
  obtain ⟨L, hL⟩ := spectralTest_exists_levelLattice φ
  let hQ (ψ : BruhatCompactSupport C𝔽) := spectralStripConvolution_nuclear (F := F) a hα _hs₁ ψ
  obtain ⟨⟨S, hS⟩, heq, ht⟩ := spectralConvolution_projected_trace_of_level
    (F := F) a hα hs L (fun ψ _ ↦ hQ ψ) φ hL
  change S = (A(φ)).comp Pspec at heq
  subst S
  exact ⟨hS, hQ φ, ht⟩

section Kernels

open UniformSpace
open scoped ComplexConjugate InnerProductSpace ENNReal Pointwise TensorProduct

variable (hs₁ : 1 < s) (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F))

local notation "hs₊" => (zero_lt_one.trans hs₁).le
local notation "w" => (fun g : C𝔽 ↦ intervalSobolevDensity (-α) α s (logNorm g))
local notation "ν" => intervalSobolevMeasure μ𝔽 logNorm (-α) α s
local notation "Aφ" => hardySobolevTestAction μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₊ φ
local notation "PX(" t ")" => geometricProjection (F := F) t hα hs₊
local notation "PY(" t ")" => spectralProjection (F := F) t hα hs₊
local notation "T(" t ")" => (Aφ).comp PY(t)
local notation "L²kernel" => Lp ℂ 2 ((ν).prod ν)

/-- The logarithmic coordinate is continuous. -/
private theorem projectedConvolution_log_continuous : Continuous (logIdeleClassNorm F) :=
  Real.continuousOn_log.comp_continuous
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (m𝔽).continuous))
    (fun _ ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne')

/-- The symmetric Sobolev weight is continuous. -/
private theorem projectedConvolution_weight_continuous : Continuous w := by
  have hd : Continuous (intervalSobolevDensity (-α) α s) := by
    unfold intervalSobolevDensity
    exact Continuous.mul (by fun_prop)
      (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by positivity))
  exact hd.comp projectedConvolution_log_continuous

/-- The weighted measure is locally finite by continuity of the weight. -/
private local instance projectedConvolution_weightedLocallyFinite : IsLocallyFiniteMeasure ν :=
  IsLocallyFiniteMeasure.withDensity_ofReal projectedConvolution_weight_continuous

/-- The row formula determines the operator represented by the kernel. -/
private theorem projectedConvolution_kernelOperator_eq (B : W₀ →L[ℂ] W₀) (k : L²kernel)
    (hk : ∀ h : W₀, ∀ᵐ x ∂ν, (B h) x = ∫ y, k (x, y) * h y ∂ν) :
    (integralKernelOperator ν k).val = B := by
  apply ContinuousLinearMap.ext
  intro h
  apply Lp.ext
  filter_upwards [hk h, integralKernelOperator_apply ν k h] with x hx hy
  exact hy.2.trans hx.symm

/-- Paper: Theorem 11.4.3.1, p. 603, and Theorem 11.4.3.5, p. 604. On the line
or a positive-width strip, the spectral operator has a unique weighted kernel class.
The first coordinate is the output. -/
theorem projectedConvolution_existsUnique_weightedKernel :
    ∃! K : L²kernel, ∀ h : W₀, ∀ᵐ x ∂ν,
      Integrable (fun y ↦ K (x, y) * h y) ν ∧
      (T(a) h) x = ∫ y, K (x, y) * h y ∂ν := by
  let B := T(a)
  have hn := (spectralProjection_convolution_trace a hα hs₊ hs₁ φ).choose
  have ht := (mem_traceClassOperators_iff_isNuclearOperator B).2 hn
  have hh : B ∈ hilbertSchmidtOperators W₀ W₀ := by
    refine ⟨ht.1, ?_⟩
    obtain ⟨d⟩ := (isCompactOperator_iff_nonempty_singularExpansion B).1 ht.1
    have hc : Summable (fun n ↦ (d.coeff n : ℝ)) := by
      simpa only [Real.rpow_one, ← d.coeff_eq_approximationNumber] using ht.2
    simp only [Real.rpow_two, ← d.coeff_eq_approximationNumber, pow_two]
    refine (hc.mul_left (∑' n, (d.coeff n : ℝ))).of_nonneg_of_le
      (fun n ↦ mul_nonneg (d.coeff n).coe_nonneg (d.coeff n).coe_nonneg) fun n ↦ ?_
    exact mul_le_mul_of_nonneg_right (hc.le_tsum n fun i _ ↦ (d.coeff i).coe_nonneg)
      (d.coeff n).coe_nonneg
  obtain ⟨k, hk⟩ := (bijective_integralKernelOperator ν).surjective ⟨B, hh⟩
  refine ⟨k, ?_, ?_⟩
  · intro h
    simpa only [hk] using integralKernelOperator_apply ν k h
  · intro l hl
    apply (bijective_integralKernelOperator ν).injective
    apply Subtype.ext
    exact (projectedConvolution_kernelOperator_eq B l (fun h ↦ (hl h).mono fun _ hx ↦ hx.2)).trans
      (congrArg Subtype.val hk).symm

/-- Paper: Theorem 11.4.3.1, p. 603, and Theorem 11.4.3.5, p. 604. The weighted
Hilbert–Schmidt kernel of convolution after the spectral projection. -/
def projectedConvolutionWeightedKernel : L²kernel :=
  (projectedConvolution_existsUnique_weightedKernel a hα hs₁ φ).exists.choose

local notation "K(" t ")" => projectedConvolutionWeightedKernel t hα hs₁ φ

/-- The chosen weighted kernel represents the input-projected operator. -/
private theorem projectedConvolution_weightedKernel_operator :
    (integralKernelOperator ν K(a)).val = T(a) :=
  projectedConvolution_kernelOperator_eq T(a) K(a) (fun h ↦
    ((projectedConvolution_existsUnique_weightedKernel a hα hs₁ φ).exists.choose_spec h).mono
      (fun _ hx ↦ hx.2))

/-- The nonzero singular coefficients sum to the trace norm. -/
private theorem projectedConvolution_coeff_hasSum (d : SingularExpansion T(a)) :
    HasSum (fun j : {j // d.coeff j ≠ 0} ↦ (d.coeff j : ℝ))
      (traceNorm (show nuclearEndomorphisms W₀ from
        ⟨T(a), (spectralProjection_convolution_trace a hα hs₊ hs₁ φ).choose⟩)) := by
  let N : nuclearEndomorphisms W₀ :=
    ⟨T(a), (spectralProjection_convolution_trace a hα hs₊ hs₁ φ).choose⟩
  have ht := (mem_traceClassOperators_iff_isNuclearOperator N.val).2 N.property
  have hcoeff : Summable (fun n ↦ approximationNumber T(a) n ^ (1 : ℝ)) := ht.2
  have hc : Summable (fun n ↦ (d.coeff n : ℝ)) := by
    simpa only [Real.rpow_one, ← d.coeff_eq_approximationNumber] using hcoeff
  have hsum : (∑' n, (d.coeff n : ℝ)) = traceNorm N := by
    rw [← schattenNorm_one_eq_traceNorm N]
    change (∑' n, (d.coeff n : ℝ)) =
      (∑' n, approximationNumber N.val n ^ (1 : ℝ)) ^ (1 / (1 : ℝ))
    simp only [div_one, Real.rpow_one]
    exact tsum_congr d.coeff_eq_approximationNumber
  refine (hasSum_subtype_iff_of_support_subset (s := {n | d.coeff n ≠ 0}) ?_).mpr
    (hsum ▸ hc.hasSum)
  intro n hn hz
  exact hn (by simp only [hz, NNReal.coe_zero])

/-- An absolutely summable singular expansion also converges in the projective completion. -/
private theorem singularExpansion_hasSum_projective {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] {B : G →L[ℂ] G} (d : SingularExpansion B)
    (hc : Summable (fun j : {j // d.coeff j ≠ 0} ↦ (d.coeff j : ℝ))) :
    let E := ProjectiveTensor (StrongDual ℂ G) G
    let term (j : {j // d.coeff j ≠ 0}) : E :=
      ((d.coeff j : ℂ) • innerSL ℂ (d.source j)) ⊗ₜ[ℂ] d.target j
    ∃ z : Completion E, completedProjectiveTensorToOperators z = B ∧
      HasSum (fun j ↦ Completion.coe' (term j)) z := by
  intro E term
  let := uniformContinuousConstSMul_of_continuousConstSMul ℂ
    (ProjectiveTensor (StrongDual ℂ G) G)
  let I := {j // d.coeff j ≠ 0}
  let V := WithLocalSeminorm (banachProjectiveSeminorm (X := StrongDual ℂ G) (Y := G))
  let v (j : I) : V := innerSL ℂ (d.source j) ⊗ₜ[ℂ] d.target j
  have hv : Summable (fun j : I ↦ (d.coeff j : ℂ) • (v j : Completion V)) := by
    refine hc.of_norm_bounded fun j ↦ ?_
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      Completion.norm_coe]
    refine mul_le_of_le_one_right (d.coeff j).2 ?_
    exact (projectiveSeminorm_tmul_le _ _).trans_eq (by
      rw [innerSL_apply_norm, d.orthonormal_source.norm_eq_one,
        d.orthonormal_target.norm_eq_one, one_mul])
  let liftTensor : V →L[ℂ] ProjectiveTensor (StrongDual ℂ G) G := fromProjectiveSeminorm
  let J := liftTensor.completion
  have hJ (j : I) : J ((d.coeff j : ℂ) • (v j : Completion V)) = Completion.coe' (term j) := by
    rw [map_smul, show J (v j) = (liftTensor (v j) : Completion (ProjectiveTensor (StrongDual ℂ G) G))
      from liftTensor.completion_apply_coe (v j), ← Completion.coe_smul]
    exact congrArg Completion.coe' (TensorProduct.smul_tmul' _ _ _)
  obtain ⟨u, hu⟩ := hv
  have hz := (J.hasSum hu).congr_fun fun j ↦ (hJ j).symm
  refine ⟨J u, (completedProjectiveTensorToOperators.hasSum hz).unique ?_, hz⟩
  apply d.hasSum_opNorm.congr_fun
  intro j
  rw [completedProjectiveTensorToOperators_coe]
  apply ContinuousLinearMap.ext
  intro h
  rw [show term j = ((d.coeff j : ℂ) • innerSL ℂ (d.source j)) ⊗ₜ[ℂ] d.target j from rfl,
    tensorToFiniteRank_tmul]
  exact (smul_smul _ _ _).symm

/-- Paper: Theorem 11.4.3.1, p. 603, and Theorem 11.4.3.5, p. 604. Finite sums of
the singular tensors converge in the completed projective tensor product to a tensor
representing the spectral operator. -/
theorem projectedConvolution_singularTensors_projective (d : SingularExpansion T(a)) :
    let E := ProjectiveTensor (StrongDual ℂ W₀) W₀
    let term (j : {j // d.coeff j ≠ 0}) : E :=
      ((d.coeff j : ℂ) • innerSL ℂ (d.source j)) ⊗ₜ[ℂ] d.target j
    ∃ z : Completion E, completedProjectiveTensorToOperators z = T(a) ∧
      HasSum (fun j ↦ Completion.coe' (term j)) z := by
  exact singularExpansion_hasSum_projective d (projectedConvolution_coeff_hasSum a hα hs₁ φ d).summable

section SingularKernels

variable {G : Type*} [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (η : Measure G) [IsFiniteMeasureOnCompacts η] [η.InnerRegular]

/-- The integral operator of a rank-one kernel is the associated rank-one map. -/
private theorem integralKernelOperator_eq_rankOne {k : Lp ℂ 2 (η.prod η)} {u v : Lp ℂ 2 η}
    (hk : (k : G × G → ℂ) =ᵐ[η.prod η] fun p ↦ ⟪v p.2, u p.1⟫_ℂ) :
    (integralKernelOperator η k).val = (innerSL ℂ v).smulRight u := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [integralKernelOperator_apply η k f, Measure.ae_ae_of_ae_prod hk,
    Lp.coeFn_smul ⟪v, f⟫_ℂ u] with x hx hxy hsmul
  change (integralKernelOperator η k).val f x = (⟪v, f⟫_ℂ • u : Lp ℂ 2 η) x
  rw [hx.2, hsmul, Pi.smul_apply, smul_eq_mul, L2.inner_def]
  rw [mul_comm _ (u x), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hxy] with y hy
  rw [show k (x, y) = ⟪v y, u x⟫_ℂ from hy, RCLike.inner_apply, RCLike.inner_apply]
  ring

/-- Product L² convergence of the singular kernels follows from absolute summability
and uniqueness of the operator represented by the limit. -/
private theorem integralKernelOperator_singular_hasSum (B : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 η)
    (d : SingularExpansion B) (hc : Summable (fun j : {j // d.coeff j ≠ 0} ↦ (d.coeff j : ℝ)))
    (K : Lp ℂ 2 (η.prod η)) (hK : (integralKernelOperator η K).val = B) :
    ∃ L : {j // d.coeff j ≠ 0} → Lp ℂ 2 (η.prod η),
      (∀ j, (L j : G × G → ℂ) =ᵐ[η.prod η] fun z ↦
        (d.coeff j : ℂ) * d.target j z.1 * conj (d.source j z.2)) ∧
      (∀ j, ‖L j‖ = (d.coeff j : ℝ)) ∧ HasSum L K := by
  let I := {j // d.coeff j ≠ 0}
  choose k hk hnorm using fun j : I ↦ L2.exists_outerProduct (d.target j) (d.source j)
  let L (j : I) : Lp ℂ 2 (η.prod η) := (d.coeff j : ℂ) • k j
  have hL (j : I) : (L j : G × G → ℂ) =ᵐ[η.prod η] fun z ↦
      (d.coeff j : ℂ) * d.target j z.1 * conj (d.source j z.2) := by
    filter_upwards [Lp.coeFn_smul (d.coeff j : ℂ) (k j), hk j] with z h₁ h₂
    simp only [L, h₁, Pi.smul_apply, smul_eq_mul, h₂, RCLike.inner_apply]
    ring
  have hLn (j : I) : ‖L j‖ = (d.coeff j : ℝ) := by
    rw [norm_smul, hnorm, d.orthonormal_source.norm_eq_one, d.orthonormal_target.norm_eq_one,
      mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (d.coeff j).coe_nonneg]
  have hsum : Summable L :=
    hc.of_norm_bounded (fun j ↦ (hLn j).le)
  let sw : Lp ℂ 2 (η.prod η) →ₗᵢ[ℂ] Lp ℂ 2 (η.prod η) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  let e := (hilbertSchmidtOperators_equiv_Lp_prod η η).choose
  let op : Lp ℂ 2 (η.prod η) →ₗ[ℂ] (Lp ℂ 2 η →L[ℂ] Lp ℂ 2 η) :=
    (hilbertSchmidtOperators (Lp ℂ 2 η) (Lp ℂ 2 η)).subtype.comp (e.toLinearMap.comp sw.toLinearMap)
  have hbound (k : Lp ℂ 2 (η.prod η)) : ‖op k‖ ≤ 1 * ‖k‖ := by
    let B := integralKernelOperator η k
    have hB : IsCompactOperator B.val ∧
        Summable (fun n ↦ approximationNumber B.val n ^ (2 : ℝ)) := B.property
    have hle := hB.2.le_tsum 0 (fun n _ ↦ by rw [Real.rpow_two]; positivity)
    rw [approximationNumber_zero_eq_opNorm B.val hB.1, Real.rpow_two] at hle
    change ‖B.val‖ ≤ 1 * ‖k‖
    rw [one_mul, ← schattenNorm_integralKernelOperator η k]
    change ‖B.val‖ ≤ (∑' n, approximationNumber B.val n ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg B.val)]
    exact Real.sqrt_le_sqrt hle
  let A := op.mkContinuous 1 hbound
  have hA (j : I) : A (L j) = (d.coeff j : ℂ) •
      (innerSL ℂ (d.source j)).smulRight (d.target j) := by
    change op ((d.coeff j : ℂ) • k j) = _
    rw [map_smul]
    exact congrArg ((d.coeff j : ℂ) • ·) (integralKernelOperator_eq_rankOne η (hk j))
  have heq : A (∑' j, L j) = A K := by
    change A (∑' j, L j) = (integralKernelOperator η K).val
    rw [hK]
    exact ((A.hasSum hsum.hasSum).congr_fun fun j ↦ (hA j).symm).unique d.hasSum_opNorm
  have hinj : Injective A := Subtype.val_injective.comp (bijective_integralKernelOperator η).injective
  exact ⟨L, hL, hLn, (hinj heq) ▸ hsum.hasSum⟩

end SingularKernels

/-- Almost-everywhere representatives of summable L² tensors give the same L² limit. -/
private theorem tendsto_eLpNorm_finset_sub_of_hasSum {X I : Type*} [MeasurableSpace X]
    [Countable I] (η : Measure X) {L : I → Lp ℂ 2 η} {k : Lp ℂ 2 η}
    {f : I → X → ℂ} (hf : ∀ j, (L j : X → ℂ) =ᵐ[η] f j) (hsum : HasSum L k) :
    Tendsto (fun J : Finset I ↦ eLpNorm (fun x ↦ (∑ j ∈ J, f j x) - k x) 2 η) atTop (𝓝 0) := by
  have hlim : Tendsto (fun J : Finset I ↦ ∑ j ∈ J, L j) atTop (𝓝 k) := hsum
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hlim).congr
  intro J
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_fun_finsetSum J L, ae_all_iff.2 hf] with x hx hfx
  simp only [Pi.sub_apply, hx, hfx]

/-- The singular kernels sum in product L² to the chosen weighted kernel. -/
private theorem projectedConvolution_singularKernel_hasSum (d : SingularExpansion T(a)) :
    ∃ L : {j // d.coeff j ≠ 0} → L²kernel,
      (∀ j, (L j : C𝔽 × C𝔽 → ℂ) =ᵐ[(ν).prod ν] fun z ↦
        (d.coeff j : ℂ) * d.target j z.1 * conj (d.source j z.2)) ∧
      (∀ j, ‖L j‖ = (d.coeff j : ℝ)) ∧ HasSum L (K(a)) :=
  integralKernelOperator_singular_hasSum ν T(a) d
    (projectedConvolution_coeff_hasSum a hα hs₁ φ d).summable K(a)
    (projectedConvolution_weightedKernel_operator a hα hs₁ φ)

/-- Paper: Theorem 11.4.3.1, p. 603, and Theorem 11.4.3.5, p. 604. The same finite
singular sums converge in the weighted product L² norm to the kernel class. -/
theorem projectedConvolution_singularTensors_L2 (d : SingularExpansion T(a)) :
    Tendsto (fun J : Finset {j // d.coeff j ≠ 0} ↦ eLpNorm
      (fun z : C𝔽 × C𝔽 ↦ (∑ j ∈ J, (d.coeff j : ℂ) * d.target j z.1 *
        conj (d.source j z.2)) - K(a) z) 2 ((ν).prod ν)) atTop (𝓝 0) := by
  have h := projectedConvolution_singularKernel_hasSum a hα hs₁ φ d
  obtain ⟨L, hL, _, hsum⟩ := h
  exact tendsto_eLpNorm_finset_sub_of_hasSum ((ν).prod ν) hL hsum

/-- Paper: Definition 11.4.3.2, p. 603. For either weight the global spectral
Haar kernel is the weighted kernel times the density at the input. -/
def projectedConvolutionSpectralHaarKernel (z : C𝔽 × C𝔽) : ℂ :=
  w z.2 * K(a) z

local notation "kY(" t ")" => projectedConvolutionSpectralHaarKernel t hα hs₁ φ

/-- Paper: Definition 11.4.3.2, p. 603. Subtracting the spectral Haar kernel
from the convolution kernel gives the global geometric Haar kernel. -/
def projectedConvolutionGeometricHaarKernel (z : C𝔽 × C𝔽) : ℂ :=
  φ.val (z.1 * z.2⁻¹) - kY(a) z

local notation "kX(" t ")" => projectedConvolutionGeometricHaarKernel t hα hs₁ φ

/-- The symmetric Sobolev weight is positive at every point. -/
private theorem projectedConvolution_weight_pos (x : C𝔽) : 0 < w x :=
  mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- Haar measure and the positive weighted measure have the same null sets. -/
private theorem projectedConvolution_haar_ac : μ𝔽 ≪ ν :=
  withDensity_absolutelyContinuous'
    (projectedConvolution_weight_continuous (F := F) (α := α) (s := s)).measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (projectedConvolution_weight_pos x)).ne')

/-- Substituting the density in an integrable row preserves absolute integrability. -/
private theorem projectedConvolution_integrable_weight (f : C𝔽 → ℂ) :
    Integrable f ν ↔ Integrable (fun y ↦ (w y : ℂ) * f y) μ𝔽 := by
  have hw := (projectedConvolution_weight_continuous (F := F) (α := α) (s := s)).measurable.ennreal_ofReal
  have h := integrable_withDensity_iff_integrable_smul' (μ := μ𝔽) hw
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g := f)
  simpa only [intervalSobolevMeasure, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_ofReal (projectedConvolution_weight_pos _).le, Complex.real_smul] using h

/-- Substituting the density in a weighted integral. -/
private theorem projectedConvolution_integral_weight (f : C𝔽 → ℂ) :
    (∫ y, f y ∂ν) = ∫ y, (w y : ℂ) * f y ∂μ𝔽 := by
  have hw := (projectedConvolution_weight_continuous (F := F) (α := α) (s := s)).measurable.ennreal_ofReal
  have h := integral_withDensity_eq_integral_toReal_smul (μ := μ𝔽) hw
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f
  simpa only [intervalSobolevMeasure, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_ofReal (projectedConvolution_weight_pos _).le, Complex.real_smul] using h

/-- The convolution kernel before either projection is continuous in both variables. -/
private theorem projectedConvolution_test_continuous : Continuous φ.val :=
  continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)

/-- The unconstrained convolution row through the weighted pairing. -/
private theorem projectedConvolution_row_pairing (x : C𝔽) (v h : W₀)
    (hv : (v : C𝔽 → ℂ) =ᵐ[ν] fun y ↦ conj (φ.val (x * y⁻¹)) / w y) :
    Integrable (fun y ↦ φ.val (x * y⁻¹) * h y) μ𝔽 ∧
      (∫ y, φ.val (x * y⁻¹) * h y ∂μ𝔽) = ⟪v, h⟫_ℂ := by
  have hp : (fun y ↦ (w y : ℂ) * ⟪v y, h y⟫_ℂ) =ᵐ[μ𝔽]
      fun y ↦ φ.val (x * y⁻¹) * h y := by
    filter_upwards [projectedConvolution_haar_ac.ae_le hv] with y hy
    have hn : (w y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (projectedConvolution_weight_pos y).ne'
    rw [RCLike.inner_apply, hy, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp
  exact ⟨((projectedConvolution_integrable_weight _).1 (L2.integrable_inner v h)).congr hp,
    (((L2.inner_def v h).trans (projectedConvolution_integral_weight _)).trans
      (integral_congr_ae hp)).symm⟩

/-- Changing the integration variable by Haar invariance puts convolution in output-first coordinates. -/
private theorem projectedConvolution_unprojected_apply (h : W₀) :
    (Aφ h : C𝔽 → ℂ) =ᵐ[μ𝔽] fun x ↦ ∫ y, φ.val (x * y⁻¹) * h y ∂μ𝔽 := by
  filter_upwards [hardySobolevTestAction_apply μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₊ φ h] with x hx
  rw [hx, lcaConvolution]
  let g (y : C𝔽) := φ.val y * h (y⁻¹ * x)
  calc
    (∫ y, g y ∂μ𝔽) = ∫ y, g (x / y) ∂μ𝔽 := (integral_div_left_eq_self g μ𝔽 x).symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun y ↦ by simp [g, div_eq_mul_inv, mul_assoc]

/-- The raw convolution rows give a continuous family in the weighted L² space. -/
private theorem projectedConvolution_rawRows :
    ∃ r : C𝔽 → W₀, Continuous r ∧
      ∀ x, (r x : C𝔽 → ℂ) =ᵐ[ν] fun y ↦ conj (φ.val (x * y⁻¹)) / w y := by
  let raw (x y : C𝔽) : ℂ := conj (φ.val (x * y⁻¹)) / w y
  have hc : Continuous (Function.uncurry raw) := by
    apply ((Complex.continuous_conj.comp (projectedConvolution_test_continuous φ)).comp
      (continuous_fst.mul continuous_snd.inv)).div
      ((Complex.continuous_ofReal.comp projectedConvolution_weight_continuous).comp continuous_snd)
    exact fun p ↦ Complex.ofReal_ne_zero.mpr (projectedConvolution_weight_pos p.2).ne'
  let S : Set C𝔽 := tsupport φ.val
  have hS : IsCompact S := φ.property.2
  have hsupp {x : C𝔽} {C : Set C𝔽} (hx : x ∈ C) : support (raw x) ⊆ S⁻¹ * C := by
    intro y hy
    have hφ : x * y⁻¹ ∈ S :=
      subset_tsupport _ (fun h ↦ hy (by simp [raw, h]))
    refine ⟨(x * y⁻¹)⁻¹, ?_, x, hx, by group⟩
    simpa only [Set.mem_inv, inv_inv] using hφ
  have hm (x : C𝔽) : MemLp (raw x) 2 ν :=
    (hc.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hS.inv.mul isCompact_singleton)
        (hsupp (mem_singleton x)))
  let r (x : C𝔽) : W₀ := (hm x).toLp (raw x)
  have hr (x : C𝔽) : (r x : C𝔽 → ℂ) =ᵐ[ν] raw x := (hm x).coeFn_toLp
  refine ⟨r, continuous_iff_continuousAt.mpr (fun x ↦ ?_), hr⟩
  obtain ⟨C, hC, hxC⟩ := exists_compact_mem_nhds x
  let E := S⁻¹ * C
  have hE : IsCompact E := hS.inv.mul hC
  have hz (t : C𝔽) (ht : t ∈ C) (y : C𝔽) (hy : y ∉ E) : raw t y = 0 :=
    notMem_support.mp fun hn ↦ hy (hsupp ht hn)
  obtain ⟨M, hM⟩ := (hC.prod hE).bddAbove_image hc.norm.continuousOn
  let b := max M 0
  have hb (t : C𝔽) (ht : t ∈ C) (y : C𝔽) (hy : y ∈ E) : ‖raw t y‖ ≤ b :=
    (hM (mem_image_of_mem _ (show (t, y) ∈ C ×ˢ E from ⟨ht, hy⟩))).trans (le_max_left _ _)
  let D (t y : C𝔽) : ℝ := ‖raw t y - raw x y‖ ^ 2
  have hd : ContinuousAt (fun t ↦ ∫ y in E, D t y ∂ν) x := by
    have : IsFiniteMeasure ((ν).restrict E) := ⟨by simpa using hE.measure_lt_top (μ := ν)⟩
    apply continuousAt_of_dominated (bound := fun _ ↦ (2 * b) ^ 2)
    · exact .of_forall fun t ↦
        ((((hc.comp (continuous_const.prodMk continuous_id)).sub
          (hc.comp (continuous_const.prodMk continuous_id))).norm).pow 2).aestronglyMeasurable
    · filter_upwards [hxC] with t ht
      filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (by linarith only [hb t ht y hy, hb x (mem_of_mem_nhds hxC) y hy])) _
    · exact integrable_const _
    · exact .of_forall fun y ↦
        ((((hc.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm).pow 2).continuousAt
  have hnorm (t : C𝔽) (ht : t ∈ C) : ‖r t - r x‖ ^ 2 = ∫ y in E, D t y ∂ν := by
    rw [spectralTruncatedConvolution_trace_tendsto_norm_sq, ← integral_indicator hE.isClosed.measurableSet]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (r t) (r x), hr t, hr x] with y hy hty hxy
    rw [hy, Pi.sub_apply, hty, hxy]
    by_cases he : y ∈ E
    · rw [indicator_of_mem he]
    · rw [indicator_of_notMem he, hz t ht y he, hz x (mem_of_mem_nhds hxC) y he]
      simp
  have hlim : Tendsto (fun t ↦ ‖r t - r x‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have hzero : (∫ y in E, D x y ∂ν) = 0 := by simp [D]
    rw [ContinuousAt, hzero] at hd
    exact hd.congr' (Filter.Eventually.mono hxC fun t ht ↦ (hnorm t ht).symm)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hlim.sqrt)

/-- The almost-everywhere kernel slices are determined by testing against a countable dense set. -/
private theorem projectedConvolution_rows_unique (r : C𝔽 → W₀)
    (hr : ∀ h : W₀, (T(a) h : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ⟪r x, h⟫_ℂ) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, K(a) (x, y) = conj (r x y) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology W₀ := Lp.SecondCountableTopology
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq W₀
  let k := K(a)
  have hk := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable k)).mp (Lp.memLp k)
  have heq (j : ℕ) : ∀ᵐ x ∂ν, (∫ y, k (x, y) * e j y ∂ν) = ⟪r x, e j⟫_ℂ := by
    filter_upwards [(projectedConvolution_existsUnique_weightedKernel a hα hs₁ φ).exists.choose_spec (e j),
      hr (e j)] with x hx hy
    exact hx.2.symm.trans hy
  filter_upwards [hk.prod_right_ae, ae_all_iff.2 heq] with x hslice hx
  let v (y : C𝔽) := conj (k (x, y))
  have hv : MemLp v 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable
      ((Lp.stronglyMeasurable k).comp_measurable measurable_prodMk_left).aestronglyMeasurable)).mpr
    simpa only [Complex.norm_conj, Function.comp_apply] using hslice
  let u := hv.toLp v
  have hi (h : W₀) : ⟪u, h⟫_ℂ = ∫ y, k (x, y) * h y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with y hy
    change u y = v y at hy
    simp only [RCLike.inner_apply, hy, v, Complex.conj_conj]
    ring
  have hf : (fun h : W₀ ↦ ⟪u, h⟫_ℂ) = fun h ↦ ⟪r x, h⟫_ℂ :=
    Continuous.ext_on he (innerSL ℂ u).continuous (innerSL ℂ (r x)).continuous (by
      rintro _ ⟨n, rfl⟩
      exact (hi (e n)).trans (hx n))
  have hu : u = r x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left, congrFun hf (u - r x), sub_self]
  filter_upwards [hv.coeFn_toLp] with y hy
  change u y = v y at hy
  rw [hu, show v y = conj (K(a) (x, y)) from rfl] at hy
  rw [hy, Complex.conj_conj]

/-- Paper: Remark 11.4.3.3, p. 603. The convolution row at each output point is
a weighted L² vector depending continuously on the point. Its orthogonal projections
give continuous representatives of both outputs and recover the spectral kernel rows.
Lean's inner product is linear in the second argument. -/
theorem projectedConvolution_rows :
    ∃ r : C𝔽 → W₀, Continuous r ∧
      (∀ x, (r x : C𝔽 → ℂ) =ᵐ[ν] fun y ↦ conj (φ.val (x * y⁻¹)) / w y) ∧
      (∀ h : W₀, (T(a) h : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ⟪PY(a) (r x), h⟫_ℂ) ∧
      (∀ h : W₀, (Aφ (PX(a) h) : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ⟪PX(a) (r x), h⟫_ℂ) ∧
      ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, K(a) (x, y) = conj ((PY(a) (r x)) y) := by
  obtain ⟨r, hcont, hr⟩ := projectedConvolution_rawRows (α := α) (s := s) φ
  have hpair (h : W₀) : (Aφ h : C𝔽 → ℂ) =ᵐ[μ𝔽] fun x ↦ ⟪r x, h⟫_ℂ :=
    (projectedConvolution_unprojected_apply hα hs₁ φ h).mono fun x hx ↦
      hx.trans (projectedConvolution_row_pairing φ x (r x) h (hr x)).2
  have hν : ν ≪ μ𝔽 := withDensity_absolutelyContinuous _ _
  have hY (h : W₀) : (T(a) h : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ⟪PY(a) (r x), h⟫_ℂ :=
    (hν.ae_eq (hpair (PY(a) h))).mono fun x hx ↦
      hx.trans ((Θ(a, hα, hs₊)).orthogonal.inner_starProjection_left_eq_right _ _).symm
  have hX (h : W₀) : (Aφ (PX(a) h) : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ⟪PX(a) (r x), h⟫_ℂ :=
    (hν.ae_eq (hpair (PX(a) h))).mono fun x hx ↦
      hx.trans ((Θ(a, hα, hs₊)).inner_starProjection_left_eq_right _ _).symm
  exact ⟨r, hcont, hr, hY, hX, projectedConvolution_rows_unique a hα hs₁ φ _ hY⟩

/-- Paper: Theorem 11.4.3.1, p. 603, and Theorem 11.4.3.5, p. 604. Integrating
the spectral Haar kernel in the input variable gives convolution on the spectral input. -/
theorem projectedConvolutionSpectralHaarKernel_apply (h : W₀) :
    ∀ᵐ x ∂μ𝔽, Integrable (fun y ↦ kY(a) (x, y) * h y) μ𝔽 ∧
      (T(a) h) x = ∫ y, kY(a) (x, y) * h y ∂μ𝔽 := by
  filter_upwards [projectedConvolution_haar_ac.ae_le
    ((projectedConvolution_existsUnique_weightedKernel a hα hs₁ φ).exists.choose_spec h)] with x hx
  change Integrable (fun y ↦ kY(a) (x, y) * h y) μ𝔽 ∧
    (T(a) h) x = ∫ y, kY(a) (x, y) * h y ∂μ𝔽
  have he (y : C𝔽) : (w y : ℂ) * (K(a) (x, y) * h y) = kY(a) (x, y) * h y :=
    (mul_assoc _ _ _).symm
  exact ⟨((projectedConvolution_integrable_weight _).1 hx.1).congr (.of_forall he),
    hx.2.trans ((projectedConvolution_integral_weight _).trans (integral_congr_ae (.of_forall he)))⟩

/-- Subtracting the spectral row from the full row gives the complementary output. -/
private theorem integral_complementary_row {X : Type*} [MeasurableSpace X] {η : Measure X}
    {f g : X → ℂ} (hf : Integrable f η) (hg : Integrable g η) {a b c : ℂ}
    (ha : a = ∫ x, f x ∂η) (hb : b = ∫ x, g x ∂η) (hc : a = c + b) :
    Integrable (fun x ↦ f x - g x) η ∧ (∫ x, f x - g x ∂η) = c :=
  ⟨hf.sub hg, by rw [integral_sub hf hg, ← ha, ← hb, hc, add_sub_cancel_right]⟩

/-- Paper: Theorem 11.4.3.4, p. 603, and Theorems 11.4.3.6–7, p. 604. For every
input, integrating the complementary Haar kernel gives convolution on its projection
to theta. This gives ordinary convolution on theta and zero on its orthogonal complement. -/
theorem projectedConvolutionGeometricHaarKernel_apply (h : W₀) :
    ∀ᵐ x ∂μ𝔽, let row := fun y ↦ kX(a) (x, y) * h y
      Integrable row μ𝔽 ∧ (∫ y, row y ∂μ𝔽) = (Aφ (PX(a) h)) x ∧
        (h ∈ Θ(a, hα, hs₊) → (∫ y, row y ∂μ𝔽) = (Aφ h) x) ∧
        (h ∈ (Θ(a, hα, hs₊)).orthogonal → (∫ y, row y ∂μ𝔽) = 0) := by
  obtain ⟨r, _, hr⟩ := projectedConvolution_rawRows (α := α) (s := s) φ
  have hdecomp : Aφ h = Aφ (PX(a) h) + T(a) h :=
    (congrArg Aφ ((Θ(a, hα, hs₊)).starProjection_add_starProjection_orthogonal h).symm).trans
      (map_add Aφ _ _)
  have ha : ∀ᵐ x ∂μ𝔽, (Aφ h) x = (Aφ (PX(a) h)) x + (T(a) h) x := by
    rw [hdecomp]
    exact projectedConvolution_haar_ac.ae_le (Lp.coeFn_add (Aφ (PX(a) h)) (T(a) h))
  have hz : ∀ᵐ x ∂μ𝔽, (0 : W₀) x = 0 :=
    projectedConvolution_haar_ac.ae_le (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ν))
  filter_upwards [projectedConvolutionSpectralHaarKernel_apply a hα hs₁ φ h,
    projectedConvolution_unprojected_apply hα hs₁ φ h, ha, hz] with x hy hx hadd hzero
  intro row
  have hfull := (projectedConvolution_row_pairing φ x (r x) h (hr x)).1
  have hsub := integral_complementary_row hfull hy.1 hx hy.2 hadd
  have heq : row = fun y ↦ φ.val (x * y⁻¹) * h y - kY(a) (x, y) * h y := by
    funext y
    exact sub_mul _ _ _
  have hrow : (∫ y, row y ∂μ𝔽) = (Aφ (PX(a) h)) x :=
    (congrArg (fun f : C𝔽 → ℂ ↦ ∫ y, f y ∂μ𝔽) heq).trans hsub.2
  refine ⟨heq ▸ hsub.1, hrow, fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · exact hrow.trans (congrArg (fun u : W₀ ↦ (Aφ u) x)
      (geometricProjection_apply_of_mem _ _ _ hθ))
  · have hp : PX(a) h = 0 := ((Θ(a, hα, hs₊)).starProjection_apply_eq_zero_iff).2 hθ
    exact hrow.trans ((congrArg (fun u : W₀ ↦ u x) ((congrArg Aφ hp).trans (map_zero Aφ))).trans hzero)

local notation "traceWitness(" t ")" =>
  (spectralProjection_convolution_trace t hα hs₊ hs₁ φ).choose

/-- Passing from strip coordinates to complex zeros preserves the trace series. -/
private theorem hasSum_strip_zeros_of_coordinates {X : Type*}
    (center width : ℝ) (ord : X → ℂ → WithTop ℤ) (count : ℝ → WithTop ℤ → ℕ)
    (test : X → ℂ → ℂ) (trace : ℂ)
    (h :
      let J := {j : X × ℝ × ℝ // j.2.1 ∈ Icc (-width) width ∧
        0 < ord j.1 (((center + j.2.1 : ℝ) : ℂ) + (j.2.2 : ℂ) * Complex.I)}
      let term (j : J) := (count j.val.2.1
        (ord j.val.1 (((center + j.val.2.1 : ℝ) : ℂ) + (j.val.2.2 : ℂ) * Complex.I)) : ℂ) *
        test j.val.1 ((j.val.2.1 : ℂ) + (j.val.2.2 : ℂ) * Complex.I)
      Summable (fun j ↦ ‖term j‖) ∧ HasSum term trace) :
    let Z := {z : X × ℂ // z.2.re - center ∈ Icc (-width) width ∧ 0 < ord z.1 z.2}
    let term (z : Z) := (count (z.val.2.re - center) (ord z.val.1 z.val.2) : ℂ) *
      test z.val.1 (z.val.2 - center)
    Summable (fun z ↦ ‖term z‖) ∧ HasSum term trace := by
  intro Z term
  let point (b t : ℝ) : ℂ := (b : ℂ) + (t : ℂ) * Complex.I
  let J := {j : X × ℝ × ℝ // j.2.1 ∈ Icc (-width) width ∧
    0 < ord j.1 (point (center + j.2.1) j.2.2)}
  have hre (b t : ℝ) : (point b t).re = b := by simp [point]
  have him (b t : ℝ) : (point b t).im = t := by simp [point]
  have hpoint (z : ℂ) : point (center + (z.re - center)) z.im = z := by
    apply Complex.ext
    · rw [hre]; ring
    · exact him _ _
  let r : Z ≃ J :=
    { toFun := fun z ↦ ⟨(z.val.1, z.val.2.re - center, z.val.2.im),
        z.property.1, by rw [hpoint]; exact z.property.2⟩
      invFun := fun j ↦ ⟨(j.val.1, point (center + j.val.2.1) j.val.2.2), by
        simpa only [hre, add_sub_cancel_left] using j.property⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext rfl (hpoint z.val.2))
      right_inv := fun j ↦ Subtype.ext (Prod.ext rfl (Prod.ext (by
        change (point (center + j.val.2.1) j.val.2.2).re - center = j.val.2.1
        rw [hre]
        ring) (him _ _))) }
  let f (j : J) := (count j.val.2.1 (ord j.val.1 (point (center + j.val.2.1) j.val.2.2)) : ℂ) *
    test j.val.1 (point j.val.2.1 j.val.2.2)
  have hf (z : Z) : f (r z) = term z := by
    have hz : point (z.val.2.re - center) z.val.2.im = z.val.2 - center := by
      apply Complex.ext
      · simp [hre]
      · simp [him]
    change (count (z.val.2.re - center)
        (ord z.val.1 (point (center + (z.val.2.re - center)) z.val.2.im)) : ℂ) *
        test z.val.1 (point (z.val.2.re - center) z.val.2.im) =
      (count (z.val.2.re - center) (ord z.val.1 z.val.2) : ℂ) *
        test z.val.1 (z.val.2 - center)
    rw [hpoint, hz]
  have h' : Summable (fun j ↦ ‖f j‖) ∧ HasSum f trace := h
  exact ⟨(r.summable_iff.mpr h'.1).congr fun z ↦ congrArg norm (hf z),
    (r.hasSum_iff.mpr h'.2).congr_fun fun z ↦ (hf z).symm⟩

/-- Paper: Theorem 11.4.3.4, p. 603, and Theorem 11.4.3.6, p. 604. The ambient
spectral trace is the absolutely convergent zero sum. Each zero contributes its full
interior multiplicity or its retained boundary multiplicity, also on the singleton. -/
theorem projectedConvolution_trace_zeroSum (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (_hχ : IsSpectralBasepointChoice τ χ) :
    let ord (ω : PontryaginDual (ideleClassNorm F).ker) (z₀ : ℂ) :=
      meromorphicOrderAt (continuedCompletedHeckeL (F := F) (χ ω)) z₀
    let Z := {z : PontryaginDual (ideleClassNorm F).ker × ℂ //
      z.2.re - a ∈ Icc (-α) α ∧ 0 < ord z.1 z.2}
    let term (z : Z) :=
      let m := spectralStripMultiplicity α s (z.val.2.re - a) (ord z.val.1 z.val.2).untop₀.toNat
      (m : ℂ) * nuclearityTestMellin (χ z.val.1) φ (z.val.2 - a)
    Summable (fun z ↦ ‖term z‖) ∧ HasSum term (hilbertTrace (H := W₀) ⟨T(a), traceWitness(a)⟩) := by
  let Q : nuclearEndomorphisms H(a, hα, hs₊) :=
    ⟨spectralConvolution (F := F) a (hStrip(hα)) hs₊ φ,
      (spectralProjection_convolution_trace a hα hs₊ hs₁ φ).choose_spec.choose⟩
  have htrace : hilbertTrace (H := W₀) ⟨T(a), traceWitness(a)⟩ = hilbertTrace Q :=
    (spectralProjection_convolution_trace a hα hs₊ hs₁ φ).choose_spec.choose_spec
  have hsum := spectralStripConvolution_trace_of_commonKernel (F := F) a χ _hχ hα hs₁ φ
    (spectralStripJet_commonKernel (a := a) χ _hχ hα hs₊) Q rfl
  exact hasSum_strip_zeros_of_coordinates a α
    (fun ω z ↦ meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) z)
    (fun b z ↦ spectralStripMultiplicity α s b z.untop₀.toNat)
    (fun ω z ↦ nuclearityTestMellin (χ ω) φ z) _ ⟨hsum.1, htrace.symm ▸ hsum.2⟩

/-- Summable L¹ costs give pointwise absolute convergence and an integrable sum of norms. -/
private theorem integrable_tsum_norm_of_bound {X I : Type*} [MeasurableSpace X] [Countable I]
    (η : Measure X) (f : I → X → ℂ) (c : I → ℝ)
    (hc₀ : ∀ i, 0 ≤ c i) (hc : Summable c) (hf : ∀ i, Integrable (f i) η)
    (hb : ∀ i, (∫ x, ‖f i x‖ ∂η) ≤ c i) :
    (∀ᵐ x ∂η, Summable (fun i ↦ ‖f i x‖)) ∧
      Integrable (fun x ↦ ∑' i, ‖f i x‖) η ∧
      (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂η) ≤ ENNReal.ofReal (∑' i, c i) := by
  let g (x : X) := ∑' i, ‖f i x‖ₑ
  have hm : AEMeasurable g η := AEMeasurable.tsum (fun i ↦ (hf i).aestronglyMeasurable.eNorm)
  have hbound : (∫⁻ x, g x ∂η) ≤ ENNReal.ofReal (∑' i, c i) := by
    rw [show (∫⁻ x, g x ∂η) = ∑' i, ∫⁻ x, ‖f i x‖ₑ ∂η from
      lintegral_tsum (fun i ↦ (hf i).aestronglyMeasurable.eNorm),
      ENNReal.ofReal_tsum_of_nonneg hc₀ hc]
    exact tsum_le_tsum fun i ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hf i)).ge.trans (ENNReal.ofReal_le_ofReal (hb i))
  have hfin : (∫⁻ x, g x ∂η) ≠ ∞ := (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum : ∀ᵐ x ∂η, Summable (fun i ↦ ‖f i x‖) :=
    (ae_lt_top' hm hfin).mono fun x hx ↦ tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne
  refine ⟨hsum, (integrable_toReal_of_lintegral_ne_top hm hfin).congr ?_, hbound⟩
  filter_upwards [hsum] with x hx
  have he := ENNReal.ofReal_tsum_of_nonneg (fun i ↦ norm_nonneg (f i x)) hx
  simp only [ofReal_norm] at he
  rw [← show ENNReal.ofReal (∑' i, ‖f i x‖) = g x from he,
    ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ norm_nonneg (f i x))]

/-- Cauchy–Schwarz bounds the integral of the product of the pointwise norms. -/
private theorem integral_mul_norm_le_of_L2 {X : Type*} [MeasurableSpace X] {η : Measure X}
    (u v : Lp ℂ 2 η) : (∫ x, ‖u x‖ * ‖v x‖ ∂η) ≤ ‖u‖ * ‖v‖ := by
  have hu : MemLp (u : X → ℂ) (ENNReal.ofReal 2) η := by simpa using Lp.memLp u
  have hv : MemLp (v : X → ℂ) (ENNReal.ofReal 2) η := by simpa using Lp.memLp v
  simpa only [← Real.sqrt_eq_rpow, Real.rpow_two, L2.integral_sq_norm (𝕜 := ℂ),
    Real.sqrt_sq (norm_nonneg _)] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hu hv

/-- The sum of the absolute weighted singular diagonal terms is bounded by the trace norm. -/
private theorem projectedConvolution_singularDiagonal_bound (d : SingularExpansion T(a)) :
    let term (j : {j // d.coeff j ≠ 0}) (x : C𝔽) :=
      (d.coeff j : ℂ) * d.target j x * conj (d.source j x)
    (∀ᵐ x ∂ν, Summable (fun j ↦ ‖term j x‖)) ∧
      Integrable (fun x ↦ ∑' j, ‖term j x‖) ν ∧
      (∫⁻ x, ∑' j, ‖term j x‖ₑ ∂ν) ≤
        ENNReal.ofReal (traceNorm (H := W₀) ⟨T(a), traceWitness(a)⟩) := by
  intro term
  let I := {j // d.coeff j ≠ 0}
  have ht (j : I) (x : C𝔽) :
      term j x = (d.coeff j : ℂ) * ⟪d.source j x, d.target j x⟫_ℂ := by
    rw [RCLike.inner_apply]
    dsimp only [term]
    ring
  have hI (j : I) : Integrable (term j) ν :=
    ((L2.integrable_inner (d.source j) (d.target j)).const_mul _).congr
      (.of_forall fun x ↦ (ht j x).symm)
  have hN (j : I) : (∫ x, ‖term j x‖ ∂ν) ≤ (d.coeff j : ℝ) := by
    have hc' : (∫ x, ‖d.target j x‖ * ‖d.source j x‖ ∂ν) ≤ 1 := by
      simpa only [d.orthonormal_target.norm_eq_one, d.orthonormal_source.norm_eq_one, mul_one]
        using integral_mul_norm_le_of_L2 (η := ν) (d.target j) (d.source j)
    change (∫ x, ‖(d.coeff j : ℂ) * d.target j x * conj (d.source j x)‖ ∂ν) ≤ _
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.coeff j).coe_nonneg,
      Complex.norm_conj, mul_assoc, integral_const_mul]
    exact mul_le_of_le_one_right (d.coeff j).coe_nonneg hc'
  have hc := projectedConvolution_coeff_hasSum a hα hs₁ φ d
  simpa only [hc.tsum_eq] using
    integrable_tsum_norm_of_bound ν term (fun j : I ↦ (d.coeff j : ℝ))
      (fun j ↦ (d.coeff j).coe_nonneg) hc.summable hI hN

section KernelDiagonalTrace

variable {G : Type*} [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (η : Measure G) [IsFiniteMeasureOnCompacts η] [η.InnerRegular]

/-- The partition-independent trace diagonal applies to any identified kernel operator. -/
private theorem singularDiagonal_trace_of_kernel (k : Lp ℂ 2 (η.prod η))
    (B : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 η) (hB : IsNuclearOperator B) (d : SingularExpansion B)
    (hK : (integralKernelOperator η k).val = B) :
    let f (x : G) := ∑' j : {j // d.coeff j ≠ 0},
      (d.coeff j : ℂ) * d.target j x * conj (d.source j x)
    Integrable f η ∧ (∫ x, f x ∂η) = hilbertTrace (H := Lp ℂ 2 η) ⟨B, hB⟩ := by
  subst B
  intro f
  obtain ⟨D, hlim, _, hD⟩ := exists_integralKernel_smoothening η k hB
  let P := (nonempty_kernelAveragingPartition η).some
  have haf : f =ᵐ[η] D := (ae_hasSum_diagonalLimit η P k hB d D (hlim P)).mono
    fun _ hx ↦ hx.tsum_eq
  exact ⟨((memLp_one_iff_integrable).1 (Lp.memLp D)).congr haf.symm,
    (integral_congr_ae haf).trans hD.symm⟩

end KernelDiagonalTrace

/-- Paper: Theorem 11.4.3.4, p. 603, and Theorem 11.4.3.6, p. 604. The singular
diagonal converges absolutely almost everywhere, is integrable for the weighted measure,
and integrates to the spectral trace. -/
theorem projectedConvolution_singularDiagonal_trace (d : SingularExpansion T(a)) :
    let term (j : {j // d.coeff j ≠ 0}) (x : C𝔽) :=
      (d.coeff j : ℂ) * d.target j x * conj (d.source j x)
    (∀ᵐ x ∂ν, Summable (fun j ↦ ‖term j x‖)) ∧
      Integrable (fun x ↦ ∑' j, ‖term j x‖) ν ∧
      Integrable (fun x ↦ ∑' j, term j x) ν ∧
      (∫ x, ∑' j, term j x ∂ν) = hilbertTrace (H := W₀) ⟨T(a), traceWitness(a)⟩ := by
  have hnorm := projectedConvolution_singularDiagonal_bound a hα hs₁ φ d
  exact ⟨hnorm.1, hnorm.2.1, singularDiagonal_trace_of_kernel ν K(a) T(a) traceWitness(a) d
    (projectedConvolution_weightedKernel_operator a hα hs₁ φ)⟩

/-- Paper: Theorem 11.4.3.7, p. 605. The convolution operator is the sum of
its restrictions to geometric and spectral inputs, extended to the full space. -/
theorem convolution_eq_comp_geometricProjection_add_comp_spectralProjection :
    Aφ = (Aφ).comp PX(0) + T(0) := by
  exact (w18_comp_add_comp _ _ _ fun h ↦
    (Θ(0, hα, hs₊)).starProjection_add_starProjection_orthogonal h).symm

/-- The logarithmic coordinate takes multiplication to addition. -/
private theorem projectedConvolution_log_mul (x y : C𝔽) :
    logNorm (x * y) = logNorm x + logNorm y := by
  dsimp only [logIdeleClassNorm]
  rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
    (NNReal.coe_ne_zero.2 (ideleClassNorm F x).ne_zero)
    (NNReal.coe_ne_zero.2 (ideleClassNorm F y).ne_zero)]

include hα in
/-- The logarithm of the symmetric Sobolev weight in its real coordinate. -/
private theorem projectedConvolution_logDensity (t : ℝ) :
    Real.log (intervalSobolevDensity (-α) α s t) =
      2 * α * |t| + (s / 2) * Real.log (1 + t ^ 2) := by
  have hmax : max (Real.exp (2 * -α * t)) (Real.exp (2 * α * t)) =
      Real.exp (2 * α * |t|) := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_right (Real.exp_le_exp.mpr (by
        nlinarith only [mul_nonneg hα ht]))]
    · rw [abs_of_neg ht, max_eq_left (Real.exp_le_exp.mpr (by
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos hα ht.le]))]
      ring_nf
  rw [intervalSobolevDensity, hmax, Real.log_mul (Real.exp_pos _).ne'
    (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_exp, Real.log_rpow (by positivity)]

/-- The polynomial weight has logarithmic derivative bounded by one. -/
private theorem log_one_add_sq_abs_sub_le (x y : ℝ) :
    |Real.log (1 + x ^ 2) - Real.log (1 + y ^ 2)| ≤ |x - y| := by
  let f (t : ℝ) := Real.log (1 + t ^ 2)
  have hd (t : ℝ) : HasDerivAt f (2 * t / (1 + t ^ 2)) t := by
    have hg : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * t) t := by
      simpa only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        (((hasDerivAt_id t).pow 2).const_add 1)
    exact hg.log (by positivity)
  have hb (t : ℝ) : ‖deriv f t‖ ≤ 1 := by
    rw [(hd t).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2),
      div_le_iff₀ (by positivity : 0 < 1 + t ^ 2), one_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hd t).differentiableAt) (fun t _ ↦ hb t) (mem_univ y) (mem_univ x)

include hα in
/-- A uniform logarithmic distance bounds the ratio of the two weights. -/
private theorem projectedConvolution_weight_div_le (hs : 0 ≤ s) (x y : C𝔽) :
    w x / w y ≤ Real.exp ((2 * α + s / 2) * |logNorm x - logNorm y|) := by
  have hx := projectedConvolution_weight_pos (α := α) (s := s) x
  have hy := projectedConvolution_weight_pos (α := α) (s := s) y
  rw [← Real.exp_log (div_pos hx hy), Real.exp_le_exp, Real.log_div hx.ne' hy.ne']
  change Real.log (intervalSobolevDensity (-α) α s (logNorm x)) -
    Real.log (intervalSobolevDensity (-α) α s (logNorm y)) ≤ _
  rw [projectedConvolution_logDensity hα, projectedConvolution_logDensity hα]
  have ha := (le_abs_self (|logNorm x| - |logNorm y|)).trans (abs_abs_sub_abs_le_abs_sub _ _)
  have hb := (le_abs_self (Real.log (1 + logNorm x ^ 2) - Real.log (1 + logNorm y ^ 2))).trans
    (log_one_add_sq_abs_sub_le (logNorm x) (logNorm y))
  calc
    _ = (2 * α) * (|logNorm x| - |logNorm y|) +
        (s / 2) * (Real.log (1 + logNorm x ^ 2) - Real.log (1 + logNorm y ^ 2)) := by ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
        (mul_le_mul_of_nonneg_left hb (by positivity))

/-- The log module is surjective because the idelic norm admits a section. -/
private theorem projectedConvolution_log_surjective : Surjective logNorm := by
  intro r
  let u : ℝ≥0 := ⟨Real.exp r, (Real.exp_pos r).le⟩
  let t : ℝ≥0ˣ := Units.mk0 u (NNReal.coe_ne_zero.mp (Real.exp_pos r).ne')
  obtain ⟨g, hg⟩ := (ideleGroup_quotient.{_,0} F).2.2.2.2.2.2.2.2.2.1 t
  refine ⟨g, ?_⟩
  change Real.log ((ideleClassNorm F g).val : ℝ) = r
  rw [hg]
  exact Real.log_exp r

/-- The square of the weighted norm after translation and renormalization by the center weight. -/
private theorem projectedConvolution_norm_sq_normalized_translate (t : C𝔽)
    (f : C𝔽 → ℂ) (u : W₀)
    (hu : (u : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ((Real.sqrt (w t))⁻¹ : ℂ) * f (t⁻¹ * x)) :
    ‖u‖ ^ 2 = ∫ y, (w (t * y) / w t) * ‖f y‖ ^ 2 ∂μ𝔽 := by
  have hw := (projectedConvolution_weight_continuous (F := F) (α := α) (s := s)).measurable.ennreal_ofReal
  have hp := projectedConvolution_weight_pos (α := α) (s := s) t
  rw [spectralTruncatedConvolution_trace_tendsto_norm_sq, integral_congr_ae (hu.mono
    fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx)]
  rw [show ν = (μ𝔽).withDensity (fun x ↦ ENNReal.ofReal (w x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul hw (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integral_mul_left_eq_self _ t]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    dsimp only
    rw [inv_mul_cancel_left, ENNReal.toReal_ofReal (projectedConvolution_weight_pos _).le,
      smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt hp.le]
    rw [div_eq_mul_inv, ← mul_assoc]

/-- A compactly supported continuous function gives a weighted L² vector after every normalized translation. -/
private theorem projectedConvolution_normalized_translate_memLp (t : C𝔽) (f : C𝔽 → ℂ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp (fun x ↦ ((Real.sqrt (w t))⁻¹ : ℂ) * f (t⁻¹ * x)) 2 ν := by
  apply (continuous_const.mul (hf.comp (continuous_const.mul continuous_id))).memLp_of_hasCompactSupport
  exact (hc.comp_homeomorph (Homeomorph.mulLeft t⁻¹)).mul_left

include hα hs₁ in
/-- On a bounded logarithmic support, the normalized translates have uniform upper and lower bounds. -/
private theorem projectedConvolution_normalized_translate_bounds (t : C𝔽) (R : ℝ)
    (f : C𝔽 → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hR : ∀ y ∈ support f, |logNorm y| ≤ R) (u : W₀)
    (hu : (u : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ((Real.sqrt (w t))⁻¹ : ℂ) * f (t⁻¹ * x)) :
    let c := Real.exp ((2 * α + s / 2) * R)
    c⁻¹ * (∫ y, ‖f y‖ ^ 2 ∂μ𝔽) ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ c * (∫ y, ‖f y‖ ^ 2 ∂μ𝔽) := by
  intro c
  have hp : 0 < c := Real.exp_pos _
  have hi : Integrable (fun y ↦ ‖f y‖ ^ 2) μ𝔽 :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hc (fun y hy ↦
        subset_tsupport _ (show f y ≠ 0 from fun h ↦ hy (by simp [h]))))
  have hw := projectedConvolution_weight_continuous (F := F) (α := α) (s := s)
  have hmid : Integrable (fun y ↦ (w (t * y) / w t) * ‖f y‖ ^ 2) μ𝔽 := by
    have hc' : Continuous (fun y ↦ (w (t * y) / w t) * ‖f y‖ ^ 2) :=
      ((hw.comp (continuous_const.mul continuous_id)).div_const _).mul (hf.norm.pow 2)
    exact hc'.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hc (fun y hy ↦
        subset_tsupport _ (show f y ≠ 0 from fun h ↦ hy (by simp [h]))))
  have hdiff (y : C𝔽) : logNorm (t * y) - logNorm t = logNorm y := by
    rw [projectedConvolution_log_mul, add_sub_cancel_left]
  have hle (y : C𝔽) (hy : y ∈ support f) : w (t * y) / w t ≤ c := by
    apply (projectedConvolution_weight_div_le hα hs₊ (t * y) t).trans
    rw [hdiff]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR y hy) (by positivity))
  have hge (y : C𝔽) (hy : y ∈ support f) : c⁻¹ ≤ w (t * y) / w t := by
    have hz := projectedConvolution_weight_div_le hα hs₊ t (t * y)
    rw [abs_sub_comm, hdiff] at hz
    have h' := hz.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR y hy) (by positivity)))
    apply (inv_le_comm₀ hp (div_pos (projectedConvolution_weight_pos _) (projectedConvolution_weight_pos _))).2
    rw [inv_div]
    exact h'
  rw [projectedConvolution_norm_sq_normalized_translate t f u hu, ← integral_const_mul, ← integral_const_mul]
  refine ⟨integral_mono (hi.const_mul _) hmid ?_, integral_mono hmid (hi.const_mul _) ?_⟩
  · intro y
    by_cases hy : f y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (hge y hy) (sq_nonneg _)
  · intro y
    by_cases hy : f y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (hle y hy) (sq_nonneg _)

/-- Convolution of a nonzero test with its conjugate reflection is nonzero and compactly supported. -/
private theorem projectedConvolution_exists_nonzero_output (hφ : φ ≠ 0) :
    ∃ f b : C𝔽 → ℂ,
      Continuous f ∧ HasCompactSupport f ∧ Continuous b ∧ HasCompactSupport b ∧ b 1 ≠ 0 ∧
      ∀ x, b x = ∫ y, φ.val (x * y⁻¹) * f y ∂μ𝔽 := by
  let f (y : C𝔽) := conj (φ.val y⁻¹)
  let b := lcaConvolution μ𝔽 φ.val f
  have hc := projectedConvolution_test_continuous φ
  have hsupp : HasCompactSupport φ.val := φ.property.2
  have hf : Continuous f := Complex.continuous_conj.comp (hc.comp continuous_inv)
  have hfs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.inv fun y hy ↦ ?_
    exact Set.mem_inv.2 (subset_tsupport _ (fun h ↦ hy (by simp [f, h])))
  have hb : Continuous b := continuous_lcaConvolution_L2 μ𝔽
    (hc.memLp_of_hasCompactSupport hsupp) (hf.memLp_of_hasCompactSupport hfs)
  have hbs : HasCompactSupport b := by
    refine HasCompactSupport.of_support_subset_isCompact (hsupp.mul hfs) ?_
    intro x hx
    by_contra hx'
    apply hx
    change (∫ y, φ.val y * f (y⁻¹ * x) ∂μ𝔽) = 0
    have hz (y : C𝔽) : φ.val y * f (y⁻¹ * x) = 0 := by
      by_contra hn
      have hy := mul_ne_zero_iff.mp hn
      exact hx' ⟨y, subset_tsupport _ hy.1, y⁻¹ * x, subset_tsupport _ hy.2, mul_inv_cancel_left _ _⟩
    simp only [hz, integral_zero]
  have hb₁ : b 1 ≠ 0 := by
    have hx : ∃ x, φ.val x ≠ 0 := by
      by_contra! hz
      apply hφ
      exact Subtype.ext (funext hz)
    obtain ⟨x, hx⟩ := hx
    have hN : Integrable (fun y ↦ ‖φ.val y‖ ^ 2) μ𝔽 :=
      ((hc.memLp_of_hasCompactSupport (p := 2) hsupp).integrable_norm_pow (by norm_num : 2 ≠ 0))
    have hp := integral_pos_of_integrable_nonneg_ne_zero (hc.norm.pow 2) hN
      (fun y ↦ sq_nonneg _) (show ‖φ.val x‖ ^ 2 ≠ 0 from pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    rw [show b 1 = ((∫ y, ‖φ.val y‖ ^ 2 ∂μ𝔽 : ℝ) : ℂ) by
      rw [← integral_complex_ofReal]
      change (∫ y, φ.val y * f (y⁻¹ * 1) ∂μ𝔽) = _
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        simp only [f, mul_one, inv_inv, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨f, b, hf, hfs, hb, hbs, hb₁, fun x ↦ ?_⟩
  change (∫ y, φ.val y * f (y⁻¹ * x) ∂μ𝔽) = _
  let g (y : C𝔽) := φ.val y * f (y⁻¹ * x)
  calc
    (∫ y, g y ∂μ𝔽) = ∫ y, g (x / y) ∂μ𝔽 := (integral_div_left_eq_self g μ𝔽 x).symm
    _ = _ := integral_congr_ae (.of_forall fun y ↦ by simp [g, div_eq_mul_inv, mul_assoc])

/-- The action commutes with translating compactly supported representatives. -/
private theorem projectedConvolution_normalized_translate_action (t : C𝔽) (f b : C𝔽 → ℂ)
    (hb : ∀ x, b x = ∫ y, φ.val (x * y⁻¹) * f y ∂μ𝔽) (u v : W₀)
    (hu : (u : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ((Real.sqrt (w t))⁻¹ : ℂ) * f (t⁻¹ * x))
    (hv : (v : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ ((Real.sqrt (w t))⁻¹ : ℂ) * b (t⁻¹ * x)) :
    Aφ u = v := by
  apply Lp.ext
  have hμ : ν ≪ μ𝔽 := withDensity_absolutelyContinuous _ _
  filter_upwards [hμ.ae_eq (projectedConvolution_unprojected_apply hα hs₁ φ u), hv] with x hx hy
  rw [hx, hy, hb, ← integral_const_mul]
  calc
    (∫ y, φ.val (x * y⁻¹) * u y ∂μ𝔽) =
        ∫ y, φ.val (x * y⁻¹) * (((Real.sqrt (w t))⁻¹ : ℂ) * f (t⁻¹ * y)) ∂μ𝔽 := by
      apply integral_congr_ae
      filter_upwards [projectedConvolution_haar_ac.ae_eq hu] with y h
      rw [h]
    _ = _ := by
      rw [← integral_mul_left_eq_self _ t]
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        dsimp only
        rw [inv_mul_cancel_left, mul_inv_rev]
        ac_rfl

/-- Paper: Theorem 11.4.3.7, p. 604. For the untwisted theta closure and each nonzero
test, convolution on geometric inputs is noncompact. -/
theorem convolution_geometricProjection_not_compact (hφ : φ ≠ 0) :
    ¬ IsCompactOperator ((Aφ).comp PX(0)) := by
  intro hcompact
  have hspec : IsCompactOperator T(0) :=
    ((mem_traceClassOperators_iff_isNuclearOperator _).2
      (spectralProjection_convolution_trace 0 hα hs₊ hs₁ φ).choose).1
  have hA : IsCompactOperator Aφ :=
    (convolution_eq_comp_geometricProjection_add_comp_spectralProjection hα hs₁ φ).symm ▸
      hcompact.add hspec
  obtain ⟨f, b, hf, hfs, hb, hbs, hb₁, hconv⟩ :=
    projectedConvolution_exists_nonzero_output φ hφ
  let E := tsupport f ∪ tsupport b
  have hE : IsCompact E := hfs.union hbs
  have hlog := projectedConvolution_log_continuous (F := F)
  obtain ⟨R, hR⟩ := hE.bddAbove_image hlog.abs.continuousOn
  have hfR (x : C𝔽) (hx : x ∈ support f) : |logNorm x| ≤ R :=
    hR (mem_image_of_mem _ (Or.inl (subset_tsupport _ hx) : x ∈ E))
  have hbR (x : C𝔽) (hx : x ∈ support b) : |logNorm x| ≤ R :=
    hR (mem_image_of_mem _ (Or.inr (subset_tsupport _ hx) : x ∈ E))
  let L := 2 * max R 0 + 1
  choose t ht using fun j : ℕ ↦ projectedConvolution_log_surjective (F := F) ((j : ℝ) * L)
  let raw (t x : C𝔽) (p : C𝔽 → ℂ) := ((Real.sqrt (w t))⁻¹ : ℂ) * p (t⁻¹ * x)
  let Fm (j : ℕ) := projectedConvolution_normalized_translate_memLp (α := α) (s := s) (t j) f hf hfs
  let Bm (j : ℕ) := projectedConvolution_normalized_translate_memLp (α := α) (s := s) (t j) b hb hbs
  let u (j : ℕ) : W₀ := (Fm j).toLp (raw (t j) · f)
  let v (j : ℕ) : W₀ := (Bm j).toLp (raw (t j) · b)
  have huv (j : ℕ) : Aφ (u j) = v j :=
    projectedConvolution_normalized_translate_action hα hs₁ φ (t j) f b hconv _ _
      (Fm j).coeFn_toLp (Bm j).coeFn_toLp
  let c := Real.exp ((2 * α + s / 2) * R)
  let C := Real.sqrt (c * (∫ y, ‖f y‖ ^ 2 ∂μ𝔽))
  let δ := Real.sqrt (c⁻¹ * (∫ y, ‖b y‖ ^ 2 ∂μ𝔽))
  have hδ : 0 < δ := by
    apply Real.sqrt_pos_of_pos
    apply mul_pos (inv_pos.mpr (Real.exp_pos _))
    exact integral_pos_of_integrable_nonneg_ne_zero (hb.norm.pow 2)
      ((hb.memLp_of_hasCompactSupport (p := 2) hbs).integrable_norm_pow (by norm_num : 2 ≠ 0))
      (fun x ↦ sq_nonneg _) (show ‖b 1‖ ^ 2 ≠ 0 from pow_ne_zero 2 (norm_ne_zero_iff.mpr hb₁))
  have hNu (j : ℕ) : ‖u j‖ ≤ C := by
    have h := (projectedConvolution_normalized_translate_bounds hα hs₁ (t j) R f hf hfs hfR _
      (Fm j).coeFn_toLp).2
    change ‖u j‖ ^ 2 ≤ c * (∫ y, ‖f y‖ ^ 2 ∂μ𝔽) at h
    simpa only [C, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h
  have hNv (j : ℕ) : δ ≤ ‖v j‖ := by
    have h := (projectedConvolution_normalized_translate_bounds hα hs₁ (t j) R b hb hbs hbR _
      (Bm j).coeFn_toLp).1
    change c⁻¹ * (∫ y, ‖b y‖ ^ 2 ∂μ𝔽) ≤ ‖v j‖ ^ 2 at h
    simpa only [δ, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h
  have hortho {i j : ℕ} (hij : i < j) : ⟪v i, v j⟫_ℂ = 0 := by
    rw [L2.inner_def, ← integral_zero C𝔽 ℂ]
    apply integral_congr_ae
    filter_upwards [(Bm i).coeFn_toLp, (Bm j).coeFn_toLp] with x hix hjx
    change v i x = raw (t i) x b at hix
    change v j x = raw (t j) x b at hjx
    by_cases hi : b ((t i)⁻¹ * x) = 0
    · simp [hix, raw, hi]
    by_cases hj : b ((t j)⁻¹ * x) = 0
    · simp [hjx, raw, hj]
    have hl (n : ℕ) : logNorm ((t n)⁻¹ * x) = logNorm x - (n : ℝ) * L := by
      have hh := projectedConvolution_log_mul (t n) ((t n)⁻¹ * x)
      rw [mul_inv_cancel_left, ht] at hh
      linarith
    have hiR := hbR ((t i)⁻¹ * x) hi
    have hjR := hbR ((t j)⁻¹ * x) hj
    rw [hl] at hiR hjR
    have hN : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hmul := mul_le_mul_of_nonneg_right hN hL
    have hmax : R ≤ max R 0 := le_max_left _ _
    exfalso
    linarith [(abs_le.mp hiR).2, (abs_le.mp hjR).1, show L = 2 * max R 0 + 1 from rfl]
  have hsep {i j : ℕ} (hij : i < j) : δ ≤ dist (v i) (v j) := by
    rw [dist_eq_norm]
    apply (sq_le_sq₀ hδ.le (norm_nonneg _)).mp
    have hi : ⟪v i, -v j⟫_ℂ = 0 := by rw [inner_neg_right, hortho hij, neg_zero]
    have hs : ‖v i - v j‖ ^ 2 = ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by
      simpa only [sub_eq_add_neg, pow_two, norm_neg] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
    rw [hs]
    exact ((sq_le_sq₀ hδ.le (norm_nonneg _)).2 (hNv i)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  let K := closure (Aφ '' Metric.closedBall 0 C)
  have hK : IsCompact K := hA.isCompact_closure_image_closedBall C
  have hvK (j : ℕ) : v j ∈ K :=
    subset_closure ⟨u j, mem_closedBall_zero_iff.mpr (hNu j), huv j⟩
  obtain ⟨z, _, r, hr, hz⟩ := hK.isSeqCompact hvK
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (δ / 2) (half_pos hδ)
  exact (not_lt_of_ge (hsep (hr (Nat.lt_succ_self N)))) (calc
    dist (v (r N)) (v (r (N + 1))) ≤
        dist (v (r N)) z + dist (v (r (N + 1))) z := dist_triangle_right _ _ _
    _ < δ := by
      have h1 := hN N le_rfl
      have h2 := hN (N + 1) (Nat.le_succ _)
      change dist (v (r N)) z < δ / 2 at h1
      change dist (v (r (N + 1))) z < δ / 2 at h2
      linarith)

/-- Paper: Theorem 11.4.3.7, p. 604. For each nonzero test the untwisted geometric
operator is not nuclear. -/
theorem convolution_geometricProjection_not_nuclear (hφ : φ ≠ 0) :
    ¬ IsNuclearOperator ((Aφ).comp PX(0)) := by
  intro hn
  exact convolution_geometricProjection_not_compact hα hs₁ φ hφ
    ((mem_traceClassOperators_iff_isNuclearOperator _).2 hn).1

variable (U : ℕ → Set (IdeleClassGroup (𝓞 F) F))

/-- Paper: Definition 11.4.3.8, p. 605. The smoothened Haar diagonal is the limit of
the normalized averages over the translated squares at points of convergence.
Deviation: The total function uses Lean's limit convention off the convergence set. -/
def smoothenedHaarDiagonal (k : C𝔽 × C𝔽 → ℂ) (x : C𝔽) : ℂ :=
  limUnder atTop (fun n ↦ haarDiagonalAverage μ𝔽 U k n x)

include hα in
/-- For a symmetric interval and nonnegative order the density dominates one. -/
private theorem projectedConvolution_haar_le_weighted (hs : 0 ≤ s) : μ𝔽 ≤ ν := by
  have hw (x : C𝔽) : 1 ≤ w x := by
    rw [← Real.exp_log (projectedConvolution_weight_pos x), Real.one_le_exp_iff]
    change 0 ≤ Real.log (intervalSobolevDensity (-α) α s (logNorm x))
    rw [projectedConvolution_logDensity hα]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))))
  calc
    μ𝔽 = (μ𝔽).withDensity 1 := (withDensity_one).symm
    _ ≤ ν := withDensity_mono (.of_forall fun x ↦ by
      change 1 ≤ ENNReal.ofReal (w x)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hw x))

/-- Paper: Definition 11.4.3.8, p. 605. Both Haar kernels at a fixed real twist are locally
integrable on the product group. -/
private theorem projectedConvolution_haarKernels_locallyIntegrable_atTwist :
    LocallyIntegrable kY(a) ((μ𝔽).prod μ𝔽) ∧ LocallyIntegrable kX(a) ((μ𝔽).prod μ𝔽) := by
  have hμ : (μ𝔽).prod μ𝔽 ≤ (ν).prod ν :=
    Measure.prod_mono (projectedConvolution_haar_le_weighted (F := F) hα hs₊)
      (projectedConvolution_haar_le_weighted (F := F) hα hs₊)
  have hK : LocallyIntegrable K(a) ((μ𝔽).prod μ𝔽) :=
    ((Lp.memLp K(a)).mono_measure hμ).locallyIntegrable (by norm_num)
  have hw : Continuous (fun p : C𝔽 × C𝔽 ↦ (w p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (projectedConvolution_weight_continuous.comp continuous_snd)
  have hY : LocallyIntegrable kY(a) ((μ𝔽).prod μ𝔽) :=
    LocallyIntegrable.continuous_mul hw hK
  exact ⟨hY, ((projectedConvolution_test_continuous φ).comp
    (continuous_fst.mul continuous_snd.inv)).locallyIntegrable.sub hY⟩

/-- Paper: Definition 11.4.3.8, p. 605. Both untwisted Haar kernels are locally
integrable on the product group. -/
theorem projectedConvolution_haarKernels_locallyIntegrable :
    LocallyIntegrable kY(0) ((μ𝔽).prod μ𝔽) ∧ LocallyIntegrable kX(0) ((μ𝔽).prod μ𝔽) :=
  projectedConvolution_haarKernels_locallyIntegrable_atTwist 0 hα hs₁ φ

/-- Paper: Definition 11.4.3.8, p. 605. A locally integrable kernel has measurable
square averages as functions of the center. -/
theorem measurable_haarDiagonalAverage (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (k : C𝔽 × C𝔽 → ℂ)
    (hk : LocallyIntegrable k ((μ𝔽).prod μ𝔽)) (n : ℕ) :
    Measurable (haarDiagonalAverage μ𝔽 U k n) := by
  let η := (μ𝔽).prod μ𝔽
  let V := U n ×ˢ U n
  obtain ⟨f, hf, hkf⟩ := hk.aestronglyMeasurable.aemeasurable
  have hcongr (x : C𝔽) :
      haarDiagonalAverage μ𝔽 U k n x = haarDiagonalAverage μ𝔽 U f n x := by
    simp only [haarDiagonalAverage, dSequenceAverage, setAverage_eq]
    rw [integral_congr_ae (ae_restrict_of_ae hkf)]
  have hintegral (c : C𝔽 × C𝔽) :
      (∫ z in c • V, f z ∂η) = ∫ z in V, f (c * z) ∂η := by
    let e := MeasurableEquiv.mulLeft c
    have hm : η.map e = η := (measurePreserving_mul_left η c).map_eq
    have hp : e ⁻¹' (c • V) = V := by
      ext z
      exact smul_mem_smul_set_iff
    have hr := e.restrict_map η (c • V)
    rw [hm, hp] at hr
    rw [hr, integral_map_equiv]
    rfl
  have hM : Measurable (fun c : C𝔽 × C𝔽 ↦ ∫ z in V, f (c * z) ∂η) :=
    ((hf.comp (measurable_fst.mul measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  have hformula (x : C𝔽) : haarDiagonalAverage μ𝔽 U f n x =
      (η.real V)⁻¹ • (∫ z in V, f ((x, x) * z) ∂η) := by
    change dSequenceAverage η V f (x, x) = _
    rw [dSequenceAverage, setAverage_eq, measureReal_def, measure_smul, hintegral]
    rfl
  rw [funext hcongr, funext hformula]
  have hcenter : Measurable (fun x : C𝔽 ↦ ∫ z in V, f ((x, x) * z) ∂η) :=
    hM.comp (measurable_id.prodMk measurable_id)
  exact hcenter.const_smul ((η.real V)⁻¹)

local notation "Dn" => haarDiagonalAverage μ𝔽 U
local notation "diag" => smoothenedHaarDiagonal U
local notation "haarVec(" u ")" => (fun x : C𝔽 ↦ (Real.sqrt (w x) : ℂ) * (u : W₀) x)

/-- The averaging sets shrink in the difference variable, uniformly in their center. -/
private theorem eventually_haarSquare_diff_mem (hU : IsDPrimeSequence μ𝔽 U) {V : Set C𝔽}
    (hV : V ∈ 𝓝 (1 : C𝔽)) :
    ∀ᶠ n in atTop, ∀ x : C𝔽, ∀ p ∈ (x • U n) ×ˢ (x • U n), p.1 * p.2⁻¹ ∈ V := by
  have hc : Continuous (fun p : C𝔽 × C𝔽 ↦ p.1 * p.2⁻¹) := continuous_fst.mul continuous_snd.inv
  have ht : (fun p : C𝔽 × C𝔽 ↦ p.1 * p.2⁻¹) ⁻¹' V ∈
      (𝓝 (1 : C𝔽)) ×ˢ (𝓝 (1 : C𝔽)) := by
    rw [← nhds_prod_eq]
    exact hc.continuousAt (by simpa using hV)
  obtain ⟨A, hA, B, hB, hab⟩ := Filter.mem_prod_iff.1 ht
  obtain ⟨k, hk⟩ := hU.2 (A ∩ B) (inter_mem hA hB)
  filter_upwards [eventually_ge_atTop k] with n hn x p hp
  obtain ⟨r, hr, hpr⟩ := mem_smul_set.mp hp.1
  obtain ⟨t, ht', hpt⟩ := mem_smul_set.mp hp.2
  have hr' := hk (hU.1.2.1 hn hr)
  have ht'' := hk (hU.1.2.1 hn ht')
  have hmem : r * t⁻¹ ∈ V := hab (show (r, t) ∈ A ×ˢ B from ⟨hr'.1, ht''.2⟩)
  rw [← hpr, ← hpt]
  simpa only [smul_eq_mul, mul_inv_rev, mul_assoc, mul_left_comm x, mul_inv_cancel, mul_one]
    using hmem

local notation "κ" => ((μ𝔽).prod μ𝔽)
local notation "ρ(" E ")" => (((μ𝔽).restrict E univ)⁻¹ • (μ𝔽).restrict E)

/-- Normalizing Haar measure on a product square normalizes both factors. -/
private theorem haarSquare_normalized_measure (S : Set C𝔽) :
    ((κ).restrict (S ×ˢ S) univ)⁻¹ • (κ).restrict (S ×ˢ S) = (ρ(S)).prod ρ(S) := by
  have h : μ𝔽 S ≠ 0 ∨ μ𝔽 S ≠ ∞ := by
    by_cases h₀ : μ𝔽 S = 0
    · simp [h₀]
    · exact Or.inl h₀
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict]
  simp only [Measure.restrict_apply_univ, Measure.prod_prod, ENNReal.mul_inv h h.symm]

/-- The normalized measures on the averaging sets have mass one. -/
private theorem haarAverage_isProbability (hU : IsDPrimeSequence μ𝔽 U) (n : ℕ) (x : C𝔽) :
    IsProbabilityMeasure (ρ(x • U n)) := by
  have h0 := (hU.1.1 n).2.2.1.ne'
  have htop := (hU.1.1 n).2.2.2.ne
  constructor
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, measure_smul,
    ENNReal.inv_mul_cancel h0 htop]

/-- Translating a square by the diagonal group element translates both factors. -/
private theorem haarSquare_translate (x : C𝔽) (S : Set C𝔽) :
    (x, x) • (S ×ˢ S) = (x • S) ×ˢ (x • S) := by
  ext z
  simp only [mem_smul_set_iff_inv_smul_mem, mem_prod]
  rfl

/-- The Haar square average is an integral for the product of the two normalized factors. -/
private theorem haarDiagonalAverage_eq_integral_prod (k : C𝔽 × C𝔽 → ℂ) (n : ℕ) (x : C𝔽) :
    Dn k n x = ∫ z, k z ∂((ρ(x • U n)).prod ρ(x • U n)) := by
  rw [haarDiagonalAverage, dSequenceAverage, haarSquare_translate, average,
    haarSquare_normalized_measure]

/-- An average of the kernel modulus uses the same normalized product measure. -/
private theorem haarSquare_laverage_eq (k : C𝔽 × C𝔽 → ℝ≥0∞) (n : ℕ) (x : C𝔽) :
    (⨍⁻ z in (x • U n) ×ˢ (x • U n), k z ∂κ) =
      ∫⁻ z, k z ∂((ρ(x • U n)).prod ρ(x • U n)) := by
  rw [laverage_eq', haarSquare_normalized_measure]

/-- The normalized square measure is supported on the square in the almost-everywhere sense. -/
private theorem haarSquare_ae_mem (hU : IsDPrimeSequence μ𝔽 U) (n : ℕ) (x : C𝔽) :
    ∀ᵐ z ∂((ρ(x • U n)).prod ρ(x • U n)), z ∈ (x • U n) ×ˢ (x • U n) := by
  rw [← haarSquare_normalized_measure]
  exact Measure.ae_smul_measure
    (ae_restrict_mem₀ (((hU.1.1 n).2.1.smul x).prod ((hU.1.1 n).2.1.smul x))) _

/-- The normalized square measure is absolutely continuous with respect to product Haar measure. -/
private theorem haarSquare_absolutelyContinuous (S : Set C𝔽) :
    (ρ(S)).prod ρ(S) ≪ κ := by
  rw [← haarSquare_normalized_measure]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
/-- Continuity of the test at one gives convergence of the unprojected square averages. -/
private theorem projectedConvolution_unprojected_average_tendsto (hU : IsDPrimeSequence μ𝔽 U)
    (x : C𝔽) :
    Tendsto (fun n ↦ Dn (fun p ↦ φ.val (p.1 * p.2⁻¹)) n x) atTop (𝓝 (φ.val 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hV : φ.val ⁻¹' Metric.ball (φ.val 1) (ε / 2) ∈ 𝓝 (1 : C𝔽) :=
    (projectedConvolution_test_continuous φ).continuousAt
      (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [eventually_haarSquare_diff_mem U hU hV] with n hn
  let S := x • U n
  let η := (ρ(S)).prod ρ(S)
  have : IsProbabilityMeasure (ρ(S)) := haarAverage_isProbability U hU n x
  have : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure ((ρ(S)).prod ρ(S)))
  have hae : ∀ᵐ p ∂η, p ∈ S ×ˢ S := haarSquare_ae_mem U hU n x
  have hd : ∀ᵐ p ∂η, ‖φ.val (p.1 * p.2⁻¹) - φ.val 1‖ ≤ ε / 2 := by
    filter_upwards [hae] with p hp
    rw [← dist_eq_norm]
    exact (hn x p hp).le
  have hmeas : AEStronglyMeasurable (fun p : C𝔽 × C𝔽 ↦ φ.val (p.1 * p.2⁻¹)) η :=
    ((projectedConvolution_test_continuous φ).comp (continuous_fst.mul continuous_snd.inv)).aestronglyMeasurable
  have hi : Integrable (fun p : C𝔽 × C𝔽 ↦ φ.val (p.1 * p.2⁻¹)) η :=
    ((integrable_const (ε / 2)).mono' (hmeas.sub aestronglyMeasurable_const) hd).add
      (integrable_const (φ.val 1)) |>.congr (.of_forall fun _ ↦ sub_add_cancel _ _)
  rw [haarDiagonalAverage_eq_integral_prod, dist_eq_norm, show φ.val 1 = ∫ _ : C𝔽 × C𝔽, φ.val 1 ∂η by simp,
    ← integral_sub hi (integrable_const _)]
  have hnorm : ‖∫ p : C𝔽 × C𝔽, φ.val (p.1 * p.2⁻¹) - φ.val 1 ∂η‖ ≤ ε / 2 := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
      using norm_integral_le_of_norm_le_const hd
  exact hnorm.trans_lt (half_lt_self hε)
/-- The extended norm of a nonnegative real embedded in the complex plane. -/
private theorem eNorm_complex_ofReal {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Complex conjugation preserves the extended norm. -/
private theorem eNorm_complex_conj (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by
  simp only [← ofReal_norm, Complex.norm_conj]
/-- The square root of the density is the isometric change to Haar L². -/
private theorem projectedConvolution_haarVec_memLp (u : W₀) :
    MemLp haarVec(u) 2 μ𝔽 ∧ eLpNorm haarVec(u) 2 μ𝔽 = ENNReal.ofReal ‖u‖ := by
  let f := haarVec(u)
  have hw := (projectedConvolution_weight_continuous (F := F) (α := α) (s := s)).measurable
  have hw₀ (x : C𝔽) := (projectedConvolution_weight_pos (α := α) (s := s) x).le
  have hf : AEStronglyMeasurable f μ𝔽 :=
    (Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hw)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).mono_ac projectedConvolution_haar_ac)
  have hsq (x : C𝔽) : ‖f x‖ ^ 2 = ‖u x‖ ^ 2 * (ENNReal.ofReal (w x)).toReal := by
    change ‖(Real.sqrt (w x) : ℂ) * u x‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hw₀ x), ENNReal.toReal_ofReal (hw₀ x), mul_comm]
  have hμ : Integrable (fun x ↦ ‖u x‖ ^ 2) ν :=
    (Lp.memLp u).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hi : Integrable (fun x ↦ ‖f x‖ ^ 2) μ𝔽 := by
    simp_rw [hsq]
    apply (integrable_withDensity_iff hw.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).1
    exact hμ
  have hm := (memLp_two_iff_integrable_sq_norm hf).2 hi
  refine ⟨hm, ?_⟩
  have hN : ‖hm.toLp f‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [spectralTruncatedConvolution_trace_tendsto_norm_sq _ _ (hm.toLp f),
      spectralTruncatedConvolution_trace_tendsto_norm_sq _ _ u]
    calc
      _ = ∫ x, ‖f x‖ ^ 2 ∂μ𝔽 :=
        integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx)
      _ = ∫ x, ‖u x‖ ^ 2 ∂ν := by
        change _ = ∫ x, ‖u x‖ ^ 2 ∂((μ𝔽).withDensity fun x ↦ ENNReal.ofReal (w x))
        rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (.of_forall fun x ↦ (hsq x).trans (mul_comm _ _))
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hN
  rw [← he, ofReal_norm, Lp.eNorm_def]
  exact (eLpNorm_congr_ae hm.coeFn_toLp).symm

/-- The Haar integral of an absolute diagonal term equals its weighted integral. -/
private theorem projectedConvolution_haarVec_diagonal_norm (u v : W₀) (j : ℝ≥0) (x : C𝔽) :
    (j : ℝ≥0∞) * ‖haarVec(u) x‖ₑ * ‖haarVec(v) x‖ₑ =
      ENNReal.ofReal (w x) * ‖(j : ℂ) * u x * conj (v x)‖ₑ := by
  simp only [eNorm_mul, eNorm_complex_conj, eNorm_complex_ofReal (Real.sqrt_nonneg _),
    eNorm_complex_ofReal (NNReal.coe_nonneg j), ENNReal.ofReal_coe_nnreal]
  rw [show ENNReal.ofReal (w x) =
    (ENNReal.ofReal (Real.sqrt (w x))) * (ENNReal.ofReal (Real.sqrt (w x))) by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← sq,
      Real.sq_sqrt (projectedConvolution_weight_pos x).le]]
  ac_rfl

/-- The Haar singular diagonal term is the weighted one times the density. -/
private theorem projectedConvolution_haarVec_diagonal_term (u v : W₀) (j : ℝ≥0) (x : C𝔽) :
    (j : ℂ) * haarVec(u) x * conj (haarVec(v) x) =
      (w x : ℂ) * ((j : ℂ) * u x * conj (v x)) := by
  simp only [map_mul, Complex.conj_ofReal]
  rw [show (w x : ℂ) = (Real.sqrt (w x) : ℂ) * (Real.sqrt (w x) : ℂ) by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (projectedConvolution_weight_pos x).le]]
  ring

/-- A common L² bound gives an L¹ bound on the product. -/
private theorem lintegral_mul_le_of_sq_bound {X : Type*} [MeasurableSpace X] (η : Measure X)
    {p q : X → ℝ≥0∞} (hp : AEMeasurable p η) (hq : AEMeasurable q η) (c D : ℝ≥0∞)
    (hP : (∫⁻ x, p x ^ (2 : ℝ) ∂η) ≤ D) (hQ : (∫⁻ x, q x ^ (2 : ℝ) ∂η) ≤ D) :
    (∫⁻ x, c * (p x * q x) ∂η) ≤ c * (D ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)) := by
  rw [lintegral_const_mul'' (f := fun x ↦ p x * q x) c (hp.mul hq)]
  apply mul_le_mul_right
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq η Real.HolderConjugate.two_two hp hq).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hP (by norm_num)) (ENNReal.rpow_le_rpow hQ (by norm_num)))

/-- The product of the two singular maximal functions has a uniform L¹ bound. -/
private theorem projectedConvolution_maximal_sum (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (d : SingularExpansion T(a)) :
    let M (f : C𝔽 → ℂ) (x : C𝔽) := dSequenceMaximal μ𝔽 U f x
    let g (j : {j // d.coeff j ≠ 0}) (x : C𝔽) :=
      (d.coeff j : ℝ≥0∞) * M haarVec(d.target j) x * M haarVec(d.source j) x
    (∀ j, AEMeasurable (g j) μ𝔽) ∧ (∫⁻ x, ∑' j, g j x ∂μ𝔽) < ∞ := by
  intro M g
  obtain ⟨C, hC, hμ⟩ := hU.1.2.2
  let D := ENNReal.ofReal (C * (2 : ℝ) ^ ((2 : ℝ) + 1) / (2 - 1) ^ (2 : ℝ))
  have hmax (u : W₀) (hu : ‖u‖ = 1) : AEMeasurable (M haarVec(u)) μ𝔽 ∧
      (∫⁻ x, M haarVec(u) x ^ (2 : ℝ) ∂μ𝔽) ≤ D := by
    obtain ⟨hm, hn⟩ := projectedConvolution_haarVec_memLp u
    refine ⟨dSequenceMaximal_aemeasurable hU.1 hc (hm.locallyIntegrable (by norm_num)), ?_⟩
    have h := dSequenceMaximal_strong_global hU hc hC (fun n ↦ (hμ n).2.2)
      (p := 2) (by norm_num) (show MemLp haarVec(u) (ENNReal.ofReal 2) μ𝔽 by simpa using hm)
    simpa only [M, D, ENNReal.ofReal_ofNat, hn, hu, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
      using h
  have hm (j : {j // d.coeff j ≠ 0}) : AEMeasurable (g j) μ𝔽 :=
    ((hmax _ (d.orthonormal_target.norm_eq_one j)).1.const_mul _).mul
      (hmax _ (d.orthonormal_source.norm_eq_one j)).1
  refine ⟨hm, ?_⟩
  rw [lintegral_tsum hm]
  let J := {j // d.coeff j ≠ 0}
  let bound (j : J) := (d.coeff j : ℝ≥0∞) * (D ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ))
  have hterm (j : J) : (∫⁻ x, g j x ∂μ𝔽) ≤ bound j := by
    obtain ⟨htm, htb⟩ := hmax (d.target j) (d.orthonormal_target.norm_eq_one j)
    obtain ⟨hsm, hsb⟩ := hmax (d.source j) (d.orthonormal_source.norm_eq_one j)
    simp only [g, bound, mul_assoc]
    exact lintegral_mul_le_of_sq_bound μ𝔽 htm hsm _ D htb hsb
  have hsum : (∑' j, bound j) < ∞ := by
    simp only [bound, ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    · exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.2
        (projectedConvolution_coeff_hasSum a hα hs₁ φ d).summable).lt_top
    · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  exact (tsum_le_tsum hterm).trans_lt hsum

local notation "termH(" d ", " j ")" => (fun z : C𝔽 × C𝔽 ↦
  (((d).coeff j : ℂ) * (d).target j z.1) * conj ((w z.2 : ℂ) * (d).source j z.2))

/-- Each Haar tensor has a measurable representative. -/
private theorem projectedConvolution_haarTerm_measurable (d : SingularExpansion T(a))
    (j : {j // d.coeff j ≠ 0}) : Measurable termH(d, j) := by
  have hw := (projectedConvolution_weight_continuous (F := F) (α := α) (s := s)).measurable
  exact (measurable_const.mul ((Lp.stronglyMeasurable (d.target j)).measurable.comp measurable_fst)).mul
    (Complex.continuous_conj.measurable.comp
      (((Complex.measurable_ofReal.comp hw).comp measurable_snd).mul
        ((Lp.stronglyMeasurable (d.source j)).measurable.comp measurable_snd)))

/-- Multiplication by the input density carries the weighted kernel series to Haar measure. -/
private theorem projectedConvolution_haarKernel_hasSum (d : SingularExpansion T(a)) :
    ∀ᵐ z ∂κ, HasSum (fun j : {j // d.coeff j ≠ 0} ↦ termH(d, j) z) (kY(a) z) := by
  have h := projectedConvolution_singularKernel_hasSum a hα hs₁ φ d
  obtain ⟨L, hL, hN, hsum⟩ := h
  have hc : (∑' j, ‖L j‖ₑ) ≠ ∞ := tsum_eNorm_ne_top_iff_summable_norm.mpr
    ((projectedConvolution_coeff_hasSum a hα hs₁ φ d).summable.congr fun j ↦ (hN j).symm)
  have hr : ∀ᵐ z ∂((ν).prod ν), HasSum (fun j ↦ L j z) (K(a) z) := by
    simpa only [hsum.tsum_eq] using Lp.hasSum_coeFn_tsum hc
  have hμ : κ ≪ (ν).prod ν := projectedConvolution_haar_ac.prod projectedConvolution_haar_ac
  filter_upwards [hμ.ae_le hr, hμ.ae_le (ae_all_iff.2 hL)] with z hz hze
  have he (j : {j // d.coeff j ≠ 0}) : (w z.2 : ℂ) * L j z = termH(d, j) z := by
    simp only [hze, map_mul, Complex.conj_ofReal]
    ring
  exact (hz.mul_left (w z.2 : ℂ)).congr_fun fun j ↦ (he j).symm

include hα hs₁ in
/-- On a square of translates of a member of the sequence, the weight ratio is bounded
using the logarithmic radius of the first neighborhood. -/
private theorem projectedConvolution_square_sqrt_ratio_le (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) {n : ℕ} {x : C𝔽} {z : C𝔽 × C𝔽}
    (hz : z ∈ (x • U n) ×ˢ (x • U n)) :
    let d₀ := sSup ((fun g : C𝔽 ↦ |logNorm g|) '' U 0)
    Real.sqrt (w z.2 / w z.1) ≤ Real.exp ((2 * α + s / 2) * d₀) := by
  intro d₀
  have hlog := projectedConvolution_log_continuous (F := F)
  have hbd := (hc.bddAbove_image hlog.abs.continuousOn).mono
    (Set.image_mono (subset_closure (s := U 0)))
  obtain ⟨r, hr, her⟩ := mem_smul_set.mp hz.1
  obtain ⟨t, ht, het⟩ := mem_smul_set.mp hz.2
  have hle (v : C𝔽) (hv : v ∈ U n) : |logNorm v| ≤ d₀ :=
    le_csSup hbd (mem_image_of_mem _ (hU.1.2.1 (Nat.zero_le n) hv))
  have hdiff : |logNorm z.2 - logNorm z.1| ≤ 2 * d₀ := by
    rw [← her, ← het, smul_eq_mul, smul_eq_mul, projectedConvolution_log_mul,
      projectedConvolution_log_mul, add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans (by linarith only [hle t ht, hle r hr])
  apply (Real.sqrt_le_sqrt (projectedConvolution_weight_div_le hα hs₊ z.2 z.1)).trans
  calc
    _ ≤ Real.sqrt (Real.exp ((2 * α + s / 2) * (2 * d₀))) :=
      Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff (by positivity)))
    _ = _ := by
      rw [← Real.sqrt_sq (Real.exp_pos ((2 * α + s / 2) * d₀)).le, sq, ← Real.exp_add]
      congr 2
      ring

/-- Undoing multiplication by the two square roots leaves the square root of the weight ratio. -/
private theorem projectedConvolution_haarTerm_norm (d : SingularExpansion T(a))
    (j : {j // d.coeff j ≠ 0}) (z : C𝔽 × C𝔽) :
    ‖termH(d, j) z‖ₑ = ENNReal.ofReal (Real.sqrt (w z.2 / w z.1)) *
      ((d.coeff j : ℝ≥0∞) * (‖haarVec(d.target j) z.1‖ₑ * ‖haarVec(d.source j) z.2‖ₑ)) := by
  have hp (x : C𝔽) : 0 < w x := projectedConvolution_weight_pos x
  have he : Real.sqrt (w z.2 / w z.1) * (Real.sqrt (w z.1) * Real.sqrt (w z.2)) = w z.2 := by
    rw [Real.sqrt_div (hp z.2).le, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos_of_pos (hp z.1)).ne',
      ← sq, Real.sq_sqrt (hp z.2).le]
  simp only [eNorm_mul, eNorm_complex_conj, eNorm_complex_ofReal (hp _).le,
    eNorm_complex_ofReal (Real.sqrt_nonneg _), eNorm_complex_ofReal (NNReal.coe_nonneg (d.coeff j)),
    ENNReal.ofReal_coe_nnreal]
  have hweight := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hweight
  rw [← hweight]
  dsimp only
  ac_rfl

local notation "maxTerm(" d ", " j ", " x ")" => (((d).coeff j : ℝ≥0∞) *
  dSequenceMaximal μ𝔽 U haarVec((d).target j) x * dSequenceMaximal μ𝔽 U haarVec((d).source j) x)
local notation "radiusBound" => ENNReal.ofReal
  (Real.exp ((2 * α + s / 2) * sSup ((fun g : C𝔽 ↦ |logNorm g|) '' U 0)))

/-- A pointwise product bound integrates against a product measure. -/
private theorem lintegral_le_of_product_bound {X : Type*} [MeasurableSpace X]
    (η : Measure X) [SFinite η] {F : X × X → ℝ≥0∞} {p q : X → ℝ≥0∞}
    (hp : AEMeasurable p η) (hq : AEMeasurable q η) (B P Q : ℝ≥0∞)
    (hF : ∀ᵐ z ∂(η.prod η), F z ≤ B * (p z.1 * q z.2))
    (hP : (∫⁻ x, p x ∂η) ≤ P) (hQ : (∫⁻ x, q x ∂η) ≤ Q) :
    (∫⁻ z, F z ∂(η.prod η)) ≤ B * (P * Q) := by
  apply (lintegral_mono_ae hF).trans
  rw [lintegral_const_mul'' (μ := η.prod η) (f := fun z ↦ p z.1 * q z.2) B
    (hp.comp_fst.mul hq.comp_snd),
    lintegral_prod_mul hp hq]
  exact mul_le_mul_right (mul_le_mul' hP hQ) B

/-- The integral of the norm of a kernel series is bounded by the integrals of the term norms. -/
private theorem lintegral_eNorm_le_tsum_of_hasSum {X I : Type*} [MeasurableSpace X] [Countable I]
    (η : Measure X) {F : I → X → ℂ} {k : X → ℂ}
    (hF : ∀ i, AEMeasurable (fun x ↦ ‖F i x‖ₑ) η)
    (hk : ∀ᵐ x ∂η, HasSum (fun i ↦ F i x) (k x)) :
    (∫⁻ x, ‖k x‖ₑ ∂η) ≤ ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂η := by
  rw [← lintegral_tsum hF]
  apply lintegral_mono_ae
  filter_upwards [hk] with x hx
  rw [← hx.tsum_eq]
  exact eNorm_tsum_le_tsum_eNorm

/-- An absolute averaged singular term is bounded by its two maximal functions. -/
private theorem projectedConvolution_haarTerm_average_le (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (d : SingularExpansion T(a))
    (j : {j // d.coeff j ≠ 0}) (n : ℕ) (x : C𝔽) :
    (∫⁻ z, ‖termH(d, j) z‖ₑ ∂((ρ(x • U n)).prod ρ(x • U n))) ≤
      radiusBound * maxTerm(d, j, x) := by
  let S := x • U n
  let η := (ρ(S)).prod ρ(S)
  let p := haarVec(d.target j)
  let q := haarVec(d.source j)
  have hp : AEMeasurable (fun g ↦ ‖p g‖ₑ) (ρ(S)) :=
    (((projectedConvolution_haarVec_memLp (d.target j)).1.aestronglyMeasurable.restrict).smul_measure _).eNorm
  have hq : AEMeasurable (fun g ↦ ‖q g‖ₑ) (ρ(S)) :=
    (((projectedConvolution_haarVec_memLp (d.source j)).1.aestronglyMeasurable.restrict).smul_measure _).eNorm
  have hmem : ∀ᵐ z ∂η, z ∈ S ×ˢ S := haarSquare_ae_mem U hU n x
  have hP : (∫⁻ y, ‖p y‖ₑ ∂ρ(S)) ≤ dSequenceMaximal μ𝔽 U p x :=
    le_iSup (fun i ↦ ⨍⁻ y in x • U i, ‖p y‖ₑ ∂μ𝔽) n
  have hQ : (∫⁻ y, ‖q y‖ₑ ∂ρ(S)) ≤ dSequenceMaximal μ𝔽 U q x :=
    le_iSup (fun i ↦ ⨍⁻ y in x • U i, ‖q y‖ₑ ∂μ𝔽) n
  let c := (d.coeff j : ℝ≥0∞)
  have hF : ∀ᵐ z ∂η, ‖termH(d, j) z‖ₑ ≤ (radiusBound * c) * (‖p z.1‖ₑ * ‖q z.2‖ₑ) := by
    filter_upwards [hmem] with z hz
    have hR := ENNReal.ofReal_le_ofReal (projectedConvolution_square_sqrt_ratio_le hα hs₁ U hU hc hz)
    calc
      _ = (ENNReal.ofReal (Real.sqrt (w z.2 / w z.1)) * c) * (‖p z.1‖ₑ * ‖q z.2‖ₑ) :=
        (projectedConvolution_haarTerm_norm a hα hs₁ φ d j z).trans (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left hR c) _
  have h := lintegral_le_of_product_bound (ρ(S)) hp hq _ _ _ hF hP hQ
  exact h.trans_eq (by
    change (radiusBound * c) * (dSequenceMaximal μ𝔽 U p x * dSequenceMaximal μ𝔽 U q x) =
      radiusBound * (c * dSequenceMaximal μ𝔽 U p x * dSequenceMaximal μ𝔽 U q x)
    simp only [mul_assoc])

/-- The spectral square averages admit an integrable majorant independent of the center and scale. -/
private theorem projectedConvolution_spectral_average_bound (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (d : SingularExpansion T(a)) :
    let H (x : C𝔽) := ∑' j : {j // d.coeff j ≠ 0}, maxTerm(d, j, x)
    (∀ j : {j // d.coeff j ≠ 0}, AEMeasurable (fun x ↦ maxTerm(d, j, x)) μ𝔽) ∧
      (∫⁻ x, radiusBound * H x ∂μ𝔽) < ∞ ∧
      ∀ n x, (⨍⁻ z in (x • U n) ×ˢ (x • U n), ‖kY(a) z‖ₑ ∂κ) ≤
        radiusBound * H x := by
  intro H
  obtain ⟨hm, hH⟩ := projectedConvolution_maximal_sum a hα hs₁ φ U hU hc d
  have hfin : (∫⁻ x, radiusBound * H x ∂μ𝔽) < ∞ :=
    (lintegral_const_mul' radiusBound H ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH)
  refine ⟨hm, hfin, fun n x ↦ ?_⟩
  let S := x • U n
  let η := (ρ(S)).prod ρ(S)
  have hac : η ≪ κ := haarSquare_absolutelyContinuous S
  have hF (j : {j // d.coeff j ≠ 0}) : AEMeasurable (fun z ↦ ‖termH(d, j) z‖ₑ) η :=
    (projectedConvolution_haarTerm_measurable a hα hs₁ φ d j).eNorm.aemeasurable
  have hseries : ∀ᵐ z ∂η, HasSum (fun j : {j // d.coeff j ≠ 0} ↦ termH(d, j) z) (kY(a) z) :=
    hac.ae_le (projectedConvolution_haarKernel_hasSum a hα hs₁ φ d)
  have hmul : (∑' j : {j // d.coeff j ≠ 0}, radiusBound * maxTerm(d, j, x)) =
      radiusBound * H x := ENNReal.tsum_mul_left
  have hcost : (∑' j : {j // d.coeff j ≠ 0}, ∫⁻ z, ‖termH(d, j) z‖ₑ ∂η) ≤
      ∑' j : {j // d.coeff j ≠ 0}, radiusBound * maxTerm(d, j, x) :=
    tsum_le_tsum fun j ↦ projectedConvolution_haarTerm_average_le a hα hs₁ φ U hU hc d j n x
  rw [haarSquare_laverage_eq]
  exact (lintegral_eNorm_le_tsum_of_hasSum η hF hseries).trans (hcost.trans_eq hmul)

/-- At any center where the maximal bound is finite, integrate the singular series termwise. -/
private theorem projectedConvolution_haarAverage_eq_tsum (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (d : SingularExpansion T(a)) (x : C𝔽)
    (hx : (∑' j : {j // d.coeff j ≠ 0}, radiusBound * maxTerm(d, j, x)) ≠ ∞) (n : ℕ) :
    Dn kY(a) n x = ∑' j : {j // d.coeff j ≠ 0}, Dn termH(d, j) n x := by
  let S := x • U n
  let η := (ρ(S)).prod ρ(S)
  have hac : η ≪ κ := haarSquare_absolutelyContinuous S
  have hF (j : {j // d.coeff j ≠ 0}) : AEStronglyMeasurable termH(d, j) η :=
    (projectedConvolution_haarTerm_measurable a hα hs₁ φ d j).aestronglyMeasurable
  have hle : (∑' j : {j // d.coeff j ≠ 0}, ∫⁻ z, ‖termH(d, j) z‖ₑ ∂η) ≤
      ∑' j : {j // d.coeff j ≠ 0}, radiusBound * maxTerm(d, j, x) :=
    tsum_le_tsum fun j ↦ projectedConvolution_haarTerm_average_le a hα hs₁ φ U hU hc d j n x
  have hsum := (hle.trans_lt hx.lt_top).ne
  simp only [haarDiagonalAverage_eq_integral_prod]
  rw [← integral_tsum hF hsum]
  apply integral_congr_ae
  filter_upwards [hac.ae_le (projectedConvolution_haarKernel_hasSum a hα hs₁ φ d)] with z hz
  exact hz.tsum_eq.symm

/-- Averaging a singular tensor separates into averages of its two factors. -/
private theorem projectedConvolution_haarTerm_average_limit (hU : IsDPrimeSequence μ𝔽 U)
    (d : SingularExpansion T(a)) (j : {j // d.coeff j ≠ 0}) :
    ∀ᵐ x ∂μ𝔽, Tendsto (fun n ↦ Dn termH(d, j) n x) atTop
      (𝓝 ((d.coeff j : ℂ) * haarVec(d.target j) x * conj (haarVec(d.source j) x))) := by
  let p (y : C𝔽) := (d.coeff j : ℂ) * d.target j y
  let q (y : C𝔽) := conj ((w y : ℂ) * d.source j y)
  have hm : μ𝔽 ≤ ν := projectedConvolution_haar_le_weighted hα hs₊
  have hp : LocallyIntegrable p μ𝔽 :=
    (((Lp.memLp (d.target j)).mono_measure hm).locallyIntegrable (by norm_num)).smul
      (d.coeff j : ℂ)
  have hq₀ : LocallyIntegrable (fun y ↦ (w y : ℂ) * d.source j y) μ𝔽 :=
    LocallyIntegrable.continuous_mul
      (Complex.continuous_ofReal.comp projectedConvolution_weight_continuous)
      (((Lp.memLp (d.source j)).mono_measure hm).locallyIntegrable (by norm_num))
  have hq : LocallyIntegrable q μ𝔽 := by
    intro x
    obtain ⟨E, hE, hI⟩ := hq₀ x
    exact ⟨E, hE, Integrable.mono hI (Complex.continuous_conj.comp_aestronglyMeasurable hI.1)
      (Filter.Eventually.of_forall fun y ↦ (Complex.norm_conj _).le)⟩
  filter_upwards [ae_tendsto_dSequenceAverage hU hp, ae_tendsto_dSequenceAverage hU hq] with x hx hy
  have hterm : p x * q x =
      (d.coeff j : ℂ) * haarVec(d.target j) x * conj (haarVec(d.source j) x) := by
    rw [projectedConvolution_haarVec_diagonal_term]
    simp only [p, q, map_mul, Complex.conj_ofReal]
    ring
  rw [← hterm]
  refine (hx.mul hy).congr fun n ↦ ?_
  rw [haarDiagonalAverage_eq_integral_prod]
  exact (integral_prod_mul p q).symm

/-- Summable extended-norm bounds allow termwise passage to the limit in a series. -/
private theorem tendsto_tsum_of_eNorm_bound {I : Type*} {F : ℕ → I → ℂ} {g : I → ℂ}
    {b : I → ℝ≥0∞} (hb : (∑' i, b i) ≠ ∞) (hF : ∀ n i, ‖F n i‖ₑ ≤ b i)
    (hg : ∀ i, Tendsto (fun n ↦ F n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑' i, F n i) atTop (𝓝 (∑' i, g i)) := by
  apply tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal hb) hg
  exact .of_forall fun n i ↦ by
    have hi : b i ≠ ∞ := ((le_tsum _ i).trans_lt hb.lt_top).ne
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hi (hF n i)

/-- On each square the geometric average is the unprojected average minus the spectral one. -/
private theorem projectedConvolution_geometric_average_sub (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (n : ℕ) (x : C𝔽) :
    Dn kX(a) n x = Dn (fun z ↦ φ.val (z.1 * z.2⁻¹)) n x - Dn kY(a) n x := by
  have hcompact : IsCompact (closure (U n)) :=
    hc.of_isClosed_subset isClosed_closure (closure_mono (hU.1.2.1 (Nat.zero_le n)))
  have hy := (projectedConvolution_haarKernels_locallyIntegrable_atTwist a hα hs₁ φ).1
  let k (p : C𝔽 × C𝔽) := φ.val (p.1 * p.2⁻¹)
  have hk : LocallyIntegrable k κ :=
    ((projectedConvolution_test_continuous φ).comp (continuous_fst.mul continuous_snd.inv)).locallyIntegrable
  simp only [haarDiagonalAverage, dSequenceAverage, haarSquare_translate]
  have hE := hcompact.smul x
  have hsubset : x • U n ⊆ x • closure (U n) :=
    smul_set_subset_smul_set_iff.mpr subset_closure
  exact setAverage_sub ((hk.integrableOn_isCompact (hE.prod hE)).mono_set
    (Set.prod_mono hsubset hsubset)) ((hy.integrableOn_isCompact (hE.prod hE)).mono_set
    (Set.prod_mono hsubset hsubset))

/-- Almost every center has a finite sum of the bounds for its normalized singular terms. -/
private theorem projectedConvolution_haarTerm_average_bounds_finite
    (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0))) (d : SingularExpansion T(a)) :
    ∀ᵐ x ∂μ𝔽, (∑' j : {j // d.coeff j ≠ 0}, radiusBound * maxTerm(d, j, x)) < ∞ := by
  obtain ⟨hm, hH, _⟩ := projectedConvolution_spectral_average_bound a hα hs₁ φ U hU hc d
  have hcm (j : {j // d.coeff j ≠ 0}) :
      AEMeasurable (fun x ↦ radiusBound * maxTerm(d, j, x)) μ𝔽 := (hm j).const_mul radiusBound
  apply ae_lt_top' (AEMeasurable.tsum hcm)
  simpa only [ENNReal.tsum_mul_left] using hH.ne

/-- Haar multiplication preserves the absolute convergence of the weighted singular diagonal. -/
private theorem projectedConvolution_haar_diagonal_summable (d : SingularExpansion T(a)) :
    ∀ᵐ x ∂μ𝔽, Summable (fun j : {j // d.coeff j ≠ 0} ↦
      (d.coeff j : ℂ) * haarVec(d.target j) x * conj (haarVec(d.source j) x)) := by
  have h := projectedConvolution_singularDiagonal_bound a hα hs₁ φ d
  filter_upwards [projectedConvolution_haar_ac.ae_le h.1] with x hx
  exact (hx.of_norm.mul_left (w x : ℂ)).congr fun j ↦
    (projectedConvolution_haarVec_diagonal_term (d.target j) (d.source j) (d.coeff j) x).symm

/-- The spectral averages converge by dominated convergence of their singular series. -/
private theorem projectedConvolution_spectral_average_tendsto (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (d : SingularExpansion T(a)) :
    ∀ᵐ x ∂μ𝔽, Tendsto (fun n ↦ Dn kY(a) n x) atTop
      (𝓝 (∑' j : {j // d.coeff j ≠ 0}, (d.coeff j : ℂ) *
        haarVec(d.target j) x * conj (haarVec(d.source j) x))) := by
  let I := {j // d.coeff j ≠ 0}
  have hbound (x : C𝔽) (n : ℕ) (j : I) :
      ‖Dn termH(d, j) n x‖ₑ ≤ radiusBound * maxTerm(d, j, x) := by
    rw [haarDiagonalAverage_eq_integral_prod]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (projectedConvolution_haarTerm_average_le a hα hs₁ φ U hU hc d j n x)
  have hterms (j : I) := projectedConvolution_haarTerm_average_limit a hα hs₁ φ U hU d j
  filter_upwards [projectedConvolution_haarTerm_average_bounds_finite a hα hs₁ φ U hU hc d,
    ae_all_iff.2 hterms] with x hx ht
  have h := tendsto_tsum_of_eNorm_bound hx.ne (hbound x) ht
  exact h.congr fun n ↦ (projectedConvolution_haarAverage_eq_tsum a hα hs₁ φ U hU hc d x hx.ne n).symm

/-- A limit of spectral averages and a limit of full averages determine both diagonals. -/
private theorem paired_average_limits {I : Type*} {Y X A : ℕ → ℂ} {g : I → ℂ} {c : ℂ}
    (hY : Tendsto Y atTop (𝓝 (∑' j, g j))) (hA : Tendsto A atTop (𝓝 c))
    (hX : ∀ n, X n = A n - Y n) (hg : Summable g) :
    Tendsto Y atTop (𝓝 (limUnder atTop Y)) ∧ Tendsto X atTop (𝓝 (limUnder atTop X)) ∧
      HasSum g (limUnder atTop Y) ∧ limUnder atTop X = c - limUnder atTop Y := by
  have hx := (hA.sub hY).congr fun n ↦ (hX n).symm
  rw [hY.limUnder_eq, hx.limUnder_eq]
  exact ⟨hY, hx, hg.hasSum, rfl⟩

/-- Paper: (11.4.3.5), p. 607. For any test the square averages of both twisted
Haar kernels converge almost everywhere. Their values are determined by any singular
expansion, independently of the differentiating sequence up to Haar-null sets. -/
private theorem projectedConvolution_haarDiagonals_atTwist (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (d : SingularExpansion T(a)) :
    ∀ᵐ x ∂μ𝔽, Tendsto (fun n ↦ Dn kY(a) n x) atTop (𝓝 (diag kY(a) x)) ∧
      Tendsto (fun n ↦ Dn kX(a) n x) atTop (𝓝 (diag kX(a) x)) ∧
      HasSum (fun j : {j // d.coeff j ≠ 0} ↦ (d.coeff j : ℂ) *
        haarVec(d.target j) x * conj (haarVec(d.source j) x)) (diag kY(a) x) ∧
      diag kX(a) x = φ.val 1 - diag kY(a) x := by
  filter_upwards [projectedConvolution_spectral_average_tendsto a hα hs₁ φ U hU hc d,
    projectedConvolution_haar_diagonal_summable a hα hs₁ φ d] with x hy hg
  exact paired_average_limits hy (projectedConvolution_unprojected_average_tendsto φ U hU x)
    (fun n ↦ projectedConvolution_geometric_average_sub a hα hs₁ φ U hU hc n x) hg

/-- Paper: (11.4.3.5), p. 607. For any test the square averages of both untwisted
Haar kernels converge almost everywhere. Their values are determined by any singular
expansion, independently of the differentiating sequence up to Haar-null sets. -/
theorem projectedConvolution_haarDiagonals (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (d : SingularExpansion T(0)) :
    ∀ᵐ x ∂μ𝔽, Tendsto (fun n ↦ Dn kY(0) n x) atTop (𝓝 (diag kY(0) x)) ∧
      Tendsto (fun n ↦ Dn kX(0) n x) atTop (𝓝 (diag kX(0) x)) ∧
      HasSum (fun j : {j // d.coeff j ≠ 0} ↦ (d.coeff j : ℂ) *
        haarVec(d.target j) x * conj (haarVec(d.source j) x)) (diag kY(0) x) ∧
      diag kX(0) x = φ.val 1 - diag kY(0) x :=
  projectedConvolution_haarDiagonals_atTwist 0 hα hs₁ φ U hU hc d

/-- An almost-everywhere limit under an integrable common bound converges in L¹. -/
private theorem integrable_and_tendsto_eLpNorm_one {X : Type*} [MeasurableSpace X] (η : Measure X)
    {f : ℕ → X → ℂ} {g : X → ℂ} {b : X → ℝ≥0∞}
    (hf : ∀ n, AEStronglyMeasurable (f n) η) (hb : AEMeasurable b η)
    (hfin : (∫⁻ x, b x ∂η) < ∞) (hle : ∀ n, ∀ᵐ x ∂η, ‖f n x‖ₑ ≤ b x)
    (hg : ∀ᵐ x ∂η, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Integrable g η ∧ (∀ n, Integrable (f n) η) ∧
      Tendsto (fun n ↦ eLpNorm (f n - g) 1 η) atTop (𝓝 0) := by
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop hf hg
  have hgl : ∀ᵐ x ∂η, ‖g x‖ₑ ≤ b x := by
    filter_upwards [hg, ae_all_iff.2 hle] with x hx hxb
    exact le_of_tendsto' hx.eNorm hxb
  refine ⟨⟨hgm, (hasFiniteIntegral_iff_eNorm).mpr ((lintegral_mono_ae hgl).trans_lt hfin)⟩,
    fun n ↦ ⟨hf n, (hasFiniteIntegral_iff_eNorm).mpr ((lintegral_mono_ae (hle n)).trans_lt hfin)⟩, ?_⟩
  have hm (n : ℕ) : AEStronglyMeasurable (f n - g) η := (hf n).sub hgm
  simp_rw [eLpNorm_one_eq_lintegral_eNorm (hm _)]
  have h := tendsto_lintegral_of_dominated_convergence' (f := fun _ ↦ 0)
    (fun x ↦ b x + b x) (fun n ↦ (hm n).eNorm) ?_
    (by rw [lintegral_add_left' hb]; exact (ENNReal.add_lt_top.mpr ⟨hfin, hfin⟩).ne) ?_
  · simpa only [lintegral_zero] using h
  · intro n
    filter_upwards [hle n, hgl] with x hx hy
    exact eNorm_sub_le.trans (add_le_add hx hy)
  · filter_upwards [hg] with x hx
    simpa only [Pi.sub_apply, sub_self, eNorm_zero] using
      (hx.sub (tendsto_const_nhds (x := g x))).eNorm

/-- Paper: (11.4.3.5), p. 607. For every test, the spectral square averages
also converge in Haar L¹ to the smoothened spectral diagonal. -/
private theorem projectedConvolution_spectralAverage_tendsto_L1_atTwist (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) :
    Integrable (diag kY(a)) μ𝔽 ∧ (∀ n, Integrable (Dn kY(a) n) μ𝔽) ∧
      Tendsto (fun n ↦ eLpNorm (Dn kY(a) n - diag kY(a)) 1 μ𝔽) atTop (𝓝 0) := by
  have hn := (spectralProjection_convolution_trace a hα hs₊ hs₁ φ).choose
  obtain ⟨d⟩ := (isCompactOperator_iff_nonempty_singularExpansion _).1
    ((mem_traceClassOperators_iff_isNuclearOperator _).2 hn).1
  obtain ⟨hm, hfin, hbound⟩ := projectedConvolution_spectral_average_bound a hα hs₁ φ U hU hc d
  let b (x : C𝔽) := radiusBound * (∑' j : {j // d.coeff j ≠ 0}, maxTerm(d, j, x))
  have hb : AEMeasurable b μ𝔽 := (AEMeasurable.tsum hm).const_mul radiusBound
  refine integrable_and_tendsto_eLpNorm_one μ𝔽 (b := b) (fun n ↦ ?_) hb hfin
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_) ?_
  · exact (measurable_haarDiagonalAverage U hU hc kY(a)
      (projectedConvolution_haarKernels_locallyIntegrable_atTwist a hα hs₁ φ).1 n).aestronglyMeasurable
  · rw [haarDiagonalAverage_eq_integral_prod]
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    rw [← haarSquare_laverage_eq U (fun z ↦ ‖kY(a) z‖ₑ)]
    exact hbound n x
  · exact (projectedConvolution_haarDiagonals_atTwist a hα hs₁ φ U hU hc d).mono fun _ hx ↦ hx.1

/-- Paper: (11.4.3.5), p. 607. For every test, the spectral square averages
also converge in Haar L¹ to the smoothened spectral diagonal. -/
theorem projectedConvolution_spectralAverage_tendsto_L1 (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) :
    Integrable (diag kY(0)) μ𝔽 ∧ (∀ n, Integrable (Dn kY(0) n) μ𝔽) ∧
      Tendsto (fun n ↦ eLpNorm (Dn kY(0) n - diag kY(0)) 1 μ𝔽) atTop (𝓝 0) :=
  projectedConvolution_spectralAverage_tendsto_L1_atTwist 0 hα hs₁ φ U hU hc

local notation "supportGap" => Disjoint (tsupport φ.val) ((ideleClassNorm F).ker : Set C𝔽)

/-- The support gap puts the identity outside the support of the test. -/
private theorem projectedConvolution_supportGap_one (hφ : supportGap) : (1 : C𝔽) ∉ tsupport φ.val :=
  fun h ↦ Set.disjoint_left.mp hφ h (Subgroup.one_mem _)

/-- Paper: Theorem 11.4.3.9, p. 607. Away from the module-one subgroup, the sum
of the absolute Haar singular diagonal terms majorizes the geometric diagonal and has
L¹ norm bounded by the spectral trace norm.
Deviation: The bound holds at every real twist. -/
theorem projectedConvolution_geometricDiagonal_majorant_atTwist (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (hφ : supportGap) (d : SingularExpansion T(a)) :
    let g (x : C𝔽) := ∑' j : {j // d.coeff j ≠ 0}, (d.coeff j : ℝ≥0∞) *
      ‖haarVec(d.target j) x‖ₑ * ‖haarVec(d.source j) x‖ₑ
    AEMeasurable g μ𝔽 ∧ (∀ᵐ x ∂μ𝔽, ‖diag kX(a) x‖ₑ ≤ g x) ∧
      (∫⁻ x, g x ∂μ𝔽) ≤ ENNReal.ofReal (traceNorm (H := W₀) ⟨T(a), traceWitness(a)⟩) := by
  intro g
  let I := {j // d.coeff j ≠ 0}
  let F (j : I) (x : C𝔽) := (d.coeff j : ℂ) * d.target j x * conj (d.source j x)
  have hzero : φ.val 1 = 0 := notMem_support.mp
    (fun h ↦ projectedConvolution_supportGap_one φ hφ (subset_tsupport _ h))
  have hgm (j : I) : AEMeasurable (fun x ↦ (d.coeff j : ℝ≥0∞) *
      ‖haarVec(d.target j) x‖ₑ * ‖haarVec(d.source j) x‖ₑ) μ𝔽 :=
    (((projectedConvolution_haarVec_memLp (d.target j)).1.aestronglyMeasurable.eNorm).const_mul _).mul
      (projectedConvolution_haarVec_memLp (d.source j)).1.aestronglyMeasurable.eNorm
  have hnorm := projectedConvolution_singularDiagonal_bound a hα hs₁ φ d
  refine ⟨AEMeasurable.tsum hgm, ?_, ?_⟩
  · filter_upwards [projectedConvolution_haarDiagonals_atTwist a hα hs₁ φ U hU hc d] with x hx
    rw [hx.2.2.2, hzero, zero_sub, eNorm_neg, ← hx.2.2.1.tsum_eq]
    apply eNorm_tsum_le_tsum_eNorm.trans_eq
    apply tsum_congr
    intro j
    simp only [eNorm_mul, eNorm_complex_conj,
      eNorm_complex_ofReal (NNReal.coe_nonneg (d.coeff j)), ENNReal.ofReal_coe_nnreal]
  · have ht (j : I) : AEStronglyMeasurable (F j) ν :=
      ((Lp.aestronglyMeasurable (d.target j)).const_mul _).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (d.source j)))
    have hm : AEMeasurable (fun x ↦ ∑' j : I, ‖F j x‖ₑ) μ𝔽 :=
      AEMeasurable.tsum fun j ↦ (ht j).eNorm.mono_ac projectedConvolution_haar_ac
    calc
      (∫⁻ x, g x ∂μ𝔽) = ∫⁻ x, ENNReal.ofReal (w x) * (∑' j : I, ‖F j x‖ₑ) ∂μ𝔽 := by
        refine lintegral_congr fun x ↦ ?_
        calc
          g x = ∑' j : I, ENNReal.ofReal (w x) * ‖F j x‖ₑ :=
            tsum_congr fun j ↦
              projectedConvolution_haarVec_diagonal_norm (d.target j) (d.source j) (d.coeff j) x
          _ = _ := ENNReal.tsum_mul_left
      _ = ∫⁻ x, ∑' j : I, ‖F j x‖ₑ ∂ν := by
        change _ = ∫⁻ x, ∑' j : I, ‖F j x‖ₑ ∂((μ𝔽).withDensity fun x ↦ ENNReal.ofReal (w x))
        exact (lintegral_withDensity_eq_lintegral_mul₀
          (projectedConvolution_weight_continuous.measurable.ennreal_ofReal.aemeasurable) hm).symm
      _ ≤ _ := hnorm.2.2

/-- Paper: Theorem 11.4.3.9, p. 607. Away from the module-one subgroup, the sum
of the absolute Haar singular diagonal terms majorizes the geometric diagonal and has
L¹ norm bounded by the spectral trace norm. -/
theorem projectedConvolution_geometricDiagonal_majorant (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (hφ : supportGap) (d : SingularExpansion T(0)) :
    let g (x : C𝔽) := ∑' j : {j // d.coeff j ≠ 0}, (d.coeff j : ℝ≥0∞) *
      ‖haarVec(d.target j) x‖ₑ * ‖haarVec(d.source j) x‖ₑ
    AEMeasurable g μ𝔽 ∧ (∀ᵐ x ∂μ𝔽, ‖diag kX(0) x‖ₑ ≤ g x) ∧
      (∫⁻ x, g x ∂μ𝔽) ≤ ENNReal.ofReal (traceNorm (H := W₀) ⟨T(0), traceWitness(0)⟩) :=
  projectedConvolution_geometricDiagonal_majorant_atTwist 0 hα hs₁ φ U hU hc hφ d

/-- Past some stage the test vanishes on each square, so the kernels there are negatives. -/
private theorem eventually_projectedConvolution_haarSquare_neg
    (hU : IsDPrimeSequence μ𝔽 U) (hφ : supportGap) :
    ∀ᶠ n in atTop, ∀ x : C𝔽, kX(a) =ᵐ[((ρ(x • U n)).prod ρ(x • U n))] -kY(a) := by
  have hV : (tsupport φ.val)ᶜ ∈ 𝓝 (1 : C𝔽) :=
    (isClosed_tsupport φ.val).isOpen_compl.mem_nhds (projectedConvolution_supportGap_one φ hφ)
  filter_upwards [eventually_haarSquare_diff_mem U hU hV] with n hn x
  filter_upwards [haarSquare_ae_mem U hU n x] with z hz
  have hzero : φ.val (z.1 * z.2⁻¹) = 0 :=
    notMem_support.mp (fun h ↦ hn x z hz (subset_tsupport _ h))
  change φ.val (z.1 * z.2⁻¹) - kY(a) z = -kY(a) z
  rw [hzero, zero_sub]

/-- Paper: Theorem 11.4.3.9, p. 607. All sufficiently small rectangles have the
same integrable bound for the average modulus, with the maximal functions of the
Haar singular vectors and the weight-ratio constant for the first neighborhood.
Deviation: The bound holds at every real twist. -/
theorem projectedConvolution_geometricAverage_majorant_atTwist (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (hφ : supportGap) (d : SingularExpansion T(a)) :
    let M (f : C𝔽 → ℂ) (x : C𝔽) := ⨆ n : ℕ, ⨍⁻ y in x • U n, ‖f y‖ₑ ∂μ𝔽
    let H (x : C𝔽) := ∑' j : {j // d.coeff j ≠ 0}, (d.coeff j : ℝ≥0∞) *
      M haarVec(d.target j) x * M haarVec(d.source j) x
    let d₀ := sSup ((fun g : C𝔽 ↦ |logNorm g|) '' U 0)
    let B := ENNReal.ofReal (Real.exp ((2 * α + s / 2) * d₀))
    AEMeasurable H μ𝔽 ∧ (∫⁻ x, B * H x ∂μ𝔽) < ∞ ∧
      ∀ᶠ n in atTop, ∀ x : C𝔽,
        (⨍⁻ z in (x • U n) ×ˢ (x • U n), ‖kX(a) z‖ₑ ∂((μ𝔽).prod μ𝔽)) ≤ B * H x := by
  intro M H d₀ B
  obtain ⟨hm, hfin, hbound⟩ := projectedConvolution_spectral_average_bound a hα hs₁ φ U hU hc d
  refine ⟨AEMeasurable.tsum hm, hfin, ?_⟩
  filter_upwards [eventually_projectedConvolution_haarSquare_neg a hα hs₁ φ U hU hφ] with n hn x
  have he := lintegral_congr_ae ((hn x).mono fun z hz ↦
    (congrArg (fun v : ℂ ↦ ‖v‖ₑ) hz).trans (eNorm_neg (kY(a) z)))
  have h := hbound n x
  rw [haarSquare_laverage_eq] at h ⊢
  exact he.trans_le h

/-- Paper: Theorem 11.4.3.9, p. 607. All sufficiently small rectangles have the
same integrable bound for the average modulus, with the maximal functions of the
Haar singular vectors and the weight-ratio constant for the first neighborhood. -/
theorem projectedConvolution_geometricAverage_majorant (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (hφ : supportGap) (d : SingularExpansion T(0)) :
    let M (f : C𝔽 → ℂ) (x : C𝔽) := ⨆ n : ℕ, ⨍⁻ y in x • U n, ‖f y‖ₑ ∂μ𝔽
    let H (x : C𝔽) := ∑' j : {j // d.coeff j ≠ 0}, (d.coeff j : ℝ≥0∞) *
      M haarVec(d.target j) x * M haarVec(d.source j) x
    let d₀ := sSup ((fun g : C𝔽 ↦ |logNorm g|) '' U 0)
    let B := ENNReal.ofReal (Real.exp ((2 * α + s / 2) * d₀))
    AEMeasurable H μ𝔽 ∧ (∫⁻ x, B * H x ∂μ𝔽) < ∞ ∧
      ∀ᶠ n in atTop, ∀ x : C𝔽,
        (⨍⁻ z in (x • U n) ×ˢ (x • U n), ‖kX(0) z‖ₑ ∂((μ𝔽).prod μ𝔽)) ≤ B * H x :=
  projectedConvolution_geometricAverage_majorant_atTwist 0 hα hs₁ φ U hU hc hφ d

/-- Paper: Theorem 11.4.3.9, p. 607. For tests supported away from module one, the
geometric averages are eventually integrable and converge in Haar L¹ to the diagonal.
Deviation: The convergence holds at every real twist. -/
theorem projectedConvolution_geometricAverage_tendsto_L1_atTwist (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (hφ : supportGap) :
    Integrable (diag kX(a)) μ𝔽 ∧ (∀ᶠ n in atTop, Integrable (Dn kX(a) n) μ𝔽) ∧
      Tendsto (fun n ↦ eLpNorm (Dn kX(a) n - diag kX(a)) 1 μ𝔽) atTop (𝓝 0) := by
  obtain ⟨hint, havg, hlim⟩ := projectedConvolution_spectralAverage_tendsto_L1_atTwist a hα hs₁ φ U hU hc
  have hn := (spectralProjection_convolution_trace a hα hs₊ hs₁ φ).choose
  obtain ⟨d⟩ := (isCompactOperator_iff_nonempty_singularExpansion _).1
    ((mem_traceClassOperators_iff_isNuclearOperator _).2 hn).1
  have hdiag : diag kX(a) =ᵐ[μ𝔽] -diag kY(a) := by
    have hz : φ.val 1 = 0 := notMem_support.mp
      (fun h ↦ projectedConvolution_supportGap_one φ hφ (subset_tsupport _ h))
    exact (projectedConvolution_haarDiagonals_atTwist a hα hs₁ φ U hU hc d).mono fun _ hx ↦ by
      rw [hx.2.2.2, hz, zero_sub, Pi.neg_apply]
  have he : ∀ᶠ n in atTop, Dn kX(a) n = -Dn kY(a) n := by
    filter_upwards [eventually_projectedConvolution_haarSquare_neg a hα hs₁ φ U hU hφ] with n hn
    funext x
    simp only [Pi.neg_apply, haarDiagonalAverage_eq_integral_prod, ← integral_neg]
    exact integral_congr_ae (hn x)
  refine ⟨hint.neg.congr hdiag.symm, he.mono fun n hn ↦ hn ▸ (havg n).neg, ?_⟩
  apply hlim.congr'
  filter_upwards [he] with n hn
  rw [← eLpNorm_neg (Dn kY(a) n - diag kY(a))]
  apply eLpNorm_congr_ae
  filter_upwards [hdiag] with x hx
  simp only [hn, Pi.sub_apply, Pi.neg_apply] at hx ⊢
  rw [hx, neg_sub, sub_neg_eq_add, sub_eq_add_neg, add_comm]

/-- Paper: Theorem 11.4.3.9, p. 607. For tests supported away from module one, the
geometric averages are eventually integrable and converge in Haar L¹ to the diagonal. -/
theorem projectedConvolution_geometricAverage_tendsto_L1 (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (hφ : supportGap) :
    Integrable (diag kX(0)) μ𝔽 ∧ (∀ᶠ n in atTop, Integrable (Dn kX(0) n) μ𝔽) ∧
      Tendsto (fun n ↦ eLpNorm (Dn kX(0) n - diag kX(0)) 1 μ𝔽) atTop (𝓝 0) :=
  projectedConvolution_geometricAverage_tendsto_L1_atTwist 0 hα hs₁ φ U hU hc hφ

/-- Paper: Theorem 11.4.3.9, p. 607. The geometric diagonal at a fixed real twist integrates
against Haar measure to the negative of the spectral trace when the test vanishes at the
identity. The uncentered rectangle convergence theorem retains the support gap.
Deviation: The identity holds at every real twist under the pointwise vanishing condition. -/
theorem projectedConvolution_geometricDiagonal_integral_atTwist (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (hzero : φ.val 1 = 0) :
    (∫ x, diag kX(a) x ∂μ𝔽) = -hilbertTrace (H := W₀) ⟨T(a), traceWitness(a)⟩ := by
  have hcompact : IsCompactOperator T(a) :=
    ((mem_traceClassOperators_iff_isNuclearOperator T(a)).mpr traceWitness(a)).1
  obtain ⟨d⟩ := (isCompactOperator_iff_nonempty_singularExpansion T(a)).mp hcompact
  let f (x : C𝔽) := ∑' j : {j // d.coeff j ≠ 0},
    (d.coeff j : ℂ) * d.target j x * conj (d.source j x)
  have hdiag : ∀ᵐ x ∂μ𝔽, diag kX(a) x = -((w x : ℂ) * f x) := by
    filter_upwards [projectedConvolution_haarDiagonals_atTwist a hα hs₁ φ U hU hc d] with x hx
    rw [hx.2.2.2, hzero, zero_sub, ← hx.2.2.1.tsum_eq]
    apply congrArg Neg.neg
    calc
      _ = ∑' j : {j // d.coeff j ≠ 0}, (w x : ℂ) *
          ((d.coeff j : ℂ) * d.target j x * conj (d.source j x)) :=
        tsum_congr fun j ↦
          projectedConvolution_haarVec_diagonal_term (d.target j) (d.source j) (d.coeff j) x
      _ = _ := tsum_mul_left
  calc
    _ = ∫ x, -((w x : ℂ) * f x) ∂μ𝔽 := integral_congr_ae hdiag
    _ = -(∫ x, (w x : ℂ) * f x ∂μ𝔽) := integral_neg _
    _ = -(∫ x, f x ∂ν) :=
      congrArg Neg.neg (projectedConvolution_integral_weight (α := α) (s := s) f).symm
    _ = _ := congrArg Neg.neg (projectedConvolution_singularDiagonal_trace a hα hs₁ φ d).2.2.2

/-- Paper: Theorem 11.4.3.9, p. 607. The untwisted geometric diagonal integrates
against Haar measure to the negative of the spectral trace. -/
theorem projectedConvolution_geometricDiagonal_integral (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (hφ : supportGap) :
    (∫ x, diag kX(0) x ∂μ𝔽) = -hilbertTrace (H := W₀) ⟨T(0), traceWitness(0)⟩ :=
  projectedConvolution_geometricDiagonal_integral_atTwist 0 hα hs₁ φ U hU hc
    (notMem_support.mp fun h ↦ projectedConvolution_supportGap_one φ hφ (subset_tsupport _ h))

/-- Paper: Theorems 11.4.3.6 and 11.4.3.9, pp. 604–607. The negative Haar integral
of the geometric diagonal is the retained zero sum, including the boundary multiplicities.
Deviation: The identity holds at every real twist for tests vanishing at the identity. -/
theorem projectedConvolution_geometricDiagonal_zeroSum_atTwist
    (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0))) (hzero : φ.val 1 = 0)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice τ χ) :
    let ord (ω : PontryaginDual (ideleClassNorm F).ker) (z₀ : ℂ) :=
      meromorphicOrderAt (continuedCompletedHeckeL (F := F) (χ ω)) z₀
    let Z := {z : PontryaginDual (ideleClassNorm F).ker × ℂ //
      z.2.re - a ∈ Icc (-α) α ∧ 0 < ord z.1 z.2}
    let term (z : Z) :=
      let m := spectralStripMultiplicity α s (z.val.2.re - a) (ord z.val.1 z.val.2).untop₀.toNat
      (m : ℂ) * nuclearityTestMellin (χ z.val.1) φ (z.val.2 - a)
    Summable (fun z ↦ ‖term z‖) ∧ HasSum term (-(∫ x, diag kX(a) x ∂μ𝔽)) := by
  intro ord Z term
  obtain ⟨hsum, htrace⟩ := projectedConvolution_trace_zeroSum a hα hs₁ φ τ χ hχ
  refine ⟨hsum, ?_⟩
  rw [projectedConvolution_geometricDiagonal_integral_atTwist a hα hs₁ φ U hU hc hzero, neg_neg]
  exact htrace

end Kernels

end

end RiemannMasullo
