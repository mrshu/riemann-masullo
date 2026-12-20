module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec1b
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.StandardNorm
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Degree
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.SUnit.Herbrand
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlaceIdeal

/-! # The class field of a finite-order character in Remark 8.1.3.1 -/

public noncomputable section

open IsDedekindDomain NumberField
open GlobalClassFieldTheory.GlobalClassFields

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]

local notation "Primes" => HeightOneSpectrum (𝓞 F)
local notation "RatPrimes" => HeightOneSpectrum (𝓞 ℚ)
local notation "U𝔽" => PontryaginDual (NumberField.IdeleClassGroup (𝓞 F) F)
local notation "degree" => Module.finrank ℚ F
local notation "overₚ(" T "," p ")" =>
  @Finset.filter Primes (fun v : Primes ↦ HeightOneSpectrum.under (𝓞 ℚ) v = p)
    (Classical.decPred _) T

/-- The image of a finite-order character embeds in the complex roots of unity
of the same order. -/
private theorem finiteOrderCharacter_splitsInClassField_finiteRange
    (χ : U𝔽) (hχ : IsOfFinOrder χ) : Finite χ.toMonoidHom.range := by
  obtain ⟨n, hn, hpow⟩ := hχ.exists_pow_eq_one
  let : NeZero n := ⟨hn.ne'⟩
  let f (z : χ.toMonoidHom.range) : rootsOfUnity n ℂ :=
    ⟨Circle.toUnits z.val, by
      obtain ⟨c, hc⟩ := z.property
      apply (mem_rootsOfUnity ..).mpr
      rw [← map_pow]
      have hc' : χ c ^ n = 1 := calc
        χ c ^ n = (χ ^ n) c := (ContinuousMonoidHom.pow_apply χ n c).symm
        _ = 1 := by rw [hpow, PontryaginDual.one_apply]
      rw [← hc, show χ.toMonoidHom c ^ n = 1 from hc', map_one]⟩
  exact Finite.of_injective f fun a b h ↦ Subtype.ext (Circle.ext
    (congrArg (fun z : rootsOfUnity n ℂ ↦ (z.val : ℂ)) h))

private theorem finiteOrderCharacter_ker_index_eq_orderOf (χ : U𝔽) (hχ : IsOfFinOrder χ) :
    χ.toMonoidHom.ker.index = orderOf χ := by
  let H := χ.toMonoidHom.range
  let : Finite H := finiteOrderCharacter_splitsInClassField_finiteRange χ hχ
  have : IsCyclic H := isCyclic_of_injective_ringHom
    (Circle.coeHom.comp H.subtype) (Subtype.coe_injective.comp Subtype.coe_injective)
  rw [Subgroup.index_ker, ← IsCyclic.exponent_eq_card]
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨z, g, rfl⟩
    apply Subtype.ext
    change χ g ^ orderOf χ = 1
    calc
      _ = (χ ^ orderOf χ) g := (ContinuousMonoidHom.pow_apply χ _ g).symm
      _ = 1 := by rw [pow_orderOf_eq_one, PontryaginDual.one_apply]
  · rw [orderOf_dvd_iff_pow_eq_one]
    apply ContinuousMonoidHom.ext
    intro g
    have hg : χ g ^ Monoid.exponent H = 1 :=
      congrArg Subtype.val (Monoid.pow_exponent_eq_one (χ.toMonoidHom.rangeRestrict g))
    exact (ContinuousMonoidHom.pow_apply χ (Monoid.exponent H) g).trans hg

/-- The class field of a finite-order character has degree equal to its order,
because the index of the kernel is the order of its cyclic image. -/
theorem finiteOrderCharacter_classField_degree (χ : U𝔽) (hχ : IsOfFinOrder χ) :
    ∃ E : IntermediateField F (SeparableClosure F),
      ∃ (hE : FiniteDimensional F E),
        letI := hE
        letI := NumberField.of_module_finite F (↥E)
        IsAbelianGalois F E ∧ (_root_.ideleClassNorm F E).range = χ.toMonoidHom.ker ∧
          orderOf χ = Module.finrank F E := by
  let := finiteOrderCharacter_splitsInClassField_finiteRange χ hχ
  have hclosed : IsClosed (χ.toMonoidHom.ker : Set (NumberField.IdeleClassGroup (𝓞 F) F)) := by
    change IsClosed (χ ⁻¹' {1})
    exact isClosed_singleton.preimage (map_continuous χ)
  let E := closedFiniteIndexClassField χ.toMonoidHom.ker hclosed
  refine ⟨E, inferInstance, inferInstance,
    closedFiniteIndexClassField_ideleClassNorm_range _ _, ?_⟩
  exact (finiteOrderCharacter_ker_index_eq_orderOf χ hχ).symm.trans
    (closedFiniteIndexClassField_finrank_eq_index _ _).symm

/-- At a prime with ramification index and inertia degree one, the stabilizer
has order one, so the prime below splits completely in the Galois extension. -/
private theorem finiteOrderCharacter_splitsInClassField_split
    (L : Type*) [Field L] [NumberField L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (v : Primes) (w : v.asIdeal.primesOver (𝓞 L))
    (he : w.val.ramificationIdx (𝓞 F) = 1) (hf : w.val.inertiaDeg (𝓞 F) = 1) :
    FinitePlaceSplitsCompletely (K := F) (L := L) v := by
  let W : HeightOneSpectrum (𝓞 L) :=
    ⟨w.val, w.property.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot w.property⟩
  have hW : finitePlaceBelow (K := F) W = v := HeightOneSpectrum.ext w.property.2.over.symm
  let := finitePlaceMulAction F L
  apply (finitePlaceSplitsCompletely_iff_stabilizer_eq_bot v W hW).mpr
  apply (MulAction.stabilizer (L ≃ₐ[F] L) W).eq_bot_iff_card.mpr
  rw [finitePlace_stabilizer_card_eq_localDegree F L W]
  change (w.val.under (𝓞 F)).ramificationIdxIn (𝓞 L) *
    (w.val.under (𝓞 F)).inertiaDegIn (𝓞 L) = 1
  rw [← w.property.2.over, Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.val (L ≃ₐ[F] L),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.val (L ≃ₐ[F] L), he, hf, one_mul]

/-- Yamaguchi's idèlic existence theorem gives the class field of the character
kernel. Every one-place idèle class at a completely split prime is a norm. -/
theorem finiteOrderCharacter_splitsInClassField.{u} (F : Type u) [Field F] [NumberField F] :
    FiniteOrderCharacterSplitsInClassField F := by
  intro χ hχ
  let := finiteOrderCharacter_splitsInClassField_finiteRange χ hχ
  have hclosed : IsClosed (χ.toMonoidHom.ker : Set (NumberField.IdeleClassGroup (𝓞 F) F)) := by
    change IsClosed (χ ⁻¹' {1})
    exact isClosed_singleton.preimage (map_continuous χ)
  obtain ⟨L, hfin, hab, hnorm⟩ :=
    exists_closedFiniteIndexClassField_original χ.toMonoidHom.ker hclosed
  refine ⟨L, inferInstance, inferInstance, inferInstance, ?_⟩
  intro v w he hf
  have hsplit := finiteOrderCharacter_splitsInClassField_split L v w he hf
  have hker := finitePlaceIdeleClass_range_le_ideleClassNorm_range_of_splitsCompletely v hsplit
  rw [hnorm] at hker
  have hlocal (x : (v.adicCompletion F)ˣ) : (ideleClassNormTwist χ 0).restrict v x = 1 := by
    have hx : χ (_root_.IdeleGroup.finitePlaceIdeleClass v x) = 1 := hker ⟨x, rfl⟩
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    change (χ (_root_.IdeleGroup.finitePlaceIdeleClass v x) : ℂ) * _ ^ (0 : ℂ) = 1
    rw [hx, Complex.cpow_zero, mul_one, Circle.coe_one]
  have hu : (ideleClassNormTwist χ 0).IsUnramifiedAt v :=
    HeckeCharacter.isUnramifiedAt_iff.mpr fun u ↦
      hlocal (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)
  obtain ⟨π, hπ⟩ :=
    (Valued.v : Valuation (v.adicCompletion F) _).exists_isUniformizer_of_isCyclic_of_nontrivial
  exact ⟨hu, (hu.localValue_eq π hπ).trans (hlocal (Units.mk0 π hπ.ne_zero))⟩

/-- Paper: Remark 8.1.3.1, p. 382.
For a Galois-type unitary character there are infinitely many completely split primes
where the full reciprocal Euler polynomial is a degree power in the translated coordinate.
Deviation: The right side uses exponent s + ix for the character χ₀ |·|^(ix).
The proof is `infinite_split_primes_reciprocalEulerProduct_normTwist_of_classField` applied to the
classical input `finiteOrderCharacter_splitsInClassField`. -/
theorem infinite_split_primes_reciprocalEulerProduct_normTwist
    (χ χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) (x : ℝ)
    (hχ : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I)) :
    {p : RatPrimes | rationalPrimeSplitsCompletely F p ∧
      ∀ S₀ : Finset Primes, (∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ S₀) →
        ∀ s : ℂ, reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p) s =
          (1 - (p.asIdeal.absNorm : ℂ) ^ (-(s + (x : ℂ) * Complex.I))) ^ degree}.Infinite :=
  infinite_split_primes_reciprocalEulerProduct_normTwist_of_classField
    (finiteOrderCharacter_splitsInClassField F) χ χ₀ hχ₀ x hχ

open Filter Set Topology

/-- Paper: Remark 8.1.3.1, p. 382. Let E be the abelian class field of the character
kernel and N its normal closure over the rationals. The primes splitting completely in
N have natural density 1/[N:ℚ]. At every such prime the finite-order local values are
one and the full reciprocal Euler product has the translated degree-power formula. -/
theorem split_rationalPrimes_in_characterClassField_closure
    (χ χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) (x : ℝ)
    (hχ : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I))
    (E : Type*) [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E]
    (hE : (NumberField.IdeleClassGroup.norm F E).range = χ₀.toMonoidHom.ker)
    (N : Type*) [Field N] [NumberField N] [IsNormalClosure ℚ E N] :
    (Tendsto (fun n : ℕ ↦
      (({p : RatPrimes | p.asIdeal.absNorm ≤ n ∧ rationalPrimeSplitsCompletely N p}.ncard : ℕ) : ℝ) /
        ({p : RatPrimes | p.asIdeal.absNorm ≤ n}.ncard : ℝ)) atTop
      (𝓝 (1 / (Module.finrank ℚ N : ℝ)))) ∧
    ∀ p : RatPrimes, rationalPrimeSplitsCompletely N p →
      rationalPrimeSplitsCompletely F p ∧
      (∀ v : Primes, v.under (𝓞 ℚ) = p → (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧
        (ideleClassNormTwist χ₀ 0).localValue v = 1) ∧
      ∀ S₀ : Finset Primes, (∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ S₀) →
        ∀ s : ℂ, reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p) s =
          (1 - (p.asIdeal.absNorm : ℂ) ^ (-(s + (x : ℂ) * Complex.I))) ^ degree := by
  sorry

/-- Paper: Remark 8.1.3.1, p. 382. Pulling the finite-order character back by the
relative idèle class norm for each embedding of F in its normal closure K generates
a finite group X. Split primes of F where every local character is unramified with
uniformizer value one have Dirichlet density 1/([K:ℚ] |X|). -/
theorem split_rationalPrimes_dirichletDensity_normPullbacks (χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀)
    (K : Type*) [Field K] [NumberField K] [IsNormalClosure ℚ F K] :
    let ψ (σ : F →ₐ[ℚ] K) := letI : Algebra F K := σ.toRingHom.toAlgebra
      χ₀.comp (NumberField.IdeleClassGroup.normContinuousMonoidHom F K)
    let X := Subgroup.closure (Set.range ψ)
    let good := {p : RatPrimes | rationalPrimeSplitsCompletely F p ∧
      ∀ v : Primes, v.under (𝓞 ℚ) = p → (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧
        (ideleClassNormTwist χ₀ 0).localValue v = 1}
    Finite X ∧ Tendsto (fun s : ℝ ↦ NumberField.Set.primeIdealZetaSum good s /
      NumberField.Set.primeIdealZetaSum (univ : Set RatPrimes) s) (𝓝[>] 1)
      (𝓝 (1 / ((Module.finrank ℚ K : ℝ) * Nat.card X))) := by
  sorry

end RiemannMasullo
